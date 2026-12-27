import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351925076026) (lf 155655) (lf 155655)) (lf 837764100167843978) (lf 133604958691475) (lf 3293443)) (node (lf 5301723143) (lf 434197) (lf 1794139) (lf 3162443)) (node (lf 32437673631771) (lf 8657543217) (lf 1612345298024710182) (lf 3391859)) (node (lf 2214797329) (lf 129207314784459) (lf 16175169768) (lf 131951865233436))) (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (lf 3288686631) (lf 14564368595) (lf 3473695)) (node (lf 792721505079378056) (lf 450613) (lf 53332555817045) (lf 3424599)) (node (lf 120407060603027) (lf 1630279) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1400995) (lf 5436448781) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 3288670225) (lf 118211661586583) (lf 3440943)) (node (lf 7748434236364146507923) (lf 11584825526706189451290) (lf 1843297) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 127007083520135) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 3691307015) (lf 113813011087502) (lf 16712114357) (lf 15435874339))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 63225878437907) (lf 66526963769417) (lf 3277117)) (node (lf 47832446984199) (lf 4094124077) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 10671579279) (lf 15638012103) (lf 132507057873069) (lf 827416)) (node (lf 15637749927) (lf 1728595) (lf 1999036) (lf 12214640694)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 133605361344659) (lf 3482023)) (node (lf 87420906365063) (lf 16443154611) (lf 50033349713947) (lf 3359055)) (node (lf 50031738724379) (lf 614467) (lf 127558852821190) (lf 3178869)) (node (lf 88521357631633) (lf 120410416439435) (lf 132506990739632) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 166029477363750) (lf 14564368533) (lf 3195173)) (node (lf 3422740499) (lf 8120623129) (lf 53332555702301) (lf 3359067)) (node (lf 120407194820755) (lf 56630687948871) (lf 136904835915977) (lf 3506559)) (node (lf 434221) (lf 15906480269) (lf 133605831098546) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 128657893703776) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 118761685827734) (lf 3162419)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 53332287299617) (lf 3309923)) (node (lf 846763051944411276) (lf 127008023044231) (lf 130307900137643) (lf 136349106503696)) (node (lf 127005875314855) (lf 53331750412365) (lf 66528306077785) (lf 16107044899))) (node (node (node (lf 918828892453707914) (lf 133057014022256) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213615283) (lf 136903762043093) (lf 3506497)) (node (lf 118208171532423) (lf 12685107381) (lf 133056612294818) (lf 3539307)) (node (lf 18144022470681) (lf 1663051) (lf 16175177933) (lf 16241279000)) (node (lf 1044931881915957384) (lf 63227623530515) (lf 25636634718) (lf 133053121708086)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 1744981) (lf 3522833)) (node (lf 113810124955783) (lf 3691405351) (lf 12765570287405265141786) (lf 3178833)) (node (lf 50029859659787) (lf 696393) (lf 127008761233574) (lf 3252619)) (node (lf 88521290514576) (lf 1053955576194228362) (lf 63228563054643) (lf 113260301500446))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 47834326425623) (lf 3326245)) (node (lf 5570453523) (lf 991273) (lf 6510338127) (lf 3490139)) (node (lf 120409073868939) (lf 98530627489893313900199942) (lf 132506789159081) (lf 10939924496)) (node (lf 1482915) (lf 44535523139599) (lf 13724904574675183108148) (lf 13825761358))) (node (node (node (lf 13624270987) (lf 15435874405) (lf 13624270987) (lf 13624270987)) (lf 131953274978448) (lf 66526426882133) (lf 3522871)) (node (lf 47830836387863) (lf 103916399648939) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 18144022421519) (lf 1646665) (lf 129207784521898) (lf 1335320)) (node (lf 1384489) (lf 62128917192783) (lf 136905574121688) (lf 16643981347))) (node (node (lf 2080514063) (lf 6863008549520194945170) (lf 136904298930389) (lf 3195205)) (node (lf 963857191810515078) (lf 12684992669) (lf 958565) (lf 3342701)) (node (lf 2214846489) (lf 50033081278475) (lf 1974385) (lf 100066027552796)) (node (lf 58827831877675) (lf 63228026183699) (lf 8657969249) (lf 117660227125306)))) (node (node (node (node (lf 2617368583) (lf 123159127523406) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 6241853525) (lf 3391773)) (node (lf 97317584773263) (lf 12282388647) (lf 14698561690) (lf 3277139)) (node (lf 87421711769747) (lf 1679561) (lf 62129454243881) (lf 3187075)) (node (lf 352291) (lf 6241755211) (lf 1666395090623021106) (lf 10604027934))) (node (node (node (lf 1138699) (lf 14630559834) (lf 1138699) (lf 1138699)) (lf 925745) (lf 12617996332616565440534) (lf 3162411)) (node (lf 14161207443) (lf 33539064487979) (lf 6376087583) (lf 3342685)) (node (lf 8043618172539877081226) (lf 127007486189767) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 98967590600866) (lf 12322848423588720590862) (lf 136905641320629) (lf 14631067738))) (node (node (node (lf 15944059559947) (lf 16643981413) (lf 15944059559947) (lf 15944059559947)) (lf 63225475784723) (lf 66526426882121) (lf 3391803)) (node (lf 47832446984211) (lf 12550758555) (lf 1859683) (lf 3211625)) (node (lf 10551960966121102950414) (lf 5973352521) (lf 13429720636300764741676) (lf 13825064984)) (node (lf 401449) (lf 62128917192777) (lf 136905574121688) (lf 113261912113206))) (node (node (lf 43432789794827) (lf 434227) (lf 1117015867454570708) (lf 3162439)) (node (lf 5972893705) (lf 1499295) (lf 56631493189671) (lf 3457393)) (node (lf 6509830175) (lf 99740291233316286277107722) (lf 13577380161132188991568) (lf 119857237147676)) (node (lf 58827831861259) (lf 120410953392339) (lf 3187075) (lf 126456320278586))))) (node (node (node (node (node (lf 286727) (lf 13825065027) (lf 286727) (lf 286727)) (lf 1417261) (lf 133605361377491) (lf 3326211)) (node (lf 5301854223) (lf 958517) (lf 51133398278219) (lf 3244363)) (node (lf 50029859676187) (lf 401441) (lf 128108608643271) (lf 3424627)) (node (lf 53328528744465) (lf 120410282221707) (lf 132506990739632) (lf 133051376877596))) (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 3288686607) (lf 16443416787) (lf 3490079)) (node (lf 792721505079361672) (lf 450601) (lf 53332555817037) (lf 3473751)) (node (lf 120407060603019) (lf 47834058006599) (lf 136905372803303) (lf 3408255)) (node (lf 1466531) (lf 7315628109) (lf 134156727894226) (lf 136350046027806))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 7583703081) (lf 118761685926086) (lf 3457327)) (node (lf 116560313360530) (lf 1414163272303001642) (lf 53332555800657) (lf 3514795)) (node (lf 103914654638235) (lf 127008023109831) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 6912663591) (lf 13893189774) (lf 16443416757) (lf 15436374118))) (node (node (node (lf 112710479126669) (lf 131957099724906) (lf 112710479126669) (lf 112710479126669)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 4094124061) (lf 133606435250403) (lf 3441003)) (node (lf 10671546511) (lf 13490512009) (lf 15906726093) (lf 15435874328)) (node (lf 11879653513) (lf 50033618231379) (lf 1933500) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 981902380739747986) (lf 3514795)) (node (lf 113809185431687) (lf 12685058197) (lf 12765570287955625001034) (lf 3457359)) (node (lf 32437673615379) (lf 680003) (lf 127558852821158) (lf 3277173)) (node (lf 123705863954589) (lf 129206509461643) (lf 1990771) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 166029477363726) (lf 1761367) (lf 3227941)) (node (lf 5570224147) (lf 434201) (lf 12839352759550854397980) (lf 3391835)) (node (lf 120407194820747) (lf 47834057990151) (lf 136904835915945) (lf 3539327)) (node (lf 10773348927599370633250) (lf 129756131049612) (lf 2007157) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 97318323159184) (lf 118211594469526) (lf 3277107)) (node (lf 47830433718291) (lf 12685107379) (lf 106390194929471084095537232) (lf 3342691)) (node (lf 846764701413179532) (lf 963883583378350214) (lf 129758144512202) (lf 10469212184)) (node (lf 127005875298439) (lf 62127843434573) (lf 8121032793) (lf 16107462768))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 123709622509769) (lf 3522881)) (node (lf 118209782210711) (lf 12685107373) (lf 827491) (lf 3178861)) (node (lf 2214846493) (lf 50033081294923) (lf 16175177901) (lf 16643981336)) (node (lf 1400875) (lf 63228026216531) (lf 8658034801) (lf 136351656640566)))) (node (node (node (node (lf 89070240874630) (lf 16643981379) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 5973385299) (lf 3211543)) (node (lf 711647915559436422) (lf 3691405335) (lf 120410684874907) (lf 3211601)) (node (lf 50031738740763) (lf 827469) (lf 1908841) (lf 3375481)) (node (lf 123156108132508) (lf 1053962173263995018) (lf 1666395641519816786) (lf 117658348077086))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 401453) (lf 12617996333166656897094) (lf 3162407)) (node (lf 10403094675) (lf 991257) (lf 6510338079) (lf 3178845)) (node (lf 6862900449933387776138) (lf 98531217785703672605851654) (lf 136904835670185) (lf 100065222246416)) (node (lf 1417385) (lf 44535523106831) (lf 13724918087123332661300) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 15704342629) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 53332287348809) (lf 3211577)) (node (lf 47832447000599) (lf 103916399648923) (lf 1843416) (lf 3457383)) (node (lf 17044242358287) (lf 5436416071) (lf 1941613) (lf 12214255640)) (node (lf 3288670247) (lf 53331750412305) (lf 16712106216) (lf 16644333688))) (node (node (lf 43432789811215) (lf 8929043885775664726162) (lf 136904298930377) (lf 3227973)) (node (lf 963870385950048390) (lf 851282596235411612) (lf 1892455) (lf 3285391)) (node (lf 53328528793625) (lf 58829979607051) (lf 62129722695761) (lf 102265050841116)) (node (lf 3959775243) (lf 102157552558725185994768402) (lf 1056881) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 13825253454) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 7852466261) (lf 3359007)) (node (lf 720655664502898824) (lf 12282388631) (lf 14698496154) (lf 3342675)) (node (lf 87421711769739) (lf 1745097) (lf 66527500755017) (lf 3219847)) (node (lf 417827) (lf 7315497035) (lf 134706483716307) (lf 126454441230366))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 7583703057) (lf 119311441748167) (lf 3309867)) (node (lf 12013756563) (lf 33539064487963) (lf 6376054863) (lf 3318163)) (node (lf 1286173) (lf 113812943986823) (lf 1117024664621220008) (lf 117657408552976)) (node (lf 1368103) (lf 12322848423038629232654) (lf 16443662549) (lf 15033172003))) (node (node (node (lf 24740957921293) (lf 128658296356966) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 66526426882073) (lf 3473723)) (node (lf 30238650327047) (lf 846779546229620890) (lf 63229100089443) (lf 3309929)) (node (lf 88521357615247) (lf 7047094345) (lf 13429734148748914294828) (lf 14362001432)) (node (lf 7046832169) (lf 53331750363153) (lf 16443613373) (lf 117659958689846))) (node (node (lf 5301723147) (lf 4094074931) (lf 1117012018962530504) (lf 3211591)) (node (lf 1269787) (lf 12483739806) (lf 1612345848116297798) (lf 3482023)) (node (lf 2214830105) (lf 120410416455883) (lf 13577380161132188991536) (lf 123155772080156)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3195139) (lf 128655343566906))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001475) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 120410953375891) (lf 3350935)) (node (lf 87420906365067) (lf 7852236853) (lf 51133398278171) (lf 3293515)) (node (lf 32437539397651) (lf 1441222253529661472) (lf 128108608643239) (lf 3473779)) (node (lf 6509830169) (lf 129206375243915) (lf 16175169712) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 136353267253326) (lf 13355786375) (lf 13355786375)) (lf 3288653839) (lf 14295916693) (lf 3522847)) (node (lf 1204243) (lf 450585) (lf 53332555816989) (lf 3490135)) (node (lf 120409073885339) (lf 56630151028807) (lf 132506789404873) (lf 3441023)) (node (lf 1859747) (lf 15906480331) (lf 134156727894194) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 7583703057) (lf 972895731106496662) (lf 3506479)) (node (lf 116560313417877) (lf 1414163272303001626) (lf 53332555800609) (lf 3539297)) (node (lf 720662262378037388) (lf 118211393151111) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 6912532487) (lf 13893157006) (lf 1117027414004367540) (lf 15704342563))) (node (node (node (lf 112711552868493) (lf 133056611369066) (lf 112711552868493) (lf 112711552868493)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3375425)) (node (lf 118208171532435) (lf 4094009373) (lf 128658297348258) (lf 3457387)) (node (lf 720663361889681550) (lf 15638143177) (lf 15906726061) (lf 15704342552)) (node (lf 15637815465) (lf 63227757764691) (lf 16376496316) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 15704342595) (lf 1204363) (lf 1204363)) (lf 3288702989) (lf 1089988771796639890) (lf 3547567)) (node (lf 113810124972175) (lf 16443220149) (lf 12765570287955625000986) (lf 3490127)) (node (lf 50029859659795) (lf 811075) (lf 1044962122311188646) (lf 3309941)) (node (lf 123705863954577) (lf 129207314768011) (lf 64329148555347) (lf 102265185058846))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 166029477330958) (lf 48934106587159) (lf 3260709)) (node (lf 3422773267) (lf 991285) (lf 6510338139) (lf 3440987)) (node (lf 120409073901723) (lf 56630151012359) (lf 136905372803273) (lf 9663873040)) (node (lf 1384611) (lf 1695823) (lf 66528306159701) (lf 1335363))) (node (node (node (lf 10403045515) (lf 133055940280416) (lf 10403045515) (lf 10403045515)) (lf 131953275011240) (lf 1777753) (lf 3309875)) (node (lf 17044108140551) (lf 12685107371) (lf 106390194929471084095537184) (lf 3359079)) (node (lf 1302559) (lf 1035941177416278150) (lf 129758144512170) (lf 10603446296)) (node (lf 819747502366670982) (lf 53331750412361) (lf 13872528070710125199448) (lf 16241279011))) (node (node (node (lf 17043571204107) (lf 136355683172466) (lf 17043571204107) (lf 17043571204107)) (lf 133602945163411) (lf 136904298930391) (lf 3547567)) (node (lf 118209782145159) (lf 12685107357) (lf 860261) (lf 3244397)) (node (lf 53328528793629) (lf 58829174317131) (lf 15906480301) (lf 86871887822876)) (node (lf 3959791659) (lf 50033618214931) (lf 8658034785) (lf 12482797626)))) (node (node (node (node (lf 1105927) (lf 117661569302606) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 6241820755) (lf 3277079)) (node (lf 44533509398543) (lf 3691307031) (lf 14698561738) (lf 3244369)) (node (lf 50031738707987) (lf 827477) (lf 66528037642343) (lf 3424633)) (node (lf 1335331) (lf 1679437) (lf 1666395641519816754) (lf 119857371365406))) (node (node (node (lf 109960827576454) (lf 136353804124246) (lf 109960827576454) (lf 109960827576454)) (lf 401449) (lf 12617996333166656897046) (lf 3211559)) (node (lf 10403111059) (lf 11511308763640348606488) (lf 6376087639) (lf 3195229)) (node (lf 8043618172539944263826) (lf 98531217821732469624815622) (lf 1117024664621465800) (lf 102264245534736)) (node (lf 1482921) (lf 12322848423588720623686) (lf 16712114419) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 16107044965) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 66526963769431) (lf 3309881)) (node (lf 30238650327059) (lf 12550824107) (lf 15101264032) (lf 3506535)) (node (lf 10551960966121102983190) (lf 5973286983) (lf 62129722712141) (lf 12482723864)) (node (lf 335911) (lf 62127843434513) (lf 16712106200) (lf 102266795671606))) (node (node (lf 5301739535) (lf 8929061900174174208146) (lf 9150593986187843240136) (lf 3293509)) (node (lf 1677910037) (lf 1532087) (lf 57731273482279) (lf 3375473)) (node (lf 2214846481) (lf 99739700883462732043010058) (lf 62129722695729) (lf 113260167282716)) (node (lf 7181131819) (lf 102158438002440724053245970) (lf 1056865) (lf 123157785346106)))) (node (node (node (node (lf 2617434119) (lf 126457662455886) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 5973385237) (lf 3408159)) (node (lf 792713258540826760) (lf 12282290327) (lf 120410617757850) (lf 3359063)) (node (lf 120407194837147) (lf 1745101) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 811043) (lf 6241787981) (lf 134706483716275) (lf 128653464518686))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 3288702993) (lf 119311441748119) (lf 3359023)) (node (lf 14161240211) (lf 33539064422427) (lf 6376054815) (lf 3375457)) (node (lf 85835946946058649289785356) (lf 127008023060679) (lf 1925227) (lf 119856431841296)) (node (lf 3691323431) (lf 113813078204559) (lf 16443662517) (lf 15033720928))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 66526963769429) (lf 3506491)) (node (lf 47830836371463) (lf 1548349) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 10805829787) (lf 7047159881) (lf 16175177963) (lf 14630469656)) (node (lf 860201) (lf 62128917192721) (lf 1999084) (lf 119858981978166))) (node (node (lf 2080497671) (lf 7852171315) (lf 1117015867454570696) (lf 3293511)) (node (lf 17044376608787) (lf 499761) (lf 1612345848116297766) (lf 3506545)) (node (lf 53328528777241) (lf 129206509478091) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 129204227498123) (lf 133605361361107) (lf 3227907) (lf 131953878499386))))) (node (node (node (node (node (lf 1138823) (lf 14630469699) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 133605092909203) (lf 3449251)) (node (lf 113809185431691) (lf 12685058227) (lf 51133398212635) (lf 3342667)) (node (lf 32437539397643) (lf 581699) (lf 127008828350631) (lf 3506547)) (node (lf 6509830161) (lf 129207314800843) (lf 16175136944) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 119861129461846) (lf 10134610055) (lf 10134610055)) (lf 2886000655) (lf 16443449557) (lf 3178789)) (node (lf 1812127763) (lf 991287) (lf 53332555767837) (lf 3539287)) (node (lf 102815008776339) (lf 56630687899719) (lf 132506789404841) (lf 3473791)) (node (lf 368681) (lf 13758980237) (lf 134156727763122) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 118761685926038) (lf 3522863)) (node (lf 1237015) (lf 1414163272302936090) (lf 53332555735073) (lf 3162467)) (node (lf 846764701413228684) (lf 127007486173319) (lf 130307900334283) (lf 133050571571216)) (node (lf 88859811120682653817520134) (lf 113813011087502) (lf 2039929) (lf 15704809578))) (node (node (node (lf 918828891648401546) (lf 136355146301546) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 123709622509781) (lf 3473729)) (node (lf 118209782145171) (lf 11658617006051033448476) (lf 133056343859362) (lf 3506539)) (node (lf 1318945) (lf 15638012041) (lf 130307900154029) (lf 16107044888)) (node (lf 15637749897) (lf 63228026200147) (lf 1056863) (lf 131953610063926)))) (node (node (node (node (lf 1335435) (lf 16107044931) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 1089990970819895442) (lf 3383707)) (node (lf 113810124955787) (lf 1499191) (lf 12765570287955624935450) (lf 3539279)) (node (lf 32437673615371) (lf 630857) (lf 127558852591782) (lf 3342709)) (node (lf 123705863938193) (lf 981897982156300426) (lf 64329148424243) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 128657222615126) (lf 13355901063) (lf 13355901063)) (lf 166029074677774) (lf 48934106488855) (lf 3309861)) (node (lf 5570256915) (lf 335897) (lf 6510338135) (lf 3473755)) (node (lf 120409073868947) (lf 56630687883271) (lf 136905372803241) (lf 86871082516496)) (node (lf 1417379) (lf 44535523139655) (lf 66528306159669) (lf 13825064995))) (node (node (node (lf 11476787339) (lf 136354475212896) (lf 11476787339) (lf 11476787339)) (lf 131953275011216) (lf 53332287348821) (lf 3424567)) (node (lf 30238650343447) (lf 12685107355) (lf 106390194929471084095471648) (lf 3408231)) (node (lf 18144022454287) (lf 1035945575462789254) (lf 129758144315562) (lf 286744)) (node (lf 1035920284480454790) (lf 62127843434569) (lf 136905641238745) (lf 16241680498))) (node (node (lf 17043571204103) (lf 133603213598867) (lf 136903762043081) (lf 3178821)) (node (lf 819742003734659206) (lf 12685058205) (lf 893029) (lf 3309933)) (node (lf 18144022437905) (lf 58829979639883) (lf 1080994218401956012) (lf 10940022812)) (node (lf 7181017131) (lf 63227757748243) (lf 1056889) (lf 113262180548666)))) (node (node (node (node (lf 1543626759) (lf 119860592590926) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 7852433491) (lf 3375389)) (node (lf 82209907429036952849072136) (lf 1396146124410372118) (lf 120410617757850) (lf 3162451)) (node (lf 50031738707979) (lf 11953940565911115726914) (lf 62129454243913) (lf 3449251)) (node (lf 319523) (lf 5436448843) (lf 1666395641519685682) (lf 123155906297886))) (node (node (node (lf 109962438189190) (lf 123159932829786) (lf 109962438189190) (lf 109962438189190)) (lf 401425) (lf 12617996333166656798742) (lf 3309863)) (node (lf 12013723795) (lf 1531963) (lf 6376087631) (lf 3244381)) (node (lf 8043618172539944263818) (lf 118211393167559) (lf 1080992019110232232) (lf 9664225296)) (node (lf 1482925) (lf 12322848423588720623630) (lf 136905641320661) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 53332287348761) (lf 3359035)) (node (lf 47830836371475) (lf 12550824091) (lf 1843360) (lf 3178857)) (node (lf 10551960966121102983182) (lf 7047028807) (lf 62129722712109) (lf 548888)) (node (lf 7046766631) (lf 62128917192781) (lf 16712007896) (lf 12214362166))) (node (node (lf 2080497675) (lf 1482805) (lf 1008925627905638600) (lf 3342661)) (node (lf 5972893719) (lf 1532063) (lf 57731273252903) (lf 3441009)) (node (lf 53328528793617) (lf 99740291179273090748661770) (lf 62129722499121) (lf 117658213859356)) (node (lf 7181000715) (lf 102158438020455122562727954) (lf 3162371) (lf 12483076154)))) (node (node (node (node (lf 4764917767) (lf 128656685744206) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 7852499029) (lf 3440927)) (node (lf 792721505079378060) (lf 100617260679318) (lf 120410617757850) (lf 3408215)) (node (lf 102814874558611) (lf 14228750536) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 1368227) (lf 7315529805) (lf 134706483585203) (lf 131951999451166))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 7583703085) (lf 119311441649815) (lf 3408175)) (node (lf 14161436819) (lf 32439015923739) (lf 6375989279) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 118210990497927) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 6912548903) (lf 13893189830) (lf 16712114389) (lf 1335397))) (node (node (node (lf 112709673787531) (lf 133056342933606) (lf 112709673787531) (lf 112709673787531)) (lf 63225610002451) (lf 53332287332377) (lf 3522875)) (node (lf 47832447049751) (lf 4094124085) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 10805829775) (lf 14564270279) (lf 132507057873101) (lf 15033171992)) (node (lf 11879653543) (lf 101553901283135817486237712) (lf 16376496316) (lf 123157516910646))) (node (node (lf 43432789794823) (lf 499765) (lf 1117015867454554312) (lf 3342663)) (node (lf 17044376608779) (lf 4094042145) (lf 1612345848116068390) (lf 3539313)) (node (lf 6509830173) (lf 113813212455051) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 129205167022219) (lf 120410819158163) (lf 3260675) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1562437c4030885 0x12c41da487189de 0xc3427d487387a2 0x67427e4875860e) (w 0x8e42bf4877832e 0x1b3639086cc90f3 0x199430dc7210c35 0x211c28a884e90f7)) (q (w 0x21fe390866490fb 0x21ac42584650ecd 0x220e08981549103 0x1e8c40084ad02f2) (w 0x183433548859086 0x221e38b87148cd7 0x1c5638a87170ded 0x1422444c1130fe9))) (q (q (w 0x1c8431e488b89c6 0x5e425984d0911b 0x224628a85cc911f 0x17a2449c61b0d79) (w 0x1c7a307c60f0e3e 0x17a435e88958e42 0x1c4a44cc4d1112f 0x145444884fb0d9a)) (q (w 0x195e39086568d9b 0x1404369c6090da5 0x17a444a87129137 0x21fc31e48959122) (w 0x22761c384948c7b 0xf1244fc1e10a75 0x183431248a1804e 0x229638886ec9147)))) (q (q (q (w 0x229e0d585590c56 0xc5c2ac88a50ce5 0x22960e182288ab3 0x1bd2454c2b30ec5) (w 0x12943c048ab911a 0x1ca42f448ad907e 0x17a4306872a915f 0x1bec31046258c4a)) (q (w 0xb8c3c048b18c86 0x22d6068875c9167 0x134245bc3210789 0x55a0c1c3dd0306) (w 0x22ee0bc88b98226 0x1e5245ec04d0935 0x1e5a45fc4ad0966 0x22fe45f88370972))) (q (q (w 0x1e34460c1f50455 0x5e40ba873e9187 0x200422a8898918b 0x15fa463c7f10fea) (w 0x1bd426885cb8b96 0x9bc00948c98d7a 0x1c6432448cb8346 0x19260d582650c4e)) (q (w 0x1992466c8b102ad 0x15742c048cf8cae 0x234e2da85a691a3 0x4a46ac52d0ba1) (w 0x1b0c36048d78f6a 0x1a2a46dc66911b3 0x17d43cb468b8df6 0x237e2fa875e91bb))))) (q (q (q (q (w 0x1914346c6c30d19 0x181e303864e91c3 0x1e52327c893099d 0x1c8435448e3896a) (w 0x1c7432c46a98d7a 0x1fd2473c61d11cb 0x17d441b48e98bea 0x1ee63dc801291d7)) (q (w 0x4a476c7bd0025 0x181433b47ab8f56 0xefa477c631062e 0x1c942f448f18686) (w 0x23ce1bd849a8e4b 0x190a46dc8db0609 0x12ec41448f58c12 0x3409a48f78962))) (q (q (w 0x12f440a4135826e 0x12ec3c941378f22 0x1a8209bc137097e 0x23e630f86a18e2e) (w 0x1c8434e48fb886e 0x15fc30686fe8d3b 0x1e9e3d3801291fb 0x17a432186fb0e4d)) (q (w 0x191a47fc22d0c87 0x11543f549018c1a 0x188a481c7df0fb6 0xa9c427460b8c16) (w 0x1c6c31446238fbe 0x6e2329c1ab0ca6 0x19bc18b47b58f6a 0x6ac3028630920b)))) (q (q (q (w 0xc5c14086770c0b 0x18c61c4849a8503 0x1752483c0b90931 0x12bc3cb49098b6a) (w 0x12bc3f8490b897a 0x1014223490d8fea 0x24462b48580921f 0x1532489c5b50b49)) (q (w 0x1c84344491589c6 0x1c7435546898d7a 0x1e8a48cc69f122f 0x17bc41a491b8bde) (w 0x247e3458620923b 0x248641885231059 0x248e2f585f1109d 0x213a492c5690b09))) (q (q (w 0x143a493c5f50bde 0x14404949298a4e 0x562495c3c5077e 0x238c3c9492d91f6) (w 0x12f425c882691c7 0xe2424a48e391c6 0x24c61f5883a925f 0x17a4182887f0e3d)) (q (w 0x1e0c17187fe8e3f 0x1e8c25c884290ff 0x1e8c25f88249267 0x1e8c25e8834926b) (w 0x216432982b4926f 0x1ec63d880128ca7 0x242c41484b30f25 0x211c259879a9217)))))) (q (q (q (q (q (w 0x24ee26d879c9273 0x136c424493d8f42 0x24f4259884d127f 0x1ef425987889283) (w 0x73e0cf81ce8f7b 0x250e0ef81e10b0d 0x562394c6c30e51 0x17b443549458c4a)) (q (w 0x161a491c9231096 0x182437c494786ca 0x1542a784e89293 0x85410e854e9297) (w 0x1b7e39086de929b 0x15ea390c3470789 0x1c5c381494f9156 0x254e1fc831e92a3))) (q (q (w 0x17da4aac1850eb5 0x1431389578e32 0x7bc0fb89598356 0x1c0638e870092b7) (w 0xc124aec1f5045d 0xa9c433495f8cca 0x258e152875a92c3 0x18f6115863d0609)) (q (w 0x17de2fc85f70009 0xc122fcc02f0789 0x1c7431f4965919e 0x1d6a32cc65912cf) (w 0xa9c3b549698566 0x233c163496b854a 0x25b60fa8800919f 0x25be42684b11045)))) (q (q (q (w 0x25c63ef84b10fb1 0x1d324b9c12d0931 0x183432f49758552 0x197e0e185008c1b) (w 0x1542273c1a509cd 0xf1a4bbc05300aa 0x1442a84979870e 0x12bc40a497b809e)) (q (w 0x15742a6497d9032 0x1826304866692ff 0x260625884b30f21 0x260440c84bf0f2d) (w 0x260e45f83871303 0x1be24c2c5ab0bb9 0xb742f046098c12 0x261e2ae85dc8df3))) (q (q (w 0x26263a684b30ebd 0x262e3ef84b30f15 0x25f24c6c2a50ebd 0x253c11548f791ee) (w 0x1ef63de8012929f 0x26124bec4270b89 0x17824c7c5930aa6 0x4bc24c49918b56)) (q (w 0x2124259879c9327 0x265e37d86e4932b 0xa342ee49998cb6 0x7d42a1499b8bc6) (w 0x267e4cc82c6933b 0x1c7437049a18a86 0xb1c4cc85409347 0x2696211840c9333))))) (q (q (q (q (w 0x178a4d3c4db0a89 0x26ae16e89a98aa6 0x14fc38187170dc5 0x183416147038b26) (w 0x26be2928580935b 0x1b82455c8ab0455 0x154c29f46e192ce 0x26c6118858692cf)) (q (w 0x1a0234bc7190d2d 0x16fc2f046818e32 0x8e411b87449367 0x26de19c83c4936b) (w 0x111c19b8467063d 0xd7c1a649b98896 0x11224ddc44b088e 0x127a4dec46b066e))) (q (q (w 0x1c5c36849bf8806 0x1c5e1a183c68da3 0xefa4e0c04d0785 0xd7c22349c3866e) (w 0x16140f28538938b 0x11ac18f45398b02 0x86417949c788ce 0x272e1a2844a9393)) (q (w 0xc7a4e6c18b09ad 0xd7c18f49cf88e6 0x9440d9824e93a3 0x93e4c7853e8367) (w 0x150a128c5130bad 0x22ac2be49d3932e 0x191e47e86469157 0x19ba3a8c7510025)))) (q (q (q (w 0x19be18b800512ae 0x23f612a825b12b1 0x174a0d6c1ad0025 0x23bc0d549578a26) (w 0x1626118858891df 0x17724eac2dd0bc5 0x12d43ae49d7884e 0x12c442449d98eb6)) (q (w 0x2e407949db903e 0x277e1af834a93bb 0x134246dc8db0999 0x1b0c37e49e187ba) (w 0x278e20184468dfb 0x12624f2c3810935 0xe1c1df49e787fa 0x27164e2844a93d3))) (q (q (w 0x12524f5c0710e65 0xb4c09949ed8806 0x3440aa42d38176 0x9ac2d449ef897a) (w 0x27c638e861c84d7 0x1c8a4f9c8970999 0x17a424589f5922e 0xdac1b8866e93ef)) (q (w 0x27ee27185a293f3 0x1772473c8e7058d 0xe424fec5e1043a 0x27fe24c849500aa) (w 0x2806144859f0b89 0x280e2a282bf0b31 0x281628985ab0b99 0x281e0128363006d))))))) (q (q (q (q (q (q (w 0x1aaa504c5230b0d 0xf8c33746ab93e2 0x1c9c2f449f187da 0x8c428985868e4f) (w 0x273e23889ce9417 0x28361b78103091d 0x283e35886c3115d 0x122c37286fb0d5d)) (q (w 0x1342357c36f0a8a 0x1cc1e981571126 0x1bee08081548dcb 0x27bc068845711f5) (w 0xc7c1fc838e9127 0x27c01180369423 0xd0c22540238146 0xf14014892a9427))) (q (q (w 0x270602a89c0942b 0x133250bc0d10ebd 0x1a1a354c48d0d52 0x141bb86030cc6) (w 0x286e2b1854a9433 0x2341e24a1d86fa 0x1b0637e86c0943f 0x1bf628b83d90af1)) (q (w 0x288626886890769 0x288e21a88f902b1 0x552512c3d10af1 0x149c28548fb91f6) (w 0xf342684a278392 0x28ae0ef81ce9453 0x10dc2f487290d49 0x28b631288828e53)))) (q (q (q (w 0xc5a391c7230bd1 0x16ec2d146778cee 0x28c614d8446945f 0x1a92519c62502a9) (w 0x37c39446a58d86 0x7fe0ff88ca8e53 0xb2451ac60d0e55 0x19b43284a378bd2)) (q (w 0x110c01784468ca3 0x28ee0c289f29473 0x28f61e1802b077d 0x272c1a28027078d) (w 0x29060b384d6947f 0x290e51c834d0885 0x29161df8a3d069d 0x1752523c3d10af9))) (q (q (w 0x11b42694a4988da 0x29362b1831e9497 0x13ea527c0df02a9 0x14ac2eb4a518a2a) (w 0x14ac0e4850a94a7 0x16e413385a494ab 0x19ce339831694af 0x142428580310695)) (q (w 0x296e1a3851094b3 0x227e284889f0a21 0x177252ec5230ba1 0xda42a74a5f8b6a) (w 0xe0424a4a6183d6 0x299608982c894c7 0x14da533c37d1489 0x99c2d3453783c2))))) (q (q (q (q (w 0x44c2474a698b72 0xc8423f844294d7 0x19d633a831694db 0x13ec28081d70a41) (w 0x1ac636186b083af 0x1b0e1628a350bd1 0x15342a58057071d 0x29be2dd85dc946b)) (q (w 0x27d62f489f50919 0x802538c32910e5 0x110a168c2d1042a 0x148c2c04a738686) (w 0x29de039815694eb 0x9d2272c1a509c9 0x67c0e642758346 0x13a60d284e8839b))) (q (q (w 0x802139c1a304e5 0x68c13842018342 0xb460d182d084e3 0x1472448c5eb1121) (w 0x13c42d8451d89da 0x223e2fa888e8b63 0xde219ac3070669 0xc241bb43798612)) (q (w 0xdd6184837486ef 0x147a0fdc19903f5 0x13b4290451f89da 0x16ce27885b28a43) (w 0x98a132c19b04c9 0x13bc2ad42638336 0xfde18583f68ab7 0xfd21f9c30b07e5)))) (q (q (q (w 0x65c0e343f58616 0xcce1838332838f 0x137a198c3070661 0x67426e44df833a) (w 0x13860ce84e089bb 0x60a441c4b91105 0x17ac36641838be2 0x27862f889e08d9b)) (q (w 0x192245dc4b31175 0x1f4432946498336 0x28661848a188ca7 0x256a4a5c1a51295) (w 0xc244fc495b8332 0x236e2fa88da93f3 0x1b92510c4b11441 0x12cc44946e5897e))) (q (q (w 0x27c618589f09127 0x2322354c4ad0d51 0x180400248c98bde 0x180e30180048c03) (w 0x122fdc5fb0009 0x17fc00245fd8bfa 0x17fe31381aa800b 0x6aa313c6290355)) (q (w 0x18b40d546298c56 0x6ae31781aa8c57 0x17a218bc671062d 0x1c7430c45e98e56) (w 0x184633686108c33 0x19e2316c7190d8d 0x1c64319462f8e32 0x18e638c86388c67)))))) (q (q (q (q (q (w 0x17ea336c71b0d69 0x1c6c31345fb8e36 0xc5e38d83168c4f 0x18a22fec7110bf9) (w 0x1c4433946298e22 0x1637980048ce3 0x19f2315c6f30c55 0x1aec34246738d76)) (q (w 0x180635d86008cf3 0x180a33ac6bb0ce9 0x67c00946038cc6 0x6c60d88012833f) (w 0x4a0d2c1a50025 0x6840094195832a 0x68e0d180128343 0x4a0d7c1af0025))) (q (q (w 0x1efc00946638f5a 0x1a163c480128cfb 0x4a35ac7c30025 0x1f2c00946bb8f9e) (w 0x1bce3b780128d8f 0x4a388c7d30025 0x1cc400947198f8e 0x2e00581b88027)) (q (w 0x6e2007c00f0371 0xc3426f40118022 0x137618684dc8373 0x6e226fc30d09c1) (w 0x13ac26e41b989d6 0x137e27584de89bb 0x293a270c4231401 0x14c4a5471b897a)))) (q (q (q (w 0x5de0bb86e48e3b 0x1ca2372c1731125 0x24344634729897a 0x116422886748e57) (w 0x1dbe19083be8e63 0x68a3c4c3fd145d 0x16923d6c00f0016 0x17723dfc40b017e)) (q (w 0x15a429c47c38ad2 0xc14304857c8f8f 0x1f2e1c1849a8c13 0x16a23e7c37b1489) (w 0x55a3e9c5a50846 0x15f2449c3bb123e 0x1441c948c7848a 0x252e1e283bf121b))) (q (q (w 0x17742f0821d0add 0x293e11c857c9403 0x56406e80d70c05 0x29ee05c840a94f3) (w 0x1a6a53ec18f09ad 0xac43244a7f8c06 0x2a0e1d285e29503 0x178c29382190495)) (q (w 0x2a162b485810b0a 0x3ec543c3e10931 0x2a2e203844a9513 0x2442546c3490895) (w 0xfc44fc4a8f8a46 0x1c1a783c49523 0x2a561c98a9380a2 0xb7438f4a97948a))))) (q (q (q (q (w 0x2a6e17685e09533 0x28d254ec5ab0b25 0x265c3514a9f8aba 0xca426d84330a7e) (w 0x22da550c3eb06de 0x19fc19948b780d6 0x16fc5004aa38c06 0x2a9e07d849a954b)) (q (w 0x16fc2ee4aa986d2 0x2ab61f084469557 0x1712557c28d0bc5 0x25443564ab1851a) (w 0x2ad6015844a9567 0x178a55bc5130b01 0x156a558c5dd1562 0x236a55cc53f0412))) (q (q (w 0xdbc4fb4abb82fe 0x14760ee851c93ef 0x1bc255ec31d08fd 0x109c5584abf8c0a) (w 0x2b0e2a98ac18bba 0x112422180b9081d 0x2b1e2928508958b 0xcf45624ac9867a)) (q (w 0xc6c5584acb8636 0x2b3e19e8508959b 0x1442568c3610b01 0xeea569c3490396) (w 0x2b561958437002e 0x16c256bc4e30a95 0xfec2d145b18506 0x2b6e0e4850e95b3)))) (q (q (q (w 0x173256cc5bb15b1 0x16f42d245b18b62 0x15a44ff4add84ce 0xe641da4adf8aba) (w 0xc842844ae1873a 0x10dc05583f695c7 0xe941c84ae58866 0x2ba61c6849a95cf)) (q (w 0x14742e64aeb8246 0x2bb614982628a3b 0x1ade33886b70955 0x16542c980b107e5) (w 0x157c1c0854a87e7 0xed401f837895df 0x3b45464af18772 0x11fe1af847e951b))) (q (q (w 0x39c2d3844b084e 0xe8c1cc853e95e7 0x2bde30286dc95eb 0x14944e2829d0a1d) (w 0x8541004af9867a 0x126c029855095f7 0x142a57fc38d15fb 0x13ea580c51106c2)) (q (w 0xb8c55d4ab7956e 0x2c0e1a484489577 0x2af2582c33f063d 0x2b442214abd8632) (w 0x2c261b288d0960f 0x1032583c55d160e 0x298c585c49b017a 0x102a586c31d0702)))))))) (q (q (q (q (q (q (q (w 0x10ca587c38f001a 0x31c5564b118652 0x2c561f085969627 0x2ac258bc3690935) (w 0xe4424d4b198ad2 0x27fc206800d017a 0x225e44b84ce9637 0x73258ec2610b2d)) (q (w 0xda41274b1f8062 0x93e24c849b07c2 0x2c7e2858b1f0a11 0x2c8619e846f0891) (w 0xc7a591c44d0ba9 0x157c2c04b258702 0xfbc06b8438964f 0x2cae2af854a9653))) (q (q (w 0x2cb62378469063d 0x15442b380530401 0x14a428445678a96 0x2b3e2948ace965f) (w 0x2962598c0ed1605 0xb1a599c50906be 0x2c2c24a4b358202 0x15944a685e29617)) (q (w 0x2cde0908498929b 0x174a59cc5230bad 0xe0450d4b3b8b82 0x170417485e09437) (w 0x1fc3018686967b 0x2ca41dc8af100f2 0x25442c94af18652 0xbc42f14b3f8e4a)))) (q (q (q (w 0x14bc2eb4b418aca 0x2a461f38a909687 0x2cb45a2c5630bb9 0xfac5884b478b9e) (w 0x2d262dc85d49623 0x177a5a5c4090b51 0xe9424a4b4d8aa6 0x2d4618e8476969f)) (q (w 0x297c2018b4f1659 0xc7c2b48a5e96a7 0x168a5abc3fd16ab 0xda43b747bf8f7e) (w 0x22742108b0a96b3 0x2d761a1850896b7 0x2d7e1df835f1489 0x8025b0c4211139))) (q (q (w 0xdec5854b63859a 0x2d9e1be831e96cb 0x13ea5b4c2170401 0x11225b5c32109b6) (w 0x1752450c3451142 0x2dbe18f8b6d8b7e 0x2dc6482868106ed 0x164c2cc827d0b65)) (q (w 0x2dd6211889c96e7 0x2d92552caa5063d 0x2aac18f4b65863a 0x10cc00f83329557) (w 0x158c5584b77886a 0xcdc5624b79863e 0x13c1e14b7b8636 0x2df61c58551009f))))) (q (q (q (q (w 0x157458489d708e9 0x2cae1be8b2a96ff 0x2e0611f82430c09 0x19225c1c0df02b1) (w 0xda41e14b8584f2 0x2e2601481cc970f 0xf0a5c5c0bb0931 0x39c2234b8d8716)) (q (w 0x16dc2d14b8f880e 0x2e4e1be83c29723 0x148c47883a50b01 0x2e5e21d83be972b) (w 0x299a5ccc37d077d 0x275c18f4a678632 0x2e762ae8b091737 0xd0c478890d0789))) (q (q (w 0xc6418e8474921b 0x11d61b28474973f 0x98a5d0c3371295 0x19d438642638c96) (w 0x2e8e36084d08c97 0x296a5d2c3ff0931 0x72c2874a5b8396 0x2cde2048b36974f)) (q (w 0x2ea60e583470a1d 0x29ca5d5c421081d 0x2eb61a184490172 0x2ebe05e80b51425) (w 0x2ec62848365113d 0x2cba58cc31d1631 0xa7c17d4b2f8672 0x2ed60ef81cc9767)))) (q (q (q (w 0x174a5dbc64b16e5 0xe941df4bb98a56 0x2ef618e856e9777 0x24a61a381cb1251) (w 0xf12360c6c10afd 0xfac21a4bbf8676 0x2f0e08c81649783 0x288a5e2c3eb0865)) (q (w 0x252a511c0d107d6 0x2f1e18c835f1612 0x17825e4c5c10ba9 0x173c2ee4bcb8b82) (w 0x2f3e2de85e0979b 0x16025e8c60d058d 0x27fa5e9c569179a 0x16025eac31f0842))) (q (q (w 0xe9c0334bd78b9e 0x2f66084848c80cf 0x67a5edc4e3113d 0x11225eec02d0172) (w 0x18e40fd4bdf868a 0x10741404be18bfe 0x4fc0ec820d0742 0x6043a9413f8282)) (q (w 0x112c1de849e8283 0xacc3f5420d880a 0xe8612287e68503 0x1d4a20ec17d0ea5) (w 0x124c1e34be382f6 0xf12249c9cb068a 0xdbc3ee4be5868a 0x2fa6056864897cf)))))) (q (q (q (q (q (w 0x2fae085810f0c05 0x2fb611982350bfd 0x2fbe08681110c01 0x2aea5f8c39f0ab5) (w 0x8d40d54bf3894a 0x3c3d34bf58466 0xa45da4bf78022 0x2fde0058bf6976b)) (q (w 0x2fe621384210b45 0x2fe25fdc0d10ea5 0x10842054bfd89c6 0x300614385e097ff) (w 0x2862601c5030b01 0x2c43244c05807e 0x2d6e1c38b5a980f 0x302624d80bd0929))) (q (q (w 0x24b2605c2ef0bc1 0x2c9c4e7492d81a2 0x29ee2108a7a964f 0x246624889190865) (w 0x11f2606c42708f5 0x16c223cc4790636 0x17d4457447d8c96 0x27c0f18a068c97)) (q (w 0x2cc0a5409b8136 0xd9c01140b3828e 0x178a051c0a303ce 0xc7a0a5c2190436) (w 0x8642c241e386ca 0x3ce00680f2940f 0x303e08184b902ad 0x23cc608c339063d)))) (q (q (q (w 0x305644e84e49827 0x262459682a90f45 0x242c45f898106f6 0x242a60cc4b3182f) (w 0x164a60dc98111e2 0x28f44c04c1d930a 0xc7c1fc8494983f 0x308e05a87bc9843)) (q (w 0x125445f4c25892e 0x17844a88a9c984f 0x26642a082dd0dc6 0xeac3c6855303ea) (w 0x4c61f080fb0262 0x30a64c080870785 0x30ae1a2808b0781 0x309a55bc6d3156d))) (q (q (w 0x309e48588bf080a 0x30ac6138c290f79 0xf12613c9811216 0x26a614c3450116) (w 0x14e410e80690326 0x111c59684270bc2 0xd0c20280b50242 0xdec1e28337063e)) (q (w 0xe244858c290f7a 0x12644c088bf184e 0xe2461487bd080a 0x22fc4858981184e) (w 0x112c05a84989857 0x1ef42028c2b077a 0x309c1c4890b1852 0x110a1dec981117e))))) (q (q (q (q (w 0x305e613890b182e 0x242c07380ed0f79 0x30ac60b898a9857 0x22fc61383890896) (w 0x305e4858981066e 0x1ef2616cc2b1315 0x242c60b84051852 0x309c4c088bf0712)) (q (w 0x112c60c8c2c982f 0x22fc1c4890b0886 0x7d42a24c2d9302 0x145427d86cf1346) (w 0x13cc2728ad91282 0x1e6a617c90b132a 0x11a43d18c2f0686 0x2d44c984470f1a))) (q (q (w 0x30b419083450f7a 0x305c18f83f90932 0x260c1b487971216 0x22fc613838906f6) (w 0xef61de879f1302 0x309260bc6d109f9 0x22fc4c0890b147e 0xf1c0268496947f)) (q (w 0x2df43de44978712 0x27a44c0890b068a 0x2274202840309ce 0x309645f89811216) (w 0x307c45ec8bd0f79 0x22fc2028981078e 0x18a43414c1f9216 0x126c0238130984f)))) (q (q (q (w 0x100c4a087a1132a 0xd143de84f3184a 0x307c19b831f080a 0x22fc48583f91302) (w 0x307e15987a28263 0x1ef44c488a108de 0x4c41bd8389063e 0x2604485840507f2)) (q (w 0x308c2234131917e 0x12646168c19068a 0x2604485892f092a 0x9c4954c19917e) (w 0x30be19b89c5078a 0x1db42a982e31331 0x1e3409089d703ea 0xbd43de8941088e))) (q (q (w 0x262c1a28ad91856 0x306407d8c2d063e 0x125424c837b0712 0x1e5c4c0890b185e) (w 0x13944ca88bf077a 0x4c609884f3184a 0x125c6158c191315 0x1e6c1a187971426)) (q (w 0x22fc48589810262 0xc7c5648bb0877b 0x260c1bd84e9165a 0x2604098879b0686) (w 0x22fc48583f90806 0xef4098879b1836 0x4c4478879a9333 0x2c0260cc90b1302))))))) (q (q (q (q (q (q (w 0xe24274831f17ba 0x112460c898306f6 0xef420183f91332 0x4c43cd8343117e) (w 0x1122098c90b1302 0x213a1dec44317ba 0x11a44c489998552 0x29cc24b8c2b1316)) (q (w 0x22fc09884b30686 0x11a64c0890b1426 0xdec4cccb2d1331 0x2ebc615898b137e) (w 0xf1401387bd1312 0x12cc1a18a73092e 0x242c50988bf0262 0xdec51f49bf9302))) (q (q (w 0x13a42848365063e 0x227424b8469137e 0x242c1a18a1314e6 0x112a234c8bf1302) (w 0x22fc4858497147e 0x26644c549bf9302 0x262422584971856 0x22fc4c089bf06f6)) (q (w 0x4c4259890b0886 0x262e1bd8494892f 0x30924ccc8bf1302 0x24bc3de49bf88d2) (w 0x2fe43e98447016e 0x266418f89bf09ca 0xcdc1a28469117e 0x26664858981092e)))) (q (q (q (w 0x7d4171899f0a89 0x1fd407d81210ef6 0x12544c9849906d2 0x265409884b3117e) (w 0x11a449c89991282 0x242c24b83450f7a 0x260445f892f1302 0x111c0298c229273)) (q (w 0x260c5b08551093e 0x125c1a288bf1272 0x266427389811216 0x262c18f446988d2) (w 0x242c24b833708d2 0x8aa234c981117e 0x191c11644979202 0x2cb4159884e8c8f))) (q (q (w 0x12cc4c0837b1312 0xefc48588bf0262 0x242c23489810876 0x228445e83c28263) (w 0x22fc23484051302 0x1ef245ec1311216 0x4c445e83891142 0x22fc23484051302)) (q (w 0x233c18241319216 0x1ef65d5844888d3 0x9c245ec0b70345 0x16a42d188bf8512) (w 0x242e20289ba919f 0x16a249cc4030b51 0x250620185a30512 0x16a24c0c20712b1))))) (q (q (q (q (w 0x260e201894104e2 0x7324c4c2a50eb1 0x736284851103c2 0x1f744c5c2a50eb9) (w 0xb1a4cac13105f2 0x26343ef46598cb2 0x266609882f9131b 0x11224cac995095a)) (q (w 0x26fe1a289cb0842 0x1c8251fc3870935 0x101424c4c198122 0x15445b4854a9837) (w 0x1b86370854296d3 0x143a0b0c1610261 0x2cb44b54c2386ca 0x7d44ed849b0702))) (q (q (w 0x1c044c8859693b7 0x8ac31e863f05ba 0x100c4b7825d13b6 0x11240c3823707c2) (w 0x22401587390896 0x205403589950bce 0x1fbc17c8971095e 0x12c4098816105ee)) (q (w 0x14424d463f9332 0x20544ca84050f62 0x26642588161095e 0x5844ca84990c7e) (w 0x1d420b0c13102c6 0x144231fc75b01ca 0x58c098496f8686 0x24404787509323)))) (q (q (q (w 0x1d6a4edc13102c2 0x26544ed8129041a 0x4c40b08999095e 0x258c3ed49db9322) (w 0x4a417c820d12c7 0x5844cc84af132a 0x1e9a106c9910262 0x23c17c8991854a)) (q (w 0x276c10681310122 0xa943a8416182c2 0x26244b8420d8f4e 0x12c4106849313b7) (w 0x59409582f91332 0x8360988161132a 0xbe44cc84af12c5 0x17e2106c20d0262))) (q (q (w 0x126a249c8f702c2 0x235a612c3890256 0x4c447b8c250926 0x8344cc84af132a) (w 0x18fc61289908927 0x3a461280eb095e 0x264602e814691ef 0x1262615c33d063d)) (q (w 0x23dc4ed4c2d8806 0x4c4106849301d6 0x8364cc84b1132a 0x834094890702c9) (w 0x5864ca813102c2 0x1542106c3430399 0x6fc4ac4493870e 0xa242e948f7838a)))))) (q (q (q (q (q (w 0x574098490784ea 0x18c43a8499582c2 0x1d7424c840517ca 0x18e631c85fe93b7) (w 0x126c20283890f4d 0x1f7417c849917ca 0x265417c87df095a 0x1c042cb4c2f8262)) (q (w 0x30ce48082289863 0x30d63af84ad0eb9 0x276e24082a513b5 0x30bc4ed82a51869) (w 0xd0c1e24995932a 0xc34275895893b7 0x30d61b48544985f 0x30de1b283610891))) (q (q (w 0x25c44cc84b11311 0x25c64ca813105f2 0x2656014802b0a21 0x2e8261cc33d0891) (w 0x57c4b84ba18632 0x126a0b0c1610262 0x1c0794971823a 0x30ee17c896281e7)) (q (w 0x4c60b08131095e 0x150a0b0c2f90fbd 0x4c44cc44af9352 0x26664f3831e8263) (w 0x27624f3c5230a15 0x135c09849d9854a 0x30fe19c8c22987b 0x238c4ec82f90fb9)))) (q (q (q (w 0x134c09849d9896a 0x310e1b0834e9883 0xd3a622c9cf09a5 0x16c4ac434f86be) (w 0x14b42c0405980b2 0x17540f185d280b7 0x2d142ea8bf90b6a 0xe942a841e38b6a)) (q (w 0x8e44a74c478a9a 0x20c397494f8be6 0x1c439c4c4980ea 0x15fa625cc490f22) (w 0x20c4a24c4d87aa 0x314606f8434989f 0x1fbc3c881010ee9 0x1e7c080878098a7))) (q (q (w 0xf441db4c558ffa 0x217419483ba98af 0x8e42bd4c599042 0x28962f88a2498b7) (w 0x1aea4d6c9ad0bd1 0x1eaa62ec00f0016 0x1f9a62fc00f0016 0x4462f4c618b0a)) (q (w 0x2c007868498bf 0x2c041a54c638022 0x319e271851098cb 0x2082634c4e113f9) (w 0x1d72635c3d307ba 0x1dca636c84308ca 0x160a637c7f5094a 0xdbc1da4c718aba))))) (q (q (q (q (w 0x31d61b783b698e7 0x271a63bc4071375 0x16d42ef4c79874a 0x31f626d87e298f7) (w 0xdae1b8836b13e1 0x174c2ea83650a6d 0x14de19481d686e3 0x134a63fc3d1099d)) (q (w 0x14542bd4c8197f2 0x2bb2642c2391907 0x318a576c2790152 0x16042c3856b03be) (w 0x15745578986990f 0x160e2918582955f 0x178a503c56b140d 0x1540994c898ad6))) (q (q (w 0x170417485de9917 0x4c42fa8a3a991b 0x6143a64a3b8982 0x3246152874c991f) (w 0x325617a8c938f16 0x177a64bcbd3139d 0x2f246314c998aba 0x1f0c4e74c9b9686)) (q (w 0xabc19388ee993b 0x1b4c2a084fb03e2 0x1c9c4f9839d1346 0x5ec2fa88990e46) (w 0x2fe4177893d0eda 0x1e4c3a684110bc2 0x154c2b48b2d063e 0x1e643c787870bba)))) (q (q (q (w 0x4c413b8513089a 0x13942968c9d0f2e 0x1e6c2e789870f3a 0x1e342978c630a46) (w 0x150264ecc9b192a 0x17d40fa87231346 0x1e6c0988797127a 0x321c28589cf0aa6)) (q (w 0x16d42748bd30b02 0x1e34468879d0ba6 0x24f664e8c9b192a 0x24f2643c5c10bb9) (w 0x123a49ecc9d1676 0x7d42a04c9586de 0x1db40be874c9937 0xd941af888a993b))) (q (q (w 0xdf42b18ad6993f 0x328e27181e29943 0xb0c3b682dd0291 0x1c8c51b88e50212) (w 0x1e342ae879f0bd6 0x7ac0ff80530092 0x1a141c58ad70aa2 0x1094200879511c6)) (q (w 0x138c3e9825307fa 0x1e8c650831f145e 0xd0c1a383391946 0x15c10041ff89c6) (w 0x28be10a85e2884b 0xc7a650c549084a 0xb546504ca58f12 0xd2c004840a9943))))))))) (q (q (q (q (q (q (q (q (w 0xd242038684994f 0xc7c1c08ca69953 0x28d420486849957 0x32a465583190682) (w 0x15c65085a90fa6 0x32860ff84e30a92 0x2c3c204838d0d09 0xeec470822c961f)) (q (w 0x12c04e8c490472 0x1a12654c36912f6 0x77c654838f1716 0x15742b2879f18c6) (w 0x2c3c2d185a90512 0xd8c58081370376 0xc8418d833d0682 0x311c2a681ff0f22))) (q (q (w 0x3294587c4e31942 0x2e2e2718ca1188e 0xe3c0038ad90695 0x311c587831f1716) (w 0xd2e0ff84e31942 0x2b5c52684e315b1 0xf2c23e4b0f8696 0x25243898579079e)) (q (w 0x116c21986a30d3a 0x168c2f583e10e9a 0x10442ae85bb0f3e 0x1e4c52c8513149a) (w 0x1e3c3ca84b7161e 0xc84271858b0f32 0x154c3d181ff0f22 0x293234ec34b15ae)))) (q (q (q (w 0x138c1a58ad70f12 0x8c404e469d8d3a 0x1e2611782291896 0xee41ea85870f3d) (w 0x293604e872f1892 0x77c6318add163d 0x1e24322868d149a 0x1e44190897b0092)) (q (w 0x15440f58ad7042e 0x4dc1b183610696 0x2c040dd833d03fe 0x1272024c4e30d3a) (w 0x7fe20485a90176 0x7241b1c9750f15 0x2b5c10b85bd18c6 0x7fc3df84e30aa2))) (q (q (w 0xd0458080490d0a 0xd2c34e831b067a 0x12665184e30f46 0x7fe2af8525063d) (w 0x7f40e68add18c5 0x138c28881e1000e 0x8020fec0491116 0x9a62de85a504d2)) (q (w 0x14440f0821718c6 0x7f4024888b09c6 0x138c0db82688683 0xd042f141fd83fa) (w 0x7840fe8c63042a 0x12444584e30a22 0x1694133836283fb 0x15943d18c630b7a))))) (q (q (q (q (w 0x222c28881e11946 0x138c0fe854d0092 0x7f614e84488093 0x1e8a134c3870785) (w 0xbc42f243418bae 0x136c44d87268697 0x167c05f8274893b 0xf842d4469d8512)) (q (w 0x110c1b08a428f13 0x2dc14d88be9137 0x2fe41fd84470b46 0x34c3a640b78fa6) (w 0x25d61c983c2917f 0xbe43c64a4d8632 0x61c3cb4a5985ea 0x178a462c8c50e5e))) (q (q (w 0xf443ec4b0f8ac6 0x7ac2a74b8b8fce 0x318e04187d89893 0x180a5fdcbfb0fb5) (w 0xc7a650c67700ee 0xbcc2f145c38b86 0x135a652c3a900c6 0x10ac4ec4ca9831a)) (q (w 0x29ee21e8a7a93b3 0x29aa033c04b00cd 0x443d64a6b8972 0x314625e8c508f5b) (w 0x28325e0c4b51781 0x12fc53b4a0d896e 0x22e625c88b894ef 0x2b2a588c4b71621)))) (q (q (q (w 0x12f45944cab88de 0x2e0e25e8b829653 0x30ba259c4b30c95 0x17c463f464b833a) (w 0x31fe2f58c84985f 0x22525b8c30916e1 0x12dc35748958bd6 0x2b5625d8ad48d5f)) (q (w 0x24623e7c3190f9d 0x12e45114919896a 0x316e2f88c5a9447 0x24b247bc19711ed) (w 0x12f453c492d897a 0x1960328ca494f3 0x2bc2395c9230e55 0x17c437e4923897e))) (q (q (w 0x12d625a8bc48dfb 0x315a578c46f16f5 0x12c46174b7b8962 0x2fce2568bf2978b) (w 0x2a824fbc4b713ed 0xb8c38f4aa18976 0x2ad60138ab4985f 0x315e00380090265)) (q (w 0x13f2642c21111dd 0xd342244ca589b6 0xc841b48918995b 0x2c0429d4caf8786) (w 0x163427d4cb18a16 0x26663e589989967 0x10962a684250a95 0x27c265acaf70a3d)))))) (q (q (q (q (q (w 0xf5440c4cb7864e 0xbcc2f04cb98e7e 0x3c00887109977 0x31942884cbd8016) (w 0x20dc5e0882898cb 0xdbc2a24cbf909a 0x330e21184469983 0x1a201bc367006d)) (q (w 0xfac2c940698752 0xea622d874c86cf 0x692662c02f01e1 0x331e005800f0022) (w 0x208a664c011033d 0x1982665c74707aa 0xdec62246618c56 0x333e20185a2999b))) (q (q (w 0x180a668c4031471 0x49424d4cd3819a 0x335e5c0867699ab 0x178266cc46d01e1) (w 0x2ef42e24cdb89c2 0x1cba5dec5e10bc6 0xda424f423b8476 0x337e194879099bb)) (q (w 0x3386457868d0775 0x338e21580e90c7d 0x2c00780110ea1 0x3c005871899cb) (w 0x189445c4ce78022 0x2c0d04ce980e6 0x2c3d84ceb8022 0x1de2676c011001e)))) (q (q (q (w 0x55c45c8cef8202 0x7d437088c099e3 0x33ce2da85d28dc3 0x20ea4d0c1f51341) (w 0xdbc41b4cf589b6 0x44c6774cf79032 0x37c067875a99df 0x1f540fa87e499f3)) (q (w 0x33f62f6889699f7 0x1bcc47684a50f71 0x4400588ec99ff 0x17b444c4d01801e) (w 0x424089876c9a07 0x12dc25c87909a0b 0x342608187729a0f 0x1d543c680d10fe1))) (q (q (w 0x2fee67c8bfa9a17 0x31d63f28c750fb1 0x33e611588b11171 0x3c008800b0d69) (w 0x31760088c5c9a1b 0x238611588e1076d 0x33e2687c3690a85 0x30cc2f44d1180e2)) (q (w 0x1fac0e188609867 0x224e25f88929a27 0x345619480830775 0x8b4114803d1301) (w 0x3466438857a9a2f 0x1d7a68dc2390609 0x96c14b4d1d82e2 0x75414181aa84b7))))) (q (q (q (q (w 0x17044934d1f89e2 0x348e04188189a43 0x21aa65fc6a5197d 0xee2692c5f30bde) (w 0x4c454c4d278652 0x1c40ab4d298bea 0x7d46884d2b8226 0x8b401e81fa9a5b)) (q (w 0x11845144d2f8452 0x8ac00c81c69453 0x2fec3c94d318452 0x34d60b8875a9a67) (w 0x34c269bc06b04d1 0x2052698c5ff0c66 0xf1269cc3d113d2 0x22c3904d3b80d6))) (q (q (w 0x34fe0358b869a7b 0x15022acc3a30ab1 0xe1c6044d41932e 0x77e0ef8b1e9a87) (w 0x28f26a2c38917b9 0x2aa42a24d47870e 0x352632b86df058e 0x352e04383890785)) (q (w 0x174a6a6c10f0bed 0x2f442f44d4f8a46 0x35461be854e97a3 0x1f4c2054d538abe) (w 0x36c2fb4d558b52 0xbbc17887b49aaf 0x356e2938c709ab3 0x28326aec3d719ad)))) (q (q (q (w 0x12945ec4d5f8d56 0x105e20b85b29ac3 0x178258ac5ab1629 0x129444b4d638b6a) (w 0x359e0f985f69acb 0x161a6b4c4d91935 0x1482490c8311242 0x35ae27e850106ae)) (q (w 0x17fc6a6c10b1a99 0x355e06a8d569adb 0x16124d6c1f51359 0x8e44188d6f8aba) (w 0x15a418f4d718462 0x165420b85989ae7 0x18b438784dd082f 0x16526bac5ff0c0a))) (q (q (w 0x1b240d584dd0b5e 0xc6c18e8aa489bb 0x1f403b86008b5f 0x35de0f682288d93) (w 0x1782138c0bf04e1 0xd6c28f4d798b76 0x82c108857d0af6 0x35f653e873a9af7)) (q (w 0x1b240d54d7f846e 0x360e16e8d629b03 0x361617189cd0eed 0x1e4a458c8b10455) (w 0x2bf45b44c3b9876 0x86c2a74afd870e 0x7d41614d878426 0xb0c0568b849b13))))))) (q (q (q (q (q (q (w 0x18404f4b85858e 0x25a64b488349b17 0x102a6c6c2dd0bc9 0x2fe4136894716ae) (w 0x16d42d289090b46 0x364615888a69b1f 0x20a26c9c44d04a1 0x8546444d299a52)) (q (w 0x2afe55f855a9b2b 0x15146cbc39b0ab5 0x161a6ccc9a31936 0x14942c34d9b8a4e) (w 0x367e11c871e9b3b 0x297a6d0c3690781 0x32241004da38aba 0x152c38f805705ba))) (q (q (w 0x17d46d184e712fe 0x8c46b74da38aba 0x2afa6d1cda31b4b 0x1514114839b037e) (w 0x1c9c4d188f51936 0x358c41984db0e46 0x1c7c16e82e105be 0x7d42b887b31056)) (q (w 0x363c4b14da78fe2 0xe6c378855a9b1f 0x95c64d85450c0a 0x136c39189ad1346) (w 0x1ecc4158d8f1066 0x8c43f881f50ae2 0x363e6d38233046a 0x20cc26d8d990e45)))) (q (q (q (w 0xb7c3028d630de2 0x8d41198d8f05ba 0x20bc27281f51b4e 0x1ecc415882d1b46) (w 0x36662b885f50fe2 0x36646d1c52311a1 0x15ac6cd87b49b4f 0x2cec38f82310b06)) (q (w 0x15ac53a45838a46 0x13a452a87b51b53 0x369c2c182dd1ac6 0x4c46cc85231676) (w 0x36664b188290bea 0x34a26d3c2f90f25 0x25a46cc88310472 0x36ae2fa871e9a53))) (q (q (w 0x12841af8d39104d 0x113433b847713e6 0x174c2eb86050b7e 0x15f4289851907ae) (w 0x10942a9857b0dfa 0x358c273860f0dea 0x20146d582e105be 0x4c43f887b31056)) (q (w 0x1bf641688290bea 0x1bf469cc5650bc5 0x1bf66cc88310472 0x72423b835f0a1d) (w 0x174c2eb87b50b7e 0x26cc18f4dab9676 0x36ac6d7c5291b5b 0x34e44b185e30ac6))))) (q (q (q (q (w 0x1bf64b48d290dfa 0x2a6611c85f51531 0x34a6130870f082d 0x75401f88f70c0a) (w 0x23d42a288c10452 0x1c8c39389a30e02 0x20ac402883309b6 0x358c69cc1f50f66)) (q (w 0x20b438f82e105be 0x20bc41882390b8e 0x29545e587b49b57 0x2a646d58d6309d2) (w 0x17d44b18d991062 0x36c63f881311052 0x36b26d9c5f50c85 0x36cc11481bb1602))) (q (q (w 0x358c27485e30ada 0x7d454c8dab1b62 0x20c411c86fd105e 0x4c43f889691b32) (w 0x151237ec8290bea 0x2a6626d87231346 0x1bf641489550df9 0x55c4a2801d1a99)) (q (w 0x22bc3058083045e 0x238a4aac72711ea 0x20c45c4d9985f2 0x36b66958d7c9b57) (w 0x1cec6bf80711181 0x4043bb84d7031e 0x7d44468657058e 0x36c63648bf48e77)))) (q (q (q (w 0x31125a5c26d1695 0x1ac04188151726 0x1fc417c87931172 0x1dda6d9c61b12c6) (w 0x44c6d682c705c6 0x258c0fa82f90f26 0x20bc3f886570c36 0x1bf44b488271b66)) (q (w 0x158c4e789089b67 0x2c346224db594be 0x360c39d4db79b6a 0x154c6878b0a8e77) (w 0x343e2f085e30b7e 0x1ddc4168a551ab1 0xb1c6a4810109b6 0x20cc2748d0f05ba))) (q (q (w 0x36dc41781f50e76 0x1b7c6d982f90f26 0x25a437e87f10cae 0x2c3c62246df92c6) (w 0x2c9a6a4c30505ba 0x20c4269855d179a 0x1bf46b88d490be6 0x363c2c1882c964f)) (q (w 0x20bc18282391062 0x1e4c3128dac8b07 0x160c1718d850eee 0x1fc441386fd09d2) (w 0x25a436f8665164e 0x13946a78830979b 0x360c18285830472 0x19945938bcd0b6a)))))) (q (q (q (q (q (w 0x2daa5e6c9690dbe 0x16041e2882d0a26 0x1ac041881514ea 0x1974369860b1172) (w 0x7d408982c70cb6 0x20b62b48c448cb7 0x20bc3f8865b1b4d 0x20b452f8833104e)) (q (w 0x2c9c2f9883112c6 0x34446be465b8dfa 0xc046c287770f26 0x7d45e6865b05c6) (w 0x20bc37e87f1104e 0x25a436f8665164e 0x139427989208603 0xc142c182310472))) (q (q (w 0x25a436f8665164e 0x7541ad8cb48b07 0x34e4114857b0afa 0x20b46bf89011062) (w 0x178c3bb86e90aa6 0xb8c16f8d831a1e 0x20ac2c182dd05c2 0x1bf437a85c70f66)) (q (w 0x20bc3f8830103ea 0x25a436f8665164e 0x17745eb84d28603 0x17cc4188583905a) (w 0xc0637e89690602 0x196e2f782fd1905 0x258a36fc36f1339 0x1ed23bbc3011b32)))) (q (q (q (w 0x16142c0814b03ca 0xa362f185dd051a 0x150a3d9cbc71529 0xbe409b47b59a7e) (w 0xa36416828c9243 0x297c416cb651889 0x2dae3e78c44964f 0x273c60489a50ba9)) (q (w 0x158c6da8387113a 0x1cec4af4b27964e 0x2cbc552473b9b06 0x1cec5b284e912bf) (w 0x8e45b58b27105e 0x1e4c09b828d1062 0x179c4b4877705f2 0x1bf44b187f10602))) (q (q (w 0xa3469a8c3a851b 0x7d432c88c0851b 0x196603a822a8603 0x1f9a37ec60117e9) (w 0x10e239dcbf70a5e 0x17a23bbc3070616 0x19841734497892e 0x198615085fe85cf)) (q (w 0x31ac39c83d10e89 0x1a3421783b892d3 0x2c9e4578899128a 0x161a5b5c07d17dd) (w 0x1e2a5e6c52f0492 0xa043a94bd798c6 0x22fa61dc96b0503 0x56245fc42b17f6))))) (q (q (q (q (w 0x31ae0688c638106 0x1efa675c00f19d5 0x158c6a84d0f8b6a 0x1ac4216848c9a23) (w 0x34e61cc8a189a6b 0x328247fc1c311fd 0xfc4209839700fa 0x228c246848f181e)) (q (w 0x17a44f9891706b2 0x40c2528723112e 0x91c12487ac9943 0x22bc69a8a329a7f) (w 0x121421a4d3593e6 0x22bc4f98a330d4a 0x1d2415387329a93 0x2b9a6a8c305046e))) (q (q (w 0x291a573c0570a92 0x40c41f4a478472 0x17dc3754d598f02 0x357e6af8c0e9ae3) (w 0x35f625484a70ced 0x17da414c5f51051 0xec4247848b015e 0x34d26bfc08100f6)) (q (w 0x182c2594d838226 0x55c15e84969b0b 0x13b42e644979b0a 0xaf41154d8589e2) (w 0xc1411182c69b1f 0x1e8a32ec6690cba 0x37c3ee436386c6 0x91c6c54827904e)))) (q (q (q (w 0x369e1aa83329b17 0x245c6d6c397091d 0x36ce2518723112e 0x36d600380090271) (w 0x34b26dbc1130fa9 0x4843d84d2d846e 0x25b44334db98246 0x5e42fa84969b77)) (q (w 0x215440786fc892f 0x184c07146fd8472 0x36f613c86528c27 0x2fb40ab82bd12a9) (w 0x17d425984970c16 0x125e16f808302f2 0x28ca4aac2491b35 0x1f43648bef01ae))) (q (q (w 0x92429885869b7f 0x2fb431981c69b83 0x370e13b8bf48c67 0x14026cfc5f31b3d) (w 0x2a442464dc589b2 0xca42804a91891e 0x1f6415388249b8f 0x2fdc1538cbc9b93)) (q (w 0xbc41778c5e9b97 0x114c1e688989b9b 0x2c00886c69b9f 0xfac2cc4dd1801e) (w 0x5fc6174dd384ba 0x201c4774c2f8bea 0x18026eac8390f6e 0x27c26ebc115022e)))))))) (q (q (q (q (q (q (q (w 0x19ba6ecc3c9079a 0x36cc33b4ddb87ca 0x1f40a881530c06 0x32dc21b4ddd80ee) (w 0x146c2d84cb7886a 0x128438686771bbf 0x35c4f98dbf0c06 0x1f403b8cb702a2)) (q (w 0x1a84307871308aa 0x53c6d641518e4a 0x54425189f30996 0x183c39186bd122e) (w 0x7d4532414f88aa 0x28362528a0c82a3 0x299608883730921 0x84e0f2821319d5))) (q (q (w 0x28363fd8a0d0ee5 0x1d0a65bc1c31949 0x36b63fd879d1a56 0x36fe3c88d2b0e71) (w 0x193e252864f181d 0x355211dc23b0f3d 0x7d44314c0f8f5a 0x20c3c64de18ffa)) (q (w 0x154c4554de38fde 0x36b441e48ab83d6 0x37960c287669b5b 0x1d32647c179191d) (w 0x1d743aa8de79b56 0x3446a44de98eb2 0x331c6074d4988ae 0x2c3dc4c0f8022)))) (q (q (q (w 0x1daa6f5c011001e 0x5b43a54ded81a2 0x28ca64ecc9d02e6 0x36ac41f4def98a6) (w 0x11944004df18ffa 0x314c4f74df38eaa 0xe1c5b44df58eb2 0x37e63d689129bef)) (q (w 0x11da6fdcbf90f7d 0x33cc4848bf90a66 0x37be6278dee8a67 0x10926fec41f08f9) (w 0x23e44414dff8aba 0xf4444c4e019782 0x141e283844a9c07 0x1122702c4410a21))) (q (q (w 0x44c39a4e079762 0x5640aa80710e7a 0x39c07681a49c13 0x1fbc6df88169c17) (w 0x381e1a18e069b7f 0x29cc5658d4511e1 0x32c41a18bb1113e 0x8bc020815694e7)) (q (w 0x22bc2f4860b1202 0xd0c2244cb180ee 0x36ec59a87849a8b 0x2c6644b359002) (w 0x2b3429c4cc9801e 0x378c0898816959b 0x38360ac81550106 0x16d44848a7b0b45))))) (q (q (q (q (w 0x111c23f844a9c1f 0xdc62da837088ff 0x1712637cc6f0fe5 0x252a2e2c97d1986) (w 0xd0c4788585074a 0x384650a896e9987 0x1c4c1eb83d91bf9 0x183c68189f3112a)) (q (w 0xf443ac4dfd8a2a 0x1dcc08187f29c27 0x20044d688669c2b 0x3866364864c9c2f) (w 0x1de270dc8f71865 0x93a3bcc6fb1106 0x6842a8424f89b6 0x2336466822a9c3b))) (q (q (w 0x387e3b384571061 0x38863aa84570fe1 0x2092711c12b1859 0xda712c74900ea) (w 0x87c034403783ce 0x79e0cb8d1e80d3 0x373210fc28f117d 0x12ec69348bf85da)) (q (w 0x31ce25b8c729a3f 0x2992693c4ad1ac1 0x12ec68a4a658972 0x12c62588a289a2b) (w 0x32d2514c5eb1905 0x13bc2ac4c8389da 0x31ae25d8c6a8ab3 0x35ea55fc4ef157d)))) (q (q (q (w 0x66c47e41a7834e 0x313e25f8c4e91fb 0x3382327c4ad0c9d 0x12dc6bf4cb5896e) (w 0x11f66c2847c99c3 0x12c2256c4ad1941 0x12dc64a44b18bda 0x32862dd8a00992b)) (q (w 0x291a695c4b91a55 0x5b43274a478be6 0x35861788c888c9f 0x33a2548c4b71521) (w 0x5b425644b7896e 0x33a61e983b6895b 0xc1c40884b51009 0x2ad401587bc9af7))) (q (q (w 0x1ef610b8cea8057 0x151266fccdf0f35 0x34437d45918b22 0x1e7c0b487808df7) (w 0x1dde3bb880482d3 0x1c5651487151121 0x1fc63f884550fe9 0x1e8a131c00504c5)) (q (w 0x1dac40087850df6 0x5a43b346fb906a 0x1a1e343837482d3 0x221c04b80f90b99) (w 0x313437f86f70c22 0x23ba04bc51507aa 0x30ca07cc5190a2e 0x271c521461189ea)))))) (q (q (q (q (q (w 0x29ca37bc40314c6 0x2d744b78e0703c2 0x290e08082c491df 0x3842539c44d1559) (w 0x40e34aad8686 0x66c31386490c6a 0x13ac2778c9a8003 0x82c13d81d30002)) (q (w 0x23040a882c7045e 0x268c47a81d383ea 0x44c30e862111ca 0x35fe0fa8a368417) (w 0x33ba461c8c30f39 0x1e426e6c0fb0932 0x1e6c3a6872f012e 0x1e4204bc79f0f46))) (q (q (w 0x11544254df59bea 0x1bea703c86b1062 0x1fc440046258c4a 0x341467787948df7) (w 0x20c1058daa8fe3 0x389e16e89a09c23 0x2bca714c0d10ecd 0x2bce2038b8f04da)) (q (w 0x1d42487c0e7121d 0x8e41144e2b8566 0x38be0c287549c5b 0x31fa718c2f9191d) (w 0x12b442f4e33969a 0x21443cd877d1076 0xc7a3bec7c11016 0x38ca71ac33711e6)))) (q (q (q (w 0x183c44a86f50b56 0x15fa719cd9f05ba 0x21c5c64ba39746 0xab42778c849c6f) (w 0xf5c43a88770562 0x1bd446486d118fe 0x8e430787251b3e 0x38cc22e84610a2a)) (q (w 0xa32642ce311152 0x38ce2268455088e 0x2a417086fd1c35 0x37840a882c704f6) (w 0x215440787c910c6 0x1ff408985e90c1a 0x1f43a28e370dfb 0x22ec70dcd2b1042))) (q (q (w 0x1ff441f8df1145a 0x38e6457860b0072 0x20c11784f90775 0x218c6f088210a8a) (w 0x38ee1b4838d0712 0xb8c617822317a1 0x126a71ec78102ae 0xbe43cf8e391c76)) (q (w 0x1c8c34689011346 0x217417a88af0bd2 0x37c470d4e39990a 0xbe43cf8a3302ae) (w 0x3ec01c87fd107e 0x386e42e88af0c16 0x4ac0918e3d0f3d 0x1ff4457860b1c36))))) (q (q (q (q (w 0xbd46428e3901f6 0x16c41a98cb29c37 0x38cc28d8d030b9a 0x124425083e11bba) (w 0x1c3429e8a1914d6 0x1dc3648db30dfa 0x22ec08980c700fa 0xbe43cf8df1145a)) (q (w 0x215440787c9107e 0x183c38980a50ffa 0x1b4445786b10c16 0x378454c46fd8e4a) (w 0xc8441089e910c6 0xa3443484331a2a 0xda41f084050812 0x1a94346849b0932))) (q (q (w 0xbe43cf8881115e 0x1bf636384c10dfa 0x220609481191159 0xacc2c6843301c5) (w 0xd4c2e685b109f6 0x18541ef83110a36 0x17dc002870d0d22 0x20c03e80770d92)) (q (w 0x1e7c519815700e2 0x1a94368839d1102 0x340c4f987130c16 0x1f2430788af0e4a) (w 0x38cc07d80a5101e 0x1b1c37e80b5017a 0x217417a828f1c36 0xbe43cf40e3990a)))) (q (q (q (w 0x38e64280e302f2 0x1d346f9888318d9 0x28cc3a6451b818e 0xfec2d345b1818e) (w 0xabc47b8d168c2b 0x22e403e876b0192 0x204c3e887a3110a 0xe4435823910b2)) (q (w 0x210c40082df05c2 0x2404457860b05f2 0x1bf64358d9f0bd2 0x21cc2a284f91865) (w 0xe3441288671b76 0x1bf424d83690712 0x22bc391868d1346 0xbd4430886b0472))) (q (q (w 0x25b468c44f981c6 0x1bbc0d582290a32 0x36cc03b86c911ee 0xbe43d181131172) (w 0x29442c88130fa2 0x22bc305860f0dea 0xb7c17085e91202 0x1bf611c88011b3e)) (q (w 0xe1c4338dbb1531 0x21b441a8a71104a 0x126459b8369080a 0x1e1437e88431812) (w 0x8e44578c2f0d1a 0xbd427c87111002 0x13e6071886110d6 0xf64209827919ad))))))) (q (q (q (q (q (q (w 0x349c4f98db30d86 0x129461781091aca 0x1bf645786b105c6 0x15fc17082df01f1) (w 0x181207cc949060a 0x3e4310488185c2 0x1daa07cc61b0cca 0x29cc246496d9a92)) (q (w 0x286645786b113e6 0x2262539ca33018e 0x19ba642c3d908a6 0x360c06e80d70942) (w 0x1e1408d87a3110a 0x1f4442186fd1b66 0xe407d88591026 0x200464288af0c16))) (q (q (w 0x8fc1218dbc9967 0x27bc1718c2f0d86 0x4ac09187a30f0a 0x20d4457860b1966) (w 0x1e8a659c80101f6 0x335e5398a1901d6 0xbd41478cb31086 0x38c43584f901f6)) (q (w 0xf4407c8daa9967 0x1f4411c89c1104a 0x210c40088591026 0x128c3c2811b0f46) (w 0x210c65984a1094a 0x21ac27c82f510c2 0x8e44b240f981c6 0x20043c282e3166a)))) (q (q (q (w 0x21aa4b2c7a310d6 0x48c3c282e31b3e 0x38c17a880101f2 0x34d441a40f989f2) (w 0x210c2528cd7166b 0x47c09787a30f0a 0x3e438880fb024e 0x99208fc4f901c6)) (q (w 0x28dc1f5812785be 0xfc01e849117a2 0x19d433b864d0c06 0x2cd445c80dd0942) (w 0x1e1408c87a3110a 0x36cc642860b0d62 0x1f4441a88af0dfa 0x29407d88591026))) (q (q (w 0x22e237ec8431002 0x182c25083d91bba 0x22bc5398899145a 0x3ec42c88130fa2) (w 0x113417c87a3014a 0x1bf405a80bd088e 0x2004421828f10d6 0x47c07180f90e22)) (q (w 0x2d8423f46fd89f2 0x189422389651376 0x47c37e81290242 0x3e438880b5017a) (w 0x3e627c80e30982 0x1e8a08fc96d1069 0x38c07c817905f2 0xc6c2108cac81f3))))) (q (q (q (q (w 0x6742cc447f881e 0x19dc30184f98336 0x12d406e80d7064e 0x13a312c3eb1782) (w 0xacc3ae404f80ae 0x25960a788b88dfb 0x189658886250f21 0x16c43aa81130e99)) (q (w 0x29ce075896d8566 0x136c0fa8c350785 0x22e403587651bd2 0xbe4159874d0eaa) (w 0x1c8c4d188af0c16 0x30d61598768966b 0x146a454c8a9166a 0xbd4454451b81d6))) (q (q (w 0x2cd65a08dfe9153 0x2cd43be47838f06 0xbe45be87830c4a 0x12942518d7b1b0a) (w 0x1a9444389510942 0xe4457872513e6 0x1896146845509ce 0x29cc23fc47f1375)) (q (w 0x1894273800d16fa 0x189607c82f51152 0x1d523bec2b30e99 0x28dc3d447838566) (w 0x2302539c1990336 0xf7c3fc885b046e 0x27c456a832f0036 0x120c18b869314e6)))) (q (q (q (w 0x10dc21a8353090a 0xeea197c28d0eee 0x1e72349c36f1bc6 0x1dde3e2880d12ca) (w 0x17dc3848ddf1209 0x1ea452c80dd01ae 0x12ba384cd850fda 0x26b451b82dd090e)) (q (w 0x1c243bb84af83ea 0x1c8c4d188af0c16 0x128439288871b0a 0xbe422a89f30946) (w 0x216c0a8879a8eef 0x355412987770ff2 0x1284251832f05f2 0x18344f98d031b0a))) (q (q (w 0x1a3435288871202 0x22bc39285e908aa 0xe40068571051a 0x12ba4b2c4e50b16) (w 0x1f1c18f44af84a6 0xa7c2578dac966b 0x15ac515800f0492 0x2cd461b85810b0e)) (q (w 0x27cc4b6878315ba 0x22bc30584e501f2 0x1fba515c7231346 0x1fec59a8ba10d26) (w 0x1a4e19088af0d1a 0x1e44642cba11669 0x286650c89f70226 0x36fc2b58249001d)))))) (q (q (q (q (q (w 0x30dc5d08ad10b0e 0x28642618c73166a 0xc84457868d0c16 0x2b743b2844d0892) (w 0x38cc22483e10d26 0x28ac22684650a36 0x22bc30582f9016e 0xbd4312896509ca)) (q (w 0x2814468462581f2 0x1a4e3928887130e 0x13e1c5804f0a9d 0x146c2248ad1069a) (w 0x113422a8465051a 0x157445786930c16 0xd3617a862501f2 0x296421a8a650e11))) (q (q (w 0x16a41f08407051a 0x1fe43d587fb04da 0x1ec228dc58b09ca 0x3552312c6851b56) (w 0x29e2257c719095e 0x1e443d78cb1029e 0x22bc305832909ee 0x252c36c851d060e)) (q (w 0xc1c19083170cee 0x10cc18c83510b9a 0x16941f08b350b56 0x12bc13685a90fa6) (w 0x3e42b8828d05f2 0x1c8c4d1858b09ca 0x1284251851b1b0a 0x1a9435886bd099a)))) (q (q (q (w 0x22a43078713115e 0x18920a7c2f5069a 0x2cd45d089c5080e 0x53c17c80b712da) (w 0x133425084a30a36 0x22a4272834d01f2 0x182c30787130d7a 0xbd445786b10d4a)) (q (w 0x1eac6428624829f 0xbe41468b8f016e 0x182c0a7844d08aa 0x13941a680f9115e) (w 0x25fa05bc8a905ea 0x12be6ff814f9b2a 0x3e405b82f509ce 0x189622a86928a37))) (q (q (w 0x1c260d281a112fd 0xbd407c86250519 0x146c3848af3016e 0xd3407c84c1016e) (w 0xc641d28538816f 0x2b321a6c94b077e 0x268c0fa85410aa6 0x12bc41e84db0e46)) (q (w 0x20ec07c84e70fe6 0x146e17a80b71082 0x173464d82fd0c21 0x17842f185ab0aa6) (w 0x183c389845505ba 0x18460fa87231346 0xab4158823317d1 0x184438f89ad058e))))) (q (q (q (q (w 0x1834349883d03ea 0x162c3f988390bd2 0x20ec147828d08aa 0x2de05b86fc8c4b) (w 0x22a64bf82151bfd 0x1d8c3b4824f0ec9 0x73e4a181ce849f 0x9d44b2c2891801)) (q (w 0x2dc159824e92db 0x1c8c4d1872512a2 0xbd407c84e7095e 0x1c7c29889b0849f) (w 0x17842b582dd001e 0x73c14f84e10bba 0xa3421a80c71332 0xbd420188af0d4a))) (q (q (w 0x139456e849907c2 0x67c0d1829e8a63 0x10d434980c70a62 0xa3445784550d4a) (w 0x12641f084090806 0x3e405b824f05ea 0x7d43088bd0816f 0x93e38c87ab0d6a)) (q (w 0xbcc33a8dc30e3d 0xc1c1a9856b05ba 0x104421985dd0bc2 0x125458583e1134a) (w 0xa3412780550246 0x22bc35280fb14e6 0x36144f98899073a 0x3e405b860f0e26)))) (q (q (q (w 0xa7a298c2f50a36 0x184605a80bb039e 0x14c607c80b70a62 0x67c15985b1053d) (w 0x3ec4e082f90346 0x266615985b08d27 0x1c7c16e8cdb053d 0x30dc0e785870462)) (q (w 0xc7c07d8999134b 0xbe434989ff07f2 0x14c405b86111632 0xc7a298c0f90a36) (w 0x111c1fc8b19134a 0x119414682f90b62 0x3ec298844d08aa 0x146c17a80f9016e))) (q (q (w 0x3e427382f5095e 0x1fe46bf885a8a37 0xe4129832f0eee 0x162c2b8824f1aaa) (w 0x1a8407d8db309ca 0x1c9c34585e91202 0x18944f984a11132 0x115439288871b0a)) (q (w 0x2f42d4432f851a 0x139419785318176 0xbd428d80b701f2 0xbe45158138865f) (w 0x2dc17a86fd15b2 0xcbe272832f0a36 0xbe409c89c11bd1 0xbd405b85e91146)))))))))) (q (q (q (q (q (w 0x2dc298832f08ca 0x32ea197c4e50a36 0x31c14f84e118d2 0x48c24a83e1086a) (w 0x1a840e7824f00aa 0x2b7422a80fb0e4a 0xcbc17a828d09ca 0x73e07c80b70a36)) (q (w 0x24e40d180550929 0xcbc29881cf0806 0x73e05b851b09ca 0x154029855d0a9d) (w 0x73c07c80b70e12 0x14e05b80f90c22 0x2de0c381850e59 0x36ea029ce3100a5))) (q (q (w 0x61e11b822b095e 0x269a0e7c3ef1bb5 0xf0c4338dbb06d2 0x36ac0358825095e) (w 0x268c17a88011176 0x210c45787230c16 0xbe43d1817901f2 0x14c43684e710c2)) (q (w 0x61e0388186849f 0xa0c12b83e50b2d 0x29e432983970cee 0x34468a8b271b9e) (w 0x1a3442c88130fa2 0x318c041872512a2 0x23da197c8af0c16 0x36ec70b822f04ae)))) (q (q (q (w 0x17a448088591026 0x42c11984af1002 0x20c24b81570e3e 0x61c3a48d4b104a) (w 0x182c48082f51002 0x1f4407c88af0bd2 0x1e8c0bc88591026 0x2184388803905f2)) (q (w 0x93c029886d09ce 0x12441298788830f 0x1394433836902a2 0x1d244128e370786) (w 0x22ec6958dab00d6 0x183417a88010226 0x22bc2f4860b0d62 0x61c17c87a302f2))) (q (q (w 0x93e02987111086 0xca41c68dc50aa1 0x20d40f58dbb0442 0x7641198c2d170a) (w 0x18c441284970e3e 0x1c942f486d10c1a 0x5e442c88130fa2 0x93c17a88010b16)) (q (w 0x1e8c430828f030e 0x61e029871105f2 0x93e1e187c70725 0x1ac41284af149a) (w 0xbd440088bb1b56 0x3e442188af0c16 0x3417c87a302f2 0x119602984e7030e))))) (q (w 0x1ac62185890455 0xda42a983c3077e 0x36ec26d8a991936 0x2004436886110ce) (w 0x139c0068df71836 0x1c8c4d185e91202 0x9c3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(17,7379490355387953193100),(21,73148055835457595490033799),(27,15637487750),(36,1094503917570736158),(39,129758144356491),(41,614087779472288341232139903070),(44,16616688715103144019930474951534026758),(45,136905372827849),(50,923340190273118349),(51,111611974123661),(52,130302598029450),(75,2765619113909524816902615962098537776309059598),(77,896304296508899468),(81,1049435480939176076),(89,846764701413171340),(91,9664471073),(113,5030631862444457987395752072847454),(121,117659959222411),(124,614090803521052000414520320094),(143,5030567458732482291043246035697695),(147,92487031332919954129707026),(152,1835103),(154,981886983952629915),(155,117661569892447),(159,25942769225122153660684405521167819130019365756954),(160,100059182276625),(165,1450157),(167,132506923581613),(168,11585037213481465954335),(176,123155973406774),(180,1080950782457413665),(187,38689205292378633242099729),(193,106389641527148872540037137),(195,5030607089437724042208580666663006),(202,80273610948643),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,911232676960712175905661231149),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(217,16107577488),(220,194621209362531),(227,10847144912192706764806),(230,1040455772025569414),(231,19109680895795185690677187267669344262),(233,4036862325767564787853464871448049600101040142),(235,7302553858654636807934968194465862),(239,8560329705972183736487),(241,136905507037410),(243,222109200908327),(253,10994736881380184383498),(254,972895730301067431),(255,8892398125847945208020),(256,102266125508746),(261,5821333838919515698717910599196686),(262,8523413693780991590534),(265,128105185681579),(271,86867257516055),(285,1080950781651591198),(295,5030634339535196750059664454041738),(296,16711876713),(301,11437247068317056942099),(305,1338782651207984607975840436797446),(306,11289920813158069854226),(308,129207314800782),(309,1094498968359362743),(312,950361788171845811),(313,1089971177462849682),(314,1089973376486105234),(320,16644489270),(326,14362820694),(360,103915862712458),(361,6973675491067398676618),(371,247606446115881701997610811420),(384,3947873480190300733454),(395,14499591248083033849922),(407,12454554570529264259795099751367027868225000719741538718179338),(408,12027664488512367419398),(409,12027736546106405347334),(410,12027736550504451858438),(416,1044953871409938462),(421,134156257697949),(422,74962293200719308108980422),(423,1035947225669755014),(433,136351656951838),(435,13651113095330339184727),(437,2028466291749516073564784185065478),(440,1121529913986039975),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(464,1080963969751326737),(468,711635267551420446),(478,972895730300936330),(505,916177787583101432530488442964),(506,12470512451469814947858),(507,12470512453668838203410),(523,112443752355270242096021554),(526,819708462119526429),(530,1062978719843827884),(562,41210976781974787044906496843301265502),(564,38687840102695747849551898),(570,9150634522432981614804),(572,136354476007638),(574,62476312249936261170533370821792563266),(575,599232500292500697545736077446),(585,1058470171944542378),(587,2028481149145460049946601744252959),(590,38689869460746878073749542),(598,2596433185703174020308356240236573),(599,132506923581626),(600,12987052816778052313120),(601,28723388447),(602,12618090910408166268998),(603,38688983890906357032017937),(622,549957784193497929607120731413282958934050),(623,194621209395299),(624,22655974096868438896581002435765324909653322039390),(626,15705358563),(627,16242229475),(628,16242262243),(636,203417369329699),(643,8523418197380820164758),(654,7627077366491404415415201427030088),(655,13282196222757367775272),(656,13282196226605859799080),(664,133605830647955),(665,9187573047676655812777),(667,59822521210098784730603259450071048264),(668,1117025214578606280),(684,32947139713123221101887532),(685,1639371844329504812),(691,8670987640872774353051),(705,16712081633),(708,132506990739505),(712,109412029908191688335450154),(727,136905305702613),(729,1675405039931916340),(737,134703866249397),(738,9150688575523980214422),(741,111225898316026437010325552),(756,28992077918),(763,14351864145614343323654),(764,113809588076679),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3449143),(772,38689795678261536197312544),(773,3514655),(774,3547451),(775,27717009502),(777,118477903405421912725274630),(778,1099011914171326642),(780,3416349),(781,3383583),(785,136354475720800),(787,14499591230488700059682),(788,14647165183078376472610),(789,14794739135668052885538),(790,3187043),(791,3187015),(793,2069053383902744706177133699153926),(796,11031603344631304355874),(798,4722636725238385344526),(799,5866744734858665967640),(801,20335034462),(803,38689795660247136882442254),(804,282280554095039643588122443794),(805,29922832695026112912244742),(807,38689205305889981880049678),(808,3547447),(811,3383611),(812,1360130521396756497),(813,13577348635934797389885),(814,129359785335496606721720335),(815,1612345298024710199),(816,14315123791400871985186),(817,80273610948675),(821,3547457),(822,3219805),(823,2028448957264014187361744988487686),(824,14647165200672710262850),(825,3318087),(826,14942313105852063088706),(827,15052993570294320398402),(828,3318091),(830,80273610948709),(832,3187019),(834,711649014735487006),(835,15052948530999511834634),(836,2892111),(837,3481935),(838,3514703),(843,3187027),(846,134704335896755),(848,3449175),(850,3514711),(852,316941969902793790644325449754),(853,2842911),(855,32342381650910976496230442),(856,3514715),(858,1035908187906162790),(859,247616118703174372530829410332),(861,1089951383434608754),(864,13023977838920633810992),(865,4722789854223926706202),(867,1080944184179867760),(868,14942159955973921456143),(870,36574286196931022469922886),(872,3449191),(873,3481959),(879,13355929156955451023419),(880,3984978645767281836046),(882,3579060201952221806617),(889,702641815480746012),(891,601709891971112877298493800648),(892,1998909),(893,9150593984536695742522),(894,14630723674),(896,3416435),(897,35063092006408789468790858),(900,1085496712611577990),(904,1116972981198831736),(906,36574286196933771584536624),(907,1040449725315760270),(908,1053922586415644778),(909,10551929453568162258970),(910,1090000867430719627),(911,576512433376854048),(912,127007485706375),(913,27918336094),(914,28186771550),(915,28455207006),(916,4722762847470307696671),(917,614090803299830711702534963232),(920,122408203798455938494070850),(925,75264229273503114548084790),(936,80273610948632),(951,13893189703),(956,708167594684214036332414230550),(958,10604191774),(961,12483239994),(979,819735405792378934),(981,837749804301860922),(982,98968060395688),(984,927821796849270862),(985,4888640139939716515796036036952267),(986,13356375013869389955087),(988,981864992377716826),(990,130304208887976),(991,9003105606939157643476),(993,16376537293),(995,1117025214175748296),(997,120410281820299),(999,1035948325181448397),(1001,133605831123122),(1016,981871590654828571),(1043,8043744286519219970071),(1044,123159664664662),(1046,9187568543526937084111),(1079,1094495120471548102),(1080,1639370194860736556),(1081,12322934001327489499206),(1082,196819561537603),(1083,196819561537571),(1084,1657395039200673872),(1085,2629919),(1086,9150621011627119288416),(1087,1089973374874959933),(1088,123616354679162591376637986),(1089,10551947470165694996502),(1090,708176663915671796788658708502),(1092,8264979067335235330075),(1093,1094503917638443206),(1094,3383599),(1095,1585320401054597151),(1096,13872496542763753201752),(1097,23879015370781403396653070),(1098,4464634545523806421080),(1099,4722803383716721328160),(1100,4722803383716452892704),(1101,8597218685024632193230),(1102,129207314825423),(1103,9150666051479267770566),(1104,118761685901447),(1105,3547423),(1106,1360143716006101034),(1107,269902968788123804504984715298),(1108,1085496717980704954),(1109,71635164175162867347488782),(1110,8855419025868775497821),(1111,28723642462),(1112,157783140155406),(1113,1080949679992578107),(1114,981834202628743191),(1115,13892116495),(1116,10551947470165694996494),(1118,98416425255046),(1119,103915124400186),(1120,1360145915297792014),(1121,91282533294887394091450382),(1122,123155906691105),(1123,13577380161132188794897),(1124,1020099166546597750554042433568),(1125,1094477525801844870),(1126,28411527837543640338743310),(1127,8966135548799832473746),(1128,16175161576),(1129,136905506832562),(1130,1121530463808848073),(1131,963850593868234838),(1132,3514721),(1133,29319919527920163138961440),(1134,123155906568222),(1135,15033442328),(1136,28412708595820634847920142),(1137,119861130018911),(1138,3416379),(1139,1292566082363932698),(1140,123157785616442),(1141,123159933100122),(1142,1008886590141939808),(1143,74962330121229603585056975),(1144,127008023109834),(1145,120410416455834),(1146,3481903),(1147,255045873673483131460744527882),(1148,2810143),(1149,232759326963731751916523438102),(1150,2028404386284037923462673126735878),(1151,4722830405312002261006),(1152,3547439),(1153,9150593984536427307062),(1154,14315123807345938333762),(1155,9187568547373012902034),(1156,16712098008),(1157,69521315270132641979064454),(1158,8634116677871190270156),(1159,986407080079843475),(1160,16175136973),(1161,136905506963634),(1162,1094504467595583658),(1163,3416411),(1164,27506309415048039130251290),(1165,136350046101534),(1166,136353804197974),(1167,2744607),(1168,117661570097247),(1169,31243321878943707634555287773012210295862385197087),(1170,16174915760),(1171,16644833409),(1172,8892371088853662244999),(1173,932353985121222790),(1174,26599578080260235488075790),(1175,120410617798795),(1176,8486484121853924925523),(1177,1117012564959494239),(1178,1117005967889727583),(1179,1117010365936238687),(1180,1094498968963571890),(1181,8633787858466026315806),(1182,1121528809910419486),(1183,8634085096041432768608),(1184,1094498968963571893),(1185,16174620839),(1186,4722789838828884639758),(1187,132505715417264),(1188,3481969),(1189,1053962173465329862),(1190,15772237997),(1191,508966138500431886),(1192,3449203),(1193,986406530055766216),(1194,132506654679185),(1195,16712106089),(1196,2028404384168011861222355525255174),(1197,264949393987766173110248816646),(1198,1360145915297710094),(1199,75264487762135368276238540),(1200,136355146186807),(1201,14362787926),(1202,1482931),(1203,1630433364417462346),(1204,1080977169931051089),(1205,2031671),(1206,133053390676114),(1207,1040455773166624934),(1208,120410080534685),(1209,120410617634975),(1210,8634058125027981770890),(1211,129207784136843),(1212,1058466322848465038),(1213,129207784038539),(1214,1117027414004408500),(1215,132506923581610),(1216,16616688737389691836617105506075492358),(1217,73450582456316567458594962),(1218,1933429),(1219,16376537323),(1220,13825065015),(1221,14630469687),(1222,15033876576),(1223,1666395091361349714),(1224,6936696433977169420427),(1225,120410617634963),(1226,127008760782983),(1227,3481963),(1229,1933493),(1230,1630362445917274171),(1231,1634839654044090394),(1232,3984978645767349035034),(1233,3416427),(1236,1540205),(1237,892989),(1238,4722848419710847377458),(1239,132506990731465),(1241,16711852220),(1242,16107307057),(1243,127007486189710),(1244,8302003222551797006486),(1245,8486470663288824971398),(1246,1013428127551529110),(1247,968391031765778567),(1248,13892804747),(1249,118211393175753),(1250,118211594494102),(1251,123709622509772),(1252,851282596235452572),(1253,968389382498336903),(1254,15100797085),(1255,136904298930380),(1256,119311240364231),(1257,1914089222441615402),(1258,1933373),(1259,15839469781),(1260,14630510679),(1261,127008023109774),(1262,963886330949066886),(1263,977398780709625990),(1264,106389641527148872540094481),(1265,1094495120471548054),(1266,129207314784410),(1267,1121528813870399654),(1268,129207314800838),(1269,819734300642762767),(1270,133605361377482),(1271,10551929440923711389721),(1272,2028466291749516060052333485178886),(1273,4722803383716721393696),(1274,4722789871818260496410),(1275,4722848418613416312911),(1276,2028466290842674116885172300431366),(1277,1099011915513651410),(1278,1999021),(1279,1053962723422486732),(1280,134156526633164),(1281,7505387856700126030729720984199195),(1283,16174784685),(1284,136905372786864),(1285,16174096433),(1286,7018293135022669957784852675117087),(1287,23287824478),(1288,64987548258139110620332170),(1289,1040449725517127830),(1290,932353985725317264),(1291,1008859098927849495),(1293,129207784661197),(1294,129207784562893),(1295,113812742332561),(1296,316941969755170293510409076768),(1297,284753715345052483775252078606),(1298,13577312604388730871887),(1299,1085494518957400233),(1300,13577348635934797389872),(1302,38689094625413994817773590),(1303,15839109291),(1304,972895731106373811),(1305,4722789838828884672534),(1306,8707921672962785788108),(1307,4722789853673566847002),(1308,118761685926023),(1309,53332488683545),(1310,13893189767),(1311,129207314800794),(1312,1843233),(1313,11584825526706189361181),(1314,1035945575932575944),(1315,1657386792527863887),(1316,136905574064343),(1317,16711950551),(1319,1657395039200706640),(1320,13208413754460270772294),(1321,136904701575337),(1322,1121523315976364201),(1323,1121529913046130869),(1324,12281397278),(1325,1040455772629557383),(1326,1121530463808970968),(1327,16712098028),(1328,129758143275051),(1329,129207314825421),(1330,12765628834200420605963),(1331,1058472370632253645),(1332,1121529911972389045),(1333,12765561280205473407007),(1334,74961665925842512922607687),(1335,16309387477),(1336,100949475365906288218857546),(1338,136905372827879),(1339,10551893412126692425745),(1341,119861331779735),(1342,15100780689),(1343,12507189738243388162054),(1344,299615947582513081169580752914),(1345,13758980284),(1346,132506654974096),(1347,14698102867),(1348,14697521179),(1349,1094492920239800467),(1350,1040449725516931207),(1351,136905372786893),(1352,57491443542417847953778846112267059206),(1353,8486466158039729242251),(1354,579425459663930110101102878920),(1355,70730646931632093518201032),(1356,38689869460746878073782314),(1357,16376094877),(1358,1666466560019808338),(1359,8892389113699881304268),(1360,284758853980834210783664201807),(1361,2068998919981883390543564107759622),(1362,1121528264315732168),(1363,14698496027),(1364,14697455643),(1365,136905037021384),(1366,8523413693780991393936),(1367,16175161525),(1368,136355684122836),(1369,3039579),(1370,118211594018951),(1371,15680817959912600256582),(1372,901329760518984575619112189995),(1373,29319919527920163071852573),(1374,136354476007629),(1375,33853944681719847509622818),(1376,136355684122841),(1377,136355683967085),(1378,8929206035155875692742),(1379,1085494518957547718),(1380,1085494518957662409),(1381,8929264583050610270409),(1383,1121523315976626377),(1384,132506990485703),(1385,1040455773166428295),(1386,103375480398456633684475911),(1387,1094504467595583690),(1388,133605831139541),(1389,1044962120432017577),(1390,133605830877365),(1391,1085497817022742734),(1392,12322848430735546228806),(1393,127558852821063),(1394,6937420966373282454330931436748870),(1395,130305953980587),(1396,129207314366603),(1397,129207314391179),(1398,168229171781655),(1399,1085496717980950733),(1400,9187568539678377894089),(1401,9150679558429120848019),(1402,1630361895557636173),(1403,13318999609771288756258),(1404,8892371093253520957623),(1405,103916332474506),(1406,1058470171944542394),(1407,129207784661131),(1408,127008761258150),(1409,1040450275608019079),(1410,968390481809039495),(1411,1085496717242679497),(1412,132506923507913),(1413,1089991520709935306),(1414,1090000317138518221),(1415,15772262588),(1416,103367400792108542938767439),(1417,118761684885527),(1418,1666466566462398514),(1419,14698102859),(1420,136355684163789),(1421,73148646149317541506957516),(1422,13651113095329265180691),(1423,1044962122311057576),(1424,1121523315238314134),(1425,16712106073),(1426,1058466323184050376),(1428,12618090908207934595091),(1429,1085496717980852429),(1430,136903762043084),(1431,1121523315976560841),(1432,1040450275608289415),(1433,8560329705974532849870),(1434,1117025214175805640),(1435,133605360902291),(1436,136905372786904),(1437,16712007861),(1438,16711639221),(1439,4722888963654916227154),(1440,15772000413),(1441,136905372663977),(1442,16376488141),(1443,1121525515469660375),(1444,136905506881717),(1445,1094498968963309715),(1446,16376103021),(1447,130306826453197),(1448,1008925627905581256),(1449,1121529912576647383),(1450,1121529914053001416),(1451,9187573055922657452232),(1452,13892149319),(1453,8929282597998942666959),(1454,1044962122311327951),(1455,1035947225669820618),(1456,1058466323519676623),(1457,103915392950410),(1458,1089991520709894349),(1459,1058462474557808840),(1460,1058470170803519626),(1461,122407096840658888262115343),(1462,16711876821),(1463,136903694844104),(1464,262473514573395310948597170186),(1465,112443752355270242096283730),(1466,1103511116020621519),(1467,6937391252185562137352696987500616),(1468,1117025764267163848),(1469,12322934001327489499150),(1470,129207784562827),(1471,9150670557277784318166),(1472,15089945614031377539106),(1473,10551929453568162258958),(1474,6368958896100940945218756199923752),(1475,13892698187),(1476,100066833784975),(1477,8855364996965891448886),(1478,129206508961931),(1479,1094493471136735379),(1480,1121529913046376658),(1481,129206509478030),(1482,9187564043225576104141),(1483,977399330801049802),(1484,129206509478086),(1485,129756936372424),(1486,132506923507916),(1487,1117015867454570701),(1489,2596428235151942711924782415609888),(1490,120410818691219),(1491,1044962120432017543),(1492,1044962121035997319),(1493,1089990971155439762),(1494,1040450275608486035),(1495,1040449725315375251),(1496,9150666051479267909830),(1497,837767398367150230),(1498,100067437764751),(1499,61479228978961233119319965065135325250),(1500,136905574113449),(1501,130306021105862),(1502,74962330121231250302075052),(1503,113812943519879),(1504,12618090910408166268950),(1505,5903674262249538740366),(1506,12987016787981905813536),(1507,1085487371528036553),(1508,16711876789),(1509,16711647413),(1510,136905372278929),(1511,16308994229),(1512,4722789854223926640666),(1513,136905372672205),(1514,8634062634125302005960),(1515,927841589400092687),(1516,104575551798932480008347677),(1517,74962367014719950362837190),(1518,116009685147786),(1519,972895730904776839),(1520,2150183023526277184971203076702218),(1521,100059182276637),(1522,118211392684167),(1523,8043600130098720235574),(1525,123615100291544634567647238),(1526,1747451634491203618),(1527,122407096840658888262115334),(1528,1639371844329545772),(1529,3579078226248215167005),(1530,1819509228529131554),(1531,819754099772031030),(1532,133605831155925),(1533,117659958239255),(1534,1094503917571219669),(1535,981904030141407378),(1537,1085497268072374471),(1538,262466865186225991416331493382),(1539,282280555164959807612756787240),(1540,14698496147),(1541,16376045725),(1542,1117027412326662344),(1543,8966099522201434030248),(1544,1040448076048335047),(1545,8523382166934332694682),(1546,1035952723563528399),(1547,1896072624640639014),(1548,127007485845639),(1550,1666461612217483346),(1551,136350045290521),(1552,986406529585987784),(1553,1040450824424702118),(1554,120410416078987),(1555,12212194965348715659298),(1556,118211392708743),(1557,1040449725651321031),(1558,133605361377434),(1559,436900844861259805),(1560,1878064824006098994),(1561,576512432571498534),(1562,16241336434),(1564,1040450275608436886),(1565,2031798),(1566,1310815),(1567,1040450824827379878),(1568,1769567),(1569,1049465171377447046),(1570,16711950540),(1571,129207784546474),(1572,129758144315435),(1573,113260302041103),(1574,111225898279992691517685777),(1575,576504185160458262),(1576,12617969311018801094687),(1577,7600896314770914394139),(1578,8855274911783164182555),(1579,837756402579759239),(1580,6774919088359350094984720541106190),(1581,1657386792527921249),(1582,1089970077414260850),(1583,837768498281513018),(1584,1062949579429642294),(1585,10551960991959693385750),(1586,8523413693231168536710),(1587,1094503917571063974),(1589,10551929466762301792281),(1590,1117012560865607769),(1591,8265123232005697019962),(1592,132506923630768),(1593,12322906976431257542726),(1594,6774904225824438227951665614864398),(1595,73450730012249808406995078),(1596,1067476821309317323),(1597,136905507045564),(1598,8486321992267675230262),(1599,1657391190910009447),(1600,133605831221461),(1601,297137347494716228791800496162),(1602,614091105900292572029304602831),(1603,16712040629),(1604,16174776493),(1605,7490215850328657715346),(1606,136905036882101),(1607,10603995169),(1608,10603651102),(1609,12215107614),(1610,12765628834750780792858),(1611,136905372737753),(1612,134156593750204),(1613,1630362445917470779),(1614,86871888371745),(1615,1094503917571219657),(1616,1094506666551582924),(1617,136905507037415),(1618,13208386729564038815782),(1619,65894353330339971014918343),(1620,15100797073),(1621,9187568546825404866761),(1623,512567325562958454493633200154),(1626,4722776353871411855374),(1627,13208386729564038815799),(1628,8265069165717538734161),(1629,1098980575740788892),(1630,1116991675178483832),(1631,1062225701984066208323351543830),(1632,13355924648408021327914),(1633,72846414748459278966317232),(1634,963879732268687506),(1635,124806650757288),(1636,98967590600871),(1637,8929151952371149840465),(1638,1121520016971915467),(1639,1099011914909573335),(1640,1094495120471548039),(1641,1012654900665982928595003260938),(1642,120410080764061),(1644,75263934283211826116313222),(1646,120410617364555),(1647,8486430102296889712670),(1648,7890714018136336801458602056630287),(1649,968361341193633816),(1650,98967590600728),(1651,1053941280395296874),(1652,100948885029553636389298190),(1653,98967590625448),(1654,927840490828922958),(1655,981870484633411611),(1656,708167594684214036332414230542),(1657,16712098024),(1658,8486484121854260568154),(1659,8265123242997524987979),(1660,27505239328229385457360910),(1661,1053944579600334891),(1662,4464548966684787605536),(1663,67707889381477186628796509),(1664,1008905284121591904),(1665,4464548966684519170080),(1666,711654509138894875),(1667,113260301639771),(1668,6862891406993494630427),(1669,963872585442344983),(1670,1035926881885814886),(1671,9187573047676253159636),(1672,129206509478058),(1673,1117019163639873575),(1674,12322888959833657655327),(1675,411077715929231053555777610326019267510278),(1677,1441222257086529568),(1678,123151745032223),(1679,12322888959833724805134),(1680,134705208270977),(1681,1008919572671356943),(1682,16644964481),(1683,12765583798204147130397),(1684,1010270902122921203043815292947),(1686,3948013091777675517969),(1687,91284894117785883143143462),(1688,50180425894264476946820392258879422498),(1689,963870386419318807),(1691,129207314800655),(1692,262471398731836522570574807046),(1693,13893156879),(1694,127007485730951),(1695,1085466478256726161),(1696,1914089222441812010),(1697,129207314800787),(1698,1040450275608486038),(1699,129207314800775),(1700,316941969976580766386052390937),(1701,120410415964299),(1702,117570471193471488694116358),(1703,136905574195431),(1704,96723215973965199523151904),(1705,1085496716705767594),(1706,8966135553199758000274),(1707,117570471175457090184601610),(1708,8855419025868774957083),(1709,1085496718316142761),(1710,18777373921608059924081185396179214370),(1711,264946977058585738679398146062),(1712,16174653597),(1713,16712097980),(1715,117570471193476436697694214),(1716,1630427866926506043),(1717,891425031574052344718489354278),(1718,16616688732437931716369072554770653190),(1719,16175161520),(1720,13466420430076284846086),(1721,132507057684680),(1722,503637843795665278203456558679590902759458),(1723,1360119526280503334),(1724,16309199036),(1726,123314123386407213708361757),(1728,2028404384168011861222356397735951),(1729,2596388618048186549767325564010527),(1730,1693423836756484184),(1731,129206173704365),(1732,1414189110893436978),(1733,8892109854235006476430),(1734,16376496189),(1735,11142108172536653242382),(1736,299614436646806670544692674594),(1737,16710967385),(1739,1639371844329496620),(1740,119861130223711),(1741,132506654736553),(1742,132506654941360),(1743,62128715694112),(1744,113812742193227),(1745,136905372819687),(1746,16175161393),(1747,12027736552154121953286),(1748,136905372786861),(1749,10551947481162623221791),(1750,5801348568476083368658189708673056),(1751,1121524415823708348),(1752,247607957051781775102520213519),(1753,38689205319406831163146266),(1754,981886983952621703),(1755,6863008500583537827867),(1756,8080601732130087682126),(1757,1117021362931564587),(1760,132504641413265),(1763,13208332681419566997542),(1764,136353267761230),(1765,1116992775227015336),(1766,945841687614447643),(1768,1080962878159519856),(1769,111829881506892948957519927),(1770,539769061058762446553242501160),(1771,122407096840672632358789126),(1772,16617317566374386972368890591663177734),(1776,1080992565912535083),(1777,927843788423381007),(1778,131948912320545),(1779,86444025683444278969499672),(1781,981883686357368922),(1782,1116958684124274711),(1783,4178636939805184104236677517795350),(1786,708163969013848120573620240416),(1787,8670987648569691291786),(1788,9187573047673702678696),(1789,9003105606939157668054),(1790,174244678749431240544524034151255879729184),(1792,284753715345052498618726211606),(1793,38689795628729638756933664),(1794,8523413693781259894935),(1795,9150666047630171045977),(1796,708167595791243879977809338390),(1797,1022435325195247754),(1798,5801308950768048777618012655312918),(1799,1121529913046417559),(1800,2312459644815663563120083932020767),(1801,927803652155514904),(1802,8043618171433854951451),(1804,11326598117526849339407),(1806,8670987639219748421766),(1807,1080981565830078553),(1808,963872581348958266),(1809,1094495120403980427),(1810,1117005966950203407),(1811,6973355707450805149722),(1812,1080925489058799639),(1813,80273610948729),(1814,166033839439910),(1815,102261091418145),(1818,8080642294766793973914),(1819,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc197890b0519 0x1c7c063810f03b2 0x20c24b8c4f02ae 0xbd440084e1104a) (w 0x3e414788af0c16 0x5e442c88130fa2 0x21840c382f90f46 0xcbe232805310da)) (q (w 0x2bcc4218179023d 0x1e8c0c3832f0982 0x345208fc05305f2 0x218441a88af0d1a) (w 0xda41c38825185a 0x10242d4849f09ca 0x1e8c197826d023e 0x47e0c3805305f2))) (q (q (w 0x61e6b1882d0261 0x315c0c381431879 0xcbe4fe8cba830f 0xbe40c344658b6a) (w 0x315a0c3c2f51242 0x11b4620449785f2 0x61e0988187093f 0x61c17a82f91b69)) (q (w 0x1e7425e882e830f 0x146e1bd89ce89c3 0x165e0988ccd0935 0x1f3c2d8c9cf1881) (w 0x184617c8131026e 0x148c51f88f31549 0x72c1a3850f0a52 0xbe409b81870c22)))) (q (q (q (w 0x36640c3c1311496 0x1e5425f88168c23 0x18c617c86259a0e 0x3b42368449068a) (w 0x61e09881870c22 0x24dc308c4bd0ef9 0xbe414681870ca7 0x50c24b469385ea)) (q (w 0x12645a785e309ae 0x100c668826b138e 0x28f2135c6930262 0x26fc18f849786f6) (w 0x4c434980ed137a 0x4c44e384d28eef 0x207438a88208f13 0x26d46258097097e))) (q (q (w 0x17842d589350bce 0x59c62b818f0286 0xe9422684d70936 0xc74558855309a6) (w 0x61c09887770f12 0x25e272826b0d26 0x28e422483f91609 0x25a2f3c131138e)) (q (w 0x219204bc2f905ea 0x12fc3ac477783ea 0x4940a447898e9a 0x13941358b18824b) (w 0x1a4c07685e7030e 0x13a42884097812e 0x72c54683490806 0x179a04bc693012e))))) (q (q (q (q (w 0x159a135c40314c6 0x139c2f389e50702 0x1a4c076809704d6 0xbd413a456785ea) (w 0x14ee29d81b5053e 0x16142a78d870401 0x14ec0ff82f5105b 0xfe423585e70702)) (q (w 0x2a3459883490a1e 0x25c13585670396 0x1c098869301da 0x1e6a04bc1870012) (w 0x1bf2135c83b0972 0x14ee499877d0972 0x272a04bc097030e 0x61e00489bf081e))) (q (q (w 0x25a015c0090055 0x168414f409785f2 0xd3c269456792de 0x4c424d804d0782) (w 0xa3425e86850712 0x13945a5809705ea 0x6922d0c92105f2 0x25c17a8df71812)) (q (w 0x126a2f3c5a1070e 0xe1c2f386939382 0x68a2d0c9210b42 0x16a45a58097125e) (w 0xa6c4dd45e78806 0x100c04b85a90bce 0x1df61c684948bcf 0x298c4e38b8f034a)))) (q (q (q (w 0x168420185e709ca 0x1ee22d0c0970262 0x1e7a2f3c6850972 0x7a225cc83f0972) (w 0x15b438a800f0462 0x21c1d580350aa6 0x168c1e085ab008a 0x271c53d853506fe)) (q (w 0x134c226846b087e 0x244c4998e0f0262 0x179c312826b15ba 0x3ac25c809701ce) (w 0xa7414d85a11b32 0x11621f83be806b 0x1120f4c5bb0c29 0xd426984e50716))) (q (q (w 0x39c2f381310c4a 0x16846cc80eb012e 0x11602883c4806b 0x136419086cd1265) (w 0x112c226846d0b56 0x101c5c785a70b52 0x2e5a075c13104da 0x26f41fd831f06fe)) (q (w 0x12e407585e70262 0x16846cc803504d6 0x14ea075cc41012e 0x4c4075844708da) (w 0xbe42d08d99006a 0x1a1201ac5a10c62 0x194a075c8d7097a 0x9ae17a828d0b62)))))) (q (q (q (q (q (w 0x4c401a813716ca 0x1134269403591c6 0x25c71587108537 0xf0609880351496) (w 0x30244dd837b1371 0x25c1e080e7080a 0x14ea1e0c131006a 0x4c41e0843f9496)) (q (w 0xe2434943c1806a 0x24d415987888973 0x292c1e084b90a6b 0x12521e0c0350262) (w 0xf0429d45a18706 0xd60988035093e 0x6dc10e897d0bc1 0x2d6c2b741b79582))) (q (q (w 0xf065b28ac1036e 0x2c2a24fc1291749 0xd22d8c31d074a 0x1844146403585f2) (w 0x9aa2f3c93705ea 0x9ae47181310f9e 0x292c233846b1669 0xd409884d30c23)) (q (w 0x9ae17c826b006b 0x248230ac12b0f95 0x39c485426b84d6 0xd601a826a8c4b) (w 0x151407d82e3133d 0x2cdc26c84990eda 0x13840fa8b4b0812 0x30241b480350092)))) (q (q (q (w 0x12e407583c111c6 0x25c14684bd14b2 0x134c471813705ea 0x302407540498262) (w 0x1244e7837b0972 0x238c04b813109a6 0x12e40494049826e 0xe942c383c30132)) (q (w 0x179c53a8523139e 0x238c04b84d309ae 0x4c40248035026e 0x9ae0478b8c8093) (w 0x25ba024c2f90091 0xd0c5d683bd034a 0x6947058a8a8783 0xbe455644e189d2))) (q (q (w 0x227c26b8cc30132 0x271c1bd8b9909c2 0x1441e0846d08d6 0x4c44788343078a) (w 0x14d40248035012e 0x25e2d089fe806b 0x4c452582f90069 0x7f428740358092)) (q (w 0x13863be89fe8093 0xd43c584bf0fb1 0x24d41548788897f 0x12fc09b81311496) (w 0x16861bd89c6897f 0x2e5c24a45e78262 0x4c426984bf0bce 0x1e2c25e87da8bcf))))) (q (q (q (q (w 0x273c25ec96b006a 0x12fc2f3813116ca 0xf1404c892a897f 0x4c425f84d28bcf) (w 0xe945da8584897f 0x23c44b789db121a 0x194e1be89c68c63 0x14ea349c3a51581)) (q (w 0x238c0988a4b097e 0x28f407544bf897e 0x3ae09b84b91812 0x125429a85a109a5) (w 0x12f409884bf0806 0x87e10f8d32897b 0x3aa25fca4b0261 0x12fc09b84d30a36))) (q (q (w 0x4c2075c131097a 0x3ae07588e3087e 0x2de44e3840314c5 0xff44ff413788ce) (w 0xd461d443f863a 0x12fe0038392897b 0x14d64ec803512c5 0x14ee2728c190349)) (q (w 0x1f62095c12b15d1 0x258c25d86cd9312 0x57c1344035806a 0x12ee615886e84d3) (w 0x12f40988a4b0069 0x11941438912806b 0x165c604812d0a76 0x14d41348c250a36)))) (q (q (q (w 0xd452584d31ac6 0x4c4075818b097a 0x9a62918b3281d7 0x4c425e8a4b0a69) (w 0xd428d8b0a88cb 0x12f426984711496 0x135c23280eb0262 0xaa43b340358262)) (q (w 0x4c61a3897881d7 0x1232154ca0f1929 0x1e52232c0350226 0x5c43a544bd82f2) (w 0x165e0c287648a6b 0x1d6238ac03513e5 0x165c424477d8566 0x1f6e2dc8a5c8f13))) (q (q (w 0x2dc3af81810e7d 0x70c321822e816f 0x12f441b4643806a 0x20be0bc8d1c897b) (w 0x21be12482471bd5 0xd440c82a91091 0x221e0b8872c8553 0x20fa29ac16b0a69)) (q (w 0x1e5a44fc81707a2 0x209245dc8371b56 0x17bc42148d78bde 0x183e01a860e91c7) (w 0x32743bd816b0f2d 0x323c68e87969217 0x24ce15685fe9243 0x379249ac05d0135))))))) (q (q (q (q (q (q (w 0xd438f493787a2 0x1d340bd876c8e3f 0xa943f3417b8a6a 0x92462f45358ece) (w 0x38bc3fa4979848e 0x1d9c0678c6292fb 0x266601a87e70f3e 0x1f9a4cfc17514ed)) (q (w 0x1e8a4d2c85d0386 0x27d24d3c84f02f2 0x15742f149b1806a 0x26f66638df89373) (w 0x5524e0c52f0b01 0xd40ac4155806a 0x10ce01a843282b3 0x1332268c03509a1))) (q (q (w 0xd40ab44cd806a 0x60e01a818282af 0x1232247c035091d 0xd4245448d806a) (w 0x133e01a84ce8917 0x10da265c0350995 0xd421c4437806a 0x10d601a84348873)) (q (w 0x2322248c0350921 0xd41db48c9806a 0xee601a83b8876f 0xeea1dac0350769) (w 0xd44a243bb806a 0x236e01a88da928b 0x17a24ecc03513c1 0xd439245e9806a)))) (q (q (q (w 0x1c8e01a87228e4b 0x1c9a457c035115d 0xd451b4727806a 0x27ce01a8ae493c3) (w 0x2b824fac0351465 0xd45bb4a05806a 0x286601a8c58941f 0x2f6244cc0351131)) (q (w 0xd424e4a2b806a 0x28ce01a8b3e893b 0x225a51bc0351575 0xd444a4897806a) (w 0x293601a8c74912b 0x33c2470c03511c1 0xd43614a73806a 0x29e601a8d028d87))) (q (q (w 0x26b253dc03519f9 0xd454c49ad806a 0x2a6601a8c329517 0x23fa556c0351b05) (w 0xd46d948ff806a 0x2aee01a8bd09563 0x3522566c035185d 0xd46cf4ae1806a)) (q (w 0x2ba601a8dfc95cb 0x2332579c0351b59 0xd467448cd806a 0x1de601a8778960b) (w 0x37ba593c0351c11 0xd47064b3f806a 0x2dde01a8ba296b7 0x3e2029c03500a5))))) (q (q (q (q (w 0xd407140f9806a 0x2e5e01a8e0281c7 0x28b247dc03511f5 0xd46314a2d806a) (w 0xd601a811e9743 0x23ea08fc0d10ed1 0x1a9421b4ba381a2 0x2fec10f878a974b)) (q (w 0x11b428d8b5e843f 0x2f4617b8190975b 0x23562da88d516a9 0x15862b08d870b09) (w 0x1fbc3fd8d5f0ee5 0x220c6844bd98fe6 0x9c0154be982aa 0x2c4e58984908057))) (q (q (w 0x300622f84630ced 0x55a60cc2f90fd1 0x21c1e2487b90f6 0x2740308192810f) (w 0x133c1d1857c9837 0x30961eb86bd0dea 0x1fa25efc0ed17bd 0x20c1dc4c2b85ea)) (q (w 0xa7c17a869c985f 0x128c267469d8baa 0x4040ab4c338792 0x22c64588158986f) (w 0x30f6003800d01e1 0x1342620c1850ed1 0x19ba62bc61b0d7a 0x8a262cc415015e)))) (q (q (q (w 0x7544c0422983aa 0x8ac0538041003a 0x24040ac8157045a 0x284a4c0c27f1146) (w 0x306c0504c63880a 0x306e29685868143 0x21c2634c5bf14b9 0x7746414c7583ea)) (q (w 0x32561148d309907 0x260633589810609 0x7cc30082a10355 0x8ac0de81c103da) (w 0x17a264ec901045a 0x32a43d04cad9146 0x1d1c620884d02e2 0x512620c7690302))) (q (q (w 0x27820a2c05d0236 0xa9460c4cb183ea 0xb7438f4c198ed2 0x109c2f985e11882) (w 0x30d44364cb38472 0x8842a14cbb88e2 0x10cc4f984ff0906 0x1a5c33a835306b6)) (q (w 0xaac42f8bed17ea 0x1a941ce82311412 0x1c5438f86d3132e 0x61439388af1132) (w 0x21b459688330ed2 0x32ec42685f5186a 0x17742f0855305ba 0x32cc434898710ca)))))) (q (q (q (q (q (w 0x11343e6881110ae 0x1a5e2138411063a 0x2b824f9c35f13d1 0xb745724c358be2) (w 0x4b6096849a9967 0x2ace2cc8ab30921 0x32ee34f89170915 0x12d24d8c3eb1361)) (q (w 0xfac2484ccd8d4a 0x336e49e87a299af 0x1242674c4db10cd 0x35c42ad46ab8d56) (w 0x1a3c451815699e3 0x274025806899fb 0x17d468040698786 0x14bc690814b1a07))) (q (q (w 0x341e26985d70baa 0x341c684c4d3124d 0x16142968d729a2b 0x34566848d150b0e) (w 0x34662fa85f31095 0x345668a8d1d89a6 0x3422695c56b0bb9 0x2cb268acd1516da)) (q (w 0x16042e78d338f86 0x15a468a846d1a32 0x34542368d19165a 0x177c1758d029a6b) (w 0x2a1418f4c8d991a 0x3494233846b166a 0x34d668a8d35124e 0x21b26a4c5ef1001)))) (q (q (q (w 0x17d44234d5f8bde 0x35c62f988689acb 0x1d9a6b9c15f0321 0x29d45334d7b854a) (w 0x21226bfc05b063e 0x14b454b4d838bea 0x161450485870ad2 0x17d44264a979ade)) (q (w 0x266c5038d029b0f 0x341c54b4d958bc6 0x341e68e8d091a6a 0xdec18f852d0bad) (w 0x34745b688d51616 0x237410f815891ab 0x23546834d1d918a 0x346246acd351a12))) (q (q (w 0xf12683cd2508e6 0x235426b835f1ae6 0x35ce2f788669a13 0x1b846a482ed0249) (w 0x24c0da80090186 0x49603582310496 0x35ca0dac5ef1979 0x11cc68489cd024a)) (q (w 0x154c18d83c5128e 0xe241b4835f13d2 0xd942c0856b00ce 0x3472033c8d51a0e) (w 0x1ba417b82f51146 0x136c370853f11d2 0x13a46c38b2f1aca 0x251c1188d351ac6))))) (q (q (q (q (w 0x1ac1b285810aa6 0x360c1b48d07078a 0x19c493835f13d2 0x176c2e9412591aa) (w 0x16040338927024a 0x2f1c46a8d0706ca 0x23541af8d07077e 0x4964d088e880cf)) (q (w 0x275c2a98369059e 0x126407d85e105ba 0x11c46c184270842 0x19c1bd831f11aa) (w 0x56c0c842cf870e 0x249c26b83c50286 0x126421385e1059e 0x23541bd831f0842))) (q (q (w 0x5740c8415b80ce 0x178449384d70286 0x25cc092415d884e 0x2e8c46f41259b06) (w 0x20a409288c511ba 0x56c190815d08e2 0x154c24c82dd01f6 0x109c4eb84210bc2)) (q (w 0x23542268d35063e 0xe1c1bd836900ce 0xbcc4b285a4824b 0x64409686150a76) (w 0x358c5a281430ada 0xc7c26b8a5f0b6a 0x11c424d8c091616 0x235469a8d251a32)))) (q (q (q (w 0x10320a1c12500ce 0x1254604842116ae 0x49403388d51a6a 0x6c40da41438286) (w 0x30240adc1af035a 0x4940a18a3d0972 0x50e2f7876a824b 0x1dac496815f0f45)) (q (w 0x17bc0b3806b089a 0x34d446a85ef106a 0x135c1e183bf0642 0x109c6a7415d924e) (w 0x6b653a8569063e 0x2354033815d148a 0x23e421a415d9a6a 0x24b40af879e8363))) (q (q (w 0xefc1e1832100d6 0x17cc418876702ce 0x34d40ae8d1909ae 0x33c20aec8d5089a) (w 0x7bc0fb80cb003e 0x2f0425a848b0746 0x1a94358853f0a8a 0xfac3828707132e)) (q (w 0x34942388d18859f 0x23541be8b9d063e 0x2a5229dc15d00ce 0x34d4692853b0f8e) (w 0x18560ae812500ce 0x1c1630a8c9711a9 0x203c3e482cf1839 0x35c426d83eb10c6)))))))) (q (q (q (q (q (q (q (w 0x20fc42e876710c6 0xe9452f87051062 0x113469a853b139e 0x17cc0ae8369024a) (w 0xe4a167c61511aa 0xb3c29d8a9316a2 0x49403388d51a6a 0x6b468c42cf82ba)) (q (w 0xb3c03388d5124e 0x62c2f78784835b 0x62e08481131236 0x178430ac2ed17a1) (w 0xfac0c589188e0b 0x1c1e382828d1a92 0x20d66a4818b1341 0xb7453785531ae6))) (q (q (w 0xc843838d5f0bc2 0xe4c26b8051078a 0x14ec09288e3063a 0x34d4226815d06d2) (w 0x235421381ad08e2 0x357c2d385e10596 0xf1426b83210e0e 0x14ec1c988e300a2)) (q (w 0xc74213842108e2 0x49446a844d1a6a 0x1c1e0d6815d06d2 0x19c46a8d3508f5) (w 0x17cc3fe40678e0e 0x23162f987808e0f 0x23761f581091231 0x1e7a46fc5f3107d)))) (q (q (q (w 0x44c4e6892d8be6 0xfac46e8919118a 0xc8430a828d0e0e 0x13a46b885cf0a12) (w 0x237c52f85dd0bc6 0x14ec4e78a8f074a 0xb3c0d6806709ae 0x1134092815d06d2)) (q (w 0x1d9a033cd3511aa 0x23cc46f41258be6 0x20c20aec0fb0206 0x288c6b841ad8be6) (w 0xe9403588df14be 0xc841df83c506f6 0x4940ae81ad1746 0x273c54788c5125a))) (q (q (w 0x59c269844d08da 0x19c26b818f031a 0x11ec04c89da859f 0xc6418e85690b0a) (w 0x18564d78b9a8a77 0xd7c46ac0990789 0x268246ec31f1b3a 0x23ce2a9849506d2)) (q (w 0x252c1908ba30285 0xa346a48dcd11e6 0x10842f082dd05d2 0x15ac0da88dd084e) (w 0x271c5ce8d730c2a 0x349448d89550a76 0x59c269844d059e 0x19c26b818f031a))))) (q (q (q (q (w 0x275c4798d488287 0x109c2f082dd1ae6 0x2a4c1c9849901f6 0x2e740a1861116be) (w 0x134c210831b063a 0x92403442cf9a4a 0x56c0da808b0066 0xe4c167899305d2)) (q (w 0x2a4c5ce85e10ad6 0xc74213842113ae 0x2d7c033818f0636 0x135c2698d250c22) (w 0x23544a340338286 0x1844019847b06be 0x19c26b84d31a4a 0xfac6b840338286))) (q (q (w 0x1f3c1d288df14be 0x187c350843516be 0x23140ae816713de 0x11cc238831f031e) (w 0x634496812501a2 0x113423681ad00ce 0x135c0a18033192e 0x3ec4d0403389a6)) (q (w 0x2cea034c5530932 0x50e210847706ca 0xda40a180690f65 0x23a42b48b2d16be) (w 0x15746c182dd167a 0x340c69085e11a9e 0x34645e68d950ad6 0x1754019892700ce)))) (q (q (q (w 0x36542b58d031a42 0xcc4938d19179a 0x8044bf403380ce 0x12fc5af40678726) (w 0x1a64a58b2d069e 0x50e01985f51031 0x2c442a98ab70d45 0x56e26d83291542)) (q (w 0x1b3c4d181f51981 0x57626d814309f6 0x17dc6eb83f10921 0x7c42ad86eb0dde) (w 0x268c660819903f2 0xdbc36a86cf0d62 0xfc41308ab2859f 0x14ee375855a897f))) (q (q (w 0x18560fc81f119e1 0x183430fcd8d058d 0x12fc30a8cc10dd2 0x107c2c946a386de) (w 0xf9c37186af12a2 0x17dc30a89051982 0x21dc3518117022a 0xc1c192832d059e)) (q (w 0x34642b884ef02ba 0x1c0a0aec4db0286 0x25442428b73083e 0x2112167c53f0dc6) (w 0x7e430f44858bea 0x45425f461f822e 0x1244167848a897f 0x180c387867707ce)))))) (q (q (q (q (q (w 0x84192861f097e 0x21d443b84fd09f6 0x1b9c30686d10d62 0x57429f86e90dc6) (w 0x15a42c085130b9e 0x56c4148b2d072a 0x171c68c844d09b6 0x50c1b78485124e)) (q (w 0x2fe469987be8043 0x23ac0108d870b6a 0x174a010cd19124e 0x16d42d18b5706ca) (w 0x5765e98bd482b7 0xc6418d846f1635 0x1394010815b02ba 0x346449380331b06))) (q (q (w 0x2f4c5ce40219aca 0x3464493802102b7 0x27042e78c8c8043 0x249c2ae88d1059f) (w 0xb3c2c043259a32 0x37ea167cd19124e 0x23ac5508d870b6a 0x20a40a18927089a)) (q (w 0x12162e989268287 0xd9424285b51635 0x2cb40a1815d0636 0x139416785530ad2) (w 0x8447483251b06 0x346449380331aca 0x50e67984e88043 0x23442b48b2d1666)))) (q (q (q (w 0xcc010852314ea 0x35ca010cd19124e 0x235a0aec021139e 0xb3e0108033139e) (w 0x2182192c5831abd 0x121601085ef139e 0x18346a4818b0589 0x136429f86e90596)) (q (w 0x238c1b784d717f2 0x574167803313fe 0x178416e8a6f0aa6 0x2e7421385a704a6) (w 0x10840108471063a 0x1dac06987ea897f 0x924382461f8bde 0x6d424285270b0e))) (q (q (w 0x154c2b582e91542 0x62c6a48ac10bc2 0x113434f89170922 0xb3c1b784d7084e) (w 0x12fc19283eb02ba 0x27fc4718467123a 0xcc18e8421173a 0x20d20c5c02108e2)) (q (w 0x17842a982dd05ea 0xdbc26b84271582 0x62c5e0861f02ba 0x1134233891d059e) (w 0x27fc47184bf064a 0x11c40198421173a 0xb1a0aec31d0042 0x2cca0c5c2110412))))) (q (q (q (q (w 0xb3e18f89c706ca 0x2c6c4718ac31541 0x11344e38485123a 0x35cc01988d70042) (w 0x121427482ce890b 0x5740198b19173a 0x273c167c021064a 0xb3e1678bd30042)) (q (w 0xd940ae84f31669 0x2182192c0210b06 0x281c0da44858bde 0x160c19284850a4e) (w 0x16042f1899b0042 0x842c18c3a836b 0x20c654891a864b 0x121601988d71c4a))) (q (q (w 0x57418f8231128d 0x22c417a8dba897f 0x1dac4e3891d01a2 0x246a30fc0210b06) (w 0xc9425f861f05f2 0x15a426b8167090a 0x17bc0108583036a 0x178c10c8cea836b)) (q (w 0x35bc48a8aaf0a4e 0x2c2459a855d11a2 0xb3c2c1815d036a 0x17cc42e415d8042) (w 0xb3e17c87e6836b 0x344069892d0be6 0x349423681ad024a 0x2662192c15d0042)))) (q (q (q (w 0xbdc17a892d02e2 0x10d435388a3024a 0x84692846d035a 0x1c1c2f9844d02ba) (w 0x6b41f5832503ea 0x5740108d2508da 0x12fe0b88c6a890b 0x32a44da86590e89)) (q (w 0x12142f984bf125a 0x10d435389011146 0x6b422683eb064a 0x574692812508da) (w 0xbd438343258042 0x1d415288c10fce 0x5744da81250e8a 0x31ac4968ca90be6))) (q (q (w 0x59c37489011146 0x154c26c84d70a7e 0xc946b88a5f1a1e 0x11c4092846d035a) (w 0x1204010815d1a4a 0xb74180432586de 0x126c6b1870701f6 0x26d42368b0b025a)) (q (w 0x8469284711952 0x2b542fb412d82ba 0x2fc4350868d0dd6 0x41408386410c8a) (w 0x1b8446088e10406 0x1c1c6f082f30602 0x349423681ad089a 0x203c3e4853d0042))))))) (q (q (q (q (q (q (w 0xbdc16e815d118a 0xe944e6899b0bc6 0x26d403a812d06d2 0x32a43a2832511be) (w 0x34942388d07063e 0x4162f9815d0042 0x3ec21a88f902a9 0xe945a7849b07c2)) (q (w 0x4b628481b4820f 0x277c380859309b6 0x103421a80090d3e 0x13a46b8803307c2) (w 0x173c2d5853d14be 0x3440b881070bba 0x6b4082892d024a 0xc9446f844d08da))) (q (q (w 0x846838471063e 0x4b20dac15d1a4a 0x3ec5d183210652 0x13a42e781b50932) (w 0x5c40838a5f0bba 0x1134082892d01a2 0xc7c092846d035a 0x846838d2508e2)) (q (w 0x57419288df0a7a 0xcc2f98820820b 0x5c40418a228067 0x17cc15282ce820f) (w 0x2c3446f8107125a 0x218c2b18a5f1ae2 0x11b40d6844d0be6 0x3494238831f024a)))) (q (q (q (w 0xcc08280211a0e 0x97414b402182ba 0x4160c684d48067 0x2974083c89b0ba1) (w 0x4b667e83b6824b 0x125424c836901f6 0xda407d889282bb 0x22e20d6c4950932)) (q (w 0x34520dac1130d56 0x36a467640218042 0xc0652e85c114a6 0x331c2b48b2f063d) (w 0x17041808da914ea 0xc0652e8c6914a6 0x268c27d8b590a7d 0x136c39287230da2))) (q (q (w 0x339c686891318ba 0x15ac2ae8cc70f5a 0x14bc28980210aa6 0x1ac46043258bae) (w 0x1cec17a83c518be 0x13f427d81c30642 0x17a439289010da2 0x317426d85130042)) (q (w 0x1c6466387ad1226 0x2c6758d0d12fe 0x15c46638011001e 0x161411885d70a5e) (w 0x1c40ab4011864a 0x4450385e2881b 0xc7a008cbc9064a 0xc040084325893e))))) (q (q (q (q (w 0x121630786bc8023 0x127e3bc8be90fe5 0x2d0c5e48d2b19d9 0x8d40df8a9889ab) (w 0x326c2a2839b157e 0x160e39189a303ea 0x2d0c5e48c8919d9 0x160c3f745ef8022)) (q (w 0x207c26d85ef05d6 0x1ebc2b882ab029e 0x139c4118203103a 0x33b401084d50b6a) (w 0xc040088b431792 0x1772180c0110eb2 0x252439344d595be 0x13ee19384fa8b07))) (q (q (w 0x10d22f7c0d10eb1 0x172a22dc45b01a2 0x27ba2e5c7271292 0x1a9421c461f82e2) (w 0x191661887228c83 0x19660cc819d0a89 0x17a234fc9d30e4d 0x31bc5ec46a39302)) (q (w 0x1abe4cb87268d4f 0xf0c1e2837b1821 0x2a945b085d48d9f 0x1b5618e831b0b7e) (w 0x35aa370c3d109a1 0x1a3445746e38522 0x1bbe01b809c8dcf 0x14362868bb50789)))) (q (q (q (w 0x1a7a381c2f7043d 0xb5c24c469f86de 0xdbc24842d78b3e 0x104c01f866e8b3f) (w 0x2ac45158a6b0156 0x182c0ab80170d62 0xd6408089f5115e 0x2562337c8970e2a)) (q (w 0xb1c01e801703e2 0x22bc30589f502ae 0x19da382c72311ca 0x19da383c44f08a6) (w 0x1c7a1e7c3cf0796 0x1de6171873b8042 0x1ece1948ba5115d 0xc1411e82411265))) (q (q (w 0x137c0e28500847b 0x4de23581368483 0x137e24a8c8b0931 0x11cc414c5290bad) (w 0x23160b88766906b 0x235607380ed0d8d 0x32ea46bc0210e45 0x151246ec4b507d6)) (q (w 0x209c3ca46af8d5e 0x2002413c4b5086e 0x44c3fe48df854e 0x9744f048e1907e) (w 0x23a65ce830091c7 0xc24186853f1019 0x220c0898b1291d7 0x1bbe377858691e7)))))) (q (q (q (q (q (w 0x8c447cc0211531 0x1bbe3f481c30dde 0x228c34bc69711e5 0x8446b85e9122e) (w 0xc7c37782f90f42 0x352c1bf804b1082 0xd141e183691882 0xd0c42f87ff066e)) (q (w 0xb84325404b878a 0x7140df807704fe 0x8c427f822b0e3e 0x154c2c085850a26) (w 0x1b440fa86af0a86 0xdfe39388f50e4a 0x2cac4208697063d 0x228c1bf88651bee))) (q (q (w 0x235c2f489171346 0x310417c87a10042 0xcdc19083c306d2 0xd0c42f87ff09ce) (w 0xf141a286bb014a 0x317459d886c86ff 0x161c1248247054e 0x1c9436884ff0a26)) (q (w 0xdfc3f481c30042 0xf141a1885f0642 0x2df43bb804a86ff 0xf141a184e706fe) (w 0x26cc436404b8ffe 0x154c1d2865b063e 0x2b944a482dd0bc6 0x21a41bfc0210e4e)))) (q (q (q (w 0x31041e183370096 0x12e1e2834310be 0xcdc1e18c4106fd 0x196e1e2834310be) (w 0x175c43689a918fd 0x2b941b0835f05ba 0xf141e18c4106fe 0xdfe42f87271292)) (q (w 0x10dc21c841307ed 0x1aee2af8d7e8d2f 0x8562f182150a99 0x7d43678b7510c9) (w 0xb8416f85e1192a 0x17a438f890105ba 0x1f3442b82fb051e 0x843ff8c191882))) (q (q (w 0x8435146ef89e6 0x204437786a380d6 0x1e8462087cd10ae 0x29f442646ef9832) (w 0x154c2be83d11996 0x1bd416e887f0bc6 0x3104411860f0e3e 0x47c4a247778042)) (q (w 0x3104377837f00d6 0x1ddc0108c190f42 0x2044351865a823f 0x1e8462087cd10ae) (w 0x20cc1bfc7771832 0x7746c0411f823e 0x178c06b85530af6 0xb8416f88331172))))) (q (q (q (q (w 0xdfc37a88a305ba 0x28b430785e90e3e 0x215c408811f1082 0x30643d08c410f9a) (w 0x210208fc0210ffe 0x1e8407d8113147e 0x8e408f437f9832 0x99470c88b8823f)) (q (w 0x278445180d705be 0x7d42f48a2d1576 0x14e232dc1130042 0x2b4447484af0a06) (w 0x21942ae8b9311a2 0x12c1e288330cb6 0xa3c1d687cd1022 0x1ffc08f886905f6))) (q (q (w 0x12e6208c190f42 0x1ac32dccad1171 0x30643d08c410096 0x2342025c0210ffe) (w 0x37dc4f484e70a06 0xb7c5c246a39a96 0x8d400e8d4d17da 0x251411781570466)) (q (w 0x228c48081f51182 0x1bbe01085e90c1a 0x924123899b18b9 0xda42a185530b0a) (w 0x268c377806b0786 0x1a8c43281f50e46 0xbec147804b1082 0x31043e688571022)))) (q (q (q (w 0x843ff8c190f42 0x1bba025c11f10d2 0xbec03886a3851e 0xb846b681568ddf) (w 0x228c06d82a10546 0x842f489450e3e 0xb1416f85fe8eef 0x19823f4c1531aae)) (q (w 0x23f43f489f51a9a 0x198601085e90c1a 0x215c40886ef10c9 0x30643d08c410f9a) (w 0x1bbe02587470ffe 0x1fa660c80710f41 0x1fa4419ccad02ad 0x30643d08c4106fe))) (q (q (w 0x12c3a386ef0042 0xb744dc404b8ffe 0x17a46d2898086ff 0x1f3442b88110106) (w 0x8460c87a11882 0xbea377c82310d2 0x1982351c0830d46 0xb84151807900fe)) (q (w 0x183c33283050eee 0x1a8c3d047478042 0x215c3e68c411832 0x47c37788651022) (w 0x12e3ff804b1046 0x28b208fc87b0609 0x79446846a3819e 0x8c46ad41e59ade))))))))) (q (q (q (q (q (q (q (q (w 0x16fc4e885d68ddf 0x20c1dd47778ba6 0x1f3660b87248f43 0x6ce10d805b0365) (w 0x86e3cf8c4d0e5d 0x10d23f4c93f108d 0x204639286a1150e 0x212a411c021115d)) (q (w 0x2e9441148419c3e 0x21960c28e1290bf 0x2082207c423081d 0x11c45b6486d8472) (w 0x2e8448f87a090f7 0x25a465c884a90ff 0x23f64da871e91e7 0x2466424836f0259))) (q (q (w 0x82e089820b02ad 0x320a48dc3d50771 0x16e46a7491d86b6 0x101c073844a8b73) (w 0x251c269491f8686 0x11542664927863e 0x24fe1fc8498925b 0x13924acc08b177d)) (q (w 0x141e49c84030a0e 0x25a62dd83fd0b4d 0x37824b9c0871255 0x16d42d149998472) (w 0x274618e8ca09343 0x346a312c0090c49 0x6240a245f38be6 0x1b862f886e0828b)))) (q (q (q (w 0x25a029c5ed00a5 0x24bc2704097925e 0x274e2f88c2489c3 0x2dda4efc14d16b5) (w 0x1c4b94a238be2 0x28ae0b98ae092e7 0x316252ec5690bc5 0x10ac4134a878616)) (q (w 0x73e18581ce904f 0x284a071c5f101c5 0x66430a45678ace 0x8261048c748c2b) (w 0x14a549c0210609 0x17c45cb40538b8e 0x4de23681368be3 0x38a0b9c1731869))) (q (q (w 0x17b425640e38b8e 0x74e08981d2895b 0x47e0388237023d 0x331a54ac52b09c9) (w 0x276a174c2eb05d2 0x126a175c20d132a 0x562550cac118f2 0x1fa43e64ab3818e)) (q (w 0x16023e6c847109a 0x311c2af85850426 0x1d5415988008427 0x205c08987ee909b) (w 0x44c2cf4ab78f22 0x29cc70a81568b3f 0x101c13785a894e7 0x2b0e46f87d484df))))) (q (q (q (q (w 0x1f9c56ac2a710d5 0x19be252866e95c3 0x206254fc213153d 0x24663cb88371232) (w 0x2332589c5f110d5 0x297a5a8cc4b136a 0x55a10ecd63043a 0x348c3cb4b5798ae)) (q (w 0x1e7c041882096b3 0x1216010848496b7 0x10ca5bac5bd1815 0x8dc39e4b778652) (w 0x152c3de8550972f 0x14e423584d28f7b 0xda419088dc9737 0x1d8a46ec3c3078a))) (q (q (w 0x2bec2a74ba381a6 0x133449b84ca95f7 0x10d45d187e2926f 0xf443fe4ba396ee) (w 0x27062af89c0974b 0x22f405a81a50b51 0x28e41c684470932 0x1d3251cc9ed0806)) (q (w 0xd6409f4bd1983e 0xcdc02289c2827f 0xcde52e831e808b 0x113422a8cd10519) (w 0x247c27285a886b3 0x1f925eac26d080e 0xdbc1db4bd992c2 0x40c682877297d3)))) (q (q (q (w 0x26ba5f8ccef0fe6 0xb8c3ba4c118ad6 0x30660fa8aba982f 0x260260ecdb70fb9) (w 0x844da874502ea 0x307e3e48855101e 0x231a612c4bf0ecd 0xea43d143d587aa)) (q (w 0xf1402883c08753 0x213a1e0c8a111e2 0x1332463c8251626 0x1af418284cf027e) (w 0x187430d86190cca 0xb8c55d413f85c6 0x2463b46198212 0x30c6159874a9627))) (q (q (w 0xa8c5f68d770bfd 0x1ec3214c358542 0x36412d4c4183e6 0x7740ea84fc81b3) (w 0x8562b2821484b7 0xc7a35dc31d0d75 0xef45804c1b9836 0xef6271833d193e)) (q (w 0x143c4a18bcf198d 0xcf42928ac91822 0x1d7a292ca5d063e 0x1fe20bfc74b02fe) (w 0x1f924a1c7fb09b6 0x115444c4a5d98fa 0x30460fa88a4979f 0x27ce5b089f3063d)))))) (q (q (q (q (q (w 0xeea5b0c0210bd1 0x843734c4d8d1a 0x7ee31d81fa98af 0x208a31dc4031569) (w 0xda44b34c598c16 0x152c455855098bb 0x2ff464f831e8aa3 0x30c14581469157)) (q (w 0x1242145c00d00ba 0x31d61f58bfd8226 0xdd22c1c5830afd 0x13bc1cd8211184e) (w 0x8dc0388980984f 0x215c1b3882a98ef 0xd9e27884eb1072 0x20ae3a280710f3d))) (q (q (w 0x215e4578899197d 0x31e60f582311531 0x17a263ec37d16d1 0x34452c4c8b98ee) (w 0x22c1e28321086e 0x1fd471081830e6a 0x1a9414687fd0eaa 0x60e17a882311b2)) (q (w 0x3236470861f0ecd 0x25b414f4c9f8f3e 0xf146b1803112db 0x25b2650c5f90012) (w 0x32846b180270052 0xa617a800905ba 0x8cc1558d6d13dd 0x21543e4879f046a)))) (q (q (q (w 0x2b9438f8767101e 0x60c17c802912db 0x208c305828d002a 0x2ea2014c2f50042) (w 0x1b5418f41838a46 0x2ea40c18529092e 0x382c2b38186892f 0x159e52d81cb000e)) (q (w 0xd1c23b831d1295 0x125c2b38ba90a52 0x52416e88fc8dab 0x8414f82670186) (w 0x11c424b82f51b6a 0xbe426b819102ce 0xe9c69e80090306 0x319c36a89cf147a))) (q (q (w 0x1c8401383470396 0xbe449040c39212 0x1bd44d4857a8293 0x8e4572860f05ba) (w 0x2ea428982f91242 0x3440d842678042 0x1e7c3b38c9f07d6 0x99c4208869107e)) (q (w 0xbd414680c305f2 0x60e0c184970ace 0x13a40c18b991889 0x30e1a38a5b0186) (w 0x182c5f88a7d164d 0x60e010882313ea 0x6c61d68c970021 0x28f42698a83139d))))) (q (q (q (q (w 0x182c0d8896d05ba 0xa3401080151046 0x342c0c1878c8363 0x6c652081b10307) (w 0x6c2133c46d17bd 0x28f20d8c26705f2 0xbd40d884d30a36 0xa7c29989068363)) (q (w 0x6cc50a80270496 0xcec2968bbf12b2 0xbd4004831f1836 0xe1c27287cf0362) (w 0x2a0d9c0c3147a 0x137c2e982ef0a5e 0x442df8a070842 0xeb417a80091366))) (q (q (w 0x9c2fc41b38366 0x6ce17c81b28497 0x11dc18e88e900d1 0x6cc1d68011178e) (w 0x2eaa061c1b10186 0x2cb41bd83a514be 0x2f7c07689cb147a 0x297a061c0090186)) (q (w 0x28f45ef8b2d074a 0x6ce06181b10052 0x6cc0c3837b063d 0x11bc07689bf147a) (w 0x30c0d8802917be 0x288a014c1b10292 0x3b44e540c38472 0x8e42e58a788293)))) (q (q (q (w 0x46c04281648363 0x332466389e68367 0x77e0ef850a84cf 0x25bc1068b8917c9) (w 0xd1e067876a841b 0x125e18f85b70ba9 0x354c1be85610401 0x101c0728a128a17)) (q (w 0x276c048808f034a 0x2460c481b2811f 0x1f12072cd270efd 0x6260cc819d1982) (w 0x35320d9c6c1099d 0x1be0ac815500de 0x1ed2297c2ab1ad9 0x159e3938945132e))) (q (q (w 0x12a2dbc2fd1709 0xa94615404b856e 0x12e3b4804b0ffe 0x12422fcc0210c1d) (w 0x1ac408689f50156 0x281c64446c1915e 0x1da61cf88a68dab 0xed23dacae70bc5)) (q (w 0x10bc1dc47cf8906 0x1f1a3ffc5f107a2 0xda450148698632 0x241e24c83e10936) (w 0x19c412c83e90b31 0x2afc37586ed0bee 0x83c0ed85750ab6 0x2a641ab803f0036))))))) (q (q (q (q (q (q (w 0x17a44808ca5045e 0x1c8c38087270da6 0x96626d86af0736 0x25342a7804f16c5) (w 0x271c1be85630bc6 0x10ec5dd43e98eb2 0x22542d585a30bba 0x1d9c27289c7089a)) (q (w 0x11b43b587590c22 0x1dbc528455b8ec6 0x1d642f587270da6 0x1d9c349846d0ed6) (w 0x156c02584db0f8e 0x271c236846b0ec6 0xbe4495455b8eca 0x330c26b8bb50132))) (q (q (w 0x13a401588ef12de 0x276c1a1846d0b16 0x1d642ad88f106f6 0x26043a6402b938e) (w 0x135c118816702be 0x1d843ab874f1986 0xdec2f489db00d6 0x271c3ac855b11e2)) (q (w 0x59c5598a1282bf 0x1d342ee84d70b36 0x228c0af8bb1011e 0xe941a1846d0bd2) (w 0x156c47889db00d6 0xac02589c70eb2 0x31fa015c3e90042 0x17ac2a9860f0dea)))) (q (q (q (w 0x2904182408f8ed6 0x8e42f4866b13aa 0x11b43b585eb011e 0x157c5cd408f8ec6) (w 0x271c236808f0ece 0x8541c28b62811f 0x178c271854b122a 0x23c2338b790ac6)) (q (w 0x23e23589c708da 0x57e23682f51875 0xc162368c2d1541 0x29f43b383d50e59) (w 0x178c3a585530ad2 0x1bd460c82dd05c6 0xac3b289c70c1e 0x3ec047815f0eaa))) (q (q (w 0x379a047c021060a 0x17a44518c3b05f2 0x1d542368a410042 0xac047875d02be) (w 0x23e2d588948057 0xf020afc2370e59 0x1b9c63943058686 0xf063868b72870b)) (q (w 0x1d2a015c02b09a5 0x108c50043e98202 0x2c244eb847a88d7 0x12dc396454b8aba) (w 0x27340c7874d0042 0x154c71344b782ce 0x1d941b789d70bc2 0x1d2c084802b0a96))))) (q (q (q (q (w 0x13543ae84b70eba 0x135c23d8c0d0842 0x301a26ac7590056 0x335c4b582b1055a) (w 0x1ac416282050922 0xb8c30c871f0c1a 0x42401085e9115e 0x1d840b384b70e96)) (q (w 0xdbc015875b0ed6 0x245c46b44b78eba 0x1d9425b84d68ab7 0x2ccc2a98d68896f) (w 0x265c5bb8763135e 0x8445787270d4a 0xd9425b89ff07c2 0x152c3b284d50632))) (q (q (w 0x1d9c3ac802b0eb6 0x12de3b38c97089a 0xed226acc670095 0x152e22984c906d6) (w 0x1a3419487b30872 0x21e22bac8af0d4a 0x1dac291876710ca 0x143e2878513054e)) (q (w 0x183c2ba86f50ec6 0x143e2fa850e8bd7 0x1236262842d0919 0x27e4040832b0771) (w 0x132422784c50916 0x128c482444f88a6 0x29c24644c58942 0xca45bb844f0872)))) (q (q (q (w 0x347c0408574891b 0x1ac424684c9085a 0x1236457868d0d4a 0xdaa2bac7cf0995) (w 0x33841dd836f0482 0xf2426389050c5a 0x23643698575079a 0xfac41187270d62)) (q (w 0x208c346832907c6 0x17d43b087570e9e 0x2a4402542418ebe 0x13641e684c7119e) (w 0x70c19085010aea 0x5943a980fb0896 0x3a404482f905ee 0x59c3b0874f0012))) (q (q (w 0x2c42fb436b87c2 0x70c6208297186a 0x26ec4be8753018e 0x1d5c3a782f705f2) (w 0x13cc1d683e10ec2 0x323c2f486511202 0x1d6c1b5875f0bea 0x2364358868d0482)) (q (w 0x323c39386d31046 0x2c63af85f5016e 0x8c43b28d6f126d 0xeec116836f0906) (w 0x2c404081c5065a 0x17a434688d91202 0x2c63af85f51046 0x110c67181631269)))))) (q (q (q (q (q (w 0x1134246875b088e 0x17d43b0874f0162 0x2dc3af8c8f02fe 0x512058c3e102ce) (w 0x59c04d42418516 0x1743af8c8f010a 0xa2a042c17f016e 0x110c08d81450852)) (q (w 0x2dc0bf83e1010a 0x2163af8c8f02ce 0xeec17f84890d85 0x208c2f4868d193a) (w 0x138c5b4411b84ba 0xeec1b4836f0eca 0x12c0a2c8230d1a 0x4640b2806b0236))) (q (q (w 0xc841a48751014a 0x1d4c0428ce30896 0x1d3c17b82f912fa 0x5fc2fa87610eae) (w 0xf840b3875f191e 0x242042c0b10ec6 0x37642ba409181e6 0x514040807b0a96)) (q (w 0xfac02587610e9e 0x22bc346860f0d7a 0x359c54c40818bea 0x143c0dd8303186a) (w 0x25f404083210656 0x1d843ab874f05ee 0x2c43b183ed075a 0x183c37a85e91202)))) (q (q (q (w 0x2442fa875b0ea6 0x1d7c647817f010a 0xbfc55d4081816e 0x1ec0f98117193a) (w 0x122c1d784ca80f7 0x7c19185f7098a 0x1ac422784350866 0x1ec35e868d0d4a)) (q (w 0x17d42f4860f115e 0x27dc2638be880f7 0x8e43b389b90eca 0x1d5c3a785e9193a) (w 0x12a042c5f50ec2 0x1a3404240b19ac6 0x18fc0b2806b115e 0x1d3c3a880a500f6))) (q (q (w 0x17d40b387610eae 0x17ac3ad407b991e 0x31c671802f005a 0x1ec00a808902ca) (w 0x1d4c2fa87610e9e 0x323c0b383ad05f2 0x1d9a03dc1671322 0x178c2a9855d148e)) (q (w 0x1ac4248836f0eca 0x17d430788af0dea 0x191203dc07b01f6 0x177402585ab04ba) (w 0x291c2a98c3b14be 0x2162fa860f0dea 0x154c2ae86df0ec9 0x2143b382490b0a))))) (q (q (q (q (w 0x17d439389970ea6 0xbe417882ef19ca 0xbdc4be807b191e 0x323c0bf82f90102) (w 0x125a03dc0b70ebe 0x18c04d4081965a 0x2f0c3a84085878a 0x30a404d805d19c6)) (q (w 0x25d202ec08d143e 0xc8450f40f389c6 0x1d8c0e18501022f 0x13646e9804b01e6) (w 0x1b4c3ac808d0902 0x3ce39289510e4e 0x237408dc1e30095 0x28a426384c90ed6))) (q (q (w 0x1d942a68553149e 0x8e47168c1103d6 0x70c647808d0bea 0x19c1e141458ea6) (w 0x19e04284811b16 0x293c06384c9086d 0x109408c855302ca 0x26c1c9875100c2)) (q (w 0x287c1e18d3d0642 0x323c04680850bea 0x1d9c0a2876302ce 0x1d6c04880f300ce) (w 0xbdc4be808500ba 0x17a4480808d0ea6 0x22bc352860f0dea 0x5fc17c807b0eb2)))) (q (q (q (w 0x17d40b380b7191e 0x1b3a02ec4810ebe 0x30443b1849908d6 0x28fc3b285710472) (w 0xd84192875080c3 0x1d9c2c08a1f0496 0x265c2a1855300c2 0xda42f487271202)) (q (w 0x126c042897d03ea 0x28fc0b282f70eca 0x1d7408e85f5011a 0xbe43a9809100ba) (w 0x2dc3af8c8f02fe 0x143c3b1406182ce 0x2f7421c83210652 0x1264063875907c2))) (q (q (w 0x183c45786f50d4a 0xbe43a9811d0bea 0x2cdc0254067991e 0x2941818c9c80f7) (w 0x59403580890ea2 0x1d5c3a785e900ce 0x1d4c08e85f50ec2 0x25f40b38c8f05f2)) (q (w 0x24402e875d05ee 0x323c0bf82f90eb6 0x18603080b70ebe 0x59420280890ea1) (w 0x902033cce30932 0x4740308067127e 0x323c0bf805d0eba 0x1763af8167016e)))))))) (q (q (q (q (q (q (q (w 0x1912030c9390095 0x19e12e88e31512 0x21639980730fb1 0x2263b380d30fcd) (w 0xaa046c5ed09a1 0x2682048c21f019e 0x12a04dccf3152a 0x25446ba40b78b52)) (q (w 0x3ce469804a81a7 0x1faa08ccb130095 0x5a438f4145868e 0x59601087fd1166) (w 0x5fe6d487db04cd 0x78e01080831065 0x1cba120c0210b05 0x5d43a6428b910e))) (q (q (w 0x12a0c0c28b0302 0x100c025428b922a 0x9d62c5827485ff 0x12a181c5bd0095) (w 0x168c02543238b4a 0xcae2d3804a864b 0x12a1a3c4e30095 0x162c274436b9196)) (q (w 0xf8e2ce804a875f 0x9ca1f6c59b0095 0x8426842738b16 0x10a601084cc8807) (w 0x12a227c5b50095 0x842e6446b8b76 0xfee1fd804a8917 0x12a1fec3fd0095)))) (q (q (q (w 0x102402544018802 0x101e203804a8813 0x15e2246c0210af9 0x842bd44978042) (w 0x132601084ce898f 0x15fa136c26d0095 0x844a244cb8042 0x133e2c5871c899b)) (q (w 0x1c52268c58b09cd 0x8451044e38042 0x5de010817689cf 0x12a274ca5f0095) (w 0x29bc025450f94d2 0x153601086a88a97 0x12a2bac0210e51 0x162c562457993a2))) (q (q (w 0x15f656c804a8af7 0x14722bfc88b0095 0x84392451d8042 0x166e01087268b07) (w 0x12a2cec02113c1 0x844fa45a38fa6 0x169e56b804a8b4b 0x2c6a2d4c58b1595)) (q (w 0x2d4c02545b58b16 0x16f62c58b0a8b77 0x12a2e6c7bf0095 0x2d2402545e9971e) (w 0x17b62c58caa8bd7 0x2b022fac58b1619 0x162c58c460f8b16 0x18fe5ed804a8c23))))) (q (q (q (q (w 0x2bc2349cbf90095 0x8431e46a98b16 0x1b7e4c1804a8c7b 0x2262373c9410095) (w 0x8423e47158042 0x1276010849c88fb 0x12a38ec0211465 0x244c025471f9902)) (q (w 0x1c96668804a8e47 0x225a393cccf0095 0x31ec02547298042 0x1dbe2c58bbc8eb7) (w 0x12a3dfccf30095 0x8436147c7919e 0x1f3e616804a8d87 0x26b23e9c0211969))) (q (q (w 0x242402547db8042 0x219656e804a9067 0x12a43cca570095 0x328c02548879aaa) (w 0x225e2c58b649117 0x2a2a0d3c021034d 0x8455648998042 0x1976010865c915f)) (q (w 0x23fa465c0211b09 0x8462748cf8042 0x23760108ab091a7 0x28aa47fc0211575) (w 0x8432749098042 0x244e0108ae88c9f 0x1712477c58b11dd 0x27ec02545c58b16)))) (q (q (q (w 0x1bde37b804a922b 0x12a299c5330095 0x8459f437186e2 0x24d6711804a9257) (w 0x12a07cc02101f1 0x7a402549379696 0x24e60108a2c83d3 0x61a2d8c58b0b61)) (q (w 0x162c23f41878b16 0xd6010803488ff 0x12a0dbc58b036d 0x8432145318a62) (w 0x10fe21f804a8c87 0x12a4a0c9ed0095 0x8432344bb8976 0x25160108c328c8f))) (q (q (w 0x26c24b6c0211301 0x303c02549758042 0x2606687804a92fb 0x12a4c1c9a10095) (w 0x84471499196aa 0x1c16010870491c7 0x3542351c0210d45 0x842e549a18042)) (q (w 0x8f6010823c8b97 0x1aba3d9c0210f65 0xb5c02546af8042 0x1a7e010869e85af) (w 0x24b2337c0210cdd 0x84408492d8042 0x16e62dc804a9023 0x2eaa10dc0210435)))))) (q (q (q (q (q (w 0x162c3e649ad8b16 0x141c02547cd8042 0x191601086448a0f 0x47a4b4c9690095) (w 0x162c207411f8042 0x247e48f804a881f 0x2d5a4d8cb910095 0x87402549bf8042)) (q (w 0x26f64de804a843b 0x12a4e8ca390095 0x8447e49e196ea 0x1866010861891fb) (w 0xf52304c0210c11 0x8465843d58042 0x196e010865a93db 0x12a1acc3590095))) (q (q (w 0x9bc02549f597aa 0x4fe010813e84df 0x12a292c5250095 0x8464549f79af2) (w 0xef61de804a93f7 0x12a503c0211831 0x8415448ab9156 0x6ce01081b28553)) (q (w 0xd9a0d8c0210361 0x8463c43678b16 0x278e4f1804a943f 0x31da2a8c0210aa1) (w 0x845274a218042 0x842c588569447 0x159e01085668b17 0x1b0231dc63b0095)))) (q (q (q (w 0x8423446c18042 0x215e0108bce88d3 0xe1212cc02104b1 0x20402543858042) (w 0x8601080668103 0x12a033c09b0095 0x8e4116404b82fe 0xb041028a928137)) (q (w 0xa8414985ff05c2 0x5fe306866b0546 0x1d52160c8b30ff9 0x15a42e148b3854a) (w 0x35022e1c5e30bc2 0x207c515c59b09b6 0x33d42a04a2d903a 0x28ce2cd89970d3e))) (q (q (w 0x28e641b84551085 0x1a7e3f7869f0fe5 0x1e6c3ce893b1935 0x36241428644949f) (w 0xa165b0860d04ae 0x2ce0598139028d 0x131a09cc5151949 0x1cf20a3c48d123a)) (q (w 0x32dc3ea491d94fa 0x357252bc7fb0ff2 0x15b41a54a5f87b2 0x1fd463784e28697) (w 0x29be385841694d3 0x138a544c25d13d9 0x17c43ec4a8b883a 0x2d3c3f3843b077e))))) (q (q (q (q (w 0x11342f18569074a 0x2a66596846d0fbe 0xb742b48ae50fcd 0x1cec2c487e69543) (w 0x2a842ee85cf15ca 0x2a665968a9905ba 0x2a643ee84a509c5 0x11b43ef817d089a)) (q (w 0x5f614087710ea6 0x2a864ff84210b69 0x122c1a9858d0865 0x161c30285131afa) (w 0x150c29f8231040a 0x125416e83691526 0x1c4c21384210bc2 0x265c41186a50bf2))) (q (q (w 0x113415682b10b36 0x14fc2868a5c8917 0x11d41b4835f128e 0x2a8424585bd063e) (w 0x2d842cd866b132e 0x2dfc2a987e5075e 0x1f843f58b9f0c1e 0x5f44b187d70f4a)) (q (w 0x1dc425287dd0982 0x259a23ac44d0806 0xda4597805b14ba 0x1f9444b85bd063e) (w 0x282452e448b875e 0x2a4c1b4853f0462 0x275c16e84950aa6 0x265c24589b30842)))) (q (q (q (w 0x1f942fc859b0cca 0x122e0be889713e6 0x29d43f18a5d0a6d 0x2a842c185b10da2) (w 0x1f9c0be89630fc2 0x19d436d87d90b8e 0x1f8424587d9079a 0x56c25384a90fae)) (q (w 0x113420187e708ea 0x56e3b884a50fba 0x178c23ac2dd0e75 0xda429f85530aee) (w 0xc6c59785bd14ba 0x1f9444b8571154a 0x122e2cd8997075e 0x297c30282e50e75))) (q (q (w 0x122c3f582b1055a 0x1f646be889713e6 0x100c0ad86e107b2 0x11343eb87a50fc2) (w 0x12943ee84a702fa 0x1dc420e84850ee2 0x1dc42268a8a82b7 0x1c0c5e0415b82b6)) (q (w 0x11343ee88230d4a 0x4f220ec17d12c6 0xaac15780f500b2 0x10743ea82e30212) (w 0x185c3eb87a50fc2 0x12d400f8be30bf2 0x2f043a980cb0ee2 0x11343ee88230d4a))))))) (q (q (q (q (q (w 0x1cca02cc17d12c6 0x2f0410f80591952 0x258c22688230d4a 0x5f40ad87df0fba) (w 0x125421085bc80b3 0x29d41d08a928197 0x6345d182dd0e66 0x16c410f87d90bc6)) (q (w 0x59c14089cf0a36 0x164065844d09ae 0x17e4332815b0fbe 0x5f44b188230d4a) (w 0x3d60be89630862 0xb7439980951525 0x59c0c683b50776 0x135c10f87d90bc6))) (q (q (w 0xa044e7851b0b62 0x208c332868d01ea 0x16406583690bf2 0x2560be815b0fbe) (w 0x173c42f8ae30fc5 0x1f642ee83af0f66 0x273c28d85b10bea 0x16406580950502)) (q (w 0x258c226815b0fbe 0xf14042405982fa 0x217c266832100d6 0x16453e878b089a) (w 0x1ccc0b7846d12c6 0x1e2c2368a7d17f6 0x21661d875300b2 0x2f0404ac6a10b05)))) (q (q (q (w 0x1644e6808481eb 0x42601f8cd6810b 0x13142fb811102ae 0x37453c84e306a6) (w 0x1ac430580f501ae 0x17c4630413d9046 0x56e22680850fbe 0x1d4c0c28ca90fbd)) (q (w 0x5bc0b8878a82df 0x504399416f8ea6 0xf84192414182de 0x31c6a2821e82df) (w 0x3ec62c815682fb 0xa0604284d2831b 0x50412284750161 0x1f9c53e87330502))) (q (q (w 0x11cc23889908743 0x30ec14083a109a6 0x6160c2805c8503 0x21821d0cad1158d) (w 0x166a1ddc8011822 0x1b8c20b441d8da6 0x18ac302870b0dba 0x1652218c2a10546)) (q (w 0x40c0f14471930a 0x196c3c5410382d6 0x308a0b5c7d50fba 0xbe40a0447386be) (w 0x199c4a484c688eb 0x1f3a242c5f30472 0x272245c6df0a62 0xb5c393409d9a7e))))) (q (w 0x1f9a16bc48b00c2 0x2cb427383d10a72 0x1bdc1c085470fbe 0xcfc1a487d909ca) (w 0x50422589cb0642 0x25041b482d705fe 0x16bc725089a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,1121528812863610958),(9,657604719695413264),(16,8080196385067437056042),(17,7379490355387953193100),(20,136903090692231),(21,15101255704),(25,11437499272096353927190),(26,9150620989089882620001),(27,15637487750),(34,118211393167499),(36,8560329700476840362167),(37,9187564043225642893426),(39,129758144356491),(41,1035928528602734689),(44,977381185167450166),(45,136905372827849),(46,15032655896),(48,1017933926738837618),(50,923340190273118349),(51,1121524964169949298),(52,75264266383184937822576844),(55,7890565457472423925014783756255249),(61,120407060537458),(64,1121514518407086194),(66,1013429225384730678),(67,113812742217867),(68,1080963973643952151),(70,12987052816778656350240),(71,1103448436743397464),(72,8301854575166589493271),(74,343),(75,128657559011467),(77,166033839407118),(78,72844422265872000637567112),(80,67706339931542786231353480),(81,1049435480939176076),(88,16711647346),(89,539798683504857145659517665418),(91,124258908258418),(97,4169432588351825379360),(101,986407629768704115),(105,573055446647536724749984978595671617896482),(108,11437373171306787553299),(113,72544035503384064085074017),(114,856725235101792191927217176635),(117,131949516423223),(121,136903291977842),(122,517963990832963606),(124,9150666050926625734753),(129,50033080918045),(130,123709554942097),(131,75264635318065312367788238),(132,104576326557677773400432651),(139,113810124972103),(140,8486470661086043594866),(141,136904970092658),(143,270233571908861969),(146,75264635367604908268863694),(147,92487031332919954129707026),(149,129207314407563),(150,24181431311140196295327758),(152,8671010166567827783815),(154,981886983952629915),(155,1058469622188810455),(156,108203325485551235583762470),(158,1349351631017203898130793459167348180023246879),(159,47688082829932397457917331615655370778),(160,12214255649),(161,136904903033059),(162,1116992771199328279),(163,7464223873909382567507512227364898),(164,968389382498607239),(165,1450157),(167,132506923581613),(168,11585037213481465954335),(170,1288047087694594070),(171,1288047087694594062),(172,1288047087694561294),(173,584373289483821122977029079072),(174,66196436616743308373516302),(175,9664077848),(176,123155973406774),(178,8855274911783164182576),(180,1080950782457413665),(181,65893320177534707198853134),(183,134155586125907),(185,4169401059855831392281),(187,3579064710499651502097),(189,10604478497),(190,8523368653384993456151),(191,8783244030076981202545581972733975),(192,10604380193),(193,68010121097611613884071968),(194,15033180193),(195,8043748803866770071667),(196,1630431714076123171),(197,1414190210337841178),(198,85214298890254),(202,80273610948643),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,111234457600773039487164461),(213,14905419600110310195234),(214,66196436612234760943820814),(215,95117554827398),(216,544997683829014560),(217,34155991763780352531103776),(218,27506087995559712257204238),(219,136354005885043),(220,194621209362531),(227,10847144912192706764806),(230,1040455772025569414),(231,2332724718724998253256490438705158),(233,492781045625923436017268661065435742199822),(235,7302553858654636807934968194465862),(239,1044962122311057585),(241,43432857034778),(242,16175161513),(243,222109200908327),(244,118211795632242),(253,14905446625006609326090),(254,972895730301067431),(255,8892398125847945208020),(256,102266125508746),(260,1639370192847331371),(261,2312459644815663473045341129138190),(262,8523413693780991590568),(265,1085496717980836020),(266,15772434605),(269,911196410293036462894704099358),(270,16711524466),(271,117659959279639),(276,166029477363753),(285,1080950781651591198),(286,960738189015586722443776229393),(288,62129386946608),(293,13892771975),(295,5030634339535196750059664454041738),(296,16711876713),(300,19109863487005265641663498873737625634),(301,196819494387753),(305,1338782651207984607975840436797446),(306,11289920813158069854226),(307,9187564043223227007144),(308,75264524642109967430238414),(309,129206509101195),(310,100617327632498),(311,1017931725836279922),(312,950361788171845811),(313,819754100241612915),(314,837768498751094899),(320,123707273224246),(322,517972786523103285),(325,1062978720179241074),(326,14362820694),(333,1843289),(340,70730425516595134570651674),(352,1080966175620202557),(359,131952066560054),(360,103915862712458),(361,6973675491067398676618),(363,66196621543590247036502070),(371,247606446115881701997610811420),(372,124807254859944),(373,1040455773166624950),(383,120410953375858),(384,136905372663886),(385,16443154546),(386,127008090284239),(395,14499591248083033849922),(401,134155586650226),(402,134155586912370),(405,134154512908402),(407,134152902312092),(408,12027664488512367419398),(409,12027736546106405347334),(410,12027736550504451858438),(411,132505379864764),(416,1044953871409938462),(419,129208120270962),(421,134154177323165),(422,74962293200719308108980422),(423,1035947225669755014),(428,66195551420748845068066905),(433,136351656951838),(435,1666451723256750181),(437,842271545871089778),(440,1121528264046993522),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(447,16175161405),(450,481935193277063238),(464,1085497268072366281),(468,1116979574979878942),(471,15705333875),(474,1504246261309063238),(475,1504246261309063182),(476,1504246261309030414),(477,747790745615525802462866235440),(478,8671010164368401842290),(480,122115158912187275493933138),(487,123314603015258981840576578),(490,1657386792527716369),(497,134705409581170),(500,702593979543412760),(502,134705409843314),(505,916177787583101432530488442964),(506,12470512451469814947858),(507,12470512453668838203410),(509,118211795902578),(510,120410819158130),(512,117112149532786),(513,1585320401054597152),(515,118211661160562),(516,120410684416114),(518,1288047087694594065),(519,1103501769634365555),(523,112443752355270242096021554),(526,359),(530,1062978719843827884),(532,1585320401323098144),(536,503677388429974213412066381604505008832546),(537,1540279456911474758),(538,1540279456911474710),(539,1540279456911376406),(540,1540278906820018198),(543,1053962723623813234),(551,16712114290),(557,12618117929806504124441),(562,12765561280206010277919),(564,2213875027614258954266),(565,16443416690),(568,1666461612217483314),(569,127008157278374),(570,10670751777),(572,136354476007638),(574,7626485626920758319577906935300162),(575,569518312461471699435135221875),(578,508966138500579360),(582,1657386792527724592),(583,1558296054712582170),(584,1558295504352788506),(585,1058470171944542378),(587,1657386792527921232),(590,517972787932479526),(591,86446239720617418101612566),(598,2454456318477612327340725481234461),(599,132506923581626),(600,12987052816778052313120),(601,28723388447),(602,12618090910408166268998),(603,8302012227545651961880),(604,14698537099),(605,69823546729544850863652978),(606,1008926173902356513),(607,1288077327485624345),(610,117269494288334069109948482),(611,1657386792527921200),(612,1585320401323032608),(613,1657386792259289136),(614,17594266599438),(615,1062974317032202355),(616,15436898419),(618,1058472919313989746),(622,549957784193497929607120731413282958934050),(623,8080619762471717273746),(624,120410617774219),(625,53332488683552),(626,15705358563),(628,16712040562),(636,203417369329699),(637,13208337187768711700553),(643,70730241089731879131857010),(645,8892389103253648261258),(647,1121511768218574962),(654,931039717331005828323848421448),(655,13282196222757367775272),(656,13282196226605859799080),(658,8892371093253655068786),(663,16616688732435513717128867459444711430),(665,9187496485382807429234),(666,16107618416),(668,1117025214578606280),(669,1747458235386396716),(677,15839436914),(678,29319845736440270149648410),(680,71032730740470033236230158),(684,32947139713123221101887532),(685,347),(688,132506923385005),(691,62565896143685233074757654),(698,396364600662482975),(700,131957100552306),(701,8043753311868605218931),(702,124259244089458),(703,1058473471284658290),(705,420),(708,132506990739505),(709,554663031952743786333545431062),(712,109412029908191688335450154),(715,128649974784033),(717,424),(718,32438948806682),(719,104576031409769848825667615),(720,8302021240799134081227),(721,124259109585010),(722,17594266632214),(723,1062978720179503218),(724,8523377665534265466995),(727,136905305702613),(728,1067473522573025395),(729,1675405039931916340),(730,70730241085246973819846771),(731,6368958896100904029209861864898600),(732,1121528813870030962),(733,1121516718302879858),(734,986405980367044723),(737,132504574460085),(738,9150688560678224183411),(741,544997683292143664),(742,9003029041347177382002),(755,7637843856559558606982),(756,972895729294139506),(757,136903694655602),(758,9187519000082476769395),(759,927789357228875799),(760,508960090113040416),(761,175929444237344),(763,14351864145614343323654),(764,413),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3449143),(772,4169450593402606714912),(773,3514655),(774,3547451),(775,136355281313907),(776,136355616759923),(777,118477903405421912725274630),(778,2271899778879121177442568313651206),(780,50031738830877),(781,3383583),(783,1288077324264357913),(785,136354475720800),(786,8486488680436113793171),(787,14499591230488700059682),(788,14647165183078376472610),(789,14794739135668052885538),(790,3187043),(791,3187015),(792,596757829619414443738894295222),(793,2069053383902744706177133699153926),(796,11031603344631304355874),(797,986406525491798130),(798,270242368740130830),(799,74962256311735308865028210),(800,1932092074401251350),(801,56628540162062),(802,63779392602162),(803,4169432579003291844622),(804,282280554095039643588122443794),(805,29922832695026112912244742),(807,3579078221848289452046),(808,3547447),(809,8670983143871089336523),(811,3383611),(812,199018785882147),(813,409860003831472142),(814,15790683175510759129103),(815,1612345298024710199),(816,1115127104275570395223909618900013957127421958),(817,80273610948675),(821,3547457),(822,3219805),(823,2028481148238286038349670804348957),(824,14647165200672710262850),(825,3318087),(826,14942313105852063088706),(827,15052993570294320398402),(828,3318091),(830,80273610948709),(832,3187019),(834,711649014735487006),(835,15052948530999511834634),(836,2892111),(837,3481935),(838,3514703),(841,124259378307186),(843,846853145309220564801958363154),(846,9187451442237627744406),(847,65894058065284569856688170),(848,3449175),(849,3357573164031870754841),(850,3514711),(851,38884462676264130927638662805811617806),(852,9187460451637516640371),(853,1292583126337929242),(855,58830449360938),(856,3514715),(858,1035908187906162790),(859,247616118703174372530829410332),(861,9187564045424532250829),(864,409868250168680467),(865,32989308665882),(867,1080944184179867760),(868,14942159955973921456143),(870,13825917006),(871,1040451924674601102),(872,3449191),(873,3481959),(874,1974445),(880,12987016787981637378080),(882,3579060201952221806617),(883,1017933926738862194),(887,1085496718316085297),(889,702641815480746012),(892,1998909),(893,9150593984536695742522),(894,14630723674),(896,3416435),(898,1193225992035504769351963476334033625973735442),(899,123314123386405015691821122),(900,1085496712611577990),(904,1116972981198831736),(906,53332220182560),(907,1040449725315760270),(908,1053922586415644778),(909,10551929453568162258970),(910,63779392733266),(911,124259915178098),(912,127007485706375),(913,136904365719666),(914,986407080079450226),(916,53332488618016),(917,614090803299830711702534963232),(920,122408203798455938494070850),(925,4026925088),(931,2028436574840827119644608366379039),(936,80273610948632),(941,136905036890226),(948,269902968788146322503121567778),(951,74962256307208068395270259),(955,136904768585927),(956,32438814507037),(958,13825417294),(961,12483239994),(964,128657893703713),(976,1504245711217672223),(979,819735405792378934),(981,837749804301860922),(982,98968060395688),(984,927821796849270862),(985,463919145969901590),(986,113263322300587),(988,981864992377716826),(990,1058470170803470504),(991,16712007794),(993,16376537293),(995,8338874179505261527154),(997,120410281820299),(998,70730646958599258543751206),(999,120410952908914),(1001,409871001766641678),(1005,58827899101234),(1012,8634112177563386011744),(1016,981871590654828571),(1023,826978101976098343806891646990),(1032,986372986695770134),(1041,428),(1043,846816880043695580120248672326),(1044,136904701575369),(1045,1080950781652107279),(1046,8892393622246237094026),(1047,15032655903),(1049,16711876722),(1050,136904701649097),(1056,1080987070233444441),(1062,16644522042),(1067,544988887064903712),(1071,48384350666774),(1074,124257096343666),(1076,136355616964813),(1078,131955220398129),(1079,8892312527214696603738),(1080,1639370194860736556),(1081,12322934001327489499206),(1082,196819561537603),(1083,196819561537571),(1084,1121520564311597170),(1085,16711950549),(1086,9150621011627119288416),(1087,2914918868503589281814),(1088,123616354679162591376637986),(1089,10551947470165694996502),(1090,708176663915671796788658708502),(1091,8338910223695174844530),(1092,8264979067335235330075),(1093,136904970133618),(1094,3383599),(1095,1585320401054597151),(1096,13872496542763753201752),(1097,23879015370781403396653070),(1098,544999334170386520),(1099,986405980031524979),(1100,517972787932512298),(1101,8597218685024632193230),(1102,129207314825423),(1103,8855419053355559501905),(1104,118761685901447),(1105,3547423),(1106,1360143716006101034),(1107,269902968788123804504984715298),(1108,1085496717980704954),(1109,1058472920589369458),(1110,8855419025868775497821),(1111,29319845736439718850330655),(1112,1771076599854733115406),(1113,12482723895),(1114,981834202628743191),(1115,13892116495),(1116,10551947470165694996494),(1117,708169410360627974136431861792),(1118,98416425255046),(1119,103915124400186),(1120,1360145915297792014),(1121,91282533294887394091450382),(1122,131948911796255),(1123,74962256262181963698995232),(1124,124523824041332732282142752),(1125,206716307021912),(1126,1771076599854733148174),(1127,56628540211214),(1128,16175161576),(1129,43432857034774),(1130,8855405529915917942896),(1131,416),(1132,3514721),(1133,3579082729847909646368),(1134,436899196801646618),(1135,136351924568119),(1136,8855419042361449373723),(1137,517946396431958042),(1138,3416379),(1139,1292566082363932698),(1140,1121528814138654798),(1141,199027308986435),(1142,1008886590141939808),(1143,74962256293718162583183475),(1144,127008023109834),(1145,1080987069696835665),(1146,3481903),(1147,255045873673483131460744527882),(1148,3221569574),(1149,26599578080260235488083990),(1150,131951059501088),(1151,32989308600346),(1152,3547439),(1153,9150593984536427307062),(1154,14315123807345938333762),(1155,7505387888133931411227947395670043),(1156,436899197472727065),(1157,123155906789409),(1158,8634116677871190270156),(1159,986407080079843475),(1160,16175136973),(1161,2454453846526764071806047716130848),(1162,1099007517198532722),(1163,3416411),(1164,38884462676264129894350790795062362126),(1165,12322933991431280402446),(1166,1013429773462618128),(1167,8523364149785433104498),(1168,15033679905),(1169,31243321878943707634555287773012210295862385197087),(1170,16174915760),(1171,1085491219483164848),(1172,8892371088853662244999),(1173,62266542610603327629811734),(1174,12987052816778924843040),(1175,120410617798795),(1176,8486484121853924925523),(1177,14315218391732058390562),(1178,986406526565572722),(1179,1017933924591100018),(1180,409860003831472150),(1181,8633787858466026315806),(1182,1121528809910419486),(1183,120410953392282),(1184,120410953302130),(1185,8634112156672665083962),(1186,12986944727088460570656),(1188,3481969),(1189,1053962173465329862),(1190,15772237997),(1191,508966138500431886),(1192,3449203),(1193,986406530055766216),(1194,132506654679185),(1195,16712106089),(1196,113812943544455),(1197,264949393987766173110248816646),(1198,1360145915297710094),(1199,75264487762135368276238540),(1200,136355146186807),(1201,14362787926),(1202,1482931),(1204,120410818887794),(1205,2031671),(1206,1072086299601816092997629239310),(1207,1040455773166624934),(1208,120410080534685),(1209,113812742324363),(1210,517964540790104090),(1211,129207784136843),(1212,8892168412026620747834),(1213,129207784038539),(1214,8043744285425212391538),(1215,132506923581610),(1216,9187496482084272898162),(1217,136904365981810),(1219,16376537323),(1220,13825065015),(1221,14630469687),(1222,15033876576),(1223,1666395091361349714),(1224,1121528812595118194),(1225,120410617634963),(1226,127008760782983),(1227,3481963),(1228,1080992565912018987),(1229,1933493),(1230,1630362445917274171),(1231,1288072926217846801),(1232,11807033199946923212832),(1233,3416427),(1234,1080990366620844071),(1235,1117015863494377505),(1236,1540205),(1237,892989),(1238,981904029939548275),(1239,132506990731465),(1240,1121520566325100658),(1241,16711852220),(1242,16107307057),(1243,127007486189710),(1244,16175161532),(1245,8486470663288824971398),(1246,1121495274805854322),(1247,29319698112917294823981070),(1248,1121528814138663081),(1249,118211393175753),(1250,118211594494102),(1251,123709622509772),(1252,851282596235452572),(1255,136904298930380),(1256,1058466323452584050),(1257,15200626076826045120544),(1258,1933373),(1260,12987016787981636993041),(1261,127008023109774),(1262,963886330949066886),(1263,86446239810705903323439126),(1264,12147990642),(1265,986407080079573106),(1266,129207314784410),(1267,1121528813870399654),(1268,129207314800838),(1269,819734300642762767),(1270,58827831918618),(1271,10551929440923711389721),(1272,2028466291749516060052333485178886),(1273,1058466323519627468),(1274,8634044614227690414194),(1275,14295728242),(1276,2028466290842674116885172300431366),(1277,3689646071011162185745),(1278,1999021),(1279,1053962723422486732),(1280,134156526633164),(1281,7505387856700126030729720984199195),(1282,1504253408134668358),(1283,58827899101210),(1284,136905372786864),(1285,16174096433),(1286,7018293135022669957784852675117087),(1287,846849518089030855946956030024),(1288,64987548258139110620332170),(1289,1040449725517127830),(1290,932353985725317264),(1291,1008859098927849495),(1292,827016490278240978391219650574),(1293,129207784661197),(1294,129207784562893),(1295,11879669798),(1296,130869909619354619324129297),(1297,202317723697232),(1298,13577312604388730871887),(1299,1085494518957400233),(1300,13577348635934797389872),(1301,517973337956999210),(1302,70730646877534465519370282),(1303,15839109291),(1304,972895731106373811),(1305,69521277926230652866912298),(1306,8707921672962785788108),(1307,3579082729847842537501),(1308,9150593986729276547159),(1309,53332488683545),(1310,13893189767),(1311,129207314800794),(1312,1843233),(1313,11584825526706189361181),(1314,1035945575932575944),(1315,1657386792527863887),(1316,136905574064343),(1317,16711950551),(1318,827014676003959742973000204302),(1319,896339319089276680710371368990),(1320,13208413754460270772294),(1321,136904701575337),(1322,1121523315976364201),(1323,886435798775119776134854410298),(1324,12281397278),(1325,1040455772629557383),(1326,8634112154473641828406),(1327,2292159902540046377448017102250018),(1328,129758143275051),(1329,129207314825421),(1330,12765628834200420605963),(1331,1058472370632253645),(1332,67707889516590669651984416),(1333,12765561280205473407007),(1334,74961665925842512922607687),(1335,120906233092572646318964786),(1336,100949475365906288218857546),(1337,86446239720617418101612558),(1338,136905372827879),(1339,10551893412126692425745),(1341,544988887400448032),(1342,15100780689),(1343,12507189738243388162054),(1344,299615947582513081169580752914),(1345,13758980284),(1346,132506654974096),(1347,2028471242300489109506482273075206),(1348,517972784979566618),(1350,1040449725516931207),(1351,136905372786893),(1352,57491443542417847953778846112267059206),(1353,175925887369248),(1354,1121524965713928361),(1355,9187564036078683414704),(1356,75263712922314279762706464),(1357,16376094877),(1358,1666466560019808338),(1359,8892389113699881304244),(1361,2068998919981883390543564107759622),(1362,1121528264315732168),(1363,14698496027),(1364,14697455643),(1365,136905037021384),(1367,16175161525),(1370,118211594018951),(1371,8043708259925788049435),(1372,901329760518984575619112189995),(1374,136354476007629),(1375,33853944681719847509622818),(1377,136351925583930),(1380,1085494518957662409),(1382,53330273763357),(1383,1121523315976626377),(1385,1040455773166428295),(1386,136355548889143),(1389,1044962120432017577),(1391,1085497817022742734),(1392,136355549462640),(1394,7583793184),(1397,129207314391179),(1398,168229171781655),(1399,1085496717980950733),(1401,708172432675303145588157923360),(1402,1630361895557636173),(1403,13318999609771288756258),(1404,8892371093253520957623),(1405,8707921659766699933834),(1406,1058470171944542394),(1407,129207784661131),(1408,127008761258150),(1409,1040450275608019079),(1410,12322861933837510909966),(1411,1085496717242679497),(1415,15772262588),(1416,103367400792108542938767439),(1418,1666466566462398514),(1419,14698102859),(1422,13651113095329265180691),(1423,1044962122311057576),(1424,1121523315238314134),(1425,16712106073),(1426,1058466323184050376),(1427,86446239720610821031845910),(1428,12618090908207934595091),(1429,1085496717980852429),(1430,136903762043084),(1431,1121523315976560841),(1432,1040450275608289415),(1433,8560329705974532849870),(1434,1117025214175805640),(1436,136905372786904),(1437,16712007861),(1438,16711639221),(1440,15772000413),(1441,136905372663977),(1442,16376488141),(1443,1121525515469660375),(1446,16376103021),(1447,130306826453197),(1448,594273484366512354084528578586),(1452,1008919576832638991),(1453,1080977170870697999),(1454,1044962122311327951),(1455,1035947225669820618),(1456,432),(1459,1058462474557808840),(1460,1058470170803519626),(1461,122407096840658888262115343),(1462,16711876821),(1463,136903694844104),(1464,262473514573395310948597170186),(1467,12618036865563303231567),(1469,12322934001327489499150),(1470,129207784562827),(1472,15089945614031377539106),(1473,10551929453568162258958),(1474,6368958896100940945218756199923752),(1475,13892698187),(1477,8855364996965891448886),(1478,129206508961931),(1481,129206509478030),(1482,9187564043225576104141),(1483,119856431841329),(1486,132506923507916),(1488,1288072926284996630),(1489,103371643899028217363316815),(1490,8855274878243026100282),(1491,1044962120432017543),(1492,1044962121035997319),(1494,9187514500331408662735),(1495,1040449725315375251),(1496,9150666051479267909830),(1497,837767398367150230),(1499,61479228978961233119319965065135325250),(1500,136905574113449),(1503,113812943519879),(1506,12987016787981905813536),(1507,1085487371528036553),(1508,16711876789),(1509,16711647413),(1510,136905372278929),(1512,16644292638),(1513,136905372672205),(1515,927841589400092687),(1516,136355146809450),(1519,972895730905047175),(1520,2150183023526277184971203076702218),(1522,118211392684167),(1523,8043600130098720235574),(1524,12322906976431257542670),(1525,123615100291544634567647238),(1526,1747451634491203618),(1527,122407096840658888262115334),(1528,8043618172539943247899),(1529,3579078226248215167005),(1530,1819509228529131554),(1531,819754099772031030),(1533,117659958239255),(1534,12765556771658043711519),(1535,981904030141407378),(1536,123314123386405014953541657),(1537,1085497268072374471),(1538,262466865186225991416331493382),(1540,14698496147),(1541,16376045725),(1544,11142315362309506523184),(1545,8523382166934332694682),(1546,1035952723563528399),(1547,927827290380279867),(1550,8043618185727237677083),(1551,15975961310915394265102),(1552,986406529585987784),(1554,10552618535650922717215),(1555,2211005499581924213504224828604426),(1556,118211392708743),(1559,1504246261309030431),(1560,10469974044),(1563,10551803340134145040398),(1564,1040450275608436886),(1565,2031798),(1566,117658348609675),(1567,1040450824827379878),(1569,1049465171377447046),(1570,16711950540),(1571,129207784546474),(1572,129758144315435),(1573,113260302041103),(1574,1932087675817869326),(1576,12617969311018801094687),(1577,7600896314770914394139),(1578,8855274911783164182555),(1579,335),(1580,287),(1581,1657386792527921249),(1582,1630433370859987042),(1583,837768498281513018),(1585,8523382168583599734931),(1586,8523413693231168536710),(1588,1121528813870317781),(1589,10551929466762301792281),(1590,1117012560865607769),(1592,132506923630768),(1594,104576326557677776622018591),(1598,8670987641972487307402),(1599,1657391190910009447),(1601,36271648864101102147436578),(1602,614091105900292572029304602831),(1603,16712040629),(1604,16174776493),(1606,86447051521488347441324063),(1608,10603651102),(1609,12215107614),(1610,6125540270295956658547411164413986),(1612,134156593750204),(1613,1630362445917470779),(1618,13208386729564038815782),(1619,65894353330339971014918343),(1623,512567325562958454493633200154),(1625,12684501024),(1627,13208386729564038815799),(1630,1116991675178483832),(1632,13355924648408021327914),(1633,72846414748459278966317232),(1634,963879732268687506),(1635,124806650757288),(1636,98967590600871),(1638,15827824379233628250182),(1641,1012654900665982928595003260938),(1642,120410080764061),(1643,12765664862997775466522),(1644,75263934283211826116313222),(1645,1085462078800461854),(1646,120410617364555),(1647,8486430102296889712670),(1650,98967590600728),(1651,1053941280395296874),(1652,9150638968851158327395),(1654,927840490828922958),(1659,8265123242997524987979),(1660,27505239328229385457360910),(1661,1053944579600334891),(1663,67707889381477186628796509),(1664,1008905284121591904),(1669,963872585442344983),(1670,1035926881885814886),(1672,129206509478058),(1673,1117019163639873575),(1675,411077715929231053555777610326019267510278),(1681,1008919572671356943),(1683,12765583798204147130397),(1684,1010270902122921203043815292947),(1686,3948013091777675517969),(1687,91284894117785883143143462),(1688,50180425894264476946820392258879422498),(1689,1121530463808856279),(1691,129207314800655),(1692,262471398731836522570574807046),(1693,13893156879),(1694,127007485730951),(1695,1085466478256726161),(1697,129207314800787),(1699,129207314800775),(1702,117570471193471488694116358),(1703,136905574195431),(1707,117570471175457090184601610),(1708,8855419025868774957083),(1712,16174653597),(1717,891425031574052344718489354278),(1719,16175161520),(1722,503637843795665278203456558679590902759458),(1725,16107044919),(1732,1414189110893436978),(1734,16376496189),(1735,11142108172536653242382),(1736,299614436646806670544692674594),(1737,16710967385),(1739,1639371844329496620),(1741,132506654736553),(1744,113812742193227),(1745,136905372819687),(1746,16175161393),(1747,12027736552154121953286),(1748,136905372786861),(1749,10551947481162623221791),(1751,1121524415823708348),(1752,247607957051781775102520213519),(1756,8080601732130087682126),(1757,1117021362931564587),(1760,132504641413265),(1763,13208332681419566997542),(1764,136353267761230),(1765,1116992775227015336),(1768,1080962878159519856),(1769,111829881506892948957519927),(1770,539769061058762446553242501160),(1771,122407096840672632358789126),(1776,1080992565912535083),(1777,927843788423381007),(1781,981883686357368922),(1782,1116958684124274711),(1786,708163969013848120573620240416),(1787,8670987648569691291786),(1792,284753715345052498618726211606),(1794,8523413693781259894935),(1795,9150666047630171045977),(1797,1022435325195247754),(1800,2312459644815663563120083932020767),(1806,8670987639219748421766),(1812,1080925489058799639),(1814,166033839439910),(1818,8080642294766793973914),(1819,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50407485a50f15 0x126407d82d7018e 0x13a461d40e985fe 0xd7c213831f169e) (w 0x2ec22589e30656 0x15407487a7016a 0x3a617f89410932 0x15742a583a1063d)) (q (w 0x13a216bc34715de 0xf9435b433f8aba 0x1f843f18ba31622 0x2e741d782690fae) (w 0xeb41e883cd0fce 0x1f7c02c813b089a 0x2cb44b1839d010a 0x148c1d781de86bf))) (q (q (w 0x257a1d0cb9d1412 0x45c3c54427875e 0x27cc3ee8909096a 0xf743998427022f) (w 0x2cb44b183a10fce 0x1a841af87d90ea6 0x1f7c27187150b06 0xe860a0844d010a)) (q (w 0x1d4c596811712c5 0x160c350835f0fb2 0x2143ef84e30e2a 0x1a208bc141089a) (w 0x107c38e44278902 0xfac1e0448b87ca 0x297424586b70cea 0xf641ee8733022e)))) (q (q (q (w 0x16409d87d70fc2 0x50438a84e3073a 0x254404287df089a 0x2cb44b185c70b06) (w 0xd6c27d41178742 0x297424586b706b7 0x45c3f38b9d084e 0xd7c3ec83a10fc6)) (q (w 0x1f5c3f08b2d12c6 0x138c1ce80590276 0x1f7c22681410e2a 0x160c36886a1010a) (w 0xd7e1f58a0e822f 0x1f641af82eb12c5 0x29d430843a189e6 0xe841e887e70ad2))) (q (q (w 0x1f5c3f084c50c5e 0x1c542c186a1075e 0x113404287df09c6 0x2f4c30843a18282) (w 0x5042f883c18fce 0x109e22680850fbe 0x104418f8ac908f1 0xebc21381170d6e)) (q (w 0x16409d87d70fc2 0x17c43f384e3073a 0x1f7c22681410e2a 0x45c61d4427810a) (w 0x77413f82e6822f 0x291c2f980c30422 0x2524362866b07a2 0x11da173c6e10d7e))))) (q (q (q (q (w 0x45c18e8319010a 0x109c17587d888f3 0x286c26c848114ba 0x107c20a859309b2) (w 0x4ec3eb87e10d6e 0x120408b8059072a 0x2143ef84e308f2 0x160c4a88141089a)) (q (w 0x109c1ec83c0884f 0x1f7c0a0844d0e2a 0x2af21e0c117010a 0x2eda213c117010a) (w 0xf6c25089510906 0x1c5427185830d5e 0x5043eb87e114ba 0x1a2452643db8fca))) (q (q (w 0x1f641e980750806 0xebc67d83db05d6 0x27043f340758282 0x2a4c33488d913b2) (w 0x178c5fb82dd046e 0x5042b18b411336 0x1d62e3839500ea 0xbbc5fb824902b5)) (q (w 0x1f9c6b085690bc6 0x2143ef814107a2 0x2fda0adc11700b2 0x15a42f18bcd05de) (w 0x297435742379ac2 0xdf43f28cfb0742 0x28aa124c11706d2 0x154c2b187e519f6)))) (q (q (q (w 0x92447883ab0fc6 0x1f6411b87e707b2 0x1d4399806302b6 0xf043ee8427089a) (w 0x1f7c08b805908f2 0x5042268715010a 0xb9a03ac0850fbe 0xadc0a087a50fc2)) (q (w 0x1c74241853e82b7 0x1f7427188d71346 0x154c2d581411532 0x1f644788a5d0fca) (w 0xcdc3f38a9b02b6 0x2143ef8319063a 0xe9423c844d0276 0x1d417685e30ac6))) (q (q (w 0x21455e811700b2 0xb846ba4059822e 0x45e076818680eb 0x1a142208051077d) (w 0x9c07880270172 0xa41d440278172 0x25421a40518d0a 0x31c61e80510277)) (q (w 0x1463c980b907c2 0x14422080270789 0x2c9c08986aa804f 0xe2417a873d0e6a) (w 0x1332009c3690026 0x6041f0801300e2 0x9c21e8bdf077e 0x4e04380c70172)))))) (q (q (q (q (q (w 0x1d440b88d3b0999 0x31c21e8bdf0026 0x3c2009c0270172 0x4c013c0b90496) (w 0x5ec53e81808027 0x208a078c92100a3 0x1104662415b8c82 0x3ba009c0b90026)) (q (w 0x10f405c80131142 0x9e17c8013804e 0xbe017844113b9 0xf12077c1f50c85) (w 0x4c0138163005e 0x2bc53f83f68027 0xca43d9815b0826 0x13342d2803b00fe))) (q (q (w 0xbe2268832804f 0x1e820b1c2f50fad 0x7d4357418198ae 0x8de1868309030f) (w 0x115c3ab42498fda 0xcde5968304863b 0x2cac4554389972a 0xc245fe43a1868e)) (q (w 0xc1c0c043a98616 0xf0640181818612 0x20221e9c2ff1139 0x5d40bc873714fa) (w 0x1d5a0bac78f02f6 0x81c5f0417b854a 0xfde1a38afc87b7 0xea2201c46d0609)))) (q (q (q (w 0xf4c40384138ab6 0x11ac18f43d38fda 0x138433181cb1602 0xd1c49b891514c6) (w 0x2da2213c17b0fae 0x2c0417a831f0702 0xd1c49b86630396 0xff457f817b0fae)) (q (w 0x1fb2213c347084e 0x5ec3eb823705ea 0x109e2138237901a 0xc2c18380950865) (w 0x58e0bd8162812b 0x294221ec2f90f1d 0x202c1868307083a 0x115e16e80b08883))) (q (q (w 0xbe40ba847995ca 0x1f5c21384411026 0x3443ab417582f6 0x1e3c185830702b6) (w 0x109e0bd87d705f2 0x59c063887f1005 0x271c26b89e307a6 0x109c40282ff14c6)) (q (w 0xc1c17a82f90f1e 0x8dc0bd87d70612 0x9241fb880c87a7 0xc7618e84328883) (w 0x24ba0bac175101d 0x20c449448385fe 0x5e4184830701f6 0x1f3c1e988090f1e))))) (q (q (q (q (w 0x120e49a84831006 0x5d44e883811739 0x27439b44a99282 0x1b9c0bb8025074e) (w 0x112c401839100c2 0x3b40a484e5089a 0x1f5c31d8a8d0e4a 0x120c1e9880902f6)) (q (w 0x3ec4a081750f1e 0x9625482ff0932 0xe442258b4f1805 0x27d407389370c4a) (w 0x250425480250cc6 0xbfc0ba817b0fae 0x5ec3eb82f90906 0x5ec17c87d6804b))) (q (q (w 0x201422a8094813b 0x2561e98809004a 0x15845a185eb198d 0xe1c2208b5f15fa) (w 0x9240c0880d1006 0x5d404e878f004a 0x204c0bd87d705ea 0x34cc4194025812a)) (q (w 0x104c3c74095889e 0x1fb40bd87d705f2 0x96012880702c6 0xc2c183831d1009) (w 0x58e1718a4281db 0x20344018afd100d 0x1fb412481810752 0x134446b891705ea)))) (q (q (q (w 0x1f5c04e878f004a 0x276c076417582f6 0x6d4356806b0d42 0x5e418583090752) (w 0x5d4404809d0f1e 0x34dc553815681db 0x1e3c0bc84b30c16 0x201c1c38809013a)) (q (w 0x1e3c1e087ed01da 0x5ec3eb82f5013a 0x60421e409d846e 0x1d5a076c17b0fae) (w 0xc1423688130566 0x3b44018427100a 0x234447540ed813a 0x17420bac5810aa6))) (q (q (w 0x203c528881308da 0x1b4443a851302ea 0x1c742c189a30b56 0xc2c186830711ae) (w 0x3b44058025013a 0x942138804804b 0x311c390838e804b 0x1f1c14482d50f7a)) (q (w 0x15fc0f08325016e 0xd1c4ca8009000e 0x1c7a04ec4d50396 0x287c2c240ed868e) (w 0xc7c31f8c4703fe 0x274076840b077a 0x241a3857f0376 0xd1c08d84d5000e))))))) (q (q (q (q (q (q (w 0x2741a381cc813b 0x3b620089b0813b 0x13541a38299016d 0xd1c14c85a282eb) (w 0x102a0bbc09d09aa 0x22ac0ba817703fa 0x27426a8347188e 0x21943de4175801a)) (q (w 0x7841a3817500ae 0x5d604e84d50afe 0x2da41008549145d 0x5d404e834705ea) (w 0x5d645584d2813b 0xd1c04e8177988e 0x5de1a38176813b 0x329a0bdc56302e9))) (q (q (w 0x28d418c84d30876 0xd1c04e817b0a96 0x6d619c8b668303 0x6042f182d1016d) (w 0x152c2d38057036a 0x5dc04e834702f6 0x1e40888156813b 0x940648cd28223)) (q (w 0x3d42d58b2282ef 0x864126417b8c8a 0x187c40a40238046 0x2c9424d41818eb2) (w 0x72c23983f9039b 0x4ca0f0cb31151a 0x134a099c49b1812 0x101c0d04137826e)))) (q (q (q (w 0x7fe473815483fb 0x7fa100ca870869 0x2a543df41ff8226 0x1a4c4c042198a66) (w 0xd0c2ba8962846f 0x39c63142498642 0x8e411a8abe8513 0x286c45542d1841e)) (q (w 0x30e216ac34713c6 0x7f2183c31f1156 0x15c55e84471606 0x158c2d384e9188e) (w 0x15f418382d5013a 0xb344544057868e 0x46c31f855d0bc6 0xd241de88ab188e))) (q (q (w 0x7f61a380071606 0x17e433285f315c1 0xa543f0896c85ab 0x234c041822d032e) (w 0x942cd88f516c2 0xc2617b879e860f 0xc22185c9db12c5 0x552184c76702e2)) (q (w 0x556012815916d6 0xec086801b1545 0x13342d2815b08a6 0xc3601283eb01ea) (w 0x154c2ed89571449 0x6746e387c0863b 0x1154046438f832e 0x7945578cec811b))))) (q (q (q (q (w 0x4446ab84c483cb 0x1c54271860b079a 0xe121d3c0251046 0x9426184c506aa) (w 0xef65578a9e8753 0x7f4016834909a9 0x7f617a8534805b 0x23fc3058223186d)) (q (w 0x1ff43cf882302ca 0x5960b482c10f02 0x484094812f01f6 0x18460a81188243) (w 0x2d605e80bb016a 0x183454981d91709 0x48424c40bb8cd6 0x1c52094c4090233))) (q (q (w 0x2104160c85f0766 0x20c43b380d1099a 0x13320bcc84b02f2 0x2d342a143b381be) (w 0x191424d85ab06d2 0xb744cb811907c2 0x218c6f087db0b36 0x4a43fe825d0242)) (q (w 0x22dc0ad43c19a86 0xc241f080df099a 0x101441882f70f3e 0x1f9a184c2f50fce) (w 0x36c447c43c18782 0x942cd88f512ba 0xf4c0dd829e87a7 0x1f2405282f90f3e)))) (q (q (q (w 0x378405f80b910aa 0x1ff41f08863050a 0xc241e081290612 0x27a460984d08783) (w 0xffc18483c11bee 0x4640948121001a 0x20c4612879e8243 0x208c3058119080a)) (q (w 0x218a08cc1211042 0xbe408c412189b6 0xbe429a41198a6a 0xc2653e87448253) (w 0x1f241e0c02513f5 0x1d14094879f10aa 0x4a43cf88c514fa 0x4a4714879e8803))) (q (q (w 0x4643cf8d590b4a 0x5a6094840102d2 0x11b4200c2b310d5 0x134c3b381691062) (w 0xdbc55c8cc082d3 0x1c8c28287be8817 0x2e41b8c29f06e2 0x9b43b3840101e6)) (q (w 0x44403683de8173 0x13143388d570d2a 0x1f9a036c0250942 0x2e429a40eb81d6) (w 0x104e012895a8803 0x17f2213c0250e61 0x94002443d804a 0x11060128600800b)))))) (q (q (q (q (q (w 0x1ada239c0250c05 0x9433a4483804a 0x135601289048953 0xc5a270c0250ced) (w 0x942fb4317804a 0x13ee01285fa89cf 0x2fba282c0251245 0x945f5450d804a)) (q (w 0x11f6012847c8a37 0x345a298c02511ed 0x943644533804a 0x15260128d568a6f) (w 0x15622a5c0251a99 0x942564559804a 0x156e0128dd6895b 0x25b22b0c0251225))) (q (q (w 0x946004575804a 0x15fe01286148aef 0x19822c0c0250e09 0x943a3458d804a) (w 0x169e01287068b47 0x19ba1e7c025079d 0x9452f45d1804a 0x4fe012813e8bb7)) (q (w 0x14ba2f5c0251441 0x94131452f804a 0x1be012806e84c7 0x131212cc02504b1) (w 0x9409e44c5804a 0x960128026827b 0x242013c14d17e1 0x15c40714091829a)))) (q (q (q (w 0x5b60b685d081c7 0x2d422e8c14d1255 0x9844f645f5829a 0x17ee6c78a928bef) (w 0x182c335890102ae 0x1d0a2fec82316c2 0xa5a08fc79d023e 0x350c70e460184be)) (q (w 0x302425c81a50972 0x185627384d48c07 0x32921a4c349174d 0x13c285441d883a) (w 0xe74543404f8abe 0xb04266450b86a6 0x1bd427a84c68583 0x1d5227ac5f911f2))) (q (q (w 0x20c0c0455f897e 0x1fbc2af878c8c2f 0x59662a81648abf 0x22445bb85ab02dd) (w 0xb0c02082c482df 0x1b0c14985a4858b 0x189627385fe8c3f 0x351c301c3870c05)) (q (w 0x19061e8815c8c7f 0x208a12cc2591455 0x56a330c329189a 0x144c1a046638912) (w 0x17c412088c9089a 0xd7464143418bf2 0x1af454986e104fe 0x118430a466f8cca))))) (q (q (q (q (w 0x13241cb803f07ce 0x55c5358d270852 0x129430586b111b2 0x19c63518758872f) (w 0x1fba2e1c2ef0b85 0x282441046718ce2 0x1ca233ac2310472 0x1a341e483b70732)) (q (w 0x1fc54843999046 0x3dc0ac467782ae 0x156451246899146 0x147e121823f0a3e) (w 0x132c24682110cdd 0xc332851f1526 0x1b640ab83350c36 0x135418b84870c5e))) (q (q (w 0xedc5f489450992 0x1a3c36286ff0772 0xf44231845f0d12 0xc5e15585b28007) (w 0x156219ac0c90881 0x1324523845f08c6 0x15d436286ff0dc2 0x12361e880830472)) (q (w 0x16940ab806d0ced 0x132627384c480db 0xed41db801b06aa 0xed6088810d090e) (w 0x13521dbc4fb0c25 0x4442a483a708ba 0x1b2243c8230c16 0x182c1e483cd07a2)))) (q (q (q (w 0x1d7a036c8230d62 0x13c42ff43c98056 0x16ce29b81aa8a3f 0x2122309c4fb0cf5) (w 0xa9402e4677940e 0x290417c814100bb 0x9cc16d468981e2 0x1d642f8876684e7)) (q (w 0x1a242eb844d131a 0x1aae4d58a068d2b 0x2462356c56309d1 0xec29846b796b2) (w 0x17e433288f90bf6 0x1e72364cb611202 0x97408787e505f2 0x7ce0f982c5058e))) (q (q (w 0xb1611c857516c1 0x1af449c8945090d 0x121c2d246dd8bf2 0x182c34684a3076a) (w 0xf44411846114f6 0x214c3e2881f0be2 0x1692243c8630b2e 0x6c24e4597821a)) (q (w 0xc3c1ba46df8032 0x10402186ae861f 0x7660ec82288dc7 0x8a63db80251075) (w 0x2a4a373c2e11929 0xd1c1de46f785c2 0x12cc09e8ccc8e07 0x7e60fc84e6827b)))))))) (q (q (q (q (q (q (q (w 0x6c01d839d0401 0x133427186a506a6 0x20dc411885f0b4a 0x3d43db88390b16) (w 0x206c3d7850a81eb 0x6c16084e30e2a 0x10d42d284cd0076 0x206421b88230d4a)) (q (w 0x6e41187b30d4a 0x6c40e82c1108d 0xd7c31784c48403 0x1c5435284b506a6) (w 0x217a1afc82309c6 0x139a100c20119be 0x10c330443794ca 0x2ddc0e7807902ae))) (q (q (w 0x1a843458a05079a 0x138c38a80dd1146 0x1ecc5b085830b36 0xfac3f940438652) (w 0x222441b41cf84ba 0x335c60281568967 0x208c358860b11ba 0xce06f80328a17)) (q (w 0xf441948a050a09 0x11547038861178a 0x162e08c86c68a0b 0x1a341c785050be1) (w 0x160c36888230d4a 0x217442a80428c5f 0x1a341c7862f0a0a 0x160c36888230d4a)))) (q (q (q (w 0x35c06e84728a0b 0xd7c18688dd0b4e 0x169c3588a648b4f 0x17c442e462f9046) (w 0xe3c02146a1903a 0x79a382c5830da2 0x44c31747078952 0x20ec498885b0ff2)) (q (w 0x10da385c79b0f82 0x22bc26280d701ba 0x1e8c43387d107d6 0x115437d8a39110a) (w 0x4f221bc28d08a6 0x20fa38fc83d0f8a 0x4e2392c7c9027a 0x12a4392889503ce))) (q (q (w 0x1c7c26d848b06b6 0x1c541ce85830da2 0xd7c41d41e789c6 0x122e27386d686b7) (w 0x1c9e0cc8197045d 0x30742d381090cb5 0x208c35887df0faa 0xfac46b870109f2)) (q (w 0x1c6c18684b28213 0xd9c27c810901be 0x208c46b860b0e02 0x3262084c96307d6) (w 0x2f62398c30305de 0x266411647378d5e 0x232c42c4747845e 0x1ca41d8848e8ea3))))) (q (q (q (q (w 0x2124252813e8763 0x1a9c0e988530efe 0x18744d188e5004e 0x29cc31088f50e4e) (w 0x13cc381814d1216 0x2a4c3778cbc827f 0x26e416e82ef05e2 0xe9c2a483a883a7)) (q (w 0x44442c87eb10ce 0x214a177c8230c16 0xe9e37584eb0816 0x9dc209801f0fa5) (w 0x1fec62f869f06de 0x35bc6cd85530ad6 0x8d43fb83ad0b0a 0x4343fb85750462))) (q (q (w 0xeb40f189df1172 0x20c39388230c16 0x1a24086cb611202 0x18d415381c68753) (w 0x7611a801d09f6 0x11041bc801f0f41 0x8bc15f84dd0cf2 0x8d4119801d12ba)) (q (w 0x277c2fd810f0216 0x1fcc421839903c6 0xea441c8837097a 0x19ac48080830e4e) (w 0x2d84380860b0d1a 0x13cc0a688d71046 0x1b042734379875a 0x1f9426a836f0753)))) (q (q (q (w 0x208c30581110fc2 0x1b742a483a689bb 0xbbc25084b109ba 0x62446c89450762) (w 0x55c03f85a50222 0x4321d3c8230c16 0xa9c3ee43b1905e 0x8d411985b68ad7)) (q (w 0xa3c04181f50aea 0x235c5b088e50ad6 0x1edc1d68703107a 0x12f442187f31072) (w 0xde61bc83b1029a 0x4321d8c11303c5 0x2722086c3791482 0x15a453e89251336))) (q (q (w 0x119c29289c7150a 0x5c43ae446789a6 0xf0448e8a7282e3 0x182c41c87b70106) (w 0xde408681711046 0x37c02b828c821b 0x52c0f24171818e 0x22fa0f2c55d0b0a)) (q (w 0xf044dc873512aa 0x1ea440084ad0ee6 0x34e21bcc7f50fee 0x25d406b8cd709f2) (w 0x1f44ed828d07d6 0x1ac4380806b00ee 0x208c46b89390cb6 0x14f41bc84bd8226)))))) (q (q (q (q (q (w 0x18445ce84d286f3 0x4340f283790a4b 0x14dc15881aa83cb 0x281c130825705c2) (w 0x2d8432d860d02a2 0x1fbc55b8825103e 0x4340a6881b0f5e 0x18c04c80b286f3)) (q (w 0x243466183c5010e 0x1bec09e40638686 0x22fc0318087851a 0x12b41e087730e6a) (w 0x1fdc3d488010fea 0xebc1bc8a27029a 0x2e1c66b406383ca 0x1ac4ed828d0167))) (q (q (w 0x44c46b865b122e 0x18e0f2837900c6 0xd0c66180991429 0x2ca09ec9db12de) (w 0x235c32d891700d6 0x2134089813d051a 0xebc1bc806309ae 0x422031c14d03ca)) (q (w 0x2ce1d784f30c62 0x21412486111295 0x372405984d3089a 0x18e086806303ca) (w 0x7a2042ccaf0789 0x7fa059c3fb1462 0x110c06383ed0df2 0x244418f41098892)))) (q (q (q (w 0x426084833d0a06 0x33b418f82471249 0x4244328a271592 0x278466341098166) (w 0x2364214413d9ac2 0x1dd460b84a50cba 0x2adc3f78063027e 0x4fe0868819029a)) (q (w 0x35844f0895519d9 0x1ce4233828f027e 0x1fbc381881f1a5a 0x424226810d00c6) (w 0x1fbc696873903ea 0x4340318703103e 0x99429b864c8213 0x281c06b827b027f))) (q (q (w 0xa3449c865b13da 0x1fbc3d7828f0212 0x1c0c40f814d156e 0x4346e4810d00c6) (w 0x4362938ada8213 0x7966b089e118bd 0x23b467f8a370de5 0x330c542808b0462)) (q (w 0xd0c4868973078a 0x25ba0ffc305089a 0x2a14045813d033e 0x24344b983c503fe) (w 0xc1448f83a108ce 0x12ba0ffc343021a 0xb8c5034249868e 0x44c45788490ef6))))) (q (q (q (q (w 0x266c123897c84cb 0x252c2b48a850b0a 0xac4325410d821a 0x281c357827b05c2) (w 0x1dfc3c281f513da 0x12941718676848f 0x35c1e18369048e 0x994035807700fa)) (q (w 0xa34089865b1272 0x1864111873a84cb 0xf0c1b4824705c6 0x44c32d806b00ee) (w 0x113447d80d701ba 0xa34089826509a6 0x7fc124810d0642 0x18c084814d109a))) (q (q (w 0x11a40fa811e848f 0x8c418f89f705ba 0x25f44aa8d9b150a 0xce412385c31ac2) (w 0x21340ff8113021a 0x18c0848249029a 0x9ec054813e80c7 0x53417d41099272)) (q (w 0x210a031c063021b 0x1ac4ae411f8dfa 0x7fe28883c50376 0x94c33681630955) (w 0x6ec0e3829f0c6a 0xa3c15682b107a6 0x18c08f424783ea 0x18c0a680f080c7)))) (q (q (q (w 0x9261e881b080c7 0x2004132c7f50ffa 0xddc360433d8fde 0xedc340837783ea) (w 0x24042d385ff192a 0xacc15682b105c2 0x2d8446e807700fa 0x8e41628ae51272)) (q (w 0x208440d87af104a 0x44c14784f30762 0xe8615686e686f3 0xde41fdc1e31031) (w 0x31b42f843798226 0x205c41f88370887 0x18c19e837908cf 0x90c2a485fe86f3))) (q (q (w 0x24e417082df007a 0x1b0c2ce85a30cb6 0x1f443f5886b04ba 0x14d2256c11310b2) (w 0x2c744fc451180c6 0x156451284ed0b92 0xf841c2887309f2 0x8fc22484470642)) (q (w 0x1c0403f80c7051a 0x11742e5868d0dea 0x1ca442b844d08c2 0x17e446b865b1272) (w 0x14441e885f11046 0x2b0c6e48063095a 0x119c1bc862306f2 0x54c162437980c6))))))) (q (q (q (q (q (q (w 0x1ff41c2c1e311a6 0x11763fb87a90fde 0x29f4625446180c6 0x19ac2f98c1708cf) (w 0x20840a68b610cb6 0x118603184610762 0xf5448e44ad86f2 0xb7401385e30aa6)) (q (w 0x19ac41f85f303c6 0x205c2fc86f516c2 0x18c1bc84ad07ab 0x9141ee88c886f3) (w 0x276c2d3828c848b 0x1bea256c06b00ee 0x26fa288c44d060a 0x1d241e283dd00d6))) (q (q (w 0x15621eec44d109e 0x1bfc21481470942 0x26fc2ba83d90d8a 0x12b432d44298472) (w 0x12b608983ad09e6 0x16de42c87d1109e 0x212c3e488550959 0x7d40cd8c948b93)) (q (w 0xab4170836713da 0x17cc4ed8239097a 0x19ac480870100d6 0x13cc5b088d70cb6) (w 0x12f6089828f075a 0xde403185b70b92 0x10440da45b7909a 0xf141e18dd5107a)))) (q (q (q (w 0x32544e983d903ea 0x8e40d8806b0562 0x17cc17082df058a 0x2d842fc866b1202) (w 0x2134147837909e6 0x20fc42188390f6e 0x6d62db883700c6 0x16de0b28a7d1055)) (q (w 0x1e122e4c14d0cb6 0x1866171874914fa 0x196c33585f300e2 0x6d42e484bd16c2) (w 0x47c0318379109a 0xde62b58842836b 0x6d634481b51875 0x12f647081e31041))) (q (q (w 0x19bc265456b80c6 0x1284254461d87a2 0xec440044a98356 0x1a341da4631904a) (w 0x208c2f887291146 0x1fd41e881e316c2 0xed61d887f70f52 0x34c433c83770a6d)) (q (w 0xab415882e10356 0x2404572823900ee 0x206432d8b6111ba 0x206c3d787ef156e) (w 0x13cc0a68631076a 0x110c40b4377851e 0xbba1bbc377106e 0x5c63e887eb02e2))))) (q (q (q (q (w 0xf8426e859f090d 0xa3402b84470312 0x10640b884b110ae 0x17c446e8bc5089a) (w 0x196c03f811307a2 0x17e435e8939018e 0x268c31188230d62 0x15ac1bb8ac311ae)) (q (w 0xddc6e48063036a 0x15ac1bb83790ad6 0x18c1ea846102e3 0x154c145417182e2) (w 0xb7c64a814703d6 0x23d433285f305c2 0x13cc310861b1292 0x1d220c4c239051e))) (q (q (w 0xb8c3c28a7d1a5a 0x195c6dd82c68517 0xa2c177c5f30cca 0x1d9a145c11310ce) (w 0xf1c14683210dca 0x1b1c1c5897b0e2e 0x212c200834714b6 0x281c084820a86ef)) (q (w 0x23841bb886313da 0xa3c27987fd0f92 0x13145b883a88213 0x1dc1eb83d90942) (w 0xb140d884e300fa 0x1ea440087f50a22 0x82e29e83ad0fee 0x139c46e86eb0411)))) (q (q (q (w 0x1f444278147192a 0xb8413f823910b2 0x1bd45b0890115ca 0x66416443778bf2) (w 0x1d44042864913e2 0x2374046845507b2 0x1c4c35e8b610c1a 0x211431240858bf2)) (q (w 0xac4042c0850f76 0x15c14680d706ee 0x1ac03e8077018e 0x196c49c827f05c2) (w 0x13cc105811315ca 0x81c2a0420b851e 0x18b430285730372 0x1354270847d0be6))) (q (q (w 0x128433587131346 0xab415883d707b2 0x138c5b085f911ae 0x1fd428887fb0e2a) (w 0x13cc3fb87a91002 0xb8416f800086ef 0x54411c88f903b2 0x24043068dbb0be6)) (q (w 0x21644338b610cd6 0x212000c28f09e6 0x1ac4ed828d01ae 0x24e415682b105c2) (w 0x8e42fe807d00ee 0xddc089800115ca 0x6d403181090416 0x1ff2000c171051e)))))) (q (q (q (q (q (w 0x1f142d940858b92 0x131a084c64913da 0x424105c4ed09de 0x1bd44ed828d01ae) (w 0xab415882e100d6 0x8e42fe85f91272 0x2134089828b15ca 0x18c000809d010a)) (q (w 0x60b8828f036a 0x8e4031c1f51929 0x24042f982e105be 0x20f4042cb610cd6) (w 0x6000811e82e3 0x35c27088810b01 0x24e446e84a107b2 0x1e943f288af10ae))) (q (q (w 0x188c15682b10fc2 0x30ea08fc113054e 0x2c12000c6890002 0x1cd40f180731552) (w 0x208c34687ef0fea 0x378c6d2857480e7 0x2d840a687f70f52 0x55c11188fe836b)) (q (w 0xb7424c873b01f6 0xc7c4c385e30846 0x228c308855d135e 0x6d600081b516c2) (w 0xcf2145c1e31049 0x1bd430e4377836a 0x13cc17085f906f3 0x62a1d4c86b0fa2)))) (q (q (q (w 0xe8c2ac84830202 0x2f14370835d0832 0x195c4a488d90996 0x182433286670cd2) (w 0x14f424083a90be6 0x8e443583d110b2 0x7840bc435d90d6 0x3ec62a8aeb0d8e)) (q (w 0x6d40008119029a 0x41ae824903c6 0x168a0bcc377036a 0x1f443f5886b0472) (w 0x92407581e190b2 0xddc0da817903c2 0x5e63be882481d7 0x169405585ad1639))) (q (q (w 0x18142a584e709c2 0x1dc17087010bfe 0xac41eb83d900fa 0xb1457288d7055a) (w 0x3ac0bc41e18362 0x21143dd838481d7 0xdde40c835d9096 0x2075c1b501d6)) (q (w 0x2dea0dac0eb05ae 0x15442ba83690d1e 0x5346f182d78472 0x1ff41e887a90fee) (w 0x3ac1a387f5036a 0x1c9c2a589328753 0x8cc38989010ea2 0x17e45b080dd046a))))) (q (q (q (q (w 0x20c16081e30bfa 0xf4416b42c188aa 0x20c42c87d110d6 0xed62be84ba85af) (w 0xed41eac2c10519 0x41a38a1b1156 0xea4075834705ae 0x1fc2c640eb836a)) (q (w 0x133411f824300f2 0x1bdc1bc40798b46 0x6d41ae423f8cca 0x25dc3e740eb81d6) (w 0x15c0168061117a 0x3ac0bc402d868e 0xe1c2ae882c80af 0x15c00080eb8972))) (q (q (w 0xb1403583c282f3 0x6d63fb87a90ffa 0x90e25c8d470b15 0x90c11c8d370bf9) (w 0x15c0bc8387036a 0x409b80578002 0x53468588d2826f 0x6d609b81798fde)) (q (w 0x602121c52500ad 0xb5e0f188230c16 0x3441aec2390ecd 0xa3404188d30bfa) (w 0x4de0da8243026e 0x2b9439c8a7d182d 0x206c3d788210782 0x15c12181b5026e)))) (q (q (q (w 0xd1c50d8174826f 0x4dc000805702eb 0x248402bc0010c7e 0x15e02b8a41029a) (w 0x1fd43fe83d114f5 0x1fd209bc7ef1002 0x1c720dac801125a 0xe432584e70a3e)) (q (w 0x72c0cf82350466 0x37414f873b09f2 0xb744a880c701ae 0x160c2e8827712ca) (w 0x108c146832f0bc2 0xf8400083f907fe 0x16d4564831e8397 0x430889ff0396))) (q (q (w 0x31920e5c057075e 0xc7c664800b07f2 0x2b242da400b8b86 0x35844ff800b0636) (w 0xebc51383af0c22 0x12643e589528017 0x2c0e542438246 0x30ec005c00100ae)) (q (w 0x40417182ee8397 0x223411542779002 0x36ec0418239047e 0x2094400884f10d6) (w 0x9943f7422b8fa2 0x218c00e895c84cb 0x1c9c087810b0472 0x20c0f188d30bfa))))))))) (q (q (q (q (q (q (q (q (w 0x765b0890109e6 0x206c3d781e11041 0xb1200ec01d05df 0x2114425831b96b2) (w 0x8ac132801d0f76 0x72c02b84f3029a 0x1aaa00ec14d1242 0xda424c854301f6)) (q (w 0xce418f8c0907fe 0x225c6dd81cb83fe 0x2d8448088671002 0xebc52d87110512) (w 0x446b89a30972 0x149c106432f80ae 0x7c4161420d96ba 0x64151858d05c2))) (q (q (w 0xcc38d8b83021e 0x181c306820d051a 0x160c5b0825d0c16 0x219c19787eb1046) (w 0xebc42c87d11002 0xb942d9420d80ae 0x1332161c73b0aea 0x14dc20982e581ba)) (q (w 0xcbe1688bf50a86 0x14dc2998637038d 0x1cec2ba837980fa 0xda415882ad065e) (w 0xa3c48084f31812 0xe74146832f814a 0x1eac27187150512 0x1ea43fa87fb0a22)))) (q (q (q (w 0x296c5b084b90fee 0xa240cf43a9875e 0xa2652d84b912de 0xde62fe83790e75) (w 0x7cc29b82e509cd 0xde417e8bf517da 0x13cc3e28719014a 0xa3c5b0860d1202)) (q (w 0xab415883af14b6 0x91c1b4865883e7 0x3741f083e5092a 0x2ca442f8433018e) (w 0x13cc0f981ff0642 0x240425c83af0902 0x208c3528b610c1a 0xf4a0f9c8d71346))) (q (q (w 0xac415683790c66 0xe740f941ff83ea 0x115442b892d0ea2 0xea42fc87130d7a) (w 0xa3410688d71346 0x15c1d7801d0512 0x7d40e541f38002 0x23b41448901112e)) (q (w 0x7cc42484b914b6 0x2d8400083af0752 0x7410688d71346 0xa9c02c41cb80ae) (w 0xd4428e41f3860a 0x372c2d586d90b86 0x32242f086270ee2 0x15c416e82e105c6))))) (q (q (q (q (w 0xab415887a50ea2 0xda41688542848f 0x1e9c1238c090e76 0x17ac3998d3d12aa) (w 0x12e427982ad19f6 0x1af4496839d16c2 0x215c2fc87130ea2 0x115415387e50f4a)) (q (w 0x2b0c31181f3051a 0x83446b89a30396 0x72e00e80570002 0x1f444008dbb0dcd) (w 0x120a0f9c27f10b2 0x1ac16186cf0822 0xb144e983d9014a 0x1fd439581b50f56))) (q (q (w 0xa3424087f70f52 0xac413f85f90d7a 0xa3c11c8ae503e6 0x162c2798b611202) (w 0x23bc00084b914b6 0x15c1d781cb003a 0xc841f28432836b 0xf643a883c50906)) (q (w 0x215c496845513a6 0x1a942fc87130d7a 0x211403142479046 0x1ac12388490f76) (w 0x6d42fe82e105c6 0x8e4572827f03e6 0x13cc1478a5b0b16 0xa3400084b90902)))) (q (q (q (w 0x72c4778b611202 0x6d602b83af003a 0xf8422983330871 0x146c24c88110cfe) (w 0x1c6c5c1801901f6 0x213c3f580df0066 0x208c352860b0fa2 0x91a00cc5830c0e)) (q (w 0x1b3c20885db159a 0x1c4c22a87510902 0xb12019c8570bf2 0x1f9c156803300d6) (w 0x11543a882a70f4a 0x6431185f90e26 0x23bc14681b51586 0xebc00084f30396))) (q (q (w 0x248400e83ad00ae 0x16444f64019829a 0x126424a80fb06d2 0x6b200ec3e103ea) (w 0x2be4041843f14da 0x2c5c2a2403385fe 0x235c07d89a31b76 0x209443384d903c6)) (q (w 0x402b814d134e 0x32f46b08784836b 0x289c0f188650202 0x5344d38019036a) (w 0x13cc11588251002 0x6d602b814d134e 0xbfc1448e0b1425 0x16242fe41cb8972)))))) (q (q (q (q (q (w 0xefc03585530a06 0xda44d183c31936 0x13646dd86af11ae 0x7ce02b88671002) (w 0x12e449b8a5b0e21 0x146c34385448457 0x15d446686e9021e 0x1c84035894f0aaa)) (q (w 0x1c4400a8ba90a26 0x1e146dd823900f6 0x13640f9886b04ee 0x6d41d684b90456) (w 0x216400c80010902 0x20040a689a70fa2 0x187a0dac05710ce 0x16120f9c10105c6))) (q (q (w 0x168c11882ff15be 0x91e41288590fa2 0x91c14680df11a5 0x5344d380190002) (w 0x20940da87eb1002 0x37c4f1828c848f 0x231c03c844d018e 0x4412824710d6)) (q (w 0x269c3e888590032 0x6d43f58801029a 0x7ce0f987ea80f3 0x1ec388863b0e41) (w 0xccc34b42478972 0x204433f869b08a6 0x5407d810b0a36 0xa3438880df0e36)))) (q (q (q (w 0x91c30586a500f6 0x12e40f987851046 0x6d43f58079075a 0x1f444d38801109e) (w 0x6424084f3029a 0x129c30a40798002 0x3f407f80dd079a 0x234c42b84e30732)) (q (w 0xa3437d808303c6 0x6400087730066 0x1fbc3d487f700f2 0x1ca07fc0570fea) (w 0x794293858712f2 0x400c80ff13c2 0xbfc6f1815c80e7 0x15d207fc7ef029a))) (q (q (w 0x23436280830472 0x1ff41e880ff051a 0x1ea43f787f500e6 0x1e400080190fee) (w 0x15c019800080e7 0x305c503408d8032 0x6d640f8c5301ff 0x1cc02b814d011a)) (q (w 0xcc6dc87ce811b 0xbfc5468057011a 0x6d2019c0190002 0x23602b814d0582) (w 0x1e4039803307a9 0xf044aa8738836b 0x6d440d87af19da 0xa3404689e11ac2))))) (q (q (q (q (w 0x6403c80730066 0x236159875e8067 0x137a019c0790066 0x20c0ae83d10232) (w 0x8e423441b5829a 0x314c60b882103ea 0x7960a681b5103e 0x25c0d181a500c1)) (q (w 0x7940f9c2ff00f6 0x2b920f2c2ff151a 0x24040fa82390742 0x206c3d7881f1042) (w 0x79414682c116c2 0xa3c02b800109e6 0xcc03980790032 0x1eec0a6831a80e7))) (q (q (w 0x1cc1bb41e5908a 0x4340a689210066 0x1ce26c83228067 0x1eac1e08d3d0e69) (w 0x1ea43fb84b9065e 0x138c4d1839d16c2 0xa3422a88d710ae 0x2042123c7fb0396)) (q (w 0x27b213bc5a501f6 0x7fc0cd872702a6 0xa3c27982b30eca 0x37406b8b611202) (w 0x17e4389875104ee 0xa3402b824708aa 0xcc04680010396 0xde2019c01900f2)))) (q (q (q (w 0x1f1411c82b1055a 0x2365b0890110c6 0x7fe0cb8e2d0f91 0xce0a689210065) (w 0x9da123c2a701d1 0x91c1468455043e 0x1e40008019029a 0x92c0d240198066)) (q (w 0xa9c3ef424b975e 0x20bc03c80330032 0x20941c2886a8033 0xaa019c8590fa2) (w 0xa6c00c40798566 0xb0e46987588583 0x17ec393854b17d9 0x54c30b42e582ae))) (q (q (w 0xb0c06e82e50637 0xacc1608751055a 0x1c4c3328079051a 0x2404411860b0bf2) (w 0x2c22e803316c2 0x141c14f400b8032 0x178c26f82d301ce 0x2a3404b8b4f03e6)) (q (w 0x1e617f87cf13fe 0x7ce41284bf0ed5 0x7cc15984b702f1 0x15c414688230c16) (w 0x15c0a6807909a6 0x5e6000800b0032 0xb0c1ae831b0bf9 0xcc22e860b0566))))))) (q (q (q (q (q (q (w 0x15c03c81791046 0x2e0a680010016 0x2c0b384d70031 0xacc4ce87648017) (w 0x235c106884d1346 0xebc14480cb06d2 0x134c307855300ae 0x1e600080190016)) (q (w 0x178c2b781b709a5 0x1e42c58ae505ba 0x12e400c8289112e 0x15c1d78a5b0002) (w 0x1e600c8a410016 0x25a449380990d9d 0x64469e81a504da 0x135c25c813306f6))) (q (q (w 0x4f449481a48197 0x1ee25c80cb00f6 0x289c11582b319c9 0x24dc52d81af10ca) (w 0x1e40a6801900f6 0x1ee000800b0972 0x11ec19c8a15187d 0x63406040cb94fa)) (q (w 0xa64035819f07da 0x26dc69e8bb1053a 0x6440628339187e 0xdec500831f0606) (w 0x135c2bc80cb0266 0x12e400c805709a6 0x1e4005814d0396 0x64520807b0002)))) (q (q (q (w 0x1fd2000c14d05f6 0x2e3f987ef141a 0x212200cc2a9106d 0x3fa03cc83d01ca) (w 0xf8403c807b83c6 0x127c0638027088e 0x208c358800b0c16 0x1f141cb877e80f3)) (q (w 0x32e41e884910ce 0x39641b8cf719ad 0xd9c06b807b0195 0x9c2c18951051a) (w 0x182c539849f002e 0x32e41186b10016 0x21243e2816d0efd 0x11343a8807b107a))) (q (q (w 0x9c00580cb00f2 0x208c35885f90e26 0x5427386ea8017 0x444029840b0d82) (w 0x1f544a1894506de 0x1fbc40087f50ff6 0x17e435e87f30f52 0x207a03cc8230c16)) (q (w 0x208c305883d1b56 0xd405e847e8197 0x302c13a829e806b 0xd40048031081e) (w 0x2062018c449088e 0xf8401888370b3e 0xc641186b1088e 0x28b201ac0351375))))) (q (q (q (q (w 0x7d429c85531466 0xd400489ad138a 0x14fc03f857e806b 0x2bd432d8cc10d82) (w 0x12cc67b88190032 0xc401a87e9106e 0x15c406589df018e 0x13441de88230c16)) (q (w 0x8044418a388033 0xc6411860b029a 0x1dc1a984f90991 0x1a9432d84b507d6) (w 0x138c2c189511046 0x10c40b40358e2a 0x10dc01a87b71076 0x208c358860b029a))) (q (q (w 0x3742c1895106ce 0x4146803101ae 0xc425980e48063 0xa3441186b10196) (w 0x10e38f88668063 0x426883bd0061 0x446b89a30032 0x1f6460e83a68033)) (q (w 0x1e400c87dd0fbe 0x235c35889a30016 0x426883bd1046 0x1344257400b8ae2) (w 0x78a018c0010033 0x14c0038391154e 0x1fbc40087f50faa 0x207c629807a80f3)))) (q (q (q (w 0xa145f6407b829a 0x14c273885910ce 0xe443d08007003e 0x42c2fe849b06d2) (w 0x78c04180fb021e 0x13e4411868d11a6 0x28aa03fc58312a2 0x20740fa84db131e)) (q (w 0x160c4a8807f103e 0xb9203fc9ff07c2 0x2d64142895d038a 0x1fc4248845108e) (w 0x19940a689ff07c2 0x2404411860b0bf2 0x1844018807916c2 0x160203fc0010016))) (q (q (w 0x154c51582b1057e 0x16ac2f085dd05ba 0x16642c9826104ae 0x1f9452e89ff07c2) (w 0x1f8c3f087eb0f4a 0x160c4a8807900fe 0x400586110062 0x8203cc8df0017)) (q (w 0x7ac03c89870b56 0x4268897f077a 0x44c1d340218016 0x3ba03cc8230d62) (w 0x1e441d883d0106 0x237c6e488bb051e 0x268c411860b051e 0x1e6000814d11ae)))))) (q (q (q (q (q (w 0xa9c4b084db10c1 0x25444ff83e10b32 0x184446f825d0b06 0x4005802100f2) (w 0x317429c400b8ae2 0x1cd46148959148a 0x1ea43fb80530782 0x3082010c7fb1002)) (q (w 0x8456140799386 0x1fd44a188d71346 0x86018800b0002 0x1abc29f86c10afd) (w 0x1fe49c865b002e 0x237403589a3170e 0x196c26d80bd91ae 0x210c43088670226))) (q (q (w 0x93a065c5710002 0x17f2072c007177e 0x1ac04588b9172e 0x14c411860b01ca) (w 0xc400580010196 0xe8c03f40ef8042 0x268c5c3853f14d6 0x196c46b86b100d6)) (q (w 0x1fa441b88491046 0x2f40b5407f8ae2 0x1f7460e87e514ba 0x40a6807f01de) (w 0x84018800b0ae2 0x183412e815080ff 0xa9c06540bd96c2 0x8403f80310016)))) (q (q (q (w 0x12cc54488488197 0x84018807f0196 0x219c6dd86ae80ff 0xc8418781d68197) (w 0x10f41e386d70d06 0x35c035803f09ce 0x2a9c2d2815701ba 0x15c41b48079051a)) (q (w 0x1f4442c8481075a 0x160c36888230c16 0x218443384db0196 0x1d92065c6110002) (w 0xacc1db40ef8566 0x3fe2158053002a 0x297422283e11405 0x56406380ff00b2))) (q (q (w 0x24fc71a83c500d6 0x182c07d810f0216 0x19642c189511046 0x4ce5f2805281ff) (w 0x171209ec261076d 0x14fc2a985dd1336 0x31c035813314ba 0x182c07f85a502ae)) (q (w 0x226419940ff9046 0x12ac0f884330622 0x1acc2ff867f07c2 0x4042a5851b0932) (w 0x150a0acc48101f6 0xb8455f85ff03f2 0x37406b81590b02 0x1d4413b82ad0562))))) (q (q (q (q (w 0x215c22a892d073a 0x15c432c80ff051a 0x17e438986bd075a 0x3fe07788230d4a) (w 0x28f460480530f4d 0xa9c25c80ff06d2 0x32c00088d71346 0x2c018802100fe)) (q (w 0x1e41b481868197 0x3fe07d890680f3 0x1e414689ef0ebd 0x3fc411860b1092) (w 0x160c46b89511346 0x184406587e91092 0x2c018802100fe 0x83c2ac400b8002))) (q (q (w 0x12c41e884a10b96 0x1fbc09b86e1144a 0x1af43fe87f51002 0x21a010c5f90dea) (w 0x1fd440087a90fee 0x38c045813280f3 0x1cd401080791586 0x1fcc28a85f9048a)) (q (w 0x20043fa87fd0ff2 0x8629e800b0002 0x53455b824911c1 0x1fc0f182ee80ff) (w 0x21e005803300ff 0x53404388bb1031 0x142a043c8230c16 0x2f9407c40cb81ae)))) (q (q (q (w 0xf4273817e81c7 0x38c3f588e301aa 0x5c03580cb051a 0x210c44281130cb6) (w 0x2d840a688590fa2 0x38e1d688230c16 0x176c63a8acd0905 0xab42d6836910ee)) (q (w 0x224451e83d90a2a 0x24b41ce872506b6 0xa341b3885708aa 0x1c4c35e8053022e) (w 0x1b4441186b10bf2 0x4de1d6858312a2 0x31fc16f82e11b21 0x30743f388dd05aa))) (q (q (w 0x1f8c3f087a50fba 0xa9c00085f90dea 0x38e00080e3026e 0x2b9409bc9ab18fd) (w 0x212c0acc5f90dea 0x21c071884f108e 0x8429e800b0002 0x21e25184e08043)) (q (w 0x38e2688afd0065 0x400580210f06 0x5e6282828c82db 0x43c08582ab076d) (w 0x234c5ad81e305ca 0x5341478053002a 0x208c30585f90cca 0x1f244108b611202)))))))) (q (q (q (q (q (w 0x30ec0bfc42b10aa 0x17e435e882102f2 0x1ebc0f041798002 0x61e0d883d11036) (w 0x38c240853d02f2 0x40b6800b0042 0x401084d115fa 0x56c0a9866081c7)) (q (w 0x126424d83e106d2 0xdda0adc32901f6 0x8431f80e30016 0xcc03f82648043) (w 0x1e43f9407f8016 0x20fc2ab81e680f3 0x1e401a8c9b1086 0x3d402180d709b6))) (q (q (w 0xa341b3870b086e 0x182c07c8015022e 0x160c4a888230d62 0x840a688d71346) (w 0x1fc1d680010016 0x219c05e87ea8087 0xacc09e40799086 0x1b7c0a88077023e)) (q (w 0x1e943ee816b1272 0x18340a687e50fc6 0x2b0c03c853516c2 0x2c00080210086) (w 0x10c5618079054e 0x98429840438042 0x54403b855705be 0x196c09c8c7f15ca)))) (q (q (q (w 0x211442788471096 0x10c41b88490fea 0x160c36885f90dea 0x2c0108b610c1a) (w 0x1c1414640438002 0x215442e817f1c0e 0x61c019833d1042 0x2c000833d0066)) (q (w 0x309c35740799876 0xab41588077044e 0xb1463f813915ca 0x1fec3fe87f91286) (w 0x1bd43fb87a91002 0x42c186d10bf2 0xb7c12d8c2680ff 0x2b94357854100ee))) (q (q (w 0x21ac6dd82c509b6 0x21643e8886110ce 0x2afa05ec5830da2 0x3ec142818b0562) (w 0xe6c24a849b07c2 0x136c357854106d2 0x1f2442e88631bc2 0x235c4d18b610c1a)) (q (w 0x21443e0806281c7 0x9842ce406390b6 0x1bc42a584e70412 0x21dc27786050bfe) (w 0x1dc031851518fe 0xb842fe89d30562 0x38c572823905be 0x3e400a807f017a))))) (q (q (q (q (w 0x1b442fc86f5051e 0x268c5b089010b06 0xeb4240800111ae 0x12541bd8a0080ff) (w 0x16542cc85ab07c2 0x219c3f584db04ba 0x2f62c1895110c2 0x309a071c2a70fc5)) (q (w 0x6fc35782df00ee 0xb541628c7f022f 0x1f8452e813919f6 0x17e41d686f50fca) (w 0x1b44071851510ee 0x2b8415380010b06 0x1e403f8ac3017a 0x1204000800b0042))) (q (q (w 0x45c57240798086 0x17e437a8c7f03ea 0x4e40ab81e5075a 0x213c423884b01fe) (w 0x1fa442487f50f76 0x268c021848100f2 0x235c30586d112a2 0x2c01088230b06)) (q (w 0x14c41e9400b8002 0x43c08582570043 0x21646dd8a070fb6 0x1aba021c8670fa2) (w 0x105c15c85411b2e 0xb8430286f10e1e 0x1e62c1895105be 0x3ec08984991085)))) (q (q (w 0xf8413082570b02 0x1f4442c871d0b2a 0x150203fc58312a2 0x10c05ec1f1041e) (w 0x216412d80790e76 0x219c26d85710fa2 0x14942c186d110c2 0x2c46b89a31002)) (w 0x438002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,10962522410937311888044401098057317241316540882958),(2,1805962143481282566),(5,9150593969138767757343),(7,98967590600843),(8,1121528812863610958),(9,14161666199),(12,1085496718249115763),(13,554659401079986160339584802838),(14,13356429060913209434171),(16,145657968880994446161649843402404968677386),(17,72542928725779933591380108),(18,2312449737668424247267662166745110),(19,981886983817388059),(20,136903090692231),(21,15101255704),(22,1058472920723677298),(23,16711041113),(24,9150670557275233345567),(25,9150666037728257507359),(26,156546506101198067882503618060421483872262),(27,15637487750),(33,74962292984486045942022175),(34,118211393167499),(36,8560329700476840362167),(37,9187564043225642893426),(39,1085496716705767610),(40,15100788769),(41,1035928528602734689),(43,1117021915707818015),(44,119309226369078),(45,136905372827849),(46,15032836129),(48,1017933926738837618),(49,6125867125758188055375005291511852),(50,923340190273118349),(51,1121524964169949298),(52,75264266383184937822576844),(54,156546506101198065766588267816342144671770),(55,963203790936997240536834424849),(57,134152364900451),(58,4125801216374089959042716460785138797541392418),(60,492748808054210104164257477494990757494818),(61,579418204928159521902023671839),(63,337580048758552002068772081097519634055199),(64,1121514518407086194),(66,279806791407756816896328220704),(67,123314123386407214983577672),(68,1080963973643952151),(70,326709954617411669875600696136759544897554),(71,1103448436743397464),(72,1013409975407730711),(74,136905372655730),(75,128657559011467),(77,166033839407118),(78,1058472921126355058),(80,67706339931542786231353480),(81,1049435480939176076),(88,16711647346),(89,972895731307700338),(90,8486488680432690946162),(91,124258908258418),(92,1080964525748797552),(93,8782565638935489725668479102959648),(94,13355924648405873598509),(97,4169432588351825379360),(101,1282437144757820672137991676139454007936737286),(105,573055446647536724749984978595671617896482),(108,11437373171306787553299),(113,126456051998822),(114,614091105900292572028767158407),(116,986406528108871734),(117,1085496717511090362),(118,1121520566324584562),(119,15704465514),(120,1294369),(121,136903291977842),(122,4543799557756877097648252462030870),(124,9150666050926625734753),(127,916185044938048404438043287579),(129,50033080918045),(130,123709554942097),(131,75264635318065312367788238),(132,2609342373603945598690324098543147707921481743),(134,12483739679),(136,10551947481160811274251),(140,131956093378672),(141,136904970092658),(144,8855491060922825105507),(146,75264635367604908268863694),(147,92487031332919954129707026),(148,16107430000),(149,129207314407563),(150,24181431311140196295327758),(152,8671010166567827783815),(153,69521167660138610362884193),(154,981886983952629915),(155,1657391190909968445),(156,108203325485551235583762470),(157,48384350765078),(159,282266651374322586111426314255),(160,12214255649),(161,136904903033059),(162,1116992771199328279),(163,7464223873909382567507512227364898),(164,968389382498607239),(165,1450157),(167,132506923581613),(170,122414291183437625738649622),(171,1288047087694594062),(172,66528037625888),(173,8080137822880460431387),(174,66196436616743308373516302),(175,9664077848),(176,123155973406774),(177,1414162721943052317),(178,1080966175754780784),(180,131956496031856),(183,62480652945560966867165760774480781391),(184,38884340721807665523239063332728356896),(185,4169401059855831392281),(186,1058472921126363250),(187,15089589791725851959306),(189,75259875432023019672190998),(190,8523368653384993456151),(192,10552501493737053216794),(193,68010121097611613884071968),(194,15033180193),(196,390683207983303278729615870825912221319200),(202,80273610948643),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,111234457600773039487164461),(213,14905419600110310195234),(214,66196436612234760943820814),(216,544997683829014560),(217,34155991763780352531103776),(218,4868320586089076319486071235936287),(220,194621209362531),(227,10847144912192706764806),(230,1058466323184025754),(231,65893319875754501448589363),(233,792356587435848599388837314592),(236,20267221033),(239,1044962122311057585),(241,43432857034778),(244,118211795632242),(253,14905446625006609326090),(254,16107659376),(255,166042362265635),(260,1639370192847331371),(261,202317723639856),(265,1085496717980836020),(266,15772434605),(268,9187532514179826393202),(269,911196410293036462894704099358),(270,16711524466),(271,117659959279639),(276,4665493985154719288114523450630166),(283,9187496482084474241138),(285,1080950781651591198),(286,960738189015586722443776229393),(287,68457675951880885720917219554778955808),(288,62129386946608),(289,986406529317183627),(291,986406528108929138),(293,69823841872942028716957834),(296,16711876713),(300,284758551601791832739608313890),(301,196819494387753),(305,143617366974359995321851920390),(307,9187564043223227007144),(308,75264524642109967430238414),(309,129206509101195),(310,100617327632498),(311,1017931725836279922),(312,950361788171845811),(313,465521978768795551508016021619),(314,837768498751094899),(315,8080070268882895757334),(320,123707273224246),(322,517972786523103285),(325,9150512868056021327898),(326,14362820694),(333,1843289),(354,4169414539314941124622),(359,131952066560054),(360,490934144315301922),(362,1117024661197520928),(363,963883572102684698),(370,53175245827228865514298202925385760774),(371,2292159902540193942389008269312028),(372,124807254859944),(373,1040455773166624950),(383,120410953375858),(384,136905372663886),(385,16443154546),(386,127008090284239),(387,819698566112215071),(388,1080987616164053008),(389,1040445325591035990),(390,19109721485375612037220243545558081558),(395,1675405039931916313),(398,111230362950551614549401679),(401,134155586650226),(402,134155586912370),(405,134154512908402),(408,12027664488512367419398),(410,122404993754203550075928582),(411,1121523315238363340),(415,136905372819570),(416,391223208147612961846082142238),(419,129208120270962),(420,1044962121572868231),(421,134154177323165),(422,74962293200719308108980422),(423,1035947225669755014),(428,66195551420748845068066905),(430,16106528792),(431,2332729674414680884921992781348896),(433,136351656951838),(435,1666451723256750181),(437,842271545871089778),(440,9187559513235186172018),(442,12175256455500821782538),(443,8855446074953256140831),(447,16175161405),(450,4169414564054086975519),(452,1121528813870309583),(455,1612415116274950179),(460,436892599731879950),(471,15705333875),(472,409871000759697439),(473,391843406298734606),(475,212942008510136900825406062598),(476,1504246261309030414),(477,747790745615525802462866235440),(478,1085496717980942542),(480,450378656582459409),(484,14429192216),(487,15053052125886106181711),(493,2150183024433192946639856491315210),(494,337597330771248384415926820311816019894298),(497,134705409581170),(500,702593979543412760),(502,134705409843314),(505,916177787583101432530488442964),(506,12470512451469814947858),(507,8671010166567828144242),(509,8265069139323823317018),(510,120410819158130),(512,131951261270128),(513,1121523315909517519),(515,118211661160562),(516,120410684416114),(517,901329760518984575620118863948),(518,1288047087694594065),(521,32342455257716895141478406),(523,112443752355270242096021554),(526,517972787999858726),(530,1062978719843827884),(531,14942407690241203429452),(532,735682425937941890182664564042904966968818813481299165198),(536,503677388429974213412066381604505008832546),(537,1540279456911474758),(538,1540279456911474710),(542,1787947744971800582),(543,1053962723623813234),(544,1823976541990764550),(551,16712114290),(555,16711041085),(557,12618117929806504124441),(558,8855364999162297057311),(562,12765561280206010277919),(563,1013423176460509199),(564,2213875027614258954266),(565,16443416690),(568,1666461612217483314),(569,1841990940500246534),(570,10670751777),(572,136896848994336),(578,508966138500579360),(581,1625818158386462726),(582,18777495623497251004816663595966521369),(583,1558296054712582170),(584,1558295504352788506),(585,1058470171944542378),(587,1657386792527921232),(590,517972787932479526),(596,16617317571327355797035062049118683170),(598,314455304582151017653340428168087105437727),(599,132506923581626),(601,8265123232001669980187),(604,14698537099),(606,72543592885137673183035423),(611,1657386792527921200),(613,1657386792259289136),(614,17594266599438),(615,1062974317032202355),(616,15436898419),(623,8080619762471717273746),(624,1837523629186318408),(626,15705358563),(627,1751918947952836614),(628,16712040562),(634,4169450606049607680042),(636,203417369329699),(637,1769933346462318598),(645,1282437144757820672137991676139454007936696326),(646,14942272545964605792262),(647,1121511768218574962),(656,13282196226605859799080),(663,2028387050589462625693412484128774),(664,31133529438102815655477258),(665,50180385232885341968700090921890496518),(667,1823976542863245327),(668,1117025214578606280),(669,1747458235386396716),(676,14351814606019314769930),(677,14351832620417824284678),(678,29319845736440270149648410),(685,14942272559708702466054),(687,10552465453950287142970),(688,299615948062349129859136684064),(691,62565896143685233074757654),(698,130869909538289826031460366),(699,15052993577442018426905),(700,131957100552306),(701,8043753311868605218931),(702,124259244089458),(704,145657469609199642671983077534381105168402),(705,420),(709,1080984316354281584),(715,409845160357314579),(717,424),(718,32438948806682),(720,8302021240799134081227),(722,17594266632214),(723,1282431700738532139905783645206867781380947978),(724,8523377665534265466995),(727,136905305702613),(728,1067473522573025395),(729,247603725516224686324409581583),(730,70730241085246973819846771),(731,8855450567561928638479),(732,1121528813870030962),(733,1121516718302879858),(734,986405980367044723),(742,9003029041347177382002),(755,7637843856559558606982),(756,972895729294139506),(757,15975330746489054158865),(758,9187519000082476769395),(759,927789357228875799),(760,508960090113040416),(761,175929444237344),(762,72543149883977557050908698),(763,517972784979329043),(764,413),(766,265738768441663502),(767,14315123789751604543522),(768,11437499269896189689875),(769,129207314800774),(770,15089887040847405711394),(773,3514655),(774,3547451),(776,136355616759923),(777,1472695771055865862),(780,9150598436450887753744),(786,247603725516224686323537100806),(788,14647165183078376472610),(789,14794739135668052885538),(791,10505736247035809134236324376068172590185231671322),(796,11031603344631304355874),(798,270242368740130830),(800,542281209981927381692559122446),(801,56628540162062),(802,63779392602162),(803,4169432579003291844622),(805,29922832695026112912244742),(807,3579078221848289452046),(808,3547447),(809,8670983143871089336523),(813,409860003831472142),(815,1612345298024710199),(816,463918595677175822),(817,3357699275819103510550),(821,3547457),(824,62266542308819273186017311),(825,3318087),(826,1121523314633326641),(830,80273610948709),(834,711649014735487006),(836,33),(837,3481935),(838,3514703),(841,124259378307186),(842,75264487753124319388418072),(846,9187451442237627744406),(848,72544035606949261717733408),(849,3357573164031870754841),(850,3514711),(852,9187460451637516640371),(854,136904969920626),(855,58830449360938),(856,3514715),(858,1035908187906162790),(859,4746638510286148668743993016975386),(861,9187564045424532250829),(864,409868250168680467),(865,32989308665882),(867,1080944184179867760),(868,17115838832783799473094385795219021842),(870,13825917006),(872,3449191),(873,3481959),(874,1974445),(879,517972787932028935),(881,58830448975883),(883,50180425894266592825286160888082284578),(892,1998909),(896,3416435),(899,35364769950886800243654695),(900,1085496712611577990),(904,1116972981198831736),(906,53332220182560),(908,1053922586415644778),(909,10551929453568162258970),(910,63779392733266),(913,136904365719666),(915,20267163662),(920,1085496714960543858),(923,9150639002934877700138),(925,4026925088),(931,11142914413086481104910),(936,206724829847640),(941,136905036890226),(948,269902968788146322503121567778),(951,74962256307208068395270259),(955,136904768585927),(956,32438814507037),(964,128657893703713),(976,1504245711217672223),(979,819735405792378934),(981,837749804301860922),(982,98968060395688),(984,927821796849270862),(986,113263322300587),(988,981864992377716826),(990,1058470170803470504),(991,16712007794),(993,16376537293),(998,70730646958599258543751206),(999,120410952908914),(1005,58827899101234),(1012,8634112177563386011744),(1016,981871590654828571),(1023,826978101976098343806891646990),(1032,986372986695770134),(1041,428),(1043,846816880043695580120248672326),(1044,136904701575369),(1045,1080950781652107279),(1047,15032655903),(1049,16711876722),(1050,136904701649097),(1056,1080987070233444441),(1062,16644522042),(1067,544988887064903712),(1074,124257096343666),(1076,136355616964813),(1078,131955220398129),(1079,8892312527214696603738),(1080,1639370194860736556),(1084,1121520564311597170),(1085,16711950549),(1086,9150621011627119288416),(1091,8338910223695174844530),(1093,136904970133618),(1095,1585320401054597151),(1099,986405980031524979),(1100,517972787932512298),(1101,8597218685024632193230),(1103,8855419053355559501905),(1105,3547423),(1106,1360143716006101034),(1107,269902968788123804504984715298),(1108,1085496717980704954),(1109,1058472920589369458),(1110,8855419025868775497821),(1111,29319845736439718850330655),(1112,1771076599854733115406),(1113,12482723895),(1114,981834202628743191),(1116,10551947470165694996494),(1119,103915124400186),(1120,1360145915297792014),(1121,91282533294887394091450382),(1126,1771076599854733148174),(1127,56628540211214),(1128,16175161576),(1129,43432857034774),(1130,8855405529915917942896),(1131,416),(1133,3579082729847909646368),(1135,136351924568119),(1136,8855419042361449373723),(1138,3416379),(1140,1121528814138654798),(1142,1008886590141939808),(1144,127008023109834),(1145,1080987069696835665),(1146,3481903),(1148,3221569574),(1150,131951059501088),(1152,3547439),(1153,9150593984536427307062),(1158,8634116677871190270156),(1159,986407080079843475),(1162,1099007517198532722),(1163,3416411),(1165,12322933991431280402446),(1168,15033679905),(1174,12987052816778924843040),(1179,1017933924591100018),(1180,409860003831472150),(1181,8633787858466026315806),(1182,1121528809910419486),(1184,120410953302130),(1185,8634112156672665083962),(1186,12986944727088460570656),(1188,3481969),(1190,15772237997),(1192,3449203),(1198,1360145915297710094),(1200,136355146186807),(1201,14362787926),(1205,2031671),(1208,120410080534685),(1209,113812742324363),(1211,129207784136843),(1215,132506923581610),(1217,136904365981810),(1219,16376537323),(1220,13825065015),(1221,14630469687),(1222,15033876576),(1224,1121528812595118194),(1225,120410617634963),(1227,3481963),(1229,1933493),(1231,1288072926217846801),(1232,11807033199946923212832),(1233,3416427),(1234,1080990366620844071),(1236,1540205),(1241,16711852220),(1242,16107307057),(1243,127007486189710),(1246,1121495274805854322),(1247,29319698112917294823981070),(1250,118211594494102),(1251,123709622509772),(1255,136904298930380),(1257,15200626076826045120544),(1258,1933373),(1261,127008023109774),(1263,86446239810705903323439126),(1264,12147990642),(1266,129207314784410),(1267,1121528813870399654),(1269,819734300642762767),(1270,58827831918618),(1273,1058466323519627468),(1278,1999021),(1280,134156526633164),(1281,7505387856700126030729720984199195),(1283,58827899101210),(1284,136905372786864),(1285,16174096433),(1288,64987548258139110620332170),(1289,1040449725517127830),(1291,1008859098927849495),(1292,827016490278240978391219650574),(1293,129207784661197),(1294,129207784562893),(1297,202317723697232),(1299,1085494518957400233),(1300,13577348635934797389872),(1301,517973337956999210),(1309,53332488683545),(1310,13893189767),(1311,129207314800794),(1312,1843233),(1316,136905574064343),(1317,16711950551),(1319,896339319089276680710371368990),(1320,13208413754460270772294),(1321,136904701575337),(1322,1121523315976364201),(1323,886435798775119776134854410298),(1324,12281397278),(1326,8634112154473641828406),(1328,129758143275051),(1331,1058472370632253645),(1332,67707889516590669651984416),(1335,120906233092572646318964786),(1336,100949475365906288218857546),(1338,136905372827879),(1339,10551893412126692425745),(1342,15100780689),(1344,299615947582513081169580752914),(1345,13758980284),(1346,132506654974096),(1348,517972784979566618),(1350,1040449725516931207),(1351,136905372786893),(1355,9187564036078683414704),(1358,1666466560019808338),(1362,1121528264315732168),(1363,14698496027),(1364,14697455643),(1365,136905037021384),(1370,118211594018951),(1371,8043708259925788049435),(1374,136354476007629),(1375,33853944681719847509622818),(1382,53330273763357),(1383,1121523315976626377),(1385,1040455773166428295),(1386,136355548889143),(1389,1044962120432017577),(1391,1085497817022742734),(1392,136355549462640),(1394,7583793184),(1397,129207314391179),(1398,168229171781655),(1401,708172432675303145588157923360),(1403,13318999609771288756258),(1404,8892371093253520957623),(1405,8707921659766699933834),(1406,1058470171944542394),(1411,1085496717242679497),(1415,15772262588),(1418,1666466566462398514),(1419,14698102859),(1423,1044962122311057576),(1424,1121523315238314134),(1428,12618090908207934595091),(1430,136903762043084),(1431,1121523315976560841),(1432,1040450275608289415),(1433,8560329705974532849870),(1434,1117025214175805640),(1436,136905372786904),(1437,16712007861),(1438,16711639221),(1440,15772000413),(1441,136905372663977),(1442,16376488141),(1443,1121525515469660375),(1447,130306826453197),(1452,1008919576832638991),(1453,1080977170870697999),(1455,1035947225669820618),(1456,432),(1460,1058470170803519626),(1462,16711876821),(1463,136903694844104),(1467,12618036865563303231567),(1470,129207784562827),(1472,15089945614031377539106),(1477,8855364996965891448886),(1478,129206508961931),(1481,129206509478030),(1486,132506923507916),(1488,1288072926284996630),(1490,8855274878243026100282),(1494,9187514500331408662735),(1497,837767398367150230),(1500,136905574113449),(1503,113812943519879),(1507,1085487371528036553),(1508,16711876789),(1509,16711647413),(1510,136905372278929),(1512,16644292638),(1513,136905372672205),(1515,927841589400092687),(1516,136355146809450),(1519,972895730905047175),(1522,118211392684167),(1523,8043600130098720235574),(1529,3579078226248215167005),(1530,1819509228529131554),(1531,819754099772031030),(1533,117659958239255),(1535,981904030141407378),(1540,14698496147),(1541,16376045725),(1544,11142315362309506523184),(1547,927827290380279867),(1550,8043618185727237677083),(1551,15975961310915394265102),(1555,2211005499581924213504224828604426),(1556,118211392708743),(1559,1504246261309030431),(1560,10469974044),(1563,10551803340134145040398),(1565,2031798),(1566,117658348609675),(1569,1049465171377447046),(1570,16711950540),(1572,129758144315435),(1573,113260302041103),(1576,12617969311018801094687),(1578,8855274911783164182555),(1580,287),(1581,1657386792527921249),(1583,837768498281513018),(1588,1121528813870317781),(1589,10551929466762301792281),(1590,1117012560865607769),(1592,132506923630768),(1594,104576326557677776622018591),(1598,8670987641972487307402),(1599,1657391190910009447),(1602,614091105900292572029304602831),(1603,16712040629),(1606,86447051521488347441324063),(1608,10603651102),(1609,12215107614),(1610,6125540270295956658547411164413986),(1613,1630362445917470779),(1625,12684501024),(1627,13208386729564038815799),(1630,1116991675178483832),(1633,72846414748459278966317232),(1635,124806650757288),(1636,98967590600871),(1642,120410080764061),(1643,12765664862997775466522),(1644,75263934283211826116313222),(1645,1085462078800461854),(1646,120410617364555),(1651,1053941280395296874),(1652,9150638968851158327395),(1654,927840490828922958),(1660,27505239328229385457360910),(1661,1053944579600334891),(1664,1008905284121591904),(1669,963872585442344983),(1670,1035926881885814886),(1672,129206509478058),(1673,1117019163639873575),(1681,1008919572671356943),(1684,1010270902122921203043815292947),(1686,3948013091777675517969),(1687,91284894117785883143143462),(1691,129207314800655),(1693,13893156879),(1694,127007485730951),(1695,1085466478256726161),(1703,136905574195431),(1708,8855419025868774957083),(1712,16174653597),(1717,891425031574052344718489354278),(1719,16175161520),(1722,503637843795665278203456558679590902759458),(1725,16107044919),(1732,1414189110893436978),(1734,16376496189),(1737,16710967385),(1744,113812742193227),(1745,136905372819687),(1746,16175161393),(1747,12027736552154121953286),(1748,136905372786861),(1749,10551947481162623221791),(1751,1121524415823708348),(1757,1117021362931564587),(1760,132504641413265),(1764,136353267761230),(1768,1080962878159519856),(1769,111829881506892948957519927),(1776,1080992565912535083),(1777,927843788423381007),(1781,981883686357368922),(1782,1116958684124274711),(1786,708163969013848120573620240416),(1792,284753715345052498618726211606),(1794,8523413693781259894935),(1800,2312459644815663563120083932020767),(1814,166033839439910),(1819,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2414680d100dd 0x17fc0c789c70ed6 0x131c28c84d709a6 0x1e142f185530ac6) (w 0xb8c16f82e105fa 0x20043e8885905ba 0x182c2fc86f515ca 0xfc220406f9046)) (q (w 0x16940ab86af002e 0x105c13082bb0572 0xb8430281ab0e1e 0x2544411860b05be) (w 0x2a9c421403f8b06 0x1604501846506d2 0xc5c130858f083e 0x2e04387876b082e))) (q (q (w 0xfc39d807f0506 0x1ac43e8885904b6 0x160c4a886d11046 0x268c037886709b6) (w 0x2004021886b11ae 0x10e005800110c2 0x1c43a58a7d0e59 0x2c15982fd0bfa)) (q (w 0x1be426804305c6 0x4040b182610b01 0x30c43b287610e9e 0xacc1568b610c1a) (w 0x29f40af407f8562 0x1cec159807f022f 0x10c005884d00de 0x8443b440318062)))) (q (q (q (w 0xac417e8a290996 0x1d8c037c515055a 0xacc3b387610e9e 0x1fe2fc86f50a7a) (w 0x47e39d82b306b9 0x4018804300fe 0x1794213808e80ff 0xa340d585530aaa)) (q (w 0x1d843a787631452 0xbf43b287670056 0x17e437a82b30562 0x47c17082df05ba) (w 0x10c005884d00fe 0x125a005c0010062 0x95c2c0402b8aaa 0xc62d286c30152))) (q (q (w 0xf0439e886f0b09 0x1edc013855d0e62 0xb7c05d40439072 0x7d404182e50352) (w 0x24041478053002a 0x1fc1538c1c80ff 0x17e43328b611072 0x10c41e88230c16)) (q (w 0x22c39e407f8226 0x1edc02980e50782 0x1fc55b88431072 0xa9c60e814d0086) (w 0x1582021c1131086 0x20e4021883f18da 0x10e08988431076 0x1fe53e83c10e79))))) (q (q (q (q (w 0x1bd429e806f15c9 0x1fc259408b8bf2 0x44c3db88390086 0x2c0008027109a) (w 0x10e6e08b34804f 0x1f4442c83c10e92 0x1fe4f08d61197a 0x23e16f82e10d91)) (q (w 0x21646dd8ae50472 0x42c5388825070e 0x2ee411868d06d2 0x213c53e83c10e91) (w 0xa3403f886b0176 0x1e1424c87cf07fa 0x21643e88861154e 0xa3203fc10101f6))) (q (q (w 0x1f3c0a983e1086a 0x1d4415682e50932 0x3ec029801506b2 0x182c2fc87130cca) (w 0x2d8448088230d4a 0xc9c11e83de802b 0x17fc5bb843305c2 0x1e942a583e10d22)) (q (w 0x37415682b10932 0x20443a8839d01be 0xa3422a8857125a 0x3ec00a80e3048e) (w 0x17e438986bd0cca 0x562b888230d4a 0x34041e080430e7d 0xf02021c7bb108a)))) (q (q (q (w 0x29f439687610e9e 0x27846b080430177 0xff4146845b0e96 0x5424c83e105fe) (w 0x40407d800b0002 0x213403f88230d4a 0x56000800b004e 0x54c06e82ad05c9)) (q (w 0xa3422a87511022 0x17e438986650f9e 0x2d8448088230c16 0x9c07d884d00fe) (w 0x23a021c0010016 0x2124572823903ea 0x21140ad8819070e 0x126c085884b108e))) (q (q (w 0x41f480bb01f6 0x2c17f828d08b6 0x1a9407d849907c2 0x213403f80431046) (w 0x54000800b004e 0x178c1f688a8802b 0x342a013c55d130e 0x105434c83f50856)) (q (w 0x1b042478491000a 0x378c03b83c306d2 0x1ac35887a9029a 0x208c3058157002e) (w 0x5400587f30b4a 0x9c58385388087 0x15f464240278aba 0xa2c013807f89ca)))))) (q (q (q (q (q (w 0xa346f685a4811f 0xf72047c08f0177 0x2f7c1a2886b1852 0x312072c4c101f2) (w 0x7a4060832b0606 0x1c44136840701ce 0x29f46148e37026a 0x21640a683c10e92)) (q (w 0xcc072884f0fa2 0x186423440c1811e 0x3044338dbb1a5a 0xcc072884f0472) (w 0x2ec047886b1086 0x1fac351876a811f 0x2c0008843011e 0x82047c043002a))) (q (q (w 0x1dc16f82e10152 0x55c0fa8a0713da 0x207440f881b0f5e 0x208c2d281e30c16) (w 0x8401382d68043 0x1c24022831e804f 0x2e742f48bdf0166 0x14e2022c07f009e)) (q (w 0x157446883c506c2 0x34fc2c340b380d6 0x1c0068c43110e 0xd3443483c30726) (w 0x2cc27288650e5a 0x3440ab840d00d6 0xa3441185a50c16 0x2c0868027008a)))) (q (q (q (w 0x1ebc03740078002 0x78c2f9881d1036 0x1bd4332814d16b6 0x31640ab80278bf2) (w 0x401080458a7a 0x54021808f000e 0x2ce09b87628043 0x94c2a38d8d0d85)) (q (w 0xf84235832b064a 0xc8419d8433063e 0x11545338a3d078a 0x208c3528133051a) (w 0x1ac09940bb80a6 0x306411860b02ae 0x27b4046856110c5 0x35c22a82530ea2))) (q (q (w 0x1394060828d110e 0xa3c02980090176 0x1ac2fc87130b4a 0x84411860b02ae) (w 0x2c021808f000e 0x1b1a004c0150002 0x2365f280b9171a 0x211c3dd88450115)) (q (w 0xf0c32984d28117 0x22e035808d0116 0x18a046c5b71095 0x8e416f82e1026e) (w 0xa3c045808d15ca 0x2d8448085f90dea 0x32340598ae48117 0xa3406885f90dea))))) (q (q (q (q (w 0x208c30581570116 0x2a02045c5a5029a 0x31fa046c2df05c2 0xac4031810909de) (w 0x2b9411c82df05c2 0x4004808a8167 0x10c04780070016 0x1e61d8021002a)) (q (w 0x262358bbf1669 0xbfc4e28adf0a71 0x78c30580c70302 0x182010c8230b4a) (w 0x12e417f81490346 0x19340934043926e 0x22e29b89ed140e 0x281a047c7d110ce))) (q (q (w 0x3bc3a889ed011a 0x17e4389805306b2 0x208c3058157011e 0x10c14685a501ae) (w 0x14e14780eb09ca 0x2dc19280090345 0xcec26988ec8013 0xff42198b35089a)) (q (w 0xf14190800907c2 0x1a940ab806b00a6 0x10c14688230c16 0x12e407584e5126e) (w 0x9c01940218042 0x208c30581570a7a 0x94c4ea86c2804f 0x13941c88061169e)))) (q (q (q (w 0xbfc24a8055004e 0x69402140278f9e 0x125402a80270292 0x9e17f87cf016a) (w 0x169406880450ed5 0xf3c01584e08067 0x5bc239845908a2 0x21f43dd88490072)) (q (w 0x211440c884b108e 0x68a015c4e511da 0x2dda01cc0b7012e 0x604021c7630536) (w 0x3e4015803907c2 0x2d6a015c4e5126e 0xd6435087510ac2 0xc2201cc5f90e26))) (q (q (w 0xf8421684df02de 0x53453b80430ec6 0x348c0c084e501a2 0x24dc3b5802b0072) (w 0x1c4c37a803309ca 0x55c00b86a50bf2 0x35c06888230c16 0x5340108027051a)) (q (w 0xa3c047402b8b4a 0x1f2404588628067 0xac69b80330166 0x55c013828d01ae) (w 0x169437a860b1202 0x842fc882316c2 0x2c000884d051e 0x87a000c007002a))))))) (q (q (q (q (q (q (w 0x1c0a68145048e 0x5400085a50016 0x4520882f0003 0x8c41bf873a8003) (w 0x4291800798e2 0x2cb4634831e8017 0x560008acf151e 0x54010c2691671)) (q (w 0x2e000800b075e 0x12a00ac5230f7d 0xf8c5d940279686 0x400580148057) (w 0x312c1208c1e8017 0x5342898b61136a 0x42eb800b11e6 0x240439385748067))) (q (q (w 0x12cc4cf873e8073 0x208c38a860b1032 0x2c4798033089a 0x1f2442a806c8067) (w 0x10e44f88e11042 0x227c02183d10ce1 0x18142bb84288087 0x282022c2af0556)) (q (w 0x114025c06b0296 0x2adc67687590406 0xf441eb881b0f5e 0x14ac27985c7029a) (w 0x429e800b113e 0x116019800b097a 0x207c0fa804b1199 0x8e43f78ab719da)))) (q (q (q (w 0xdc022814d07a2 0x2e2c5e4852b1662 0x400580330086 0x822019c00b097a) (w 0x131c01bc6290dda 0x15d437f82af0556 0x80c5ac8239119a 0x5345e48d010792)) (q (w 0x1eec3fa852b0a26 0xf2c42584b3108a 0x401988191096 0x130c1af40338016) (w 0x182c22e88af1b56 0xd9c279889f1046 0x10e146858312a2 0x1fd440c8dab106d))) (q (q (w 0x10e411860b0086 0x78a019c00b0066 0x33b2022c3d111c2 0x2fcc3ba834b1816) (w 0x1143f78675165a 0x173c226852b113e 0xdc0a340458002 0x25240f682af0556)) (q (w 0xf2c11c8621119a 0x12cc42583c91172 0x1eec4228819106e 0x11401bcb590fea) (w 0x2c27985c7029a 0x227a022c0330002 0xd9c22e8377006a 0x3d44a880dd01ae))))) (q (q (q (q (w 0x1134022828d0b06 0x42eb800b0066 0x236c0f684a88067 0x12842a6403588d2) (w 0xb8430284e107ce 0x1d6415782ab006a 0x206c3f787af156e 0xf441eb83d90472)) (q (w 0x113444f84bd029a 0x13cc2e3814d006e 0x10c00080330016 0xc17340338016) (w 0x1fdc3d487fd0eaa 0x2db42bd40038106 0x188434583b90642 0x171c32780031b56))) (q (q (w 0xe041842b09e6 0x123407b81f51161 0x20fc10180c30472 0x1edc41c8deb0eba) (w 0x294c04180030fe6 0x181404340039792 0x117c15782ab0366 0x30c11c820308c6)) (q (w 0x20843d7875919da 0x294c00188171036 0x33e2001c2511792 0x8e42b283691892) (w 0x212c68086b7025a 0x1fd440c88370966 0x294c5e4800316b2 0x2d6c4df4003829a)))) (q (q (q (w 0x82201ac14d11c2 0x1d640bb8c950de2 0x378c04180770f5e 0x13b413f82110072) (w 0x8e406185f31446 0x277c5968395006a 0x19ac48088a31292 0x53444786c50d7e)) (q (w 0x158c5304035889a 0x1adc096823919f2 0x12cc4258b59165a 0xd43fa8819106e) (w 0xa3c279814d0006 0x2adc317850a8007 0x10b461784f9102e 0x1a340a68715085e))) (q (q (w 0x3742c1895106ce 0x208c30589df01ae 0x13cc0018377051a 0x40058033021a) (w 0xce5d287ee8007 0x2cb470886ad10c5 0x208414784f31066 0x26f448a8066806f)) (q (w 0x20cc10e89e117fe 0xdc14688af115a 0x26f201bc44f0802 0x129410e877513c2) (w 0x11e401b4043915e 0x2122022c89f0066 0x212c6d58e110312 0x1eec4228819106e)))))) (q (q (q (q (q (w 0x12e14784f30fea 0x193c3b988bf0161 0x14e0a687f31bc6 0x20ca01bc037107d) (w 0xec40214035806a 0x8fa021c44f1772 0x10c3db88170bf2 0xdc11c8035051a)) (q (w 0x2ee4025804500a6 0x113c27985c7051e 0x35ec1e88988806b 0x113438a40379716) (w 0xd44c680371066 0xe000800b0006 0x1bac273832d0f41 0x268c4a281110816))) (q (q (w 0x1b0435e860b0d1a 0x17e4411836f11ae 0x1fe43f789430ff6 0x1e4018400b8f52) (w 0x136c36889a304b6 0x1ebc40f858311ae 0x42e3881d1036 0x2c08981e30063)) (q (w 0x2e2688571077a 0x20cc4c384e5046d 0xc005844f012a 0xe6455f400b8002) (w 0x20c6c48c9b04ae 0x1cec05e8b610c1a 0x20f426d825b00f2 0x1fcc2b885c7077a)))) (q (q (q (w 0x134440b88390f6e 0x268c41d85830da2 0x2c001800111ae 0xa3445a8228806b) (w 0x14c201bc817012a 0xda021c10f0216 0x4001800b006a 0x2e1d8845c8007)) (q (w 0x32415782e10b65 0x19943ac85f30556 0x1ebc2fc89390cb6 0x1174005881b1042) (w 0xe1441f400b8006 0x2c3db8839102e 0x2cb441940038006 0x8dc419400b8d5a))) (q (q (w 0xc25983fa806b 0xbe01785f08007 0x201bc3811659 0x10ec59c40459b46) (w 0xebc2848321035a 0x378c01085230097 0x43f7814d075e 0x1160008015008a)) (q (w 0x1bfc4478d930995 0x378c11c85750d8a 0x1ff43d487f7029a 0xc02280010066) (w 0xc8422680488067 0x1a3c3628c2f111e 0x126468804a808b 0x82025c5230106))))) (q (q (q (q (w 0x1e2918007075e 0x8600080030096 0x1c1808a8f1659 0x932010c0010042) (w 0xe344a6404b8296 0x2f243638dd100a7 0x331a02ac1191662 0x243c5e481a500a6)) (q (w 0x14e2958b471662 0xeaa033ca5300a9 0x2cb42b1838100ca 0x2cec47983d100ce) (w 0x3ec59081cc80cf 0x228c5d08157018e 0x19c0ae804507f2 0x11600080030106))) (q (q (w 0x1ef40078a110c81 0x2f2450d821500aa 0x14a42958b4700a6 0x40018083008a) (w 0x17c0c980a2801f 0x2b4c02586c70486 0x295447983d10232 0x5342948aa5075e)) (q (w 0x27c2fa40458002 0x31540c9804d008e 0x1b1c1c182430936 0x1a72023c14d1bc2) (w 0x191c22681bb1c0a 0x12c02382390186 0x45528a5515a6 0x1140ae8003080a)))) (q (q (q (w 0xc04185130a52 0x4010800f075e 0xbc40c98022808b 0x2a94032856d0bc6) (w 0x11e23785d68047 0x23cc1e880231ba1 0x142421d85d68047 0x2cec023802302ba)) (q (w 0x3c1d78a55008a 0x4001814d0106 0x1ffc3b3400f8042 0x182c04188d318d6) (w 0x8414688230d1a 0x2f24676400f801e 0x14ac0298b47042a 0x158c3bb8ada8047))) (q (q (w 0x126c4a684cf19da 0x3022022cb3b071a 0x1ef201bc90f006e 0x1ec41c6804514aa) (w 0x8c1a48b3b006e 0x178c2b68cec8047 0x20845528cb31796 0xebc56783af14aa)) (q (w 0x295467640238046 0x16c42da8b410a8e 0x17842f185bd0b82 0x17cc16e8c171366) (w 0x208401185f90cca 0xc0008021001e 0x2d3c53a400f8066 0x8617f8af90102)))))))) (q (q (q (q (q (q (q (w 0x25c2c580830c81 0xb417f8a8d0042 0x22ac41940218002 0x295443c87bd0702) (w 0x10fc23b4023868e 0xb600088330046 0x113c01683191401 0x400a80010046)) (q (w 0x86001800f0042 0x154c59d85130909 0x2c42748ced05ba 0x20842278bb9043a) (w 0x40078021002a 0x14fc13e8abe801f 0xf841b485930b32 0x1fec4a184990936))) (q (q (w 0x25443d485711ade 0x8c411a82330b06 0x78c2ba839901f6 0x1ea43fb814d1bc6) (w 0x8646b89a316c2 0x14bc51d83150955 0x11cc1db844d0d72 0x1e84190801f0892)) (q (w 0x8cc393849b06d2 0x43c08580c7046a 0x1a3448080fb0202 0x78c46985fd0732) (w 0x1204215882316c2 0x7e0418021051e 0x198442d81c712b9 0x13ec31a849b06d2)))) (q (q (q (w 0x42c06e8235071e 0x1b4448080fb021e 0x2d840f188d30bfa 0x12bc00f828d0b06) (w 0x84268828f0106 0x14ba00fc00f0006 0x8cc42a8767019a 0x1c9c2fe8239046a)) (q (w 0x240404181e311a6 0x7e00f845d16c2 0x208c34687ff0999 0x136c00e8a9c8043) (w 0x12bc596881f0f86 0x207426887ef0602 0x235c4d1858312a2 0x17bc266401d8002))) (q (q (w 0xc40a9801a805b 0x418084af089a 0x15c43f7881d09a2 0xc00e828d005a) (w 0x6ac19a85a48037 0xabc16f82e10a5e 0x2b943ac807d00ee 0x1fbc3d7881b058a)) (q (w 0x3c00f801b1042 0x55c5548a188037 0x208c346860b0042 0x113c2dd8124803b) (w 0xda43d0401f85fe 0x235422583211282 0x1a2c00f81b50246 0x1f3c07d81570c42))))) (q (q (q (q (w 0x7e04182ff0c82 0x10fc4c8852d0f7d 0x7c146801d067e 0x6c00780010106) (w 0x16ec083401d8006 0x400fc2ff089e 0x358410c89bc8043 0xcfc272807b10f2)) (q (w 0x6c01080010fde 0x3e007801d0006 0x3c41084790001 0x122007c01b003a) (w 0x148c40c814d16b2 0x6e00780030002 0x1dec2028aeb11d9 0x7607d81010932))) (q (q (w 0x2cb4378839510e1 0xabc2eb8605028e 0x7446681ed0556 0x13cc3dd85c70692) (w 0x211411c80390dfe 0x154c555401d8a7a 0x14a402984c71436 0xe437f801d0a26)) (q (w 0x189200ec8450472 0xb84087810b019a 0x233445882ab055e 0x7442481f50c7a) (w 0x5345ac82390ebe 0x6c42588450f76 0x3c3fa80030002 0x761c2884a8037)))) (q (q (q (w 0x1eec000801b000e 0x1e0078819108a 0x78c42487e901fd 0x254426887f5095e) (w 0xc00e88190b06 0x268c40c88450f76 0x1e007800711ae 0x8e40fa86f90c79)) (q (w 0x8c424844f16b2 0x1fd40a680151096 0x9200ec01f0037 0x211c00e828d142e) (w 0x1eec40c80070036 0xc2408001001e 0x1a52003c10d0007 0x1f0427e82a50a26))) (q (q (w 0x160c3688197033a 0xc8458b87a0801f 0x12e412587ce8037 0x191200ec2ff1426) (w 0x4fc0ab401f8b56 0x169430580a904f6 0x8641189ed140e 0x36c06a86130661)) (q (w 0x11040fd402381be 0x190c4678041040a 0x9606a80db02a6 0x95c14284890591) (w 0x17da018cb610c1a 0xc40d585310ab6 0x28ac2a2855706e6 0x268c3d287e114ba)))))) (q (q (q (q (q (w 0x1f8c0e281bf11ae 0x1c8c13889828067 0xf8466e86ae806f 0x1062c189510b32) (w 0x11611d8c4b1185 0xd1a023c3eb02f5 0x226a024c4d91ba6 0x12e2eb85d5162a)) (q (w 0x14ca026c07d0a65 0xa5c06c819901c2 0xbea029c1c3114a 0x2cb45b74055851e) (w 0xf6a032c6a900bf 0x1fe446788a5007a 0x1f046ba403d8f52 0xf412e82e100a6))) (q (q (w 0x8e457282a304fe 0x25445b086511202 0xd9c09480538b06 0x2bf450e806512c6) (w 0x171c29e828f09a2 0x19e4b5858312a2 0x15403384790251 0x13ac2ca406d92d6)) (q (w 0x3c314407b89e2 0x8441cf88710dda 0x144c12084c709de 0x17e437a828f0d2a) (w 0x2b94151827f0472 0x14f40368d7b054a 0x20ca007c05d12d6 0x1b62278b45139e)))) (q (q (q (w 0x2b9415182a10079 0x24043fb87fd0472 0x11b4025403d96c2 0x171c147805312c6) (w 0x35ec2c1895100f6 0x154033803d04ba 0xf64b5800f0a7a 0x1b401e8a41001d)) (q (w 0x23a2007c96b001e 0x23a201ec3ad143a 0x3a025c3ad009e 0x3c4b5833f0032) (w 0xa8417080d2801f 0x6657285830546 0xa9c3e8885910d6 0x97400784f30a7a))) (q (q (w 0x35d2027c68911be 0x2b3415182a10466 0x13cc29e81d30f0a 0x254403d85f90cca) (w 0x213c3e8825d0b06 0x13c00788df054e 0xb8c08289a080a7 0x74c3088785173a)) (q (w 0x17e433282a70f46 0x15c147805311be 0x13e344804f001e 0x274c17088a7028d) (w 0x1f442fc82d50dea 0xa84435823910b2 0xa9c400884f0546 0xd1c25784f30a7a))))) (q (q (q (q (w 0x14e147800f009e 0x3c02981750139 0x614427404f809e 0x59c26b804f054e) (w 0x20a45b7404f809e 0x14e007804f165a 0xe042f1812b15f5 0x316c6bd40578ac6)) (q (w 0x1bd41478b1f0a26 0x2ccc52940678bf2 0x154c03340818a56 0x20458f85291556) (w 0x3c027828f15fa 0x1d9c18e899a80cf 0x1bd415285e10eb2 0x17045e489f30bf2))) (q (q (w 0x15c0298067198e 0x174a040c04f00aa 0x9742ca80878b56 0x14ac2c189511166) (w 0x21a045c00f009e 0x97455585950a52 0x254404088b30aca 0x19c26c85830116)) (q (w 0x3c02a805700a6 0x158c02f4053809e 0x15c10a842480af 0x8e426340578bda) (w 0x20fc044804680cf 0xa3c58f851300ce 0x1422023c5f90dea 0x22ca040c52b0eee)))) (q (q (q (w 0x2042a9804704ba 0x3c02784250ac6 0x15c10a828f12c6 0x11e029804f001e) (w 0x15e59685a900bd 0x158c459825d08e1 0x13c2c1895100ae 0x262a02fc4d9001e)) (q (w 0x17c4b188b30092 0xa3c0298047001e 0x62023c58312a2 0x1eec422884b04ba) (w 0x13cc29e80470fea 0x368c027800f0b8e 0x1c7200cc00f009e 0x160c4a88595039e))) (q (q (w 0x6602e8018808f 0x85462285630849 0x266c2b189ce8093 0x47417940539792) (w 0x31144f28b0f00aa 0x176027801900a6 0xe0418f89cf1051 0x1744fe894d0b7e)) (q (w 0x176007804f0032 0x11a02fc053198d 0x15c2ea89630b56 0x6402484d9139e) (w 0x3c027805d051e 0x14ac23685d680af 0x13c00c804900be 0x11c4b1405f801e))))))) (q (q (q (q (q (q (w 0x16ac02e84d9008f 0x12402b85630bba 0x17c00c828f009e 0x16ac525804680af) (w 0x136402e805713fa 0x13c14780190092 0xa8c15080748033 0x31f418f404795ca)) (q (w 0x13a006c00d01da 0x3e00c800f1116 0x29ba00cc12110b9 0x126209862b04be) (w 0x1d1c71682070dbe 0x145428c85f30542 0x295c3fd87fd0386 0x1ea43fb87f91286))) (q (q (w 0x24042fc8665051e 0x160c4a886d116c2 0x3c3b2404f801e 0xbf46084057854a) (w 0x51a02ec25d0fb6 0x217407182391352 0xb7416f82e100ba 0x15c0fa87db03fe)) (q (w 0x1bd4147804f04ba 0x1a245b089010bf2 0x15e44b8aa4809f 0x218a02fc19903fd) (w 0x254412e807b008e 0x2d84480805f0b06 0x2bc00f85de808f 0x70401d855309ce)))) (q (q (q (w 0x38b446085ff028e 0x17e437a82390546 0x17c2c1895100f6 0x2a240fa8b611202) (w 0x1f6c17082df05ba 0x171c023812904ba 0x3c02784f312d6 0x7e34488b300aa)) (q (w 0x1c8c01b82871795 0xee00f828f006f 0xa9c4b082390775 0x2b540078b611202) (w 0x1b8c2ad8c26808f 0xa440dc89ed0e6e 0x51c0d586cb0382 0xb84302823f1c5a))) (q (q (w 0x21644278dbb0542 0xa9c5728bd90546 0x1bd4480805f0472 0x3c14785f916c2) (w 0x11c27988b3003e 0x11e344828f15c2 0xb7439d82a105a1 0x15142a9839b0eb6)) (q (w 0x11e44318de11936 0x235c48089a300be 0x136400f88b316c2 0x3c023804f8076) (w 0xb4414888f880ab 0xb746c4819b04aa 0x326c2a9839b0eb6 0x235c357860d1346))))) (q (q (q (q (w 0x1543c481f516c2 0x3c023803b09b2 0x4ea00fc8b3003e 0x25aa01dc0f307c2) (w 0x7a023c00f009e 0x1ca00fc0471482 0x154c3ed8c9b04a6 0x11e2f085dd05ba)) (q (w 0x2292027caf70a41 0x282202ac1ef0466 0x50c039c52303be 0x1743b240758a46) (w 0x1d8c1528b611202 0xdc459800f054a 0x25ac007828f09ca 0x7c007828f00ea))) (q (q (w 0x1aec474400f92d6 0x17661b874a803f 0x17e416a86f500dd 0x45e840758fc6) (w 0x21e61d82f90103 0x1b9a044c00f08e9 0x2d84572890105be 0x214425408b8472)) (q (w 0x3c42287bb1092 0xa340b98754811b 0xb140358b9300ca 0x1ff43c687f50fe6) (w 0x2bf404387a90fee 0x21c4033408f89a2 0x139c2ff86eb0a32 0xb7c170807d00ee)))) (q (q (q (w 0x2b9416280a513a6 0x20ec41f87b90472 0x17c2fc86f518ea 0x1b2204bcb611202) (w 0x29416f82e1057a 0x1a1411c8ae519ae 0x27e3cf879b0f2a 0x27c63a8097106d)) (q (w 0x245c380836906ce 0xa345be88d716d2 0xbec0148a1d00ca 0x134457e853d010e) (w 0x11e4043408f811e 0x27e2a38b5e812f 0x180c00584e9006a 0xbec04780291066))) (q (q (w 0xdf44784035810e 0x54c065408f866e 0x1fcc162830d00fa 0x1fdc3fe878d0fea) (w 0x1d72050c3ad0f52 0xabc1b4874d18ea 0xae42a98d750a9e 0x17c045814703d6)) (q (w 0x1c0437a890106ce 0x2d8416f82e1122e 0x2b9411c88d70bf2 0x13cc29e85c7001e) (w 0xa4047828d0c06 0x3802051c08705f6 0x20fc420876701a2 0xa3405080a30f3e)))))) (q (q (q (q (q (w 0xbec0148603011e 0xd4279853d010e 0xcdc0d188868143 0x343de837d0716) (w 0xfdc52a8b2f10f2 0xa401a80a1068e 0x2b92006c08705f6 0x2874622403585c6)) (q (w 0x2862688087001a 0x284043806d0019 0x21c20181828143 0x294c66c829e8167) (w 0xe2c4a68dd10392 0x28c0b486c704ea 0xa430180530166 0x3404380a105f6))) (q (q (w 0xbec014860280a7 0x14c04e40a3810e 0x3600680a10146 0x360068a411242) (w 0x14dc131870d082d 0x9fc029c07d00ee 0x235c57282c50e02 0x1fdc4a187ab014a)) (q (w 0x342e3800f0f52 0xbec04380290b16 0xd843bb409d8972 0xf0c1e2837b063e) (w 0x162c11c85fd00d6 0x16bc17d84b90052 0x27604e8087001a 0xb743c689a9149d)))) (q (q (q (w 0x235c572809d1346 0x21c014858b001a 0x166204ec4b905f6 0x14c2cb83f10152) (w 0x2b94162870104fe 0x1e344a187f311ae 0x3c3d487f70ffa 0x28600680870b8e)) (q (w 0x20f428583530661 0xaf43e684ff0482 0x6ac47c851903ea 0x19ec2c186d10a62) (w 0x1dc03e853709f6 0x28e2fc86f50416 0x27b42d280c90ec9 0x18a059c2610216))) (q (q (w 0x17f413f82e10146 0xeb4007823915ca 0xb1a051cb611202 0x6447081d9007e) (w 0x28c42a8de110c6 0x2394480805f0166 0x21c2e388d716c2 0x28e04e80a1001a)) (q (w 0xdcc3028d290a61 0x9fc17081bf0e02 0x1cec47c88d70d5e 0x1e543ce823903ea) (w 0x1e643cf879b1276 0x171c05080a30f0e 0x28e04e800d010e 0x23e416f82e10085))))) (q (q (q (q (w 0x8e457281f50042 0x1eac35a81950cfa 0x12e449b858b0e32 0x13940438029001e) (w 0x21c23c87fc8087 0x3784470859c8167 0x1394391825308f2 0xbec04380430166)) (q (w 0x1e7a021c0a3001a 0x21c051804308f2 0x169c0a9830c8087 0x276c14680570fe6) (w 0x1fd4162806b00ee 0x13cc1d687f70ffa 0x2cbc5b0890100be 0x15a051c087075e))) (q (q (w 0x8e42fe806b13b6 0x2cbc01484b90b16 0x5c205ac087075e 0x3c11c820b095a) (w 0x2de2fc86f509e6 0x2dc42a84ad107d 0x13cc051808d016a 0x2365b0890100be)) (q (w 0x8447084b90b15 0x234059809710c6 0x3c5b0890100be 0x3402180870052) (w 0x2ffc419402185f6 0x9b420480f2811b 0x6940d183228147 0x113c01484b90146)))) (q (q (q (w 0x143c10e87ac8147 0x2ce2278bb901e6 0x1e643cf80850f39 0x13cc010878d0f0e) (w 0x86006800f0086 0x345798a7d0efd 0x76401f40438042 0x2d8448081f509b6)) (q (w 0xd9c02f80630086 0x240417182df05c2 0x2d8457287010c16 0x292c05088d71046) (w 0x21c2e3800f013a 0xfe11c8021001a 0x1ac18f8a830785 0x82c02f887b058a))) (q (q (w 0x2b9437a890105ba 0xfc41a85f916c2 0xfe01080870472 0x34b43a28a7d02c9) (w 0x218c36384b9107e 0xbec01487fd02d2 0xfc010800d010e 0x139452485cc807f)) (q (w 0xdc2021c44f0af2 0x2cc009808d017e 0x4e05180430806 0x3417d8087007e) (w 0x13cc04e403f8042 0x1e643c3800f0116 0x343ce81f50f3e 0x1662021c03f0f1a))))))))) (q (q (q (q (q (q (q (q (w 0xfac380853104c2 0x23e42ab83730062 0x28ac44c828d11ae 0x21c3cd8a4b1276) (w 0x1e7c11c87990042 0x1e34006879d03ea 0xc601f80430f2a 0x1e643c384f30115)) (q (w 0x7d43cf800f0062 0xfc3c6800d0f3a 0xbec04380210026 0x2904490800d801a) (w 0x134401e800d801a 0x342c13b4013810e 0x11345e98b2d051a 0x317c2e085e48043))) (q (q (w 0x1a46b088bf0ad2 0x1cd45e6802114d2 0x4c3d487f70782 0x21c0068011089a) (w 0x34413b4021875a 0x2f4c596828d0eca 0x22643b14031889a 0x2d7c13b836901a2)) (q (w 0x11345e98b2d051a 0xeb4043800d0022 0x44009803103ea 0x841d68087001a) (w 0x445e980688043 0xc61d68087001a 0x7a010c0210026 0x36a4664401f875a)))) (q (q (q (w 0x7c1d789e714aa 0xf61c485231676 0x3417d80870042 0x21c025800c8043) (w 0x13943498990807f 0x440518bc7007e 0x3404382fb075a 0x3400a8021007f)) (q (w 0xfa010c021010e 0x101444b40138026 0x12e434284951556 0xda4018805b0052) (w 0x24ec51586af0aa6 0x1e6c043800d05f6 0x1e34009879d03ea 0x52009c03f0042))) (q (q (w 0xbec0438013007a 0x2eb41804013801a 0x179a00ac03d075a 0x135c5258a97069e) (w 0x4c00a83ad0022 0x21c17d8029001a 0x3404382fb007a 0xaa010c03f002b)) (q (w 0x7245dc8093187a 0x99c26b8099144e 0x16e44e783a50786 0x36a40138a751412) (w 0xa400a80210712 0x34009808705f6 0x345208921001b 0x3c52c87d4801b))))) (q (q (q (q (w 0x1b22009c00d029a 0xda466b82bd022a 0x194146826b16d2 0x287435882df05c2) (w 0x1f7411c88230e76 0x3c3f087e70fc6 0x2bf40068013010e 0x5600682f909a2)) (q (w 0xcc1b489710fb9 0x1de447c86af0ee2 0x297467d87e50472 0x86006800f0fce) (w 0x5401082f90019 0x25c16740138026 0x4e009800d001e 0xb746888daf0bad))) (q (q (w 0x1640458ae503d6 0x1e943ea808709e6 0x222c00787e70fc2 0x3417c8013010e) (w 0x1f9c67d808a802b 0x3c3ea87a50fc2 0xbe400a801309e6 0x12c0434013801a)) (q (w 0xdc6a784e4802b 0xeb41808059089e 0x4c00a800f010e 0x1dc2009c00d05f2) (w 0x1f543f38281006a 0x3423a8012802b 0x1c3c5400d801e 0xd02009c00d001e)))) (q (q (q (w 0x1e5c3c883d10472 0x4c00680030f3e 0x8e412882408007 0x2e2c0d887eb00b2) (w 0xbe400787e7001a 0xc00781610006 0x2e2c0d887ea8027 0xc17c800d001e)) (q (w 0x3c01787d88043 0xbe40108013001a 0xc00782cf0006 0xe007800302c2) (w 0x4e001800f0029 0x1e8c3cd81590f3d 0x286c62240018002 0x11743c640158006))) (q (q (w 0x540224021801a 0x26d462580210bfa 0x23d4268800314fa 0x5600680010b36) (w 0x305c17183850ed9 0x9e11c8ae50416 0x540b2805f0042 0x342cd894911ea)) (q (w 0x29f422b88fc802b 0x9c0b240298006 0x23d402f80210052 0x34000859b1292) (w 0x312c2fe4001802a 0x56010800d136a 0x5940f18c1715c9 0xc00a8a7d0fe2)))))) (q (q (q (q (q (w 0x6000800d0042 0x86c04d84f71235 0x1db453e8c4b0e5e 0x1e7c11c8ae505c6) (w 0x84000879b0f22 0x166c4a488f50d16 0x4c17c800d0006 0x312c53e874a8003)) (q (w 0x3415781d5045a 0x5611c859b11ea 0x154c00a8d750eb5 0xb840fa82b9028e) (w 0x22c16e82df05c6 0x8402f8ae50416 0x13cc001800f0472 0x23d44a485c70002))) (q (q (w 0x21c2c189510b36 0x307a000c01305f2 0x1e7c5ad816514fa 0x417c800d16c2) (w 0x172000c0030026 0x2001cc6b0106 0x290400040139242 0x40a082f90026)) (q (w 0x340034001801e 0x4e0408a4b000f 0x346fa84670059 0x17f200ac8230c16) (w 0x20c0018c6b022e 0x157c00a88230c16 0x1c00688230c16 0x2afa001c013051a)))) (q (q (q (w 0x1e41b687db04f2 0x293c0fa825b0a8a 0x12bc101879d1276 0x171c0008571127a) (w 0x1e443cc87870f1a 0x1b4c46b89a30f36 0x204268800d0b36 0x87449e40078006)) (q (w 0xc00380810002 0x46d4893c800f 0x3c40018081000e 0x1e15682d08007) (w 0x15141cd82d10e75 0x1f9467d8c9b00f2 0xabc15584af14ba 0x13442cd89970ea6))) (q (q (w 0x1f5404485c70ae2 0x21c00187e10f4a 0x21c59c800f0002 0xbe400780590002) (w 0xcfc043400d8006 0x11a000c001001a 0x1f942cd8997089e 0x1f5400680870002)) (q (w 0x600182f9001e 0xdac0004003856e 0x3e0978000801b 0x2009c2db0001) (w 0xbd4000401585da 0x9e17b80008043 0x2014c2d90001 0xb34000402b8596))))) (q (q (q (q (w 0xc659e8000805b 0x2bb2019c9930001 0xc69740358006 0xf61748000806f) (w 0x201fc26f0001 0x7f4000404399aa 0x61398000808b 0x14a012c0030049)) (q (w 0x1ed402140038006 0x29742cc4015802a 0x10e06a80a90156 0x1692023cce910c1) (w 0x208c3058157002e 0x344c1538074802f 0x8e4716805f0416 0x166c47a85f90dea))) (q (q (w 0x2b8429e81eb0097 0x85c3b740538d12 0x14e029802d0bc6 0x2b82012c02502ad) (w 0x1332025c53d0096 0x89c0264025804a 0x1ec11c82c504fe 0x1eb405281d115c2)) (q (w 0x4c000821504a6 0x12c0cc82d505ba 0x166c1b1870111ea 0x4e02984d111ae) (w 0x154c0d581dd00cd 0x11043b785e30406 0x403e8077014a 0xb7413f820b058a)))) (q (q (q (w 0x1bd416a823900be 0x2b842cd88f50bf2 0x1a24029801306c6 0x8e445287628027) (w 0x405285328097 0x14e0f58227009b 0xb7415282a30096 0x15d403e8ae504fe)) (q (w 0x166c47a805f16c2 0x17e437a82390416 0x13dc59480028097 0x17e437a806709ea) (w 0x166c47a8e2d0472 0x14c406b815480b7 0x38b402d82110356 0x2b9413f859b11ea))) (q (q (w 0x82c5b0857500ee 0x14c2fc86f50472 0x1f745fb896303a2 0x287451f821500ca) (w 0x1f402587e30fb2 0x171c26883070aea 0x1a943058b610026 0x17c46b87011046)) (q (w 0x9fc16e859b11ea 0x1bd411c820b15ca 0x18e401b40538bf2 0x22941518037840e) (w 0x14c3cd878b0386 0x166c47a805f0a7a 0x8e41058ae504fe 0x102029c5f90dea))))))) (q (q (q (q (q (q (w 0x16943ee81eb015a 0x29402185970002 0x12c52e87e50006 0x2d8400985c70aea) (w 0x23d402f88d70e02 0x2b9413f82dd0b36 0x17e437a82390416 0x1b7c026400380a6)) (q (w 0x229446782a303d6 0x1e6c3c5879d0386 0x9fc10580530006 0x2b9411c805f05ba) (w 0x17e42cd86f511ea 0x2fd4299873a8007 0x37c0aa85970542 0x1946e8896303a2))) (q (q (w 0x287451f8215107e 0x23d40128b5b00fa 0x1344411859b0c16 0x1e7c42a87c90026) (w 0xc4d2885d0fce 0x15421840418a7a 0x166c38088f50da6 0x10400c886311ae)) (q (w 0x1f2442a87e710ba 0x3c400985c70006 0x157401685e28007 0x4e00184d112fe) (w 0x1eba016c2a71a25 0x13b41b48259078e 0x127420e86af0642 0x1ac041896109b6)))) (q (q (q (w 0x13b420940418c86 0x10c06d8235083a 0x182c26688cf004a 0x160c15089511046) (w 0x11c21840258332 0x1cec153820710b2 0x1040cc80250446 0x25442cd86d30ae2)) (q (w 0xa9c43040418b06 0x1cea016c02d0082 0xe6c2f182dd000e 0x1e51586af0aa6) (w 0xe611382210071 0x1f8401c8a0b09f9 0x166c3698a5d16c2 0x34ec3ec40478fc6))) (q (q (w 0xc8402383070aea 0x1f9400380390a02 0x1f843f18a5d0fd6 0x1b4c5b0802d0f4a) (w 0x4c1b180078b36 0x369418340138006 0x53c109893d11d2 0x1d0c5e68ce6805b)) (q (w 0x28ac2a985848073 0x229403882310072 0x13b421840478c86 0xe426d8cb700aa) (w 0x11c0cc802500e2 0x23d42e385710386 0x160c4a8859b0da6 0x17ac5e68740804b))))) (q (q (q (q (w 0x943e088511a1a 0x14ea012cb610daa 0x1abc0e2839b09ce 0x166c47a822f1456) (w 0x35ac196848a8073 0x8cc01c8221093a 0xc1c05386e3046a 0xc040f188d30106)) (q (w 0x1f8c02c8a5d0fca 0x171c2b880250f4a 0x336a012c59b0da6 0x171c01680250daa) (w 0xe00184d10026 0x190c0ed81ef009d 0x1a240014013919e 0x17c42c85328007))) (q (q (w 0xc0188c3a805b 0xa8c01b8e2c8007 0x131a01bc23915ca 0x17042a985d90a26) (w 0x1e9403787eb190e 0xd5c01140398fc2 0xc846d086ae808f 0x1b4c09c8a51044e)) (q (w 0x1802025c06b0b36 0xa44bf404d81aa 0xa54299402989a2 0x8e4027c2a30542) (w 0x1f04428885d0be6 0x124c5f281a080a7 0x25dc50e8065001e 0xa8c016400f89a2)))) (q (q (q (w 0xb5415082a70472 0x14c0e1800f15c2 0x23d42fc8665002e 0x37c4b180d50b36) (w 0x182c0ab806b0b4a 0xc07d80291046 0x78c2d280cf0eb2 0x336a016c00301f6)) (q (w 0xdc3cf814f054e 0x14f42cd88f50542 0x1e6c0e187990f0e 0xad2016c4d1005a) (w 0x35c06884410caa 0x2fdc00781d112c6 0x9fc03780390fd6 0x1ac03b823915ca))) (q (q (w 0x182c37a8157042a 0x17e42d280170fb2 0x3ec26881e31046 0x1e2c3f087a50a7a) (w 0xa43f387e300b2 0x8a007c02d0006 0x5e65b849d0a2e 0x6432f804709f9)) (q (w 0x70c2cd86d30f92 0x8e12c849c8033 0x70c02080310049 0x5e0e18016804b) (w 0x5c42982a1006d 0x70c012801900be 0x55c06780770ec6 0x240407d85a503c6)))))) (q (q (q (q (q (w 0x160c3688b611146 0xa9c0ee8048802f 0x1b4465b89510dbe 0xa8401181ef0b06) (w 0xa9c00940198386 0xa8400c822d0472 0x32dc1ab8b611202 0x70c24e85830da2)) (q (w 0x1e1c3cc879d1276 0x3c00180170f36 0x9fc02584168027 0x160c4a88ae5006a) (w 0x1f9c0088006802f 0x1f8c02c8a5d002e 0x19340f187d90fca 0x169402185370e1a))) (q (q (w 0x3ec0ab858312a2 0x3c5b088a30006 0xe009878b0f4a 0x2084436804f15c9) (w 0x3544b189db1036 0x1f403585a50e36 0x240402f88a30106 0x82c299400796c2)) (q (w 0x1bd457282a30472 0x9e45b089010bf2 0x194403e804d052e 0x3e5b0890100be) (w 0xf1c1ba83210cc5 0x1abc2a083690736 0x192a009c8d71346 0x10f434180130542)))) (q (q (q (w 0x20c03e807700d6 0x4e0de822702a6 0x191420d83550e0d 0x2b40578b29086a) (w 0x159c2ab85550026 0x3c11282270416 0x208c35285f90dea 0x54c5b0890100be)) (q (w 0xc3453e884a801f 0x15c41f80139ab2 0x3c4158ae1165e 0xebc27989db12c6) (w 0x240402f808300d6 0xc003815316c2 0x1b6c0d381aa801f 0x400a8774802f))) (q (q (w 0x55405280fd102e 0xb745e580170a6e 0xa9c57282a30542 0x20c40d88211b92) (w 0x17c45185f90dea 0x54c07d8b611202 0x20f428680168003 0xa8c59780570542)) (q (w 0x214c5ec82a715ca 0x44ed800f10c6 0xc279805f000e 0x1bd403e806b075e) (w 0x65b089010bf2 0x1e1d7807312d5 0x2d84451871b0615 0xc0038000801f))))) (q (q (q (q (w 0xa8442a8bf48003 0x8b40fb84410472 0x133406d80d5045e 0xa545b089010e4e) (w 0x214c1624007899a 0x2404393800710c6 0xa54116400796c2 0x1a6420583f2802b)) (q (w 0xc4c18a881b0dd6 0x1524002864b09e2 0x8bc15081f70826 0x541198235052a) (w 0x160c4a880070ae2 0x36c06a88d71346 0x37c5b089010e4e 0x258c3b282eb099a))) (q (q (w 0xebc26680cf01be 0x664880030002 0xc8400d8be70f41 0x31c02c8bfb0892) (w 0x5f43ec4005899a 0x1a340ab80fb000a 0xc41184cd0c16 0x43f2878b00b2)) (q (w 0xf8401987a6800b 0xc8441384330972 0x34f426983c51206 0x27ac03583af00e6) (w 0x258c41186a50f16 0xc0028bd7060a 0x178a003c00100b2 0x16fc5fb831f0ada)))) (q (q (q (w 0x2cbc52985d51796 0x1f9c57282dd1876 0x1640028bd7000e 0x600183af0002) (w 0x3722002c1310c05 0x21646ba400791a6 0xa8414989510fa2 0x160c1198235054e)) (q (w 0x13cc6e4853d060e 0x46488003000e 0xc000855d14ea 0x33c1ae8014800f) (w 0x32445b084cd1202 0xecc4b14007800e 0x1c0418988802b 0x369c62840079922))) (q (q (w 0x19cc29b83ef1652 0x1bd402f820b002e 0xa8c15086a51202 0x2b944118b610bf2) (w 0x3a00bc07d0472 0x37c1d684f30026 0x5c415883f0f92 0x7c00a806b000a)) (q (w 0x13cc2e3808f12c6 0xeb464880030002 0xb12002c96b000e 0x178a003c7e10f4a) (w 0x15740398b43007a 0x45eb80070fce 0xc002878b00b2 0x2e4c4db8b6e800f)))))))) (q (q (w 0x443f382c500d6 0x1e2c02c8007075a 0x400287e10f4a 0x60108c3b0006) (w 0x9c00089211482 0x1dc408187dc8003 0x2632001c28101d2 0x404a8045005e)) (q (w 0x1b32002c6cd1876 0x14003c21f11a6 0x234a002cc931242 0x1b3400080030122) (w 0x140288007000a 0xe01380211926 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,206),(4,41210956499567602241238179512975442034),(5,136904970002546),(6,98415552807026),(14,8523418199580179292274),(16,183),(19,159),(21,1548467),(29,9187280252119097729046),(31,124259243548786),(34,1966192),(48,1017933926738837618),(54,136904970084466),(63,614091105900292572029304561778),(74,136905372655730),(79,71637525817834145519943887),(88,16711647346),(120,1294369),(121,136903291977842),(141,136904970092658),(271,117659959279639),(373,1040455773166624950),(383,120410953375858),(386,127008090284239),(452,1121528813870309583),(572,136896848994336),(604,14698537099),(626,15705358563),(720,8302021240799134081227),(941,136905036890226),(991,16712007794),(1049,16711876722),(1093,136904970133618),(1144,127008023109834),(1158,8634116677871190270156),(1201,14362787926),(1209,113812742324363),(1346,132506654974096),(1370,118211594018951),(1374,136354476007629),(1565,2031798),(1633,72846414748459278966317232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x2a002c00100d9 0xac05840078002 0x840038c3a8017 0x11dc1b287be800f) (w 0x1d6a007c0010842 0x3c079802b013e 0x4445811b1066 0x8461d80070006)) (q (w 0x1c0028c3a800f 0x11e402240058042 0x1e0108c3b0002 0x4010801d05d5) (w 0xe240028abd121a 0x3e0018007060a 0xe4c54280991985 0xf1400784d70b42))) (q (q (w 0xc141a188f112e6 0x3e0038003000a 0x32008c0010129 0xbfc0308009156a) (w 0xfc008807f0972 0x4003800f09ca 0xea001c0050006 0x258c419844d0016)) (q (w 0x40108003043e 0x9c07880211876 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h76 h95 h96 h97 h104 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1070 u87 87),Z2100,Z3325⟩,⟨(R u23 Z319 23),(R u28 (R u18 Z1302 18) 28),Z2276,Z3661⟩,⟨Z621,(R u32 Z1621 32),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u32 Z794 32),Z1886,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z1130 23),(R u98 Z2145 98),Z3464⟩,⟨(R Z404 u104 104),(R u32 (R u28 Z1395 28) 32),Z2330,Z3719⟩,⟨Z651,Z1746,Z2673,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),Z2958,Z3978⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1199 32),Z2211,Z3539⟩,⟨Z455,(R Z1468 u31 31),Z2435,Z3762⟩,⟨Z695,Z1782,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u23 Z934 23),(R (R Z2006 u104 104) u111 111),(R u126 Z3004 126),Z4005⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,Z1254,Z2240,Z3602⟩,⟨Z532,(R u32 Z1502 32),Z2513,Z3803⟩,⟨(R u95 Z764 95),(R u98 Z1828 98),Z2783,(R Z3932 u76 76)⟩,⟨(R u82 Z1000 82),Z2064,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),Z2109,Z3335⟩,⟨Z331,(R u82 Z1323 82),Z2294,Z3680⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3842⟩,⟨Z805,Z1893,(R (R Z2911 u104 104) u128 128),Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2158 98),Z3489⟩,⟨(R u1 Z420 1),(R u28 Z1404 28),Z2344,Z3733⟩,⟨Z657,Z1763,Z2681,Z3885⟩,⟨(R u18 Z894 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),Z2453,Z3773⟩,⟨(R Z722 u110 110),Z1792,Z2736,Z3916⟩,⟨Z952,Z2013,Z3085,Z4009⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4162,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1268,Z2252,Z3618⟩,⟨Z556,(R u126 Z1533 126),(R (R Z2539 u97 97) u114 114),Z3809⟩,⟨Z778,Z1852,(R u126 Z2793 126),(R Z3937 u76 76)⟩,⟨(R Z1021 u92 92),Z2074,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),Z2117,Z3399⟩,⟨Z344,(R u28 Z1343 28),(R Z2302 u61 61),Z3689⟩,⟨Z633,(R u34 Z1720 34),(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R (R Z824 u76 76) u96 96),(R Z1901 u97 97),Z2932,Z3969⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2185,Z3496⟩,⟨(R u1 Z426 1),(R u32 (R u28 Z1412 28) 32),(R u63 Z2390 63),Z3739⟩,⟨Z664,Z1768,Z2692,Z3899⟩,⟨(R u82 Z903 82),Z1962,(R Z2990 u62 62),Z3994⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4141,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1233 u87 87) u96 96),Z2226,Z3579⟩,⟨Z519,Z1478,Z2460,Z3787⟩,⟨Z729,Z1799,(R (R Z2752 u119 119) u125 125),(R Z3921 u76 76)⟩,⟨Z970,Z2019,(R (R Z3118 u123 123) u128 128),Z4013⟩⟩,⟨⟨(R u23 Z308 23),Z1282,Z2261,Z3633⟩,⟨(R Z560 u76 76),(R u126 Z1546 126),(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u32 Z783 32),Z1867,Z2859,Z3944⟩,⟨Z1032,Z2083,(R u63 Z3272 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4105,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3452⟩,⟨Z387,(R u95 Z1378 95),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3703⟩,⟨Z645,(R u98 Z1735 98),Z2654,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨Z194,Z4125,Z194,Z194⟩,(R u32 (R u23 Z1191 23) 32),(R Z2196 u59 59),Z3517⟩,⟨(R u65 Z447 65),Z1452,(R u63 Z2398 63),Z3749⟩,⟨Z670,Z1778,(R Z2697 u114 114),Z3906⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1983 u55 55),Z2995,Z3998⟩⟩,⟨⟨⟨Z249,Z4149,Z249,Z249⟩,Z1245,Z2231,Z3591⟩,⟨Z528,(R u95 Z1487 95),Z2488,Z3794⟩,⟨(R Z749 u31 31),(R u34 Z1810 34),(R Z2778 u62 62),(R Z3928 u76 76)⟩,⟨(R u28 (R u18 Z981 18) 28),Z2028,(R (R Z3123 u92 92) u128 128),Z4038⟩⟩,⟨⟨Z315,(R u28 (R u18 Z1290 18) 28),(R Z2272 u76 76),Z3642⟩,⟨(R u28 Z585 28),(R u127 (R u95 Z1598 95) 127),Z2610,Z3829⟩,⟨(R u32 Z787 32),Z1877,(R Z2880 u55 55),Z3951⟩,⟨Z1043,Z2091,Z3318,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4079,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,Z2102,Z3327⟩,⟨(R u23 Z320 23),(R u28 (R u18 Z1303 18) 28),Z2281,Z3665⟩,⟨Z622,(R u32 (R u28 Z1623 28) 32),Z2623,Z3837⟩,⟨Z795,Z1887,(R (R Z2907 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1132 23),(R u98 Z2151 98),Z3465⟩,⟨(R Z405 u104 104),(R u32 (R u28 Z1399 28) 32),Z2331,Z3721⟩,⟨Z653,Z1751,Z2678,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1200 32),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),Z2446,Z3763⟩,⟨Z700,Z1789,(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R u23 Z935 23),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u126 Z3010 126),Z4006⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,Z1256,Z2241,Z3613⟩,⟨Z536,(R u32 Z1503 32),Z2525,Z3805⟩,⟨(R u95 Z767 95),(R u98 Z1829 98),(R u126 Z2787 126),(R Z3934 u76 76)⟩,⟨(R u82 Z1008 82),Z2065,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R Z2112 u97 97),Z3337⟩,⟨Z333,(R u82 Z1331 82),(R Z2297 u61 61),Z3684⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨Z807,Z1894,Z2912,Z3964⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2170,Z3491⟩,⟨(R u1 Z421 1),(R u32 (R u28 Z1406 28) 32),(R Z2354 u62 62),Z3735⟩,⟨Z659,Z1764,Z2682,Z3886⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1955 u104 104) u110 110),Z2965,Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨Z516,(R u95 Z1474 95),Z2456,Z3774⟩,⟨(R Z723 u110 110),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨Z963,Z2014,(R u28 Z3091 28),Z4010⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,Z1274,Z2254,Z3619⟩,⟨Z557,(R u126 Z1535 126),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u32 Z780 32),Z1854,(R u126 Z2794 126),(R Z3938 u76 76)⟩,⟨Z1023,Z2076,(R u63 Z3269 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4099,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z3424⟩,⟨(R Z347 u87 87),(R u28 Z1344 28),Z2320,Z3690⟩,⟨Z634,(R u34 Z1724 34),Z2647,Z3858⟩,⟨(R (R Z826 u76 76) u96 96),(R Z1903 u97 97),(R (R Z2933 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,(R u32 (R u23 Z1184 23) 32),(R Z2191 u59 59),Z3498⟩,⟨(R u65 Z437 65),(R u32 (R u28 Z1413 28) 32),(R u63 Z2392 63),Z3742⟩,⟨Z665,Z1769,Z2693,Z3901⟩,⟨(R u82 Z906 82),Z1965,(R Z2991 u62 62),Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4143,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2228,Z3582⟩,⟨Z522,Z1479,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3789⟩,⟨Z735,(R u34 Z1800 34),Z2753,(R Z3923 u76 76)⟩,⟨(R u18 Z971 18),Z2020,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4014⟩⟩,⟨⟨Z309,Z1285,Z2266,Z3635⟩,⟨(R Z562 u76 76),(R Z1547 u96 96),Z2594,Z3823⟩,⟨Z784,Z1872,Z2871,Z3945⟩,⟨(R u23 Z1037 23),Z2086,(R u63 (R u32 Z3273 32) 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4106,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3460⟩,⟨(R Z401 u104 104),(R u95 Z1379 95),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3706⟩,⟨Z646,(R u98 Z1736 98),Z2655,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z2946,Z3975⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1192 23),Z2198,Z3524⟩,⟨(R u65 Z449 65),Z1453,(R u63 Z2399 63),Z3756⟩,⟨Z671,Z1779,(R Z2699 u114 114),Z3907⟩,⟨Z917,(R Z1984 u55 55),(R u126 Z2997 126),Z3999⟩⟩,⟨⟨⟨Z261,Z4153,Z261,Z261⟩,Z1247,Z2233,Z3594⟩,⟨Z529,(R Z1498 u125 125),Z2499,Z3799⟩,⟨Z752,(R u34 Z1811 34),(R Z2779 u62 62),(R Z3929 u76 76)⟩,⟨(R u18 Z983 18),Z2029,(R u126 Z3221 126),Z4039⟩⟩,⟨⟨(R u23 Z316 23),(R u18 Z1293 18),(R Z2273 u76 76),Z3644⟩,⟨Z618,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u32 Z789 32),Z1880,(R Z2881 u55 55),Z3952⟩,⟨Z1048,Z2093,Z3319,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4081,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),Z2103,Z3328⟩,⟨Z328,(R u18 Z1306 18),Z2283,Z3668⟩,⟨Z624,(R u32 (R Z1630 u31 31) 32),Z2624,Z3839⟩,⟨(R u32 Z796 32),Z1888,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1135 23),(R u98 Z2152 98),Z3467⟩,⟨Z406,(R u32 (R u28 Z1400 28) 32),Z2333,Z3722⟩,⟨Z654,Z1752,Z2679,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1202 32),(R Z2218 u111 111),Z3542⟩,⟨(R (R Z511 u66 66) u76 76),(R (R Z1470 u31 31) u61 61),Z2448,Z3764⟩,⟨(R Z719 u110 110),Z1790,(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨(R u23 Z936 23),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3015 u114 114),Z4007⟩⟩,⟨⟨⟨Z289,Z4159,Z289,Z289⟩,Z1259,Z2242,Z3614⟩,⟨Z551,(R u32 Z1514 32),(R (R Z2537 u97 97) u114 114),Z3806⟩,⟨(R Z772 u111 111),(R u98 Z1839 98),(R u126 Z2788 126),(R Z3935 u76 76)⟩,⟨(R u82 Z1009 82),Z2067,(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1088 18),(R Z2114 u97 97),Z3339⟩,⟨Z335,(R u82 Z1332 82),(R Z2299 u61 61),Z3686⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z3848⟩,⟨Z812,Z1898,Z2920,Z3965⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2174,Z3493⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1407 28) 32),(R u63 Z2385 63),Z3737⟩,⟨Z660,Z1765,Z2690,(R Z3895 u76 76)⟩,⟨(R u82 Z901 82),Z1958,Z2968,Z3991⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1230 u87 87) u96 96),Z2223,Z3560⟩,⟨Z517,(R u95 Z1475 95),Z2458,Z3784⟩,⟨Z724,(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨(R Z964 u87 87),Z2016,(R Z3092 u59 59),Z4011⟩⟩,⟨⟨⟨Z302,Z4165,Z302,Z302⟩,Z1277,Z2255,Z3620⟩,⟨Z558,(R u126 Z1536 126),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z781,Z1855,(R u126 Z2799 126),Z3940⟩,⟨(R u23 Z1025 23),Z2077,(R u63 Z3270 63),Z4051⟩⟩⟩,⟨⟨⟨⟨Z88,Z4103,Z88,Z88⟩,(R u82 Z1107 82),(R u34 Z2122 34),Z3427⟩,⟨Z363,(R u28 Z1349 28),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3691⟩,⟨Z637,(R u34 Z1726 34),Z2652,Z3860⟩,⟨Z830,Z1905,(R (R Z2934 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4122,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2193 u59 59),Z3500⟩,⟨(R u65 Z443 65),(R u28 Z1418 28),(R u63 Z2394 63),Z3743⟩,⟨Z667,Z1770,(R Z2694 u114 114),Z3902⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),(R u126 Z2992 126),Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,Z2229,Z3586⟩,⟨Z524,(R u95 Z1484 95),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3791⟩,⟨(R Z747 u31 31),(R u34 Z1801 34),Z2756,(R Z3924 u76 76)⟩,⟨(R u28 (R u18 Z972 18) 28),Z2021,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4034⟩⟩,⟨⟨(R u23 Z310 23),Z1286,Z2270,Z3639⟩,⟨(R u28 Z568 28),(R u127 (R u95 Z1592 95) 127),Z2598,Z3826⟩,⟨(R u32 Z785 32),Z1874,Z2872,Z3949⟩,⟨(R u23 Z1038 23),Z2088,(R u63 (R u32 Z3274 32) 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3462⟩,⟨(R Z402 u104 104),(R u95 Z1384 95),(R (R Z2327 u110 110) u125 125),Z3716⟩,⟨Z648,(R u98 Z1739 98),Z2670,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z2947,Z3976⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1196 32),Z2200,Z3536⟩,⟨(R u65 Z450 65),Z1455,(R u63 Z2401 63),Z3758⟩,⟨Z692,Z1780,Z2700,Z3908⟩,⟨(R u23 Z922 23),Z1997,(R u126 Z2998 126),Z4000⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,Z1248,Z2235,Z3595⟩,⟨Z530,Z1500,Z2511,Z3800⟩,⟨(R u95 Z753 95),(R u34 Z1813 34),(R u126 Z2781 126),(R Z3930 u76 76)⟩,⟨(R u28 (R u18 Z985 18) 28),Z2031,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4040⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1297 18),(R Z2274 u76 76),Z3649⟩,⟨Z619,(R u32 (R u28 Z1617 28) 32),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨Z790,Z1881,(R Z2883 u55 55),Z3955⟩,⟨Z1059,Z2096,Z3321,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4083,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),Z2106,Z3333⟩,⟨Z330,(R u82 Z1319 82),Z2285,Z3670⟩,⟨Z626,(R u34 (R u1 Z1663 1) 34),Z2636,Z3840⟩,⟨(R u32 Z797 32),Z1892,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1141 23),(R u98 Z2157 98),Z3488⟩,⟨(R u1 Z417 1),(R u32 (R u28 Z1401 28) 32),Z2342,Z3724⟩,⟨Z656,Z1754,Z2680,Z3884⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4135,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),Z2450,Z3765⟩,⟨(R Z721 u110 110),Z1791,Z2732,Z3915⟩,⟨Z941,(R (R Z2010 u111 111) u119 119),Z3071,Z4008⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4160,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,Z2250,Z3617⟩,⟨Z554,(R Z1525 u62 62),(R (R Z2538 u97 97) u114 114),Z3808⟩,⟨Z777,(R u98 Z1841 98),Z2789,(R Z3936 u76 76)⟩,⟨(R u82 Z1012 82),Z2070,(R u63 Z3235 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),(R Z2115 u97 97),Z3341⟩,⟨Z341,Z1341,(R Z2300 u61 61),Z3688⟩,⟨Z632,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨Z818,(R Z1900 u97 97),Z2922,Z3967⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2179,Z3495⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1411 28) 32),(R u63 Z2388 63),Z3738⟩,⟨Z663,Z1766,Z2691,Z3897⟩,⟨(R u82 Z902 82),Z1959,Z2969,Z3993⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4139,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1232 u87 87) u96 96),Z2224,Z3575⟩,⟨Z518,(R u95 Z1476 95),Z2459,Z3786⟩,⟨Z726,(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),(R Z3920 u76 76)⟩,⟨(R Z966 u87 87),Z2017,Z3111,Z4012⟩⟩,⟨⟨Z305,Z1280,Z2257,Z3632⟩,⟨(R Z559 u76 76),(R u126 Z1545 126),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z782,Z1866,(R Z2802 u114 114),Z3942⟩,⟨(R u23 Z1027 23),Z2080,(R u63 (R u32 Z3271 32) 63),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3451⟩,⟨Z378,(R (R Z1367 u31 31) u59 59),(R (R Z2324 u110 110) u111 111),Z3697⟩,⟨Z638,(R u34 (R Z1729 u2 2) 34),Z2653,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z3972⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4124,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u32 (R u23 Z1190 23) 32),(R Z2195 u59 59),Z3505⟩,⟨(R u65 Z446 65),Z1447,(R u63 Z2396 63),Z3745⟩,⟨Z668,Z1777,(R Z2696 u114 114),Z3904⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),Z2994,Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2230,Z3589⟩,⟨Z525,(R u95 Z1485 95),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3793⟩,⟨(R Z748 u31 31),(R u34 Z1802 34),Z2757,(R Z3926 u76 76)⟩,⟨(R u18 Z974 18),Z2025,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4036⟩⟩,⟨⟨(R u23 Z314 23),Z1288,(R Z2271 u76 76),Z3641⟩,⟨(R u28 Z575 28),(R u127 (R u95 Z1595 95) 127),Z2604,Z3828⟩,⟨Z786,Z1875,Z2875,Z3950⟩,⟨(R u23 Z1039 23),Z2089,Z3317,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4109,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R u34 Z2134 34),Z3463⟩,⟨(R Z403 u104 104),(R (R Z1391 u92 92) u123 123),(R (R Z2328 u111 111) u125 125),Z3718⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2671,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z2948,Z3977⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1197 32),Z2205,Z3538⟩,⟨(R u65 Z452 65),Z1464,(R u63 Z2402 63),Z3761⟩,⟨Z694,Z1781,(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R u23 Z924 23),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u126 Z3003 126),Z4003⟩⟩,⟨⟨⟨Z277,Z4155,Z277,Z277⟩,Z1251,Z2236,Z3596⟩,⟨Z531,(R u32 Z1501 32),Z2512,Z3801⟩,⟨(R u95 Z758 95),(R u98 Z1827 98),Z2782,(R Z3931 u76 76)⟩,⟨(R u82 Z997 82),Z2034,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4041⟩⟩,⟨⟨Z318,(R u28 (R u18 Z1299 18) 28),(R Z2275 u76 76),Z3651⟩,⟨Z620,(R u32 Z1620 32),(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨(R u32 Z793 32),Z1882,(R Z2884 u55 55),Z3956⟩,⟨Z1069,Z2097,Z3323,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
