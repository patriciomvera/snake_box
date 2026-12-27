import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2087674 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3020251149) (lf 123709622395033) (lf 3375457)) (node (lf 10671480967) (lf 66524816023607) (lf 958565) (lf 117657945423896)) (node (lf 100615985488007) (lf 5973286921) (lf 68727597867123) (lf 12482797626)) (node (lf 10805829783) (lf 118211795902611) (lf 3359007) (lf 128658296356966))) (node (node (lf 11208351879) (lf 35737416572945) (lf 68725987057755) (lf 3482023)) (node (lf 1812127763) (lf 103916399648923) (lf 15638257865) (lf 10469720092)) (node (lf 7969822186296669536392) (lf 58829979607051) (lf 1693419988130267224) (lf 15435874368)) (node (lf 53330676293663) (lf 14832804051) (lf 3211569) (lf 53330676293663))) (node (node (lf 1812062219) (lf 102816619585683) (lf 139103053717661) (lf 3187075)) (node (lf 86321931657363) (lf 139100906021021) (lf 129207784521898) (lf 123155906297886)) (node (lf 87421711769739) (lf 15906513101) (lf 139104664527069) (lf 827470)) (node (lf 123705863938193) (lf 14564384919) (lf 3440961) (lf 123705863938193))) (node (node (lf 42333143965709) (lf 1499191) (lf 15101305049) (lf 9664315408)) (node (lf 47830836371475) (lf 14228750536) (lf 15839592624) (lf 16643981347)) (node (lf 121506572230805) (lf 12396576851988690042896) (lf 3547567) (lf 15435874394)) (node (lf 3288670247) (lf 66526963769417) (lf 3162451) (lf 3288670247)))) (node (node (node (lf 9799024774) (lf 7315267629) (lf 8265118743802991411352) (lf 3514795)) (node (lf 82209907429036952849072140) (lf 66524816023577) (lf 6913024071) (lf 128653061865496)) (node (lf 7896026205551422750854) (lf 13490512009) (lf 136905641320661) (lf 123157785346106)) (node (lf 10671546511) (lf 117661972979858) (lf 3522847) (lf 133056611369066))) (node (node (lf 13356032135) (lf 32439284424723) (lf 68725718605853) (lf 3506547)) (node (lf 14161191059) (lf 103366643761306) (lf 1925227) (lf 128653330300956)) (node (lf 32437673631771) (lf 5436448843) (lf 136905641238745) (lf 16912449600)) (node (lf 53328528777233) (lf 14564368533) (lf 3408183) (lf 53328528777233))) (node (node (lf 5033385995) (lf 1089973376620322962) (lf 1135030266232471708) (lf 3416479)) (node (lf 10537345173) (lf 1441187618913452064) (lf 15906726093) (lf 133051511095326)) (node (lf 102815008776339) (lf 5436465227) (lf 139104597278908) (lf 16643981390)) (node (lf 352291) (lf 1777753) (lf 3547567) (lf 352291))) (node (node (lf 112160656171146) (lf 1396146674501730326) (lf 15101272225) (lf 126453501706256)) (node (lf 47832447049751) (lf 47834057990151) (lf 1990771) (lf 12214362166)) (node (lf 8117288054694580748428) (lf 15101206729) (lf 3457297) (lf 16912449626)) (node (lf 7046832169) (lf 136903762043093) (lf 3424599) (lf 7046832169)))) (node (node (node (lf 2617368583) (lf 11879637135) (lf 51133398278171) (lf 3342691)) (node (lf 7674566190327676371080) (lf 16711622809) (lf 127008828350631) (lf 86871887822876)) (node (lf 84628054252200188107210772) (lf 15638143177) (lf 16443662549) (lf 133053390143546)) (node (lf 18144022470673) (lf 6241820755) (lf 3260709) (lf 138554706460786))) (node (node (lf 110511187370119) (lf 11289920813158002606098) (lf 68725718556701) (lf 3342709)) (node (lf 12013756563) (lf 35738222026781) (lf 7181459531) (lf 10603487262)) (node (lf 50031738724379) (lf 5436448781) (lf 136905573990584) (lf 15033172035)) (node (lf 53330676293657) (lf 1761367) (lf 3359035) (lf 53330676293657))) (node (node (lf 11476770955) (lf 2007219) (lf 1843359) (lf 3383707)) (node (lf 1237015) (lf 614467) (lf 876623) (lf 524323)) (node (lf 837756402579759242) (lf 5302214671) (lf 3227907) (lf 14362124374)) (node (lf 1315106069726691362) (lf 53332287348809) (lf 3260741) (lf 1315106069726691362))) (node (node (lf 43432789794827) (lf 100617327796375) (lf 106993846205060452603936802) (lf 138548129792016)) (node (lf 118207768879251) (lf 127008023044231) (lf 1666395641519685682) (lf 123157516910646)) (node (lf 8117414157133615890572) (lf 1008921229187940496) (lf 3293461) (lf 133055940280416)) (node (lf 10994736873683535806474) (lf 123709622509721) (lf 3293529) (lf 10994736873683535806474)))) (node (node (node (lf 10134560903) (lf 11812520078) (lf 1558295504352788506) (lf 3309933)) (node (lf 1204243) (lf 1414163272303001642) (lf 127008761233574) (lf 10469507100)) (node (lf 119309428007049) (lf 50033081294923) (lf 16980549845) (lf 639040)) (node (lf 35736342749209) (lf 5973385237) (lf 3309863) (lf 35736342749209))) (node (node (lf 1138699) (lf 16308953267) (lf 123709890928797) (lf 3424633)) (node (lf 1220629) (lf 68723839311917) (lf 129758144512202) (lf 10603749406)) (node (lf 50031738740763) (lf 14832738507) (lf 1711436585663037532) (lf 16912449603)) (node (lf 88521357598865) (lf 1540278906820018198) (lf 3522875) (lf 88521357598865))) (node (node (lf 13624270987) (lf 1548437) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 15906709681) (lf 15033172003)) (node (lf 33537051025421) (lf 53331750412365) (lf 3326211) (lf 136353804124246)) (node (lf 15503646887) (lf 48934106505241) (lf 3162443) (lf 15503646887))) (node (node (lf 87420906365063) (lf 100617260679318) (lf 16242262243) (lf 102264782405656)) (node (lf 118207768879239) (lf 5973352521) (lf 134156727894194) (lf 133053121708086)) (node (lf 1288047087694594062) (lf 50033618214931) (lf 3375389) (lf 15704342629)) (node (lf 129205167022219) (lf 136904298930389) (lf 3490139) (lf 129205167022219))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 136904298930329) (lf 3408225)) (node (lf 711647915559436422) (lf 66524279136281) (lf 1892455) (lf 10201284632)) (node (lf 118209782145159) (lf 14027399367) (lf 13724936101522781798484) (lf 12482887738)) (node (lf 10805829775) (lf 133604958691475) (lf 3408159) (lf 133056342933606))) (node (node (lf 13355835527) (lf 1369121227708629008) (lf 53332555816989) (lf 3359091)) (node (lf 5570453523) (lf 102816351084699) (lf 136904835915977) (lf 123155772080156)) (node (lf 7969822190145161576584) (lf 99740291179273090748661770) (lf 1693419988130267192) (lf 15704342592)) (node (lf 35736342732825) (lf 16443416787) (lf 3162419) (lf 35736342732825))) (node (node (lf 2885804043) (lf 133603213631667) (lf 139103053652125) (lf 3219847)) (node (lf 10268876947) (lf 16980091037) (lf 1941613) (lf 10604027934)) (node (lf 102815008792731) (lf 14027432077) (lf 139104127525053) (lf 15435874382)) (node (lf 123705863905425) (lf 14430134471) (lf 3473729) (lf 123705863905425))) (node (node (lf 86321394720907) (lf 11437233557518980268054) (lf 15101305041) (lf 117657408552976)) (node (lf 47832446984211) (lf 1630279) (lf 129757943038128) (lf 16912449571)) (node (lf 121506572230797) (lf 15101206733) (lf 3383707) (lf 15704342618)) (node (lf 2751782921) (lf 66526963769369) (lf 3342675) (lf 2751782921)))) (node (node (node (lf 1105927) (lf 7315234829) (lf 9150593986187843240088) (lf 3539297)) (node (lf 82209907429036952849072136) (lf 12416639129) (lf 128108608643271) (lf 133051108442136)) (node (lf 1253401) (lf 14564335817) (lf 16712114419) (lf 12483076154)) (node (lf 720663361889681550) (lf 133055269986450) (lf 3178789) (lf 136355146301546))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 68725987057749) (lf 3539315)) (node (lf 10403111059) (lf 102816283967642) (lf 7315742819) (lf 133051376877596)) (node (lf 50029859676187) (lf 6241755211) (lf 136905641107641) (lf 639043)) (node (lf 53330676293661) (lf 16443482325) (lf 3424567) (lf 53330676293661))) (node (node (lf 5033517067) (lf 1515699) (lf 1135030266232406172) (lf 3441021)) (node (lf 117108525703317) (lf 1441187618913386528) (lf 16980484301) (lf 136350046027806)) (node (lf 102815008776331) (lf 5436465223) (lf 139104060407996) (lf 16912449614)) (node (lf 417827) (lf 53332287348821) (lf 3178821) (lf 417827))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 15101206689) (lf 128652524994576)) (node (lf 47832446984199) (lf 98531217785703672605851654) (lf 64329148424243) (lf 12214452278)) (node (lf 8117414157133615939732) (lf 123709085524113) (lf 3522833) (lf 15033213024)) (node (lf 7046897705) (lf 119311441764505) (lf 3490135) (lf 7046897705)))) (node (node (node (lf 2617434119) (lf 11476983951) (lf 1558296054712647754) (lf 3211625)) (node (lf 7674638256168252850316) (lf 136351858475160) (lf 127558852821190) (lf 10469269532)) (node (lf 84628054252200188107210760) (lf 14564270217) (lf 139104933028053) (lf 136351925076026)) (node (lf 35736342749213) (lf 7852433491) (lf 3309861) (lf 138555109113976))) (node (node (lf 110511187435657) (lf 11289920815357025861650) (lf 68725718491165) (lf 3252619)) (node (lf 14161240211) (lf 68723839311931) (lf 7181262891) (lf 100066161770526)) (node (lf 32437673615379) (lf 7315628109) (lf 1121530463204868280) (lf 15435874371)) (node (lf 53330676293649) (lf 1540279456911474758) (lf 3391803) (lf 53330676293649))) (node (node (lf 13624254603) (lf 1548473) (lf 1761439) (lf 83572547584016)) (node (lf 17044108140563) (lf 680003) (lf 843855) (lf 639011)) (node (lf 837755303000948874) (lf 5302181903) (lf 3260675) (lf 126458199326806)) (node (lf 1368103) (lf 66526963769431) (lf 3293509) (lf 1368103))) (node (node (lf 9961593089371192508422) (lf 101167352135846) (lf 133606435250403) (lf 85772107743256)) (node (lf 87421443301511) (lf 117661167575174) (lf 1666395090623021106) (lf 12214640694)) (node (lf 1302559) (lf 1728595) (lf 3375385) (lf 136354475212896)) (node (lf 12550758539) (lf 136903762043081) (lf 3359067) (lf 12550758539)))) (node (node (node (lf 11208302727) (lf 11409866894) (lf 1810525) (lf 3342701)) (node (lf 1543675923) (lf 1414163272303001626) (lf 1908841) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 58829979623499) (lf 1135043461982863572) (lf 14362001472)) (node (lf 53328528793625) (lf 6241820693) (lf 3244331) (lf 53328528793625))) (node (node (lf 1006739467) (lf 12550824083) (lf 139103322218701) (lf 3449251)) (node (lf 15944596496403) (lf 68723839311901) (lf 129758144512170) (lf 10603839518)) (node (lf 50031738707987) (lf 15906480331) (lf 1711436585663037500) (lf 14362001486)) (node (lf 123705863954585) (lf 14564384979) (lf 3350935) (lf 123705863954585))) (node (node (lf 11476885643) (lf 2007229) (lf 1585320401323098144) (lf 102264245534736)) (node (lf 47830433718279) (lf 1679561) (lf 15906513073) (lf 15435874339)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 3350935) (lf 138552827412566)) (node (lf 15503515783) (lf 66526426882073) (lf 3342667) (lf 15503515783))) (node (node (lf 9731956871) (lf 1515577) (lf 827491) (lf 10201071640)) (node (lf 118209782161559) (lf 7047094345) (lf 134156727763122) (lf 136351656640566)) (node (lf 1288047087694561294) (lf 102157552558725185994768402) (lf 3391773) (lf 16241279077)) (node (lf 128655344099466) (lf 123709622493337) (lf 3539291) (lf 128655344099466))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 136903761928345) (lf 3440993)) (node (lf 1187857) (lf 35737953443865) (lf 7047274595) (lf 123155503644696)) (node (lf 7895918115861830975622) (lf 14564270279) (lf 13724936103172250566740) (lf 117660227125306)) (node (lf 10671579287) (lf 133605092909203) (lf 3440927) (lf 136354877866086))) (node (node (lf 11208417415) (lf 1450129) (lf 68725718605909) (lf 3391859)) (node (lf 10134659219) (lf 103366643826858) (lf 16712016073) (lf 10469810204)) (node (lf 7969822190145161560200) (lf 13691871370) (lf 1693419988130136120) (lf 16241279040)) (node (lf 53328528777241) (lf 14832836821) (lf 3277107) (lf 53328528777241))) (node (node (lf 5033287691) (lf 133602945163411) (lf 1135030266232471756) (lf 3375485)) (node (lf 117108257235091) (lf 138551150198940) (lf 13429720636300764741676) (lf 126454441230366)) (node (lf 102814874558611) (lf 15906611405) (lf 139104597410012) (lf 15704342606)) (node (lf 1008894837821505680) (lf 14430036119) (lf 3506497) (lf 1008894837821505680))) (node (node (lf 112710479126669) (lf 1396146674501828646) (lf 15101304993) (lf 9664413712)) (node (lf 30238650327047) (lf 47834058006599) (lf 15839396016) (lf 102266795671606)) (node (lf 121508719763613) (lf 123709085556881) (lf 3178761) (lf 16241279066)) (node (lf 3825606697) (lf 103972048106303450790821912) (lf 3359063) (lf 3825606697)))) (node (node (node (lf 1006706695) (lf 11879669927) (lf 9150562459341049888920) (lf 3162467)) (node (lf 88520417992841) (lf 16711622839) (lf 128108608643239) (lf 136349643374616)) (node (lf 31338296188951) (lf 15638077641) (lf 139104664576213) (lf 126456320278586)) (node (lf 1318945) (lf 1744981) (lf 3195173) (lf 138554169589866))) (node (node (lf 9740205152083657170950) (lf 63225610002451) (lf 68725987057741) (lf 3277173)) (node (lf 12013723795) (lf 1548349) (lf 7315742795) (lf 136349911810076)) (node (lf 50029725442067) (lf 7315497035) (lf 136905574121688) (lf 14362001475)) (node (lf 35736342700049) (lf 14832803989) (lf 3506487) (lf 35736342700049))) (node (node (lf 9597722763) (lf 1548467) (lf 1135028616360984732) (lf 3506557)) (node (lf 14295441557) (lf 1441187618644951072) (lf 138554371817676) (lf 138549069316126)) (node (lf 711654513434574986) (lf 5436465167) (lf 3162371) (lf 14362034262)) (node (lf 811043) (lf 66526426882133) (lf 3195205) (lf 811043))) (node (node (lf 17043571204107) (lf 101717107957911) (lf 1013430876934635680) (lf 133050571571216)) (node (lf 87421443301523) (lf 127008023060679) (lf 1666395641519816786) (lf 117659958689846)) (node (lf 8117414157133615939724) (lf 14027399313) (lf 3178773) (lf 126458870415456)) (node (lf 7046766601) (lf 123709622509769) (lf 3539287) (lf 7046766601)))) (node (node (node (lf 4764917767) (lf 11812552870) (lf 1558296054712647706) (lf 3309929)) (node (lf 7674638256168252850312) (lf 1531963) (lf 127558852821158) (lf 100066027552796)) (node (lf 101715094462601) (lf 15638012041) (lf 16980582645) (lf 138550948364346)) (node (lf 53328528793629) (lf 6241853525) (lf 3326245) (lf 53328528793629))) (node (node (lf 109960827576454) (lf 12550856883) (lf 105181121531399715324264476) (lf 3375481)) (node (lf 14161436819) (lf 68723570860077) (lf 130307900334251) (lf 102265185058846)) (node (lf 32437673615371) (lf 7315496973) (lf 136904768684216) (lf 15704342595)) (node (lf 88521357631641) (lf 1540279456911474710) (lf 3440955) (lf 88521357631641))) (node (node (lf 10403045515) (lf 1515669) (lf 15034138782) (lf 85771570872336)) (node (lf 47830433718291) (lf 811075) (lf 201217742258254) (lf 14362001443)) (node (lf 837756402512576650) (lf 12322785372643846045710) (lf 3285391) (lf 128657222615126)) (node (lf 10847144904496058220550) (lf 53332287348761) (lf 3342661) (lf 10847144904496058220550))) (node (node (lf 87420906365067) (lf 101167352135830) (lf 15705358563) (lf 86871619387416)) (node (lf 100615985504407) (lf 126457260597382) (lf 134706483585203) (lf 126456051843126)) (node (lf 10551681742394114621454) (lf 63228026200147) (lf 3490073) (lf 138553498501216)) (node (lf 15772115115) (lf 119311441666201) (lf 3391835) (lf 15772115115)))) (node (node (node (lf 13355786375) (lf 1450033) (lf 53332555817045) (lf 3285391)) (node (lf 1812111379) (lf 1414163272302936090) (lf 13282128667113555558440) (lf 10469621788)) (node (lf 7969714099905612644488) (lf 58829979639883) (lf 2039929) (lf 737344)) (node (lf 35736342749201) (lf 7852433429) (lf 3309867) (lf 35736342749201))) (node (node (lf 2885787659) (lf 16308986035) (lf 123709890863261) (lf 3506553)) (node (lf 46731190542357) (lf 12685107357) (lf 1062978719843958954) (lf 117658348077086)) (node (lf 50031738707979) (lf 13758980237) (lf 1711436585662906428) (lf 737358)) (node (lf 88521223381137) (lf 119311441748119) (lf 3375425) (lf 88521223381137))) (node (node (lf 13624369291) (lf 2007189) (lf 1585320401323032608) (lf 9664200720)) (node (lf 47832447000599) (lf 1745097) (lf 15638077617) (lf 15704342563)) (node (lf 85837127663781805736280076) (lf 53331750412305) (lf 3449251) (lf 15033172058)) (node (lf 127005875298439) (lf 66526963769429) (lf 3359055) (lf 127005875298439))) (node (node (lf 10671497359) (lf 35737953558569) (lf 860261) (lf 10201096216)) (node (lf 100615985488019) (lf 5436416009) (lf 133605831098546) (lf 138550679928886)) (node (lf 1288046537603203086) (lf 102158438002440724053245970) (lf 3490077) (lf 16643981413)) (node (lf 3288703019) (lf 136903762026649) (lf 3244381) (lf 3288703019))))) (node (node (node (node (lf 1204363) (lf 3288702989) (lf 9150593986187843240136) (lf 3490145)) (node (lf 44533509398543) (lf 66524816023593) (lf 7047274535) (lf 126454038577176)) (node (lf 7896026202252887867526) (lf 15638012103) (lf 139104933028083) (lf 12482986042)) (node (lf 10671579279) (lf 133055269994707) (lf 3490079) (lf 138553901154406))) (node (node (lf 13355901063) (lf 1466419) (lf 68725718605901) (lf 3424627)) (node (lf 10403094675) (lf 103366643826842) (lf 136355080093896) (lf 126454307012636)) (node (lf 1269787) (lf 1679437) (lf 1693419987324829752) (lf 16643981376)) (node (lf 35736342732817) (lf 16443449557) (lf 3359031) (lf 35736342732817))) (node (node (lf 2885902347) (lf 133603213598867) (lf 1008927826794610844) (lf 3391869)) (node (lf 14295408787) (lf 1441187618913452080) (lf 16980484331) (lf 128653464518686)) (node (lf 102814874558603) (lf 15906480269) (lf 139104597409980) (lf 16241279054)) (node (lf 319523) (lf 972895731106496662) (lf 3522881) (lf 319523))) (node (node (lf 112159850864778) (lf 1396146674501828630) (lf 15101272273) (lf 123154966773776)) (node (lf 47830836371463) (lf 56630687948871) (lf 15570960560) (lf 12214337590)) (node (lf 6936696433977169445004) (lf 14027432081) (lf 3244303) (lf 16643981402)) (node (lf 3288670217) (lf 123709622509781) (lf 3408215) (lf 3288670217)))) (node (node (node (lf 2617319431) (lf 11879669903) (lf 9150593986187843141784) (lf 3309923)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 128108608413863) (lf 138548666662936)) (node (lf 48932092846101) (lf 14027399305) (lf 16980549875) (lf 128655343566906)) (node (lf 18144022470681) (lf 5973385299) (lf 3227941) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 11289668611578869858322) (lf 68725987057693) (lf 3309941)) (node (lf 14161207443) (lf 35738222026797) (lf 7315742763) (lf 138548935098396)) (node (lf 50029725442059) (lf 5167996941) (lf 136905574121656) (lf 737347)) (node (lf 53328528744465) (lf 9003002018649834406036) (lf 3522871) (lf 53328528744465))) (node (node (lf 10403029131) (lf 1466517) (lf 1843415) (lf 3539325)) (node (lf 14295474325) (lf 581699) (lf 876647) (lf 12482723875)) (node (lf 837756402579759250) (lf 5302214727) (lf 3187075) (lf 123159664394326)) (node (lf 368681) (lf 48934106603545) (lf 3227973) (lf 368681))) (node (node (lf 43432789811215) (lf 101717107859607) (lf 1859683) (lf 136349106503696)) (node (lf 100615582834835) (lf 127007083520135) (lf 1666395641519816754) (lf 12214550582)) (node (lf 8117414155484147122316) (lf 15101206673) (lf 3277077) (lf 128657893703776)) (node (lf 1400875) (lf 136904298930391) (lf 3211609) (lf 1400875)))) (node (node (node (lf 9597689991) (lf 11812552846) (lf 1558296054712582170) (lf 3244397)) (node (lf 7674638256168252833928) (lf 33539064487963) (lf 127558852591782) (lf 102265050841116)) (node (lf 119307280490633) (lf 1663051) (lf 16712114389) (lf 548928)) (node (lf 18144022437905) (lf 7852466261) (lf 3162407) (lf 18144022437905))) (node (node (lf 109961364447366) (lf 12282388627) (lf 139103322218709) (lf 3408249)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 130307900137643) (lf 10603724830)) (node (lf 50029859659787) (lf 14027432139) (lf 2072701) (lf 16643981379)) (node (lf 88521357631633) (lf 1540279456911376406) (lf 3506491) (lf 88521357631633))) (node (node (lf 11476787339) (lf 2007225) (lf 1843297) (lf 86871082516496)) (node (lf 30238650343447) (lf 630857) (lf 15906709713) (lf 737315)) (node (lf 1286173) (lf 1712209) (lf 3293443) (lf 133055269191766)) (node (lf 12282290311) (lf 66526426882121) (lf 3342663) (lf 12282290311))) (node (node (lf 9731956875) (lf 101167352037526) (lf 16242229475) (lf 100065759117336)) (node (lf 100615582834823) (lf 1646665) (lf 134156727894226) (lf 128655075131446)) (node (lf 1288047087694594070) (lf 63228026216531) (lf 3522841) (lf 15435874405)) (node (lf 15771984011) (lf 136903762043033) (lf 3440987) (lf 15771984011)))) (node (node (node (lf 10134610055) (lf 35737416605713) (lf 53332555817037) (lf 3309935)) (node (lf 5570207763) (lf 1414162721943142426) (lf 16712016103) (lf 117658213859356)) (node (lf 7969822190145161576596) (lf 50033081278475) (lf 66528305946681) (lf 15033172032)) (node (lf 53328528793617) (lf 14564368595) (lf 3326251) (lf 53328528793617))) (node (node (lf 5033271307) (lf 16308920467) (lf 139103322218653) (lf 3539321)) (node (lf 1243039678253408274) (lf 16980091067) (lf 129758144315562) (lf 10603937822)) (node (lf 87421711769747) (lf 14832771277) (lf 1711436585126035516) (lf 15033172046)) (node (lf 123705863938201) (lf 14564384967) (lf 3408193) (lf 123705863938201))) (node (node (lf 13624500363) (lf 1098981675520901268) (lf 1585320401054597152) (lf 9664225296)) (node (lf 30238650327059) (lf 1745101) (lf 15839592656) (lf 16241279011)) (node (lf 121506840682651) (lf 53331750395921) (lf 3514795) (lf 827482)) (node (lf 126456052375686) (lf 53332287332377) (lf 3211601) (lf 126456052375686))) (node (node (lf 10671480971) (lf 35737953558553) (lf 893029) (lf 10201186328)) (node (lf 118209782145171) (lf 7047159881) (lf 2007157) (lf 12482773050)) (node (lf 10805829787) (lf 133605092925651) (lf 3522845) (lf 16912449637)) (node (lf 4094009387) (lf 136904298930377) (lf 3318163) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16023cac30b05c1 0x1e5e2de85818ca2 0x19442de479982ee 0x1e763cb82ca8f37) (w 0x6843cfc13902ed 0x1e863b386cb0e26 0xb342e3c5610b8d 0xb342af85c48f47)) (q (w 0x49c15347a58b0e 0x1ea631d86388f4f 0xb3429187ab8b82 0x1ebe23984928f5b) (w 0x18121fac3f505c1 0x1ece31c87b18c76 0x117a3dac52508be 0x160430047b78342))) (q (q (w 0x1eee32886348f73 0x16c23dec2890a49 0x1efe30085b18ca2 0x7442e985ff0b25) (w 0x1eac16647c185b2 0x1eec2d347c38a4a 0x1f1613d82748f77 0x16223e3c55f0c79)) (q (w 0x4e40bc85898ac2 0x1f2e0fa821a8f93 0x1f3607b81d704ed 0x1a823e7c0e90f3d) (w 0x1ad23e8c2c90562 0x34413a47d383ea 0x5e23ebc27b0fab 0x1f6e0d087d98272)))) (q (q (q (w 0x1f760d0819d0ccd 0x1a0421181b50d3d 0x11741e983e30e9a 0x223efc18d08be) (w 0x19042d147e1848e 0x8c60e882310b16 0x129a2d1c28104c9 0xb1a3f1c307091e)) (q (w 0x6c01b47e58566 0x85c02c84be8fcf 0x1e9e15687a68fd3 0xa643f5c5b10b79) (w 0x68415982c90fdb 0x1fc626384de8fdf 0x13ea3f9c1d90929 0x131c25c47f58a0e))) (q (q (w 0xb2c3cb817a8fef 0x191c32486028ff3 0x1ff6252852c8ff7 0x1b023ffc2c1054d) (w 0x9ec0924801837e 0x20162b186449007 0x1714403c6090c0d 0x16aa405c45d1013)) (q (w 0x1ee422e45ab8aba 0x191c32485be901b 0x17ca408c2cb101f 0x205630088138ca2) (w 0x16ca40bc55f0b6d 0x20662c185b38c92 0x191240bc8170bf1 0x202c165481b9026))))) (q (q (q (q (w 0x15bc30e8590903b 0xb822b7c0bf03a2 0xfd240fc43b086e 0x76410a43f587d6) (w 0x208e40482ca9043 0x53e0a88007029d 0x9a20a8c6510b4d 0x1f1c29245a78f76)) (q (w 0x20963d585248f8f 0x9a4413c1510b79 0x20ae113829a9053 0x9a4416c55f0b59) (w 0x18ec2f4482f8b0e 0xedc419c5851063 0x20de32885e4906b 0x16ac2c248398c6a))) (q (q (w 0x1f1e3e385ea9077 0x1c6c37682810eb1 0x20fe0ec8278907b 0x1bc437683d30df5) (w 0x210e41b86009083 0x161a323c6490c8d 0xfdc29845878abe 0x17963cd85e4908b)) (q (w 0x1bc438f82810ee5 0x157c303845c908f 0x8cc2aa85a48abf 0x172c16c42338b22) (w 0x7442ad85948aab 0x164602a821a8ab7 0xa922cac5070a61 0x22303c2a700b6)))) (q (q (q (w 0x524004484983e6 0x7d410a484b8296 0x213e0fa84be909b 0x13e2428c5b30b51) (w 0x11cc25d48538a0e 0x177632885dc90ab 0x179c42bc6490be9 0x5d641d817490b3)) (q (w 0x105242dc49f0f0d 0x127c3a9485d86ee 0x218641a817a90bf 0x86a431c1d9092d) (w 0x134c35d486583b2 0x134436348678d8a 0xac435748698d76 0xac4388486b8566))) (q (q (w 0xaec3c6486d8d56 0x1e940bd486f8d52 0x21ce24f886690e3 0x16460f985910551) (w 0x1c6443ac4d30e41 0x1cec269875290ef 0x21ee0f9821690f3 0x1394270830d094d)) (q (w 0xc2c18884e690fb 0x1dd4214875c90ff 0x18ec31348818d46 0x23a31dc5b50c4f) (w 0x188a441c05100ae 0x22162de86518ca2 0xb22443c4c309c1 0x16a2444c53d101e)))))) (q (q (q (q (q (w 0x188a445c6250c92 0x223629e8805900a 0x18e429e855d0c95 0x92c12982a68abb) (w 0x18de32386368c73 0xa6a325c5bd0591 0x2246164888f8fd6 0x162c449c6410a99)) (q (w 0x148a44ac1d10002 0xf8c29248978936 0x226e28086ca9133 0x1392312c6490c49) (w 0x188c277489d843a 0x158e2de82270ac6 0x1c8a311c3130069 0x1b3244fc78b0502))) (q (q (w 0x1534000489b9136 0x1404278454d8a9e 0xa64428826a8a9f 0x9a43dd85269143) (w 0x228e0fd821a8f77 0x229613f82810d19 0xb24453c7eb0539 0x22ae159871e9153)) (q (w 0x14fa2b0c5610b71 0x140429e45b98986 0x22661418898915b 0x1912457c2b30e31) (w 0x17426048b18b62 0xc341b848b380b6 0x130245ac4e109ca 0xb3245bc05700b2)))) (q (q (q (w 0xac438c48b98502 0x22f63d985269177 0x86a45fc4c70975 0x862460c1d303de) (w 0x7d410b48c38052 0x13fc1568548918b 0x23262638544918f 0x99a465c2810d6d)) (q (w 0x23361648827904e 0xa0c06b817504cd 0x152c12d854482eb 0x2346115829a919f) (w 0x137a469c4a109bd 0x19042f048d58986 0xb641bd85e18b96 0x176632085d891af))) (q (q (w 0x149a46cc5010e95 0xa0c39348db8936 0x237e15b869891bb 0xb822d3c5a70a45) (w 0x129c26f48e1874a 0xf9c1f682e091c7 0x23961ff82e087cf 0x14d2473c4c31139)) (q (w 0x1492474c52d04ae 0x23b628088eb87b6 0x148a446c88d09e1 0x7dc10d48ef89fe) (w 0x444985ca91e3 0xda417045cb85b2 0x23ce12182789127 0x152a47ac2430555))))) (q (q (q (q (w 0xe9c2a248f7855a 0x1d34098869e91f3 0x23f618282f291f7 0x112a411c82308b5) (w 0x13da224c44905be 0x8cc0e8444b8756 0x23fe41983b48467 0xe7419a820b0f81)) (q (w 0x57429e853f050e 0x15e432282c902b6 0x1ee422d420b8b7a 0xcd606c8176850f) (w 0x9d21cec24309f9 0x19242c14901846e 0xc6418f85ca9207 0xaec095820a920b))) (q (q (w 0xc0c24b420b8326 0x206414e4907861a 0x242e09483351213 0x2436133883b02f5) (w 0xb22487c2bb0591 0xd142664825904a 0x1bbc1bb86ec9223 0x127c273491388a6)) (q (w 0xedc421845e922b 0x17d648185f4922f 0x240e09c84170f3e 0xfee20083fb05c1) (w 0x149c10e849b09cd 0x239248cc289059a 0xd8c44948e587f2 0xc7409584169127)))) (q (q (q (w 0x247648884de9237 0x247e128825b0549 0x24860bc87b908bd 0x5da491c06f06ba) (w 0x108420b49258252 0x105440a845a924f 0x13b430486289253 0x16ec2ed492b8bf2)) (q (w 0x24b600083230ab2 0x1d4497c1b90315 0x20b641685ea80eb 0x99a498c2ad0551) (w 0x20ec1334933844e 0x116a49ac1771077 0x5ea2f4c5e90f62 0x5da3d8c3b51066))) (q (q (w 0xd6c22f4835906a 0x17562ea82d8926f 0x117249cc80f0a7d 0x135c296493b86ae) (w 0x11643fd8538927b 0x17ae30485ea927f 0xa6a2d7c5c90b5d 0x1a40494941856e)) (q (w 0x25162d7826a9287 0x5e24a3c3c90a69 0xb823dcc45d0f72 0x205422e49498992) (w 0x3a40bb494b882a 0x174c2ff862e929b 0x9d24a7c2d90a06 0xc5c2604951815e))))))) (q (q (q (q (q (q (w 0xc9400182f292a7 0x173e2e782d892ab 0x255e24a802905e5 0x127c29649598926) (w 0x142c11c84fa92b7 0x257e09c841692bb 0xb624b0c84308b1 0x94427e45d38ba6)) (q (w 0xd9c272496389ee 0x17862f082d892cb 0x17ca2fcc6090bf1 0x3a413345f38f36) (w 0x259e06583ae8f37 0xc924b4c7bf0535 0x25ae25d84b900be 0x12e24b6c7ab0591))) (q (q (w 0x207c2a2496f862e 0x25ce24f895892e3 0x137a4bac8b10a79 0x1bc0bc4977893e) (w 0x9d4012827292f3 0x7c60e481f092f7 0x140a24ec47d0939 0xb4419145038902)) (q (w 0x141624085048647 0x1312117c1cb045d 0xb4c1bd44c588fe 0xdf6169837c86f7) (w 0xbaa0eac1c703a9 0x73423842eb859e 0x23c603f88f088e3 0x24b2118c1cb0461)))) (q (q (q (w 0xb44482492d85a2 0x155e2ab8000920b 0x22acc5590001 0x154c00045518aa2) (w 0x154e2c581d08003 0x7422c5c58d03a1 0x164c0e8458d8b1e 0x163e2e682d883a3)) (q (w 0x135216cc5d105b1 0x19242bd44d58c3e 0x15a631085688af7 0x15f22bac6090ae9) (w 0x17242b5457d8c12 0x15de2e485768ad7 0x18322bfc5c90afd 0x19042cb45938c82))) (q (q (w 0x162e321858a8b2f 0x15422c7c6430b1d 0x18cc2c645518c66 0x172631985ce8b1b) (w 0xb62000c61d0001 0x17fc2b842d98c3a 0x17362ff85f08ae3 0x174a2abc5ff0aad)) (q (w 0x16ec2cf45cf8bfe 0x15662dd85588b3f 0x11c623d82d508e1 0x248a2ddc18f1215) (w 0xf342e745d1833e 0xbc41c443cd87ae 0xa6a1ebc0b50012 0x4c44a045d38b66))))) (q (q (q (q (w 0x17fe15882c88be3 0x1f02304c34509c9 0x17d40bc460d85f2 0x149441c83b48c3b) (w 0x174e2e985828c3f 0x238a310c12b1299 0xe8422546338996 0x13e41d184fc8897)) (q (w 0x190e26684de8c83 0xa9a324c5f50831 0x1440b4490b8286 0x250615c855a9247) (w 0x25f629f881b082d 0x25fe15b84290262 0x172a4c0c50912b5 0x22174c2e905ca))) (q (q (w 0xb224c1c10101fa 0xb2a4c2c2b30512 0x2bc1c449879272 0x262e05a83889313) (w 0x149a4c6c5590c21 0x87424d82cd0f56 0x13ea3d5c4e509be 0x2646113898f86e6)) (q (w 0x54a4c9c1d3092d 0x22c414e4995800a 0x3f413a49978a7e 0x127c48e4999848a) (w 0x1f1611387c49337 0x139c261821d130d 0x26024c3c49f09be 0x130c29c498187f2)))) (q (q (q (w 0x267e40d8414933b 0x36420a88590769 0x187a4d0c37707b6 0x17d420a461f81ba) (w 0x4c44cf853c9347 0x1794166499f856e 0x269617183b88bcb 0xaec408c8110a79)) (q (w 0x15224d3c5010852 0x3741da49a98582 0x26b601080089357 0x187a3eac2270fa9) (w 0x1574292461f8506 0x3640cb87b08abb 0x189427649af87b6 0x26ce263896a9363))) (q (q (w 0x26d620c834f0765 0x14924dbc0d90769 0x171c31a82c9118e 0x18624dcc5ed106e) (w 0x5ea30cc4c50b9e 0x184c24e49bb80de 0x263423846138b16 0x1ea42de8918931b)) (q (w 0x267a4dec5850b02 0x13fc298499f8852 0x10a420a49bf84f6 0x96c46449c18256) (w 0x271626589c38a96 0x104a4e3c6270bed 0x126c26f492b9256 0x17dc3d485211393)))))) (q (q (q (q (q (w 0x183c21285ce9397 0xd3c17284710826 0x20dc32883b309da 0x126c24185210c6a) (w 0x13244e584df11c6 0xddc28083270952 0x273619c84b89397 0xdf24e7c1ab1045)) (q (w 0xd2c22c437d8bc2 0x20c430183b313a3 0xeca4e9c5f710ae 0xd241a784591086) (w 0x12724e9c9d30826 0xddc4e941eb83d6 0x110422182e0893b 0x151a4ebc54b13ab))) (q (q (w 0xe9447c49d98586 0x276e0d882c891f3 0x124a30bc6170989 0x23524eec2ed0942) (w 0x235629085390936 0x10524efc251054d 0x278e09389e186e6 0x13824f2c47313b9)) (q (w 0x258a4f3c4e5061a 0x11cc25c49e988e6 0x14341bf84f693d7 0x27be28784f893db) (w 0x7ae29081eb0a49 0x13bc27680a306f5 0x14f43fd845a8147 0xb24404845a8ff7)))) (q (q (q (w 0x28e2f080a293e3 0x12522f0c4b50925 0x273a4f9c499060e 0xce44b549cf8562) (w 0xaa24fac47313d6 0x5da4fbc2ab049a 0xc443f849f9901a 0x51c15449fb8616)) (q (w 0xe224ffc1f913fb 0x82a500c325000e 0x1284321420b8852 0x1ea446a464385b6) (w 0x132c46748d58c8e 0x25ac25084769407 0x9ca502c4c70fe2 0x8744434a078486))) (q (q (w 0x171c32382cb0a7e 0xd5c22e860b0c06 0x166c0f84887930e 0x127c443459b8b1a) (w 0x261e2658544910f 0x282613c824b04ed 0x28360808a0b83ba 0x14ba507c3c908bd)) (q (w 0xfa41704a1184f6 0xc144ac43e987e6 0xff41704a138926 0x127c4744a15880a) (w 0xe9419f8794942f 0x286625288e88f2b 0xb2250dc4c909bd 0x26fe159853d137e))))) (q (q (q (q (w 0xb2a50ec2b30591 0xafc2a44a1f8566 0x124a511c5151443 0xa342984a258936) (w 0xaf411a82a6944f 0x28ae44987f09453 0x104a516c8931435 0x142c5134a2f9026)) (q (w 0x28c61598886944f 0xa9a519c0d702ed 0x8f427d4a358486 0x13e251cc50b146f) (w 0xbaa4c5c4f71316 0x156449685d705ae 0x105400a80490142 0x561da83b30826))) (q (q (w 0x1682175c1e10f81 0xb82111c2230b16 0xf544d543a38746 0x168605682a68b17) (w 0x522ebc9c505c1 0x2354302401586ee 0x26ae22d88d58c06 0x131c4fd88f9080d)) (q (w 0x28f63d9845a9477 0x99a51fc2dd088d 0x3a40bd4a4189d6 0x27ec47c82e09487) (w 0x1e8c3054a45898e 0xb6c16f8406948f 0x292e00d80349493 0xacc29f84af0531)))) (q (q (q (w 0x293e10e8a1e949b 0x4e420b85f502f9 0x20dc409801494a3 0x105200ac45b0c02) (w 0x1694117461d8c3a 0x169611384f2845f 0x2332529c3d308bd 0x18a2466c2b30456)) (q (w 0x20ac27d4a558bd6 0x29661bb83b494af 0x209252dc3770765 0x1f841534a5d8a02) (w 0x3641bb87b094bf 0x104c42c83b88f63 0x6b414487c294c3 0x298e40b829c8f87))) (q (q (w 0x14c22ebc81f0bad 0x14542a44a658a2a 0x29a628a852e94cf 0x1522535c0d71219) (w 0x143c2a34a6d8a1e 0xb841a284de94df 0x151429484de94e3 0x4c420a45458996)) (q (w 0x94057800894e7 0x2046280881094eb 0x29de37b84d10dd5 0x43c1cc809f0add) (w 0x56c20a81e5040e 0x204c16482cb02ba 0x182c30085c70afe 0x4fc004410f8562)))))))) (q (q (q (q (q (q (q (w 0x29e614486fa8adf 0x287a53dc1f50555 0x2253ec4211016 0x11cc2604a7f804a) (w 0x2a0e11282189503 0x85a542c2b70a7d 0x134c37a4a8783de 0x15ba545c6eb1513)) (q (w 0x24e450f456f8282 0x7e60fc82aa9273 0x27c2546c4d10ded 0x1962547c3e30512) (w 0x4d42ac4a91844a 0x229c50f41338266 0x6843734a938566 0x10f421c82e0952b))) (q (q (w 0x273e21189ce952f 0x116a54cc24d0555 0x114c46a86b30336 0x1bec37885010842) (w 0xfd41f483ed0cee 0x1ebc37c82db0792 0x1bf418284d30dea 0xc2c26886f70fe2)) (q (w 0x140427643ed8622 0x183c37d84711537 0x109437885cf11ca 0xd3c2098421084e) (w 0xfb4376837714b6 0x1ba441b88130ca2 0xbdc16d83c90de6 0x134c37a87af0df2)))) (q (q (q (w 0x1bdc3f886fd060a 0xfb6188830b09a2 0x185437d850103d5 0x109437885cf11ca) (w 0x1bcc3748421084e 0x1be417b82db0792 0xc1426986f50f5e 0x134437b87f10dfa)) (q (w 0xfb431a83110616 0x137c280899c83d7 0x127437888e50df6 0xf241f6864503d6) (w 0x1bd43d786f905b6 0x1fc437e830509a6 0xc4418584d10dee 0x6b43d1864e87db))) (q (q (w 0x1b9c32c85390512 0x140410e82250986 0x1bec33b887f09be 0x1be416d88e50802) (w 0xc1426986f50f5e 0x134437b87f10dfa 0x196230ac3110616 0x2354112845906ba)) (q (w 0x185437883c910fe 0xc2c3f886fd0a02 0x134437b87af0df2 0xc4418284d30dea) (w 0x1bb41f686ee8617 0xc2e18586fb07e6 0x1bac18581eb0ddd 0x140421089aa83d7))))) (q (q (q (q (w 0xfb621189288617 0x244c37589d30dd9 0xc2c54a86b308a6 0x11bc512430b8842) (w 0x189431a84ed0a42 0x3641da85e7106e 0x272c37a83fb0cee 0x1bac359837709a6)) (q (w 0x1bc422784510dda 0x1ba437d85010616 0x29dc0f583c90de6 0x185624f86f48617) (w 0x23943758a2d09a6 0x286c1f446f387f2 0x127437a86ed093e 0x108437583c909a6))) (q (q (w 0x29dc18586f30de2 0x2a42185c6ef0df2 0x1bac359812b0ba2 0x1bc451d869508a6) (w 0xf2450185d70886 0x131c47c8a4503d6 0x11dc4e688c88baf 0x1bbc2eb849f0a52)) (q (w 0x1fc42638a4509ca 0xc2e53b830b0dfa 0x1baa2ebc1b10dcd 0xe7c27b46f380de) (w 0x83442a48d5874e 0x235417084c909ca 0xc2c54584730932 0x862185ca7703d6)))) (q (q (q (w 0x4e42e848f980f6 0x125c10684e09357 0x1bbc4d586b29397 0x272c24f840708a6) (w 0x1bc442786e5097e 0xd0419b83630cb2 0x7ac1e482df06ce 0x26ae26986f50616)) (q (w 0x1acc40387b70dcd 0x864290807d0c7a 0x1be424d848d0a02 0xd5c25c89eb09c2) (w 0x272e11284d30dea 0x1bd44e584d70bc1 0x108437745e189a6 0x1be4280893f1397))) (q (q (w 0x12fc26084c308e6 0x134c37a83570bc2 0x1b944e58a308bc3 0x1b9c15286b30342) (w 0x85c129824b00fa 0x14bc24984e1096a 0x8942f086fb093e 0x232437883710dfa)) (q (w 0xc2c3ca83c908ce 0xb841d384d30dea 0x12722f0c1eb1356 0x89410b449d8842) (w 0x1642338371127f 0x26ac2f0832503ee 0xaa2185c30b03d6 0xc2c37545e183ea)))))) (q (q (q (q (q (w 0x213c26d82168617 0x11cc46a49ab83ea 0xddc47f879e9397 0x123426e821891ff) (w 0xc2e1858a7693a7 0x86a50dc39f0711 0x1522512c1f703be 0x258452d4a91849a)) (q (w 0x1b9a54ac42112c3 0x261637d8677130a 0x239e29f88e70595 0x2392430c0d910c1) (w 0x1bf21fcc3f9145a 0xb2c50f82ad0a96 0x6cc22f860b0b8e 0x213c32c86e70dca))) (q (q (w 0x1e5419b8367043a 0x13244bb84e106ae 0x127c1fc86f10792 0x134437b84d30dea) (w 0x2a0c1b84a9d8dd6 0x25dc25a821a953f 0x25640118029153e 0xfe454e83e905e6)) (q (w 0x1bdc18581eb093e 0x1bac26986f509a2 0x50c2e886b2953b 0x1a540fa82a9024e) (w 0x287c15682bb0dca 0x117c30585c70596 0x1b9c32c835d0366 0x139c54fc21d044a)))) (q (q (q (w 0x1bdc1e487f10dfa 0x230a550c6eb09a2 0x19dc1fa82f30046 0x1be428085250512) (w 0x1bdc18583c91396 0x1bec26986f509a2 0x8940f582e1153a 0xf243db87b30dd6)) (q (w 0xe941d388c90dfa 0x1bac26886f705c2 0x115c0f5837106ae 0x25623d9caa10dce) (w 0x1f410c8491077e 0xdc411287b30d66 0x1bd418581eb1542 0x1ece22b86eb09a6))) (q (q (w 0x86401183bf11f9 0x1bf43d98a9f091e 0xb841d283a71192 0x1bdc18581eb0792) (w 0x1bac26986f509a2 0x1ecc1df8a488f67 0x1ece54e830b08ae 0x46c37e825d12e1)) (q (w 0x1eac09c827b1526 0xb7c0ce86e5081a 0x1b9c32c81ef03ea 0x874112821b12d6) (w 0x8c014801d0916 0x139437786b3004e 0x114423482f309be 0x7ac1e483bf08ce))))) (q (q (q (q (w 0x1bd426886f70616 0x1bc454e86fb09a6 0x1962206c6eb0f66 0x87411286e70f86) (w 0x8c01485010432 0x272c17986770df2 0xb841f383fb0dfa 0x1bc420684c9098e)) (q (w 0x1bd454e86fb0f66 0x1bac26884d30dee 0x7ae1e481eb0616 0x104a185c39f1311) (w 0xeca1f3c45b102a 0xc92206c41910b2 0x1ece26084bb0676 0x102e20582dd081d))) (q (q (w 0x5c2207c247054d 0x13e23e1c16d014e 0xa9242cc23d0a16 0x5a2461c2a90162) (w 0x4ac0bc497180ce 0x87424d84e29397 0x292611584ee89c7 0x126424d81d30f75)) (q (w 0xcdc1b84a9d8926 0x20a641482cc953f 0x27da550c0ad0011 0x76413b4aa383e6) (w 0x20a613f8828954b 0xb2a553c1b10d05 0x125a554c2b1034e 0xd142234aab8622)))) (q (q (q (w 0x13c2556c5490a8e 0x8ac1324aaf8456 0x8401184989563 0x2ace31284f28047) (w 0x2ad60018007020d 0x2a823dec3db0f79 0x2ade13b82730202 0x13ea31bc6370a75)) (q (w 0xf8c2ae4ab9815e 0x9fc38e455d8a02 0x2af643f89489577 0x2ee09680bb02b5) (w 0x1302096c24b0a61 0xed219dc4bb0676 0x67c32e4abf81d2 0x116a560c71f0d6e))) (q (q (w 0xeec4c54ac3885e 0x13e2562c4f711aa 0x2432096cac5025a 0x201c3144ac581d2) (w 0x85402a89ac958f 0xddc49449ad842e 0xaa446189ac9593 0x18de31b85229597)) (q (w 0x22566c25709f1 0xd042664acf8102 0x2b3a568c4e109ce 0xd7422e4acf80fe) (w 0x28f651e852495a7 0x126256ac9f305e5 0x11cc24a4ad788e6 0x2b6e12982a495b3))))))) (q (q (q (q (q (q (w 0xe2256ec2e30931 0x92c56d4adf8742 0x108421186ae95b7 0x1d9c1f1868295c3) (w 0x2b9644984e695c7 0x1a5a573c24b04f1 0x1382574c7090846 0x75c13c4aeb898e)) (q (w 0x1a84217876895db 0xd743374ae195c2 0x23643a34aef8e92 0x19c4280866c91b3) (w 0x17a62f48a5895e3 0x23c04a834300d1 0x16e632385b895e7 0x2bd60a480ed0315))) (q (q (w 0x1eca57bc0f30011 0x13fc4c74af983ea 0x2206570888095f7 0x103e20780b309f5) (w 0x86257ec44f0711 0x2257fc02303b6 0xb82580c07b00ee 0x8621b2c36506d6)) (q (w 0x2a841b5c01f004a 0xcfc40f84469607 0xb2582c3ab13aa 0xdc2016c301001e) (w 0x16c153437185be 0x2c1e128825b123e 0x2c2610c805703f5 0x190a585c0330239)))) (q (q (q (w 0x270a586c2dd1126 0x2c142a549c3898e 0x127c2704b058a8e 0x2c462468214961f) (w 0x2c4e28a82bf0a8d 0x2c564ad84cf0d89 0x115c3638447074a 0x207c3604b1782ae)) (q (w 0x12944ea8691162e 0x288c1a2851509ce 0x2c5258bcb13098e 0x291c22d4b158f2a) (w 0x9ec33a86b70362 0x14b429783c9142a 0x14b2523c41b0a2a 0x291c360881f07fe))) (q (q (w 0x2c5458b821d09b2 0x2c4c1a284c70d8e 0x1b1a1ffc5151446 0xd8c2a24a23899e) (w 0x1454296454591ca 0x2c5640f85489627 0xdf2511c8c91445 0xcc405e82f907aa)) (q (w 0x56c22e845b0456 0xa6c53980bb02ba 0x16c4409857b100e 0xb242de85bf0b8a) (w 0x1afc34882b10262 0x6c4511841b13aa 0x19d43598b150d82 0x94c148828d0d6e))))) (q (q (q (q (w 0x1b1436186b904f6 0x2ee252851512b6 0x14c205ec4c70a8d 0x1ad428a8b130176) (w 0x207c51140bb87fe 0x1b142948a229627 0x22744e74a23893e 0x1a4417084cb0d6e)) (q (w 0x27543ca83a50d7e 0x1b1458986c11446 0x1ad4252849f0a52 0xffe05d83c907fe) (w 0x1b04273821d148d 0x137c3ca84cb11ca 0x2ee1ff80bb0f2a 0x14542a482530a5d))) (q (q (w 0x105a05dc3ff0176 0xdb417043ff863a 0x1e8e10e87a28a53 0x286a44ec2c30a91) (w 0x108435f49cf87d2 0xb7c1eb89629447 0xf5e239805f064a 0x291e17980050711)) (q (w 0x2c4e17883850011 0x2c4c52382db12d5 0x17c1eb84fd0c82 0x258a1ebc473096e) (w 0xcec16e82ed1402 0x13da25bc47307ae 0xc179837f0a22 0xcec25b82e1064a)))) (q (q (q (w 0x13021ebc47307ae 0x12de23983d703ee 0x28062398b1312c5 0x27ac589c4d90431) (w 0xbcc24784730046 0x11cc25b8a0112b2 0xf6c30f43d787ae 0x187c13a86b29403)) (q (w 0x2a4090867507b6 0x95c1b980b514ea 0x244c584ff12c6 0xc244f986bd096e) (w 0xb7418282ed05de 0xbbe23986cb07ae 0xbbc239812d0a16 0x132425082e085df))) (q (q (w 0x12de0ed800887af 0x187e27b84f9016a 0x14441eb4b158a16 0x1ebc23984990c3e) (w 0x5aa58bc1f705de 0x106c21086911002 0x200620c84130262 0x17dc3d488cb0a45)) (q (w 0x1af450086751002 0x241c280b30d7e 0x9d435981db0fa6 0x258c366837314ea) (w 0x96c12b825d0a1e 0x187c36584ff04a2 0x126c2398499162a 0xc5c0fb82ef0f5e)))))) (q (q (q (q (q (w 0x22fc30fcb1713d6 0x1740b7480188e6 0x1a440ed800900a6 0x93c35a86bf12fe) (w 0x112c320823d049a 0x126440086cd07ae 0x130418b82ef0f5e 0x11cc30f84bb0986)) (q (w 0xf5c11f864080a7 0x187c25d82ef0f5e 0x19e2029c05308e6 0x19da0b7c71307b6) (w 0x1a12177c6fb07b6 0x1dca30fc3d307b6 0x187e30f868d07aa 0x1d643a783e30d01))) (q (q (w 0xc743c648018c3e 0x19fc1ea873a92ff 0x2c5e1288272962b 0x1dc258cc8050a75) (w 0x85258dc68b07aa 0x7dc3f4405780ae 0x15e02b82188fd3 0x152c027834700cd)) (q (w 0x2af258ec16b02e2 0x14d4568852f074e 0x296452a84f2957b 0x63c5194b1f86ee) (w 0x2c8603f887a9467 0x524591c23b054d 0xaa40f98aa0964b 0x167c2ed4b27854e)))) (q (q (q (w 0x195c0d986c08bb7 0x7d448f47dd8fba 0xcdc1a084be9653 0x6600c80349657) (w 0xb82596c0c90249 0x6ac40e4b2f8a32 0xc54092481d8562 0x1022598c4a70622)) (q (w 0xc2a599c2db05be 0x1f74560430b877a 0xb60f1802c877b 0xdf20f1c10315d9) (w 0x91c207437d85a6 0x103e16d8a04848f 0x43a3eec1b1151d 0x159c039410f8262))) (q (q (w 0x75c5044a058aa2 0x296c28087c6951f 0x1ebc23989568f8f 0x2656001899492af) (w 0x2b063a5835d0ce1 0x2bb632a835d0d39 0x2402584cb090429 0xcdc1924b3581fa)) (q (w 0x1d2c1738786966f 0x2cee0ec887c9673 0x2cf607e824504f1 0x26b259fc1a50d31) (w 0x16c0c54b4180b6 0x22b25a1c07f042e 0x127c2974b459036 0x2adc0eb8008968f))))) (q (q (q (q (w 0x2d2e12d852e9693 0x2d36297825104e9 0x1d3a56acad50931 0x2d3e3b8875d14b2) (w 0x2d463ab85010eb5 0x4825a9c9c30e51 0x31606280b7073e 0x5325aac1f51595)) (q (w 0x206c29e4b578156 0x2ac153481b9382 0x2d6e07d827496b3 0x13b25aec4b509c1) (w 0x10a44d04b5f86ee 0x10a43b34b618256 0x140437d4b638d5a 0xaa402e814c96cb))) (q (q (w 0x36452c48c39186 0xbbe17786ec96cf 0xa925b4c07b0435 0x9413a4b6b8486) (w 0x225b6c243140e 0xab41524b6f80aa 0x29625b9c22716e3 0xbc424b4b7587b6)) (q (w 0x7c13b4b7788ea 0x2ac13a4b798042 0x2dbe00f8b6e96f7 0x9ca5bec0ff04e9) (w 0x8d413a4b7f83b2 0x201640288ac9703 0x2bee20a8afb0a79 0x1b245c1c0530d8d)))) (q (q (q (w 0xf6c06e87ba970b 0x76456a47bb8506 0x2e261158266970f 0xa9a58ccb1909dd) (w 0x203c4564b8b857e 0x2e3e09486a0971b 0x16125c8c1790fb2 0x2e562778b938c4e)) (q (w 0x2e3a5cbc5070a5d 0xc744814b8f8272 0x74c0f782149733 0x3a406b86809737) (w 0x5ac0278066973b 0x7ec10b406782e2 0x4c409c8690973f 0x2e8e09586969743))) (q (q (w 0x19e435a80d90e09 0x19dc06c86ec974b 0x3a41344b9d973a 0x2ea60948a32974f) (w 0xb225d5c23d13dd 0x7c25d6c27f0332 0x2ebe14c829b008e 0x9161228ab904e9)) (q (w 0x2ae607880f90011 0x96c5838b590011 0x95c1398275004a 0x130c42a4b0784a2) (w 0x2ec62fa89c096b3 0x2aba5d9c3a70a35 0x104429e4aaf86ee 0x1894323829b09e2))))))))) (q (q (q (q (q (q (q (q (w 0x186c26244118b66 0xccc262c1f10b3e 0xa6429e80470406 0x19442b086450536) (w 0xacc2778b190c56 0x1a7c21e83fa8b3f 0x66436243f187e2 0x10a440d461b8d0e)) (q (w 0x90c27d481b8576 0x2ed603e893e9633 0x11525dbca63082d 0x134439d4bb982e6) (w 0x21e25dec7551777 0x171c4ed4bbf8906 0x2f0e21585ce9783 0x2f16216842b0ba9))) (q (q (w 0x2f0a49bc3e1126d 0x73c0ea4bc3885a 0x8ac5588013175e 0x73e2d881511712) (w 0x29225d7c1450011 0xb1a524c75716a2 0x165c0ea480f901e 0x165e0fb821683ab)) (q (w 0x1dc43d4bc7916e 0x2f260118ad490f7 0x1d4a5e5c47310f1 0x8625e6c755099e) (w 0xa625e7cb7903ae 0x19440514bd18c76 0xf741f08421085a 0xb2452e88890b7a)))) (q (q (q (w 0x1d545e584f88147 0x16c441e864a97a7 0x96c5dd8bd297ab 0xd5c26484e497af) (w 0x14c41e48a150f6e 0x1fbc165883d043a 0x1a042db88070342 0xa642d885bd175a)) (q (w 0x2f66376871b0566 0x109c10482ff0c31 0x14ec2928523084a 0x20f45a888ad0fca) (w 0x21e43a68b470eb2 0x1ea429b87510e5a 0x16c432285bd0b6a 0x1bb43ab822b0532))) (q (q (w 0x14c25edc71b0566 0x217c2974bdd8806 0x1c6c3f7883d099e 0x5a41f8811e97bf) (w 0x1d3a1f8c157037e 0x16c08483f117be 0x7ec001800700a2 0x2eb43408bdb0952)) (q (w 0x8ac14c85b10b7a 0x94c12c8bd70eae 0x14dc37682c504b6 0x1af4382871b0566) (w 0x440bd42c583de 0xa7409980e504d2 0x2f142c081510b62 0xb2444483e10b7a))))) (q (q (q (q (w 0x1cb43ac883d104a 0xacc37686d50ea2 0x13fc285871b0342 0x185a008c1ef17a6) (w 0x82421683f18b1a 0xb2c27f853b0a7a 0x9f42de864517b2 0xa643f785b104f6)) (q (w 0x68400887570456 0xacc37686d50ea2 0x463aa81ef0e36 0xb2420d818d02d5) (w 0x16c42fc85bd082a 0x206c14e869f0b6e 0x2bf43a680b30272 0x13922c6c3730566))) (q (q (w 0x16344f4461787ae 0x20f43aa81ef10f2 0x1c6c285851104ba 0x1d3c5e984ff0d7a) (w 0x1252008c6bd0022 0x2d44291846f0936 0x2ac43ac81d31492 0x14dc5ed827b0522)) (q (w 0x16d431385ab0f52 0x16c42de8bad0d02 0xacc3ab822b0532 0x146a2c6c6ed0e36) (w 0x25644b582df10be 0x183c2e782f70906 0x11c41c884c30666 0x13c429d853d08de)))) (q (q (q (w 0x120c2c684ff09de 0x16c4313864510f2 0x1d5c11582990b6a 0x1bb43a8872d0022) (w 0x1af438d82b30a6e 0x2b42008c75503de 0x421c8c48310be 0x4638282c51776)) (q (w 0xe44162c20d0929 0x1f921c8c75310be 0xc0c2e384e7043a 0xf5c29d87af0c9e) (w 0x13e432084ff05c2 0x215423984c30992 0x20f443c851b8566 0x142c096458d8e36))) (q (q (w 0x21e45e2c473025b 0x18422c6c7550b1a 0x292400984710266 0x19442d18b890536) (w 0x1b5439681510b62 0x1d5c11582b30a6e 0xbfc19986189493 0x22b429d8209072a)) (q (w 0x19143f285250a46 0x2d4452485bd0c6a 0x1d443968759107a 0x1d5c38d82b30a6e) (w 0xdec27943338dda 0x1254099846f0bc6 0xa6c0e9801301be 0x16c432882651712)))))) (q (q (q (q (q (w 0x10ac21085bd02a2 0xacc0d088870592 0x167a1bdc49f0456 0x286427f895908de) (w 0xdec3a783f912b6 0x1d5436a872d093e 0x73a1bdc7570456 0x11c2ab85990b3a)) (q (w 0xdee1bd8878839f 0x68444384210e99 0x217c29a43958566 0x1a041ca874f0806) (w 0xccc1bd827b04fe 0x1bb438d88790906 0x2eec2c686bd0667 0x62a008c7050022))) (q (q (w 0x222428d818d0426 0x14057842115aa 0x13fc1c480b30e9e 0x190427e84510e9a) (w 0xacc43c847309f2 0xe56509853486f7 0x21e4269847310be 0xdec13d883d0e76)) (q (w 0x4c0e7437b8e36 0x2ac414d82990142 0x16f40a885b11712 0x221a009c22b0592) (w 0x11443a6874f0842 0x1b543968013107a 0x120c38d82b30dda 0x73e2d58ab08143)))) (q (q (q (w 0x86414c81d30b6a 0x2ed403e822503de 0x11443a781b30cc6 0x146e3ab822b0566) (w 0x89450a84c9161d 0x6cc42f86630a6a 0x9fc34084510e9e 0x28428d827b107a)) (q (w 0xdec3ab88790906 0x2eec38d86ed0eaa 0x3b409f818a8143 0x13f4320838886f7) (w 0x4405087048b1b 0x134426980128023 0x108444388788027 0xdf2050c2b30e9a))) (q (q (w 0x2604449459985f2 0x215c57d459f922a 0x1ac54345e38c8e 0x29260bc829d110f) (w 0x2922543c06b0431 0x24b257dc5890ac2 0xd440228329095a 0x117429f80df01ca)) (q (w 0x19143cf87d9124e 0x16c42c385f9100e 0x108409c829b0b6e 0x7bc0e988a097a7) (w 0x1d52450c2170432 0x20640be4bd789a2 0x2f6e214874c97b3 0x198a5efc4510e9d))))) (q (q (q (q (w 0x4cc2ea4be180fa 0x394216842b0602 0x1fe422e845f0116 0x198c39d806f06ba) (w 0x1cb40df81bd0e9e 0x15a437686d50ea2 0xb2c2e288070b86 0x4a434f871b0566)) (q (w 0x92c1848b2c8267 0x136450987af12ae 0x13443aa885508e6 0x7bc099873b10f2) (w 0xa6c094869f0532 0x87416585bd0b62 0x4ce113871b0566 0x2e74180c27f04cd))) (q (q (w 0x16f40a881330d02 0xacc11386ed0596 0x198a099c21d0e36 0x4cc0ce842b844a) (w 0x4ce38280110e36 0x4cc199cbbb0665 0x1d32099c6bd0e0a 0x89c37686d517a6)) (q (w 0x1c1438d82b30022 0x2f8e037873a97a7 0x4e414d859f17a9 0x2f4c3a788790e9a) (w 0x1c6c1598011044e 0xc0c2734bd38e0a 0x2b540e985a297ab 0x16d457f87590b56)))) (q (q (q (w 0x2ef414d84730b3e 0x1d3c43c874d0272 0x1c6c15986ed0342 0x89c35e813317a6) (w 0x1c1419987050022 0x3942a641338d7a 0x7bc5ac87548667 0x191c14c8a4d0a7e)) (q (w 0xb242de85bf0b62 0xacc0508879107a 0x2f7c3a684210e36 0x6c00440a1844e) (w 0x93c0c5811b0282 0x228410c824b01a2 0x198c03e822506f6 0x6c40d9869f0d02))) (q (q (w 0xacc11386ed0356 0x4cc050818d0e36 0x4cc5ef87050022 0x20f428d80128143) (w 0x92c39d8879168e 0x1cb4050875704a2 0xacc00886ed0daa 0x4609987050e36)) (q (w 0x4e2c085b11491 0x151c050c4c71779 0x146e40582cc8267 0x167e00880a10eb5) (w 0x13ea405c4ff112d 0x139a44bc81313c2 0x151a450c315061e 0x1d6c161850f0b3e))))))) (q (q (q (q (q (q (w 0x2f8c331459f8022 0x16040bc86bd044a 0x1c6c15882cb0b7a 0x87435e869f0252) (w 0x188a4f0c7050b3e 0x96408f811b0036 0x17d448d401b84a6 0x4e00985bc9237)) (q (w 0x1392524c02103bd 0x285426388c9067e 0x214c24f853108ea 0x9ec41e8b970a0e) (w 0x214c00982c890a7 0x4a415880110eb6 0x278438d87050d3e 0x263a009c6bd0b3e))) (q (q (w 0xb0c3ad459f8a0e 0xf7c1be48538022 0x1054133845b0452 0xca442b85ab0c02) (w 0x27e42c185850b02 0xbdc09c879f1206 0x152420d89d50e9a 0x13a438287510a1e)) (q (w 0x443ad874f10a6 0x1c6c340827f173a 0x214c53643df8dda 0x1af43ad83df087e) (w 0x2eb21efc0110026 0x4a451985810b7a 0x1a041ef869f0562 0x1c6c37687050026)))) (q (q (q (w 0xcc04a40138d7a 0x214e1618a6c87bf 0x14124c7c42314e5 0x270c3aa43938726) (w 0x1d6c39d850589a2 0x2936064825e93c3 0x14d25acc41f08b9 0x444f04b97942a)) (q (w 0x2f4e5cd829893c3 0x89c11580130ead 0x2ea2009c6ed0e0a 0x172a2e9c1290ba6) (w 0x1145d4c38f0652 0x116c22e80df01ca 0x1e7c3ec895f082a 0x16dc2c385f9100e))) (q (q (w 0xbdc3a781390536 0x1cb44ea843f0e9a 0x106c35e86d50ea2 0x223e094888e97c7) (w 0x37c072803b0a99 0x154c094892502f2 0x15f42c3815d040e 0xb2413e829b0b6e)) (q (w 0x1b543a8872d0596 0x4a420d871b0dda 0x1bb45f1869f111e 0x10c5d4488f8d7a) (w 0x116c22e80df01ca 0x5e414f895f082a 0x16c4409880702ee 0x4e42de85c50b02))))) (q (q (q (q (w 0xa7c40b895e9753 0x3942a68043008a 0x4e40bb817901be 0x116c1ba83e497c7) (w 0x160442b8601082a 0x16543ab8be30b06 0x10142a981d10b9a 0x9ec41e828104fa)) (q (w 0x1bb436a87510e5a 0x1c6c09c82f70216 0x6f41b683de8b9b 0x1ac2a982210cc6) (w 0x1d44396817917c6 0xf7e10e81390daa 0x7c4110831d06c1 0x163c2ce81d10bbe))) (q (q (w 0x12c1c783290b9e 0x257c20a845b08ba 0x16cc42b8601053e 0xb341ef85830b02) (w 0x1d3c09c8ba90b9a 0x275421f874d05ee 0x223c15782b10d3e 0x1bb436a87510e5a)) (q (w 0x74620d86bd0e36 0x116c157838f05d5 0xb34194841504c6 0x215c2d58601175a) (w 0x16142c08ba913f2 0x4e43cf89030b06 0x10fc3a682f70e9e 0x1b543a8872d13aa)))) (q (q (q (w 0x174a131c27f0836 0x2e74131869f0562 0x4c4f081d10d02 0x443ad86ed0e0a) (w 0x1412009c6bd0e36 0x1d6c0c9869f087e 0x6843a7873b0022 0x4e38d86bd0026)) (q (w 0x2272050c0a10a95 0x6cc5ef41d18a2a 0xbae27f88c884c7 0xdf21efc4231039) (w 0x2f4c558437d8632 0x8ac0a885b10a0b 0x173628385488b3b 0x24dc114838f06f9))) (q (q (w 0xa6c4c7841708b6 0x16c4409859d100e 0x20f416485bd0b8a 0xac437687510eb2) (w 0x8a638d81ab0846 0xdf62de85b111a1 0x98e131835d0a35 0x1d3c1c7c21d0856)) (q (w 0x279c2638bd68a37 0x146e20d89d50a36 0x1a7c47d838f0451 0x443ad883d0a36) (w 0x1cec4f0841b0e36 0x4c3a684510e9e 0x284413142298e0a 0x129411286630a2a)))))) (q (q (q (q (q (w 0x98e20d89d5043a 0x1a7c40e835d0855 0x98e20d821d04c6 0x21fc4f385410a59) (w 0x167a1c7c9d5094a 0xa6c4c78757044e 0x10ae2d8881311a2 0xe6419882070c19)) (q (w 0x57422e845b04fa 0x180416482cb02b6 0x6ac21585bd0af2 0xe3c34f88fb0562) (w 0x1d343a7822904c6 0x278420d84510e76 0x1d44396871b0026 0x1d6c37687050daa))) (q (q (w 0x24ec27240118022 0x8a62b088d08027 0x1edc261835712ed 0x14d427f83c90a76) (w 0x98e3a9885f168e 0x1edc27f83c912b5 0x139c26183570a76 0xcc63a9885f161e)) (q (w 0x1d4c42f8abd161d 0x21fc1a282e0871f 0x37c199442b89ca 0x11661f084588667) (w 0xe4e277839309e5 0x156c2c9863108e2 0x202c24a451b8aa6 0x234a2c9c47309f2)))) (q (q (q (w 0x131c272459d920e 0x174e5ce86bc8b3f 0x154a215c3a50855 0x4e42f1460d8666) (w 0x7642c946318842 0x21922c9c01110f2 0x21e40ec84731792 0x164c11387ef03de)) (q (w 0x68416485c10f52 0x44382874f0566 0x2a922c9c759177a 0x21e436ac1d915ce) (w 0x1a0440ec0f51017 0x1d3c38282b30fba 0x1d343a784210022 0x1d6c3ac85930d7a))) (q (q (w 0x12ac24284708b27 0x2f0c29d85230c1e 0x17041f086470f52 0x222452e80a30b7e) (w 0x2972051c1a10592 0x1d3c34088010362 0x207400844858eb2 0xacc3ab80a30d7a)) (q (w 0x1cb43a887050e9e 0x164c3ab8b51090a 0x1d64382875b0566 0x12162398ad48147) (w 0x764552875501ee 0x4439d887909a2 0x1d64144868104f6 0x2a9443c44ab8146))))) (q (q (q (q (w 0x2bea2c9c01101ea 0x22b4408864f043a 0x68415984210272 0x1d5c382874f0e9a) (w 0x164c35e48118eb2 0xa2434084ab1022 0x1d6c3ac80a304f6 0x4e441586308147)) (q (w 0x1d5423987f28957 0x21e426984d110be 0x164e00880a30e76 0xf962c785ef07c9) (w 0x2d221b3c3670a51 0x2efc13145298282 0x16fc2e28647100e 0x1d3c10e82cb051a))) (q (q (w 0x28c382875b0566 0x2efc19842638022 0x16fc2e28647100e 0xe3a198c2b30e9e) (w 0xcc4164827b177e 0x1c143ad82b304c6 0x76443c42638146 0xa3459a8b4911e2)) (q (w 0x2192198c0110146 0x2b3c26787530722 0x44051828d166a 0xcc42c984790eaa) (w 0x2192131c2630d7a 0x2c0a198c06b03de 0x764552827300ae 0x98e131871a871f)))) (q (q (q (w 0x1f41bd85290315 0x1a04331828f01ea 0x6c40d986bd0d3e 0x98c0c681a10356) (w 0x1d3c38d80110146 0x1f64198829c8147 0x2ee435e42638272 0x1e7c3ea829a8663)) (q (w 0xb2c2de85810b62 0x94c2a343918272 0x164e263852984ae 0x13ec13a83a11311) (w 0x2ef22f7c2390a1e 0x11dc45f46318b26 0x17bc47881f703b2 0x2ef459a89c31692))) (q (q (w 0x28c19886310022 0xcc61b688d28147 0x148c29383970a05 0x12841b684e6872f) (w 0xcc619889d686db 0x140e126825304e5 0x11cc11c8acd16fd 0x9e447889828bdf)) (q (w 0x104413182270d7a 0x16fc00881d90e0a 0x98e2de85b10b02 0xb2410e827b071d) (w 0x1d32208c2b3143e 0x17bc3ab8b5104c6 0x2ef400887590eb6 0x1d6c15988790822)))))))) (q (q (q (q (q (q (q (w 0x98e008871b0e0a 0x127c1fc828d0a69 0x4413180a310f2 0x3444054263977a) (w 0x1d3400885810f3e 0xe3c43c45ef8e0a 0xb2410e827b0022 0x1c6c2f785bd0596)) (q (w 0x17be05184510d7a 0xac434f843f0141 0x98c051871b0e0a 0x129a050c5ef055a) (w 0x139c04b8119071e 0xfec2008065044a 0x1a7c0c680110806 0xdbc0cc86810326))) (q (q (w 0x114435e819d0cc6 0x46605180a10e36 0xb84019828b1659 0x4642368439087a) (w 0x1a7c331868106de 0x1af40c9819d0332 0x634051801108a2 0x1382050c71b0142)) (q (w 0x13443a440a3957a 0xa0416441198f16 0x1e24268874684c7 0x1c642688722894f) (w 0x1e4c21087668bdf 0x1f561ae87488c63 0x1d22405c37709e1 0x7cc4fe481180de)))) (q (q (q (w 0x11741e987d4903b 0x1dc49f47d588b6 0x5e2447c1f310bf 0xb4c1dc48fb8f2e) (w 0x74c10c4907859e 0xb3249dc21d00d6 0x253213ec27d0442 0x14f241dc0e91076)) (q (w 0xaec34e49898842 0x27860598a1a93af 0x13443c384730f19 0x7d43c649f989a6) (w 0x14c43349fd89a2 0x7d44fb405390d2 0x2af61a6845e9423 0x245a57dc1f516d1))) (q (q (w 0x2c0e17283d106b6 0x24524a3c49f128d 0xf4c3374b49844a 0x294a3eac7d508b6) (w 0x294a5b4c6ad15da 0x2da421787931582 0xc5401a47d58faa 0x2da61bb89c094a7)) (q (w 0x5960b2815f054d 0x1cf25d4c251168d 0x116c22f842106ba 0xe9418884089773) (w 0x19da5dfc5310a5e 0x19ea53cc8a514f2 0x1a22452c8a511ba 0x37433a48dd89a2))))) (q (q (q (q (w 0x19925e1c3b1173a 0xa442984bd386ba 0x108c1434bd78a2a 0x177c1b042878c42) (w 0x177e145827486c3 0x19625efc3570b3d 0x19925f1c66f0502 0x1b325f2c6710842)) (q (w 0xaf44ef4a239446 0x246e48d89ca93bf 0x177a5f3c4d10e69 0x18ec5574be9846a) (w 0xa044f8463b91a2 0x127c3b049f187a6 0x1cf4098869c97d7 0x120423e852097db))) (q (q (w 0x167c4f38a9e97df 0x14d254fc4c7097e 0x3a43774bf1893e 0x25142f64bf38e9a) (w 0x2fd65b68008928b 0x5525fbc147175d 0x4925fcc003000a 0x32408d4bfb806a)) (q (w 0x324161816a97fb 0x300612185de97ff 0x1952601c46f15b9 0x151a602c1ab0366) (w 0x3bc0044c0784a2 0xd6e1ad84589813 0x1166148850b0a61 0x62a4b2c4c912c9)))) (q (q (q (w 0x2c12605c0f300f2 0x2bac2cf84c7061a 0x303615e869c861b 0x303e37582810e91) (w 0x30461fe80cb023d 0x13ca609c1ab0d39 0x1d8a60ac22b06ee 0x155a60bc78d0842)) (q (w 0x2b722abc13b027a 0x16240be4add83a6 0x65434c4c198c56 0x307626589769837) (w 0x307e211880d1395 0x13e2610c0250239 0x11cc611c24d04b6 0x16e62dc84e4984b))) (q (q (w 0x532143c195050d 0x15220a6c2a70c0e 0x66c33d4c27977e 0x6c433a4c298342) (w 0xf8c3a44c2b8342 0xf8c3294c2d8cfe 0x1174616835d0cde 0xa345324c2f88b6)) (q (w 0x30ce27f880a9863 0xf8e34783e30f25 0x117c22d84211581 0x30bc21083e2986b) (w 0xf543434c37986a 0x30ee50d895c9873 0x1d6c3ac8b510a79 0x5e42fa83fe987b)))))) (q (q (q (q (q (w 0x310600f88f2987f 0x2f943b48ae31771 0x1da2571cc2f186e 0x97a5dcc7150272) (w 0xcfc2224c37819e 0x40e08180089887 0x1c1a574cae90e0d 0x2402622c6970256)) (q (w 0x1e7c350490181de 0xc3c01b4925924a 0x2b8a623c08f0126 0x9845e14c498c02) (w 0xdee0da837a9787 0x18625a6c28d1699 0x11fc1f8461988fe 0x11fe23984f687e3))) (q (q (w 0x307a27bc0ab16dd 0xb741b84b6f832a 0x307e09883ec86e3 0x1a5a625c16f0e09) (w 0x1a22626c7070852 0x1c22627c75507b6 0x8ba382c70507a6 0x2b408240018002)) (q (w 0x2a163238a84845f 0x31463b684d30e7d 0xd2629c4d30e95 0x134c33448a19142) (w 0x1bc4304c5580de 0x19c4347874b1672 0x19ba59cc75b0d9a 0x10843b04c57832e)))) (q (q (q (w 0xa6c4c88a7298b3 0xa6a4c8c5b11026 0x1d0a62dc2b70252 0x314c3c34c5d89a2) (w 0x1c16382871298a7 0x1ada62fc0770b2d 0x1972630cc291856 0x108c2f441af835e)) (q (w 0x3196144868a98c7 0x1ada633c1af0cf5 0xdfc27d4c1b9836 0x31ae0de816698d3) (w 0x31b60d581a10d21 0x68435d4c1b9836 0x6843624c6f8e32 0x188c08d4c718e42))) (q (q (w 0x2ebc60d4623823e 0x31d6019809098e7 0x13ca63bc2af0ab5 0x1cf20e6c1cb039a) (w 0x1d1263cc76109a6 0x1e0263dc4cf09a6 0xb2262ecc7b18ba 0x18cc1704c7b840a)) (q (w 0x1c3426987028c67 0x31fe269867e98fb 0x32063c184d30e8d 0x2222641c3390649) (w 0x19243ec4c858566 0x2236280888c990f 0x2a4205ac0b512a1 0x1604624495184a2))))) (q (q (q (q (w 0x1ca421786989523 0x1a9c269869c885f 0x2c405984fc9893 0x6cc0d886529913) (w 0x1b1c1ff86ba9917 0x306c0a38c72991b 0x323e225844498e7 0x301434c81a90cb9)) (q (w 0x1e142698748980b 0x16cc15984aa9923 0xb243e2829a9927 0x2aa23e2c5c50b6e) (w 0x66433f48a7914e 0x14362868c68992b 0xbd2634c38509f9 0x9ec5c44c97860e))) (q (q (w 0x174e5e185d29933 0x326e15d85011111 0x327608e82550245 0x1c3a64fc2b3176d) (w 0x1b9a650c70309a2 0x13443a54ca3914a 0x64c32a4ca58f1a 0x13443544ca7833a)) (q (w 0x1052655c69d1953 0x1bc3384cad8272 0x1e7c2fa8cac995f 0x32c615987dc8beb) (w 0x1d8a621c3711885 0x31bc39f4cb389a2 0x1dbc0d0872298df 0x32de0d0871c996b)))) (q (q (q (w 0x198265cc4d11969 0x32ee39f87190366 0x32f633281b30e39 0x1f1265fc1b30cd5) (w 0x32dc35f4cc18bf2 0x330e65a86c6996f 0x1dba662c5c7143d 0x64c3504cc789a2)) (q (w 0x63c35b4cc98d7e 0x19ca665c6990cf6 0xadc5db4ccd8332 0x2a9c38e4bb78262) (w 0x1c8c0d88688954f 0x17ce2f982cc999f 0x1e62668c2831539 0x2eb65d68cd381ae))) (q (q (w 0x178a66ac4d30ec1 0x134c3c3482b9056 0xb6c16e844499af 0x32fe65f876e99b3) (w 0x199a66dc50b12b5 0x322e6458685035a 0x33763b184d10e79 0x180c2e3864711cd)) (q (w 0xacc1ae845d0c16 0x1cf43ae871d0cca 0x337e2df8a1c91cf 0x1cfc6078ce19926) (w 0x324c2c1897899c7 0x4e4268876f0cd6 0x16fc5278b0899cb 0x1cfc6718c9303b2))))))) (q (q (q (q (q (q (w 0x31742f7899b19ca 0x310c1de88e700a6 0x113c22982950836 0xcfc1d0844491cf) (w 0x13fc26184e509f6 0x14f429f8225044e 0x204c2b086450536 0x32d409c83ff0bf6)) (q (w 0x127c56843ff8836 0x324c1408cde8a7b 0x13443b786f70f16 0x7bc4544a4f99c6) (w 0xe3c0ec827b042a 0x4e41598c5d149e 0x22a41ff8c6e9153 0x8942f782b300a6))) (q (q (w 0x3174112853d19ba 0xffe229844f11ce 0x27d42398345191d 0x8742dc86028a7b) (w 0x195c1ae8a7d08ba 0x16e615986c10d76 0xe841d5856114ad 0xd1429f84450c9e)) (q (w 0x20aa454c41b0986 0x287c2de85bf0b62 0x4e445484e5043a 0xacc20d8c430b72) (w 0xd7440689788b73 0x182619f86089057 0x324c45486030025 0x89409c841b0566)))) (q (q (q (w 0x21dc63c81a10b72 0xffc29e886718a2 0x32b2009c44f08a6 0x238a1ffc13914c6) (w 0x335a2dcc33f068a 0x1d2c2278ca50a7a 0x32b443440138026 0x12ae2d984aa9153)) (q (w 0x64c66648e78b06 0x1aec0ce8660949f 0x333c3b74a578e32 0x323e158864a94c7) (w 0x1c7c35181930d81 0x331c39f4c939836 0x26c1cc8598998f 0x56c492845d08b6))) (q (q (w 0x16dc2be8587100e 0x105c259831b053a 0x221a04dcba11152 0xb2c5c8829d043a) (w 0x17ec2e385890ac2 0x1a743a282b10136 0x1bda04dcba10e82 0xb2413d8281071e)) (q (w 0xb841d589910b7a 0xac4112836d0c12 0x20ac354878b0cd6 0x14c663809b09a2) (w 0x2e84274841b0bde 0x3174229844f0762 0xc6e41781768137 0x11742b3808700e5))))) (q (q (q (q (w 0x18042a882cd0fb2 0x204c01c85c70b12 0xe1465680090bf6 0x37c07283c706e6) (w 0x1bac0ed831b01a2 0x4e4369872b181e 0x125c43181d30d76 0x1cfc22982ed0942)) (q (w 0x1c644ea8c5d089e 0xe604d80130836 0x2754039c22506d9 0x134409c882b0cd6) (w 0xe404d801300a6 0x106c2278453198e 0x1cc1de403998ba 0x279a043c453089e))) (q (q (w 0x21c62e4399844a 0xe4649801313aa 0xe666e844f08a6 0x111a043c4c713cd) (w 0x27d4239834513da 0x159e0098c510aa3 0x159c4ea89e518a1 0x159e01c8013089e)) (q (w 0x25a22ccc2db147d 0x143422e82ad044e 0x238c2238357160a 0x166420d84c70b72) (w 0x115c2a88ba108ae 0x15442298c790026 0x2762417c4570026 0x159c41784c70a1e)))) (q (q (q (w 0xe622b3c0130072 0x11041708399898e 0x114c1de8c930886 0x4c01c8567089e) (w 0x322c633871e8073 0x221e283895a8acf 0x221c23a824b09f1 0x4c01c85070b2a)) (q (w 0x22a62c98594910f 0xe60098039110e 0x13ea40cc819053d 0x2e8414d48878a82) (w 0x2766609871892d3 0x27b62cc85510b71 0xe9422380130136 0x114c01c84611926))) (q (q (w 0x1d744178cb28137 0x114c649809b0e7a 0x331a04dc03908c2 0x29e4166482f93f6) (w 0x13ec11c85ef147f 0x10ac26f821d0a82 0x182c2e383110f2a 0x20bc1e48c6108b6)) (q (w 0x26c4ea844307ea 0xe423084530776 0x27544fd841b0026 0x26e01c80130136) (w 0x13ea188c1311321 0x2ab4283824d0776 0xfbc0098507074a 0xfcc4ea80390136)))))) (q (q (q (q (q (w 0x4e00980390136 0x1a4201cc44f0891 0x332c52786750346 0xfbe4eb874a8137) (w 0x112635781930e51 0x592417c2890d05 0x297a4c8cca1047a 0x4c4c849d7903a)) (q (w 0x4c65049918072 0x2b8c61688bc93f7 0x8742f948bd8e92 0x5c1b98219082a) (w 0x76c07c811d078e 0x5140b0800905e2 0x51620d8127028e 0x30340a3c23d054d))) (q (q (w 0x126c45e814502c3 0x24ec0bd414582ae 0x16242d78269059a 0x182c06b85f38b8e) (w 0x247245ecae30cfe 0x113c6218c0f028a 0x87c30641458072 0x162413e82cd02f6)) (q (w 0x117409b860b0b8e 0xa041ae806f1056 0x1de43c5866b0dee 0x18362688be70dba) (w 0x1ea416684e30a4d 0xd1430586050b8e 0x22f41e483f5186a 0x1d2460786eb028a)))) (q (q (q (w 0x17bc0298cc70c1a 0x26444fd84530836 0x2b6a0a2c44f1886 0x281c07f800903e6) (w 0x90c0ec81e304f2 0x310c4cd89fb028a 0x76c47c4145889e 0x2fdc15e89d689c7)) (q (w 0x514306c22509c6 0xef20a2c03913f6 0x27ec22981450c1a 0xe666e8039089e) (w 0x2dac51a805b175d 0xe601c8c5c828b 0x183617881db0931 0x22f640e8baf13ad))) (q (q (w 0xe4227853d18f9 0xab4565453d8026 0x213a47cc2c9043a 0x28da19cc3450672) (w 0xce422283a10756 0xe629e8039089e 0x14f61d083ab1631 0x196a48ec3a11471)) (q (w 0x9fc5e0493b80de 0x2ab433c860b055a 0xf241d283f708b6 0x1c2434b81ab0836) (w 0x275e4f680389323 0xeac286824d0179 0x113c01c89d7088e 0xe6432d43ab93f6))))) (q (q (q (q (w 0x1714403845d06ba 0x1c24043821d059a 0x275422986b50342 0x106c37f82810756) (w 0x1b944fd87030072 0x4c22787090e26 0x141c4c888a88733 0xfa43fe49918dfe)) (q (w 0x264422189d50ffb 0x27ec1cc85070dca 0xe6601c8013089e 0x264634c891b0e45) (w 0x170431687a9072d 0xf741f082cd05b2 0x137c3d5821d0936 0xc9c19f83450c12))) (q (q (w 0xe5e395874105b3 0x18b6223823d0a19 0x1c643a48c0f072e 0x324c29b84e90e7e) (w 0x113c1cc803908a6 0x143444787e0872f 0x8942718609088e 0x1aa4095882b0cd6)) (q (w 0x106c0298cc709a2 0x114c649803908a6 0xe5e1cb844f0732 0x18b43af872f05b1) (w 0x1d9c38e875d0502 0x13a42298c93072e 0x113c1cc80390a6e 0x154216ccc5d14ee)))) (q (q (q (w 0x195a1cbc039089e 0x317a286c691034e 0xdc41928551844a 0x111c26388e3109e) (w 0x18b601c859913da 0xe623f0c8f90599 0x113c16c83970c5a 0xe5e4ec873e85b3)) (q (w 0x18b63b981a10d95 0x223e37881a10d65 0x76c30684a116ed 0x275462e82c1117a) (w 0x23e601c82d90732 0x27fc19284c7109d 0xe64160844311f2 0x14a216cc03905b2))) (q (w 0x2ab247ccbab096a 0x113c283891d057e 0xe6601c82d90732 0x275428384430ff9) (w 0xb6601c82d90732 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602532670644250820614),(8,117660227911766),(9,133605495595067),(10,1282437145588709876344517400990511179273355296),(12,109961297395849),(13,6973621448971180490896),(17,127008760782983),(22,1188999232510689289),(28,138554774364375),(41,16308748318),(43,11812520075),(51,66498447197151379519078544),(57,15503794321),(58,5866758253904959512715),(67,139103993143472),(77,86871888822305),(80,14362820694),(81,1135044010865787056),(90,116010826260627),(93,139104932315166),(94,139104597401788),(98,527418073891008798754985894024),(129,968374535333232778),(135,58654213782778251633642296189116481565),(140,16644915320),(150,16712098018),(153,1139544860506161238),(162,8965964399369407144070),(163,133603280773274),(166,6936818042712249041042),(167,102265185861787),(168,3383607),(176,1094477524123631644),(178,995398333932773533),(183,9150422813659485626426),(186,299598114081900267279946555406),(215,648571676950536217),(230,203417369329699),(231,15532676456459941634086),(232,139104932823197),(234,1751956332824813574),(241,118209782366343),(245,14564114486),(248,1342130966025822218),(252,1058448728715903115),(261,560806112327559904653583697038207839625245),(273,3689569515315591921680),(276,15975398314778928013338),(279,7896012694752607789190),(280,34458075451054093767082002),(281,282280554242609088729612304402),(290,1099011912090706067),(291,1099011912359174291),(305,11806461178467179749408),(318,11806208971389213605905),(323,29319808829440772280672285),(354,1044962122311016619),(364,133605495595190),(372,16617114724944771795730637837180223498),(373,139103993299061),(375,9150548930945954291766),(384,11437274089915626496022),(389,14564352151),(390,139103993036976),(392,1022612225890252600466699935773),(397,16926990787607296603275286),(401,12175328513094859710474),(408,9335115477815303315601),(409,117570471175457090184601610),(410,10551929440923711389721),(412,129207449002171),(413,129207784546474),(429,12987052816778924777545),(432,14462612188244159823888),(434,123709286916241),(435,14228791441),(437,11812397191),(438,127007083331729),(440,123159598211216),(445,716158662683549838),(446,11843327642267988451354),(455,127005942538416),(456,3732416480631746550397719739105311),(457,112443752373287390525800498),(458,9187523510829668024504),(459,123155771932705),(462,1094498968359362743),(465,134704336044232),(469,9150679556779853430940),(478,123155906691105),(486,122408203798455938494070850),(491,1067482319941329108),(495,29319808793399880902377501),(497,9298275989428407902297),(498,2434136767347830231678982132613144),(499,29319845736440270149992480),(500,136903762043084),(502,29319808829438021958082586),(503,1134992873239355453),(504,4021867631413578498082),(506,119311441690777),(508,1121525515402617049),(509,123709622419609),(511,27808651527886044909617183),(517,1117015867454570648),(518,27506309415048039130251290),(519,1139543762403983561),(520,96722588789159843437436960),(533,121510599196848),(535,1134992874514653248),(548,1134992876326101023),(549,133605831188693),(556,136905506881689),(568,194620672491619),(575,1099011915513651410),(578,8966176092743229816966),(590,37783175050993312446734415),(595,16242262130),(597,1032515439619671655611281924127),(603,127004801384586),(610,4021867631413578522634),(618,222108463185998),(625,127005405356167),(635,10403111055),(641,12685074598),(642,6369444191567960533318928238567474),(646,5829873768003287654430),(653,503638508511097502809358322311511610294306),(660,16980476089),(670,1094496219781619895),(674,1139547610023690457),(678,14351864145614343323654),(679,13651153631026661179442),(680,15771771019),(681,1747451633954258978),(682,14315123807345938333762),(683,122407096840672632358789126),(684,15089733908562725388294),(685,1842027226129039394),(686,309521584070576447955929595929),(687,1932097572630560800),(688,3547451),(689,1445753894462185570),(691,123155504037921),(692,3481873),(693,3547409),(695,87421711769734),(696,3318037),(698,3514649),(699,3547417),(701,3416349),(702,3514653),(703,3547421),(704,3383583),(707,3514655),(708,3547423),(709,12618009843415447429145),(710,1094498968627724434),(711,14499591248083033849922),(712,103366643728523),(713,16980467897),(714,1139547611231617208),(715,129204428587147),(716,123160135016604),(717,32040223766784440828968970),(718,129757875871910),(719,139103993200816),(720,846779544618852499),(721,11437526296992653131814),(722,1666430276136091730),(723,36574286156372784414244886),(725,3449143),(727,3547447),(728,3383611),(729,3416379),(732,1117019166257815752),(733,26296350451642499535708185),(739,3547457),(740,14647165200672710262850),(741,2028448957264014187361744988487686),(742,1139547611231649980),(743,14942313105852063088706),(744,3579064710499651502097),(745,7896026205551489114135),(746,15052993570294320398402),(747,819708462119526425),(748,3187019),(749,2711851),(750,3383631),(751,100617260572822),(752,129205234262170),(753,1032515441575152628765896966170),(754,1544770410074472480),(756,284755528881373903497283764246),(757,3514711),(759,1916992),(760,11585118278274758623261),(761,130868618302245008253902870),(762,27808651527885493341773846),(764,3514715),(767,11806208973589243494429),(771,103366643826827),(772,14832738480),(774,127008761372807),(777,31738066351074600693334050),(778,1121524412534538294),(779,8671019180364488376496),(780,32947139672586426409041964),(781,8486213926217247629345),(782,27808651527870649867649038),(783,1117015863091470423),(784,86441553801710807428620317),(785,55616491349509745386061958),(786,3416435),(787,3449203),(790,9150593953745940783137),(792,1135043453593067613),(793,9335169520462686978248),(795,37783396497499936803749944),(796,12550873242),(797,287236849089221411937397956634),(800,133605831123122),(801,1135035764461666505),(803,3416445),(804,1292583126337929242),(805,1855518784631537696),(808,3383667),(874,15503646870),(889,819684821075894287),(898,9150593984536695742522),(970,14832836817),(971,2629919),(972,1445673074652561430),(973,11437373169657520209951),(974,1292568831210160160),(975,10551947470165694996502),(976,708176662734954054389416337430),(977,1950155949793017888),(978,1292568830941724704),(979,102816283074587),(980,3449209),(981,71334297747781722267123744),(982,36574286156377732283760672),(983,1094503917638443206),(984,284753715345052483775252078606),(985,129207784259722),(986,36574286124865180886564896),(987,12986944725439260139551),(988,29319845686869884500393998),(989,4464580488031405129753),(990,13872496542762008059929),(991,2892091),(992,247613398103517356856353030178),(993,8117414157133615882380),(994,1059731987518848873676346228762),(995,309521584070549424160954171448),(996,15975290227836303171598),(997,129205166981262),(998,101167351931015),(999,86441553801713007995387935),(1000,96719821358681035907727392),(1001,1058439931279917086),(1002,871585959133831136440144814112),(1003,100617259786263),(1004,10551947470165694996494),(1005,86441775180659589822799886),(1006,4464548965583463874585),(1007,106393368057717874364260432),(1008,11806758473767282212896),(1009,136355079839911),(1010,11806479192865622130736),(1011,109962371203209),(1012,129758144102539),(1013,2629947),(1014,1445688469694595114),(1015,309514328670813196232205615135),(1016,139103993397456),(1017,127558852821175),(1018,1139547611231568050),(1019,139103993348298),(1020,19647258394216945615552526),(1021,37783211944482009621430304),(1023,1139513522008596634),(1024,1117015867252736089),(1025,7969714099905478328377),(1026,13688047119174080364604),(1027,3514721),(1028,2892097),(1029,13651113095329869389874),(1030,1292586425543950368),(1031,1715907196183052336),(1032,1116958680366063631),(1033,3383643),(1034,2892123),(1035,2842939),(1036,1292565532004139034),(1037,37783211917454912755327005),(1038,103366643654795),(1039,139103322218696),(1040,127005875372202),(1041,29319845722916825407553568),(1042,36574286084320138514333728),(1043,1445686270402904086),(1044,19647073926779507122053142),(1045,29319845682366284873023505),(1046,2810167),(1047,684613669854126137),(1048,3449175),(1049,2810143),(1050,26599578080260235488083990),(1051,3383639),(1052,3088727),(1053,26296202859679909463449626),(1054,1117010367546572857),(1055,127005875388566),(1056,9150593984536427307062),(1057,2892119),(1058,1121530462063755417),(1059,1117015865104793657),(1060,102815814008966),(1061,102815008776326),(1062,129205167063206),(1063,129758144315579),(1064,2580791),(1065,139104530170013),(1066,1094504467595583658),(1067,3416411),(1068,136905506963643),(1069,1135044010932404326),(1070,12765664863547799822362),(1071,11409694859),(1072,26599578080260235488075790),(1073,127558852591799),(1074,127005875323022),(1075,15436333086),(1076,15704768542),(1077,1134992872366907451),(1078,8929061886975671803965),(1079,9298212941231439749181),(1080,19647110820264355939139598),(1081,136904835317790),(1082,15435685952),(1083,1884224),(1084,15436791894),(1085,102816149545099),(1086,136355281420464),(1087,14564270256),(1088,138553498763357),(1089,6494024117452704669832),(1090,3039553),(1091,9335147006313444819122),(1092,37783211921949166198521888),(1093,3039543),(1094,37783396492987539606962226),(1095,8264961087019841667105),(1096,19647258443769736931311642),(1097,15101231313),(1098,247607956756593337525648572422),(1099,124830593980791004710264858),(1100,13872496542762679066649),(1101,9298275992726473170974),(1102,139104597278877),(1103,1117021357562339383),(1104,96766688043142),(1105,1053944578527314058),(1106,136349642858551),(1107,160950341171325651746038169617),(1108,1139547611231772888),(1109,1008875042450677819),(1110,14020088512500852293692),(1111,68724711727163),(1112,3121467),(1113,129207784136843),(1114,1062972671053398160),(1115,129207784038539),(1116,11806461178466844147744),(1117,42885047607325),(1118,1094478076094685318),(1119,139103993348266),(1120,9529810983),(1121,7490224873471770607772),(1122,129205167063182),(1123,139102985822269),(1124,139104597401820),(1125,711635265403674654),(1126,309519768837001462063827255318),(1127,16980476124),(1128,11585073225236054728730),(1129,129757875929289),(1130,133605831155925),(1131,2028463815567242959403672777801746),(1132,1135040155125456974),(1133,1693481561116835896),(1134,128653061644312),(1135,702630265642000443),(1136,121510599164104),(1137,1117022465396703432),(1138,136904298930380),(1139,710651029405472784137509625887),(1140,16712007896),(1141,13872496542762007986201),(1142,113643639274792352479641625),(1143,1693488158186733624),(1144,129203757637771),(1145,1094477526070509718),(1146,1094477526070542490),(1147,139104060407869),(1148,9335147005211651285163),(1149,1445673074652561422),(1150,119311374540934),(1151,284753715345052498618726211606),(1152,101167351931027),(1153,27808651491856696322809878),(1154,2028466290842674116885172300431366),(1155,188022327369750),(1156,1292566082363932698),(1157,846779546229530781),(1158,16926990841650492131688462),(1159,11806479192865420607517),(1160,138554371817693),(1161,819742551074037814),(1162,136904701509808),(1163,29319698144468883111936022),(1164,931027631282565655659077173273),(1165,264946977058585738679398146062),(1167,16443203754),(1168,29319698112917294823981070),(1169,66497229585940075653529739),(1170,10552240204141474078742),(1171,12765709902292852490266),(1172,29319845736440270149648410),(1173,35063091961364546388115530),(1174,262466865186225991416331452422),(1175,5866758253904959512718),(1176,102815746965565),(1177,1396214294534086678),(1178,16926990841650492131721238),(1179,12987052816778052313120),(1180,309517654212968340240143351840),(1181,6862837357200896417807),(1182,1121530463540412625),(1183,11409694862),(1184,123617277192009961460531234),(1185,515044718053493116103726055562),(1186,1544764912113598486),(1187,136904701313113),(1188,130307900211400),(1189,29319845736436971480547354),(1190,10551929453568162258970),(1191,307044495029306091031447011394),(1192,16980345011),(1193,129207784259659),(1194,963882484068057287),(1195,8966176093294126874824),(1196,1044962122311319752),(1197,136905574113496),(1198,136905506832567),(1199,12765561280205473407007),(1200,284755528881373903497284157510),(1201,16309305554),(1202,129206375022737),(1203,73752592536779443454320793),(1204,94906506713487256108621874),(1205,129758144512204),(1206,1697892797673570336),(1207,129758144512075),(1208,544755278406032920444406988938),(1209,1121523315976618184),(1210,1418702609883824188),(1211,136905037242576),(1212,10551893412126692425745),(1213,101167352135815),(1214,37782916774058281436413978),(1215,9298212923638247186507),(1216,1121529913382019285),(1217,100615985488010),(1218,792356585258758941641344991264),(1219,139104597278925),(1220,14020088509750865256508),(1221,1099011914909532372),(1222,262474119589653374185372729350),(1223,12765583798204147130397),(1224,4746470112355399432226868566417422),(1225,127558852591655),(1226,102265051635847),(1227,37782916774041237999403034),(1228,1094475876803010707),(1229,9298280538115193675984),(1230,1711498158918238300),(1231,4612208486017445355549),(1232,299616249518986732073845473305),(1233,1292583676697788442),(1234,1540340479806816278),(1235,309521584070549411513952895005),(1236,1139544860908806301),(1237,1058460824954691726),(1238,96768433021074),(1239,36573216146123571549315086),(1240,1878064824006230098),(1241,139103993348300),(1242,856757873700763987041237721114),(1243,12617969311018800898073),(1244,849303339624973870246088081440),(1245,10551893412126692392977),(1246,86748101947868244244430873),(1247,7708108006276379231926934898696224),(1248,12765709898993713274909),(1249,16980467932),(1250,139103993299149),(1251,3039579),(1252,15839395945),(1253,10551947455322220896270),(1254,1062978719844114637),(1255,1121515618388508818),(1256,12986944727638820380743),(1257,1049465722005758094),(1258,139103053611165),(1261,11806353092076122865689),(1262,127008761372873),(1263,134702725046426),(1264,119311374639259),(1265,1558361479949549659),(1266,1094503917571203273),(1267,15839338672),(1268,133606435250386),(1269,1094504467595583690),(1271,139104530219186),(1272,299610809352780439751368302624),(1273,127008761258150),(1274,1094504467595583709),(1275,12550750362),(1276,1135040711994867791),(1277,1094503367144300730),(1278,1135009921911193679),(1280,4464634531228745654297),(1281,16980345037),(1282,193138594659002634868287946758),(1283,1094477526137757862),(1284,12282282134),(1285,127005875159175),(1286,127005875232903),(1287,1585386372356243488),(1288,15772115098),(1289,1044962122311344342),(1290,136903761952921),(1291,16711999704),(1292,16711876809),(1293,119311374639250),(1294,11806479192865622130720),(1295,11806479192865622065184),(1296,139104597278907),(1297,1134993974026280990),(1298,8671005642622873198726),(1299,136905506881719),(1300,102816619405466),(1301,1139539913912099028),(1302,1058473470882119885),(1303,1860037229746470986),(1304,616563959642325039907743424544),(1305,10551785325185745502233),(1306,1094478076094898330),(1308,136905506832571),(1309,9335169523212271427798),(1310,36574286124867380446691360),(1311,96723215973969593341706272),(1312,93696068076206599713513494),(1313,10551929453568162258958),(1314,139103993274572),(1315,963886882651439303),(1316,126456052375695),(1317,109962371137673),(1318,9002857885867223261337),(1320,27808651491856696255627278),(1321,128102769434758),(1322,3039575),(1323,86871082909729),(1324,12618090910408166268950),(1325,12618090910408166268998),(1326,309521584070535900715876286496),(1328,27808651550416138681237526),(1329,1053965468308422689),(1330,139104932790456),(1331,139104932823228),(1332,139104932921528),(1333,16926990841650492131713038),(1334,139104530170044),(1335,139104530301116),(1336,1044956623813607624),(1337,12765561280206010277917),(1338,116009685147786),(1339,15704965174),(1340,1116992773347090489),(1341,129205167079578),(1342,309514329630138468605683433504),(1343,91819355553930),(1344,1094503917571096746),(1345,11141259406),(1346,15385147566806989758493),(1347,11812519951),(1348,126456051654710),(1349,15436529718),(1350,128655074910262),(1351,12282151047),(1352,86749725833339073035247648),(1353,37781330205425513064038426),(1354,309519770017737215563648335942),(1355,123709890822301),(1356,103916399575194),(1357,13651153631026661310546),(1358,571996609764109550677930729494),(1359,9335110970366580048016),(1360,98416425255046),(1361,12550619275),(1362,127005942538390),(1363,83569394008097),(1364,11806208973588706598929),(1365,1040450824424702118),(1366,9335151502765642449052),(1367,111829918476942290041921591),(1368,11437499272096421175334),(1369,1878064273109434418),(1370,963870386017198219),(1371,828762947891486858),(1372,118207768879242),(1373,49481848905753),(1374,12986944725439192760335),(1375,12617969311018801094687),(1376,1134986279256858705),(1377,12987070831177165439005),(1378,26296202859679909463449614),(1379,3039585),(1380,284755528881373903497283764250),(1381,103366643810474),(1382,133605830893746),(1383,10671505551),(1384,138554170474672),(1385,12986944727638216015889),(1386,1040455773099180166),(1387,1094503917571063974),(1388,1094503917638443174),(1389,12550873258),(1390,127008760193063),(1391,121510397894802),(1392,138548934877277),(1393,106394770402076797124223008),(1394,127558450053296),(1395,101717107851414),(1396,1008908581582118970),(1397,139103993397424),(1398,702640713217220636),(1399,1116971880478941265),(1400,9298248963432396005392),(1401,53198639723788536736989320),(1402,6899802946929194852494),(1403,716156463526068362),(1404,129207784398986),(1405,1058448727910523015),(1406,123709286932626),(1407,127008761053319),(1408,9799082127),(1409,3579060206902842753046),(1410,1139540462124204220),(1411,16443203767),(1412,128655344140454),(1413,65289410570967669760229521),(1414,1135035764461805769),(1415,136905037242544),(1416,1049465722005487786),(1417,130307765616782),(1418,963853889651286094),(1419,134702523932838),(1420,1099011913835569335),(1421,8929233021562488823895),(1422,76472675504782428916056208),(1423,34760233285634986286137366),(1424,102816149659787),(1425,103366643630227),(1426,103366643671187),(1427,846779544618852486),(1428,16443596987),(1429,129206643695786),(1430,7969822190145430036616),(1431,139104664256712),(1432,74961998034774437586477204),(1433,1008925627905581208),(1434,101167351980179),(1435,14027415690),(1436,5111736737221653426897430506045472),(1437,1117022462242324647),(1438,1094475325906346131),(1439,702614872478982169),(1440,96767426314379),(1441,792721506018967691),(1442,12802603403636021887036),(1443,136905574113464),(1444,136904701509777),(1445,136904768463032),(1446,136904768413846),(1447,103372086810106440578695190),(1448,9298249001915302977622),(1449,129207381229632),(1450,129205234262192),(1451,711654513434615946),(1452,12986944727088527679520),(1453,968375087236792473),(1454,1058473471016042667),(1455,13651113095330339184727),(1456,309521584070549423607439925273),(1457,1116978477884440669),(1458,9150404784419448447030),(1459,103367400738063698075312153),(1460,104576695600647841765384221),(1461,1094478076094898346),(1462,1094477526137757831),(1463,3579078221848289452046),(1464,102816283967549),(1465,102815746203699),(1466,103367622207080622914215958),(1467,8634121186418619629703),(1468,101167351849095),(1469,828762948696760467),(1470,968375087236792467),(1471,127005942538418),(1472,102816686727318),(1473,1094501713648107550),(1474,1040418382992457758),(1475,1040455773099319430),(1476,11437499272096421175318),(1477,139100771729562),(1478,11843372711803125203004),(1479,85765866643483),(1480,10552240204141474078734),(1481,3039519),(1482,1292596872448065586),(1483,1121523864255791257),(1484,264946977058585753522872246294),(1485,11811512359),(1486,963870386016215063),(1487,1053944579198402698),(1488,711654509138894875),(1489,6862891406993494630427),(1490,7896044219949998620695),(1491,11437373169657520111647),(1492,136904701313203),(1494,19647258425742143007178777),(1496,10588994098295986184221),(1497,1135043461982863577),(1498,11409809553),(1499,37782326473734976247775261),(1500,1135009369000501275),(1501,14362173526),(1502,15705227350),(1503,75264635291046463315312792),(1505,711652309847171095),(1506,136905507037415),(1507,129207784308875),(1508,1040455773099180175),(1509,1094503917302759510),(1510,128658297241686),(1511,101167352119431),(1512,1670868451063119914),(1513,648571678695759951),(1514,127556839334064),(1515,139104932790425),(1516,1418650926796947470),(1517,963839045975851037),(1518,1121530462734844057),(1519,139103992938577),(1520,963857741028966416),(1521,9150404794861318774800),(1522,1134986277444886544),(1524,102816619372694),(1525,136904834859098),(1526,85767141941275),(1527,206716307021912),(1528,136904701575352),(1529,963870381855465495),(1530,8965959894120512241802),(1531,102814874558598),(1532,102265185853575),(1533,534850550051387489403224064134),(1534,6789122481387425939592),(1535,9335043381186522202265),(1536,1094477526070403222),(1537,127004733890631),(1538,85771571437601),(1539,139104060145843),(1540,824242854582894726),(1541,5903674260600472608903),(1542,103916398821404),(1543,1116992768381034553),(1544,75263491412736369298186390),(1546,111829881506892948957519927),(1547,1135035756072149085),(1548,1670852505929695246),(1549,86871888371745),(1550,1139547610426245325),(1551,29319808829438023770046493),(1552,65288156192370657376403591),(1553,16309305533),(1554,133606435250365),(1555,626472924513693461712236642456),(1556,83569393541151),(1557,711652310518341665),(1558,1116976276981882958),(1559,106394622395774242019573792),(1560,139104932790455),(1561,13651694059681800183858),(1563,9002970478057333604509),(1564,8486186877131357364311),(1565,9187573042728182145170),(1566,940910601334199779885021052988),(1567,264946977058585738679398121486),(1568,8965959893569615552647),(1570,837755296490446875),(1571,53198639705774138227523718),(1572,15436316700),(1573,9150548933144977547322),(1574,837755300987248698),(1575,8634040080387332194393),(1576,15436873824),(1577,16913318012),(1578,1035907084434268175),(1579,9150233644879191466009),(1580,1035896640617848925),(1581,11585118260681968443421),(1582,1917158),(1583,129204428611723),(1584,86871619936289),(1585,284755528844466903997535723542),(1586,8928908745346887721017),(1588,1094498968694833299),(1589,56825306493165181198278796),(1590,711654509541597217),(1591,123155906150433),(1592,1035914782559707169),(1593,6899793937529641377825),(1594,62871558931738411075223692),(1595,123616354697178089867509794),(1596,1884250),(1597,11806208971939506397216),(1598,15436562490),(1599,10201391128),(1600,16242229362),(1601,14832722058),(1602,37783211921949166131413024),(1603,225329872859625162811017216014),(1604,133605830647955),(1605,1008889889078911009),(1606,104580717184511244448808986),(1607,15200409883151800991773),(1608,16644882552),(1609,123155906789409),(1610,684590028676145183),(1611,128108541304966),(1612,11437814554856864014358),(1613,309521584070553915114117136413),(1614,972865490711134344),(1615,309512818472836928721450778650),(1616,15704997946),(1617,1116992773347082297),(1618,16913350780),(1619,702640711069343775),(1620,128653330079772),(1621,15704752156),(1622,12765561280206010277919),(1623,9297807599670978142223),(1624,37783396411922745173434393),(1626,1053965465220816927),(1627,86867928891425),(1628,1053965463408877599),(1629,123154966626337),(1630,79171347496993),(1631,8634085111984552419361),(1632,859185701154617269142688104474),(1633,1053965468711075873),(1634,15975443353523980730400),(1635,15705309280),(1636,711654509071835169),(1640,571996609764109550677863374870),(1641,11843057410895304146969),(1642,15435776079),(1644,138553499295945),(1645,136905507004632),(1646,1917018),(1648,4928935048016985983930494599036959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087674,get4 s2087674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6651a805b16d5 0x90c319852916fd 0x111c1a2833f0a7a 0x14f401c844f0b32) (w 0x5121a2c2d913f6 0x90c1a282c103c6 0xd1616c803913f6 0xeac4ea89e518f9)) (q (w 0xeae1a280390026 0xb6429e8339088d 0x23e45b64339889e 0xce4160814516d6) (w 0xb6401c83450756 0x110c1f48a268673 0x167c3ca88a8868b 0x196c01c8339044a))) (q (q (w 0x1ad4636812b1056 0x1a5c22784530e12 0x1c0c37f89fb068a 0xb64009841b0e0e) (w 0x9d2009c0390672 0x2c6414685950616 0xce400985070486 0x1432009c03905b2)) (q (w 0x23643a44039994e 0xa6c45888ac85b3 0xd441a487b88673 0x5e41a6845c868b) (w 0x17ec40985890c02 0x221a2c345082e 0xeae13c81e301fe 0x9e413d82271121)))) (q (q (q (w 0x86a221c1d9154a 0x9041388009003e 0x2e742e986b28a1b 0x174e2148bb68a7b) (w 0x18ce252850b0a59 0x18ca3dcc8330771 0x18ce21d881f11ca 0x1c0c387891b0d2d)) (q (w 0x135c4b547fd8e0e 0x205c539489186c6 0x22c623485309153 0x236610a8a49042d) (w 0x23e60bb879f1745 0x130248dc9b10b05 0x5a2461c1f51186 0xd8c60e491d80c6))) (q (q (w 0x275e3cb8a1c9363 0x2c5c29849d98fb2 0x23ec55449e5851a 0x8dc5be48fb8252) (w 0x68439249ed8012 0x14c425283a293f7 0xd645ac43a38a6a 0xa3458b8b4686b3)) (q (w 0xc003810493ff 0xe6c04e85ca946f 0x144e289895a8737 0x34c088809d02ed) (w 0x27541b38c74813b 0x3b400440d38882 0x58c04845cb81e6 0x7e60a581f88123))))) (q (q (q (q (w 0x17043d489c90a4d 0xa0437c49c9858e 0x293e0038b409493 0x1940b48117012d) (w 0x18c0a08168822f 0x2d062c4817a94bf 0x70e0e183fb08d9 0x2d661ed89bd0669)) (q (w 0xb3416481e11281 0x2df652c871c83c3 0xaaa5cec3731631 0x23aa120c2410156) (w 0x2e8e5ba85011072 0x12625cec4ff1739 0x52422a4bab83b2 0x2be440e88c2975f))) (q (q (w 0x1ee40be48c388a2 0x9ac56e83b8976f 0x224256ec5ab1062 0x2c3c27084e508ee) (w 0x8ac094883a9783 0x304e2f58a5a97cf 0x152260ec3770831 0x29541dc4c3584a6)) (q (w 0x310e05d86ca94ab 0x284a633c24f023d 0x1c4b84c6d893e 0x19ec06e86e692e3) (w 0x328e53c8ca298eb 0x25da659c0ab0011 0x4e46434ccb9126 0x144e2898cca990f)))) (q (q (q (w 0x1dba665c51512b5 0x1a8a267c76d099e 0x1dbe38f87090bfe 0x249649288f90e0d) (w 0x25aa666c4c71609 0x165219bc4b9066e 0x317426384770a52 0x320c4644ccf9996)) (q (w 0x7dc28a84c70972 0x332c62e8ccf117e 0x333e56d85309997 0x1f825d6c1991759) (w 0xc0c2494cd783ea 0x15044c54cdf92b2 0x11cc22789f5086e 0x19fc60086ea93eb))) (q (q (w 0x300606880d901d2 0x26da671cc0f0e31 0x308c46149b787b6 0x2f2410d48c388e6) (w 0x176c0f84ce588de 0x7fc025832b0646 0xa7c14d8cad0832 0x18ac31485610bf2)) (q (w 0xcd20f8c13909e6 0xb243d381ff8332 0x176e0cc85c70b12 0x13ea3d3c1930d39) (w 0x28ca673c25b049a 0x2d40824ce98256 0x20f44078c3c99d7 0x11dc0ec848d0a5e)))))) (q (q (q (q (q (w 0xc5c4be480f8e36 0x203c25d84c10986 0xaac3ad81270852 0x2b6c48f824d057e) (w 0xaae10e81f5055a 0x64c0d38be10d79 0x240a48a98901f 0x272c35e88f10102)) (q (w 0x203c16585bd0b02 0xab4155821b00d6 0xaae38d821d03ea 0x2c42407c21d0429) (w 0x8b446b497d89ba 0x13b4218843305fe 0x30f452e852309de 0x1d443ab8b510556))) (q (q (w 0x19443ad87590e5a 0x1ea42df86470b7a 0x87415682c70b82 0xafc34f81a71796) (w 0x11bc0fa82a5057a 0x8b611286630e36 0xaae03d802f0129 0xaac0048bf71645)) (q (w 0xbfe0c68225103a 0x1d3c218c4510d79 0x235e0d581930867 0xbfe38d82ff0d3e) (w 0x1c6c46b82bd0d3d 0x29fc0c542ff85fe 0x1f4590837b0432 0x68434f86bd0286)))) (q (q (q (w 0xdbc3a7871b0356 0x8940c680a105fe 0x6c40cc843285ff 0xbfe17f86810e36) (w 0x70c59681630c71 0x1c6a0b1c06507f6 0xbfc331874f0366 0x1c6c0ce84308867)) (q (w 0xbfe17f86630866 0x201c218c42108b5 0x1e963d281788867 0x2d2a46bc1f51799) (w 0x2cc1c44a7f84a6 0xa9c27e86411623 0x151a590c23d1846 0x22fa5a5c2bf123e))) (q (q (w 0x12845724bcb83ea 0x184a5e6c81f086e 0x2f2c5de41e983d2 0x284c4ad46138022) (w 0x25ca5e5c759093e 0xe543ac852b1432 0xe563ac849f1796 0x191c1328b730a75)) (q (w 0xb342de85bf02a2 0x74c10e871b107a 0x1bb417f849509ce 0x440fa84bb0986) (w 0xab441e863684cb 0x4424d84d91596 0x992295c4c30a3a 0x7d425d852b19be))))) (q (q (q (q (w 0x1d6c5de851d0022 0x996309839516a2 0x21e21cac1f511b1 0x158c116426584ca) (w 0x87438d883d059a 0x4423786ed05fe 0x1a7c5ed88888a57 0xab415e871b107a)) (q (w 0x1d6c5a8852b1596 0x2d1c3ac875705fe 0x7d423b8adb123e 0x14ae008826508f2) (w 0x7d429584c71695 0x996008826508f2 0x137c10e849b0f59 0x2b7c27d452b89ca))) (q (q (w 0x2ef2123c247047a 0x143c099456383ea 0x4ce00882bf04ca 0x105a309c3a11621) (w 0x1d3a3d6c53f095a 0x1a041e484031586 0xbfc41e827f0a62 0x1c6c099875b0dda)) (q (w 0xdcc20c874c8eb7 0x49c18b826509f6 0x16f4409801114f6 0x136412682cb109e) (w 0xab417f88d9043a 0x2eec3aa81f50e36 0x1d541328c250022 0x11d241ec25b1776)))) (q (q (q (w 0xa92561c2a503ea 0x99441e823d0ac6 0x11cc5de45638022 0x441328b2104ca) (w 0x308c53f822c907b 0x1d5411e85630dda 0x201c3ad82651776 0x87415682cb0b8a)) (q (w 0x1a7c12d82ff0e36 0x8b61298011057a 0x20f411688d70549 0x460088265047a) (w 0x2b4443c847319bd 0x4cc2b1801109ce 0x147c557401184ca 0x16bc0748abf1712))) (q (q (w 0x17dc31388310bf6 0x1f4438e413386ee 0xf2c1e885d4845b 0x16f431a891884cb) (w 0x158e1ea845e8a3f 0x1a7e22f884314b1 0xac445346ed87aa 0x1f46280899e8eb7)) (q (w 0x79c00682051129 0x5ec08982cd013a 0x79e23987b2813b 0xb22102c1930bfd) (w 0x1e64164409d813a 0x86c02a850c8f33 0x11d41ce427184e2 0x7d450381d914ea))))))) (q (q (q (q (q (q (w 0x332438e450d83e6 0x1e3421486a8907b 0xedc5f986be912b 0xa0437f48a794b6) (w 0x4ac35448d78e26 0x1c1c41e822c9233 0x1c9c0c986ac845b 0x2afe614871e933f)) (q (w 0xed2488c5431221 0x1ea4418852509d6 0x35c41d8a330b0a 0x2ec46744a3387b6) (w 0xedc4168b889623 0xf6c5a8c0dd1697 0x316c0948bd896e7 0x2eee06e86ec9763))) (q (q (w 0x1c1c38486790e22 0x2f661b984189797 0xeda534ca690f21 0x28545f84bdb86a6) (w 0x9fc140868b0f1e 0x3a41dc4be184f6 0x30f602680689853 0x2c2a2d0c0ab0b41)) (q (w 0x35c4384b0b837a 0x6645354c5b84fe 0xc4c4704cc984fe 0x47a470c11b023e) (w 0x1bba046c121011a 0xb044854ced8502 0x33be41b858a9217 0x290a048c15f0121)))) (q (q (q (w 0x10aa0afc0e90f72 0x66455f442b8f2a 0x2afe63086850d82 0x992678c49f092d) (w 0x2df438d45598ab2 0xf1424c4b7d8e4a 0x288c3604cf395aa 0x63404783bc99eb)) (q (w 0x33de225898a811f 0x13922efc2390bbd 0xc5c2e94cf986ae 0x174e25d84b903de) (w 0x142c29982451875 0x2d1a122c28d091a 0x1022299c28d0a16 0x24541d3887f1126))) (q (q (w 0xec41d3cb4717e2 0x30ee13d821d0216 0x87461d838f0df5 0x30ee13f828904f6) (w 0xf5467dc0dd076d 0x33fe093816899fb 0x16fa542ca850b05 0x846204d018bc6)) (q (w 0x325664a86ba9883 0x28d2681c5a10011 0x3416121827504a6 0x116a683c1db13e5) (w 0x64432e4d0987a6 0x342e01c86990d6e 0x3022516c2df1459 0x4c67b4c0981ee))))) (q (q (q (q (w 0x2406145890099ef 0x340a52fc1b714bd 0x66462d43998732 0x20ae0cf882a98b7) (w 0x166a2dcc2db0b71 0x64c47d41c98392 0x7a623e81e88b37 0x9c223ec28316e5)) (q (w 0x6f408b42718546 0xa8e1d888a6822f 0x782069c1bd01a5 0x6f40b141c7838e) (w 0x7863ce817882c7 0x1e6a3cec9b90769 0xf4c51e48a78b5e 0x2dce0e2812491f7))) (q (q (w 0x2a1a465c8cb0d65 0x4c43514a87843a 0x254e0f789529a07 0xe3a657ccaf0d99) (w 0x20bc3b34d0d843a 0xd142688918905f 0x4ac1a2491999ba 0x7dc1eb88549a1f)) (q (w 0x1834688c7af0012 0x11cc1c283c306fe 0x4e41a24d1388fe 0x14c11e8c7118fa) (w 0x29ec63e4d1589a6 0xd1268bc1270272 0x345468b8d1998e2 0x1db446487870842)))) (q (q (q (w 0x4c2278d130ec2 0x344e269845300a6 0x134c3b68d1900a5 0x346e00989c29a2b) (w 0x108468a82511a2d 0x1d843b68d1b0f0e 0x134c2298053089e 0xf0c6884d159a26)) (q (w 0x183428889e9070a 0x34466898d1508e6 0x32d4689c4231a1d 0x143c2a482c30d52) (w 0xaf40a34d1589a2 0x246409381390e1e 0x32d42688cdd068a 0x33746638d15182e))) (q (q (w 0x4c22784d11a22 0x187248cc45300a6 0x7ec0358639024e 0x123410a80570432) (w 0x92c27d84f906e6 0x4ac0b04cb584ae 0x23bc27d4161824e 0x18742c283730f52)) (q (w 0x31a400448ef82f2 0x8640f9848d03b6 0x584477806b042e 0x31bc39e8053047a) (w 0x126c229844f1232 0x23be62e849f0232 0x1c0a634c4ab0b7d 0xe3c60788ef19c2)))))) (q (q (q (q (q (w 0x1084568849f196a 0x31746378719194a 0x14c39e844f0e7e 0x287a477c91908a6) (w 0xb2a634c2b318d2 0x13fc44b4cb59a02 0x303c166852b0b7a 0x274c24f84d90232)) (q (w 0x83c1d5860d16ee 0xa9430388bd041a 0x58465a82ad07de 0x8746348703047a) (w 0x3294210871911de 0x31bc39f873d00a6 0x114c227891918ba 0xc44607864a912f))) (q (q (w 0x1c642ca8b7f0846 0x94c1dd869d0e06 0x13ec15682c3057e 0x225c28789510a92) (w 0x1cf4009845318de 0x246462e844f0e7e 0xacc47387da8777 0x192e39f873d0e32)) (q (w 0x1ac32589c30e95 0x180c45784aa8c97 0x1c6415989968957 0x11741ab84e50986) (w 0x4e410b81ef0956 0x31a438c44ab8842 0x31bc3a584ab043a 0x4c381864b1386)))) (q (q (q (w 0x1cfc39e845300a6 0x12ae1dd844f1232 0x1c644d6821d1969 0x13ec21082ad070a) (w 0x5843a58a7b054a 0x270c637823d123e 0x1cf422980530026 0x7d422789190e7e)) (q (w 0x19fa0b0c3bb0956 0x5ac04d43bb8242 0x226437e44ab831a 0x192e3ba87930d1e) (w 0x5540a7804f02e1 0x19e41448712829f 0x1cf409c8702912f 0x24245c848998d76))) (q (q (w 0xcf425c48af971e 0x31140bc433d868e 0x1540aa44b99722 0x14003808291cf) (w 0x24664bf876891df 0x25fe0c6816d1925 0x1b2a316c62d0e4d 0x235c37248cb9196)) (q (w 0x265e1408a1c91af 0x2dde27284b511b1 0x1d2a5c8c5bd19ad 0x143c3c94c458842) (w 0x3c405b4c698a16 0x1a5c15d8714996b 0x53c0b5486b90d6 0x3116622873c829f))))) (q (q (q (q (w 0x139a670c4d30f05 0x24e2680c211091a 0x205c14f49398566 0x34461bb822b0832) (w 0x20b6135882d0771 0x106c21088c90e51 0x13cc113883e9193 0x3456274846f08ee)) (q (w 0xa2c48087cd0011 0xe943ca8a709a2f 0x1c7c0d38666874b 0x14d20d3cc050d46) (w 0x21ac37f4a7191ca 0xbc0dc811c980b 0x14fc10485529a37 0x154e16582c903ca))) (q (q (w 0xa6402381fd0391 0xa2436540478536 0xac44b441c98cea 0x132c2a54d1d8d22) (w 0x59a68fc9d505c2 0x8945aa4d21849e 0x340457c4d2390d2 0x1f4c462836f042a)) (q (w 0x21ec14a886910ce 0x348a680c2251926 0x922680cd01057a 0x14c36440ad815a) (w 0x28061bb8a009a47 0x349635b82b30d69 0x249462a80d10775 0xb2c2de858102f2)))) (q (q (q (w 0x219c01c8b8f16b2 0xafc12c845118fa 0x14a42878547055a 0x21e410e822510ee) (w 0x4c2cf83151922 0x207c5228a2b0c66 0x131c4d984771126 0x10ec21b843f18ba)) (q (w 0x1bdc45c878a8027 0xac435443bb8e46 0x3445f48bf29173 0x1afc21f84b902f6) (w 0x5325acc44f08a2 0x2fa6092824f0186 0x2fa418a87f119b9 0xb2c383827b055a))) (q (q (w 0x1bc10e859b059a 0x1cf4350871d107a 0x2f340094d278d7e 0x2d642c085bd1a4e) (w 0x1184232846300de 0x10fc41e873d0d7e 0x25a693c81f08a2 0x1c1a61ec095187a)) (q (w 0x9ec15682b117d2 0x30f410e82cd0596 0x10ec5ac85810b7a 0x1a84230846508c6) (w 0x114421f883d0e3a 0x207c69386650066 0x1ac112809496b3 0x349c332803316b2)))))))) (q (q (q (q (q (q (q (w 0x2d662328463103e 0x1b240f78887097d 0x323414e8227062e 0x347420b837306ee) (w 0x1adc53981310562 0x16c420d86910d6a 0x27d400943179026 0x3236207881e910f)) (q (w 0xd443a34d1d88c6 0x105420b89cb06ee 0x204c2c0812b0326 0x1a7468e8ca89a4f) (w 0x347621f841b1a4e 0x10ec21f82251879 0x53261ec46508c6 0x64c1664d298b42))) (q (q (w 0x2644443840e9a57 0x106c32e871900de 0x10fc2288d0b08c6 0x2f43fe4991903e) (w 0xac40928be904ba 0x34ac165827b055a 0x34b64e585810b7a 0xac45f4893b0e05)) (q (w 0x34ac165827b055a 0x3440bb85810b7a 0x4ac4c88d2d193a 0x2d6423084650836) (w 0x87421f84511a16 0x2e64354493b987a 0x9740688697017a 0xab4092812317d2)))) (q (q (q (w 0x2e6616682cb04f6 0x16044dd80d11939 0x1144685846108ca 0x10fc34e8c3d0caa) (w 0x34ac2de8b989a57 0x106c49d869d0d32 0x342c5ac846108ca 0x30f410e843f08a2)) (q (w 0xc5c2de8aa89277 0x2e6635b86910d6a 0x2fa6092825917d1 0x3274129824b1a51) (w 0x1af432b8b9917d2 0x113c228821d1276 0x2d642308465087e 0xdac084493b987a))) (q (q (w 0x32742d08d2904da 0x150c272426d97d2 0x2e4401426d84da 0x16f42bc815b0592) (w 0x1ad418b81310562 0x1af434886b704da 0x1194231841b089e 0x30f46858b5908c2)) (q (w 0x2e649d843f08a2 0x4c1b5838f0211 0x119409281230186 0x113c49d845108c2) (w 0x1b9c2ff86e4824b 0x74c1378ba70d2a 0x16ac2de821904f6 0x34447c85850b02))))) (q (q (q (q (w 0x2840928255023a 0x2d642308465089e 0x10fc2288c3d1a16 0x18e205cc0b91276) (w 0x7cc5f48c9d16ae 0x119449d80b9042e 0x2e621f845108c2 0x7c084828b0249)) (q (w 0x30f405c88ef193a 0x11442308465089e 0x1ad418b8c8e8173 0x2282092c6910d6e) (w 0x16f4166826d843a 0x1bc51587fc84df 0x4ac5d08696862f 0x1bc1bb861c8af3))) (q (q (w 0x1ff6381865b0e22 0x196a401cd1d191d 0x207c18a8033062e 0x10fc20d87030d6a) (w 0xc5e05c8451086e 0x1fc410e859b0d51 0x23e60378c3f09ce 0xddc00989f50cd9)) (q (w 0x106c61f861d0cd6 0x24ee21f84511742 0x34407487c50cb1 0xd4420b89030bf2) (w 0x23e432a82b11276 0x2d645d084630836 0xcc18a843f08a2 0xc4468e48f98172)))) (q (q (q (w 0x8742a08aa90b7a 0x198415884e709be 0x10fc20d88f90d3a 0xcc18a8b5908c6) (w 0x9b45cc43118172 0xcc01883110cae 0x2e45ac843f08a2 0x207c18b844f0142)) (q (w 0x207c019899084db 0x2d64228826d0d6e 0xcc40f426d8172 0x9ba188c43f1a16) (w 0x95c30984fb1a3a 0x4408f82a704f6 0x2404061823b0b42 0x11942278009057e))) (q (q (w 0xc441368b5908c2 0x207c018803308a2 0x424470426f8172 0x53412782350496) (w 0x113c1378007057e 0x9b4232843b087e 0x207c01884510622 0x28ac36340318172)) (q (w 0x1aec18a843709a2 0x2e440f803108a2 0xc44c886b68063 0x2d6405c881f0066) (w 0x15e4383403188a2 0x20cc4db40b9971e 0x21b461d82ca8213 0x1a2c35587110bfe)))))) (q (q (q (q (q (w 0x4c20a83770e4a 0x160c2c088570b7a 0x113c0508579124a 0xc4228809b0836) (w 0x268c0bb414d887e 0x2f42878c8c84db 0x32aa137c2bf08c6 0x129c1bb826d0256)) (q (w 0x4429e8cdd10d2 0x20fc00943118136 0x113c18882351a52 0x10fc01884510836) (w 0x91a009c26f057e 0x113c15f80130a1e 0x97c41f82928027 0x13ec1c480af0152))) (q (q (w 0x9be287898b08ea 0x17bc4928797147d 0x9bc11c853d00a6 0x26c3198bcd043a) (w 0x4c21f803108a2 0x113c287898b08ea 0x150c469426f886e 0x262c231847504de)) (q (w 0x143c40f8437089e 0x49609286be84df 0x1c1a137c88704dd 0x1a843b286ef17ce) (w 0x14f413d8125029a 0x26c2308c3114ca 0x28421f803108a2 0xa4e137844f0026)))) (q (q (q (w 0x1d943b38a330ddd 0x2e40a686a10d06 0x26c29e8ca3024a 0x28421f803108a2) (w 0xa4c137844f0026 0x24943cb822c8623 0xc4228809b029a 0xc561378013087e)) (q (w 0x1a0c33d88030ce5 0x26c18a80d9174a 0x28421f803108a2 0xc56137844f0026) (w 0xddc20a82b11981 0x2e94341867b0ce6 0x28404d80d101b2 0x20bc38e43178172))) (q (q (w 0x114418a8317029a 0xc421f841b089e 0xc44149826f0026 0x1b2c1448124829b) (w 0x49604d86750d6e 0x5343c78c650e49 0x9bc1498125062a 0x10fc01880130142)) (q (w 0x22009c44f08a2 0x89c118897b0132 0xb2c4b481fd146e 0x1ab415885bb0f8a) (w 0x328c44b877d0ece 0x16f42c185b30b0e 0x2e405083350b02 0xa1413f827b0136))))) (q (q (q (q (w 0x1dec11840318512 0x41453a80990fea 0x28dc113897b04e6 0x1f14165896903fa) (w 0x16cc2c382b10b76 0xcd42c085bd0b06 0x15142ca41058142 0x5360098711024b)) (q (w 0x53408281250d55 0x9fc04d80b90026 0x11442278031050a 0x49437c410584f6) (w 0xc2c4ae41258026 0x1d9415885950f8a 0x4940a681050d42 0x161c13d827f0062))) (q (q (w 0x2e422780a1066a 0x1c4a018c4510136 0x13fc47586ad040a 0xab443685490b9a) (w 0x1ea400980310592 0xcd42c085bd0b0a 0x26c05c844f0142 0x332c3a4403188a2)) (q (w 0x10641dc83c9069e 0x4161bb8a5916ea 0x1d841658d0d0ddd 0x134c158827b04fe) (w 0x1cf43508707045a 0x215c06c8031020a 0x16f42c288310b06 0x113c05083350b02)))) (q (q (q (w 0xc6228809b0172 0x160c42b80d90209 0x28419a85851062 0x270c2f74125889e) (w 0xc60098031029b 0x19fc26889c30d11 0xc60098031045b 0x18ec62e8b7f0dd5)) (q (w 0x254439e87471386 0x2dfc37b42318026 0x1d8c3c48c5d0c76 0x95c11884d1098e) (w 0x13fc22780a112a2 0x8c6009854b0a92 0x13444e188b90bdd 0xa4e45d869c84df))) (q (q (w 0x4c05c823104de 0x131c387423188a2 0x152c118870309a2 0x12cc49642318026) (w 0xcac07380e10086 0x249425c829d0832 0x16042d888131a4e 0xddc34e81930da6)) (q (w 0x3172021c73d0e8e 0x100c5f8426f9386 0x8741c78c0f0623 0x81413782cb04f6) (w 0x1a740c980430b7a 0x2e422780a10026 0x2b742da404388a2 0x81607488d10456))))))) (q (q (q (q (q (q (w 0x76422180f715a9 0x1aa410281930dee 0x11e466e84a706ee 0xab4050826f1386) (w 0x113c009804309a2 0xab401884510172 0x270c38740438462 0x4c021870309a2)) (q (w 0x85a021c013029a 0xd940e1420580d6 0x70e1b781c28463 0x253420c83510dd5) (w 0xc562c385f90972 0xb2467182811519 0x4642f783150b8a 0x70c6858b7f19ba))) (q (q (w 0x94c1fd83730746 0x152427d8475055a 0x132c4a8850f13de 0x113c0508013098e) (w 0x10c01884510172 0x21a2018c013119e 0x4c22880439386 0xf6c28f40318062)) (q (w 0x23444638aae862b 0x337218bc6250b66 0x113c05084a7020a 0x1614418858310ae) (w 0x41400989c2820b 0x4e44e18cdc820b 0x5aa082c013020a 0x704161854904ba)))) (q (q (q (w 0x1c740cc89bb0cca 0x4c09388990272 0x1b9a1b2c03108a2 0x9740a7816b16f6) (w 0x2544161854904ae 0xd940ff8177031a 0x113c0508013020a 0x5aa082c03108a2)) (q (w 0x97413a814f0156 0x2544161854904ae 0xd96341879f031a 0x10641d1c34f0771) (w 0x160c2c288571062 0x1a2c09c837706ca 0x41433f86830cee 0x28401884510026))) (q (q (w 0xd3c52d4105889e 0x41406c822c86cb 0x10c22780a10026 0x4c42984510026) (w 0x4c42940438062 0x6640a641058062 0xc5c2d4414d8026 0x1a0c34581391712)) (q (w 0xd4c23e8766845b 0x8ac41d8a6b0272 0x131c47b8bac862f 0x1d9439284a70272) (w 0x536009814d062e 0x22643a381990249 0x8b40a6873d0e32 0x2f0c08288a50026))))) (q (q (q (q (w 0x1144021844f0142 0x21a41758a00824b 0x1afc33a86c90d96 0x2840218013024a) (w 0x10e0828451089e 0x10a092cabb0d05 0xc4009889d0a2a 0x131c52285128087)) (q (w 0x31f4268870f1362 0x1c420a6c0430e06 0x225c4dc8a59020a 0x6640a6816f0e26) (w 0x19e405080130dfe 0x10c5d287070d6a 0x8c2021c451089e 0x4c0b88b1d00ca))) (q (q (w 0x4160188043037e 0x536373819d0cb1 0x8b638e819d0cc9 0x3242a485190209) (w 0xc402180130586 0x128410684e68063 0x146444982e113e6 0x270c2a482a508f2)) (q (w 0x280c1378951057e 0x1a0a021c0310026 0x1d3438e87670f7a 0x26c0e18d0a820b) (w 0xc615f80308463 0x1aa437b81930c41 0x290c34a426f9706 0xc453643179396)))) (q (q (q (w 0x19d2009c0430026 0x1c62018c6cb07b6 0x95c61a4043992a 0xedc1a587b6886f) (w 0x160430085851062 0x13944be84ba8877 0x110c648443f89c2 0x1c4c39382b10252)) (q (w 0x4a40bb80d10d5a 0xd1223ec6ad0e26 0x1d243b987670846 0x1bec4a680a1089e) (w 0x1ab4389812908fa 0x1dcc0d9866e8253 0x62c228807d08fb 0x29041da44b3831a))) (q (q (w 0x9a225cc83702a2 0xd0448a41c7838e 0x11cc6444341961e 0x15060d186a28a27) (w 0x26ca2a1c9750539 0x1aca2a2c4c7139a 0x1404557414d829a 0x16560178c208af3)) (q (w 0x10622ddcb3b0431 0x10845a945cd8272 0x7fc34446138836 0x1a9a319c7550d8e) (w 0x1d42363c7870576 0x11ec3af877b16be 0xf4c1d947518902 0x1e1e2e38cd68ef7)))))) (q (q (q (q (q (w 0x9e23c4c22d0d7d 0x2d9c36547b7846a 0x1d643c787670d1a 0x1a340cc86ca8f7b) (w 0x28743cb879e8feb 0xcd240fc27b1007 0x20be34786cd1772 0x163405980af1a09)) (q (w 0x2a921cec243073a 0x3dc547483381f6 0x221e21385d49077 0x2a62404c8091439) (w 0x1e7a44ecb2703e6 0x30e43b648b981ae 0x22ee1448ba28edb 0x196a463c2390b19))) (q (q (w 0x6ec0dc870915a6 0x26540c541bb831a 0x1b72467c08101e6 0x1eec3b948e189a2) (w 0x18c247bc6f10d0a 0x264a47cc41b1386 0xa0c67e826905c6 0xb2c392490381ba)) (q (w 0x9400f87ca925b 0x2a840558a7a9277 0x9a24b4c93b0012 0x16f463d49758506) (w 0x20a43dd815103d2 0x74c0ec86f904d2 0x1b7e14487830dbe 0xd044bb820d1655)))) (q (q (q (w 0xa445cb47bb8992 0x1e4421985ac9053 0x3740d88a4504d2 0x20a43458b1b11d2) (w 0x76437c87bb17c2 0x74c3928771093e 0x3745a686f88867 0x247c297482981a2)) (q (w 0x24b24bec1f515b6 0x12bc262492d843a 0x14fc100803d00c2 0x15ec323803d82ba) (w 0x85c10e82cb0b7e 0xf6c67d406183de 0x1e3a257c3530403 0x1be45f082810682))) (q (q (w 0x1d1c2698783071e 0x16c42de82c904f6 0x2a4c159821d053a 0x29243c749918e4a) (w 0x26562cf84a69327 0x1e0c587838f1325 0x1d1c25384d3098e 0x24b439282c904f6)) (q (w 0x1e4414e85b10b7a 0x21c666492d9322 0x26561568995094e 0xda42e2855f0ee1) (w 0x2dfc37c8be1059a 0x14a412882db0836 0x2f466689c30f06 0x136c3a384a709a6))))) (q (q (q (q (w 0x268e392821d06ae 0x1e0c46985191a3d 0x129c26984c7017a 0x1c9443689a30e8e) (w 0xa5449682ad132a 0x1be2436c9910f22 0x24b613d8be116fe 0x1c424cac28f04e9)) (q (w 0x4ac09c86ab057a 0x4e438884a70bc2 0x2f8439249a3824e 0x268c3b2426984d2) (w 0x1be41458aa49347 0x34406c80e90d16 0xaa423c82c49363 0xaf42f042c58bc2))) (q (q (w 0x24b649687249367 0xf4c3c7829117e1 0x26e622b83c91636 0x106c21089c30f21) (w 0x268c4fd8765068a 0x27be3a384a7139b 0x7bc0fa89910e21 0xc6c113892c9323)) (q (w 0x76426486f904d6 0x264410a843f03a6 0x268c0bb85850b56 0x26c425380130f22) (w 0x27bc3b8844f0eae 0x2a5c0e1492d9902 0x19b41b6c96506da 0x6640ce86ab0d16)))) (q (q (q (w 0x1dc449687250326 0x24b664084a713de 0x25a45c08b471325 0x1aac388881d1652) (w 0x9ec15682bb0566 0x1bc4d888710ff2 0x113c3c887470eae 0x67410e8c810026)) (q (w 0x24b4112866d0e4a 0x24b44e68770925b 0x1c92496c4a70e8e 0x26e467049698366) (w 0x1dc43a384530eae 0x264649686c908a2 0x1c4410e8a7d0e49 0x1d94148897d0146))) (q (q (w 0x134c3c1849f094e 0x1d1c228877106ba 0x29a429b892d0d92 0x134c3c1849f0522) (w 0x9a437c49938e8e 0x125c43181d30f76 0x1a2c414891705c6 0x16bc3ab849f1326)) (q (w 0x134c3c1845f0c16 0x1d1c1ae8991094e 0x1b2422984510ee2 0x92c41f4269925a) (w 0x7644788ab71306 0x114c3ab89030df2 0x24b436484510ee2 0x149c14487249053))))))))) (q (q (q (q (q (q (q (q (w 0x2a92414c8290936 0xacc3c8490381ea 0x335c1568711017a 0x129c3da84ff0592) (w 0x1dc422f860b0b8e 0x1e4649686c908a2 0x9ec14089030df1 0x20a434587250f22)) (q (w 0x20dc3d482690f1e 0x180430287830b5e 0x117c25384d30c16 0x1dc43a3835d1322) (w 0x25a449686c908a2 0x24b436484510ee2 0x37458186de84d3 0x76421986f90f1e))) (q (q (w 0x6c425384d30f06 0x1d1c3458a830e4a 0x1dc422987570eca 0x9a4336807d08a2) (w 0x21b2219c92d0d92 0x172c388818b024e 0x1f42538c5f118a 0x7bc11284330372)) (q (w 0x19b449686c9176a 0x76c670468b84d2 0xdec2538c5f0012 0x1c9434581ab0d56) (w 0x1dc43a382251506 0x19b4219807d08a2 0x9a649686c904d2 0x10ce15e81430bc1)))) (q (q (q (w 0x2762253c2ad0619 0x76c57d466d80de 0x12c19684c48d17 0x204c49c84170406) (w 0x2dfa025ca1f0b7a 0x7d411a820395b6 0x131602a8cb2865b 0xa2c43183c5146d)) (q (w 0x85441f84bf09b2 0x219402c8b7f03b2 0x12fe4328acf0012 0x1c07e82250105) (w 0x7644328215097e 0x12ac3cf40fd907e 0x17b44d085890836 0x1adc38e8b7d0272))) (q (q (w 0x9a438d867b07b6 0x95c281872708fe 0x2ac07780a5051a 0xeac0048983015e) (w 0x1bfc0ec80fd03ee 0x2dfc41f80d1065a 0x19740cb817a814b 0x20dc1db822506a6)) (q (w 0x149c31f86350b12 0xa3438c872707b6 0x1adc33d871b0936 0x40407b81e3092e) (w 0x9ec052836b004e 0x76441f8b7f01a2 0x11bc58f871c814b 0x282400480270932))))) (q (q (q (q (w 0x9a4052822703b2 0x292055c71b01b2 0x28dc05540fd846e 0x7640b980fd1412) (w 0x92c55b40ab8216 0x76405586b711e2 0x279439340ab814a 0x76405583c907b6)) (q (w 0x6344dd40ab8e36 0x1a6431581670b12 0x11bc2808bb109de 0x13432e87270e52) (w 0x1c6456a806b098a 0x219411289ff017a 0x34407a81f70d6e 0x2824004824d049e))) (q (q (w 0x1bfc0ec80fd04a2 0x20ec13480a5044e 0x2ae19680ab0cf6 0x2ac07ec24b071d) (w 0x8e405240ab814a 0x16426c84bc8203 0x1fcc30682370012 0x2e5202cc865014a)) (q (w 0x1c9c394817b0a02 0x27fc05e865d032e 0x2a8407d80770cf6 0x28245bc86b701a2) (w 0x944126824b159e 0x29411381d9046e 0x11bc035810104d2 0x282202cc86500b2)))) (q (q (q (w 0x1640fb82370206 0x2ac07e80a503b2 0x17bc02cc0a50202 0x2ae11c8b7e814b) (w 0x1a6207ec373135d 0x31fc34341018262 0x16bc2b085048207 0x274c4b542378456)) (q (w 0x2d744ac447f89ae 0x1f9c04a847f88fe 0x8945418965097b 0x1a1c03e8073176a) (w 0x19fc26884d30d12 0xb0c66c44bf88a6 0x141615e85a0898b 0x16861e488e90c3d))) (q (q (w 0x327a30fcad704d1 0x107c2aa46ab8842 0x12fc61546c9883a 0x12fe0c68c8b0d0a) (w 0x1bcc32c46df8cf6 0x1be6408866e8de7 0xddc34183db0ecd 0x2d3a1dbc3b70772)) (q (w 0x9a2388c68501ba 0x31a413444fd89fa 0x13944f38b048e4b 0x4e460c8c148e8f) (w 0x1fd4393475781d2 0x14fc10482228ecb 0x79415f87930852 0x191c2de87e10596)))))) (q (q (q (q (q (w 0x1d9c15685830b02 0x8940358b5502f2 0x1df4393899f127e 0x1ab40fa80850dc2) (w 0x1ab2111c1270d96 0x174415d8773037e 0x46c2de83c90596 0x5e434685810242)) (q (w 0x1c9c3c9819d1992 0x94456d824f017a 0x7d43a482350df6 0x24ec5aa821d044e) (w 0x1ec00b866f0d96 0xa8405880090102 0x284402a812700d6 0x1c9c0ce81e08163))) (q (q (w 0x78647789ad043a 0x88a150c0811095 0x2844150807b17ee 0x1ec0f0866e80f7) (w 0xa94156812700d6 0xa8436581f50162 0x2c608c807b9422 0xeba0f0c16104d1)) (q (w 0x31c4fb891f0166 0x88e2278c92818f 0x25941eb844b0385 0x1cc112895909ca) (w 0xdbc2f7887708e6 0x88e04d8d0b0446 0x2592150c7a70e31 0x112c17045d1844a)))) (q (q (q (w 0x1cc23985d10386 0x134426986a90d4e 0x324c02981930542 0x21da225cd0b0136) (w 0x88a2e8c5ef1186 0x2a12111cc930896 0x25ac37387cf0986 0x174423980590dfe)) (q (w 0x10a40b0871b10ee 0x17bc00987290e3a 0x4b4393444b8d6e 0x11cc0b0871b07a6) (w 0x20dc5ed8a428ee3 0x3a430586010b12 0x106c4e1842e8f07 0x10be38c878308b6))) (q (q (w 0x1b9c217877110ed 0x10be0b0871f0e36 0x17bc217805910ed 0x1adc111844b085f) (w 0x88c217444b8d32 0xf5c2e9442f8d6e 0x21dc37f847312ae 0x1ca438e81610ba2)) (q (w 0xb7c21785ef0026 0x10be34c844b05b6 0x1ac0ec8a830cd5 0x4ac4e5826f12f2) (w 0x7941f8426f8d52 0x14fc48782cb040e 0x15ec32385bd02ba 0x4ac13785830b02))))) (q (q (q (q (w 0x1b74354886f112a 0x191c3d6420789a2 0x344552444b90ae 0x5dc13d86eb0af7) (w 0x16fc2c1890f0c42 0x1d14214812b0896 0x2ef410383ef0d3a 0xc9c62e8ca519ba)) (q (w 0x4c21781610446 0x9ec2bd8c0e8ba7 0x16fc2c1890f02ee 0x1d14214812b0896) (w 0x329462e83ef0d3a 0xb5c2c0820a8897 0x1b7439a86a904de 0x112c26882070ef2))) (q (q (w 0x2c3417089810232 0x31746528cdd177a 0x10bc0b082230ba6 0x21f2103c0530026) (w 0xb2c29f821d0986 0x82e15d85bd0c8a 0x3004030829d0e05 0xd4402286d3140a)) (q (w 0x1ac07380e105a6 0x272c0bb89c1082e 0x82c2c085b11026 0x21e4214812b0576) (w 0x7d447a406182c2 0x88c0308c7881c3 0x1866248053085e 0x5da073c1f71a2d)))) (q (q (q (w 0x16fc2c1890f0fae 0xaec21482390bc6 0x10bc1118c4918f2 0x100c22c420b80a6) (w 0x4ac5d6868704df 0x1a9c3b086c70dea 0x4c217806109a6 0xb5e0098c5300a6)) (q (w 0x4ac5d6826f0cfd 0x1cf434e86eb00c2 0x10bc16b83ef0e96 0x2e2030c0530026) (w 0x14c103812701c2 0x82c62940e180c2 0x18607080610026 0xe2416f84d912d5))) (q (q (w 0x2bfc0ed896315b2 0x3862398161000a 0x22dc4b584d9042d 0x262c00482df03ee) (w 0x5842398251047e 0xb74128898a8417 0x584239820b12ae 0x2b94448861684df)) (q (w 0x163400381e7041a 0x384242826f0c82 0x81c030847302c2 0x11dc19b8c5c80c3) (w 0x17602e8b3682c3 0x3172137c45100c1 0x1840b042d79782 0xd8c4ad893d00ce))))))) (q (q (q (q (q (q (w 0x95c12a825306de 0x11ac233846308a2 0x224c28482d682c3 0x137426b8bf10a62) (w 0x5860b084670a6a 0x94c0b8834300cd 0x6408f42d784aa 0x6659680c9061e)) (q (w 0xc3e32b81990ca5 0xc3c0d6819d0ce9 0xc3e1a78bb6835b 0x9345008b7f0d65) (w 0xb5c00c80670cea 0xddc3e88691019e 0x14c43382691136 0x1b2c36686bf0d6a))) (q (q (w 0x119c23184510026 0x113c050816108d6 0x25c2029c89305be 0x96c1d7838b0166) (w 0xe2e16f80cf00ce 0x224c235846708c6 0xc3c60e442f889e 0x195409980e900de)) (q (w 0xddc09c87d10d2a 0x3a41158bb08897 0x112c37d86ad0df2 0x2840b08269085e) (w 0x1a22225c053089e 0x144400c83af01fa 0x19ac03780cf05ae 0x11ac23384630232)))) (q (q (q (w 0x224c22780a102c2 0x1a1a26bc4d100a6 0x33c00c8067184a 0x3f41d7450985be) (w 0x118c06785110a12 0x113c050846b08ce 0x9bc44984d709a6 0x3f6029806f0896)) (q (w 0x15ee235846305ad 0x174e239889112ad 0x174c64880fd0cd1 0x112c13784d70af6) (w 0xb740b0844f09a6 0x275c0bb40fd9126 0x3a452b8ce30e32 0x114409c80fd0dd6))) (q (q (w 0x14c22780a102c2 0x8ac5d886a081fb 0x1d842e982690716 0x2fcc66e84d300de) (w 0x3f439e86650dde 0x11ac2338463089e 0x3f6029889305ba 0x8ac3ab846f15b9)) (q (w 0x5f4134858506ee 0x2ee42e980e900de 0x1d2c3388ca50ed2 0x4c07e8c530dfa) (w 0x224c16e844f0142 0x6443fe40fd80a6 0xe2c05c8697189a 0x31f4268870f0ba6))))) (q (q (q (q (w 0x1c5438187070cb6 0x11ac233846308a2 0xb74009844f0142 0x30720c8c0531126) (w 0x161442b88310746 0x110c06889250b06 0x294159838b0462 0xb7c235846708c6)) (q (w 0x644029813901fa 0x113c050826906ee 0x1a9a118c4511126 0x8c464887d10716) (w 0x584235846708c6 0xddc26981911126 0x8c622780a104d2 0x2ac0ce827b0cd9))) (q (q (w 0x134462e866b0bde 0x9ec144850884df 0x19a443b819d0cda 0x18413785d31922) (w 0x119c231844f0462 0x224c16e816108d6 0x134c0c880fd00a6 0x7bc407423188a2)) (q (w 0xe2c35088af0b36 0x1bc15981d90ba6 0x337438e822d0ec2 0x113c26982310cca) (w 0xb74235846708c6 0x64407e80531126 0x1f441c5869c8463 0x119c231826906ee)))) (q (q (q (w 0x1d2422780a108d6 0x644118873d02c2 0x33ac13a42319126 0xb5c00c84fb12f6) (w 0x8c403085110472 0x119c2318451089e 0x64407e889308d6 0x3341458bfa8033)) (q (w 0xddc4d7868f1076 0x1da403785d304d2 0x1e4c3a58671194a 0x64407e801918a6) (w 0x58423584670026 0x224c16e844f0142 0x292c13c401980a6 0x206c32a4053823a))) (q (q (w 0x9a457883770716 0xda444985d30cba 0x134c26886690cd6 0x198433886650cae) (w 0x118c22880130cde 0x440b0846b08ce 0x17442740fd889e 0x31c4fb89ad09b6)) (q (w 0x224c0fa846708c6 0x221a063c01900bb 0x16ac2de8413038e 0x16041a782e510ae) (w 0x290c0af85830b0a 0xe34391819d0502 0x1de439a889301d2 0x440638ca50dee)))))) (q (q (q (q (q (w 0x134422780fd00de 0x88411941918026 0xa044388ac5043e 0x1de40748723033a) (w 0x4414a86f70dba 0x16045c841c7889e 0xde402e81c6843f 0x4400c819106ee)) (q (w 0x134422780fd00de 0x3f402e878a81fb 0x3f600c816109a2 0x3f40c8c05d19b9) (w 0x31c43440fd8032 0x30da07ec45101fa 0x303428882d7047a 0x118c228820702ae))) (q (q (w 0x3f423c889308d6 0x113c59041c78032 0x74c5e482188463 0x3a43a48ce30b4e) (w 0x1aec22780110dd6 0x137411882d908a2 0x4c0e38cdf0936 0x3f40b0844f0032)) (q (w 0x19a07ec0c718ba 0x11ac23180cb181a 0x55c44983630032 0x26dc5ce88ea80cf) (w 0x90c2ed85ed0c7e 0xa245d181c784d2 0xddc40d423181b2 0x18434e826905b2)))) (q (q (q (w 0x4c3a584510d76 0x1c64227873b0e7a 0x1c64118867f00ce 0x1d2c39e873b0e92) (w 0x113c00984510d76 0x19e07e801902c2 0x1ab45b1812b0c39 0x31c35442338df2)) (q (w 0x342c11985011036 0x9a4268837702c2 0x8ce217806708a2 0x8cc26880c70f19) (w 0x23d2119c0670026 0x3bc0048bf71246 0x224c065805301ee 0x11ac233846306d2))) (q (q (w 0x64121845100c2 0x8cc0c8405381fa 0x1d52029c0530032 0x19c02984d1018e) (w 0x29443b4053889e 0x14e07e8053018f 0x64268805d0d11 0x620c8c06700a6)) (q (w 0x8ce07e81d90f6e 0x8c43c580b11355 0x28dc2688191166e 0x3f406380190466) (w 0x14c228844f02c2 0x8c434340b180ce 0x6405884d31922 0x14c0b080fd018e))))) (q (q (q (q (w 0x230c3c640b180ce 0x1ec459c84d104d2 0x2c43c9868f07b6 0x3f406381ad0032) (w 0x1144009844f02c2 0x2c6033806f00a6 0x13444dd821f0ea9 0xa2443c823301a2)) (q (w 0x6405887590d02 0x3f403380c7035a 0x14c228844f02c2 0x19c411886528163) (w 0x113c00986630cde 0x3f406380190162 0x22058c05302c2 0x15c10c836b11de))) (q (q (w 0x8743b081d90466 0x364430887105ce 0x1a0c1ed828900de 0x2c43a687670cca) (w 0x113c02980c7035a 0x19c07e816108a2 0x114402e886880a7 0x661b7801900a6)) (q (w 0x14e1ae880d1375 0x28f202ec85504d1 0xa7a033c2d9188a 0x13fc05e40b190a2) (w 0x64611c826882c3 0x9a210fc23d04d1 0x142c1344231847e 0x8e628782688467)))) (q (q (q (w 0x9a211ec4f904d1 0x11cc134423f89f6 0xb5e274847884df 0x9a2172c50704d1) (w 0xe0c13442e786fe 0xda6274838686c7 0x9a21b7c38504d1 0x13a4124437989ea)) (q (w 0x90e12182688493 0x9a21bfc4e908ed 0x2574134438391e6 0xe1e4f48268870b) (w 0x9a21c5c98104d1 0x266413443a38f5e 0x112e3208268885f 0x9a2231c9eb04d1))) (q (q (w 0x289c13444679316 0x103e274840e88d7 0x9a2239c8d504d1 0x2b34134447790b2) (w 0x135e2748af088f3 0x9a226dc95704d1 0x2dac13444dd96da 0x13e6503826889eb)) (q (w 0x9a227dcb1904d1 0x163413445079472 0x142e2f182688a13 0x9a2287ca8104d1) (w 0x27e4134451197ea 0x163661182688af7 0x9a22cdcc8904d1 0x51413445d3917a)))))))) (q (q (q (q (q (q (w 0x51e0a38268828b 0xb622edccdb04d1 0x23d413442d989d2 0x188659082688bc7) (w 0x9a20f3c1e704d1 0x143413446419186 0x194e2748bca8a1b 0x9a2123c24704d1)) (q (w 0x339c1344663946a 0x14ce29982688cdb 0x9a2122c24504d1 0x13a45d946c799ee) (w 0x1c6e68282688dbb 0x9a21ccc39904d1 0x13a4056474d9882 0x1d564298268815b))) (q (q (w 0x9a2096c12d04d1 0x144c1344759918e 0x1d4627487508a27 0x9a23b8c4e90f79) (w 0x2cf4134439d873a 0xb1627482c48ef3 0x9a2055c0ab04d1 0x13a43884485890a)) (q (w 0x1e3e53782688e23 0x9a222cc45904d1 0x174413445df8bbe 0x88e11182688ba3) (w 0x9a2103c20704d1 0x82c13440e181c2 0x18603082688417 0x19a134cbc504d1)))) (q (q (q (w 0x2f8c32e406789d2 0x3f607e846c89d3 0x6ba3c8c257162d 0xf8c3ba41af8362) (w 0xbd464b8bd487c7 0xa0464d42f5878e 0x1eb624f8c5c8f4f 0x1c6460782d90a45)) (q (w 0x1c9c651855c8f5f 0x1854474455d8cf6 0x17c645485f08f6b 0x1ef6001807f1449) (w 0xa4e1588ca90525 0x7dc3ebc2d715a9 0xc43281d90fc3 0x7dc53b47f380fe))) (q (q (w 0x13b415681608feb 0x17dc2b08627053a 0x1a54098898f0bf6 0x11bc1bf859d13aa) (w 0x1b9400986f10a8a 0x7bc0fa84c71386 0x15242658b2e82c3 0x136424a44cb8a96)) (q (w 0x307c087845c8ffb 0x1dcc39386ad0846 0x43e389877d0dc2 0xf4c684884314b5) (w 0x5540b6480d8846 0x263c35641558f86 0x6c425f47c38ee6 0xcd41bb8108901f))))) (q (q (q (q (w 0x2046261853a8213 0x1aca414c1990dcd 0x1bc40c9884388a2 0x213e34a86e70356) (w 0x2426885510ded 0x196403e837b0dd6 0x1b9c44786f10366 0x7ac08e4851909e)) (q (w 0x324428802f01e6 0x1bc40d98659031a 0x214642786e7111e 0x53642884510299) (w 0x2bf2429c40308b1 0x8940a648558166 0x8fc1bb830e90b3 0x1b94057813914a2))) (q (q (w 0x58c035801f0012 0x344125825700c6 0x2c2c5968097012a 0x11b420d8a970066) (w 0x213c0c680c903d6 0x114435980190dd6 0x214422780110dde 0x19da04ac859029a)) (q (w 0x25e42180951052 0x19dc04b85d70de1 0xaac2e94095812a 0x5360398a96812f) (w 0x7ac269846d0dea 0x58e37580190382 0x26720e0c0951309 0x2a5c50b88d316ca)))) (q (q (q (w 0x6454581eb0836 0x1bea187c0130dfa 0x1b9c33b83150f6a 0x191418780fd037e) (w 0x58c24181eb012a 0x113c0088a8b0032 0x49c50886e481fb 0x3f42c089790fb2)) (q (w 0x58c32c86f30dde 0x25437584d10dee 0x1bd207ec4510d66 0x1bac0f584d30bb6) (w 0x58c379430f81fa 0x114435980950fb2 0x2cb22e9c6ef0dca 0x1bdc0b180e11142))) (q (q (w 0x7ac26984d10dea 0x8740df86eb01fa 0x287450f81c104f6 0x1b9c2e985810b7a) (w 0x58e372830f012a 0x58e0b180130df9 0x2a3426986410de9 0x3f607e81630dd6)) (q (w 0x58e66e84231955 0x1c220e0c47d0e4d 0xc3e37f86970356 0x11f631f85270231) (w 0xdf22e9c7c30ecd 0x1c3c09885ff0562 0x175e3b186a90e46 0x1c72320c8470edd)))))) (q (q (q (q (q (w 0x340c3ae41018202 0x201c468845d0deb 0x1d8e2de85c50b62 0x1c643b7c96d0a45) (w 0x1dba3dacce30e92 0x6ac684476f8502 0x1f0e3c587230d52 0x18bc19184b10725)) (q (w 0x2fc2b685710bb2 0x27c1ba828104fe 0x105c2ff832f007e 0x16f40ae815b14e6) (w 0x16c42be85f90c4e 0xac414d85b70b6a 0x317201fc22b0262 0x27e161878f081e))) (q (q (w 0x131c6378cb910d1 0x11041b3809f017f 0xcc204fc3bd13aa 0xef4161809f017e) (w 0x87c11f409f9926 0x56e11283bc817f 0x150214dc3051555 0x2cfc38f43058362)) (q (w 0x165a182c6df060a 0x47a191c009159e 0x9bc544432f84ba 0xe4e16e84da8663) (w 0xe941fc87f119b1 0x1a2c5fb440f8f2a 0x150611283408883 0xaac04980630011)))) (q (q (q (w 0x1ca22b6c2250557 0x32f45f284210366 0x3d463389948ae3 0xcbe0dc832e8afb) (w 0x3cc5418bf103bd 0x1f4298857d065e 0x307c34a432f8372 0x15f637789130de2)) (q (w 0x19c456081a908b9 0xf432c41a98eea 0xadc468829d012a 0x158430086450352) (w 0x4c42fd88130afe 0x2e2201ec37714e6 0x6a6378870901ba 0x95c26880bd0e1d))) (q (q (w 0x18d215bc70304a6 0x1f1c292834f145e 0xddc38987050a02 0x165e38484210142) (w 0x19e415b87150522 0x9ec22887070e06 0x274452d42b788a6 0x17dc40988310c02)) (q (w 0xd241a78a948bb3 0x17de1bb85d90826 0x317c317c37b0011 0x70410e807d09c6) (w 0x2412345ca1d0fca 0x2e2420980e301d6 0x16f41bb81511026 0x1ab43c5868b0efa))))) (q (q (q (w 0x2104370822b0be2 0x17dc1e983d10796 0xddc268845108a6 0x1c9c1e985f68d17) (w 0xacc446468b8d16 0x1bc438f87730456 0x114414582910d16 0x3052345c37704f6)) (q (w 0x282387cab11116 0x2582345c4530d16 0x17642098349069e 0xddc148879307a6) (w 0x1bf4210868a8693 0x1f6614584510de2 0x5ac28081270c75 0xa4412982550ee6))) (q (q (w 0x220438f81b50566 0x284345841b0842 0x1a2e3ec845108a6 0x34442db834f1825) (w 0x76c10d81ef053e 0x49c09f81870012 0x5c40b583d3009e 0xa4412982550f26)) (w 0x2b840da841b0456 0x1a2c22887750692 0x13e22980a10fb2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602532670644250820614),(8,14362787926),(9,2072801),(10,1282437145588709876344517400990511179273355296),(12,1843409),(13,6973621448971180490896),(17,127008760782983),(22,1188999232510689289),(24,9150296712869919252510),(28,711654512695713825),(30,41875225577629767843194951449222537245),(31,20605366639579089140998808677160058909),(33,86871619780641),(35,777458384895057663468281143336),(37,20771337597365770280435595472101703706),(39,41875367564412906832410222486333546555),(41,29319845682366284872990737),(43,11812520075),(44,129208119910464),(46,1062978720179241074),(48,123705662603378),(51,5111781274953955726828090622935072),(57,15503794321),(58,5866758253904959512715),(61,1117021912754675832),(67,139103993143472),(70,65288783350142316842197135),(71,67706339863979995392180257),(72,66800826086393288456257672),(74,12214255649),(75,4219206719538094792724512328786034),(77,86871888822305),(78,239478555724302879372056982676053456799775627191435274),(79,1139533865859399713),(80,14362820694),(81,1135044010865787056),(82,15503646784),(85,127005942538354),(86,837769598262763635),(88,1400651923061030938),(90,116010826260627),(92,837756402578743323),(93,139104932315166),(94,139104597401788),(95,134154512982130),(98,527418073891008798754985894024),(99,1499200),(105,76472712258655138790621324),(112,129208119517298),(115,129204898586777),(126,123707273224246),(128,85766202417179),(129,15436283928),(130,13873068553795116367962),(132,299616249482075199291347124249),(135,5030592235064020652215315697631264),(139,4462667441652123926058495919726737),(140,16644915320),(146,83568923975735),(148,86447346525261846580297759),(150,16711958642),(153,859166961513258265664530341919),(162,6936818045460960821362),(163,103366643630194),(166,1040455223813054609),(167,544750443661998666759114227858),(168,3383607),(170,544750443661998666759114162314),(173,123157181874209),(175,26297162157928485549760526),(176,5132031516554771072587459449208886),(177,128653330227293),(178,995398333932773533),(183,9150422813659485626426),(186,299598114081900267279946555406),(200,12282388594),(211,123155772473377),(212,6288101630491383426676629151612953),(214,711652313672458273),(215,79171347030041),(221,871566008648087541979649007674),(224,1117015862554853409),(225,1013430876128878737),(227,3793263718511453111298992850067481),(228,9150296712868308394014),(230,203417369329699),(231,15532676456459941634086),(232,139104932823197),(234,1751956332824813574),(240,1761394),(241,118209782366343),(243,1058472917434712178),(244,3874275662226704924706),(245,14564114486),(248,2332739577330310856690096788619295),(252,1058448728715944075),(255,10551929459065653248025),(256,12618117929805699014681),(257,1040434330542162090),(258,11812552719),(259,1053966018467299442),(261,8671019180362273177714),(271,12550824050),(273,86871888511009),(276,15975398314778928013338),(278,79170877267999),(279,7896012694752607789190),(280,12013690994),(281,16712114290),(283,130872713745144500380434487),(284,16980549746),(286,134155586650226),(287,134154512908402),(288,842273747041968275),(289,102816619585650),(290,75264155689207495377870962),(291,9003006521148272238706),(292,837769598262722675),(305,11806461178467179749408),(306,123314123386405015691821122),(308,136904970133618),(310,27808651527870649867649046),(311,129208120270962),(312,842273747645980823),(318,11806208971389213605905),(323,29319808829440772280672285),(329,1053928079074238523),(333,127008157278374),(336,85767141728287),(337,103369872903525593663594566),(341,515036254982446490892715040910),(347,6863022048769909145624),(354,70126220780190092108185715),(363,15705333875),(364,1135043453391888462),(370,139104933027954),(371,118211795902578),(372,16617114724944771795730637837180223498),(373,139103993299061),(375,9150548930945954291766),(378,69521204589670400489865350),(383,14362001441),(384,11437274089915626496022),(386,123155772538913),(389,14564352151),(390,139103993036976),(391,1008908581581832225),(392,1121523315909263513),(394,124527033810824856198184985),(395,708156714351824009264122552334),(397,16926990787607296603275286),(401,1058442680126816390),(406,129208119943351),(407,9187451427392610050193),(408,8670992131822111547446),(409,117570471175457090184601610),(410,10551929440923711389721),(411,129758144512209),(412,309521584070553912365539541018),(413,129207784546474),(414,129207784546445),(416,136904701485232),(418,29319845736435318991872026),(428,12986944727088460570656),(429,12987052816778924777545),(432,14462612188244159823888),(433,117112149532786),(434,103367400738063698075705419),(435,14228791441),(436,117661972979827),(437,11812397191),(438,71032915311528201545785489),(439,118211661160562),(440,123159598211216),(444,134704335839346),(445,716158662683549838),(446,11843327642267988451354),(447,15436898419),(449,842273746773524594),(450,136903292018802),(451,129208120131698),(453,1121523315909501042),(455,127005942538416),(456,3732416480631746550397719739105311),(457,8671014676764995264626),(458,1058472368820109488),(459,123155771932705),(460,6936818045460558168178),(461,16617236399593237087901235419493253126),(462,1017931176080760946),(465,1058473471284658290),(466,127558181658824),(467,9187518997881372934296),(469,968374537145335946),(475,103372307846721725492936726),(477,96723216208173269390852128),(478,123155906691105),(486,122408203798455938494070850),(491,1067482319941329108),(495,29319808793399880902377501),(497,9298276029012705771609),(498,2434136767347830231678982132613144),(499,29319845736440270149992480),(500,136903762043084),(502,29319808829438021958082586),(503,1134992873239355453),(504,4021867631413578498082),(506,119311441690777),(508,1121525515402617049),(509,123709622419609),(511,27808651527886044909617183),(517,1117015867454570648),(518,27506309415048039130251290),(519,1121525515402584281),(520,96722588789159843437436960),(533,14832836784),(535,828762947421626482),(536,12987070831177367224352),(537,129205166923933),(539,16980345017),(541,710606902247952746125117874198),(543,1062978720179290282),(544,8671010148972286402705),(545,571983612040409045366091284506),(548,1134992876326101023),(549,124259109585010),(556,136903694426226),(561,1062978720179503218),(563,1099002568255373426),(565,136903694671986),(568,194620672491619),(569,124259378307186),(571,136904365793394),(572,124257230536818),(574,15939103901042480971832),(575,4766938249841535402564365845880974),(578,8671010163816297185394),(590,37783175050993312446734415),(595,139103992938557),(597,66497856766229733121884193),(599,103367622080973234130591759),(601,74959267574359262509932577),(603,127004801384586),(604,1022573837773095336522956595222),(606,2620652017295370160305546355870589493447893134),(607,1008889883777048600),(610,1008927826056290461),(613,139102986502332),(615,128658297323616),(618,222108463185998),(619,9297807598024261525520),(621,8671014676764995158130),(622,842274297670066290),(625,127005405356167),(628,1116992772810154000),(634,846779546565165170),(635,10403111055),(636,842274297670320242),(637,1098993770350174322),(638,124258908258418),(641,12685074598),(642,102814874525843),(643,136903292051570),(644,1017931175476478066),(645,1032495794575179479632694444058),(646,6899911046515599270002),(647,1058472919582457970),(648,6899911046513921441906),(649,1058472916428152946),(653,503638508511097502809358322311511610294306),(655,124527033810825405953998873),(660,16980476089),(661,71334297747797115429912608),(665,136904701304946),(670,963870386419859479),(672,136904701485201),(673,37783211921946417352228890),(674,139103993348317),(678,14351864145614343323654),(679,13651153631026661179442),(680,15771771019),(681,64475265903537215234865257122017591328),(682,14315123807345938333762),(683,122407096840672632358789126),(684,16617317561422626556905373725637033990),(685,1842027226129039394),(686,5030488237823707492900607262982204),(687,1932097572630560800),(688,3547451),(689,12986944724889504055321),(691,123155504037921),(692,3481873),(693,3547409),(694,62870046285213568077013134),(695,87421711769734),(696,1134986277444886561),(698,3514649),(699,3547417),(700,916113412467674390415538610231),(701,1135031908989550671),(702,4543710409452831285179094263054368),(703,3547421),(704,3383583),(707,3514655),(708,3547423),(709,12618009843415447429145),(710,15168151666),(711,14499591248083033849922),(712,103366643728523),(713,16980467897),(714,65288156192370657376477319),(715,41210611658978166511151803384044404792),(716,123160135016604),(717,124255217016946),(718,129757875871910),(719,139103993200816),(720,1044958269053542487),(721,11437526296992653131814),(722,1666430276136091730),(723,36574286156372784414244886),(725,3449143),(727,3547447),(728,3383611),(729,3416379),(732,136354878693581),(733,1117022462242324622),(739,3547457),(740,14647165200672710262850),(741,87421443301514),(742,12765556771658043711519),(743,14942313105852063088706),(744,123707608416320),(745,104581233990618070041378875),(746,15052993570294320398402),(747,579412159192072172141816504352),(748,859165147460450562867821469775),(749,136904701575282),(750,3383631),(751,100615582826610),(752,129205234262170),(753,842273747041992818),(754,1544770410074472480),(756,284755528881373903497283764246),(757,3514711),(759,1916992),(760,37782326473739374294351901),(761,130868618302245008253902870),(762,27808651527885493341773846),(763,309519770017741720812610314319),(764,3514715),(767,11806208973589243494429),(771,103366643826827),(772,14832738480),(774,127008761372807),(777,1058399244987883584),(778,1121524412534538294),(779,8671019180364488376496),(780,32947139672586426409041964),(781,8486213926217247629345),(782,27808651527870649867649038),(783,1058472919313989746),(784,124259176767602),(785,55616491349509745386061958),(786,3416435),(787,3449203),(790,1117015863494377505),(791,5866771764703304695942),(792,1135043453593067613),(793,708172432527603088907829780506),(795,37783396497499936803749944),(796,12550873242),(797,287236849089221411937397956634),(800,792356586808438597562869219360),(801,1135035764461666505),(803,3416445),(804,1292583126337929242),(805,931007081019835655304376189044),(808,3383667),(809,4543720310856012624776460537094176),(817,846779546565034098),(822,14094409842),(847,284755528844466904000756973590),(853,309514329630111447007919161370),(867,134155587002482),(868,117269494288334069109948482),(874,15503646870),(878,1135043461982658675),(879,123155503128600),(886,284755528844462396549617623062),(889,819734300642762767),(890,1008892084880891931),(892,1116971880478400527),(898,9150593984536695742522),(903,284755831075917288663650066470),(904,6937138746269610812900922909974583),(909,842273745968218226),(914,134698496884850),(931,139104060145840),(934,842273745229897842),(936,203424013377637),(938,139102986150002),(939,284755831075917288663582760974),(940,1017931175812022386),(941,19647221500734295620403217),(945,53339816976893019643354019357392298016),(946,1116979579208007713),(950,8486511163792654278743),(951,36574286156377732552253472),(952,846825948167934330899583098968),(956,824250001945419890),(957,12618117935304398225478),(961,106690950599804599530684447),(963,15975938816553603498016),(964,86871083008033),(967,139104060145778),(968,16443170982),(970,14832836817),(971,2629919),(972,19647258430245742634549270),(973,11437373169657520209951),(974,42041297796418856933272514776873041942),(975,10551947470165694996502),(976,708176662734954054389416337430),(977,1950155949793017888),(978,19647110820264355939172366),(979,309521584070553915114050027549),(980,3449209),(981,71334297747781722267123744),(982,16712024297),(983,931007081019646470582438789198),(984,284753715345052483775252078606),(985,129207784259722),(986,74960115953424575723175968),(987,102816619479190),(988,1292580927314640918),(989,1121525515335344295),(990,1058472368484376715),(991,2892091),(992,247613398103517356856353030178),(993,871584749691502666856381775959),(994,1059731987518848873676346228762),(995,309521584070549424160954171448),(996,15975290227836303171598),(997,129205166981262),(998,101167351931015),(999,86441553801713007995387935),(1000,37783396492986989851140125),(1001,1058439931279917086),(1002,871585959133831136440144814112),(1003,8634116675668878082163),(1005,86441775180659589822799886),(1006,4464548965583463874585),(1007,106393368057717874364260432),(1008,69823362059415187602063475),(1009,136355079839911),(1011,109962371203209),(1012,129758144102539),(1013,2629947),(1014,1445688469694595114),(1015,309514328670813196232205615135),(1017,8523359632990055522419),(1018,100067034882102),(1019,139103993348298),(1020,19647258394216945615552526),(1021,37783211944482009621430304),(1022,1067480120447869094),(1023,1139513522008596634),(1024,1117015867252736089),(1025,309512515282083774287235506198),(1026,13688047119174080364604),(1027,3514721),(1028,13023964301730452537376),(1029,13651113095329869389874),(1030,299616249703454172813558284317),(1031,1008889885924794401),(1032,1711498158918238268),(1033,3383643),(1034,2892123),(1035,2842939),(1036,1292565532004139034),(1037,37783211917454912755327005),(1038,103366643654795),(1039,458075596825053846703043764246),(1040,127005875372202),(1041,29319845722916825407553568),(1042,36574286084320138514333728),(1043,1445686270402904086),(1045,3579082724898160984081),(1046,26297162157928486757777430),(1047,708177871660773686612589207584),(1048,3449175),(1049,1040449723772100761),(1050,26599578080260235488083990),(1051,3383639),(1052,3088727),(1053,12282175623),(1054,86871888314401),(1055,127005875388566),(1056,9150593984536427307062),(1058,1121530462063755417),(1059,1117015865104793657),(1060,102815814008966),(1061,102815008776326),(1062,129205167063206),(1065,136904298406002),(1066,123709286932635),(1067,3416411),(1069,1135044010932404326),(1070,12765664863547799822362),(1071,11409694859),(1074,127005875323022),(1075,15436333086),(1076,15704768542),(1077,1135009371148263485),(1079,9298212941231439749181),(1080,19647110820264355939139598),(1081,136904835317790),(1082,15435685952),(1083,1884224),(1084,15436791894),(1085,102816149545099),(1086,136355281420464),(1087,14564270256),(1088,138553498763357),(1089,6494024117452704669832),(1090,3039553),(1092,37783211921949166198521888),(1098,9298212941231439978587),(1099,9150422813657874776121),(1100,102265185222683),(1101,9298275992726473170974),(1102,842257802848198790),(1103,1117021357562339383),(1104,96766688043142),(1105,1053944578527314058),(1106,136349642858551),(1107,15975272211790069907487),(1109,1008875042450677819),(1110,14020088512500852293692),(1112,1121530462734844065),(1113,129207784136843),(1114,1062972671053398160),(1116,86441553675610017862246425),(1117,309521584070549423609721593878),(1119,139103993348266),(1120,9529810983),(1122,129205167063182),(1124,9003069507215249072192),(1125,1116992773749678110),(1126,309519768837001462063827255318),(1127,6862909458781977124999),(1128,11585073225236054728730),(1131,1116994974383554617),(1132,126456052449450),(1133,1693481561116835896),(1134,128653061644312),(1135,702630265642000443),(1136,15704121379),(1137,1117022465396703432),(1138,136904298930380),(1139,837756402512576655),(1140,16712007896),(1141,13872496542762007986201),(1142,113643639274792352479641625),(1147,614085966046746482738434072614),(1148,1117021908258005085),(1149,36574286124867380379582496),(1150,119311374540934),(1151,284753715345052498618726211606),(1152,12282175635),(1153,1040432681274564761),(1155,188022327369750),(1156,1292566082363932698),(1157,1139513522008613021),(1158,16926990841650492131688462),(1160,130307833176253),(1162,136904701509808),(1163,29319698144468883111936022),(1164,1135035757279961163),(1165,1292596872448065618),(1166,66496823744058005491163275),(1168,29319698112917294823981070),(1170,10552375365456609140758),(1171,12765709902292852490266),(1172,29319845736440270149648410),(1173,35063091961364546388115530),(1175,5866758253904959512718),(1176,102815746965565),(1177,1396214294534086678),(1178,16926990841650492131721238),(1179,12987052816778052313120),(1180,37782916774043986778521632),(1181,129205166858375),(1183,11409694862),(1184,123617277192009961460531234),(1185,515044718053493116103726055562),(1186,1544764912113598486),(1187,136904701313113),(1188,130307900211400),(1189,29319845736436971480547354),(1190,10551929453568162258970),(1191,307044495029306091031447011394),(1192,16980345011),(1193,129207783481387),(1194,963882484068057287),(1196,1044962122311319752),(1197,136905574113496),(1199,12765561280205473407007),(1202,129206375022737),(1203,73752592536779443454320793),(1205,129758144512204),(1207,129758144512075),(1209,1121523315976618184),(1210,11437526291493953937430),(1211,136905037242576),(1212,10551893412126692425745),(1213,101167352135815),(1214,136904970141883),(1215,67707963312575267686416417),(1217,100615985488010),(1219,139104597278925),(1220,14020088509750865256508),(1222,262474119589653374185372729350),(1223,12765583798204147130397),(1227,96718677800160054364004384),(1229,9298280538115193675984),(1231,1116978477548183583),(1234,1540340479806816278),(1235,309521584070549411513952895005),(1236,1139544860908806301),(1238,96768433021074),(1239,36573216146123571549315086),(1241,129205166907546),(1242,856757873700763987041237721114),(1245,10551893412126692392977),(1246,86748101947868244244430873),(1247,7708108006276379231926934898696224),(1249,16980467932),(1250,139103993299149),(1251,3039579),(1252,584370567149827868812546342960),(1255,1121515618388508818),(1257,1049465722005758094),(1258,139103053611165),(1261,11806353092076122865689),(1262,127008761372873),(1263,134702725046426),(1264,119311374639259),(1265,1558361479949549659),(1266,136903694672038),(1270,968375087236464774),(1272,299610809352780439751368302624),(1273,127008761258150),(1275,12550750362),(1278,1135009921911193679),(1279,136904701304998),(1280,36574286205931623916429337),(1282,193138594659002634868287946758),(1284,12282282134),(1285,127005875159175),(1286,127005875232903),(1287,1585386372356243488),(1288,15772115098),(1289,1044962122311344342),(1290,136903761952921),(1291,16711999704),(1292,16711876809),(1293,119311374639250),(1294,11806479192865622130720),(1295,11806479192865622065184),(1296,139104597278907),(1297,1134993974026280990),(1300,102816619405466),(1302,129208187363533),(1304,616563959642325039907743424544),(1307,963857191877664907),(1309,9335169523212271427798),(1310,36574286124867380446691360),(1313,10551929453568162258958),(1315,963886882651439303),(1318,9002857885867223261337),(1319,11812429963),(1321,128102769434758),(1322,1670883296013762582),(1323,86871082909729),(1324,12618090910408166268950),(1325,12618090910408166268998),(1326,309521584070535900715876286496),(1327,8117283551094550700171),(1328,27808651550416138681237526),(1329,1053965468308422689),(1331,139104932823228),(1333,16926990841650492131713038),(1336,1121523865665241272),(1338,116009685147786),(1339,15704965174),(1340,1116992773347090489),(1341,129205167079578),(1342,309514329630138468605683433504),(1343,16712007869),(1345,11141259406),(1347,11140472847),(1348,126456051654710),(1349,15436529718),(1351,12282151047),(1352,86749725833339073035247648),(1353,37781330205425513064038426),(1355,123709890822301),(1357,13651153631026661310546),(1358,571996609764109550677930729494),(1359,9335110970366580048016),(1360,98416425255046),(1361,12550619275),(1362,127005942538390),(1363,83569394008097),(1364,11806208973588706598929),(1366,9335151502765642449052),(1367,111829918476942290041921591),(1368,11437499272096421175334),(1369,1878064273109434418),(1370,963870386017198219),(1371,828762947891486858),(1372,118207768879242),(1374,12986944725439192760335),(1375,123155906756641),(1377,1035952721482965170),(1379,3039585),(1380,284755528881373903497283764250),(1381,103366643810474),(1383,10671505551),(1384,138554170474672),(1386,1040455773099180166),(1389,12550873258),(1391,121510397894802),(1393,106394770402076797124223008),(1394,127558450053296),(1395,101717107851414),(1396,1008908581582118970),(1397,139103993397424),(1398,702640713217220636),(1399,1116971880478941265),(1401,53198639723788536736989320),(1402,6899802946929194852494),(1403,716156463526068362),(1404,129207784398986),(1407,127008761053319),(1408,9799082127),(1411,16443203767),(1412,128655344140454),(1413,65289410557456870878118033),(1414,1135035764461805769),(1415,136905037242544),(1416,37782289539703984942719001),(1417,130307765616782),(1418,963853889651286094),(1425,103366643630227),(1426,103366643671187),(1428,16443596987),(1430,7969822190145430036616),(1432,74961998034774437586477204),(1433,1008925627905581208),(1434,101167351980179),(1437,1117022462242324647),(1440,1950076232918024206),(1441,792721506018967691),(1442,12802603403636021887036),(1443,136905574113464),(1444,136904701509777),(1445,284752808613717738307371589654),(1446,136904768413846),(1448,284752808613717738307371589657),(1449,129207381229632),(1450,129205234262192),(1453,968375087236792473),(1454,1058473471016042667),(1456,309521584070549423607439925273),(1457,1116978477884440669),(1460,104576695600647841765384221),(1463,3579078221848289452046),(1464,102816283967549),(1465,4543794596931363035288839407141000),(1467,8671005667366314361008),(1468,101167351849095),(1471,127005942538418),(1472,102816686727318),(1474,1040418382992457758),(1475,1040455773099319430),(1476,11437499272096421175318),(1477,139100771729562),(1478,11843372711803125203004),(1479,85765866643483),(1481,3039519),(1485,11811512359),(1487,1053944579198402698),(1489,309521584070549423609117614102),(1492,136904701313203),(1493,127008761233591),(1494,2398346975798534291481),(1495,1008923976825790611),(1498,11409809553),(1500,1135009369000501275),(1501,284755528844462396551161184281),(1502,15705227350),(1503,75264635291046463315312792),(1507,129207784308875),(1508,1040455773099180175),(1511,101167352119431),(1512,1670868451063119914),(1513,648571678695759951),(1515,139104932790425),(1516,1558361475654434842),(1517,12617969311018599497743),(1518,1121530462734844057),(1519,139103992938577),(1525,136904834859098),(1526,85767141941275),(1527,206716307021912),(1528,136904701575352),(1529,963870381855465495),(1531,102814874558598),(1532,102265185853575),(1534,6789122481387425939592),(1535,9335043381186522202265),(1537,127004733890631),(1538,1135009371148230714),(1539,139104060145843),(1540,100615582834826),(1541,5903674260600472608903),(1542,103916398821404),(1543,1116992768381034553),(1544,75263491412736369298186390),(1546,111829881506892948957519927),(1547,1135035756072149085),(1549,86871888371745),(1550,12765664862997775466522),(1551,29319808829438023770046493),(1555,626472924513693461712236642456),(1556,12617964804669589348383),(1558,1116976276981882958),(1559,106394622395774242019573792),(1561,13651694059681800183858),(1569,139098825097246),(1570,138544975421518),(1571,53198639705774138227523718),(1573,9150548933144977547322),(1574,837755300987248698),(1575,8634040080387332194393),(1576,15436873824),(1577,16913318012),(1578,1035907084434268175),(1579,9150233644879191466009),(1580,1035896640617848925),(1581,2398324453952106733582),(1582,1917158),(1583,129204428611723),(1584,86871619936289),(1585,284755528844466903997535723542),(1589,56825306493165181198278796),(1590,1121523315976642774),(1591,123155906150433),(1592,1035914782559707169),(1593,6899793937529641377825),(1594,819738700904136727),(1595,123616354697178089867509794),(1596,1884250),(1598,15436562490),(1601,14832722058),(1602,37783211921949166131413024),(1603,27506087995559712257204238),(1608,16644882552),(1609,123155906789409),(1612,11437814554856864014358),(1614,972865490711134344),(1616,15704997946),(1617,136351656902713),(1618,16913350780),(1619,702640711069343775),(1620,128653330079772),(1622,12765561280206010277919),(1623,9297870661063897899023),(1624,37783396411922745173434393),(1626,64987511238522682488291475),(1627,86867928891425),(1629,123154966626337),(1630,79171347496993),(1631,8634085111984552419361),(1633,1053965468711075873),(1634,15975443353523980730400),(1635,15705309280),(1639,1121530462130888874),(1640,571996609764109550677863374870),(1641,11843057410895304146969),(1642,15435776079),(1643,11806974655895244832800),(1646,1917018),(1649,136351656296505),(1650,1040449173076623459),(1652,10551947467966604615705),(1654,819721658675241017),(1655,15237447501882203758617),(1656,136904701427878),(1657,1040455769877831814),(1658,1135030262003638302),(1660,15839133777),(1662,12618009843414642122777),(1663,8117288054694178029595),(1664,842260001467932702),(1667,127008761258119),(1668,12987052816778924843040),(1669,86871888756769),(1671,29319845736435318991872029),(1672,284753715308100463677694885914),(1673,3579078221298600763421),(1674,13651613032275862511698),(1675,12282175626),(1676,4665345428723485860579278326063130),(1677,65287861012938631364616327),(1680,6936782004019558301836),(1681,10604134430),(1682,837756400498614302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32f431f8225046d 0xf4c2808a5d0a4a 0x1da415982910ece 0x13c377875d0e3a) (w 0x114422980a104f6 0x20142bc404f8516 0x5c4148874882e3 0x1bac3a58c450566)) (q (w 0x13c39e873f0e32 0x114c05084510516 0x17dc5188800809f 0x1a1433f86830842) (w 0x13c36f867b0d1e 0xadc22980a108a2 0x13442c98688809f 0x164e02782910693))) (q (q (w 0x331c37b83d31695 0x327406884d10232 0xb8c2cc8309036a 0xb5c24989591426) (w 0x95c29480bd09b2 0x114c1458253086e 0xda2184c45104f6 0x61c10b468b8742)) (q (w 0x1c07680b703f6 0x61c5278b9e8fb3 0x1fd426885d68fcb 0x84c0c5818d036a) (w 0x2b3c10b47f183f6 0x29da3fac7e50fe2 0x59c0d384d10bae 0x85c0fd888300a2)))) (q (q (q (w 0x1fd40c48181022a 0xc3458487d90fca 0x10dc12582550d16 0x1144184828b04a6) (w 0xd2422980a104f6 0x45602782b70b26 0x1944164829709e5 0x182c30084b10b8e)) (q (w 0x3424494801507ce 0x2bda00ac3d306ee 0xdec635892f00c6 0x1e5464e430980fa) (w 0x95418481850122 0x2754019807d04a6 0x540c68cbb072e 0x1cf413d84830836))) (q (q (w 0x1c6439f872b0da6 0x2843a4843708a2 0x45433f829108a6 0x2202027c2b7009e) (w 0x2122048c41b086e 0x4562298451175e 0x32741e481a71591 0x126466e801d198e)) (q (w 0x24408a81db1506 0x6140c381f505ae 0x44093817f0286 0x114c145863915b6) (w 0x256c400411588a2 0x50c04889290792 0x114c12b8639024e 0x1a0c340837708a2))))) (q (q (q (q (w 0x13c08a86df0d0a 0x2002027c45108a6 0x1a3c24e83c917e2 0x24634086830d0a) (w 0x19ca08ac515184d 0xa9c485812707da 0xc74263868884ab 0x254215bc37707ce)) (q (w 0x95460382b70836 0xddc34281151002 0x19fc04886810d06 0x114c228804f0dbe) (w 0x114c33f8091057e 0xd92048c04f08a2 0x116c1f38601106e 0x25f416b411586ee))) (q (q (w 0x2fc424f8c6d04ab 0x19442d242b788a6 0x49c30084b11716 0x1d14494845b07ce) (w 0xafc2a480bd0836 0x28f448581628613 0xc2427f82511652 0x1d241bb83d300ce)) (q (w 0x114439e873f19c6 0x101a184c4530022 0x61408d811f0626 0x97428c8b8b02fe) (w 0x946228845304a2 0x242c12f83ad1559 0xc4e15f854908a2 0x2a8a18ec3d30939)))) (q (q (q (w 0x33420343498296 0x1e2a066c11b0246 0x1aa439186f70f4e 0x6d444084d10f1a) (w 0x341c24c801d019a 0xb5c22980f303b6 0x312066c4511206 0x84c1b4892f1142)) (q (w 0x8ec4fb80b7041a 0x245d780ed0186 0xc241a480cd15aa 0x114c2288903056e) (w 0x1ff457f40c585ae 0xc4c11d800903b6 0x31415f82510a8e 0x31616b82b70692))) (q (q (w 0x24066c1db0f95 0x7d44fb8187175e 0x11441a48453018a 0x2ed421981a6818b) (w 0x27da128c45103ea 0xade5da81a70286 0x8ec5678af70315 0x277c06482bd04be)) (q (w 0x2122189c18d0286 0x1f41128af515fe 0xb5c15b8313034e 0xd24062818d04a2) (w 0x31602784510122 0x134466381630f85 0x34413585ad100e 0xb5c3f289730316)))))) (q (q (q (q (q (w 0x94622980a108a2 0xade4b2847f1285 0x2a0c0e9825118be 0x8ac03e822500e6) (w 0x114c1878397034e 0xc8a128c18d08a2 0x3282189c22509c6 0x9ac2d485b30532)) (q (w 0x235c2cb87148693 0xd2411587070e06 0x34463580d3055a 0x25cc0c5806314be) (w 0xc4c16b87e503f6 0x1cc541837b03a6 0x7bc229807d044a 0x25412880c9031a))) (q (q (w 0x244445a40d388a2 0x5a40b3820d0c12 0xc0a0805115aa 0x114422982d703f6) (w 0xd96109862e8693 0xd408d43ad83b6 0x2425a80ed0b3a 0xfb60fb845315aa)) (q (w 0x32f41bb85d90829 0x211c4e444338ae2 0x97c15684330e3e 0x274c0e08a3b0dba) (w 0x126424b84b5093e 0x874093801d0792 0x8640c5811b023e 0x1404080f30492)))) (q (q (q (w 0xd240fb83ad07da 0x94406480d31976 0x240c050818d012a 0x114c22880c5009e) (w 0x3ac071898c803b 0x17ac31383b9182a 0x16dc2da831f069e 0x8ac1bb829f1a22)) (q (w 0x20410788a081a7 0x172c071c18b0236 0x49c37a81b50192 0x1cfc38486f101a6) (w 0x28436c87310eba 0x7dc25481ef08a6 0x7dc2e541c188a2 0x94606180088493))) (q (q (w 0x270c35740e381c6 0x4841e4842b093a 0x157c314425f9142 0x11bc4e18c150836) (w 0x83453e8ad50d5e 0x404576825f043a 0x3ac2ac41018262 0xc641a783b914b6)) (q (w 0x180441b88130826 0x1a5c574812f0376 0x40438587010d9e 0x7412481c106ee) (w 0x6d400480c30132 0x13c228890303ee 0x120c06284530142 0xf245f8876681d7))))) (q (q (q (q (w 0x16dc403845f0fbe 0x8ac1ae82b10532 0x1c7438386650d42 0x70400e81ef01d6) (w 0x13c062890308a6 0x1a52075c1b50906 0x3ac37786e50262 0x6d40278903018a)) (q (w 0x4842cc803481d7 0x307c01e83c91386 0x1a52080c3770846 0x404349869b01a6) (w 0x20540dd412f8952 0xddc0978ae9082a 0x6d422884530142 0x201c5078120825f))) (q (q (w 0xa7c10e85b71142 0x1a84115835d0eb6 0x1bbc38e87070cca 0x9240e080eb025e) (w 0x6d400480c3003a 0x13c48181ef03ee 0x1a72075c483018a 0x3ac39e87030202)) (q (w 0x38c0da80090186 0x92424181c103ee 0x13c2288903003a 0x7622980c50142) (w 0x19845f6875b0d39 0x1cdc06941018e32 0xf4c0b08bf10dc2 0x4c460f803d0792)))) (q (q (q (w 0x7040c684a90846 0x13c481800303f6 0x6d408083770906 0x76c10c821d0372) (w 0x2840f784510102 0x305201ec453018a 0x106c238845d158e 0x1abc2ab89c30c1e)) (q (w 0x1a545768a7d01a6 0xf434c86930d36 0x7bc22980a10202 0x63410e84a90016) (w 0xc0fd81c1036a 0x2040ed82190372 0x120c02780c51206 0x5641a880888017))) (q (q (w 0x204c1658413082a 0x182c30085c70ad6 0x2ba432d81bb06ba 0x2c37f87030d2e) (w 0x87422980a106ee 0x7ec0e081b5031a 0x76c10c81b90006 0x31422889030102)) (q (w 0x2aa2005c483009e 0x1a8411582b10fda 0x1bbc38e87070cca 0x3140dc81b50016) (w 0x8740f7804f1206 0x2e04081db0432 0xf2414f87bf08bd 0x3cc0c5811f024e))))))) (q (q (q (q (q (q (w 0x7466e403d8102 0xf42b780898216 0x1c1c11581ef0192 0x13c48186ef018a) (w 0x19941ae8cbd0216 0xf6228875d0e7a 0x2407180a70c45 0x7dc01e8249119e)) (q (w 0x42c062804f19ba 0x1c1bd82b6807b 0xc4c1128073176a 0x1f40dc845319ba) (w 0xf4c157851a81c7 0x117c13e82cb143e 0x54440386250b7a 0x40611585ad0b52))) (q (q (w 0x1d9c5f887bb1429 0x74c10e81010b46 0x1b5c241821b042e 0x1c1c115871d0ebe) (w 0x19941ae8cbd0dde 0x1d740718cdd09a2 0x13c48180c50142 0x114c228873d0216)) (q (w 0x2b3c0618622825f 0xf409780810312 0xf6085804f01c6 0x5fc097800b0111) (w 0x42c071803d0306 0x175c636889e807b 0x240c0f580eb05ae 0x63422980c5009e)))) (q (q (q (w 0x226085800b036a 0x1bdc44f87f115a9 0x114c0758bf105ae 0x5fc062804f1206) (w 0x224085800b0302 0x17c401f400b89a2 0x1bac34e822b0846 0x240c00587190e06)) (q (w 0x28401e8377009e 0x634229810b018a 0x1344069400b836a 0x1c2437886f5007f) (w 0x22636c87310e7e 0xa7411582b10dcd 0x263c2fd8561053e 0x2c04440e38262))) (q (q (w 0x1144481848303de 0x314050803d009e 0x2e0da84530216 0x1234356840f0a69) (w 0x40445f89c30b46 0x29f435784d10d52 0x1a5432a8aed0456 0x1a5c35286990d26)) (q (w 0x74c05084830d3a 0xd3c38140eb843a 0x20341e98c1f07ce 0x43a080c42306ee) (w 0x454381412f95de 0x4bc5f883c9183e 0x3ac21183770202 0x284027890301d7))))) (q (q (q (q (w 0xf4229810b018a 0x85c10d81b5031a 0x4be22881830016 0x1bd4158837d1551) (w 0x1bc433381598d46 0x874097871f0e12 0x60c0da800b042e 0x13c2288903018a)) (q (w 0x211c163400b8216 0x16c427f85bd168e 0x1c7c10e88d10c76 0x103c0b5412f8de2) (w 0x2d1c24f8bf104b6 0x33920b0ccc70192 0x19442d18c1503a6 0x211c16385bd02a2))) (q (q (w 0x4bc09381610ee6 0x1bc433381590456 0x331a097c21d0e3e 0x28ec08f41bb917e) (w 0x74c10d81890192 0x56423782d70e1e 0x1dd410e86f10cce 0xf4005812f0566)) (q (w 0x31438484530142 0x114448188470e3e 0x1dd40dd810b009e 0x1c7c005812f0566) (w 0xf4384804f1206 0x114408580c50142 0x12dc10d412f88a6 0x5840c38141027e)))) (q (q (q (w 0x1bc43338159025e 0x1144481871f0e12 0x2c08580c5009e 0x251c52c412f843a) (w 0x34413585ad0bd6 0x240a0818b02b3 0x86c1bd81d303b6 0x42c06280a1009e)) (q (w 0x586005803d08a6 0x30405b8c1106d1 0x56205bc45301da 0x2b3c10d818b03a6) (w 0xf422980a1016e 0x13c0628ba90016 0x61c0b040b78216 0x3ac10d40b7816e))) (q (q (w 0x13c48184530142 0x4bc01e810b018a 0x992075c451034e 0xb2c13e845f18ee) (w 0x1a6c32a8aed06b2 0x1a7435286990d26 0x171c2fc8807131e 0x11bc60a862b0c52)) (q (w 0x233c075821115aa 0xf41bb8451034e 0x114c08580c50142 0x3ae097821d0016) (w 0x47c08d829b0069 0x6241088acf0182 0x136425d41598102 0xf4c23781190926)))))) (q (q (q (q (q (w 0x17ac3128a59182a 0x20b42d685a905c6 0x15bc0c580d104d6 0x56410d81d303b6) (w 0x13c11580eb016e 0x314050803d06ee 0x4bc00584530216 0x254420869e816f)) (q (w 0x62c0688bf101d7 0x56410d81db0ade 0xf422980c50142 0x1bac1ae81eb0016) (w 0x13c22889030cb2 0x1a520b0c12f0216 0x19641ae816107be 0x240c05b86eb0dce))) (q (q (w 0x87401e810b009e 0xf2408a40b7825e 0x2ba4080810f17e2 0x1c0c1ae83770d2e) (w 0x40637f865b0366 0x17a41e48bf10e09 0x1bfc32d81b30142 0x10845ff8714821f)) (q (w 0x62c068810f0836 0xdec0ed80090282 0x2dc08081590436 0x114422980a1025e) (w 0xf408580c5009e 0x1f8400440b78016 0x10844e18714821f 0xc0fd812f8836)))) (q (q (q (w 0x3cc0c581271296 0xd740d9837b021e 0x1c0c384865b0202 0xf41bb804f0dfe) (w 0x114c08580c50142 0x2dc107820d0016 0x32408f410188a2 0x296c60184f28283)) (q (w 0xa7c2b085ed0c56 0xddc1e481eb0456 0x29c0a0815282b3 0x49c02d8159023e) (w 0x28402789030316 0xf4229810b018a 0x506107820d03de 0x50407680f3021d))) (q (q (w 0x114c05b820d0202 0x131401a40b78016 0x324596816702d2 0x42c027800900a2) (w 0x3cc0c280ed0016 0x8ac4a2410188a2 0x5061e481eb14b2 0x1a7400481f71951)) (q (w 0x7bc1bb808901c6 0x331c1e9811882a7 0xab427f8a4c82b3 0x16cc31282991016) (w 0x7bc115826b0b52 0x3ac1ab856c82c3 0x40419781610de2 0x284241814102a6))))) (q (q (q (q (w 0x2b40c080d1007a 0x42c0278903018a 0x624079810f03a6 0x2b6228845301da) (w 0x2b400481f71941 0x42c06280ed01e6 0x6e40178122815b 0x2040ed8219016e)) (q (w 0x942075c10b009e 0x2c05b811f1686 0x2b4075810b009e 0x16c05380088203) (w 0x6e403e892f023e 0x42c02780eb0202 0x1a4c01f40a7815a 0x344407182d10d3a))) (q (q (w 0x2ba4494403f86ee 0x4fc044803f061e 0xddc093805b0012 0x294c24b403f83de) (w 0x30403e82130236 0x452075c1b506f6 0x1c0c384830f15d2 0x43e03e892e8203)) (q (w 0x1a74268801d0d51 0xddc080808901c6 0x7ac01f810f03de 0x28401e80a70792) (w 0x314027890308a6 0x114405684830216 0x2d0c0758008803b 0x43c00580b7003a)))) (q (q (q (w 0x28424188fd007e 0x2b401e8453018a 0x240c05381eb0792 0x2e085804f08a2) (w 0x6e40178bfd119d 0x2040ed8219016e 0x31402780ad0016 0x76c10d400b8216)) (q (w 0x89405b401d8102 0xb8201ec00b042e 0x21fc01fc4070682 0x228409140898752) (w 0x62405b86230112 0x7401e807d0306 0x1144085804f0016 0x209c4ed400b88a6))) (q (q (w 0x1a8411580dd0562 0x1bbc38e8683024a 0x1a545768bba803b 0x741bb8c1f0ce6) (w 0xac411485ec803b 0x1bc438886a30dea 0x442b3801d0e3e 0x200424f85a0803b)) (q (w 0xd74329403d8022 0x1c0c38486e50cb6 0x442b3803d003a 0x318c5e9873c803b) (w 0x1e1c66e408995da 0x1bb4305871d024a 0x22606e808908be 0x1bf437b81f5153d)))))))) (q (q (q (q (q (q (q (w 0x1bbc375849d09a2 0x17b2044c5670112 0x1c44663827f0f0e 0x442b3871f0de2) (w 0xf40088089014f 0x2c229801d0122 0x2c5439f401d88a2 0x92c4c182788113)) (q (w 0x2460ec838f00ae 0xb5c5e4401d803a 0x2b610a821903ea 0x134434482c30619) (w 0x44341849d0d1e 0x1bdc25382c8816f 0x1bb42c586fd18ea 0x171c2688377093a))) (q (q (w 0x117c30088370c16 0x37425c40c586ba 0x328c00886ef020a 0x31430287a90c02) (w 0x44651835d08be 0x38e20d879c818b 0x127406e86710bd2 0x19bc32c865d06ee)) (q (w 0x4405b80c50cca 0x38c03340b79946 0x1c0c1bb80dd002a 0x19fc37583090e92) (w 0x1cf4369872b0e32 0xf450b8ca3016e 0x114400585670906 0x2442298011003a)))) (q (q (q (w 0x29c2d781a8802b 0x1c7c13f87110bda 0x7634280110de2 0x11440058015007a) (w 0xfa00ac4530122 0x102c43f891506e2 0x11440058453002a 0xf2450b8800802b)) (q (w 0xf6005845308a2 0x19c05e8a0d0fad 0x140c3c887490512 0x1cfc22981d913fe) (w 0x2c33f871908a2 0x9fc2f2858a807f 0x19fc1bb803f0dd6 0x159c39e873f0e32))) (q (q (w 0xf410e84510016 0x296c332403f802a 0x201c22f835d0696 0xb342de85c5106e) (w 0x9fc24e868e8123 0x2d1c0f581250a2a 0x24413d8ca317e2 0x31d41ae86ec814f)) (q (w 0x29c38e867b0cba 0x2ada00ec567003a 0x29e0ec84530fe6 0x2f43b988ed0ee9) (w 0x27fc28187910f52 0xb3404885c1198e 0x764053827b009e 0x114c01f801d014a))))) (q (q (q (q (w 0x874228800b0ace 0x260a00ac015007a 0x8d4281883f0c0e 0x5400880a103b2) (w 0x76112801588a6 0x1f40db856f0315 0x201c22d8710807b 0x404383403f8bd6)) (q (w 0x22045ef8162809f 0x201c01f871108be 0x13c55885ad0bd6 0xc1400888011946) (w 0x10dc1d288e8807f 0xe9c24f847f099a 0x85c2a08915161e 0x15f4027409180e6))) (q (q (w 0x74c0088801007e 0x1144182807d0432 0x5400e84e3007a 0x1ca201fc4530016) (w 0xab444082c90aba 0xc1411d8b251716 0x11f42e380091946 0x5fc4ac849b11ee)) (q (w 0x21ec4628af305ae 0x2444008ca3007e 0x74c01e8073006e 0x114400e84e30432) (w 0x1f422980110016 0xb6c3f34037802a 0x8646238af300d2 0x5403e822509c6)))) (q (q (q (w 0x114c01b8ab50302 0x1cc25e403d8016 0x14140fd8219042e 0x85c0838c4700ca) (w 0x2ad401e801d09c6 0x114c03e80370302 0x1dca00ec0150016 0x1f454140378c62)) (q (w 0x5600e801503b2 0xf643784d107dd 0xfe4b98c6d1431 0x1ca2027c4a311d1) (w 0x149a034c86b11be 0x342a048c3b51072 0x1922053c18d02d2 0x29a05bc79f0272))) (q (q (w 0x2472053c055009a 0x1a460240c5837a 0x38e3d0872680d3 0x4e446888170831) (w 0x1da405b871481d7 0x4162e987128203 0x1ea408c81590a4d 0x3744ba41078c0a)) (q (w 0x89c15e82a6822b 0x340401c41238f36 0xb4c16a8a9a8073 0x4fe268872a824b) (w 0x2d520a0c1a10e2d 0x24ac3974153857a 0x13fc2a5878f0836 0xb5416880bd098e)))))) (q (q (q (q (q (w 0x17741aa416185a6 0x197c2de806f06ba 0xb3c10e82250596 0x321c397416985a2) (w 0x1aaa0c0c2d305a2 0x8140f7872f0272 0xb4415981690302 0x1ce438b81410e56)) (q (w 0x50609f873502c2 0x197c41584210e5d 0x2d542f08225024e 0x58439c81410e02) (w 0x506395813f0e6a 0x78415e80eb0e01 0x5cc16982d108aa 0x1cbc3988141055a))) (q (q (w 0x654689872e81d7 0x1cc439580eb0d36 0x4e44d9870081d7 0x215c34d8419024e) (w 0x241c53085e70852 0x1ce4396872f01d2 0xb3c0758013089e 0x4fc39a82d305a2)) (q (w 0x98c10e84a681d7 0x1dba0a0c281059a 0x126c15689d505d6 0x131c270830d010e) (w 0xb4c16885cc810f 0x1cd4137862082c3 0x3ac35c8453027e 0x3ac22986b882d3)))) (q (q (q (w 0x10843aa87388303 0x215c34d84130836 0xecc20685e70262 0xb3c096873707a6) (w 0x1cc439782d305a2 0x1c040c0872d08a2 0x4fc39a826f02d2 0x1ae2098c0eb0d72)) (q (w 0x3ae09880eb002a 0x4c639984d30e55 0x20dc18a40eb81d6 0xb4c167877a82d3) (w 0x2ac0c884788303 0x1ba4268873504de 0x119a0c1c72b01d6 0x60c098418988e6))) (q (q (w 0x134c00a87328307 0x2fc20d4c72b0306 0xf5439b867d051e 0x1cb41d981810792) (w 0x3ac37482d3059e 0x8944dd865e8303 0x684552838f01a2 0x1ba438b81a90d72)) (q (w 0x92c098873101d6 0x13cc31585890e56 0x60c16982d5044e 0xb34543817a836f) (w 0x21c20ddc5c70b12 0x15c432821d00d6 0x78c07f800903ee 0x9ec0dd85ed0302))))) (q (q (q (q (w 0x6dc41f8b7f01a2 0x1c5c0d486b90342 0x3ac37481d90e62 0x3fe09f87350262) (w 0x1a6c11a82bd0549 0x140439a881b03ea 0x1cbc395873909a2 0xb4c0d486b90026)) (q (w 0x60c39b80ff0e2e 0x492075c0eb0dd2 0x1cbc39c8161138e 0x3fc00a80130d72) (w 0x4c407587010306 0xf2450b40eb8e6e 0x127c1fc8a16824b 0x134439987350263))) (q (q (w 0x1cac07580ff09a6 0x3fe0ed861e81d7 0x4fe137820b0a11 0x834118844b0c2d) (w 0x6409f80070f66 0x187c1d1826f03c2 0xe241c340ff81fe 0xb841768325000e)) (q (w 0x3fc137833b0a1e 0x143c1738954827f 0x4fc16e80ff0676 0x1bfa09fc38704de) (w 0x16cc2de82990596 0x220b0c5830b02 0xe1c52382f106de 0x3fc137896b05b6)))) (q (q (q (w 0x17e09f846300be 0x9bc02f82df12d5 0x8c0148b1280bf 0x3fc0f082f309b6) (w 0x8e137805f05ba 0xa6011894900bd 0x27cc183820d15c9 0x8c09f80ff04de)) (q (w 0x59c22640238052 0x1144030402988ca 0x16c0288c6a80bf 0x1c409b817880a3) (w 0x18615e8b2280b7 0x1392038c2bd028d 0x78422a40ff86ce 0x60615e84f4827f))) (q (q (w 0x9dc16582711261 0x160413d85bd04e6 0x1ac10e81790f4a 0x2940fa87cb042a) (w 0xafc186418383b2 0x6de28b82e08353 0xbd20ddc1a10e51 0x66439441bd8856)) (q (w 0x83e48481768383 0x129450d836305c1 0x94c53f866d0a62 0x114435f42118466) (w 0x1a0c55381990eba 0x65c35b42298e3a 0x6b60d6867b0cba 0x8c643a84d30c35))))))) (q (q (q (q (q (q (w 0x11d20c4c1e10311 0xe74121851103f2 0x253a124c42f03c2 0x946075841f083a) (w 0x1b3212fc1e10c41 0xbec12841c18382 0x192c22d845f0a4e 0x42c3bf877507c6)) (q (w 0x68c2ff42658a3a 0xaa403088488347 0x9ae2a289c280c3 0xa641ac82af0f81) (w 0x171c2b0880704fa 0x13c40d9862b0c52 0x14c419784ff0cd2 0x7bc38682910456))) (q (q (w 0x1e143de87b315f2 0x1a1c3bb86db0f02 0x541bf83770e42 0x134c07584530022) (w 0xf541e883d30792 0x114c00884d10796 0x1f52138c0151512 0x43c08f8807036a)) (q (w 0x2cc057864d0966 0x97415985091312 0x95c11c872506f2 0xe4a12ec45309fe) (w 0x97411e84670416 0x97c38280e1070e 0x1a3422883c904de 0x114c00883d507a6)))) (q (q (q (w 0xf4c3c287270232 0x134c13884530022 0x49662e812504bb 0x49413484590d0d) (w 0xf5413884d304ba 0x49622980110792 0x331c228826918a1 0x13fc11e425d88a2)) (q (w 0x5662288158847b 0x25ac19e82250125 0x6e603e81b9066e 0x6e4138c26f18a1) (w 0x6e622984511002 0x132417083630645 0x3841c38073044a 0x5640dc845118a2))) (q (q (w 0xe220dcc4530022 0x85c00384d90726 0x119a13bc4530f66 0xd8c054812104ae) (w 0x8340048a751142 0x12141c3827703ee 0x20041e48c5101c2 0x4422881590372)) (q (w 0x121462840a988a6 0x20403f87b30426 0x1392040c45108a6 0x31440708485041a) (w 0x20405484bb066e 0x114c008845102b2 0x49412e815904e2 0x206229801108a2))))) (q (q (q (q (w 0x204054c01518a1 0x1d22040c451024a 0xa44044412188b2 0x114439f83d30e92) (w 0x2f42092c4530022 0x7bc1158aaf0566 0x1ef457c87b30e06 0x44375874b18ba)) (q (w 0x56600a837f08a6 0x49429884ff17ae 0x1cfc1e987490242 0xf2404080890e32) (w 0x206229801108a2 0x116439e801519a9 0xf4c1ea87670d06 0x114c00880810eba))) (q (q (w 0x512040c3c908a2 0x50c3194121857a 0x142c25682bb0d52 0x10840f08127124e) (w 0x204c30585890c06 0x278c27d41258c02 0xacc27f8ca10cc6 0x204c29f8539055a)) (q (w 0x51630186470c02 0xab4164827b16fd 0x171c12181250cc6 0x29440781450c16) (w 0x3282092c42108ae 0x29440781250822 0x49630585c708ae 0x116c1e485db1001)))) (q (q (q (w 0x784052880f024a 0x1d4a092c42108ae 0x22cc55141458eda 0xdfc62e81b995f2) (w 0x1d4c04085f684bb 0x9ac629842108a6 0x9e63b0837f18ba 0x9e436281391a31)) (q (w 0x1c341358c530842 0x1d841bf8c5d04ba 0x9e607582e884bb 0x284213ec1bf08d9) (w 0xa6e4a68299824e 0xaa6139827b0f31 0x290a158c1d90ef1 0x27215bc2630f2e))) (q (q (w 0x1b42e385890aee 0x3ac52c87b10bda 0xaee16b849880db 0x1722163c0eb0799) (w 0x3ac2e742cf81d6 0xb4e075855485a3 0x163a16ac0eb0ba9 0x3ac2a642db81d6)) (q (w 0xba6075861885cf 0xe6a175c0eb0665 0x3ac04e42ed81d6 0xbd607583e4813b) (w 0x217dc0eb1409 0x3ac364400181d6 0x34e07580d2860b 0x2e2075c14b1139)))))) (q (q (q (q (q (w 0x67c02940b982e6 0x52e0ca8d0e80a7 0x11d20cac01504d1 0xc075419f96ee) (w 0xc1e388874e81d7 0x2532036c19700d9 0x15a0cbc0e90f72 0x26ec0048671044a)) (q (w 0x3be06880ef01ee 0x1dd40ddc1bb0d99 0xc3e17382d28613 0x286a184c44f0611) (w 0x11ac1c2828d016a 0xc7e0ec89fe8627 0x604121850d04e9 0x664111868f0516))) (q (q (w 0x2b6a0c0c72902e6 0x88e652871503ea 0x9d2197c4510ee9 0xcce12184dd0732) (w 0x11d448c8bd909f9 0x16f4165821d118a 0x160c2c0876910ae 0x49c004817700aa)) (q (w 0x143415685e30482 0x9d41998b7f01a2 0x88c394824309ba 0x1e4a02ac74b052a) (w 0x1a3c44082450fba 0x92407a82ad0242 0x13e426e82750666 0x7841ce87290486)))) (q (q (q (w 0xa5411184510eea 0x1dd202ac0550d9a 0x3d434784510362 0x60436687290e36) (w 0x6ac197422380aa 0x1b3411181430d5e 0x15639480550302 0xa44298804f036d)) (q (w 0x8c652404f942a 0x7641128b088303 0x7c5738b788447 0x32bc4d7401f8042) (w 0x3dc541868f0ce2 0x1e4c0c08a0b06ee 0x1144009874b0d9a 0x77400f844f0142))) (q (q (w 0x345c0d68a928043 0x86c10c81ef043a 0x77400180a51506 0x3de00f84510272) (w 0xc40e481ad1049 0x14045058c091506 0x1adc3658d230566 0x1144001802101ee)) (q (w 0x77400f844f0142 0x5bc03686788043 0x20ec068865b112e 0x32840118a0b1506) (w 0x77400f844f0142 0x1ad437f86cf0e16 0x1fe2010c4510042 0x8740378a0b01a2))))) (q (q (q (q (w 0x2a0c10c822d0cca 0x1c7435f873d0566 0x77401087690e0e 0x8600f84510026) (w 0x6b443b8a9318a5 0x2a0c0f7821d1a2e 0x4e40eb821b0432 0x4c228800318f2)) (q (w 0x11444338021003e 0x860108c7d0042 0x1b6010828f0f99 0x2a3c012802719e1) (w 0x249443340f78042 0x53c255806902c2 0x25ec2308227049e 0x1e4414689e51162))) (q (q (w 0x2fe400980050a06 0x874036802108a2 0x7c10d836b03de 0x2a3c07b802501a2) (w 0x9c49d82ba803f 0x77400f87b703ba 0x16040bb88688043 0x11b40c682cd0b7a)) (q (w 0x49c11f82470616 0x8742818a290f22 0x29400c845106d6 0xe0c06880230486) (w 0x113c0ee84f904f6 0x86010805f003e 0xdfc3a6402598ba 0x75c0128af90f96)))) (q (q (q (w 0x7e001801f0042 0x21dc63e893918a5 0x3420f82ec8043 0x44422d845f05fa) (w 0x16b42ba88070226 0x29ac13389350082 0xe1a006c0d70336 0x240c580af003a)) (q (w 0x16462f84e30ade 0x63403e85ef10ee 0x89434c81af0362 0x2afc0d781b1034a) (w 0x121200ec10b08ae 0x114c00581e70426 0xe1a012c00906f6 0x2c137805d04ee))) (q (q (w 0x382013c07f03ee 0x19a401380250016 0x32ec26884d30cd6 0x2952012c1a7077a) (w 0x11bc1378c1506ee 0x7401286de8083 0x54137402588ae 0x38456a405d877a)) (q (w 0x114c00581e7075a 0x1740d383bd004e 0x940d988770bde 0x9600e84570dbe) (w 0x3b4087800b0a25 0x2c2a880088017 0x894271405d8dbe 0x9422b801d00ba))))))))) (q (q (q (q (q (q (q (q (w 0x1041a9875680bb 0x106137846f01d2 0x1b637f81a10d69 0x2be26084910429) (w 0xd6c29c831905d1 0x17e44038645124e 0x7bc14f85b70b62 0xa443168501015e)) (q (w 0xf1c0f0811f0456 0x63407883eb0702 0x306c63080cb071a 0x115c1de82251986) (w 0xd8c1c340f78842 0x1044b9862d063a 0x4e404a80f705fe 0xad415986b700b2))) (q (q (w 0x330c112830d0376 0xef426984d118e2 0x1c1928cb708ae 0xb74156806d05be) (w 0x31840c682aa80b3 0x115c1de8b011836 0x42e28b895a81ef 0x106c09380590a85)) (q (w 0x95c12583af196a 0x78408f83810a02 0x7bc0fb8ab90012 0x1fdc260860d0376) (w 0x18b463780cb031a 0x1b463083eb0216 0x115c1de822502a6 0x2d74057410b9836)))) (q (q (q (w 0x3c41c083c70916 0x14410b40af87d6 0x47c01782530012 0x4461f580cb023a) (w 0x44407c8c5f0011 0x63408580af1602 0xef46308c1b044a 0x134c637410b88ae)) (q (w 0x106c2a58cf48223 0x27fc07d81c882c3 0x9ec43381d9154a 0x87422986b7059a) (w 0x19d41fb8bf082df 0xb3413d827f1196 0x5bc35988670d6e 0x874229860b0b8e))) (q (q (w 0xd74112865682df 0x1b0435d816f08ba 0x21a20b7c44f08a6 0x33d40b08181898e) (w 0xb0c229844f02de 0x5bc67a84230d22 0x113c22986c10d7e 0x1ad420d876282c3)) (q (w 0x6a44e18cf9055a 0x6041868141010e 0x1acc09f8c4310d2 0x140c3a3416f8d6e) (w 0x2ec0b781811676 0x2ee0b08453089e 0xe3c0fb824b0755 0x21a40b7c82103b2))))) (q (q (q (q (w 0x256a0c0c45310ce 0x1ada0cdc34107d2 0x1ad40cd889b190a 0x9ec129825716aa) (w 0x1b343608a2302c2 0x114c227813f0176 0x171c13186b6834b 0x6be36589890c9e)) (q (w 0x6ce1568b551a49 0x6be366889b035d 0x6cc0d788730145 0x21a40c081a50d66) (w 0x58405d86cd10ce 0x114c09f86bf0d82 0x127c05140bb889e 0x6e4246884c8147))) (q (q (w 0x60629b80a282c3 0xdd419482f905e9 0x257c656845d08b6 0x161c2fc88071172) (w 0x7bc115829f0b6e 0x1d0409c88d90dd6 0x6945e789ec834b 0x2be463e8139068a)) (q (w 0x60462e837f178e 0x113c229813f0762 0x1d820c0c51d0176 0x60439e84d30146) (w 0xfa45f840a38a6e 0x9ac62941818682 0x28c0c08c5d06fe 0x28e2278453027e)))) (q (q (q (w 0x1fbc27583ff18f1 0x7bc63e82b31112 0x2f1c3d98af910ee 0x31741bf826b18a6) (w 0x95c0cd41a584f6 0x2ec05181a50337 0x28e2278453027e 0x316206bc0d71269)) (q (w 0x6966228c5309a6 0x6920c0c19b0301 0x6040cdcc5d1386 0x7aa051c0a30836) (w 0x171c166827f1702 0xfdc22d867f0c16 0x31720c0c3c90782 0x60450b85311652))) (q (q (w 0x6060518719043a 0xb343758cd30cfd 0x60413d828d0522 0x28c10e80bb0e32) (w 0x6020d7c0bb068a 0xaf416241818c72 0x7d465487ad18ba 0x49c095818113ee)) (q (w 0x113c229813f035e 0x125a0c0c0a30176 0x6be1df83e90f76 0x127c09c8ca1142e) (w 0x28c4533874a8367 0x1c641f983a514fe 0xd14381849f142e 0x6ce0c080bb0366)))))) (q (q (q (q (q (w 0xd1438c804b1525 0x12a4135813918a6 0x6cc62e837f18fa 0x113c229813f0302) (w 0x12e051821d0176 0x1d8450b849f035d 0x28e66e873d09a6 0x125c24987bb05ad)) (q (w 0x4fc50b83bf07d2 0x60624f844f08a6 0x28c025841b0336 0x12c0c08c508097) (w 0x1f24315404b889e 0x11bc25a84ef040a 0x16d442381ce8147 0x74c3d981ef053e))) (q (q (w 0x13840518495178e 0x12c3b987750a02 0x8ac05d875d0272 0x270c44081530e12) (w 0x1bc4229813f0836 0x113c6638c5102de 0x2340ba86848303 0x86412b808300d6)) (q (w 0x123c17883af178e 0x114c1e283c30916 0x113c0b786f10176 0x3c4452893482eb) (w 0x2ec1c083c701a2 0x114c09f822b0096 0x28c45a419b889e 0x114c09f860d09c6)))) (q (q (q (w 0x2f1a051c0bb089e 0x28c0048057091a 0xb8406781750336 0x1dd428081810942) (w 0x1d7409c804b0ee6 0x54c384822b0176 0x4fc20d89c31102 0x31440b786f108a6)) (q (w 0x2062051c44f198e 0x199c21f897903de 0x35a067c9650992 0xfd434280d78506) (w 0x4e411580cf0146 0x270c44081530e12 0x2ec229813f0836 0x1bc43ae804b0ee6))) (q (q (w 0x331c39f8c5102de 0x22ac19c40a3889e 0x2ae404641758456 0x1fa445a89d304b2) (w 0x2bac186859f0a52 0x5d43ba84c704d6 0x33c06b868507ea 0x114c09f81390456)) (q (w 0x1bc43ae873f0176 0x1c7a046c44f02de 0x54c3ba86a30f4e 0x28c04687090352) (w 0x114c09f816f0de2 0x331c628804b0ee6 0x60c423408d889e 0x7d44fb81270f4a))))) (q (q (q (q (w 0x20cc34240a38e3e 0x1e9413d8289108e 0x1bc05187090272 0x874112871f0cce) (w 0x1cfc3ae8c51011a 0x2ec2278cc70ee6 0x2a440bb408d8096 0x12c05d80d101f6)) (q (w 0x331430540a3811a 0x3ec0518ae31772 0x140c3c880bd0daa 0x12c05d80a503b2) (w 0x117a051c295011a 0x201c2d1808b005a 0x17142b281510ad2 0xb3417585bd0b86))) (q (q (w 0xa0462d822b121a 0x1994377835d00de 0x4d436b87670e3a 0xb614a81391132) (w 0x8ac2d188c1053d 0x5e403586f90de6 0x22e2c081510b62 0x270c067c2810df9)) (q (w 0x13a4415841b11f2 0x16f450f82cd181e 0x184c1a240d78116 0xb406b87190e3a) (w 0x287c1598b8c805b 0x21dc13581a518a6 0xb4051837f1922 0x2ec2278453027e)))) (q (q (q (w 0x1b52016c08d0096 0x303a051c1d919e6 0x16f416683bb09a2 0x183409c80a30116) (w 0xb5c66e8c5d0bde 0x114c09f8225005a 0x87402580bb089e 0x1f6c1ab89bc805b)) (q (w 0x131c62e408b9242 0x1ac10c85bb03b2 0x30b414480670116 0x22e38c87490cfe) (w 0x85c0ec80e718b9 0x1b5462e40d78432 0xab4159874b061a 0x1ac3ed85870f8a))) (q (q (w 0x1c6404580fb01ae 0x234016813f0e7a 0x114c22780bb0096 0x31740ec8b088117) (w 0x10844e18c5281af 0x5bc3b083450836 0x23404580d709a6 0x22e05d8295005a)) (q (w 0x3374269816f0ec1 0xa5404581391132 0x22e22980bb005a 0xf841ee842d05a5) (w 0x233452e888905d6 0x21c5dc85010566 0x1d9c377871d0502 0x4d466e875f0dae))))))) (q (q (q (q (q (q (w 0x35e14a8139171e 0x39e46887eb04c5 0xab4159830d0ed1 0x1d9c377871d01ce) (w 0x2d4c2f740fb99ba 0x277426541758836 0x4fc16b8ca50303 0xc120cdc44f08a6)) (q (w 0x201c02d893705d6 0x1084371877f0b0e 0x168c5cd829e80b7 0x16a0d4c5ad0b6e) (w 0xab40cd81a9061a 0x5d414080e7126a 0x106c269825d0456 0x35c07d83450842))) (q (q (w 0x2ec025802d0116 0x2342278453027e 0x1bf44e186f680b7 0x16c47c811882eb) (w 0xd1420d842102ea 0x22c06b84d101f6 0x2ec025808d005a 0x16e229844f027e)) (q (w 0x74c0f780b11561 0x5e40358219042e 0x338c38c81a90b0e 0x2c6375822b0e92) (w 0x3ee1ba83e1061d 0x116c22e8329008a 0x35c02d80b082eb 0x114c09f802d0116)))) (q (q (q (w 0x23402580bb089e 0x1a745fb82a6805b 0x5d420a405b981a 0x8ec02d8423082e) (w 0x31740f9860d0012 0x37c462821705ae 0x5e40bb806b01ca 0x4fc2c385f9100e)) (q (w 0x23405d844f08a6 0x1d2436987410e7a 0x22e01687030096 0xf24215854900cd) (w 0x47400d8ce304ae 0x1d2445081c50c46 0x2cc3f183c68163 0xf241ab82a709ce))) (q (q (w 0x57422d845d055a 0x17ec409857f0c02 0xbec01d8045082e 0x19fc06180b1010a) (w 0x5e40bb8ce901a2 0x2ec2278453027e 0x55c13086d30096 0x264046873d0846)) (q (w 0xee01687030476 0x1174194832101f5 0x180420b841508b6 0xec2c1858110ae) (w 0x1d042278453027e 0x108c02587490da6 0xee04c808d0e7a 0xec0728ce30635))))) (q (q (q (q (w 0x1c0c02580bb1092 0xee0e98261005a 0x11615682630bdd 0xca41f082db06c1) (w 0x215c300841708b6 0x2142c1858106ea 0x20c0bc8b6f0c3a 0x7cc01d821900d6)) (q (w 0x6e43a280451596 0x113c229813f0c1a 0x12c3a487410176 0x22c2e2802d0e06) (w 0xee046873d0846 0x2d5415682630e31 0x114c09f803b05ae 0x1c0c0258749089e))) (q (q (w 0xee04585c5005a 0x98401d839518b9 0x16a01dc02d0e06 0x317430688490476) (w 0x30345aa8acb05ae 0x4fc01687030076 0x212201dc44f08a6 0x2b2c153860d0476)) (q (w 0x54c15e82d718ba 0x1cf4093812b0d3a 0x1162278453027e 0x7640f982350755) (w 0x2f1c57c40839042 0x20c042cc5d06fe 0x4fc022803b0dd6 0x1c0c05d844f08a6)))) (q (q (q (w 0xa641a2403b805a 0x1c743d38768808b 0x220402286ef0d42 0x231403d8153057e) (w 0x52c354404596aa 0x134415e82bf112a 0x2fdc0b183448117 0x212411d82a7024e)) (q (w 0x3374306808b1596 0x2ec041804505ae 0x4fc01d808d0096 0x4fc042844f08a6) (w 0x5ea022c44f08a6 0x1174169834d05d6 0x20e2c3880706b2 0x18f416681e90a45))) (q (q (w 0x222415c80830b8a 0x28f438a83e107ba 0x134c37f88d7010e 0x1b94389870b0d9e) (w 0x2f2041c345026e 0x14045dc80858586 0x1c1c1a2808309fe 0x4bc1a280b90e26)) (q (w 0x1c1c63e8ca102de 0x114c09f803b008a 0x23402580bb089e 0x235c166403b805a) (w 0x34430586d50b8e 0x4bc1ae805308ba 0x328411286ff0cb6 0x874383870318fa)))))) (q (q (q (q (q (w 0x22c3068060808b 0x27dc0fa82d71952 0x52c2278453027e 0xb40228345024e) (w 0xec05d804b011a 0x114c09f825d00a7 0x18604684d3089e 0x1840298a290d4d)) (q (w 0x134c1a2814b024e 0x234016803b008a 0xeaa029c0bb0096 0xafc1528607041a) (w 0x78c02d89a70e96 0x113c229813f046a 0xb401d8045043a 0x12c3a480bb011a))) (q (q (w 0xdfa030c0530e32 0x12a40dc84d50906 0x2fdc1278b728107 0x21e4fb8adb054a) (w 0x7140b2854b0f5d 0x30c08e849b09b2 0x212455c84950476 0x4fc043820d03e6)) (q (w 0xd43a4844f08a6 0xd6112860d13ba 0xab415f88ad0e95 0x20c16b8c5d006a) (w 0xf841ee835f05a2 0x116c22e8c2f0792 0x171432387a9100e 0x1c6416685bf0b82)))) (q (q (q (w 0x4fc112866119c6 0x11410e844f08a6 0x2ec046802d0076 0x12c02987490e82) (w 0x49c415403580c2 0x8940fa866513ee 0x11401a8cdd0e7a 0x12c046802d0076)) (q (w 0x33b43d240358176 0x27dc03781270306 0x8940fa86650e3a 0x1cf43b384d30ec2) (w 0x1e92029c21d19ba 0x32bc0938183019e 0x270c4fb88c918a6 0x106c0fa88f91652))) (q (q (w 0x60460b40618842 0x18416b8c5d0116 0x113c229813f044a 0x14c01a841b043a) (w 0xec046802d008a 0x18626880bb0096 0xb5c62e860d00b5 0xb042a584c712a2)) (q (w 0x108c0308c450d3a 0x11401a841b00a6 0x12c046802d0076 0x2ec2278453027e) (w 0xd668b8c0e805b 0xee16189d50995 0x49c09c8a290e25 0x1c7409c86fe808b))))) (q (q (q (q (w 0xfd4129811e8097 0x244b280c101e2 0x331c6288c5f09c6 0x2afc1de8c93031a) (w 0x14e2278453005a 0x18b44b585011021 0xc94184804f015e 0x1cc4b2830d05c2)) (q (w 0x317c27186450012 0x23446638c510b62 0xb409f8abf077a 0x114c360875d0272) (w 0x331a027c053089e 0x13c1598775061a 0x13e227871f00a6 0x1c2415e8b55198d))) (q (q (w 0x114c0168c93009e 0x5bc628404f889e 0x13c378844f198e 0x113c229815b089e) (w 0x31cc153404f805a 0xb422980050476 0x8340474005809e 0xefc1fa802b00ca)) (q (w 0xbc08d8c9d15b6 0x324c00480c901f2 0x63422983bd1602 0x16002844f005a) (w 0x114c002881d1925 0x3272002c44f005a 0x56a015c0f9005e 0xbe0168453089e)))) (q (q (q (w 0x19421b83f5023d 0x106c21081550612 0xef465b8005031a 0x13c55c8c930192) (w 0x14e229844f005a 0x2c2c12b896705c1 0x16e05983f5023e 0x5540a7816b00ca)) (q (w 0x3241de8005031a 0x113c0168ab91926 0x1824170406188a6 0x18b4184833900b2) (w 0x2c2c004829113aa 0x31bc0c6802b023e 0x324c064802f077a 0x8ac55c8cb70272))) (q (q (w 0x1b409f8d17012a 0x14c0028453089e 0x10ac016804f00c2 0x21a2029c02f00c2) (w 0xe0407881bd0216 0x182401584450012 0xef40c6809f0856 0xb40278053005e)) (q (w 0xae6418453089e 0x5ac03280f100b5 0x3240158155029e 0xef46498005031a) (w 0x16229802d089e 0xcfc01980cb05c1 0x3dc047816712fe 0x1c0318077149e)))))))) (q (q (w 0x324c1de802f000a 0x13c016818d08a6 0x232c11b4005889e 0x22b419c864f0272) (w 0x25431684210456 0x2d6c422830900da 0x93412d82c3057a 0x146498cb7055a)) (w 0x114c016813f009e 0x14129802f089e 0x114c227802d157e 0xb))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416862474357566423046),(2,215),(5,8671010133578855112849),(6,16617317566374688207582504735411003417),(8,14362787926),(9,2072801),(10,15503450227),(12,1843409),(13,6973621448971180490896),(14,6509830169),(15,15100993671),(16,76170812975724454893453344),(17,129208120254578),(18,9664471073),(19,1058472916696637579),(20,5111724359938873239991615094947980),(24,9150296712869919252510),(26,9150274187174462627897),(27,1135043460572577885),(28,6899793938074766155806),(29,16980181149),(30,1135035759427330109),(31,136904701657302),(32,4766938253766190357722830500978719),(33,86871619780641),(34,74960153031569104829669403),(35,777458384895057663468281143336),(37,102258876604443),(40,56825823015510043947835531),(42,1135009922716500082),(43,11812520075),(46,1058472916696178721),(47,15100772466),(51,5111781274953955726828090622935072),(52,138550948626493),(56,102814874550386),(57,15503794321),(58,5866758253904959512715),(61,1117021912754675832),(64,12215115865),(66,139104597401757),(68,1008923974476439630),(72,36573843362474465589395478),(74,12214255649),(75,4219206719538094792724512328786034),(77,86871888822305),(78,29233222134314316329594321042099601097795785900042),(80,14362820694),(81,127008761110662),(82,15503646784),(83,66496749916543816112889889),(84,123155973562464),(85,127005942538354),(86,8523359635190219849843),(90,116010826260627),(91,27506087995559712257204246),(92,102265050619931),(94,139104597401788),(95,134154512982130),(98,66496713050082214595928203),(99,1499200),(102,1058472918575595655),(105,156547503123606954285140045239261426106394),(112,129208119517298),(113,86447346525262946092458006),(115,299616248522722925113529073690),(117,102815008743563),(119,47525012469667093122604923110054690847),(126,123707273224246),(127,129756600598673),(128,623977999425605604939273592854),(129,15436283928),(130,104581233990634565132025938),(131,106696854220017049692463160),(132,299616249482075199291347124249),(135,716157013416132753),(136,123155906355233),(138,11437526309087280939033),(139,4462667441652123926058495919726737),(140,16644915320),(144,842273746169413746),(145,767579347431973995671303151647),(146,579425760603833660335813566555),(148,86447346525261846580297759),(150,16711958642),(152,136904970133729),(153,859166961513258265664530341919),(159,15033679986),(160,96723400680084068257685536),(162,8486511197880870289497),(163,103366643630194),(166,1040455223813054609),(168,3383607),(172,623976791791211220401046274113),(175,26297162157928485549760526),(176,1058474021040382128),(177,128653330227293),(180,103673063422472502934503449),(184,2535600816705977789725482202652727),(196,134155586969714),(200,12282388594),(202,136904970133663),(203,26297162157928485549760538),(207,1035952722825101488),(209,11806208973589243469849),(210,138553900933213),(211,123155772473377),(214,86871620321313),(219,136905641001160),(220,15772434619),(224,1134993975837728793),(225,1013430876128878737),(227,3793263718511453111298992850067481),(228,9150296712868308394014),(230,203417369329699),(232,139104932823197),(234,1751956332824813574),(243,1058472917434712178),(244,3874275662226704924706),(245,14564114486),(248,2332739577330310856690096788619295),(252,1058448728715944075),(255,10551929459065653248025),(256,12618117929805699014681),(257,1040434330542162090),(259,1053966018467299442),(261,8671019180362273177714),(263,18136064199188913963876374),(264,1121513968651182194),(271,12550824050),(273,1053969318881452177),(276,10201284641),(279,7896012694752607789190),(280,1035914785915002913),(281,16712114290),(284,16980549746),(286,124256760275058),(287,134154512908402),(289,102816619585650),(291,9003006521148272238706),(296,307044495029306098179413598280),(298,1121523865799319667),(302,8486321992267339669583),(303,15168135282),(306,4193019256771607409588994902262042270351228953),(308,136904970133618),(309,16980467938),(310,27808651527870649867649046),(311,129208120270962),(312,1058470722035138656),(316,2028456387322359838346022978994186),(318,8302025743848535466137),(323,29319808829440772280672285),(329,1053928079074238523),(332,15772114971),(333,86446866914381592246091807),(336,85767141728287),(337,103369872903525593663594566),(340,3712121714295061143930475974443030),(344,1040432129908039794),(347,299607786041985620508739362830),(355,14942407690241203429452),(359,1787984033285242952),(362,1837523629186318408),(363,15705333875),(364,1135043453391888462),(370,139104933027954),(371,1751918947952836614),(375,9150548930945954291766),(383,14362001441),(384,11437274089915626496022),(386,14315123814493904920648),(387,846818694612989601184194691127),(392,1121523315909263513),(393,136903560454258),(394,124527033810824856198184985),(395,708156714351824009264122552334),(399,16711999671),(401,1058442680126816390),(406,129208119943351),(408,8670992131822111547446),(410,10551929440923711389721),(413,129207784546474),(434,51687740717204678892404870),(435,14228791441),(438,71032915311528201545785489),(445,716158662683549838),(447,15436898419),(449,842273746773524594),(450,136903292018802),(451,129208120131698),(453,1121523315909501042),(455,127005942538416),(456,3732416480631746550397719739105311),(459,123155771932705),(462,1017931176080760946),(465,1058473471284658290),(475,103372307846721725492936726),(491,1067482319941329108),(499,29319845736440270149992480),(503,1134992873239355453),(504,4021867631413578498082),(508,1121525515402617049),(509,123709622419609),(533,14832836784),(536,12987070831177367224352),(539,16980345017),(541,710606902247952746125117874198),(544,8671010148972286402705),(545,571983612040409045366091284506),(548,1134992876326101023),(556,136903694426226),(565,136903694671986),(568,194620672491619),(569,124259378307186),(571,136904365793394),(578,8671010163816297185394),(590,37783175050993312446734415),(599,103367622080973234130591759),(604,1022573837773095336522956595222),(607,1008889883777048600),(615,128658297323616),(619,9297807598024261525520),(625,127005405356167),(628,1116992772810154000),(635,10403111055),(641,12685074598),(643,136903292051570),(655,124527033810825405953998873),(661,71334297747797115429912608),(665,136904701304946),(670,963870386419859479),(679,13651153631026661179442),(681,64475265903537215234865257122017591328),(685,1842027226129039394),(688,3547451),(689,12986944724889504055321),(694,62870046285213568077013134),(695,87421711769734),(698,3514649),(699,3547417),(700,916113412467674390415538610231),(701,1135031908989550671),(704,3383583),(707,3514655),(708,3547423),(709,12618009843415447429145),(710,15168151666),(712,103366643728523),(714,65288156192370657376477319),(717,124255217016946),(723,36574286156372784414244886),(725,3449143),(727,3547447),(732,136354878693581),(739,3547457),(744,123707608416320),(749,136904701575282),(751,100615582826610),(756,284755528881373903497283764246),(757,3514711),(759,1916992),(761,130868618302245008253902870),(762,27808651527885493341773846),(764,3514715),(772,14832738480),(778,1121524412534538294),(786,3416435),(795,37783396497499936803749944),(797,287236849089221411937397956634),(800,792356586808438597562869219360),(801,1135035764461666505),(803,3416445),(808,3383667),(822,14094409842),(867,134155587002482),(874,15503646870),(879,123155503128600),(890,1008892084880891931),(892,1116971880478400527),(909,842273745968218226),(936,203424013377637),(938,139102986150002),(940,1017931175812022386),(946,1116979579208007713),(952,846825948167934330899583098968),(961,106690950599804599530684447),(963,15975938816553603498016),(964,86871083008033),(971,2629919),(972,19647258430245742634549270),(975,10551947470165694996502),(977,1950155949793017888),(980,3449209),(981,71334297747781722267123744),(982,16712024297),(986,74960115953424575723175968),(990,1058472368484376715),(995,309521584070549424160954171448),(999,86441553801713007995387935),(1000,37783396492986989851140125),(1001,1058439931279917086),(1021,37783211944482009621430304),(1023,1139513522008596634),(1024,1117015867252736089),(1025,309512515282083774287235506198),(1027,3514721),(1028,13023964301730452537376),(1033,3383643),(1037,37783211917454912755327005),(1038,103366643654795),(1039,458075596825053846703043764246),(1041,29319845722916825407553568),(1047,708177871660773686612589207584),(1048,3449175),(1050,26599578080260235488083990),(1051,3383639),(1053,12282175623),(1054,86871888314401),(1060,102815814008966),(1061,102815008776326),(1065,136904298406002),(1066,123709286932635),(1067,3416411),(1069,1135044010932404326),(1070,12765664863547799822362),(1071,11409694859),(1074,127005875323022),(1075,15436333086),(1076,15704768542),(1080,19647110820264355939139598),(1081,136904835317790),(1083,1884224),(1084,15436791894),(1086,136355281420464),(1087,14564270256),(1088,138553498763357),(1090,3039553),(1100,102265185222683),(1101,9298275992726473170974),(1105,1053944578527314058),(1107,15975272211790069907487),(1113,129207784136843),(1117,309521584070549423609721593878),(1125,1116992773749678110),(1126,309519768837001462063827255318),(1127,6862909458781977124999),(1128,11585073225236054728730),(1131,1116994974383554617),(1132,126456052449450),(1133,1693481561116835896),(1134,128653061644312),(1136,15704121379),(1137,1117022465396703432),(1138,136904298930380),(1139,837756402512576655),(1140,16712007896),(1141,13872496542762007986201),(1142,113643639274792352479641625),(1149,36574286124867380379582496),(1151,284753715345052498618726211606),(1152,12282175635),(1163,29319698144468883111936022),(1165,1292596872448065618),(1177,1396214294534086678),(1178,16926990841650492131721238),(1180,37782916774043986778521632),(1181,129205166858375),(1183,11409694862),(1184,123617277192009961460531234),(1190,10551929453568162258970),(1193,129207783481387),(1196,1044962122311319752),(1202,129206375022737),(1207,129758144512075),(1211,136905037242576),(1217,100615985488010),(1219,139104597278925),(1227,96718677800160054364004384),(1229,9298280538115193675984),(1231,1116978477548183583),(1234,1540340479806816278),(1236,1139544860908806301),(1238,96768433021074),(1242,856757873700763987041237721114),(1245,10551893412126692392977),(1246,86748101947868244244430873),(1247,7708108006276379231926934898696224),(1249,16980467932),(1250,139103993299149),(1255,1121515618388508818),(1258,139103053611165),(1264,119311374639259),(1266,136903694672038),(1272,299610809352780439751368302624),(1275,12550750362),(1278,1135009921911193679),(1280,36574286205931623916429337),(1284,12282282134),(1288,15772115098),(1290,136903761952921),(1291,16711999704),(1292,16711876809),(1293,119311374639250),(1294,11806479192865622130720),(1295,11806479192865622065184),(1296,139104597278907),(1302,129208187363533),(1307,963857191877664907),(1313,10551929453568162258958),(1323,86871082909729),(1324,12618090910408166268950),(1325,12618090910408166268998),(1326,309521584070535900715876286496),(1327,8117283551094550700171),(1329,1053965468308422689),(1331,139104932823228),(1336,1121523865665241272),(1339,15704965174),(1340,1116992773347090489),(1341,129205167079578),(1343,16712007869),(1345,11141259406),(1349,15436529718),(1355,123709890822301),(1358,571996609764109550677930729494),(1360,98416425255046),(1362,127005942538390),(1366,9335151502765642449052),(1369,1878064273109434418),(1374,12986944725439192760335),(1375,123155906756641),(1377,1035952721482965170),(1383,10671505551),(1384,138554170474672),(1386,1040455773099180166),(1389,12550873258),(1391,121510397894802),(1402,6899802946929194852494),(1404,129207784398986),(1411,16443203767),(1412,128655344140454),(1414,1135035764461805769),(1416,37782289539703984942719001),(1428,16443596987),(1432,74961998034774437586477204),(1433,1008925627905581208),(1434,101167351980179),(1440,1950076232918024206),(1442,12802603403636021887036),(1443,136905574113464),(1444,136904701509777),(1446,136904768413846),(1448,284752808613717738307371589657),(1456,309521584070549423607439925273),(1457,1116978477884440669),(1460,104576695600647841765384221),(1464,102816283967549),(1471,127005942538418),(1474,1040418382992457758),(1475,1040455773099319430),(1476,11437499272096421175318),(1481,3039519),(1489,309521584070549423609117614102),(1493,127008761233591),(1494,2398346975798534291481),(1498,11409809553),(1502,15705227350),(1503,75264635291046463315312792),(1507,129207784308875),(1517,12617969311018599497743),(1518,1121530462734844057),(1525,136904834859098),(1527,206716307021912),(1528,136904701575352),(1529,963870381855465495),(1531,102814874558598),(1541,5903674260600472608903),(1542,103916398821404),(1550,12765664862997775466522),(1556,12617964804669589348383),(1561,13651694059681800183858),(1570,138544975421518),(1573,9150548933144977547322),(1574,837755300987248698),(1575,8634040080387332194393),(1576,15436873824),(1577,16913318012),(1578,1035907084434268175),(1579,9150233644879191466009),(1581,2398324453952106733582),(1582,1917158),(1583,129204428611723),(1585,284755528844466903997535723542),(1589,56825306493165181198278796),(1592,1035914782559707169),(1596,1884250),(1598,15436562490),(1608,16644882552),(1612,11437814554856864014358),(1616,15704997946),(1617,136351656902713),(1618,16913350780),(1619,702640711069343775),(1624,37783396411922745173434393),(1631,8634085111984552419361),(1633,1053965468711075873),(1634,15975443353523980730400),(1635,15705309280),(1639,1121530462130888874),(1640,571996609764109550677863374870),(1642,15435776079),(1643,11806974655895244832800),(1646,1917018),(1649,136351656296505),(1655,15237447501882203758617),(1662,12618009843414642122777),(1663,8117288054694178029595),(1668,12987052816778924843040),(1669,86871888756769),(1674,13651613032275862511698),(1675,12282175626),(1677,65287861012938631364616327),(1680,6936782004019558301836),(1681,10604134430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e12b824b047d 0x1b32015cc570d95 0x64c35a402d8892 0x674335402f8d2e) (w 0x6744654033970a 0x3ac03a404f89d2 0x1f457a40538286 0x50c60580530012)) (q (w 0x31ac56f866c80a7 0x1e0400a80c9018a 0x3b4004806309a6 0x1662b78745021e) (w 0x228c0ed84d30f01 0x16400180790e8a 0x32fc0d586a900a6 0x115c3918cc314c6))) (q (q (w 0x158a001c005031a 0x1661ab8053900e 0x13fc2d78933047d 0x16e22d88fb0c16) (w 0x7b4182848703a9 0x342429382fd001e 0x180431a8113022a 0x17b441b85770b5e)) (q (w 0xa0c06e8201122e 0x207401a8cd6801f 0x193c38185c7181a 0x11b420d85391272) (w 0x4c3a58a2d07f6 0x1c6426f84c3043a 0x64273822514ae 0xd634e81bf08a2)))) (q (q (q (w 0xb5c62e8b0d12b1 0x22ea030c013000a 0x206c01a867f01b2 0x114435d874b0e32) (w 0x1439d873d06ee 0x18400982d90e92 0x29c412b852c806b 0x184516803511ca)) (q (w 0x18e20d8938806b 0x1b61468b070a61 0x1d600280110142 0xa1450e81a30869) (w 0xb54167855b0bfa 0x17d42c0832b0b7a 0x1de06c80b70f3e 0x2242698a170289))) (q (q (w 0x1e600288010792 0xcd43b380450251 0x11600280a107b6 0xddc05b834f076d) (w 0x16143b387491062 0x312c02283db01b2 0x114400280a10062 0x2a84154404580f2)) (q (w 0x110c0ec80d1146e 0x4e426982b30d0e 0x1a0c347867f0cf6 0x312c009801f008a) (w 0x114400280a10062 0xd3c0cb404580f2 0x1d241bb8139016e 0x2e4c2bc40838ece))))) (q (q (q (q (w 0xf6c341868f0f9e 0x114177853d0106 0x4c62580a10062 0x116002807908a2) (w 0x21e4043c1f50405 0x22611a8005177a 0x8d408c80871921 0x1a1c0438c4e8117)) (q (w 0xf6c33f84d309a2 0x1411a80890116 0x1ec0668bf6810f 0xddc58886ad1422) (w 0x1d9c3c981191922 0x1ee002801107b6 0x6e414d846f1235 0xddc28084d1189e))) (q (q (w 0x1a34341868f0cfe 0xbbc008803100f6 0x11440098045010e 0x1d2022c00500f2) (w 0x83a03ac0450792 0x4e403dc39103fa 0x31f436d82b300ee 0x216c0ec87210eee)) (q (w 0x364009845709a6 0xacc03d8076810f 0x1b4c3a587030e32 0xddc04388990e82) (w 0x364228801308ae 0x1cf45f88cd480ef 0x23a414689e500ee 0x1ee43988e880ef)))) (q (q (q (w 0xf24036408788a2 0x2263d6806080db 0xf24043806d00ed 0xf3c1ec804500f2) (w 0x127c63e406d80ea 0x215c60e40778272 0x65c2c1834f010f 0x2fac1bb8077066a)) (q (w 0x7c203bc4d30c2a 0x8ac3a181970912 0x1c0c375849f06ee 0x12a403b88990e7a) (w 0x1de47484510f5a 0x22e0fa8b29199d 0x1ec03b88e90f5a 0x11403a806d08a2))) (q (q (w 0x1a1a036c3c900f2 0x1b433f84d3142e 0x1ab2022c3c9008a 0x3244015818f029a) (w 0x21da015c3db0062 0xac03d8199142e 0x11b400282ff08a2 0xf2400c8045031a)) (q (w 0x1cc0d6402b80f2 0xddc3e88673152e 0x26c22081ac8063 0xc462581f513ee) (w 0x1a1c3448a170d1a 0x1a3c33f84d309a2 0xbfc236802b0d06 0xf240028045031a)))))) (q (q (q (q (q (w 0x1e422880130032 0x4640118c908057 0x2ef401188788063 0x316c62a8898808b) (w 0xacc10e8225175a 0x21dc63e819f01fa 0x11ac045812d00be 0xc42ed8c5318ba)) (q (w 0x4c00c83c907b6 0x1402284511a46 0x1a1c011868880db 0x1b433f84d309a2) (w 0x1d92015c02b00f2 0xa6419a406d88a2 0x1de002845480eb 0x2845de832d10f1))) (q (q (w 0x3242046c00500f3 0x89c619408f802a 0xdc35687ff1352 0x318c07181270836) (w 0x162419a86250bd2 0x1b2c2f685e701b2 0x1dcc3b3808f0ee2 0x266015808d000a)) (q (w 0x171c2c485770139 0x6946588c528137 0x31f443b826b013f 0x1dc00a837f18ba) (w 0x8d40fc40af8132 0x541bf8c5d15f2 0x17b2057c0af00ee 0xa241da81370136)))) (q (q (q (w 0x1c7c1bb80d90212 0x1dac3ae80a90d82 0x23404c80af0db2 0x328c006408d8056) (w 0x49c38987ff044e 0x1ab401b894d0f3e 0x17b414385e90b12 0x23c3b886cb01ba)) (q (w 0x1d9c3be86e10df6 0x1404680110056 0x1c740258108801b 0x23e269825c806f) (w 0x2a2c135828300ce 0x1dc00a837f18ba 0x36046802b001a 0x15cc2c4809d0e3d))) (q (q (w 0x4dc25c85ed0b7a 0x280429e8283060e 0x1b043b986f10212 0x1b643b5875d0152) (w 0x234008802b001a 0x1642e2400d800a 0x16626381410f56 0xb8c181816919f9)) (q (w 0xd2c02985ac811b 0x2afa029cb511712 0x36006801d0152 0x1d6204cc8090861) (w 0x464137809b8562 0x2be002813f1922 0x71a058c00d027d 0x1e8c43e40b38512))))) (q (q (q (q (w 0x1eac1ab85630c16 0xa2413584c704de 0x1c56f8436816f 0x2dc62e82b10156) (w 0x26a055c02b000a 0x32c204dc26f000a 0x2de381874b188a 0x329204fc09f18f9)) (q (w 0x27c04d8cdd024a 0x2ee00280a10156 0x145de809b10f1 0x1c6c0eb884a8183) (w 0x90c0fc89830706 0x31740928cdc8187 0x30405580550186 0x2bc05880c70176))) (q (q (w 0x236c1d14055801a 0x20d42c282e30f52 0x2ae06c81390f3e 0x1d3c055809b0d81) (w 0x1c7c3b98289000a 0x1c246288cc70eba 0x2ae02a800d0056 0x2ac1ce8271198d)) (q (w 0x15602a8005001a 0x6c4663809b18a1 0x3402a8abf018e 0x2ae1378a9c80ab) (w 0x3244057c26f04d5 0x1c4c04c87930232 0x29e4006802b0ece 0xb8c00740bb80aa)))) (q (q (q (w 0x374137800f99a2 0x44372870b18fa 0xcc413540c1800a 0x1400880590dd6) (w 0x37400740598056 0x2dc04f857b0efe 0x30404c80590dfa 0x3e00280110056)) (q (w 0x9bc668808d05e5 0x134c06e876101c2 0xac007873d0dde 0x29e40028011001a) (w 0x33ba007c0bb00aa 0x116c02d860106e6 0x106c3aa816280b7 0x23406e805a811b))) (q (q (w 0x328404c8ca514ee 0x29e405d800f19ba 0x154008800d0056 0x154651400f800a) (w 0x23ac17e8250811b 0x44c22d843117de 0x20dc2bb86010c6a 0x37467e89170bda)) (q (w 0xb8c0558876813f 0x4406e809f813e 0x234373871d000a 0x154006802b0e4e) (w 0x3e00785ef001e 0x1ea4403843104c9 0x97a046c5c10b8a 0x2ee64880b784de))))))) (q (q (q (q (q (q (w 0xac02c808d19ad 0x3400780bb14f2 0x2dc3b0405980aa 0x3402c873d09a6) (w 0xafc0a34059801e 0x58c2108143194a 0x46453b80dd00b6 0x29e402c80b119ba)) (q (w 0x154008800d0056 0x1b9a007c00f000a 0x27a02cc00f00aa 0x1c9c02c80dd0506) (w 0x154008800d0056 0x3c2f7800f000a 0x1212007c00f0e3a 0x16bc08a80e103a6))) (q (q (w 0x2ac17182010bda 0x4406e805998a2 0x331c3788283000a 0x335c3cb829a80b7) (w 0x3c02d8772811b 0x3e02a800d0056 0xac02c405b803a 0x1400880dd001a)) (q (w 0x25402d87730506 0x16c6638055001e 0x1403c8010801b 0x1e7c03a8712801f) (w 0x1b2c2f680d90b12 0x1ada02ac7670ee2 0x31c6514037806e 0x1bf45b0869480b3)))) (q (q (q (w 0x16e07e86ef0d66 0x1da202cc28900b1 0x17b431f8a5911da 0xacc5d1870680eb) (w 0xde01b82c9105e 0x162401b8cd7018d 0x4c02c80750b8e 0x34228800f00aa)) (q (w 0x1ad203cc0050056 0xacc2e3809f99ae 0x7244768a5d0c7e 0x1e406c86cd0d6e) (w 0x4c002805500b6 0xac006800f08a2 0x20dc5ed889880b7 0x147c059833502f6))) (q (q (w 0x2a2c43b8d23137a 0x8c22880190056 0x1e406c8d2280f3 0x114402d80231922) (w 0x1ada02dc00d001e 0x37401b8cd70536 0x1d42e385890506 0x4c00280550506)) (q (w 0x3c02d80dd08a2 0x226201bc02b001a 0x5ec41b829b095e 0x348c4de851f066a) (w 0x37422880190056 0xdc0118c9110ee 0xde006800f00b6 0x2e8a02ac06d0019))))) (q (q (q (q (w 0x34545d5405b80b2 0x1b631a82e30ca2 0x36447687c70d8a 0x70402d80d1021a) (w 0x8a4021837709a6 0xbfc22880130056 0x1d602a800d000a 0x4c114805b0381)) (q (w 0x1d429e805505fe 0x1560068451000a 0x15401182310085 0xde0068451006e) (w 0x3292021c0051779 0x15608c8cdd00b6 0x15402dc0d910d1 0xdc02184510026))) (q (q (w 0x340188055801a 0x4844018ca080eb 0x33744348ca50bde 0x11441038013003e) (w 0x3284093812280f3 0xc5440181ff02a2 0x329469185ef137a 0x16403c80fd19ba)) (q (w 0x10c03a80130032 0x114402a82070056 0x17ba02cc037001a 0x114402c8d230332) (w 0x16c006803700aa 0x3422880370086 0x9ec5bf8a78801b 0x18d42a78525044e)))) (q (q (q (w 0x14042f388370c4a 0x1a1c011837714b2 0xde341868d09a6 0x9ec3e3806d0a49) (w 0x134c2808687154a 0x1a04346802b06ee 0x10e006868f000a 0x8c02ac4d30d0d)) (q (w 0xdc068853d0086 0x1dc009868f0cfe 0x14340802b0d06 0x5ea01bc00d0cf6) (w 0x10e21d8783157a 0x1a1a02cc7870cf1 0x16e33f84d3002a 0x19fc135826f00a9))) (q (q (w 0x156006803700b6 0x19fc269809b0d0d 0x1b6006803700b6 0x10c404c80590c15) (w 0x1b465180550d1e 0x114434284bf0d06 0x34015867b006e 0x3433f800d11ba)) (q (w 0x2ccc05a89ce801b 0x142358385051a 0x9bc6634037801a 0x1661178b7e80ab) (w 0xc4a036c0fd00bd 0x16436a4075800a 0x1e60b9807680b3 0x16463e88ff18f1)))))) (q (q (q (q (q (w 0xac03c801f051a 0x28406c8173001a 0x1660068075000a 0x9fc19a81370139) (w 0x1c2c2e385890aee 0x17b437286ff0d9e 0x26e06c8a5911fe 0x15d42c385bd0139)) (q (w 0x24d42d68151026a 0x1c1c13f822b1712 0x1b5c3af871d0dde 0x7aa04dc0d90136) (w 0x8fc29882270602 0x20c41da8373000e 0x34119802b0b56 0x329440f8cdc813b))) (q (q (w 0x8c5a385ef1942 0xacc2e082c88157 0x314c63e809d04fe 0x4c03680ab10ee) (w 0x364006823300f2 0x1405080590136 0x2b6c5a340598056 0x16404481f51652)) (q (w 0x6e204dc00d00f2 0x1e4044809b06fe 0x22a04dc059001a 0x11dc23a8a7b13c2) (w 0x22e002821f0a0e 0x29fc0b688550a0d 0x127c23488e5068e 0x176c4bb899b0716)))) (q (q (q (w 0x2ae00980190046 0x26c03c805f0116 0x3202cc00d00b2 0x95401f4079863e) (w 0x14a01fc005093e 0x1ad4359853d04fe 0xfe401f831f0d82 0xac434887311d2)) (q (w 0x1aec00286bd001a 0x16400a86b7002a 0x134c24e8760807f 0x414b855280a7) (w 0x122402484f305ce 0x21742c580d501b6 0xddc52c8a5b07ce 0x14c369873d0e86))) (q (q (w 0x204c32886470ea2 0x180430185c7106e 0x694629845b0c16 0x21dc22880a904d6) (w 0xac433887918ba 0x1401f837f00b2 0x1429980108003 0x14cc006403f801a)) (q (w 0xb3410e887e8093 0x2741cf85c10812 0x14bc06e827f000e 0x1eb42f78a7711d2) (w 0xfc002823304d2 0x1240068d2308a2 0x842003c0590002 0x299c1198005130e))))) (q (q (q (q (w 0x2f41298bbe807f 0x341198005007e 0x26fc06e81ea807f 0x18142e38647013a) (w 0x69422d860b0c06 0x22c63e803f18a6 0x21dc2288c51006e 0x1c433887918ba)) (q (w 0x164006802b000a 0x65466340018002 0x400e800d157e 0x1ec43983f8800f) (w 0x6b201bc08908a2 0x1c00c84511692 0x21da003c001001a 0x314422888670332))) (q (q (w 0x60008007003a 0x140688b4d0a79 0x1e433b4007801a 0xac24f80070086) (w 0x14340867b001a 0x433f805b0cea 0x40c00086df0d0a 0x9a446e40078002)) (q (w 0x433f800d000e 0x32003c0010206 0x1a1c26886890262 0x4003867f09a6) (w 0x1e00a80768003 0x742006c12b04d9 0x345c000401593aa 0x14c450c81b6803b)))) (q (q (q (w 0xae0008291142a 0x130c0da88810041 0x22cc25d821d0316 0x403f81f7178e) (w 0x2404004800508aa 0xdfc22a826b01ea 0x441d8005000e 0x1d2467180668043)) (q (w 0x1154040826b011e 0x1c1bf8021000a 0xcea010c00718a2 0x2cd4015800903ee) (w 0x1154000828f1076 0xf9a01fc37f000a 0x31141bb84c912de 0x9ac047873d0056))) (q (q (w 0x314400280a106fe 0x1c22a803f0102 0xdfc0dc8021000a 0x3a447f4021800e) (w 0x840038c5c807f 0x62c45980088043 0xdfc41d8901159e 0x3d4010818d000e)) (q (w 0x68443380438002 0x840038c5d10ee 0x133c02180768093 0x31c2021c0070092) (w 0x259401540498222 0x9ac112815905b2 0x12443b808f0e7a 0x84003837f004a)))))))) (q (q (q (q (q (q (q (w 0x31440038c5d0086 0x22cc53d4007800e 0x232a010caf9046a 0x1c52015c27b0622) (w 0xa6c3b486fd0f9e 0x2da434a40438dfa 0x72024c0fd0dde 0xdb2029c225178e)) (q (w 0x285a02cc001044a 0x2acc2c1405b8806 0x9cc077846f044e 0x76414586d50146) (w 0x4c3a58001003e 0x27f44fb4067800e 0xd3c60e8101024e 0x161442b88310772))) (q (q (w 0x1bf402180e90b06 0x1c009874b00ce 0x18aa021c00f06ee 0x2194279806b1682) (w 0x34413981f7044e 0x28241458d1708de 0x400281d915aa 0x3c1bb8007003e)) (q (w 0x2d8c074800c80cf 0x30a2006c6fb0d5a 0x17e418b804906a6 0x18ac31485890bd6) (w 0xddc006850109da 0xd3c09380868093 0x26ec0af8a110b06 0xddc33786f90e26)))) (q (q (q (w 0xd4c1dc406b81d2 0x18a42c485eb1486 0x140427680798c56 0x3f4074804100d6) (w 0x1c237804900b2 0x19c021800f06ee 0xb1c01f869480d7 0xfe2138429189a)) (q (w 0x183c01f8b4510b9 0x2e4034847b08e2 0x361bb800d0092 0xfe07480830e25) (w 0x2502024c0e900f1 0x1bc15b88710442 0x235c30880590cb6 0x13b42bc84710dfe))) (q (q (w 0x14040248751039a 0x3407e80e9007e 0x4c002806b0372 0x120c0078377000e) (w 0x16c03380430952 0x9f2006c0070002 0xf5c1e483ef0872 0x1d2429580910f6a)) (q (w 0x127c0748ce305b2 0x1c6401a86eb0936 0x4c00c8001001a 0x19c0078377000e) (w 0x1400f8b86801b 0x13640e980ac806b 0x233429585a71942 0xd453b80e90502))))) (q (q (q (q (w 0x46403085010936 0xb5c0448ca50bde 0x4c00c8005001a 0x345a006c00f000e) (w 0xa2c1c8821d178e 0x40108c7d0566 0x21dc0098c5306fe 0x86003800d18ba)) (q (w 0x39c01fc0fd0d29 0xfa021c2b30fa2 0x2f7427f881b0c76 0xacc0218c910522) (w 0x840dc8c7d0272 0xdfc62e8c5310ee 0x4c0008377001a 0x287a006c00f000e))) (q (q (w 0x140438384ef110a 0x1d9c2c88227043a 0x2dfc1c7850308de 0x76401a831f1a2e) (w 0x1da438e80010516 0x1cf426987610026 0x2343834021800e 0xc443b3403f919a)) (q (w 0x2fcc01f827b0502 0x134c3b080210dde 0x1c7466e873d0ed2 0x4c0008005001a) (w 0x19c2006c00f000e 0xb4394819d00b2 0xa2010c4510026 0x239c0268439087a)))) (q (q (q (w 0x8944328ca7014e 0xe3c0fb8591049e 0x240468b850316fe 0x114400980010516) (w 0x1c00680a503b2 0xa416b80348053 0x14c3344029800e 0x134c0298a56805b)) (q (w 0x317443b819d005a 0x1c228802906fe 0x16432d4029801a 0x139a016c451005e) (w 0x229a01fc01902c2 0x13b4152862b044e 0x13c33784d7057a 0x7d401f8225194e))) (q (q (w 0x11442378041005a 0x3c1bb8029012a 0x1c000801300b6 0x18ea01fc00d033a) (w 0x2e4034802f0a02 0x135c31d402f933e 0x16409c82b30cde 0x16c017819d005a)) (q (w 0xa404a80210002 0x4c228800f001a 0xb601f81b9000e 0xee4093835302f9) (w 0x7d42c485eb13ee 0x13b437f862b0c52 0x254074846f0082 0x3c1bb800d0052)))))) (q (q (q (q (q (w 0x4cc4a98c1c805f 0x6e437f804b01a6 0x1b443938501005e 0xa404a800f005a) (w 0x16c01084a90906 0x860038001001a 0x8452b80590541 0x86006800708a2)) (q (w 0x74c41b89a50931 0x126c29185a70c6a 0x46403085010502 0xb5c0448ca50bde) (w 0x3a400380130042 0xddc0068029012a 0x32645ee4021801e 0x14042da8c910b56))) (q (q (w 0xacc31d88d109fe 0x21dc0dc8c7d0272 0x841bf8c5d18a6 0x3a400380130002) (w 0x3c0068029012a 0x134c02c87608043 0x20f43c48cdd0e7a 0x1c228800d0042)) (q (w 0x18ac66286b4801b 0x140c10e84ed0b22 0xd40ec805708de 0x1b3435b80011a2e) (w 0x226c00786bf06ee 0x344338013006e 0x27a010c00708a2 0x1f4c5b84029932e)))) (q (q (q (w 0x15e429d82270d6a 0x16fc32886470a9e 0x14ac26180290b7a 0x401086b30056) (w 0x21a435b88670032 0x3c35f83770d9a 0x4c01b889b0d96 0x860038451001a)) (q (w 0x342c27b804d1a41 0x217c281821b16fe 0x76414586d503ee 0xa60c680011a2e) (w 0x9e42f583c90545 0x18a409d813d08da 0x18ec20d8427084a 0xae15981710af2))) (q (q (w 0x24ec10d80170235 0x27dc0648bf703b6 0x1ad43e9803915b6 0x63401480950056) (w 0xdc365889b0042 0x21a435f86bb0d9a 0x219c36186b10d6e 0x4c228800f001a)) (q (w 0x1e00080070032 0x764145819104e5 0x2d1a006c0070002 0x1c00082910466) (w 0x5e00380ae801f 0x4640b1829313e1 0x862f78a771942 0x3400280a1002e))))) (q (q (q (q (w 0x82c11e85208053 0xecc17183a30936 0xe1c0708373020a 0x20dc40987a904de) (w 0x116c30086050042 0x28400380291102 0x1dc0068081000a 0x331c1b983868043)) (q (w 0x1bd441b8813136a 0x1cfc3ae87090b7a 0x28400380210c82 0x1dc0068081000a) (w 0x17426880028043 0x331c00583228007 0x69c46782250006 0x1dc010818d072e))) (q (q (w 0x238436940038002 0x41c2e382cd03d2 0x27c4140860b055e 0x46453b8ca108b6) (w 0x5c20d82f70bde 0xc24187550076 0x3400280a10102 0x79a005c077000e)) (q (w 0x9c070848506ca 0x5e0038001000a 0x328466e82810131 0x17bc08c8ca514ee) (w 0x34040800b002e 0x331a005c0770006 0xc0058017802e 0x96c363400b80ee)))) (q (q (q (w 0x2b4452f8051091a 0x894541803b03f6 0x9403e8073127e 0x324003807700ba) (w 0x5c00580030002 0x1522001c00300ee 0x1c2c682390d8e 0x407a85de8017)) (q (w 0xe843364017800e 0x270c05e85b9088e 0x2a2a010c0070472 0x21dc648802793e2) (w 0x5c00280030142 0x77c541402980ee 0x6340d388cf00fa 0xae03b80170002))) (q (q (w 0x8444080690052 0x8e404240218006 0x69415980268053 0x21dc63e8c9118a6) (w 0x9e00b80050142 0x3cc68d847306cd 0x21f4004856d096a 0x1f449f822506f6)) (q (w 0xb600081b5000e 0x1dc0018025004d 0x840648029005a 0x400187bd000e) (w 0xc6288077002e 0x3c001c00318ba 0x8744118876802f 0xab420d842b0056))))))) (q (q (q (q (q (w 0x11d400a8aad138a 0x20420283fd142a 0x403a84590016 0xc172801700ee) (w 0x72c1f8400b800e 0x14fc0f28209008e 0x158432384810592 0x180c41187fb0b8e)) (q (w 0x21dc63e8c530c16 0x2204034802b08b6 0xc9c03b80810016 0x11d42548075142a) (w 0x422c82330312 0x5600b80070006 0xa72010c22501fd 0x18240f7834319fe))) (q (q (w 0x8742b088d909ca 0xacc22d88230c16 0x31f40128c53034a 0x6d4064802110ee) (w 0x62423a84c9002a 0x8cc04083fd142a 0x1dc000807508b2 0x2c00b80070006)) (q (w 0x2882001c01718a2 0x1415f8239048e 0xf44f8400b800e 0x562f7811914ee) (w 0x8942718af51091 0x6340d3807d176a 0x5200bc0030002 0x97c005826f1102)))) (q (q (q (w 0x140088003000e 0x2e03b8017001a 0x2c0a1800700e1 0x2e007800300ee) (w 0x6c12c8a1b0b29 0x86c152823f0012 0x5240c3818502fe 0x7e453d81f51652)) (q (w 0x1412f821f08ea 0x2c03b80070002 0xaf456140098006 0x2e003825f043e) (w 0xc003805504bd 0x2462840038012 0x317c00e40038006 0x1c6914009844a))) (q (q (w 0x460018451001f 0x46465282811005 0x3a46508cdd0bde 0x4c006806d0022) (w 0xc01180050142 0x100c2ed4015800e 0xc0008007002a 0x874031846c802b)) (q (w 0x137c27383fb0986 0xa2c0648b31145a 0x6443b8c7d18a6 0x54000805f037e) (w 0x317400380030026 0x335444c4017802a 0xacc14087991006 0x21dc63e8c9118a6))))) (q (q (q (q (w 0x5c036801101d2 0xc2288013000e 0x4600a80050142 0x1c00888530001) (w 0x7c09040118006 0x2fa00ac0070006 0xed4292837309fe 0x17cc1e485ed0c7e)) (q (w 0x46454b828108da 0x6401186430156 0x40df85d10026 0x17c00a806d01d2) (w 0x1c00180450022 0x1c02f800b000a 0x114400780110006 0x132447140058006))) (q (q (w 0xc20083fb0032 0x2433440118002 0x3443b8c5d033a 0x88a006c00509a6) (w 0x5600180070046 0x295c00a800918b9 0xc0028451001a 0x84c2cd89ac8013)) (q (w 0x2c2408b8093091a 0x70c112806509ce 0x2a5c019800d88da 0x401186430bde) (w 0x63422880130032 0xc003805f000a 0x13fc31b401589a2 0x67c24d84c30d8e)))) (q (q (q (w 0x11b411284e709ca 0x441598669002f 0x31f4629819d0502 0x134c00a887718ba) (w 0x4c002818d0032 0x1c018800900da 0x2a5c00640158006 0x6400080230c86)) (q (w 0x1c002818d0026 0x4400b400d8006 0x295c159800d18ba 0x1c64381874b19c6) (w 0x114400c8031002a 0x4c02f8005031a 0x214c00380090006 0x2600180070002))) (q (q (w 0x3611282bd012d 0x6400080230066 0x1c002818d08a2 0x2e00584d10006) (w 0x63400c800d0001 0x295c0018007000a 0x114400485d10016 0x1c001805f000a)) (w 0x18451001e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h87 h90 h95 h96 h97 h103 h109 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2087674 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1082 18),Z2267,Z3758⟩,⟨(R u87 Z343 87),Z1401,(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z555,(R u34 Z1814 34),Z2966,Z4051⟩,⟨(R u111 Z757 111),Z2094,Z3460,Z4153⟩⟩,⟨⟨(R u65 Z126 65),Z1199,Z2332,Z3830⟩,⟨(R u1 Z417 1),Z1479,(R u120 Z2679 120),(R Z3951 u109 109)⟩,⟨Z615,Z1872,(R (R Z3092 u59 59) u64 64),(R Z4073 u96 96)⟩,⟨Z787,(R u98 Z2148 98),Z3546,Z787⟩⟩,⟨⟨(R u1 Z205 1),Z1273,Z2374,Z3866⟩,⟨Z486,Z1536,(R (R Z2752 u119 119) u125 125),Z3972⟩,⟨Z646,(R u98 Z1943 98),Z3220,(R Z4106 u103 103)⟩,⟨Z818,(R u111 Z2203 111),Z3616,Z818⟩⟩,⟨⟨Z262,Z1341,(R u111 Z2462 111),(R Z3906 u103 103)⟩,⟨Z525,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4013⟩,⟨Z704,(R Z2034 u56 56),Z3339,(R Z4127 u109 109)⟩,⟨(R u18 Z971 18),Z2240,Z3697,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1089 18),Z2271,Z3763⟩,⟨Z377,Z1413,(R u55 Z2606 55),Z3935⟩,⟨Z564,(R u98 Z1829 98),Z2994,Z4056⟩,⟨(R u111 Z768 111),(R (R Z2112 u97 97) u109 109),Z3467,Z4159⟩⟩,⟨⟨(R u65 Z130 65),Z1247,Z2339,Z3840⟩,⟨(R u65 Z441 65),(R (R Z1497 u95 95) u125 125),Z2700,Z3956⟩,⟨Z621,(R u34 Z1906 34),Z3111,(R Z4078 u96 96)⟩,⟨Z792,(R u98 Z2158 98),Z3574,Z792⟩⟩,⟨⟨(R u1 Z212 1),(R Z1287 u81 81),(R Z2378 u109 109),Z3875⟩,⟨(R u90 Z497 90),(R (R Z1629 u31 31) u64 64),(R u120 Z2782 120),Z3978⟩,⟨Z656,(R u55 Z1961 55),(R (R Z3226 u125 125) u128 128),(R Z4112 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3620,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1366 u31 31) u59 59),(R u111 Z2468 111),Z3912⟩,⟨Z531,Z1764,Z2912,Z4036⟩,⟨Z719,(R u120 Z2054 120),Z3395,(R Z4132 u109 109)⟩,⟨(R u18 Z983 18),Z2252,Z3719,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u87 Z1161 87),Z2283,Z3774⟩,⟨Z401,(R u90 Z1436 90),Z2636,Z3940⟩,⟨Z588,(R u98 Z1839 98),(R u90 Z3001 90),Z4062⟩,⟨Z779,(R u34 Z2122 34),Z3493,Z4166⟩⟩,⟨⟨Z176,(R Z1259 u26 26),Z2348,Z3849⟩,⟨(R u65 Z449 65),Z1503,(R u55 Z2712 55),Z3961⟩,⟨Z628,(R u34 Z1918 34),(R (R Z3120 u123 123) u128 128),Z4085⟩,⟨Z796,Z2170,Z3589,Z796⟩⟩,⟨⟨(R u65 Z226 65),(R u90 (R u82 Z1323 82) 90),(R u127 (R u111 Z2418 111) 127),Z3881⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2820 55) 63),(R Z3987 u96 96)⟩,⟨(R Z668 u109 109),(R u55 Z1974 55),Z3321,Z4116⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2228,Z3637,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩⟩,⟨⟨Z315,Z1381,Z2511,Z3917⟩,⟨Z542,Z1792,(R (R Z2935 u59 59) u61 61),Z4041⟩,⟨Z723,(R Z2059 u103 103),Z3418,Z4138⟩,⟨(R Z1046 u23 23),Z2256,Z3730,(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3816⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨Z611,Z1854,(R u90 Z3010 90),(R (R Z4067 u96 96) u103 103)⟩,⟨Z783,(R u34 Z2132 34),Z3505,Z783⟩⟩,⟨⟨Z194,(R u90 Z1265 90),Z2368,Z3860⟩,⟨Z459,Z1515,(R (R Z2747 u119 119) u125 125),Z3967⟩,⟨Z634,(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4101⟩,⟨Z808,(R (R Z2196 u47 47) u59 59),Z3596,Z808⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1331 82) 90),(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),(R u120 Z2898 120),Z3999⟩,⟨Z679,Z2013,Z3327,Z4122⟩,⟨(R u87 Z961 87),Z2232,Z3661,(R u87 Z961 87)⟩⟩,⟨⟨Z331,(R (R Z1393 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3924⟩,⟨Z547,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4047⟩,⟨(R (R Z748 u31 31) u47 47),Z2077,Z3451,Z4143⟩,⟨Z1069,Z2261,Z3739,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),Z2268,Z3759⟩,⟨(R Z348 u103 103),Z1404,Z2594,(R Z3930 u109 109)⟩,⟨Z558,(R u98 Z1826 98),(R Z2990 u26 26),(R Z4053 u103 103)⟩,⟨(R u111 Z759 111),Z2100,Z3462,Z4155⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1205 u23 23) u56 56),Z2333,Z3833⟩,⟨(R u1 Z426 1),Z1490,Z2681,Z3952⟩,⟨Z616,Z1875,(R (R Z3093 u59 59) u64 64),(R Z4074 u96 96)⟩,⟨Z789,(R u98 Z2151 98),Z3553,Z789⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2375,Z3868⟩,⟨(R u90 Z488 90),(R u90 Z1545 90),Z2753,Z3973⟩,⟨Z647,(R u98 Z1944 98),Z3223,(R Z4108 u103 103)⟩,⟨Z821,(R u111 Z2207 111),Z3617,Z821⟩⟩,⟨⟨Z275,(R Z1362 u31 31),(R u111 Z2463 111),Z3907⟩,⟨Z528,Z1746,(R u120 (R Z2908 u119 119) 120),Z4015⟩,⟨Z706,(R u120 Z2051 120),Z3341,(R Z4128 u109 109)⟩,⟨(R u18 Z973 18),Z2242,Z3706,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1095 18),Z2272,Z3764⟩,⟨Z378,(R u90 Z1423 90),Z2623,Z3937⟩,⟨Z565,(R u98 Z1836 98),(R u90 Z2995 90),Z4057⟩,⟨(R Z771 u95 95),(R (R Z2116 u97 97) u109 109),Z3488,Z4160⟩⟩,⟨⟨Z139,Z1248,Z2341,Z3841⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),(R u55 Z2701 55),Z3958⟩,⟨Z622,(R u34 Z1910 34),Z3113,(R Z4079 u103 103)⟩,⟨Z793,(R u98 Z2160 98),Z3575,Z793⟩⟩,⟨⟨(R u1 Z213 1),(R u90 (R u82 Z1316 82) 90),(R Z2379 u109 109),Z3876⟩,⟨Z498,(R (R Z1630 u31 31) u64 64),(R u120 Z2793 120),Z3979⟩,⟨Z658,(R u55 Z1964 55),(R (R Z3227 u125 125) u128 128),(R Z4113 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2224,Z3632,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),(R u111 Z2470 111),Z3913⟩,⟨Z532,Z1769,Z2922,(R Z4038 u103 103)⟩,⟨Z720,Z2055,Z3399,Z4133⟩,⟨(R u18 Z985 18),Z2253,Z3722,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u87 Z1167 87),(R (R Z2297 u47 47) u61 61),Z3794⟩,⟨Z403,(R (R Z1445 u84 84) u96 96),(R (R Z2641 u119 119) u123 123),Z3941⟩,⟨Z590,(R u98 Z1840 98),Z3003,Z4063⟩,⟨Z780,(R u34 Z2125 34),Z3495,Z4167⟩⟩,⟨⟨Z185,(R Z1260 u26 26),Z2349,Z3854⟩,⟨(R u65 Z450 65),Z1504,(R u55 Z2716 55),Z3964⟩,⟨Z630,(R u34 Z1922 34),(R Z3121 u123 123),Z4091⟩,⟨Z797,(R (R Z2191 u47 47) u59 59),Z3591,Z797⟩⟩,⟨⟨(R u65 Z227 65),(R u90 (R u82 Z1325 82) 90),(R u127 (R u111 Z2427 111) 127),Z3895⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2823 55) 63),(R Z3993 u103 103)⟩,⟨(R Z669 u109 109),(R u55 Z1977 55),Z3323,Z4118⟩,⟨Z917,Z2229,Z3639,Z917⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1389 u95 95) u123 123),Z2525,Z3918⟩,⟨Z543,(R (R Z1794 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4042⟩,⟨Z724,Z2064,Z3432,Z4139⟩,⟨(R u87 Z1063 87),Z2257,Z3733,(R u87 Z1063 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2329,Z3817⟩,⟨(R u1 Z408 1),(R (R Z1470 u31 31) u61 61),Z2647,Z3947⟩,⟨Z612,Z1860,(R Z3012 u114 114),(R Z4068 u96 96)⟩,⟨Z784,(R u34 Z2135 34),Z3521,Z784⟩⟩,⟨⟨(R u1 Z195 1),(R u90 Z1267 90),Z2369,Z3861⟩,⟨Z460,Z1516,(R (R Z2748 u119 119) u125 125),(R Z3969 u103 103)⟩,⟨Z637,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),(R Z4103 u103 103)⟩,⟨Z810,(R u111 Z2197 111),Z3613,Z810⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1332 82) 90),(R (R Z2458 u47 47) u64 64),Z3902⟩,⟨Z521,(R u98 Z1735 98),(R u120 Z2901 120),Z4005⟩,⟨Z694,Z2016,Z3328,Z4123⟩,⟨(R u87 Z962 87),Z2233,Z3670,(R u87 Z962 87)⟩⟩,⟨⟨(R u87 Z332 87),Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3925 u96 96)⟩,⟨Z548,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4048⟩,⟨(R (R Z749 u31 31) u47 47),Z2086,Z3452,Z4147⟩,⟨(R (R Z1074 u81 81) u86 86),Z2262,Z3741,(R (R Z1074 u81 81) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),Z2269,Z3760⟩,⟨Z353,Z1411,(R u55 Z2595 55),Z3931⟩,⟨Z560,(R u98 Z1827 98),(R Z2991 u26 26),Z4054⟩,⟨(R u111 Z763 111),Z2106,Z3463,Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u120 (R u87 Z1218 87) 120),Z2335,Z3835⟩,⟨(R u65 Z434 65),(R (R Z1495 u95 95) u125 125),(R u120 Z2690 120),Z3953⟩,⟨Z617,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z3094 u59 59) u64 64),(R Z4076 u96 96)⟩,⟨Z790,(R u98 Z2154 98),Z3559,Z790⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R Z2376 u109 109),Z3873⟩,⟨Z489,(R (R Z1550 u86 86) u96 96),(R Z2776 u56 56),Z3975⟩,⟨Z650,(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),(R Z4109 u103 103)⟩,⟨(R Z827 u96 96),(R u111 Z2214 111),Z3618,(R Z827 u96 96)⟩⟩,⟨⟨Z288,(R (R Z1363 u31 31) u59 59),(R u111 Z2465 111),(R Z3908 u109 109)⟩,⟨Z529,Z1751,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4034⟩,⟨Z713,Z2052,Z3351,(R Z4130 u109 109)⟩,⟨(R u18 Z981 18),Z2247,Z3716,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u87 Z1156 87),Z2273,Z3765⟩,⟨Z384,(R u90 Z1424 90),Z2624,Z3938⟩,⟨Z571,(R u98 Z1837 98),Z2997,Z4059⟩,⟨Z777,Z2117,Z3489,Z4161⟩⟩,⟨⟨(R Z165 u2 2),Z1251,Z2343,Z3847⟩,⟨(R u65 Z446 65),Z1500,(R u55 Z2703 55),Z3959⟩,⟨Z625,(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),Z4081⟩,⟨Z794,(R u98 Z2161 98),Z3578,Z794⟩⟩,⟨⟨(R u65 Z221 65),(R u90 (R u82 Z1319 82) 90),(R Z2380 u109 109),Z3878⟩,⟨(R u90 Z501 90),(R (R Z1631 u31 31) u64 64),(R (R Z2804 u86 86) u114 114),Z3980⟩,⟨(R Z666 u109 109),(R u55 Z1968 55),Z3317,(R Z4114 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2226,Z3633,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z302,Z1370,(R Z2487 u128 128),Z3915⟩,⟨Z539,Z1780,(R (R Z2933 u59 59) u61 61),Z4039⟩,⟨Z721,(R u120 Z2056 120),Z3412,Z4135⟩,⟨(R u18 Z986 18),Z2254,Z3724,(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3799⟩,⟨Z404,Z1447,(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z599,(R u98 Z1841 98),(R u90 Z3004 90),Z4064⟩,⟨Z781,(R u34 Z2128 34),Z3496,Z781⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1262 90),Z2355,Z3858⟩,⟨(R u65 Z452 65),Z1509,Z2733,Z3965⟩,⟨Z632,(R u34 Z1924 34),(R (R Z3122 u123 123) u128 128),Z4093⟩,⟨Z804,(R (R Z2193 u47 47) u59 59),Z3593,Z804⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1328 82) 90),(R u111 (R (R Z2430 u103 103) u109 109) 111),Z3896⟩,⟨Z516,(R u34 (R u1 Z1669 1) 34),(R (R u55 (R Z2829 u23 23) 55) u56 56),Z3995⟩,⟨(R Z670 u109 109),(R Z1980 u47 47),Z3324,Z4119⟩,⟨(R Z940 u23 23),Z2230,Z3641,(R Z940 u23 23)⟩⟩,⟨⟨Z328,(R (R Z1390 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3919⟩,⟨Z544,(R (R Z1795 u97 97) u103 103),Z2948,Z4044⟩,⟨(R Z745 u31 31),Z2070,Z3437,Z4140⟩,⟨(R u87 Z1064 87),Z2258,Z3735,(R u87 Z1064 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1182,Z2330,Z3823⟩,⟨(R u1 Z411 1),(R (R Z1471 u31 31) u61 61),(R Z2670 u56 56),(R Z3949 u103 103)⟩,⟨Z613,Z1866,Z3071,(R (R Z4069 u96 96) u109 109)⟩,⟨Z785,(R u34 Z2137 34),Z3524,Z785⟩⟩,⟨⟨(R u1 Z200 1),(R u90 Z1268 90),Z2370,Z3863⟩,⟨Z472,(R u90 Z1532 90),(R Z2749 u119 119),Z3970⟩,⟨Z638,(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64),(R (R Z4104 u103 103) u109 109)⟩,⟨Z814,Z2200,Z3614,Z814⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1334 82) 90),(R (R Z2459 u47 47) u64 64),(R Z3903 u96 96)⟩,⟨Z522,(R u98 Z1736 98),(R u120 Z2904 120),Z4007⟩,⟨Z695,Z2020,Z3333,(R Z4124 u109 109)⟩,⟨Z963,Z2235,Z3680,Z963⟩⟩,⟨⟨(R u87 Z334 87),Z1399,(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨Z550,(R u34 Z1812 34),(R (R Z2964 u123 123) u125 125),Z4049⟩,⟨(R (R Z750 u31 31) u47 47),Z2088,Z3456,Z4149⟩,⟨(R u18 Z1077 18),Z2265,Z3745,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1088 18),Z2270,Z3762⟩,⟨Z363,Z1412,(R u55 Z2601 55),Z3934⟩,⟨Z562,(R u98 Z1828 98),Z2992,(R Z4055 u109 109)⟩,⟨(R u111 Z765 111),(R (R Z2111 u97 97) u109 109),Z3465,Z4157⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2337,Z3837⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z3955⟩,⟨Z618,Z1905,(R (R Z3096 u59 59) u64 64),(R Z4077 u96 96)⟩,⟨Z791,(R u98 Z2157 98),Z3572,Z791⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R Z2377 u109 109),Z3874⟩,⟨(R u90 Z495 90),(R (R Z1628 u31 31) u64 64),(R u120 Z2781 120),Z3976⟩,⟨Z652,(R u98 Z1950 98),(R (R Z3225 u125 125) u128 128),(R Z4111 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2220 u123 123),Z3619,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1364 u31 31) u59 59),(R u111 Z2466 111),Z3909⟩,⟨Z530,Z1763,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4035 u96 96)⟩,⟨Z718,(R u120 Z2053 120),Z3385,(R Z4131 u109 109)⟩,⟨(R u18 Z982 18),Z2250,Z3718,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u87 Z1158 87),Z2274,Z3773⟩,⟨Z400,Z1430,Z2630,Z3939⟩,⟨Z581,(R u98 Z1838 98),(R u90 Z2998 90),Z4060⟩,⟨Z778,(R u34 Z2119 34),Z3491,Z4165⟩⟩,⟨⟨Z172,(R Z1256 u26 26),Z2345,Z3848⟩,⟨(R u65 Z447 65),Z1502,(R u55 Z2704 55),Z3960⟩,⟨Z627,(R u34 Z1912 34),(R (R Z3119 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨Z795,Z2166,Z3579,Z795⟩⟩,⟨⟨(R u65 Z225 65),(R u90 (R u82 Z1322 82) 90),(R u127 (R u111 Z2414 111) 127),Z3879⟩,⟨(R u90 Z504 90),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2817 55) 63),Z3985⟩,⟨(R Z667 u109 109),(R u55 Z1970 55),Z3318,Z4115⟩,⟨(R u18 Z890 18),Z2227,Z3635,(R u18 Z890 18)⟩⟩,⟨⟨Z309,Z1375,Z2488,Z3916⟩,⟨Z541,Z1782,(R (R Z2934 u59 59) u61 61),(R Z4040 u109 109)⟩,⟨Z722,(R u120 Z2057 120),Z3417,Z4136⟩,⟨Z1023,Z2255,Z3726,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3813⟩,⟨Z405,Z1453,(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨Z606,Z1852,(R u90 Z3007 90),(R Z4065 u96 96)⟩,⟨Z782,(R u34 Z2131 34),Z3498,Z782⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 Z1264 90),Z2367,Z3859⟩,⟨Z455,Z1510,Z2736,(R Z3966 u96 96)⟩,⟨Z633,(R u98 Z1932 98),Z3177,Z4099⟩,⟨Z805,(R (R Z2195 u47 47) u59 59),Z3595,Z805⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1329 82) 90),Z2435,Z3897⟩,⟨Z518,(R u34 Z1719 34),(R u120 Z2897 120),(R Z3997 u109 109)⟩,⟨Z671,Z2011,Z3325,Z4121⟩,⟨(R u87 Z960 87),Z2231,Z3651,(R u87 Z960 87)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1392 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3923⟩,⟨Z546,Z1799,(R (R Z2959 u123 123) u125 125),Z4045⟩,⟨(R (R Z747 u31 31) u47 47),Z2076,Z3439,Z4141⟩,⟨(R u87 Z1065 87),Z2259,Z3737,(R u87 Z1065 87)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1196,Z2331,Z3824⟩,⟨(R u1 Z415 1),(R (R Z1473 u31 31) u61 61),(R u120 Z2678 120),Z3950⟩,⟨Z614,Z1867,Z3087,(R Z4070 u96 96)⟩,⟨Z786,(R u98 Z2145 98),Z3525,Z786⟩⟩,⟨⟨(R u1 Z201 1),(R u90 Z1271 90),Z2371,Z3864⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1533 90),(R (R Z2750 u119 119) u125 125),(R Z3971 u109 109)⟩,⟨Z645,(R u98 Z1942 98),(R (R Z3201 u61 61) u64 64),(R Z4105 u103 103)⟩,⟨Z816,(R u111 Z2201 111),Z3615,Z816⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1337 90),(R (R Z2460 u47 47) u64 64),Z3904⟩,⟨Z524,(R u98 Z1739 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4011⟩,⟨Z701,Z2026,Z3337,(R Z4125 u109 109)⟩,⟨(R (R Z967 u81 81) u84 84),Z2236,Z3690,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u87 Z340 87),Z1400,(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103)⟩,⟨Z554,(R u34 Z1813 34),Z2965,(R Z4050 u96 96)⟩,⟨(R u111 Z754 111),Z2093,Z3458,Z4151⟩,⟨(R u18 Z1081 18),Z2266,Z3756,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
