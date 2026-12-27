import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 172627285393434) (lf 1056863) (lf 141838208024582)) (node (lf 14161240211) (lf 7315628109) (lf 3178861) (lf 14161240211)) (node (lf 160532187676712) (lf 1777865) (lf 131953073193006) (lf 160532187676712)) (node (lf 106114751783081) (lf 136904835670185) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 12953493661) (lf 3547567) (lf 92919001391241)) (node (lf 819738705199775878) (lf 14027448463) (lf 3391869) (lf 819738705199775878)) (node (lf 127005875364007) (lf 120960977617098) (lf 136351925076026) (lf 127005875364007)) (node (lf 63225878470707) (lf 1892527) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 112710479093899) (lf 1679561) (lf 3359023) (lf 112710479093899)) (node (lf 6107389979) (lf 8855378520966094717072) (lf 119856431841296) (lf 6107389979)) (node (lf 102816082665643) (lf 16980353181) (lf 126458467762266) (lf 102816082665643)) (node (lf 1089971177462849682) (lf 133605831098546) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 927837190414786698) (lf 15638012103) (lf 3473729) (lf 927837190414786698)) (node (lf 157231907782670) (lf 14832836821) (lf 138548666662936) (lf 157231907782670)) (node (lf 1360113478899417102) (lf 1612345848116297766) (lf 138555109113976) (lf 1360113478899417102)) (node (lf 100617327796375) (lf 13872528070710125199416) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 9799024774) (lf 12550824091) (lf 8658067521) (lf 9799024774)) (node (lf 954862087250813074) (lf 14832771277) (lf 3482023) (lf 954862087250813074)) (node (lf 12081004712) (lf 14564270233) (lf 113261912113206) (lf 12081004712)) (node (lf 106114751766673) (lf 1941613) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 900803498022609030) (lf 16980123805) (lf 3440927) (lf 900803498022609030)) (node (lf 720660063086346376) (lf 14027448525) (lf 3408255) (lf 720660063086346376)) (node (lf 11879653543) (lf 1810525) (lf 126456722931776) (lf 11879653543)) (node (lf 11289920813158069854226) (lf 13577380161132188991568) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 3154255887) (lf 1630279) (lf 3506479) (lf 3154255887)) (node (lf 120409073868947) (lf 16309199059) (lf 136349106503696) (lf 120409073868947)) (node (lf 95669055742090) (lf 14832836769) (lf 138553095848026) (lf 95669055742090)) (node (lf 1482931) (lf 68727597867061) (lf 1482931) (lf 1482931))) (node (node (lf 7674638247921714299016) (lf 15638143177) (lf 3342661) (lf 7674638247921714299016)) (node (lf 157236471185422) (lf 14564352199) (lf 113260167282716) (lf 157236471185422)) (node (lf 11879702695) (lf 15638257831) (lf 11879702695) (lf 11879702695)) (node (lf 12282282134) (lf 16712106200) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 13355786375) (lf 12953542829) (lf 3162371) (lf 13355786375)) (node (lf 3691175955) (lf 14832738445) (lf 3539315) (lf 3691175955)) (node (lf 30239724199943) (lf 136903762026649) (lf 136351656640566) (lf 30239724199943)) (node (lf 132504104607913) (lf 1639378441399271468) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1812062219) (lf 1441222253865271344) (lf 3178789) (lf 1812062219)) (node (lf 972865490711117960) (lf 16174948559) (lf 3539327) (lf 972865490711117960)) (node (lf 15637815465) (lf 16980353243) (lf 138551351017536) (lf 15637815465)) (node (lf 133602945179827) (lf 1085497268139327664) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 3154239495) (lf 13490512007) (lf 3424567) (lf 3154239495)) (node (lf 981886983818403986) (lf 14698569875) (lf 102264782405656) (lf 981886983818403986)) (node (lf 1450157) (lf 14765719712) (lf 136354877866086) (lf 1450157)) (node (lf 1499191) (lf 139104664576213) (lf 1499191) (lf 1499191))) (node (node (lf 3422773267) (lf 50033081294923) (lf 3293523) (lf 3422773267)) (node (lf 106113677893777) (lf 14497235142) (lf 131951865233436) (lf 106113677893777)) (node (lf 35737416622125) (lf 1044962122311188646) (lf 35737416622125) (lf 35737416622125)) (node (lf 35737953558553) (lf 14020102025498824900700) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13355901063) (lf 16980074677) (lf 3350935) (lf 13355901063)) (node (lf 10268893319) (lf 12322848423588720590862) (lf 3449251) (lf 10268893319)) (node (lf 100617059377319) (lf 12765570287955625000986) (lf 119859250413626) (lf 100617059377319)) (node (lf 1466419) (lf 1974503) (lf 1466419) (lf 1466419))) (node (node (lf 11476787339) (lf 12953460897) (lf 3162407) (lf 11476787339)) (node (lf 50031738724379) (lf 132505178579089) (lf 100065222246416) (lf 50031738724379)) (node (lf 32438747504683) (lf 16980353237) (lf 131955220676686) (lf 32438747504683)) (node (lf 133602945163411) (lf 133605898215603) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 113809185431687) (lf 1035941177416278150) (lf 3522875) (lf 113809185431687)) (node (lf 14832378013) (lf 6241820755) (lf 126454038577176) (lf 14832378013)) (node (lf 26941189349391) (lf 1859683) (lf 2031736) (lf 26941189349391)) (node (lf 1396146674501828646) (lf 1135041812513849524) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 10403111059) (lf 120410416439435) (lf 3539291) (lf 10403111059)) (node (lf 10805780625) (lf 14094483606) (lf 100067235512366) (lf 10805780625)) (node (lf 62125695688721) (lf 136905372803303) (lf 62125695688721) (lf 62125695688721)) (node (lf 66524816023593) (lf 139104664527069) (lf 66524816023593) (lf 66524816023593))))) (node (node (node (node (lf 1138823) (lf 172627285327898) (lf 25636634718) (lf 1138823)) (node (lf 14161436819) (lf 14027432139) (lf 3244397) (lf 14161436819)) (node (lf 1417385) (lf 2040025) (lf 136351119769646) (lf 1417385)) (node (lf 132503030849705) (lf 1117024664621465768) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 16980123829) (lf 3383707) (lf 110511187435657)) (node (lf 88520954929289) (lf 936862535504150670) (lf 3416479) (lf 88520954929289)) (node (lf 1035923583082487942) (lf 120960977617050) (lf 138550948364346) (lf 1035923583082487942)) (node (lf 63225610002451) (lf 1695919) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 918828892453707914) (lf 1745097) (lf 3408175) (lf 918828892453707914)) (node (lf 102814874558603) (lf 1728595) (lf 126453501706256) (lf 102814874558603)) (node (lf 102815948431499) (lf 9298154428528259072156) (lf 1785946) (lf 102815948431499)) (node (lf 1089973376486105234) (lf 2007157) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 927837190414786694) (lf 14564335817) (lf 3506497) (lf 927837190414786694)) (node (lf 1288081172219478030) (lf 16443449557) (lf 100066027552796) (lf 1288081172219478030)) (node (lf 1360113478899384334) (lf 1612345848116068390) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 100617260679318) (lf 13872528070710125068344) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1543626759) (lf 102816351084699) (lf 8658034801) (lf 1543626759)) (node (lf 954862087519248530) (lf 15906513101) (lf 3359091) (lf 954862087519248530)) (node (lf 1368103) (lf 16711884953) (lf 119858981978166) (lf 1368103)) (node (lf 132504104607917) (lf 68727060930637) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 900812294115631238) (lf 1135009372759752860) (lf 3473695) (lf 900812294115631238)) (node (lf 7969714099905612644488) (lf 114912858316945) (lf 3441023) (lf 7969714099905612644488)) (node (lf 11342766217) (lf 68725718605853) (lf 1572928) (lf 11342766217)) (node (lf 11289920815357093109778) (lf 13577380161132188794928) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 5301739535) (lf 56630151012359) (lf 3522863) (lf 5301739535)) (node (lf 120409073868939) (lf 14295916691) (lf 138548129792016) (lf 120409073868939)) (node (lf 3288703019) (lf 14832771233) (lf 1884262) (lf 3288703019)) (node (lf 16443154611) (lf 139104933028083) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638256168252850312) (lf 14564270217) (lf 3359055) (lf 7674638256168252850312)) (node (lf 1288081172219478030) (lf 14564352151) (lf 119857237147676) (lf 1288081172219478030)) (node (lf 11745452175) (lf 128108608413863) (lf 11745452175) (lf 11745452175)) (node (lf 100617260679318) (lf 16712007896) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 12953542813) (lf 3187075) (lf 10134610055)) (node (lf 3691175943) (lf 15906480269) (lf 3252619) (lf 3691175943)) (node (lf 56628540203047) (lf 16711885001) (lf 138550679928886) (lf 56628540203047)) (node (lf 132503030800529) (lf 139104396091597) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 2885804043) (lf 175930450911288) (lf 3227941) (lf 2885804043)) (node (lf 1269787) (lf 14027448465) (lf 83572547584016) (lf 1269787)) (node (lf 15637749897) (lf 14832853149) (lf 119860592590926) (lf 15637749897)) (node (lf 133603213615283) (lf 1990771) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5301985295) (lf 15503843527) (lf 3506487) (lf 5301985295)) (node (lf 981886983818403978) (lf 16309182611) (lf 105563317338136) (lf 981886983818403978)) (node (lf 11879686285) (lf 14765654176) (lf 138553901154406) (lf 11879686285)) (node (lf 31339772796951) (lf 139104933028053) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 5570256915) (lf 120410416455883) (lf 3359067) (lf 5570256915)) (node (lf 10805813393) (lf 14497235094) (lf 133051376877596) (lf 10805813393)) (node (lf 35737416622121) (lf 1908841) (lf 35737416622121) (lf 35737416622121)) (node (lf 66524816023607) (lf 1711438235534524524) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13356032135) (lf 12550774941) (lf 3449251) (lf 13356032135)) (node (lf 12282175639) (lf 114912858300615) (lf 3539321) (lf 12282175639)) (node (lf 100616656707719) (lf 121510733439179) (lf 126456320278586) (lf 100616656707719)) (node (lf 32439284441139) (lf 1974479) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 13624369291) (lf 12953452704) (lf 3162411) (lf 13624369291)) (node (lf 3959644179) (lf 16174948553) (lf 102264245534736) (lf 3959644179)) (node (lf 32438747488267) (lf 14832803997) (lf 133054732320846) (lf 32438747488267)) (node (lf 133603213598867) (lf 134156727894226) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 113811198697611) (lf 1646665) (lf 3375425) (lf 113811198697611)) (node (lf 14832345237) (lf 14564368595) (lf 1245208) (lf 14832345237)) (node (lf 26941189316623) (lf 1884387) (lf 2064508) (lf 26941189316623)) (node (lf 1396146674501828630) (lf 1135043461982617780) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 12013723795) (lf 119860593524939) (lf 3318163) (lf 12013723795)) (node (lf 12953329817) (lf 1777753) (lf 105564793733166) (lf 12953329817)) (node (lf 62126769446953) (lf 136904835915945) (lf 62126769446953) (lf 62126769446953)) (node (lf 66524816023577) (lf 16980549869) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 1414162721943142426) (lf 8658067577) (lf 1204359)) (node (lf 86321931657363) (lf 14832738507) (lf 3375473) (lf 86321931657363)) (node (lf 1482921) (lf 1777817) (lf 102266795671606) (lf 1482921)) (node (lf 106114751783057) (lf 1080992019110232232) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 110512261243017) (lf 12953428125) (lf 3359007) (lf 110512261243017)) (node (lf 119307280507017) (lf 1712209) (lf 3359103) (lf 119307280507017)) (node (lf 1384489) (lf 120960977551514) (lf 113262583201856) (lf 1384489)) (node (lf 63225878437907) (lf 131956832059566) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 918828892453732493) (lf 1745101) (lf 3440943) (lf 918828892453732493)) (node (lf 120407060603019) (lf 1522266157712302098) (lf 1179664) (lf 120407060603019)) (node (lf 102816082649227) (lf 778331) (lf 131956025983066) (lf 102816082649227)) (node (lf 1482805) (lf 68727597867123) (lf 1482805) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 15638077641) (lf 3522881) (lf 6493974569610265067656)) (node (lf 157236471218198) (lf 16443482325) (lf 102265050841116) (lf 157236471218198)) (node (lf 1360112928808026126) (lf 128108608643271) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12282380454) (lf 136905574121688) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 4765048839) (lf 102816283967642) (lf 8658034753) (lf 4765048839)) (node (lf 1237015) (lf 14027432077) (lf 3391859) (lf 1237015)) (node (lf 30239724216359) (lf 16711885013) (lf 1490998) (lf 30239724216359)) (node (lf 132503030833297) (lf 68727060930605) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 900812294652502150) (lf 1135012671294636188) (lf 3490079) (lf 900812294652502150)) (node (lf 972865490711134356) (lf 14027448521) (lf 3473791) (lf 972865490711134356)) (node (lf 15637749927) (lf 14832853205) (lf 131954281152576) (lf 15637749927)) (node (lf 102816619602099) (lf 13577380161131920359472) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 43433863553039) (lf 13893181639) (lf 3162419) (lf 43433863553039)) (node (lf 837755303000948874) (lf 133605361361107) (lf 85772107743256) (lf 837755303000948874)) (node (lf 7315267629) (lf 14564335777) (lf 131956831289446) (lf 7315267629)) (node (lf 1482901) (lf 136905641320661) (lf 1482901) (lf 1482901))) (node (node (lf 3422740499) (lf 15638012041) (lf 3457359) (lf 3422740499)) (node (lf 106113677893785) (lf 14564253847) (lf 126454307012636) (lf 106113677893785)) (node (lf 792729753094504590) (lf 15504007367) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 35737953558581) (lf 136905574121688) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 11208351879) (lf 16980123835) (lf 3227907) (lf 11208351879)) (node (lf 10268893331) (lf 1695823) (lf 3375481) (lf 10268893331)) (node (lf 56628003266567) (lf 14564270233) (lf 105565599039546) (lf 56628003266567)) (node (lf 132504104607889) (lf 139104127393965) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 2885902347) (lf 175930450911280) (lf 3309861) (lf 2885902347)) (node (lf 3959660571) (lf 16174948557) (lf 85771570872336) (lf 3959660571)) (node (lf 1044931881915957384) (lf 121510733455517) (lf 126457662455886) (lf 1044931881915957384)) (node (lf 102816619585683) (lf 1666395641519685682) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 13893165191) (lf 3522871) (lf 96216999387275)) (node (lf 1286173) (lf 133605361344659) (lf 113259898847256) (lf 1286173)) (node (lf 1941677) (lf 14497218720) (lf 1966192) (lf 1941677)) (node (lf 31339772698647) (lf 139104933028021) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 10134659219) (lf 113813212455051) (lf 3391835) (lf 10134659219)) (node (lf 12953329821) (lf 118761350283414) (lf 136349911810076) (lf 12953329821)) (node (lf 35737416622097) (lf 66528037642343) (lf 35737416622097) (lf 35737416622097)) (node (lf 66524279136281) (lf 1711438235534524508) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 92918464454791) (lf 16980074669) (lf 3482023) (lf 92918464454791)) (node (lf 12282159251) (lf 14027448523) (lf 3187075) (lf 12282159251)) (node (lf 127005875314855) (lf 121510733439131) (lf 1523770) (lf 127005875314855)) (node (lf 63225878454323) (lf 1974447) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 13624500363) (lf 696397) (lf 3244331) (lf 13624500363)) (node (lf 3959644171) (lf 14027399313) (lf 105562780467216) (lf 3959644171)) (node (lf 1342097980676988938) (lf 16980353229) (lf 136353267253326) (lf 1342097980676988938)) (node (lf 837769598330101906) (lf 134156727894194) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 783705509597364358) (lf 14027399367) (lf 3408193) (lf 783705509597364358)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 131951596797976) (lf 8117288054694580748428)) (node (lf 25841409253391) (lf 1982691) (lf 136355548954736) (lf 25841409253391)) (node (lf 1396146674501730326) (lf 2039929) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 14161207443) (lf 113263389532298) (lf 3514795) (lf 14161207443)) (node (lf 12953329809) (lf 1777877) (lf 113261375242286) (lf 12953329809)) (node (lf 62126769446929) (lf 136905372803273) (lf 62126769446929) (lf 62126769446929)) (node (lf 1531963) (lf 16980549853) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1204363) (lf 12550824107) (lf 8658067569) (lf 1204363)) (node (lf 117108525703317) (lf 15906480331) (lf 3457393) (lf 117108525703317)) (node (lf 1482925) (lf 16711885001) (lf 105565330604086) (lf 1482925)) (node (lf 132504104607919) (lf 1117020816129196200) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 756688309946753158) (lf 16980123821) (lf 3408159) (lf 756688309946753158)) (node (lf 119307280490633) (lf 62127843434513) (lf 3383707) (lf 119307280490633)) (node (lf 3825606697) (lf 120410617757850) (lf 119859653066816) (lf 3825606697)) (node (lf 11289668611578937106450) (lf 1974385) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 1171471) (lf 14228750536) (lf 3457327) (lf 1171471)) (node (lf 120409073885339) (lf 14698586323) (lf 131951059927056) (lf 120409073885339)) (node (lf 102266259734699) (lf 778319) (lf 136354072559706) (lf 102266259734699)) (node (lf 3825639475) (lf 68727597867093) (lf 3825639475) (lf 3825639475))) (node (node (lf 7674566190327676371080) (lf 14027399305) (lf 3547567) (lf 7674566190327676371080)) (node (lf 157236471218190) (lf 14832803989) (lf 105563585773596) (lf 157236471218190)) (node (lf 11879702699) (lf 15638257863) (lf 11879702699) (lf 11879702699)) (node (lf 12282380438) (lf 16712106216) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 11208302727) (lf 12953542837) (lf 8657969217) (lf 11208302727)) (node (lf 3691192343) (lf 15906611405) (lf 3424627) (lf 3691192343)) (node (lf 56628003282983) (lf 14564368537) (lf 131953610063926) (lf 56628003282983)) (node (lf 106114751733905) (lf 1639371844329504812) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1138699) (lf 1581121) (lf 3522847) (lf 1138699)) (node (lf 972865490711134344) (lf 114912858284177) (lf 3506559) (lf 972865490711134344)) (node (lf 11879653513) (lf 14832853197) (lf 136352327729216) (lf 11879653513)) (node (lf 100617462112403) (lf 16175145169) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 3154239499) (lf 15503794375) (lf 3309875) (lf 3154239499)) (node (lf 981870491076804746) (lf 16309248211) (lf 100065759117336) (lf 981870491076804746)) (node (lf 1417387) (lf 14765719760) (lf 133056342933606) (lf 1417387)) (node (lf 2007221) (lf 136905641320629) (lf 2007221) (lf 2007221))) (node (node (lf 5570224147) (lf 8560262142083443769480) (lf 3490127) (lf 5570224147)) (node (lf 10805813401) (lf 14161600663) (lf 1277980) (lf 10805813401)) (node (lf 1450033) (lf 15504007335) (lf 1450033) (lf 1450033)) (node (lf 31339772813337) (lf 2072701) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 11208417415) (lf 12550840477) (lf 3293443) (lf 11208417415)) (node (lf 100615582834823) (lf 12322848423588720623630) (lf 3424633) (lf 100615582834823)) (node (lf 10847144912192706764806) (lf 16711884953) (lf 113262180548666) (lf 10847144912192706764806)) (node (lf 8855234388183685070992) (lf 131957301805228) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 10403045515) (lf 1441222253865271344) (lf 3326245) (lf 10403045515)) (node (lf 6107144219) (lf 14027432081) (lf 95667175669776) (lf 6107144219)) (node (lf 1400875) (lf 139103053766861) (lf 1687630) (lf 1400875)) (node (lf 133603213631667) (lf 134706483585203) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 113809185431691) (lf 15503777927) (lf 3391803) (lf 113809185431691)) (node (lf 10805813403) (lf 1089990970819895442) (lf 119856968712216) (lf 10805813403)) (node (lf 1433647) (lf 120960776274080) (lf 1982578) (lf 1433647)) (node (lf 30239992635415) (lf 1117027414004367540) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 12013707411) (lf 120410282221707) (lf 3490139) (lf 12013707411)) (node (lf 106113677861009) (lf 14497136790) (lf 138548935098396) (lf 106113677861009)) (node (lf 62126769446959) (lf 66528037642281) (lf 62126769446959) (lf 62126769446959)) (node (lf 66524816023605) (lf 1711438235534458972) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 110510650499207) (lf 16980074653) (lf 3514795) (lf 110510650499207)) (node (lf 12282159239) (lf 14027448519) (lf 3375485) (lf 12282159239)) (node (lf 100617059360903) (lf 120410684874907) (lf 131953878499386) (lf 100617059360903)) (node (lf 32439284424723) (lf 1892559) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 7453250302387237781643) (lf 178126521466952) (lf 3309867) (lf 7453250302387237781643)) (node (lf 6107127819) (lf 16174948497) (lf 113259361976336) (lf 6107127819)) (node (lf 1342104577746755594) (lf 14832738461) (lf 138552290541646) (lf 1342104577746755594)) (node (lf 1089973376620331187) (lf 134156727763122) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 927820697673220230) (lf 14564270279) (lf 3440961) (lf 927820697673220230)) (node (lf 1812127759) (lf 16443416787) (lf 136349643374616) (lf 1812127759)) (node (lf 1360113478899417126) (lf 1892455) (lf 138554572243056) (lf 1360113478899417126)) (node (lf 1396146124410372118) (lf 13872528070710125199448) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 12013756563) (lf 119860459298954) (lf 3424615) (lf 12013756563)) (node (lf 864779649611399312) (lf 14564368537) (lf 1425454) (lf 864779649611399312)) (node (lf 106114751783085) (lf 136905372803241) (lf 106114751783085) (lf 106114751783085)) (node (lf 172627285393450) (lf 139104597410012) (lf 172627285393450) (lf 172627285393450))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ee0bc817d09f5 0x13ec25b81770979 0x158e131824689f7 0x10922b2c04902c1) (w 0x39422d8425894e 0x15a624c84448acf 0x3922b5c4a708b5 0xe402e456d8182)) (q (w 0x1196210846480bb 0x10b411b841f08c5 0x125e24c849688c7 0x10bc1f184210935) (w 0xc2618482468adf 0x100a1efc37507bd 0x12922b8c423094a 0x100c2b9c495094e))) (q (q (w 0x11062b584408aeb 0x91a2b1c2830ac5 0x10ba155c2ab055e 0x47c0f442af8842) (w 0x12be25784028aef 0x10bc20184210961 0x111c244842a885f 0x15ee04681e68af3)) (q (w 0xbda0f5c10b03d5 0x304073457d8132 0x113624e844c8aff 0x6a608081a90862) (w 0xb20ecc1f303b1 0x98c17b400f801e 0x15e4073458184ba 0xd4c16d85628b07)))) (q (q (q (w 0x1616192832306a2 0x4f22c3c33101f6 0xfaa2c4c4130876 0x514004458b8616) (w 0x108e211849e8b1b 0x8ea236c48908d9 0xaec1aa458f8322 0x11be23e846e8b23)) (q (w 0x6442c9c2230211 0x11422cac23b02a2 0x129c239441b8836 0x115e251845688e7) (w 0x11cc24f4597884e 0x4042c484308b33 0x8ec0a8822a8b13 0x8fc20c84688b37))) (q (q (w 0xab4123423f886e 0xd5419e83390833 0xcbc20c443786a2 0x11a625584028833) (w 0x12ae19e8339048d 0xbc2184c2ff0611 0x1074223459d859e 0x11842d0c1630b3f)) (q (w 0x34c00380d08b47 0x34e154824681a3 0xd441a98315061e 0x15be2b780e08b4b) (w 0x10b40ee841f08a5 0xd4c2b1832088a7 0x106c21445638662 0x111c24484ac8b4f))))) (q (q (q (q (w 0x16a60b184898806 0x1282225c4210895 0x107c21645ab8946 0x10b60968108883f) (w 0x4222d6c1810211 0xf2c1f445af82fe 0x16be0c085ae8b63 0xfa41f583cf0859)) (q (w 0x16ce1078108885b 0x9f22dac2d105e5 0x9e400445b7850a 0x16ee1e583bc8b73) (w 0x8d22dec1b50011 0x129c23545bf8b46 0x129e251847488d7 0x170620484050a5d))) (q (q (w 0x12ac12382b5069d 0xfa41f583d306fa 0x102c207852e8b87 0x171e236842a8b8b) (w 0x46408445c98532 0x173611381088b97 0x22a228c56908a1 0x7360e682e701b6)) (q (w 0x111c20e842b01d1 0x15a60e481e4888f 0xc820e6c0750399 0x15ac25245cf84f2) (w 0xd8a252c403046a 0x118c074456b86ea 0x111e223816288c7 0x13b628d80b509d9)))) (q (q (q (w 0x121a2e8c42f01d1 0x5d411b45d3883a 0x123e24c848e8bab 0x16de19185b7064d) (w 0x592211c4230915 0x53c0a4445188a2 0x1274208448b841a 0x175e08080010862)) (q (w 0x14aa246c4a30919 0x8d22ecc55903e6 0x78a2edc1610882 0x20f1c10b0332) (w 0xed2208c4130822 0x7cc26f4413878a 0x41411545dd83e2 0x108422c45df8206))) (q (q (w 0x11660f982368843 0x1076243841d08c1 0xf5a243c0c90645 0x8022f0c3ff039e) (w 0xf1429f45e38342 0x106619684188bcb 0xd3a2f3c35106aa 0x5d426345e98562)) (q (w 0x55c0bb85018a02 0x140627d85008bd7 0x91a2f6c1f50a5d 0xbe4179824d05fa) (w 0xbcc12f82588bdf 0x93417b45f185f2 0xc9a2fac3010be7 0x126423f45f7859e)))))) (q (q (q (q (q (w 0x12660e181e688ff 0x91a2fcc32f048d 0xa0c13e45fb85c2 0xb8c13582468bfb) (w 0x180618082468bff 0xc4c123460385fa 0x181e16e82468c0b 0xe5a304c32d0bf1)) (q (w 0x182e1ff839782aa 0xfaa306c29b05e1 0x4c41f5460f86e6 0x34e15680d28c23) (w 0x181e15682a90c0d 0xd5414fc29f05e1 0x18560e481bc8c27 0x175a30bc3a106b5))) (q (q (w 0xf6a0cdc19b033e 0x18661fe819f839e 0xd4230dc6170779 0x91a30ec2f305ba) (w 0xd641de461f8576 0xd54144835086b3 0x188e00980088c43 0x402312c1b70419)) (q (w 0x54411d423f847e 0x18a61cc835a8c4f 0x18ae1a9826306a1 0x13f2316c2e307fd) (w 0x14041cd84bf02ea 0x18be16782f289fb 0xeea2bec3090af9 0xb34191863185ca)))) (q (q (q (w 0x13e402484b88c67 0xa24148806889f3 0xc9c14283228513 0x18d60db83c08523) (w 0xd4a31bc4a3084d 0xf8a31cc0fd056e 0xf8e1e284030ae6 0x9f22b9c30305e5)) (q (w 0x18ee19183210076 0x18f60ed85a701d1 0xf5a31fc4090465 0xb021ebc1cb076e) (w 0x90c1a7835101e6 0x18dc23a4641848a 0x1816186860488eb 0x39230fc2b50c3d))) (q (q (w 0x6dc1de4637816a 0x169e2d381da8c87 0x100a322c18f0475 0x128c25446478952) (w 0xfc4250c4030942 0x128e21084b087e3 0x1152254c403040a 0x76c258845588ce)) (q (w 0x6417944678806 0x11540ef401985e2 0x6412c82f08c93 0x193618183e88c97) (w 0x48a327c303069d 0x7940f38651802e 0x79c08286508ca7 0xa2c1a7465183ca))))) (q (q (q (q (w 0x65411d4655851e 0x196603e81e68caf 0xef232dc37b07d5 0xf9232ec3cf0362) (w 0xb7c1f2465f86f2 0x198e1e583fe8cc3 0xf6a332c12d0709 0x199e1dd83c10396)) (q (w 0xfa2334c3030c95 0x11f423b43118622 0x11f6251840288ef 0x802251c2fd0c95) (w 0xce41ff447d88fa 0x19b612982f08cd7 0x39a337c04b01cd 0x3a2e4c04b0b92))) (q (q (w 0x8bc280400f8256 0x140617286188257 0x15b21efc40b07bd 0x8bc27e456d868a) (w 0x186619d864089fb 0x12922e4c3470b91 0x105c00046418812 0x620a8000882f)) (q (w 0x40220ac4310201 0x10d408044318866 0x10ce25884028203 0x10e2201c4ad0805) (w 0x127421d4435893a 0x624980008873 0x11c2218c4930861 0x11ec20b443b88f6)))) (q (q (q (w 0xf5e16f83d6882f 0x122a238c1fb0465 0x116a23dc0070102 0x105c22744938ae2) (w 0x127616e8630889f 0x12b61de82df0781 0x19aa258c5c701cd 0xf3432f45c7872e)) (q (w 0x197e07983528c63 0x8da335c33f056e 0x62c08446718926 0x19d616183be8ce7) (w 0x12c15384b1052d 0xd660cc8358852f 0x274258c09f0011 0x4a40f2467785f2))) (q (q (w 0x19ee14183208cf3 0x19f6197864f059e 0x19fe257841f01c9 0x8ca340c49f07e9) (w 0x23417b46838926 0x1a1e0cc857a8d0b 0x8ec344c1910211 0x884084468b841e)) (q (w 0x1a3e0c781510d1b 0x8fe1c6838b047d 0x65e11d8151032d 0xe2e31d83af0cc1) (w 0xbca1c6c3d30c15 0x10741d6460b8586 0xcac18c441d846e 0x20c32c4661816e))))))) (q (q (q (q (q (q (w 0x1a4612482f88cb3 0x422349c28b0bc1 0xb84316469582a2 0x64c0c681088c5b) (w 0x18b631685e0831b 0xbdc178807d05ad 0xe3e241838e8d2f 0x120e1e882c90775)) (q (w 0x9f234cc09b05ed 0x6c4084427d850e 0x1a760c781088d37 0x8740a4469f8446) (w 0x19441ed46a1841a 0x95e12b82f68ca3 0x1a8e10681c90381 0xd4a352c45b046d))) (q (q (w 0x20c23d46a78c3e 0x7e40bd823088f7 0xfd41e483c7047e 0x73405846a987ee) (w 0xbf41a841cd815e 0x97434b46ab8d4e 0x93c34b46ad8486 0xb0c1da46af8486)) (q (w 0x6dc0f246b18332 0x2c403a808a8d67 0x8740844075815e 0x4f621e813c8117) (w 0x8ea21ec09f04ad 0xde41f5468f8d1e 0x1ade1be83ea8d6b 0xf6235cc3d907d1)))) (q (q (q (w 0xa1432746bb839e 0x4141ec46bd8506 0xf3c1f446bf870a 0x1b0e04780e48d83) (w 0xa1e14782870641 0xe12362c08d05f1 0xf4c1f446c78262 0x16402b80088d93)) (q (w 0xe361c682468d97 0xfd21f6c3c307d9 0x62434f46cd878a 0x89c2c9469f8476) (w 0x1b4614285fa8d9f 0xbca369c60b0631 0xeea36ac2d3013a 0x1b6616486d7879a))) (q (q (w 0xb5a000c0010279 0xe4c2f0413d85b6 0xa2c12346db848a 0x1b7e1bd83e68dbb) (w 0x12aa370c3750759 0xc4e1aa83530626 0x1a2231ec08f0c79 0x1084101418b8316)) (q (w 0x1b8e15486048d13 0xf9c372c2e307b1 0xf241e3823e8dcf 0xf1e05c8318847f) (w 0xbda1e4c25505ed 0x7ec28846e9860a 0x1bb60fb82328dd7 0x1bbe0b881730829))))) (q (q (q (q (w 0x1bc619f833b048d 0x4060b881730201 0xeea379c1c90419 0x17e237ac2e305b6) (w 0x20419045f985c2 0xacc1a946f7864a 0x1bee112868c8df3 0x6ce0d983cf0779)) (q (w 0x39a37ec2110b65 0xa8a37fc0b7068a 0x58a02cc25500b2 0x1afc1f447018216) (w 0x112c38046bf87d6 0x1c0e0f0820c8e03 0xf02382c07b0011 0x72c1e04707859e))) (q (q (w 0xf02384c2cf0776 0x1c2e1678709037a 0x702386c1450d45 0x91a387c20d041e) (w 0x41424c4711849e 0x175a24cc1e90246 0x12ea087c115021e 0x12341da411582f2)) (q (w 0x57e220815e8e27 0xbda220c5f3048d 0x1aea2f9c26904c2 0xcec069471587fa) (w 0x42238bc35106aa 0x1b8c1a9471982aa 0x9fe142827e8dc7 0x12fa142c3cb0c85)))) (q (q (q (w 0xeb238dc0530092 0x14c2e8471d854e 0x118e0bb84628e3f 0x1c8628b80b509d1) (w 0x1c8e28f80b509e1 0x1492392c40f0abd 0x14c292472782ee 0x1cae10881088e53)) (q (w 0x1cb618e82dd05ad 0x91a0a0c14109fd 0x179429d42cb8596 0x17961e285568a77) (w 0x1cbe1a886210685 0x10a37ac6f50ccd 0x196032806b051a 0x1cc60bf81810b65))) (q (q (w 0xd0a33ac3c30ce9 0x91a399c2410486 0x199239ac2b7057a 0x1cde1f383e904d2) (w 0xb8c121866507d5 0x332171c73707b2 0xe641c347398076 0x187c1a743878762)) (q (w 0x1a5c00282588e77 0x60411d473d85ae 0x1d0604181c28e7f 0xb023a1c1cb076e) (w 0x79a3a2c243048a 0x1d1e1f482f30e86 0x1d2617882610c95 0x7a40f2807b0385)))))) (q (q (q (q (q (w 0x90418485908e97 0xac415f871a8e9b 0xbc413083ea8e9f 0x15d62ba83de8ea3) (w 0x1a723a9c0b509c5 0xbf406941898312 0x180c1aa469d86a6 0x17e618085f88eab)) (q (w 0x1cb238ac2e50e29 0x3dc322472d8102 0x1d6620482348eaf 0x1982366c4050d99) (w 0xd1c3374661868a 0x1ab613186ac8cdf 0x1bb22bfc3450afd 0xc1c3a846ed880a))) (q (q (w 0x15d620585748ea3 0xa5a1f1c40507c5 0xc0314297868e 0x1c386406180c2) (w 0x12b41ed83bc80c7 0x1d6e30283e88e1b 0x1d760e180050245 0x7a23afc25905ed)) (q (w 0x48439b47618026 0xb74160834e8243 0xef23b1c243048a 0x72c0f3476586de) (w 0xdd42ac476787ce 0x16641fa47698a96 0x1dae136802c8b33 0xd6a3b6c09b03cd)))) (q (q (q (w 0x180a3b7c70d023a 0x6b40844771867e 0x1dd616f83d88ee7 0xeea3bbc2e50d7d) (w 0xb3c00c4779859e 0x83410d87728ef7 0x1acc00b81e68efb 0x1dcc0f3477f836e)) (q (w 0x17ea00bc0170236 0x46e17982f904be 0x1d8212fc3730e39 0x98c1f54015802a) (w 0x6b41ec45fb84ca 0x47408443d9836e 0x22e10c808a8ec3 0x1dca3c0c09d03cd))) (q (q (w 0x1e0e0f381e9023a 0x1b32211c4230d99 0xfd2250c4050942 0x127c33ac3190cea) (w 0x1b36257857108ee 0xdfc373c6e707d5 0x1a062b886808f0b 0x7323c3c37b0dcd)) (q (w 0x3ec11d8351025e 0x1e2607d823a839b 0x8c23c5c1a103b5 0x2d427542318b46) (w 0x1e3e073857f0f1b 0x115c10080b509dd 0x1e4e3c784270f23 0xfec1e9861f0761))))) (q (q (q (q (w 0x1b3c0c8837f07ce 0xf4e1e583e68323 0x13921fdc0c10f19 0x15e42bf478d816e) (w 0x124262479582c2 0x1e5602487948f2f 0x1e6628881130aa1 0xb3c148811b0645)) (q (w 0x984134859c8f37 0x974131859c8f3b 0x2413c874884c7 0x16741df836500f6) (w 0x1b44172849d0ef6 0x1e6c2fb879d048e 0x17de16783230522 0xd62368c0b50d85))) (q (q (w 0xf840ec83610786 0xd6624b841b08fe 0x8ca1b0c1770469 0x264004477b83e2) (w 0x1e7e02984468f3b 0x14b223ac4750cc1 0x157227dc5eb09f6 0xc222f5c40f081a)) (q (w 0x7cc33847a1867e 0x1e8e30b81488ce3 0x1e96060804901cd 0xf9a05ec0bd0821) (w 0xc5c1f4441186f2 0xe3e218838e8f4f 0xd52218c6890865 0xcec39a46898566)))) (q (q (q (w 0x77a3d4c35506a2 0x129c33a47ab8216 0x3d42c246758b56 0x165c07545858666) (w 0x1cd41aa47ad8406 0x1ec61bd835a8f5f 0xd5a3d9c0d3069d 0x52c2c447b58e6a)) (q (w 0xd4c18787348f6f 0x10842f147b986a2 0x1eee217866e8bc7 0x181205dc0bb0179) (w 0x4340cd40bd865e 0x4ee09c813b0222 0xd4c1aa833f0c09 0x14402784168337))) (q (q (w 0x197e15f865e8f7b 0x3aa37cc0fd0df1 0x12ac1a8442f885e 0x1f062bc81608f7f) (w 0xb8a3e1c1b10ca5 0x8020e5c7370396 0x9a436347378d0e 0x1902363c5b107a6)) (q (w 0x14c2bf47c582ee 0x1f1e08c874a8aff 0x7a23e4c60506a1 0xaf425547cb811a) (w 0x1ee607c87b88f9b 0xde61bc81870ca5 0x13ce27983c509ed 0x155a0d5c44f0355)))))))) (q (q (q (q (q (q (q (w 0x5d422c444f8e1a 0x1f3e232823488b3 0x32400447d182ea 0x1f560f9850c8fa7) (w 0x1f5e106814f0459 0x15e6074857902c9 0x4023ecc1b70aad 0x19d421347db882e)) (q (w 0x6ae03881aa8fbb 0x13fa340c3c30d01 0x14c29b458d8b1a 0x91c1c083ea8fbf) (w 0x105c21f813e8fc3 0x10fe02484b4882f 0x13fa015c26d0055 0xb941ec426d8b5e))) (q (q (w 0x1f9638a83e88fc7 0x133e2ee86eb099d 0x17762ee85ed09a5 0x12922f6c05301d1) (w 0x44c2d446eb82ee 0x13240f984b88b53 0x9f601e827c8fcf 0x17523f4c2af01cd)) (q (w 0x2dc2a244938926 0x1c040f445d589e2 0x1fae15786fe8e03 0x1c023f6c0c10cfd) (w 0x1c062e88433011a 0x4223f7c19908f9 0x2e427447c38f86 0x4743a547f18a66)))) (q (q (q (w 0x1e963d284c48fe7 0x1aca3fac1990ed9 0x107c37f47f7823a 0x1fee05b84ee8ff3) (w 0x33a3fec7730ca5 0x1f4a3ffc003000a 0xdfc1f547d38196 0x200e0d8876c9003)) (q (w 0x1baa228c45103bd 0xf641f446eb881e 0x201e0d0847c900b 0x1552010c0210151) (w 0x7cc29e40a982ee 0x1b243f048098a12 0x202e2bf85368fc3 0x14723f5c7eb08f1))) (q (q (w 0x5e426247a58f4a 0x1a2a407c555101b 0x14c28b468b8422 0x204e38d85d09023) (w 0x12fa08ac1150a3d 0x19ba25fc53902f2 0x1d4c2824815816a 0x12ec05a84b48ea7)) (q (w 0x20663918179102f 0xabc3d2c7a50a85 0x12bc20f87a49037 0x8ea40fc4ff103b) (w 0xf4c3a548218d2a 0x19fa411c11d06f6 0x12425d48258e42 0x63c078823a904f))))) (q (q (q (q (w 0x4c435986e681e3 0x13a2414c1050252 0x15a43a5482b816e 0x209638f8824905b) (w 0x7a417c801b0be1 0x39402987208037 0x1dbc0f242f981d2 0x6dc0f3476f820a)) (q (w 0x1d9e3b386e6905f 0x6a3f9c1050fe5 0x8443fe48318cb2 0x90c13486b88ffb) (w 0x194c0d686e7070a 0x20ce08287848d73 0xeea129c25305ed 0x20d61e585b105d6))) (q (q (w 0x17422dcc5b90649 0x2dc28c4837808e 0x1fcc37d483989ca 0x20f6171874a9077) (w 0x1d2a41fc1c90ca5 0x1f0a3aec6530eba 0x7243ae47c382ae 0x7a22efc5df0ca6)) (q (w 0x1d8604d88030ec2 0x200e31b856d09d5 0x422420c11d0df9 0x20a610782111052) (w 0x1daa2c1c58302c1 0x55c27d476b8266 0x1e1e082878689f7 0xde23cfc3470f3d)))) (q (q (q (w 0x644419437986fe 0x1d8e16d87629067 0x1eea38fc3470e3d 0x103c35447bb868e) (w 0x171e1e885c68d53 0x208a22cc40d08b1 0x10343384823820a 0x210e32281088ce3)) (q (w 0x1d060f387410035 0x211610a839b0446 0x211e23e80b909dd 0xc8c19081b90e71) (w 0x73c41e48498782 0x12437f475b8eb6 0x132c2a484f7107b 0x213618786a69097))) (q (q (w 0xde41f3484f86a2 0x15a21bcc1c9039e 0x21460d881cf0eca 0xd4a423c8470a85) (w 0x60427f48538662 0x21561d084fe8303 0x8ea42bc39d09fd 0x216e27f8859830e)) (q (w 0x194a42ec20f0e19 0x217e0db839d0ede 0x3f4430c7970e01 0x21960b784ff10c7) (w 0x83c0b7884310c1 0x210e27f88650422 0x218643180fd101d 0x210e27f88430476)))))) (q (q (q (q (q (w 0x21760db835b10b9 0x21962a681790985 0x79c0f481ad0b95 0x20dc0b648678422) (w 0x7940f48207011a 0x844398820f0b96 0x92434248379086 0x8ec43084fe8d0b)) (q (w 0x1d2c094875c9087 0x1d74082883e8ebb 0x1a441b1483f9086 0x70c08581e10106) (w 0x13ba348c1c90e96 0x14740848637044a 0x18dc11084ee90c3 0x23408c851d10c2))) (q (q (w 0xdd434881e703ca 0x11a423f8433055e 0x20fc2ac854b0aaa 0xcfc1154691906e) (w 0xd541a981510c06 0x5bc1d682a510c6 0x3f44068862907f 0x20fc08287c2901b)) (q (w 0xdd4406823b02a2 0x15b23e1c571090a 0x2d439b480d811a 0x10cc21082af0c6e) (w 0x79c40685428e6f 0xd6c2d781b10e12 0x3d427741b18a3a 0x14740d8823b0e6e)))) (q (q (q (w 0x10cc15787c309fe 0x15542a58691106e 0xb041aa41b18ab2 0x1cde08287c68b5f) (w 0x204c046884103d1 0x13fc0d8839f01fa 0x1c023e1c1b10742 0x1c6c21987e91032)) (q (w 0x13fc0d8839f01fa 0x2d43dd47018f86 0x1f1e2cb82008f87 0x1c060d883a10e01) (w 0x1dbe0db876f0df9 0x8023f4c2cf0641 0x18842d7480d816a 0x1e0c1b8824f05da))) (q (q (w 0x5440cb811d0262 0x83c11d81890476 0x1c040d8835d073e 0x112c3ef81628313) (w 0x42c27f839f0866 0x8ec0b78189105a 0x18720c4c7010362 0xade15b87350c06)) (q (w 0x8ec0a888510455 0x1c040d881890ede 0x84c0c4c1b10742 0x16be07a818886bb) (w 0x6241ae883b0361 0xbbc30c86668c3b 0x14721b8c37105da 0x3ac21384570402))))) (q (q (q (q (w 0xcfc02080dd0166 0xbc417e86030112 0x6641b8836d0772 0xe7c004871b011a) (w 0x1d840f481b9013e 0x88408e81e50262 0x13fc11d8197044a 0x129c18c85428083)) (q (w 0x1a3c02081b08113 0x6241ae85af0c3a 0x6a020c1b10742 0x174404681e70d62) (w 0x376323848d0e36 0x372075c39b0081 0x13fc0758557078a 0x23438f40dd8ab6))) (q (q (w 0x37607e80dc81d7 0x4762ef80410d16 0x474020858f0df5 0x1041cc855901ba) (w 0x139441e84ba81bb 0x3f440e411d8a32 0x6c624e86668313 0x624112c2cf1092)) (q (w 0x10442f84ff06b6 0x20721aec0f501ba 0xd7411284ff0cae 0x374020885f06b6) (w 0x1041ae858f0df6 0x150a06ec0410732 0xe7406e435d8ff6 0x37610a80418082)))) (q (q (q (w 0x37402082230eb9 0xcc442443719086 0x123633c86528773 0x207c1dcc2cf0771) (w 0x374114835b01fa 0xd4a2d7c04106e2 0x10dc06983010956 0xdc41ad83a50906)) (q (w 0x4221b8c0410b5e 0x16be11384378e7e 0x10de1138223086d 0x7a4124810b0ad5) (w 0x66442345df85ee 0x14742ba83c3077a 0x1a441dc854b0ab2 0x3d4020835b01ba))) (q (q (w 0x19e606e851c8c3b 0xb5c2b5808303d5 0xbcc17b87630492 0x17820f5c803011a) (w 0xa943a283a90712 0xe8c0f58331069e 0x100c20f847f0ba6 0xdd433c84af08d2)) (q (w 0x187417d80fd01ea 0x14d20f5c04106e2 0x13b426187bb0746 0xe240f585588713) (w 0x3f407a837101ba 0x200c04685de83d7 0x12bc234841f08fe 0x152c2ac82fb0a3a))))))) (q (q (q (q (q (q (w 0x3d430e81eb0772 0x10dc020835b01ba 0x7ae2aa804106e2 0x3d427f839b05f1) (w 0x2114257808d083e 0xbe41dc818885f3 0x7ac020835b01ea 0x1042ca80dd09fe)) (q (w 0x6260f5839d03d6 0x14dc27787c30989 0x3d40c4839f0a3a 0x19da06ec0dd01fa) (w 0xc8c190836d0076 0x7ae16783310772 0xddc08b84350901 0xeac0b1800d0722))) (q (q (w 0x172409c82710e3a 0x1e5414b85d30b3e 0x3042158179054e 0x15542ac8537098a) (w 0x360f585430f4a 0x85411187f30b99 0x3208bc0410312 0x14741af83ef03a2)) (q (w 0xe7c10a84ff0e36 0x1a7c02081170312 0xe8402080dd0452 0x360c483990312) (w 0x16d2020c1b50f01 0x7ec26d40dd813a 0x186c0e7870c822f 0x1aca0c4c1b70c2e)))) (q (q (q (w 0x86410e81090232 0x9c60da86a083d7 0xa5e10681370bb5 0x14ca0afc15f0469) (w 0xefa17cc5170fda 0x1fc3c0435f8592 0xdde2c0825886e3 0x6e60dc82d50781)) (q (w 0xb5c12182db0ebd 0x1c7c415867e85ab 0xb5616a85f08713 0x12621c8c76d09b5) (w 0x52c0d443a98cb2 0x1fc04083c08353 0xeae16f864c8103 0xa8a1a3c3470a6d))) (q (q (w 0x180c1548273002a 0xd1c04f825505ee 0x9561a28542802b 0xaa60048015802a) (w 0x199c1a2c751048d 0x10d6198832f065a 0x180c19883eb0ccd 0x17dc14883230c66)) (q (w 0xd141124437859e 0xc841dc832f065a 0x2421b803b018a 0xb3c00a81b90c6a) (w 0xd7a112c25506b6 0xf34326434587a2 0xee61d1849886bf 0xb2e2fa82cb0bdd))))) (q (q (q (q (w 0xc8416382eb0f65 0x10de306832087a3 0x1bda165c2730595 0x3742f882cb0bf2) (w 0x54154809d05a2 0x32c1dc40dd84aa 0x9e4154c3d1064a 0xb2e1988007002a)) (q (w 0xbac30182870c59 0xe5c2f042878662 0xe5e198863b058e 0xd3c1cb82450d25) (w 0x792143c331050e 0xf5419280cb0386 0xe34326866504ee 0xc0c32783eb04ca))) (q (q (w 0xb2c1988007050e 0x3fa0e1c22501ba 0x3c08480690446 0xea40f4811902d2) (w 0x3141988353002a 0xc9418280cb006e 0xe5414986550516 0xe5c2f0824104ee)) (q (w 0x70c2f882c70662 0x89406e82cb002a 0x193c1bb82f6801f 0xb2c0e1800f0606) (w 0x37411280150662 0x89400a82a8801f 0x31606e8279000e 0x9e1c1802704dd)))) (q (q (q (w 0x15642ad84230825 0x8ac10681990aae 0x15c01381050206 0xa8c161872d0072) (w 0x91c301824d05e2 0x374112801501a6 0x1d6a00ac09b0652 0xe04151805b0d72)) (q (w 0x34c12383eb049a 0x3c11280150606 0xcb419780dd04f2 0x91a007c0c50666) (w 0xcbc196800f0bea 0x9dc190400f818a 0x9540078346802b 0x9e2fd82c0801f))) (q (q (w 0xc92007c39b001d 0xd1a02dc2770196 0x3e1a3839f001e 0x34a00ac0150c75) (w 0x19ec31d40c5858e 0x5a6139860281bb 0x1e2c0e1c08f09b5 0x7d4047856e844b)) (q (w 0x10042a784d9078a 0xabc0e180e084e7 0x9cc1e283df0936 0x3c2aa850d0aae) (w 0x1682139c047073e 0x384264842b02f2 0x243cc808f00b2 0x3c288855d09be)))))) (q (q (q (q (q (w 0x164139855a80b3 0xe8c023803709fe 0xc9417480b30546 0xbec0b486f70642) (w 0xe6c327839f060a 0x35c0664059868e 0x85407f40cd83fa 0x33428e86cb018e)) (q (w 0xc9417482a3006e 0xd4c0b486f70642 0xd3c1a3830500b2 0x16414e832080b3) (w 0xd1c02c80c5068e 0x5a41a7405984aa 0x1641678321068e 0x3740b48436818b))) (q (q (w 0x1641678321018a 0x3f438d405984aa 0x3ec3ea852a818b 0xc6c15180130142) (w 0x9342fa82f105a2 0x3c3018355048e 0xd1c02c832d065e 0x140c3cc85be818f)) (q (w 0xfa2066c00f0802 0x13f406680d78d76 0x28407c80fb0a56 0xe8c15180470026) (w 0xbc4168831b073e 0x3c123824d0bea 0xd541a382950662 0x164197832d0c02)))) (q (q (q (w 0x162063c0c7019b 0x179429140dd8bf2 0xf8407084f3016a 0x7042128497041a) (w 0x8dc082845b08be 0x13f41ee83730706 0x17429580cd04de 0x28407c80fb0146)) (q (w 0xe8c15180470026 0x234168831b063a 0x91c12685f505e2 0x3c200839b073e) (w 0xccc196832f0662 0x3741aa80c7052a 0x10d2007c059068e 0x93c1ad8059059e))) (q (q (w 0xcbc12386030b3a 0x3e0078059065a 0x3c02c8419068d 0x16618d82a2801f) (w 0xfa2007c00f04a9 0x16c4399405d8eee 0x54c02140a381de 0x1672033c06700d6)) (q (w 0xb24334406b8e22 0xbc2063c3030c62 0x4ec0ee40cd84ba 0x3862ee850681bb) (w 0x54e20584050abd 0x150a044c00f0111 0x8d422d84251016 0x101c2ae42378812))))) (q (q (q (q (w 0x12c2604255880a 0xbe400787ed0ba2 0x30418c426f801e 0x12c2654273801e) (w 0x234305808884ef 0xa1e16182728113 0xa4e00787ef0d99 0x1e4c2bf81990fb9)) (q (w 0x102406082a980a6 0xca429b8857001e 0xa4a165c5430a56 0xba60608559080a) (w 0xbe618c881b08f1 0xe6407e864b0586 0x30417480c70e5e 0x13fc194873303fa))) (q (q (w 0x150c00782cb073a 0x5d411b42cb8ab6 0x3cc2ad852b098a 0xe741aa84ff01ea) (w 0x159a11bc33b0c3e 0xc6e007877b011e 0x190211bc2370595 0x30414942cb801e)) (q (w 0x12240b2431d8652 0x1aa21a3c00f0226 0x15542ac86f104b6 0x16ac05c84ef0a56) (w 0x10cc323829308ca 0x8dc00782550652 0x2e414943778a86 0x97414382f08173)))) (q (q (q (w 0x3d41aa87350582 0x2e4277833b067e 0x9541948647094e 0x150c0078377046e) (w 0xa1e16981bc8173 0xb0c1e1859904e5 0xca4399866907d2 0x101c204852c84e7)) (q (w 0xc7611b831d0527 0x14da19dc00f0ae1 0xca41d084ff0552 0xd52154c00f0182) (w 0xdde07a86f10bf6 0xaa605c831d0552 0xd961f283650775 0x2e418e837704e5))) (q (q (w 0x23c27140b98552 0xaa6308823a84e7 0x155218ec38507d5 0x8dc05c8377880e) (w 0x8de1b282f08173 0x150a172c2dd05ca 0x158205cc55b0172 0x10142ac415382a6)) (q (w 0xc0c17485428707 0x2e62ad80b90652 0x129c00783c709dd 0x200a174c00f0c8e) (w 0x129c369438d811a 0x1fc41378647011a 0xe5600781fd0a66 0xba4161838d05e5))))))))) (q (q (q (q (q (q (q (q (w 0xe3600784af083e 0x151c26b84710a4d 0x3c2198465071a 0xea615e8354872f) (w 0x107c26083fb0cdd 0xe5400784af071a 0xaf407c8354871b 0xca41cb838d072b)) (q (w 0xe3605c83410956 0xe5e295840d0ab1 0xee62e285eb0a59 0xe32128c2510af9) (w 0x114c072438d872e 0x25405543c7801e 0x16c41c64085810a 0x12ac05c40ab8172))) (q (q (w 0x7f406082f8871b 0x165c10242f9801e 0x3f417c8542840b 0xeec161838d0b22) (w 0xe7427f839906b6 0x6f217cc0ab0652 0xf4617983bf012a 0xf562ac840b0aa9)) (q (w 0xd6c30d82870775 0x1ec05042878742 0xbcc00c83bf07a2 0xfec029842e877f) (w 0xf5400782e90a66 0xd6c12782f7011a 0xb0c16981bd077a 0x7f414384ff077e)))) (q (q (q (w 0xf5400641bd8446 0xca417c838d037a 0x2ae00780ab0172 0x140405583410171) (w 0x6f607e83a88157 0xa1e2a8840b0a99 0x2aa174c08f078d 0x12aa055c0b90b62)) (q (w 0x2e405582f98602 0x42436f835a8157 0xe3600784a48173 0x131429584590a19) (w 0x13321d4c4ff0ab2 0x2dc1c4827384e6 0x13fc32384a70632 0x103429843bf801e))) (q (q (w 0x19421e3c5c10ac2 0xefc1e8c643036e 0x192c1ad82c3073a 0x14741e383290732) (w 0xea21dfc0ab0e66 0xf44007843308ca 0x14741cc835b073a 0x2ac39783bf01f2)) (q (w 0xe6432543a9878e 0x1ccc1d482dd077f 0x14ac26782328753 0xe741e8843308ca) (w 0xc1428e839906b6 0xf1c05583a905c2 0x133c34142e1801e 0xea61e3852b001e))))) (q (q (q (q (w 0x7ec31f867508b9 0x3c2ae84dd0baa 0x2cc029829687bb 0x8d422e86750a6e) (w 0x14ac00783dd02ee 0xea40db855b078e 0x2ac28e83a109fe 0xc6214bc2e10652)) (q (w 0x3c32384a70ff6 0x6260c483d085c3 0xd6c33382c305c1 0xa5e19483c7052e) (w 0x3c32380890cfd 0xc141e383290ff6 0xdb43254089852e 0xb7424e82fd05e2))) (q (q (w 0x128a044c7330112 0xa9c20e429785ba 0x226044854285c3 0x13ba18cc0ab0a39) (w 0x191c25383a98cc2 0x1fac33043d1801e 0x1c6c1e8840509ea 0x156a1eec0fd0ab6)) (q (w 0x23c22343df87a2 0x101426f85110f32 0x1c6c00783df0ab6 0xc1411d816f032a) (w 0x199c16183dd0e5e 0x18a427f885d052e 0xc64399839d0732 0xdb40d840898112)))) (q (q (q (w 0x65616e82fd05e2 0xe220a9c25502a5 0xdb436281b1801e 0x156c1e882c30cce) (w 0xe8427f819502a6 0x95616183de832b 0x6541ad82970cce 0x150c399808902a6)) (q (w 0x144405b86c28113 0x65600784df09ea 0x135a12ac2550cd1 0x130431f80f903e2) (w 0x12942b8817508b6 0x9542a485270a16 0x13fc18180c70e5e 0xec212ac00f073a))) (q (q (w 0xdc0c682890ed6 0x20bc04f80ff019e 0x9540db876d0fae 0x14740d98343051e) (w 0xe641ad866905a6 0xc0c063872f0c3e 0x3fe39980890156 0x63629584090ab5)) (q (w 0x11d408e40ff81fe 0x47628c852309ca 0x9561f5837f0ff9 0x3a217ec66109d1) (w 0x11e415786ff04e6 0xdb6007855b0752 0x5bc1d8837f0e55 0x135c089808f088e)))))) (q (q (q (q (q (w 0x9541b685410a16 0x13fc38d811d0366 0x3fc1ce80fd01f6 0xa3c334835b0586) (w 0x187c1a1872f0732 0xc0c39980ab018e 0xf92063c00f0112 0xf0c262855504be)) (q (w 0x11842d585d307ea 0x13ec295823508ba 0x3fe2ad85370526 0x18fc26e81f10a1d) (w 0xf0c11b411d86c2 0x16ac1d483f50586 0x47422d845d08e6 0x4762ad82930a56))) (q (q (w 0x42401b81510511 0x10f43eb802d019e 0x196c36081b70daa 0x147407f80f9023a) (w 0x2ac19483a109fe 0xb941a180c70e66 0xb62a180890606 0xc0c11681030639)) (q (w 0xb418183e9079e 0xb606380890e66 0x129c17882c30751 0x39c2e484270492) (w 0x155426282a7016e 0x14dc277800f0e36 0xe8427f85430ab6 0xf42067c0fd0606)))) (q (q (q (w 0xb0c2a1855b06ee 0x1cbc01680cf0cd2 0xc0c39980c706be 0x44c25c402d8112) (w 0x26412b40898986 0x33e0078488818f 0x14ac26784930989 0x3cc00783c709fe)) (q (w 0x1bc43b8859101de 0xe7428e802d0312 0x2ac1cc835b093a 0x1bc406c859081ff) (w 0x3fe01680ff0606 0xb407f82130631 0x476280864281ff 0xfd42ac823f0aa9))) (q (q (w 0x16ac12d812507ee 0x191c2ad86f10212 0x54c19482170436 0xb407f851d001e) (w 0x1a041f241898156 0xca406c819b04ca 0x156c00783030de2 0x14c206cc02d0312)) (q (w 0x3fc06c82930e4a 0x2ac016851d0426 0x2ae0f98358805b 0x131206cc40d0635) (w 0x116207fc45f08b2 0xba20c4c1750b46 0x44c27784db016e 0x5bc11842178a96))))) (q (q (q (q (w 0x6641de83f90762 0x106c05581d906e6 0x1c6c2a580ff0226 0xe7427f8217072a) (w 0x17b2055c1f306b6 0x130207fc00f08a6 0x23c26b83950312 0x1504029811301fe)) (q (w 0xe7427f81f30156 0x187c29b852b0ab2 0xe6417c84ab0672 0x2ae2868397005a) (w 0x14c00784630aa9 0x13fc1dc852b03e6 0x93c17b808d0742 0x14dc25582f90ab2))) (q (q (w 0x3fe286802d0156 0xe54262817d05c1 0x2dc1ba80d909b6 0x7cc277854b0aaa) (w 0x150c1dc85590a56 0x12ac17c85370156 0x2ae286802d01fe 0xb4055821f0631)) (q (w 0x2ae0168319042a 0x2de00780530531 0x2ac06cc3030b61 0xdbc35940ab805a) (w 0xc64055811d06b6 0x4763fb810881ff 0xa141ad8219043a 0xb405580ff0632)))) (q (q (q (w 0x192c14b873c805b 0x14ec29e40ab805a 0x39600780e481ff 0x39a074c00f01d1) (w 0x3c07140e7801e 0x626007829881c7 0x111a0ecc00f0ba1 0x3c1f14217801e)) (q (w 0x8de00786368463 0x10ca11fc00f08cd 0x3c2344255801e 0x96e007864684af) (w 0x100a12fc00f095d 0x3c2544265801e 0xa3e007867e850b 0x1b0a149c00f0ae9))) (q (q (w 0x3c1f84297801e 0xb86007878e8533 0x11f2172c00f0941 0x3c36842e9801e) (w 0xc6e00786708633 0x1f1218ec00f0f25 0x3c33a4359801e 0xdbe00787ac86db)) (q (w 0x10c21c4c00f0b51 0x3c31e43a9801e 0xf1e00786ea8773 0x160a1e7c00f100d) (w 0x3c2bc43d1801e 0xf7e007880287bb 0x321f1c00f1049 0x3c3f6400d801e))))))) (q (q (q (q (q (q (w 0xfde00785ec87e3 0x97a007c00f0d05 0x182405543f98ff2 0xd7c30f864e8157) (w 0x182401644018aae 0x155c20086b70736 0x1adc30444018606 0x9141c540bd817a)) (q (w 0xc0c1cd873b069e 0x18141f540bd817a 0x100e3f2834e8717 0x1026072856d0f19) (w 0x6441f482df01ad 0xecc18182f30606 0xb7c1f440d78802 0xbac03e841985ae))) (q (q (w 0x35c20083b3017a 0x1adc35a8258817b 0x2f4181801905e2 0xc0c35a40bd8736) (w 0x84441985b281af 0x156a200c4010766 0x12c074437786ee 0x108e02480e8883b)) (q (w 0x2152217c6850311 0x6bc3c0443186c2 0xf2604f83c8835f 0x514065870302d9) (w 0x10d62f983848867 0x3a221bc0b501cd 0x95221ec0490f82 0x32223c0e3055e)))) (q (q (q (w 0x4ec0b1445387d6 0x6f618a81bc88b3 0x159222ec5ab04b5 0x1e4106445f82f2) (w 0x47c2de4079836a 0x1552230c1e903ce 0x382231c52b081e 0xcf436d40e1899e)) (q (w 0x11a6181839688cf 0xe5a238c5910f7d 0x63423484630b86 0xe5e19d86a4831b) (w 0x80a231c04901cd 0x102428c42038b2e 0x174c13243df87be 0x11ce404852488d3))) (q (q (w 0xdb223ac4070a7d 0x107c073436d8656 0x96a23cc05304be 0x3f434f447d8e26) (w 0x1d34378884e8903 0x124e04181c08913 0x12ac18ac3150729 0x3bc24443958f72)) (q (w 0x104437286b48913 0xb6e16d863a8823 0x3d425c881509c5 0x18241a8449781fa) (w 0x126e40781628933 0x1286117818d0719 0x8ea14cc3c50531 0x66c0a94185830a))))) (q (q (q (q (w 0x632251c3530682 0x1ce419144a58c4e 0x180c1a744a98642 0x193c18180aa895f) (w 0x96e0c6825a899b 0x1452195c32b09dd 0x58a267c52103e6 0x139608580cf819e)) (q (w 0x147a279c3050d11 0x95227ec5450182 0x68414245018c92 0x140e414823a850b) (w 0x16da29dc5971019 0x32600380c908f6 0x18aa1f8c08f07e1 0x1241e8454181de))) (q (q (w 0xd0407783528a8b 0x157e02482168a9f 0x1541d18745069d 0x184150864e80ab) (w 0x1afc382805501fa 0xaa41c0821500ba 0x4c0db88330cb6 0xc0c0d6872b07d6)) (q (w 0x15604681d88027 0x4e009818d008e 0xe1412182691009 0x9a60d681b70dce) (w 0x1c7a150c8330ff9 0x27c2de4561831a 0x19ac07987c88acb 0x40c04545678de2)))) (q (q (q (w 0x15be0c681d88adb 0x64e0c881930f2e 0xa41c982b90761 0x4d413580a50bfe) (w 0x60c0c984fe8053 0xdfc40083e70052 0x2340d6856d0212 0xa62b2800303c2)) (q (w 0x14ca052c0c30ef9 0x17a431d85610362 0xe6c29b4135831a 0x13fc04681348307) (w 0xf6412280a50542 0xc0c1f487750fc6 0x1b9c1bf81090286 0x6dc0d680290822))) (q (q (w 0xa3a014c565073a 0x97a052c18d06ba 0x1c5402d4135831a 0x4c41f583e70c0a) (w 0x4c21981510212 0x16e2b281ad036e 0x1d220a1c2df05ad 0xfa41f581430742)) (q (w 0x6d40db805b0606 0x4c4134405b89fe 0x1b9c00983a102da 0xa40f081ad036e) (w 0x14b20a1c565028a 0xfdc29b4193846a 0xa86152864e8363 0x174c22d8193075a)))))) (q (q (q (q (q (w 0x2340d8842b084a 0x6c620f81348327 0x14e215cc08d0ac1 0xdcc0c982b90e4e) (w 0x9c32741938dce 0xae638a864c804f 0x64a09ec13d0831 0x16c15c81ad031a)) (q (w 0x9a0c9c1b70052 0x9140c9850301fa 0xae418183e907b2 0x1b22013c1b70052) (w 0x196c1d24193861a 0x55c013808b0606 0xa7a013c02900b6 0x193418184030eea))) (q (q (w 0x8540d681b7004e 0xc06585b880b7 0xfc14682a28117 0x9d6302827505da) (w 0xfa438a808b0149 0x82410f808d04ea 0x1594013805b040e 0x15ba045c1b7036a)) (q (w 0x23404580a5808e 0x181402e408b80b6 0xacc1a7405d8512 0x76202ec05d0606) (w 0xe04099805d0f2e 0x63404682690262 0x16c27f81ad0dce 0x22c0a18027036e)))) (q (q (q (w 0x9c1cf80130052 0x72a013c1e90027 0x4243c280270f06 0xa600981ad036e) (w 0x1d2a02dc20f0b95 0x85a02ec1290d8e 0x3f40c2408b8e36 0x6b610a85028287)) (q (w 0xeb2134c3a30a6d 0xc0c229427588d2 0x341cf8653025a 0x191441041e183c2) (w 0x20b40a8869a8513 0x3f40f286450476 0x13bc29d8236851b 0x664046851d053f))) (q (q (w 0xae60f081e501ea 0x11741fa83290dc5 0xf9c1e983c30ab6 0x65c154882d0262) (w 0x78414682b90476 0x1e5c24d4131801a 0x7843c8844283c3 0x78607e80f50a3a)) (q (w 0x78411d81290d29 0x1d1a0f0c1990216 0x782146c00d0606 0x79c0f484ff0392) (w 0x4a40cb41318262 0x72434a41e18476 0x14da15cc23b0c8a 0x14fa098c2690262))))) (q (q (q (q (w 0x9a629c84070902 0x3f411d839f0919 0x9a609882690286 0xae216fc48102a5) (w 0xfaa134c26901fa 0xbb609682b98606 0x12fc045435d83d2 0xdec1ad88348117)) (q (w 0xd74176874b07a6 0x3d4115435d820a 0x40c082811903c2 0x101c14f851e86f7) (w 0x66404680f50ab6 0x4c41bd81e903ca 0x14e2134c26906ba 0x34c251429f88ea))) (q (q (w 0xaa42cd830d053e 0x414098835d04d2 0x156c367813107aa 0x4c60988555080e) (w 0x4c2134c3830ab5 0x9a400641318736 0xc3605a8544853f 0x19ca098c1310a6d)) (q (w 0xd762c7823b06f2 0xde6147868705d1 0x219c009805b03c9 0x8540a9405b8422) (w 0x4c402d837b801a 0xdee1bd81308703 0x7921b5c36b0cc9 0xda43b34027804e)))) (q (q (q (w 0x9c00982150396 0xb8a009c13106f6 0x22c1cf820f042a 0x13fc00981e7011a) (w 0x42c0d680fd0702 0x4e098837b004e 0x4c10883030859 0x60c098837b004e)) (q (w 0x22e0a780788027 0x1f404587a30c69 0x1e6417800700f2 0xdb4299877f0fa5) (w 0x13a429f80e5084e 0x86c3eb80b3031a 0x4c083821d036e 0xe8c1cf86528117))) (q (q (w 0x6dc081808d0116 0x186c3b281228117 0x48e08281cf0ad2 0x7ac1d280d30545) (w 0xd141ad863505de 0x30c01d8037045a 0x48c0c1808b0026 0x1e4004882f036e)) (q (w 0x57c08586b2806f 0xec21e84bc8077 0xbbc15182ab09f6 0x18d4256808d031a) (w 0x5141ad84ff074a 0x4dc0048039007a 0x1e400980370c4a 0x4740db8183105e)))))))) (q (q (q (q (q (q (q (w 0x20bc04581b70246 0x7c03440378efe 0xcc4301873a803f 0xee08f84fe8073) (w 0x63201ec3cb0775 0xb7c0c64069817a 0x22e12285c680f3 0xd8205ec3370db5)) (q (w 0x173c00a40c3881e 0x4761208250802b 0x13ca003c00704e1 0xc5c051411f81f2) (w 0x48e20784308147 0x8d2098c40d001d 0xa620a7c22f031a 0x274418415f880a))) (q (q (w 0x6de07a8350813b 0x156a01cc2c70071 0x156400684050662 0x7ae10a829e83cf) (w 0x6740d2824b0bad 0x115c23682010312 0xf74213842b0272 0x14c1fb81151032)) (q (w 0x13fc152802f0f3e 0x1cdc1a780090216 0x234175809f105a 0x1fcc3a082870aae) (w 0x12a40928105001a 0xa540f381eb01ea 0x12a416780fd0026 0x4960f580f503ce)))) (q (q (q (w 0xdc419141898cb2 0x4960f381250312 0x102c27a80b50a41 0x102c26341898e46) (w 0x1b3c14f419d8992 0x6e436d4125824a 0xe20dcc4a90c76 0xe641ad81b9017a)) (q (w 0xa7c07a81eb024a 0xb3c009829503ce 0x4941cc835b0372 0x4c14a80f503d6) (w 0xb6a092c1e7053e 0x6e642986a7056a 0xffc0f083d703c9 0x42414585630e7e))) (q (q (w 0x6e403c82c10e8a 0x89c1a882230c56 0x34009829510a6 0x49609281e7053e) (w 0x78626584050991 0x7940cc831d0a39 0x8e41c383b1025a 0xb41a782150602)) (q (w 0xa5414f80f5024a 0x12ba096c5570026 0x4b41c98557005a 0xa7c0928013052a) (w 0x155c16483be825b 0xaec1a6834b0e76 0x15540098295025a 0x274258412d8816))))) (q (q (q (q (w 0x1840a3803f0e82 0x41410a80d10e6e 0x4c14a827b0732 0x89c2338045024a) (w 0x3f414f812d0766 0xa7c113859301ea 0x85a01fc40b0aaa 0x11604684ff02f2)) (q (w 0xfe006803f0ab1 0x12dc006839d0339 0x3f401f80530096 0x195c03c403f8026) (w 0x164c0f04061807e 0x184009885b009a 0x215a03cc03f0b1e 0x1e411381e1009a))) (q (q (w 0x13fa03cc0610026 0x54c02682230b5e 0x4c0308079033a 0x189a026c00d007e) (w 0x5bc2724061807e 0x134115823b0ad2 0x1bf401f806110b6 0x164c134803f0b1e)) (q (w 0x1a3401f80610b1e 0xfe030803f0b1e 0x13627a840b09e1 0x18628f840b0a41) (w 0x3601f83d50019 0x13fa01fc10500ba 0x208c006405d8232 0xfe1118109007e)))) (q (q (q (w 0x11417b40798476 0x9c085830300b6 0x9841b54045801a 0x9c18183eb008a) (w 0x8542654045801a 0x116203804501fa 0x3411180d90e95 0x89c08482ed00b7)) (q (w 0x156c00680450446 0x73c1f44045880e 0x6b42cd809d8606 0x8ec252803f001a) (w 0x3402281ad007f 0x1c6c02e404581aa 0x4c14a80fd00b6 0x9da068c2270b26))) (q (q (w 0xfc06880d981fa 0x36201fc4070026 0x11401f81ad042a 0x3540068013080e) (w 0x101c278403f8aaa 0x424110804589ee 0x8ec252812900f2 0x1e601f800d035a)) (q (w 0x88c00682ed0211 0x101c01f80f509ee 0x3d427b822700f2 0x3462038079007e) (w 0x1e406880f509e1 0x9c02d4079807e 0xaa202dc00d00f2 0x11407a80798606)))))) (q (q (q (q (q (w 0x346006803f00b6 0x88406884a50211 0xfc02d804501ea 0x13fc0298012807f) (w 0x4240e785690242 0x33c006823b02a2 0x42c0e7812109fe 0x5bc0a881090ad2)) (q (w 0x1e401f800d0476 0x1541464045801a 0x16e009804b00ab 0x16c25a80b506f1) (w 0xfc02280fd01ea 0x12c01f805480b7 0x3f4009805b0976 0xbb437e403f808a))) (q (q (w 0xfe006803f004e 0x3f432b4045873a 0xfc1ae800c80ab 0x1a4075801280b7) (w 0xfc0c384ff001a 0x33c27281e8819f 0x5bc0c384ff0e36 0x1a402a8013052a)) (q (w 0xa202ac03f001a 0x3401f81910422 0xec41be84cc8053 0x8ac0aa8013052a) (w 0x6440e480f50052 0x3401f805b00aa 0xd341d783ea8027 0xfc02d800d0026)))) (q (q (q (w 0x32009c03f0732 0x27408440298572 0x3401f802906fe 0x40c0228652801b) (w 0xfc0098399001a 0x4e1e68364801b 0xa626b808f0a15 0xfe26881fb0a41)) (q (w 0x145a022c08f07ed 0x147202ac5330182 0xb8202dc5430182 0x151a04ec3fb0406) (w 0x20e407340cf83ea 0x6ec1e040d185c2 0xfc426a40d585a6 0x7740e381aa81b3))) (q (q (w 0xf1c2aa40eb83be 0x49638c86628243 0x1572094c4cf0a09 0x4b6287852d03e6) (w 0x145a0a3c1f30c7d 0x366299850901b2 0x6120aac1210a55 0xe8c27f418581ee)) (q (w 0x960128074830f 0x1eda03ac12b0719 0x64610081ff006a 0x6ae0cd82bd0acd) (w 0xacc39a82bf0c31 0x6b633587550c06 0x41418480250955 0x9619e83390682))))) (q (q (q (q (w 0x14b429486e10a5d 0xfec41c4105831a 0x73e18b86b48377 0x63411980c30259) (w 0xb2417f82f28187 0x79e18a8608825b 0x7ae15982b109f5 0x12ca015c1330055)) (q (w 0x3429541338912 0x8861e3855c8437 0xd3a007c18d001d 0xe3410d422b84fe) (w 0x126211ac00d031a 0x1bd400c4241862a 0xbc414d863a8033 0xc84181864f0d7a))) (q (q (w 0x92e03d8614848b 0x1852066c0cd0c95 0xf2c01e83bd05a6 0x91c00982f084a3) (w 0x3cc0d640138c0a 0x9c6047843c835b 0x23c14b81f50b4d 0xd4431c860484ef)) (q (w 0x1d34304884e84f7 0x167c22c830c84ff 0x1692143c4370856 0x5341c7428b81f6) (w 0x3e117800e851b 0x4c214bc3410a81 0xb24066429983f6 0xa6e2f4834f0e76)))) (q (q (q (w 0xb2a131c2630c11 0x98c016429f82fa 0x12c217841c84c7 0xad638385568553) (w 0xae625c804b0a11 0x209a15dc00d0a19 0x10fc14781d9016a 0xe6c1ea42bd83b2)) (q (w 0x131415980fd0626 0xafe02980490a6e 0x2d40fa80dd04ed 0x2ec3e380e281bb) (w 0x4340ae8139082a 0x13fc286813b0222 0x155205dc18d001a 0xbe435540e380d2))) (q (q (w 0x6e4238410d88e2 0x372088c3310736 0xc6404784290836 0x3428680f509de) (w 0x213206ec10d031a 0x3ec3a684710956 0x10142ad80dd09b6 0x63428e80e30ab2)) (q (w 0x8540c640dd8aaa 0x1014200855881c7 0x155406e80e30ab6 0x7bc05d40dd831a) (w 0xa1c10b83b90177 0x131440782bf011e 0x3d407e84db09de 0x34286815701f6))))))) (q (q (q (q (q (q (w 0x101c2ad82150a3a 0x38e0c680dd074e 0x155c24d808b0e69 0x3428681a10276) (w 0xc4c0c682150a3a 0x156c1d383d501c6 0x76a045c0dd080e 0x167c04581df0176)) (q (w 0x3a4214842b0836 0x14340ab82bf011e 0x156c10a851d001a 0x136c0c680dd080e) (w 0xd4401281968117 0x38c0458317072a 0xe9c20383d50ab6 0x960ab818d01ba))) (q (q (w 0x22e2658407098d 0x3428984070a1d 0x101426f40bb831a 0x3760c680fb09c2) (w 0x1442071c2bb0319 0x76a086c513080a 0x584222841b0386 0xc340ce41398092)) (q (w 0x6ec10280d08277 0x5e41dc84dc81a3 0x141209cc1390092 0x6340068497042a) (w 0x1241dc810c832f 0x3f400681e101ba 0x4e4045410d831a 0x3f408680690176)))) (q (q (q (w 0x1532086c18d01f6 0xf9209cc553080e 0x15cc17b83b706ce 0x84412541b98606) (w 0xc0c32d81090372 0x54c0e4818d001a 0x6fc3c3872a8373 0x7240c6800d0372)) (q (w 0x12404541b982a6 0x1e2407e81c308a2 0x44c05d818d0476 0x9405d81b90272) (w 0x1ec401e408b8332 0x165c23140bb87a6 0x1840c4819d03fe 0x66401280fd0176))) (q (q (w 0x20c0e481bf0452 0x63400682150c2a 0x22c11381090476 0x182045c1c9031a) (w 0x63c05d804d0276 0x18540df80830212 0x9400682150452 0x5440c6816f0392)) (q (w 0x1e40c6404d8116 0x544026810902a6 0x7240c6808b0472 0xf72030c069009b) (w 0x23c0fa80490f32 0x43406e80e303c2 0x8ec0c6800d01fa 0xe640cc8025031a))))) (q (q (q (q (w 0x6340c58061009a 0xc8a030c04d0392 0x27428e40798662 0x8a403f8079004a) (w 0x3410a86150106 0x31203fc18d00c2 0x6341fe83530736 0xe641ad83bb0e9e)) (q (w 0x18540df808300fe 0x340268061042a 0x10da026c1c9031a 0x18602480b50406) (w 0x9a203fc3c10aad 0x14c04e408380d2 0x8540c180250a3a 0x22e041818d0452))) (q (q (w 0x107c26d8045032d 0x63407d81650892 0xdbc1cc84ec813b 0x2ec1cc851a8177) (w 0x38c08984db011e 0x44407d8053013a 0x63410a82290116 0x20e0418183004a)) (q (w 0xf4408a81a101a1 0x22e04180250376 0x3f418987cd04f5 0x16ec1e580b8813b) (w 0x2cc2c384d08173 0x1242a282710116 0x20c01284bb022a 0x155c0718229042a)))) (q (q (q (w 0x13411382230172 0x184262404d831a 0x8a4012804d09de 0x2740c64025831a) (w 0xddc04183d5004a 0xff41f440258106 0x18143f0404d8692 0x942d684fe80c3)) (q (w 0x20e0c68223044e 0x178a045c6cf0319 0xed419284910166 0x193c03082c30506) (w 0x22c11d804d048a 0x6841e1818d0106 0x1cf2030c3cb0aae 0xc0c32780cd0bf6))) (q (q (w 0xe8c1d083cb00c2 0x13fc041823b009a 0x19340c68193004a 0x1341ce83d4809b) (w 0x34286802509fe 0x63410a851d031a 0xdda026c269004b 0x960268069004a)) (q (w 0x136012838d0a59 0x1a24120802d0f71 0x9423c4061860a 0x20e012827480d3) (w 0x1c7a045c02507c5 0x9412f409d804a 0x2ee3b485548173 0x49c0d081ed0321)))))) (q (q (q (q (q (w 0x6840ae8500818b 0x155a068c025050a 0xef42ab40dd859e 0x4361d981c081c7) (w 0xf82088c3b305ad 0xb242ab4115804a 0x4ee16685568273 0x155a0a8c2d30aad)) (q (w 0x941f94153876e 0x5be01283f482bb 0x8ca0c4c3cd0aad 0x940ec418b804a) (w 0x63e3338556831b 0x17820c9c025047d 0x19f42ab41978766 0x6e61d98696833b))) (q (q (w 0xcea0dfc4830aad 0x9412a41c1804a 0x76601282568393 0x155a0edc02504c9) (w 0x12b42ab41e1893a 0x7be012828e83db 0x1aba0ffc6d90aad 0xecc35642038766)) (q (w 0x85e3608556840b 0x155a111c3b30c59 0x1c242ab42278e16 0x6ce0d985568453) (w 0x18a119c3b30e1d 0x1de42ab40638766 0x8fe1d987868473 0x1dea120c02505d1)))) (q (q (q (w 0x1e6c2ab4245804a 0x9562d885568497 0x72a12bc65d0aad 0x941c441cb8766) (w 0x99601283a884bf 0x1cda134c025079d 0xd7c2ab42718766 0x2f61d980bc84eb)) (q (w 0x155a13bc3b305a9 0x2042ab40a38146 0xb601685568103 0x155a13dc025068d) (w 0x1ac2ab42838fd2 0x9be012826e80d7 0x1f3a07fc3b301fd 0x18942ab4285804a))) (q (q (w 0xa3e0128396850f 0x155a15fc3b30e79 0x941f8403d807a 0xb3601283f88593) (w 0x155a167c025088d 0xecc09e4037806e 0xb4e0128378827b 0x1a8a16ac82f0aad)) (q (w 0x9423e42d78766 0xb7e36b855685b7 0x1d2092c1250aad 0x9406c4075804a) (w 0x35606a855681b3 0x155a128c2510aad 0x18bc2ab40138026 0x4b6096855685c3))))) (q (q (q (q (w 0x124a171c0250fa1 0x642ab42e98766 0xa6e14d85568033 0xaf2131c2630aad) (w 0x1842ab4025804a 0xaf63f384bc80c3 0x4420f3c1e70f71 0x3742db42ed8ec6)) (q (w 0xbfe1e2811485f3 0x70a180c1f1001d 0x29c3da430d81f6 0x8e01186f1010e) (w 0x1ea2043c317042d 0x1a740db40a781e6 0xab43aa421781ea 0x3d410b86f1067e))) (q (q (w 0x109423582a8842f 0xc4e199802c855b 0x3a18cc04904bd 0x2b218ec52b03e6) (w 0x34416742e785ce 0x20403d824a81a3 0x8c2040c227056a 0x7cc0c5422783ea)) (q (w 0xc660bc83188463 0x15e02b82ab0545 0x1f436582b30545 0x11c046818c8643) (w 0xce6024818c866f 0x19940f280270e85 0x13241f485fb07d6 0xe7c19c84b303f6)))) (q (q (q (w 0x26c175808d051e 0x13fc295800d09f6 0xcdc1cd82a30746 0x8d2190c00d0642) (w 0xe8c1cd84ff09f6 0xce42624235801a 0x6e416e834e866f 0x29c0dd81ee8673)) (q (w 0xa7414a8339006e 0xc84175808d04f2 0xbac1e48009046a 0x1641a740a780fa) (w 0x29e17780a680b3 0x12408282bd051d 0xac415982a503d6 0x432082c1c1090a))) (q (q (w 0xb5c2458149020e 0x43621184c4820f 0x157a0a4c3c70a55 0x13142a5811302f2) (w 0x188a0bcc5550a1a 0x43427f41eb80fa 0x7ac15183a30556 0xb1c04680b9083e)) (q (w 0xe7c0bc410d85de 0x43402b83a309fe 0xbbc053808d0736 0x7d43cc4057858e) (w 0x44c1e184d907d2 0x6843c581df076a 0x13fc00480990a3a 0x115424783a3020e)))))))))) (q (q (q (q (w 0x2340e481d90a1a 0xc7c175807d0586 0x29c02b8279073e 0x224075405781ba) (w 0x13fc27c804900a2 0x11540fe802f0746 0xbe0e481ef031a 0x16616380d300b1)) (q (w 0x13fa044c22b0545 0x16404482b3066e 0x1f404683a30c46 0xd52044c2ef05d6) (w 0x26607d828b0c0e 0x13fc1cf81050319 0x4440178024820b 0xbc0528058805f))) (q (q (w 0xd3c07c80ef05ba 0x234082839f06aa 0x28404c84ff05de 0x1f405380890006) (w 0x40c116402f85d6 0x28c0438255070a 0xb741f580570222 0xd541a7839b01de)) (q (w 0xc0508099073e 0xbac03e80a70112 0x4f409c4057805e 0xbc02b80d3058e) (w 0x282017c3a300fa 0x15e0068003060a 0x13fa02cc12f0475 0x3b402c407d82da)))) (q (q (q (w 0x1bec00680030142 0xc05080ed0162 0xd4202cc057001a 0xc050805701da) (w 0x1e74006805901b6 0x15e07a86208007 0x9a02cc35b0569 0x7541474087802e)) (q (w 0x19b401782528113 0x28e007852a8143 0x19a052c7350c9d 0x116c061406784d6) (w 0x2c611780a78382 0x4d2061c27d032d 0x10da05bc0b708de 0x134132841f02b2))) (q (w 0x136278851f0172 0x3bc38b87a10b49 0x1cd406982c081b7 0xd5431085fb0312) (w 0x3b607d83170f4e 0x81c00d0465 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1697298636805591089158),(1,869281050014179474),(3,9334894775044343546003),(6,1581239),(7,532536),(9,9187518995683692052594),(10,120960977617035),(11,842273747176317063),(12,9298276030116109803634),(13,1035943376842055830),(15,62871559003791606865297543),(16,6235720156976914792593),(17,5903665252851193618569),(18,837755302261940246),(19,136901748514982),(20,981884784526180375),(21,128102769434758),(22,121510666289266),(23,14161666199),(27,102816619053134),(28,1139543211574452428),(29,100616522227758),(30,1139547610090717298),(31,9150422813657874776121),(32,12550856851),(34,1288072927828631577),(38,72542633564357355064647706),(42,981897980947316763),(43,118761014698141),(44,126458535493746),(45,14631256091),(46,100616656707630),(48,87971199066226),(49,6899902034917157068915),(50,435806883542358030672054009992),(51,4401797928711388312316342732701834),(52,5301985306),(53,8523382169133691535474),(58,131953073455169),(60,139102919475354),(62,792727004046802990),(63,124258908258418),(64,1017933924792713330),(65,62129386946608),(66,7969714102104837218440),(67,1121499123834781831),(68,292764215570391063),(69,927843788289073174),(76,972893531881873561),(78,5301985302),(80,15503917263),(81,1572920),(82,136903963345041),(83,9150666030035837132847),(84,131945757810735),(85,1035949424827285704),(88,1117024661197561903),(91,864735114222420015),(92,428),(93,136355549855849),(94,9335169526510470668403),(97,626472621396740794924316057715),(98,777461103686875206525452165166),(99,127008089776263),(100,986401580642582675),(102,1035946675645587662),(103,9150566894760553275417),(104,4243016879570935824406),(105,14228791503),(106,124257364500594),(107,16712081639),(108,8043708259927399268430),(109,13892821145),(110,14698569842),(112,1116998272919207993),(113,134155586650226),(114,19193348118),(115,19193348110),(116,19193315342),(117,6287829244992428595538186706436102),(118,1121528261563850866),(120,106114214764689),(127,9298276019114752237646),(128,1819489987075645487),(129,7121285479051029528691),(135,31131758528153741401669642),(138,1693419988130267192),(139,83571004416057),(141,121510129402006),(142,13490135175),(143,13892788369),(144,16106659887),(145,175937363517505),(146,9335174018562608398450),(148,9150449853955188408377),(149,1080959577744744497),(150,117108257243250),(152,8120705080),(153,1085453831522942992),(154,3506368),(156,14295916658),(157,120410819158130),(160,102815948431406),(161,12953444497),(163,1441220608355999799),(164,12885827631),(167,21475369008),(168,14161174642),(169,134704335839346),(170,16107700271),(174,208915598835820),(175,563016481593196636),(180,120411087560907),(183,208915598835804),(192,106114751733806),(193,1974350),(194,106114617385105),(195,1695790),(196,136905641074802),(197,21475369016),(198,180238),(199,9298276030116244635762),(200,94902853789763759644196904),(201,30790016974870),(202,86447346507247450219020379),(205,136903157612701),(206,136903896178802),(207,138555110105300),(212,282266651374322594358569009170),(213,136899936362641),(214,1286289),(215,12282405011),(216,2351296),(217,1121520564580032626),(219,120960776151197),(220,981903480251269235),(221,119859250954267),(222,110513871855761),(223,139103389261938),(224,413),(225,10200997911),(228,432),(229,76171514195260711783161971),(230,118760209195161),(231,136905372786841),(236,420),(237,424),(240,124259646742642),(241,100615380688935),(243,14698094737),(246,124259109585010),(247,213014),(255,136904366006386),(257,1040451375187173491),(258,119860794826867),(267,13893116061),(269,1499200),(272,1117024657036812335),(273,9335169523761758806131),(274,11437665936069160796215),(275,4612231017210124361753),(276,124259512262770),(280,175929981149239),(283,157234122432534),(284,134155586986098),(287,1135044010798555251),(288,3959832602),(290,175926222970905),(293,120406859235442),(296,9335174021861546049650),(298,139104932790386),(299,1121520564311597170),(301,3408064),(303,463901001410535438),(305,121510062309490),(306,3959767066),(308,63225878470682),(310,106114953125934),(311,8043708259924848369686),(312,837770147750289523),(313,819740904289173527),(314,16711852146),(315,69521278336081311319507059),(317,463901001343385614),(319,132505849299097),(321,120960977551474),(322,29058670640),(323,842273747041992818),(324,106114952986769),(326,4132561606655254863912),(328,120410617782426),(329,544999334170386520),(331,139101711081625),(332,8120705049),(333,1085493968799203442),(335,68727060570129),(336,16711909457),(340,12323713189484033597457),(342,1860105398729170961),(343,3547423),(346,124259512238194),(347,114909703749777),(348,927841588460568591),(349,1581110),(350,9150449851753615007760),(351,569518312498392242719450267763),(356,50031738937369),(357,8389140528),(358,6107144206),(359,1745010702),(361,12281405466),(362,102816619348082),(363,6899902032168378056819),(365,63779392602162),(367,1121520566325100658),(368,120411019985010),(369,238048629874705),(370,68727597850716),(371,8154433775207860871318),(372,950359589014364275),(374,72543592907666668718784627),(380,986401578427695218),(382,104579684157854059401461838),(383,13872514559911175979064),(384,4362526745),(388,14564294809),(390,106113677058071),(392,136905573965977),(393,121509860581490),(394,13490135185),(396,508963386433069073),(397,66524816007216),(398,12885893175),(405,85770296336475),(428,68727060570159),(453,16712007884),(455,4132561606655254822952),(456,12282380312),(458,16979796113),(469,16711852243),(483,7583834159),(495,1288149352678916118),(502,136904768684149),(507,157235464757270),(516,1288131758479073302),(521,13651153631026661179442),(523,2140020494574620327942),(525,3449143),(526,157235464552465),(527,3514655),(528,3547451),(529,157233317068817),(538,1080992019109970070),(539,157234122432526),(540,3186987),(541,3318099),(544,972894081637777558),(549,3547439),(550,3186995),(551,9298276030114096889970),(554,3547447),(555,3416379),(559,1360149213027319825),(560,842273747377504394),(561,157233317101585),(562,3547457),(566,3481935),(567,3514703),(568,139104395919520),(569,9150512907648506642489),(571,3514715),(573,116011027513491),(575,3449191),(579,990912328639144083),(580,16174522521),(583,3449203),(587,86445317365402086047965238),(592,532528),(595,3416411),(597,16980353224),(614,1121522765012779208),(638,1080983769819512859),(679,139102180843673),(693,13208413754460270542886),(697,16711827606),(699,100617059221639),(701,12282380311),(704,14027399318),(706,120409476538522),(708,1918668573440794230794),(709,16712007833),(710,842267148361449518),(719,3481903),(725,3416445),(731,986403780940742794),(734,842273747645841542),(747,1918659564040838266886),(748,136352327213111),(755,120411020452000),(762,13893181590),(764,14832853209),(766,114912791191690),(769,1777868),(770,16711885004),(772,14832853192),(775,16711876713),(777,118761350357152),(779,1859759),(784,14497194144),(797,990912328639299788),(799,175930249584696),(806,2040052),(807,16711909584),(811,132504104468625),(815,132505916383377),(816,1558314196654506013),(823,157235464585233),(836,118761148645521),(844,118760544854169),(853,16175038624),(859,136905372664009),(871,16980123816),(878,130306356682952),(884,13288808598),(886,1441220608355999797),(887,1747432393037717551),(888,14832697501),(889,102816485294234),(892,120960172171409),(893,12953387165),(894,12953542824),(904,127007821758663),(907,118761148645533),(909,113259361722383),(912,927843788289327131),(913,1080966175620202523),(916,927847080649941007),(919,9298140916629864972444),(920,106115422888111),(922,14228791441),(925,132505916866772),(927,106114617516192),(930,1080981022584717456),(932,1049465171511754958),(937,837769596718465051),(938,13960315040),(939,106114214731921),(940,175930249584688),(943,8486475164689026433158),(953,842273747646120104),(964,12953452697),(971,9664061455),(979,16712106137),(981,1396207697397170198),(983,118761484189841),(985,120960776306895),(990,222654258888719),(997,12282282007),(1003,76169411027718040785748122),(1004,102816619585650),(1005,19646963250823611354791942),(1007,13824811023),(1018,12282175539),(1021,10469728283),(1023,119857237680263),(1030,172627285393437),(1032,927843781712404495),(1035,837755302261776400),(1054,1288079524361379857),(1061,86447494243329625943932975),(1066,1892398),(1067,1974318),(1068,132504104591520),(1074,8855473062466562695215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9ba082c00d092d 0x340a4410783fa 0x44605a8264821b 0xe8c27f810d0aa9) (w 0x1d4295412f8736 0xbc2fa860880eb 0x5261ad8080827b 0x9e4193813d0649)) (q (w 0x14ac0a38558827b 0x5b6232855b0a1a 0x2e420f84630989 0x32c0a4417989fe) (w 0x14320a4c12f027a 0x9a428e412f825e 0x32c0598149025e 0x68c0ef412f827a))) (q (q (w 0x4be1cf812e827b 0x2020a4c0dd0645 0x116c091419781aa 0x1c8c02641238382) (w 0x9040e981ee809b 0x74e01985888347 0x148a0eac45b0461 0x1bc20f5c521044e)) (q (w 0xcac1724227840a 0xbb400182f48457 0xc4c12e8267010a 0xd5410b84890de2) (w 0xe18283510666 0xd4413180990c25 0xb3a042c30506aa 0x6ec42a80d11022)))) (q (q (q (w 0x79c03081cd0dfa 0xadc04686890156 0x6f4182835506a2 0xbdc008802a80c3) (w 0xd6c0c74011815e 0xd44113802c8057 0xbc204cc6030e2e 0x2643aa402f805e)) (q (w 0x2ae07886fa8133 0x1814009824300d5 0x34609d82de8027 0x1302078c41d0975) (w 0x7220c7c549053e 0x5f415e416d82da 0x12ea0dec14f0316 0xe642aa41cd872a))) (q (q (w 0x70c0d68408844f 0x48c113422d872a 0x92405b41238a56 0x2d40d1818a844f) (w 0x1c6a117c1c108b6 0x107c074808b035a 0x45c09842338172 0xcbc2fc806a822f)) (q (w 0xe5426e406b865a 0x128427f81770256 0xe6427f82210532 0xa0a095c16d0742) (w 0x8dc273413182d2 0x8862bb84fe82d3 0x175a11ac3950969 0x52c019800b034a))))) (q (q (q (q (w 0x44411b8437101a 0x108405c841f09de 0x7e40fb84a10392 0x5d409941f9801e) (w 0xd0432f839d09fe 0x3c25081fb03f2 0x4ce2ad85590a3a 0x128401f817d0399)) (q (w 0x74c21b41cd801e 0x74e05c841f0222 0x7e6278817d0469 0xcc00581a50001) (w 0x10dc40681590296 0x2e420f8111046e 0x12840fc81c90842 0xc3c36e82228003))) (q (q (w 0x3bc14b854f06a2 0x7ec26d80010682 0x4cc2ac851d001e 0xa0414640018ab6) (w 0x127c09381f702ba 0x704165800f05ca 0x42ac83c5074e 0x15ac0f184128017)) (q (w 0x1a6417982490586 0x454094803f0136 0xbec24a847f091e 0xa4c0e081d906ea) (w 0xce1e2851b0a3e 0xe3c1ac87f50321 0x49c0e484210a1a 0xa0400781f703e6)))) (q (q (q (w 0x127c0ae814d05ca 0xb2c2ac83c50382 0xcc00781fb09b6 0x4091800b0ab2) (w 0x37403c40018a56 0xce291800b8002 0xaa005c0b30015 0x3740a4803f866a)) (q (w 0x2d400584f70166 0x402d80b30066 0xe6c408400b8246 0x215c05c841f01ce) (w 0x147c0e685228067 0x1432019c00b0066 0x16e0e0845b0462 0x16c00582d30065))) (q (q (w 0xe54070400b8ab2 0x16e08084a08067 0x2bc27e8023031d 0xc1424480ef015a) (w 0x7ec26b809b0376 0xfbc0608547001e 0x5b4005851d05a6 0x16a011c00b07de)) (q (w 0x70422d86ed0f7a 0x45c01f84f480b7 0x37412581490136 0xfbc09180b50166) (w 0x2c28e80230002 0x8040cc8058807f 0xa5400d405988ae 0x6c098853c8037)))))) (q (q (q (q (q (w 0x39404682e10bf2 0x6e06e8059084e 0x49c0fb806d0351 0x3c0f7824104ca) (w 0xfc0e8801b0596 0x2c00081230a3a 0x51c28640018046 0x40e0845b0ab2)) (q (w 0xc2422040018016 0x6000852a8017 0xf408c82eb03d1 0x1ada00dc255024a) (w 0xb240674023860e 0x106c18284db044a 0xc341ef403d83b2 0x12ac01fc351036e))) (q (q (w 0x8b425d40598406 0xf40e18519083a 0x2e420f8059060a 0x26416e8342815b) (w 0xc3417983510c42 0x15c04c40cf811a 0x15e06783df01ea 0xc1401e81eb09b5)) (q (w 0x2e420f805705f6 0x2b401e85168133 0x2e420f809900b2 0x215201ec00d0a1a) (w 0xc1426d80d9008a 0x3405c841f007e 0x143401e8045805a 0x93c304403d801a)))) (q (q (q (w 0xc340e186e906a2 0x8cc42a4099811a 0xf404cc099015b 0xc140e180ac807b) (w 0xf6006850d007a 0x15a056c0b30b09 0x2e420f830300b2 0x143402282bb007a)) (q (w 0x6740094045801a 0xc0c04c401381ba 0x342868045007a 0xbdc1638710807b) (w 0xe7c01e404585e6 0x15e07d85e6807b 0x9fa02cc1890621 0xc24022409981f6))) (q (q (w 0x36618281c2808b 0x442c540cf819e 0x44c02880ea8023 0x52c20b40318062) (w 0x37c13d825f006a 0x4201ac0910126 0x2a008c1850616 0x91c1268309005e)) (q (w 0x39401880e88017 0x34a017c2af08aa 0xc141aa835105ce 0xc604681c3061a) (w 0x15e0e1830500ad 0x18841608267015d 0xc340f3830506aa 0x7ba049c08d0386))))) (q (q (q (q (w 0x1432056c093015a 0x19c304405780ae 0xacc34486f9065e 0x634012804701fa) (w 0x3402b8217025e 0x1432012c3a309fe 0x15e012800d015a 0x1c840258143102d)) (q (w 0x941d281ef031a 0xae2025c057007a 0x141427184370286 0x107c02b804b0126) (w 0x941d2800d0172 0xccc355403d807a 0x39a025c03d01ea 0x22c38d81c30ea6))) (q (q (w 0x26432b885909fe 0x9405c841f007a 0x205a01ec04b001a 0x107c0f78721083a) (w 0x41428440578172 0x3f402b830d0a0a 0x9405c841f007a 0x7ba012c04b001a)) (q (w 0x6ec006850d0062 0x70a018c217004a 0x3d4006850d0006 0x41c07880548007) (w 0x94055800301ca 0xe05c841f0062 0x6ec0f780610385 0x3428680250006)))) (q (q (q (w 0x1d143678342807b 0xfc1aa86210e7e 0x7bc20f80d902f2 0xc0dd80310172) (w 0x34286803d004a 0x143418681ee8063 0x6ec0068031007b 0x1cba018c0250006)) (q (w 0x107c01f847105ce 0x2e404680d90386 0xc400181bb03de 0xc6006850d004a) (w 0xc0dd800d0079 0x13fa001c031004a 0x5ac27f4025828a 0xf60b384fe8063))) (q (q (w 0x13fa01fc17f09fd 0x55c23d404b8c2e 0x15e03184fe80ab 0x13fa031c73109fd) (w 0x55c003406788c2 0x22e0ab80c8800f 0x1d2049c14309fd 0x4427f407582ae)) (q (w 0x26613884fe8023 0x13fa00dc01b09fd 0x7403240ab8e7e 0x19615382a8803b) (w 0x108400780c50941 0xdcc1f640ad8392 0x924161836305b6 0x77c04682f705e6))))))) (q (q (q (q (q (q (w 0x76423f81c908aa 0x19425e40af8616 0x6aa032c303035a 0x91427040c581e6) (w 0x14aa064c1c108b6 0xc00040d38006 0x147405680d28003 0x1492056c00302aa)) (q (w 0xc2c05040d980ca 0x66c131835081bf 0x13bc18b80db01de 0x34c28e80ad045e) (w 0xc0426d40ad8002 0x1eba056c0d3015a 0x18ea02cc31700b2 0xe619880bd0072))) (q (q (w 0x28a05ec8570159 0x2bc26d40a38006 0x152c0f881a10226 0x1474001852b0146) (w 0x944051c0bd0002 0xe6400081d106b6 0x122427b40af815a 0x74404040bd8192)) (q (w 0x135a040c0a306b6 0x30404084eb0912 0x2f4180863f0346 0x70422d80ad045e) (w 0x20628e80d3015e 0x143404083990159 0x5ec0e381d28103 0x1284120800f0296)))) (q (q (q (w 0x61a051c0b50222 0x34a056c0d30242 0xe6c05640af878e 0x20a05ac537015b) (w 0xfaa041c1770c1e 0x5a205ec303086a 0xc28a852500ca 0xabc0ed846d015a)) (q (w 0x28c27740658392 0x107426240a3835a 0x147405a80a30183 0x2340e482af00ca) (w 0x40408099017a 0x1d241c540658aaa 0x26618180dd033a 0x2051c31704a9))) (q (q (w 0x2f605680650132 0x29613a802d0149 0x5f43ac82ad08b5 0x156c0698537098a) (w 0xb4052801b0542 0xd6c12b80ad0606 0x404080bd00ca 0xc03a801b8aaa)) (q (w 0x139a032c001018a 0xc28a8729086e 0x19402683c7015a 0x6c00180b9083e) (w 0x6e2aa80af10aa 0x6a026c0970441 0xb414d406590ae 0x2b435b84cc80eb))))) (q (q (q (q (w 0x2dc15283030036 0xbdc1248003016a 0x1940568233011a 0x6a001c0010606) (w 0x6000800301ae 0x176417f400383fa 0x14342ac855b0176 0x200dc1c1092a)) (q (w 0x85400040658426 0x15c17485b68103 0x25e00086f3041a 0x2056c20f0001) (w 0x32c00040af8432 0x2de1058000816b 0x205dc2090001 0x83400040bd843e))) (q (q (w 0x326001813e818b 0x2065c003034d 0x50400040d38fb2 0x96012800081af) (w 0x2070c2110001 0x81c00040e5836a 0x3c610e800081d7 0x202ac0550001)) (q (w 0x1bf400040f3890e 0x41e0d98000820b 0x2081c1030001 0x18c000405780ae) (w 0x4463b9800080c7 0x200bc0170001 0x1f5c00040418082 0x45e1438000822b)))) (q (q (q (w 0x2033c0670001 0x22c0004007800e 0xde01b80008117 0x2013c0270001) (w 0xb5c000411985aa 0x35606a80008247 0x2092c6f30001 0x16f400041278b1a)) (q (w 0x604380008253 0xba01ac0030069 0x2dc17c40038006 0x64004402f856a) (w 0x52043c0dd032e 0x37404383db03c2 0x14aa00ac2290472 0x1740134087829e))) (q (q (w 0x49c0d78108816f 0x605b80d70002 0x3c4013c1cb004d 0x2ac084412f8222) (w 0x49c16885b68157 0x61c02b80970263 0xcc406183248267 0x30407e801c8187)) (q (w 0x2b408487890386 0x6c2c28031007a 0x30c28688570a6e 0x16dc05c82c7083e) (w 0x4cc002812301ae 0xc8a00ec057030e 0xaa018c32d0276 0xae01880dd00f2)))))) (q (q (q (q (q (w 0xc619285fd069d 0xaa03cc19f01c5 0xcc0c5401d803a 0x204295802b837a) (w 0xce2aa81c108b6 0xb3401440c390ae 0xa605c841f01d2 0x1e240ca822b0ab5)) (q (w 0x150c05c841f00ca 0x6c031801d0186 0xa4139401b8186 0xa605c841f01d2) (w 0x66415c830d03bd 0x42c07a80c50052 0x1f4049823b0f12 0x422031c1c908aa))) (q (q (w 0x18c01f8181024a 0x4243ab8028807f 0x15c092806500be 0xa601f804701c2) (w 0x61c01480050245 0x70422d802a800b 0x6a014c5550a56 0x3ac227401b90ae)) (q (w 0xd6c00d80ad0102 0x35409340298052 0xfe07580788057 0x17e29982fd0a7d) (w 0xac00c8139007d 0x215c00d835b0052 0x33c0fa81928033 0x1e2426d850d0037)))) (q (q (q (w 0x143418e80c50332 0xa4136831c8053 0x7401981250a1a 0x6642b80190ab2) (w 0x70c00ec1e70989 0x2e420f81ef0cde 0xa6059850d0a6e 0x1d7a015c1870032)) (q (w 0xc140d683150ffe 0x107c29b866f098a 0x14340e1808d0172 0x61c01580b303de) (w 0x2b405540198032 0xc34060402b81ae 0x143429b802b01fa 0xce0c380b9083e))) (q (q (w 0xce0198187012d 0x143418687fb03dd 0x1401580f50a86 0x30402f40058066) (w 0x107c23b850d0386 0xbc07a80fd0172 0xac075807f0586 0xae0258187004a)) (q (w 0x11c15c87ab00f9 0x70c0e48455031a 0x66413680930a1a 0x204076802b018a) (w 0x1442b80ad030e 0x70c15c40058032 0x2e420f81ef01ce 0x70c18680108057))))) (q (q (q (q (w 0x2cc28681ef011a 0xaa002c019000a 0x4740984011814a 0x15c18b80310c12) (w 0xf400f402b812e 0x11c26287350262 0xac0e180e9083a 0x14341968609083e)) (q (w 0x35c19980430a6e 0xc0c018832f012e 0x640c380570172 0x7c0c38028803f) (w 0x81415f80cc803f 0xa618180cd0756 0x90c1f582610371 0x61c1818029099a))) (q (q (w 0x26200fc01f0032 0xa600c801f030e 0x3bc26d830101b1 0x2e4237841f022a) (w 0x33432681530a1a 0xb42aa83510c9e 0x41c0c38857000a 0x7c01482550096)) (q (w 0x1ffc12c40058032 0x193c17b858101de 0x7bc016808d06a2 0xc0c00280b30022) (w 0x6400f81870052 0x3c0fd8390800b 0x312008c00d0a56 0x7426d40198222)))) (q (q (q (w 0x3c25081fb02fa 0x155400685590a56 0x1740f2401d800a 0x27c033401f8212) (w 0x1040934029800a 0x9600280250052 0x136c026809b04ed 0x44072800f03f6)) (q (w 0x3408b852b0ab2 0x140c3801d004a 0x60008004801f 0x312008c0f10031) (w 0x408b8011004e 0x215c002800f016e 0x2ec057801e8003 0x3e00280f10002))) (q (q (w 0x4059857b03dd 0x1f2c0f74011800a 0x2d413b40198076 0x7bc04680190252) (w 0x61c00080e50166 0x1e2000c0050022 0x3c00080d303da 0x22000c35b000a)) (q (w 0x4bc0694009816a 0x1400080b70022 0x151a000c85510ae 0x3f41444005832a) (w 0x9ec4328160801f 0x4dc286800f0f2e 0x3e00081db0b3e 0x46a008c0f70041)))))))) (q (q (q (q (q (q (w 0x136a00cc0f30522 0x2e420f80050036 0x42403280110032 0x1ec03b805501c2) (w 0x3140cc850d0246 0x16000800f0102 0x1322008c22b0a85 0x3ca00cc5510632)) (q (w 0x156c00882e50652 0x14342aa80050032 0x204032812300aa 0x15ca002c001001e) (w 0x48c062805500f6 0x16000800f000a 0x3e0c6803501cd 0x41e380050a55))) (q (q (w 0x107c00740058aaa 0x14c0c1400f8172 0x152c008c001001e 0x4f2002c0050a1a) (w 0x2b404340198122 0x6e0e0845b000a 0x14402787db0a55 0x106c0e28019001e)) (q (w 0x6c056811303b2 0x1434000854b000a 0x3dc10b8060800b 0x23c23184c509b6) (w 0x2cc05c841f03de 0x1a429b8001000a 0x3e00080050166 0x14d4261811f09b1)))) (q (q (q (w 0x107c000846300d2 0x2cc0f7808f0172 0x3c0aa80050022 0x2002c50d0002) (w 0x56c0ee400f82aa 0x3e040800e8023 0x3a00cc08902c5 0x1572007c0050732)) (q (w 0x704250817703aa 0x7605480188037 0x74295823f0209 0x3c0e4844b031a) (w 0x43ef8001000a 0x104c0f384c8803b 0xb0c0b2845f03ae 0x1140818291026e))) (q (q (w 0x123c0e4844b0116 0x136c046800103b2 0x2cc0c680cf011e 0x155405c841f01ce) (w 0x400d855b0a56 0x3c002801d0fbe 0xe7c00283990002 0x7a2002c50d000a)) (q (w 0x86c002400f802e 0x40868004802f 0x761cc801b8aaa 0x133417b82a5044d) (w 0x27404680230606 0x7429b8001001a 0x59200fc01b000a 0x1c420940218192))))) (q (q (q (q (w 0x7bc0c6805b00e6 0xb6a011c1d9091e 0x9da012c06d00de 0x1c01c80f1001e) (w 0x1a4059809d011a 0x1429b855b0002 0x1e00f801d0036 0x8f416c838f02bd)) (q (w 0x11340658413058a 0x5cc08086ef0876 0x1194376828502e2 0x43c21c8020801f) (w 0x112c14281710dde 0x8405f800e8043 0x123c05c841f01ce 0x72423286ed03b2))) (q (q (w 0x3e1e28023004a 0x8602985590a96 0x3c011802500b5 0x8429a853d01fe) (w 0x7400b800707de 0x140e88001003e 0x5a002c01b074e 0x14000839b0242)) (q (w 0x15541e38000800b 0xfdc0468118800f 0x3e00280370002 0x143429b81c30139) (w 0x107c00740178002 0x52200bc0170172 0x1d200dc00500d6 0x5a00ec0050606)))) (q (q (q (w 0xc0e4401f873e 0x141c294808f0007 0xa5401b800109a6 0x41e38005002e) (w 0x5c1cd801f0aaa 0x140018000802f 0x7c0e1854b0007 0x3600b800d0a1a)) (q (w 0x2c200bc2e30971 0x4182802d0536 0xbca00fc00d000a 0x140068151012a) (w 0x11cc008831a8043 0x106c04e818d0a7a 0x3a008c52b03b2 0x14051400f8362))) (q (q (w 0x3341a74023801a 0x1418280dd0f66 0x8c0954025801a 0xcc401240238a56) (w 0x139c41e8526804b 0x642114027897a 0x167c262804902ea 0x4d420f802703b6)) (q (w 0x9c00b80198002 0x72420f81bf004a 0x4011835b026a 0x2f40068395000a) (w 0x4e0028012802f 0x3400280f900b1 0x20c0e785548047 0xa9400683170002)))))) (q (q (q (q (w 0x1406f802d0c9e 0x4e009852b001a 0x31c01080090035 0x1432004c00d060a) (w 0x4b404680010022 0x4c07c83570e6a 0x3418280a1005a 0x1cea008c0050012)) (q (w 0x634053808d025a 0x24016852b0026 0x4008871b000a 0x2600683050142) (w 0x340ce800b0131 0x241ad800501a2 0x4600e80068017 0xca43d383c302dd))) (q (q (w 0x406d87b31096 0x107c008800d062e 0x5c12d81350b56 0x7fc005852b0046) (w 0x2e004835b000a 0xd6c00b80050029 0x139a008c0090016 0x15ac330852d0912)) (q (w 0x1ba417982490586 0x44c001808d060a 0x14a4298852f0a4e 0x600680010a0e) (w 0x1c244811f0031 0x44000800d003e 0x96c25381d908fe 0x143400b80090016)))) (w 0x3ec0424001801e 0x28001001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h53 h55 h59 h61 h79 h92 h94 h95 h107 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z3235 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R u34 Z1922 34),Z3810,(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 (R u107 Z2254 107) 112),Z4030,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1213,Z2693,Z1213,Z1213⟩⟩,⟨⟨Z184,(R u94 Z1538 94),Z3339,Z184⟩,⟨(R Z559 u79 79),(R u119 Z1994 119),Z3874,(R Z559 u79 79)⟩,⟨Z961,(R (R Z2323 u111 111) u125 125),Z4063,Z961⟩,⟨Z1248,(R u127 (R u119 Z2850 119) 127),Z1248,Z1248⟩⟩,⟨⟨Z282,(R u98 Z1735 98),Z3536,Z282⟩,⟨(R u15 Z634 15),Z2060,Z3908,(R u15 Z634 15)⟩,⟨Z1051,(R u112 Z2371 112),Z4127,Z1051⟩,⟨(R Z1285 u81 81),(R (R Z2964 u123 123) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1828 98),Z3617,(R Z350 u79 79)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z2154 98),Z3939,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2616 u55 55) u59 59),Z4167,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1381,(R Z3093 u59 59),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 Z1479 94),(R u63 Z3268 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z509 u66 66),(R u98 Z1942 98),Z3830,(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u107 Z2258 107),Z4038,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1222,Z2753,Z1222,Z1222⟩⟩,⟨⟨(R Z189 u66 66),(R u94 Z1542 94),Z3463,(R Z189 u66 66)⟩,⟨(R Z612 u92 92),(R u112 Z2039 112),Z3882,(R Z612 u92 92)⟩,⟨(R u82 Z997 82),Z2329,Z4073,(R u82 Z997 82)⟩,⟨(R Z1259 u17 17),(R Z2880 u55 55),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),Z1746,Z3542,(R u15 Z308 15)⟩,⟨Z663,(R u107 Z2093 107),Z3916,Z663⟩,⟨(R (R Z1072 u81 81) u117 117),(R u112 Z2474 112),Z4132,(R (R Z1072 u81 81) u117 117)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2978,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z402,(R u98 Z1839 98),Z3641,Z402⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u107 Z2198 107),Z3949,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u119 Z1162 119),(R u119 Z2627 119),(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 Z1528 94),Z3317,(R u65 Z118 65)⟩,⟨(R u15 Z524 15),(R u98 Z1949 98),Z3841,(R u15 Z524 15)⟩,⟨Z934,Z2265,Z4048,Z934⟩,⟨Z1226,(R (R Z2778 u50 50) u53 53),Z1226,Z1226⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1628 u30 30) u31 31),Z3488,(R u1 Z205 1)⟩,⟨(R Z617 u92 92),(R u112 Z2045 112),Z3886,(R Z617 u92 92)⟩,⟨(R u82 Z1009 82),(R u112 Z2358 112),Z4078,(R u82 Z1009 82)⟩,⟨Z1265,(R Z2911 u128 128),Z1265,Z1265⟩⟩,⟨⟨(R u15 Z317 15),(R u107 Z1781 107),Z3575,(R u15 Z317 15)⟩,⟨(R Z667 u79 79),(R u107 Z2103 107),Z3924,(R Z667 u79 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4156,(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1341,Z2997,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z423 1),Z1854,Z3704,(R u1 Z423 1)⟩,⟨Z817,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3957,Z817⟩,⟨Z1184,(R Z2644 u123 123),Z1184,Z1184⟩,⟨Z1400,(R Z3198 u61 61),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u94 Z1533 94),Z3328,(R u65 Z129 65)⟩,⟨(R u107 Z547 107),(R Z1983 u55 55),Z3861,(R u107 Z547 107)⟩,⟨Z948,(R Z2299 u61 61),Z4055,Z948⟩,⟨Z1235,(R u127 (R u119 Z2837 119) 127),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z232 65),(R u94 Z1646 94),Z3498,(R u65 Z232 65)⟩,⟨Z628,Z2053,Z3901,Z628⟩,⟨Z1025,(R u112 Z2367 112),Z4110,Z1025⟩,⟨Z1277,Z2958,Z1277,Z1277⟩⟩,⟨⟨Z333,(R Z1795 u97 97),Z3596,Z333⟩,⟨(R u94 Z713 94),(R u34 Z2122 34),Z3934,(R u94 Z713 94)⟩,⟨Z1132,Z2488,(R (R Z4160 u53 53) u117 117),Z1132⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3016 u114 114),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1893,Z3741,(R u65 Z443 65)⟩,⟨(R u112 Z821 112),(R (R (R u107 Z2222 107) u111 111) u123 123),Z4017,(R u112 Z821 112)⟩,⟨Z1192,Z2678,Z1192,Z1192⟩,⟨Z1412,Z3220,Z1412,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R u98 Z1932 98),Z3813,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),(R u112 (R u107 Z2255 107) 112),Z4032,(R u82 Z906 82)⟩,⟨Z1215,(R Z2695 u114 114),Z1215,Z1215⟩⟩,⟨⟨Z185,(R u94 Z1539 94),Z3341,Z185⟩,⟨Z596,(R Z2006 u111 111),Z3875,Z596⟩,⟨(R Z966 u81 81),(R (R Z2325 u111 111) u125 125),Z4064,(R Z966 u81 81)⟩,⟨Z1251,(R u127 (R u119 Z2852 119) 127),Z1251,Z1251⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1736 98),Z3538,(R Z298 u66 66)⟩,⟨Z652,Z2064,Z3912,Z652⟩,⟨Z1057,Z2380,(R (R Z4128 u53 53) u117 117),Z1057⟩,⟨(R Z1286 u81 81),Z2965,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1836 98),Z3618,(R Z351 u79 79)⟩,⟨(R (R u15 Z746 15) u16 16),(R u98 Z2157 98),Z3944,(R (R u15 Z746 15) u16 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2619 u55 55) u59 59),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z3094 u59 59),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1490,(R u63 Z3269 63),(R u1 Z99 1)⟩,⟨(R Z510 u66 66),(R u98 Z1943 98),Z3833,(R Z510 u66 66)⟩,⟨Z917,(R u107 Z2259 107),Z4040,Z917⟩,⟨Z1223,Z2767,Z1223,Z1223⟩⟩,⟨⟨(R Z190 u66 66),(R u94 Z1551 94),Z3464,(R Z190 u66 66)⟩,⟨Z613,Z2041,Z3883,Z613⟩,⟨(R u82 Z999 82),Z2339,(R (R Z4074 u53 53) u117 117),(R u82 Z999 82)⟩,⟨(R Z1260 u17 17),(R Z2883 u55 55),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u15 Z309 15),Z1765,Z3543,(R u15 Z309 15)⟩,⟨Z664,(R u107 Z2094 107),Z3917,Z664⟩,⟨(R u18 Z1077 18),(R u112 Z2476 112),(R (R Z4153 u53 53) u117 117),(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),Z2992,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z404,(R u98 Z1840 98),Z3680,Z404⟩,⟨(R (R u15 Z750 15) u31 31),(R u107 Z2200 107),Z3951,(R (R u15 Z750 15) u31 31)⟩,⟨(R u119 Z1171 119),Z2630,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 Z1529 94),Z3318,(R u65 Z125 65)⟩,⟨(R u15 Z529 15),(R u98 Z1950 98),Z3854,(R u15 Z529 15)⟩,⟨Z935,(R u112 Z2266 112),Z4049,Z935⟩,⟨Z1227,Z2793,Z1227,Z1227⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1629 u16 16) u30 30) u31 31),Z3491,(R u1 Z206 1)⟩,⟨Z618,(R u112 Z2046 112),Z3895,Z618⟩,⟨(R u82 Z1012 82),(R u112 Z2359 112),Z4104,(R u82 Z1012 82)⟩,⟨Z1268,Z2912,Z1268,Z1268⟩⟩,⟨⟨(R u15 Z320 15),(R u107 Z1789 107),Z3578,(R u15 Z320 15)⟩,⟨(R Z668 u79 79),(R u107 Z2106 107),Z3925,(R Z668 u79 79)⟩,⟨(R u82 Z1114 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4157,(R u82 Z1114 82)⟩,⟨Z1344,Z3003,Z1344,Z1344⟩⟩,⟨⟨(R u1 Z424 1),Z1880,Z3733,(R u1 Z424 1)⟩,⟨(R u112 Z818 112),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3958,(R u112 Z818 112)⟩,⟨Z1187,Z2647,Z1187,Z1187⟩,⟨Z1401,(R (R Z3199 u30 30) u61 61),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z1534 94),Z3333,(R u65 Z130 65)⟩,⟨(R u107 Z548 107),Z1985,Z3864,(R u107 Z548 107)⟩,⟨Z951,Z2307,Z4059,Z951⟩,⟨Z1236,(R u127 (R u119 Z2840 119) 127),Z1236,Z1236⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1657 u92 92) u95 95) u128 128),Z3517,(R u65 Z238 65)⟩,⟨(R u15 Z630 15),(R u112 Z2054 112),Z3902,(R u15 Z630 15)⟩,⟨Z1037,(R u112 Z2368 112),Z4111,Z1037⟩,⟨Z1280,(R (R Z2959 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨Z342,Z1799,Z3614,Z342⟩,⟨(R u94 Z716 94),(R u98 Z2145 98),(R (R Z3935 u53 53) u117 117),(R u94 Z716 94)⟩,⟨Z1135,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4161 u53 53) u117 117),Z1135⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z3017 u114 114),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1899 u97 97) u117 117),Z3756,(R u65 Z446 65)⟩,⟨(R u112 Z822 112),Z2223,Z4019,(R u112 Z822 112)⟩,⟨Z1200,Z2682,Z1200,Z1200⟩,⟨Z1413,(R u94 Z3221 94),Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1473 u31 31) u61 61),(R u63 Z3265 63),(R u65 Z25 65)⟩,⟨Z486,(R u98 Z1936 98),Z3826,Z486⟩,⟨(R u82 Z907 82),(R u112 (R u107 Z2256 107) 112),Z4034,(R u82 Z907 82)⟩,⟨Z1216,(R Z2696 u114 114),Z1216,Z1216⟩⟩,⟨⟨Z187,(R u94 Z1540 94),Z3460,Z187⟩,⟨Z600,Z2011,Z3880,Z600⟩,⟨Z970,(R (R Z2326 u111 111) u125 125),Z4067,Z970⟩,⟨Z1254,(R u119 (R Z2855 u117 117) 119),Z1254,Z1254⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1739 98),Z3539,(R Z299 u66 66)⟩,⟨Z653,(R (R Z2086 u33 33) u43 43),(R (R Z3913 u53 53) u117 117),Z653⟩,⟨Z1063,(R u63 (R u15 Z2398 15) 63),Z4129,Z1063⟩,⟨Z1288,Z2966,Z1288,Z1288⟩⟩,⟨⟨Z400,(R u98 Z1837 98),Z3619,Z400⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z2160 98),Z3945,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2623,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1499 u95 95) u125 125),(R u63 Z3271 63),(R u1 Z104 1)⟩,⟨Z512,(R u98 Z1944 98),Z3835,Z512⟩,⟨Z922,(R u112 Z2261 112),(R (R Z4045 u53 53) u117 117),Z922⟩,⟨Z1224,Z2768,Z1224,Z1224⟩⟩,⟨⟨(R Z191 u66 66),(R u94 Z1552 94),Z3465,(R Z191 u66 66)⟩,⟨(R Z614 u92 92),(R u112 Z2042 112),Z3884,(R Z614 u92 92)⟩,⟨(R u82 Z1000 82),(R u112 Z2356 112),Z4075,(R u82 Z1000 82)⟩,⟨Z1262,(R Z2884 u55 55),Z1262,Z1262⟩⟩,⟨⟨Z310,(R u107 Z1777 107),Z3553,Z310⟩,⟨(R Z665 u79 79),Z2096,Z3918,(R Z665 u79 79)⟩,⟨(R u18 Z1089 18),(R u112 Z2479 112),Z4154,(R u18 Z1089 18)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2994,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1841 98),Z3684,(R u1 Z420 1)⟩,⟨Z815,(R u107 Z2205 107),Z3955,Z815⟩,⟨(R Z1176 u95 95),(R u119 Z2632 119),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1395,(R (R Z3123 u92 92) u128 128),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z1530 94),Z3321,(R u65 Z126 65)⟩,⟨(R u107 Z542 107),Z1958,Z3858,(R u107 Z542 107)⟩,⟨Z936,(R u112 Z2267 112),Z4050,Z936⟩,⟨Z1228,Z2799,Z1228,Z1228⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1630 u16 16) u30 30) u31 31),Z3495,(R u1 Z211 1)⟩,⟨(R u15 Z621 15),(R u112 Z2051 112),Z3896,(R u15 Z621 15)⟩,⟨(R Z1021 u92 92),Z2362,Z4108,(R Z1021 u92 92)⟩,⟨Z1273,(R (R Z2935 u59 59) u61 61),Z1273,Z1273⟩⟩,⟨⟨Z329,(R u107 Z1790 107),Z3579,Z329⟩,⟨Z671,Z2109,Z3928,Z671⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R Z4158 u53 53) u117 117),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1349,Z3004,Z1349,Z1349⟩⟩,⟨⟨(R u65 Z434 65),Z1882,Z3735,(R u65 Z434 65)⟩,⟨(R u112 Z819 112),(R (R u107 Z2220 107) u123 123),Z3959,(R u112 Z819 112)⟩,⟨Z1190,Z2652,Z1190,Z1190⟩,⟨Z1404,(R (R Z3200 u30 30) u61 61),Z1404,Z1404⟩⟩⟩,⟨⟨⟨Z173,(R u94 Z1535 94),Z3335,Z173⟩,⟨(R u107 Z554 107),(R u119 Z1987 119),Z3866,(R u107 Z554 107)⟩,⟨Z952,Z2309,(R (R Z4060 u53 53) u117 117),Z952⟩,⟨Z1242,(R u127 (R u119 Z2841 119) 127),Z1242,Z1242⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1723 34),Z3521,(R u65 Z239 65)⟩,⟨(R u15 Z632 15),(R u112 Z2055 112),Z3903,(R u15 Z632 15)⟩,⟨(R (R Z1046 u17 17) u53 53),(R u112 Z2369 112),Z4112,(R (R Z1046 u17 17) u53 53)⟩,⟨(R Z1282 u81 81),(R (R Z2960 u123 123) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1826 98),Z3615,(R Z347 u79 79)⟩,⟨Z719,(R u98 Z2148 98),Z3936,Z719⟩,⟨Z1141,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4163,Z1141⟩,⟨(R (R Z1366 u31 31) u59 59),Z3071,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1901 u97 97) u117 117),Z3763,(R u65 Z447 65)⟩,⟨(R u112 Z823 112),(R u112 (R u107 Z2250 107) 112),Z4022,(R u112 Z823 112)⟩,⟨Z1202,Z2690,Z1202,Z1202⟩,⟨Z1447,(R u94 Z3222 94),Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u94 Z1478 94),(R u63 Z3266 63),(R u65 Z28 65)⟩,⟨Z498,(R u98 Z1937 98),Z3829,Z498⟩,⟨(R u82 Z910 82),(R u107 Z2257 107),Z4035,(R u82 Z910 82)⟩,⟨Z1217,(R Z2697 u114 114),Z1217,Z1217⟩⟩,⟨⟨(R Z188 u66 66),(R u94 Z1541 94),Z3462,(R Z188 u66 66)⟩,⟨Z606,Z2021,Z3881,Z606⟩,⟨(R u18 Z981 18),(R (R Z2328 u111 111) u125 125),Z4069,(R u18 Z981 18)⟩,⟨(R Z1256 u17 17),Z2859,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z300,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3540,Z300⟩,⟨Z654,(R u107 Z2091 107),Z3914,Z654⟩,⟨(R (R Z1071 u81 81) u117 117),(R u63 (R u15 Z2402 15) 63),Z4131,(R (R Z1071 u81 81) u117 117)⟩,⟨(R u18 Z1290 18),Z2977,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z401,(R u98 Z1838 98),Z3620,Z401⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z2161 98),Z3946,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u119 Z1159 119),(R u119 Z2626 119),(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z1527 94),(R u63 Z3273 63),(R u65 Z117 65)⟩,⟨(R u15 Z518 15),(R u98 Z1948 98),Z3837,(R u15 Z518 15)⟩,⟨Z924,(R u112 Z2262 112),Z4046,Z924⟩,⟨Z1225,(R (R Z2776 u50 50) u53 53),Z1225,Z1225⟩⟩,⟨⟨Z194,Z1606,Z3467,Z194⟩,⟨(R Z616 u92 92),Z2044,Z3885,(R Z616 u92 92)⟩,⟨(R u82 Z1008 82),(R u112 Z2357 112),Z4077,(R u82 Z1008 82)⟩,⟨Z1264,(R u119 Z2891 119),Z1264,Z1264⟩⟩,⟨⟨(R u15 Z314 15),(R u107 Z1780 107),Z3560,(R u15 Z314 15)⟩,⟨(R Z666 u79 79),(R u107 Z2102 107),Z3923,(R Z666 u79 79)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4155,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2995,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u1 Z421 1),Z1850,Z3686,(R u1 Z421 1)⟩,⟨(R u112 Z816 112),(R u107 Z2211 107),(R (R Z3956 u53 53) u117 117),(R u112 Z816 112)⟩,⟨Z1182,(R u119 Z2633 119),Z1182,Z1182⟩,⟨Z1397,Z3177,Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u94 Z1532 94),Z3325,(R u65 Z128 65)⟩,⟨Z546,(R Z1982 u55 55),Z3860,Z546⟩,⟨(R Z941 u17 17),(R u112 Z2268 112),Z4053,(R Z941 u17 17)⟩,⟨Z1231,(R (R Z2802 u114 114) u117 117),Z1231,Z1231⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1631 u16 16) u31 31),Z3496,(R u65 Z231 65)⟩,⟨(R u15 Z622 15),(R u112 Z2052 112),Z3900,(R u15 Z622 15)⟩,⟨Z1023,Z2363,(R (R Z4109 u53 53) u117 117),Z1023⟩,⟨Z1274,Z2948,Z1274,Z1274⟩⟩,⟨⟨Z330,(R u107 Z1792 107),Z3591,Z330⟩,⟨(R u94 Z700 94),(R Z2115 u97 97),Z3930,(R u94 Z700 94)⟩,⟨Z1129,(R (R u112 Z2487 112) u128 128),(R (R Z4159 u53 53) u117 117),Z1129⟩,⟨Z1355,(R Z3015 u114 114),Z1355,Z1355⟩⟩,⟨⟨(R u65 Z440 65),Z1887,Z3739,(R u65 Z440 65)⟩,⟨Z820,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3960,Z820⟩,⟨Z1191,Z2665,Z1191,Z1191⟩,⟨Z1407,(R (R Z3201 u30 30) u61 61),Z1407,Z1407⟩⟩⟩,⟨⟨⟨Z174,(R u94 Z1536 94),Z3337,Z174⟩,⟨(R u107 Z558 107),(R u119 Z1990 119),Z3873,(R u107 Z558 107)⟩,⟨Z960,Z2320,Z4061,Z960⟩,⟨Z1247,(R u127 (R u119 Z2849 119) 127),Z1247,Z1247⟩⟩,⟨⟨Z244,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3524,Z244⟩,⟨(R u15 Z633 15),(R u112 Z2057 112),Z3906,(R u15 Z633 15)⟩,⟨(R (R Z1048 u17 17) u53 53),(R u112 Z2370 112),Z4113,(R (R Z1048 u17 17) u53 53)⟩,⟨(R Z1283 u81 81),(R (R Z2961 u123 123) u125 125),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1827 98),Z3616,(R Z348 u79 79)⟩,⟨(R u15 Z735 15),(R u98 Z2151 98),Z3938,(R u15 Z735 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2594,Z4164,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3092 u59 59),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1903 u97 97) u117 117),Z3787,(R u65 Z449 65)⟩,⟨(R Z824 u79 79),(R u107 Z2253 107),(R (R Z4029 u53 53) u117 117),(R Z824 u79 79)⟩,⟨Z1210,Z2691,Z1210,Z1210⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z3224 u125 125) u128 128),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
