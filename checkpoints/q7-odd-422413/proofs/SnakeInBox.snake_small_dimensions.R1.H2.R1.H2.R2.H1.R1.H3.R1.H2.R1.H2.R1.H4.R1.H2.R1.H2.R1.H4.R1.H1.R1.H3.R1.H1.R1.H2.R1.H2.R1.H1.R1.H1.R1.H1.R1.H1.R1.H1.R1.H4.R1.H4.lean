import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2084361 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16980123837) (lf 139104664527037) (lf 16241942642)) (node (lf 100615582834823) (lf 50033618231379) (lf 3359035) (lf 100615582834823)) (node (lf 126456052433063) (lf 14765719712) (lf 3391859) (lf 126456052433063)) (node (lf 2007189) (lf 138554371817676) (lf 16241279011) (lf 2007189))) (node (node (lf 13356032135) (lf 581699) (lf 3260675) (lf 15704342614)) (node (lf 3959644179) (lf 16443416787) (lf 3227973) (lf 3959644179)) (node (lf 90068884478223274941366282) (lf 57731273482279) (lf 3539325) (lf 90068884478223274941366282)) (node (lf 35737953558553) (lf 134706483716275) (lf 138550143057966) (lf 35737953558553))) (node (node (lf 13624500363) (lf 56630687948871) (lf 3440927) (lf 16912449637)) (node (lf 8117414155484147122316) (lf 66526426882073) (lf 3391835) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 13282196226605860028456) (lf 13087473688) (lf 96768768688270)) (node (lf 16711622809) (lf 16712114419) (lf 12482797626) (lf 16711622809))) (node (node (lf 7748434236364146507923) (lf 1679437) (lf 3408175) (lf 7748434236364146507923)) (node (lf 368681) (lf 51133398294557) (lf 3506535) (lf 368681)) (node (lf 12282388627) (lf 130307900137643) (lf 10469687324) (lf 12282388627)) (node (lf 35738222026781) (lf 136905641107641) (lf 12885729344) (lf 35738222026781)))) (node (node (node (lf 1204363) (lf 70922862567481) (lf 139104597278908) (lf 704590)) (node (lf 100065692762246) (lf 63227757748243) (lf 3506491) (lf 100065692762246)) (node (lf 7046766631) (lf 106994141352965631956762658) (lf 3178869) (lf 7046766631)) (node (lf 30239992635415) (lf 132507057856689) (lf 105564793733166) (lf 30239992635415))) (node (node (lf 2885902347) (lf 1630403) (lf 3416479) (lf 16912449622)) (node (lf 6107389979) (lf 16443416725) (lf 3440975) (lf 6107389979)) (node (lf 102266259726474) (lf 1612345298024710182) (lf 3441023) (lf 102266259726474)) (node (lf 66524279136281) (lf 134156727894194) (lf 13087719478) (lf 66524279136281))) (node (node (lf 11678113926) (lf 14564270279) (lf 3178789) (lf 136354877866086)) (node (lf 19193348118) (lf 16711885001) (lf 3539291) (lf 19193348118)) (node (lf 12886352046) (lf 136905372803273) (lf 10201374744) (lf 12886352046)) (node (lf 33539064422427) (lf 139104933028053) (lf 12482986042) (lf 33539064422427))) (node (node (lf 10537345173) (lf 14832738507) (lf 3522863) (lf 10537345173)) (node (lf 56628540153895) (lf 68725718556701) (lf 3309929) (lf 56628540153895)) (node (lf 102816619585683) (lf 129207784521898) (lf 131951865233436) (lf 102816619585683)) (node (lf 68723570860061) (lf 136905573990584) (lf 133053792796736) (lf 68723570860061)))) (node (node (node (lf 1105927) (lf 175930450911292) (lf 8658067569) (lf 15704342606)) (node (lf 972878685320454294) (lf 1744981) (lf 3408193) (lf 972878685320454294)) (node (lf 58827026571307) (lf 133056343859394) (lf 3408249) (lf 58827026571307)) (node (lf 1396146124410372118) (lf 1990771) (lf 11677646894) (lf 1396146124410372118))) (node (node (lf 10403029131) (lf 1459221260487196738) (lf 3547567) (lf 16107044954)) (node (lf 102814874558603) (lf 47834326425623) (lf 3277139) (lf 102814874558603)) (node (lf 4094009387) (lf 127558852821158) (lf 3309953) (lf 4094009387)) (node (lf 12953526455) (lf 2007157) (lf 12214640694) (lf 12953526455))) (node (node (lf 82814444134824463330082835) (lf 1663051) (lf 3309861) (lf 136355146301546)) (node (lf 106113677893785) (lf 1117012018828214424) (lf 3514795) (lf 106113677893785)) (node (lf 1466419) (lf 136355549880520) (lf 133051108442136) (lf 1466419)) (node (lf 1414162721943142426) (lf 2039929) (lf 131953878499386) (lf 1414162721943142426))) (node (node (lf 5838675991) (lf 1062970472097464460) (lf 3359031) (lf 5838675991)) (node (lf 56628540137479) (lf 14832803997) (lf 3457387) (lf 56628540137479)) (node (lf 1515699) (lf 68726792478765) (lf 11677319203) (lf 1515699)) (node (lf 68723570745373) (lf 70926889361469) (lf 1597518) (lf 68723570745373)))) (node (node (node (lf 11208351879) (lf 106115490054320) (lf 8657969217) (lf 16912449614)) (node (lf 1946378251) (lf 7852466261) (lf 3522881) (lf 1946378251)) (node (lf 58827831894059) (lf 893029) (lf 3219847) (lf 58827831894059)) (node (lf 101167352037526) (lf 1666395641519816754) (lf 128654538260526) (lf 101167352037526))) (node (node (lf 11476787339) (lf 1745097) (lf 3375389) (lf 15435874405)) (node (lf 1279072873654468628) (lf 1540278906820018198) (lf 3473751) (lf 1279072873654468628)) (node (lf 20267261990) (lf 1908841) (lf 100065759117336) (lf 20267261990)) (node (lf 136902151184567) (lf 13724936101522781798484) (lf 133053121708086) (lf 136902151184567))) (node (node (lf 14161207443) (lf 58829979607051) (lf 3162411) (lf 138554572243056)) (node (lf 319523) (lf 1558296054712582170) (lf 3342691) (lf 319523)) (node (lf 63225878437907) (lf 1630362445917274154) (lf 100066027552796) (lf 63225878437907)) (node (lf 103366643761306) (lf 13872528070710125199416) (lf 13087801408) (lf 103366643761306))) (node (node (lf 3691175943) (lf 925775) (lf 3506487) (lf 3691175943)) (node (lf 127005875364007) (lf 1135028616360984732) (lf 3375473) (lf 127005875364007)) (node (lf 1548473) (lf 132507057873101) (lf 639011) (lf 1548473)) (node (lf 12685107357) (lf 14020102025498824900668) (lf 15436636262) (lf 12685107357))))) (node (node (node (node (lf 1138823) (lf 139101174472861) (lf 139104127525053) (lf 16643981379)) (node (lf 83573018345606) (lf 63227757764691) (lf 3391803) (lf 83573018345606)) (node (lf 126455515504774) (lf 1859683) (lf 3424627) (lf 126455515504774)) (node (lf 1098981675520901268) (lf 138554573168844) (lf 16643981347) (lf 1098981675520901268))) (node (node (lf 891803995751956615) (lf 614467) (lf 3293443) (lf 16107044950)) (node (lf 6107127827) (lf 14832836821) (lf 3293509) (lf 6107127827)) (node (lf 129205167055019) (lf 1612345848116297798) (lf 3359103) (lf 129205167055019)) (node (lf 66524816023607) (lf 134706483585203) (lf 102266795671606) (lf 66524816023607))) (node (node (lf 13691363466) (lf 47834057990151) (lf 3473695) (lf 128658296356966)) (node (lf 8117414157133615890572) (lf 16711885013) (lf 3440987) (lf 8117414157133615890572)) (node (lf 96768768655502) (lf 136905372803303) (lf 10201186328) (lf 96768768655502)) (node (lf 136902151184537) (lf 139104664576213) (lf 13087752250) (lf 136902151184537))) (node (node (lf 15944596496403) (lf 630859) (lf 3440943) (lf 15944596496403)) (node (lf 1315106069726691362) (lf 68725718605901) (lf 3539303) (lf 1315106069726691362)) (node (lf 16308953267) (lf 129758144512202) (lf 10469720092) (lf 16308953267)) (node (lf 68723839311931) (lf 136904835801273) (lf 126456722931776) (lf 68723839311931)))) (node (node (node (lf 1597579) (lf 175926223011896) (lf 139104060407996) (lf 737358)) (node (lf 1253401) (lf 102157552558725185994768402) (lf 3522875) (lf 1253401)) (node (lf 7046897705) (lf 106994141370980030466244642) (lf 3342709) (lf 7046897705)) (node (lf 1396146674501828646) (lf 16175169768) (lf 11677491246) (lf 1396146674501828646))) (node (node (lf 5033385995) (lf 1663171) (lf 3449251) (lf 827482)) (node (lf 50031738707987) (lf 9003002018649834406036) (lf 3457359) (lf 50031738707987)) (node (lf 128654538793098) (lf 128108608643239) (lf 3473791) (lf 128654538793098)) (node (lf 66524816023593) (lf 134156727763122) (lf 12214452278) (lf 66524816023593))) (node (node (lf 1812127763) (lf 15638012103) (lf 3195173) (lf 138553901154406)) (node (lf 2342938) (lf 14564270233) (lf 3178845) (lf 2342938)) (node (lf 131954281685166) (lf 1117024664621465800) (lf 126454038577176) (lf 131954281685166)) (node (lf 1414163272303001642) (lf 16980582645) (lf 12483076154) (lf 1414163272303001642))) (node (node (lf 117108525703317) (lf 15906480331) (lf 3162419) (lf 117108525703317)) (node (lf 30239724199943) (lf 12839352759550854397980) (lf 3342697) (lf 30239724199943)) (node (lf 133603213631667) (lf 1941613) (lf 133051376877596) (lf 133603213631667)) (node (lf 35738221912093) (lf 136904768684216) (lf 136352327729216) (lf 35738221912093)))) (node (node (node (lf 319495) (lf 175930450911288) (lf 8658067521) (lf 16107044942)) (node (lf 972878685320454292) (lf 6241820755) (lf 3440961) (lf 972878685320454292)) (node (lf 58827831877675) (lf 133056612294850) (lf 3424633) (lf 58827831877675)) (node (lf 101717107957911) (lf 64329148424243) (lf 11677679662) (lf 101717107957911))) (node (node (lf 11476770955) (lf 1646787) (lf 3383707) (lf 16241279066)) (node (lf 85772310036618) (lf 1540279456911474758) (lf 3359063) (lf 85772310036618)) (node (lf 1433647) (lf 1044962122311188646) (lf 85772107743256) (lf 1433647)) (node (lf 12416639129) (lf 68727597867123) (lf 126456051843126) (lf 12416639129))) (node (node (lf 14161191059) (lf 50033081294923) (lf 3326245) (lf 138554169589866)) (node (lf 10805813401) (lf 51133398278171) (lf 3162467) (lf 10805813401)) (node (lf 32439284424723) (lf 1925227) (lf 136349643374616) (lf 32439284424723)) (node (lf 103916399648939) (lf 66528306077785) (lf 133053390143546) (lf 103916399648939))) (node (node (lf 47832447000599) (lf 5302214727) (lf 3408183) (lf 47832447000599)) (node (lf 88858040197222780681601030) (lf 16980353229) (lf 3539307) (lf 88858040197222780681601030)) (node (lf 1548467) (lf 68727060930605) (lf 12214255651) (lf 1548467)) (node (lf 12953559227) (lf 68727329366077) (lf 704579) (lf 12953559227)))) (node (node (node (lf 13355835527) (lf 106115490054304) (lf 14167680481138641338432) (lf 737366)) (node (lf 3959660571) (lf 7852499029) (lf 3547567) (lf 3959660571)) (node (lf 58827026554891) (lf 958565) (lf 3375485) (lf 58827026554891)) (node (lf 100617260679318) (lf 1666395641519685682) (lf 131953073193006) (lf 100617260679318))) (node (node (lf 13624270987) (lf 1745101) (lf 3391773) (lf 16107044965)) (node (lf 1279072875734867994) (lf 1777753) (lf 3490135) (lf 1279072875734867994)) (node (lf 166029410254886) (lf 66528037642343) (lf 102264782405656) (lf 166029410254886)) (node (lf 136901614297241) (lf 13724936103172250566740) (lf 136351656640566) (lf 136901614297241))) (node (node (lf 12013756563) (lf 99740291233316286277107722) (lf 3244331) (lf 136355683172466)) (node (lf 352291) (lf 1558295504352788506) (lf 3408231) (lf 352291)) (node (lf 11289668611578869858322) (lf 1630361895557480490) (lf 102265050841116) (lf 11289668611578869858322)) (node (lf 102816283967642) (lf 13872528070710125068344) (lf 12885540928) (lf 102816283967642))) (node (node (lf 5838659591) (lf 925773) (lf 3522871) (lf 5838659591)) (node (lf 127005338427527) (lf 1810649) (lf 3408241) (lf 127005338427527)) (node (lf 2007225) (lf 139104127639757) (lf 704547) (lf 2007225)) (node (lf 16980091067) (lf 14020102025498824769596) (lf 15705071722) (lf 16980091067))))) (node (node (node (node (lf 1204359) (lf 16980091037) (lf 139104597410012) (lf 16644595832)) (node (lf 100065759912082) (lf 63228026216531) (lf 3440955) (lf 100065759912082)) (node (lf 126456052375686) (lf 63229100089443) (lf 3506547) (lf 126456052375686)) (node (lf 1499191) (lf 1974385) (lf 100067235512366) (lf 1499191))) (node (node (lf 204807) (lf 680003) (lf 3326211) (lf 16241279062)) (node (lf 3959644171) (lf 16443449557) (lf 3342661) (lf 3959644171)) (node (lf 129204361715851) (lf 1612345848116297766) (lf 3383707) (lf 129204361715851)) (node (lf 31339772715033) (lf 133605898215603) (lf 105565330604086) (lf 31339772715033))) (node (node (lf 9597698182) (lf 126457260597442) (lf 3490079) (lf 131956831289446)) (node (lf 19193348118) (lf 14564368537) (lf 3473755) (lf 19193348118)) (node (lf 96218677297294) (lf 132506789404873) (lf 10201251864) (lf 96218677297294)) (node (lf 1531963) (lf 16980549875) (lf 12482887738) (lf 1531963))) (node (node (lf 46731190542357) (lf 761933) (lf 3457327) (lf 46731190542357)) (node (lf 1368103) (lf 51133398229021) (lf 3178857) (lf 1368103)) (node (lf 16308986035) (lf 129758144512170) (lf 126454307012636) (lf 16308986035)) (node (lf 33539064438813) (lf 136905574121688) (lf 128655746220096) (lf 33539064438813)))) (node (node (node (lf 1597587) (lf 1441222253865304120) (lf 3129472) (lf 827470)) (node (lf 972865490711134356) (lf 133055135768770) (lf 3350935) (lf 972865490711134356)) (node (lf 1400875) (lf 133606435250403) (lf 3252619) (lf 1400875)) (node (lf 1396146674501828630) (lf 16175169712) (lf 13087653934) (lf 1396146674501828630))) (node (node (lf 5033517067) (lf 1728707) (lf 3482023) (lf 15435874394)) (node (lf 50031738707979) (lf 48934106587207) (lf 3490127) (lf 50031738707979)) (node (lf 128655344099466) (lf 128108608413863) (lf 3506559) (lf 128655344099466)) (node (lf 66524816023577) (lf 1099011914909499570) (lf 12214517814) (lf 66524816023577))) (node (node (lf 5570224147) (lf 15638143177) (lf 3227941) (lf 131957099724906)) (node (lf 2342934) (lf 16711884953) (lf 3244381) (lf 2342934)) (node (lf 16107577518) (lf 131957033582792) (lf 128653061865496) (lf 16107577518)) (node (lf 1414163272303001626) (lf 16712114389) (lf 126456320278586) (lf 1414163272303001626))) (node (node (lf 1237015) (lf 15906611405) (lf 3277107) (lf 1237015)) (node (lf 56628540203047) (lf 12839492372788570325020) (lf 3391851) (lf 56628540203047)) (node (lf 133602945163411) (lf 68727060930667) (lf 136349911810076) (lf 133602945163411)) (node (lf 68723839311917) (lf 1121530463204868280) (lf 138551351017536) (lf 68723839311917)))) (node (node (node (lf 2617434119) (lf 106115557105825) (lf 8658034801) (lf 16241279054)) (node (lf 1269787) (lf 7852433491) (lf 3473729) (lf 1269787)) (node (lf 58826892337163) (lf 827491) (lf 3449251) (lf 58826892337163)) (node (lf 101167352135846) (lf 63228563054643) (lf 11677769774) (lf 101167352135846))) (node (node (lf 13624254603) (lf 1679555) (lf 3457291) (lf 16643981402)) (node (lf 1286173) (lf 1540279456911474710) (lf 3408215) (lf 1286173)) (node (lf 166029410254886) (lf 127558852591782) (lf 10200834072) (lf 166029410254886)) (node (lf 16711622839) (lf 66528306159701) (lf 128655075131446) (lf 16711622839))) (node (node (lf 10403111059) (lf 58829979639883) (lf 3162407) (lf 133057014022256)) (node (lf 12953329821) (lf 1558296054712647754) (lf 3260771) (lf 12953329821)) (node (lf 63225878470707) (lf 1630362445917470794) (lf 138548666662936) (lf 63225878470707)) (node (lf 103366643826858) (lf 66527500640313) (lf 136351925076026) (lf 103366643826858))) (node (node (lf 3691175955) (lf 183623744045126) (lf 3424567) (lf 3691175955)) (node (lf 88859811084653856798556166) (lf 14832738461) (lf 3309933) (lf 88859811084653856798556166)) (node (lf 1466517) (lf 110016824881924623227781164) (lf 12482723875) (lf 1466517)) (node (lf 106115557187741) (lf 68726792364093) (lf 1597526) (lf 106115557187741)))) (node (node (node (lf 11208417415) (lf 106115489988768) (lf 3162371) (lf 827478)) (node (lf 6107144219) (lf 14564368595) (lf 3178821) (lf 6107144219)) (node (lf 58827831861259) (lf 1892455) (lf 3391869) (lf 58827831861259)) (node (lf 1515577) (lf 1666395090623021106) (lf 133052584837166) (lf 1515577))) (node (node (lf 11476885643) (lf 116561924391106) (lf 3359007) (lf 16241279077)) (node (lf 8117414157133615939732) (lf 66526426882133) (lf 3539287) (lf 8117414157133615939732)) (node (lf 97318524510375) (lf 66527500754985) (lf 105563317338136) (lf 97318524510375)) (node (lf 12953526425) (lf 139104933028083) (lf 138550679928886) (lf 12953526425))) (node (node (lf 14161240211) (lf 129206375243915) (lf 3309867) (lf 138554706460786)) (node (lf 417827) (lf 1810525) (lf 3424615) (lf 417827)) (node (lf 11289920813158002606098) (lf 130307900334283) (lf 105563585773596) (lf 11289920813158002606098)) (node (lf 1548349) (lf 13872528070709319761976) (lf 12885606464) (lf 1548349))) (node (node (lf 5838921751) (lf 184725470298188) (lf 3178809) (lf 5838921751)) (node (lf 127005875298439) (lf 1810593) (lf 3482023) (lf 127005875298439)) (node (lf 1548437) (lf 139104396091597) (lf 15435874339) (lf 1548437)) (node (lf 139100906021021) (lf 14020102025498287898684) (lf 16107044931) (lf 139100906021021))))) (node (node (node (node (lf 1597575) (lf 1581121) (lf 139104597409980) (lf 16913031292)) (node (lf 100065759912070) (lf 50033618214931) (lf 3473723) (lf 100065759912070)) (node (lf 3825541159) (lf 106993846205060452603936802) (lf 3539315) (lf 3825541159)) (node (lf 31339772796967) (lf 1657395039200706664) (lf 102266258800686) (lf 31339772796967))) (node (node (lf 1138699) (lf 811075) (lf 3350935) (lf 16643981398)) (node (lf 6107127819) (lf 16443482325) (lf 3342667) (lf 6107127819)) (node (lf 129205167022219) (lf 1612345848116068390) (lf 3408255) (lf 129205167022219)) (node (lf 66524279136297) (lf 134156727894226) (lf 12214362166) (lf 66524279136297))) (node (node (lf 11678113930) (lf 109964519030918) (lf 3522847) (lf 133056342933606)) (node (lf 19193348118) (lf 136903762026649) (lf 3490139) (lf 19193348118)) (node (lf 132504104607919) (lf 136904835915977) (lf 10201284632) (lf 132504104607919)) (node (lf 33539064487979) (lf 16443662549) (lf 12482953274) (lf 33539064487979))) (node (node (lf 10268876947) (lf 893005) (lf 3506479) (lf 10268876947)) (node (lf 30239724216359) (lf 68725718605853) (lf 3260777) (lf 30239724216359)) (node (lf 16308920467) (lf 129758144315562) (lf 128653330300956) (lf 16308920467)) (node (lf 68723570860077) (lf 136905574121656) (lf 131954281152576) (lf 68723570860077)))) (node (node (node (lf 106662426919046) (lf 1441222253865304120) (lf 8658067577) (lf 15435874382)) (node (lf 7969822190145161576596) (lf 116562394103954) (lf 3375425) (lf 7969822190145161576596)) (node (lf 32438747504683) (lf 128658297348290) (lf 3375481) (lf 32438747504683)) (node (lf 1396146674501730326) (lf 16175136944) (lf 11677581358) (lf 1396146674501730326))) (node (node (lf 1197998185629564939) (lf 1859779) (lf 3514795) (lf 15704342618)) (node (lf 102814874558611) (lf 48934106587159) (lf 3211601) (lf 102814874558611)) (node (lf 1053944579064422538) (lf 127558852821190) (lf 3539327) (lf 1053944579064422538)) (node (lf 11511056563710617518104) (lf 133605831098546) (lf 12214550582) (lf 11511056563710617518104))) (node (node (lf 5570256915) (lf 127557845983430) (lf 3260709) (lf 133056611369066)) (node (lf 19193348118) (lf 136903761928345) (lf 3318163) (lf 19193348118)) (node (lf 16107700401) (lf 136355080093896) (lf 131951596797976) (lf 16107700401)) (node (lf 1414163272302936090) (lf 16980549845) (lf 128655343566906) (lf 1414163272302936090))) (node (node (lf 3691192343) (lf 15906480269) (lf 3309875) (lf 3691192343)) (node (lf 56628003266567) (lf 16980353237) (lf 3441003) (lf 56628003266567)) (node (lf 133603213598867) (lf 62129722712109) (lf 138548935098396) (lf 133603213598867)) (node (lf 68723839311901) (lf 2072701) (lf 639043) (lf 68723839311901)))) (node (node (node (lf 10134610055) (lf 106115288670369) (lf 8658034753) (lf 16643981390)) (node (lf 1946378259) (lf 6241853525) (lf 3506497) (lf 1946378259)) (node (lf 32438747488267) (lf 860261) (lf 3187075) (lf 32438747488267)) (node (lf 101167352135830) (lf 1666395641519816786) (lf 126455514972206) (lf 101167352135830))) (node (node (lf 10403045515) (lf 1679561) (lf 3424531) (lf 16912449626)) (node (lf 1279055281468424212) (lf 1540279456911376406) (lf 3424599) (lf 1279055281468424212)) (node (lf 20267261994) (lf 127008761233574) (lf 95667712540696) (lf 20267261994)) (node (lf 106115288719513) (lf 68727329415253) (lf 131953610063926) (lf 106115288719513))) (node (node (lf 12013723795) (lf 50033081278475) (lf 3309863) (lf 136355548954736)) (node (lf 12953329817) (lf 1558296054712647706) (lf 3309923) (lf 12953329817)) (node (lf 63225610002451) (lf 1630362445917470762) (lf 95667980976156) (lf 63225610002451)) (node (lf 103366643826842) (lf 13872528070710125199448) (lf 138550948364346) (lf 103366643826842))) (node (node (lf 5838659603) (lf 647245) (lf 3473719) (lf 5838659603)) (node (lf 100617059360903) (lf 16980353181) (lf 3285391) (lf 100617059360903)) (node (lf 2007219) (lf 139104396091627) (lf 12885426211) (lf 2007219)) (node (lf 139101174472891) (lf 14020102025498824900700) (lf 1597530) (lf 139101174472891)))) (node (node (node (lf 13355901063) (lf 106115221553312) (lf 3187075) (lf 15435874390)) (node (lf 50031738724379) (lf 14832804051) (lf 3195205) (lf 50031738724379)) (node (lf 90067113590792198824411146) (lf 57731273482311) (lf 3416479) (lf 90067113590792198824411146)) (node (lf 35737953558569) (lf 134706483716307) (lf 136351119769646) (lf 35737953558569))) (node (node (lf 13624369291) (lf 1630279) (lf 3408159) (lf 16643981413)) (node (lf 8117414157133615939724) (lf 48934106603545) (lf 3359067) (lf 8117414157133615939724)) (node (lf 96768768688294) (lf 13282160193960349040680) (lf 10201096216) (lf 96768768688294)) (node (lf 16711688377) (lf 136905641320661) (lf 105565599039546) (lf 16711688377))) (node (node (lf 14161436819) (lf 112163810721930) (lf 3359023) (lf 138555109113976)) (node (lf 811043) (lf 68725718605909) (lf 3457383) (lf 811043)) (node (lf 12550856883) (lf 130307900334251) (lf 10469621788) (lf 12550856883)) (node (lf 35738222026797) (lf 136905641238745) (lf 12885639232) (lf 35738222026797))) (node (node (lf 100615582834835) (lf 1728595) (lf 3211577) (lf 100615582834835)) (node (lf 100067236438150) (lf 1777825) (lf 3359091) (lf 100067236438150)) (node (lf 2007229) (lf 131957302051020) (lf 16107044899) (lf 2007229)) (node (lf 12953559197) (lf 139104664527069) (lf 16107724912) (lf 12953559197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c330c5250879 0x199628a84628cc7 0x1494247466789ba 0x19ae05480c88cd3) (w 0x84c24cc4310931 0x84c21784968cdb 0x2540eb4497888a 0x144e28a85128cdf)) (q (w 0x19c610983d90926 0xf5a339c30d065d 0x148c20646758676 0x149429146778866) (w 0x120629284808cf3 0xca433dc42d09bd 0x19e633c850e8cfb 0x1a0633a867f881a))) (q (q (w 0x117a341c50f07b1 0x4ec109845f8cd2 0x8ac11783628d0b 0x1a2621884468d0f) (w 0x4d2345c1230289 0x3dc0cc468d81da 0x5ac0ea468f8102 0x1a4e296840c8d23)) (q (w 0x111c20684310a5d 0x119427e84428d2b 0x1a6603681968d2f 0x4da34dc0a90195) (w 0x5bc007469d8232 0x112428b846a8d3f 0x62a0aec0e302ba 0x78c106446b8346)))) (q (q (q (w 0x19be0ee866e8d43 0x1282351c3770715 0xbac11884cd0a1a 0x12861bb836285d7) (w 0x175a266c6630199 0x16fa331c5ed03ea 0x198e331820303fa 0x3a352c34907c9)) (q (w 0x10cc28d46a78bea 0x1aae27e84aa8d53 0x11d2356c4d10959 0x1aa421e442b8856) (w 0x147428f8490887b 0x12fe29284be8923 0x120a357c42f0911 0x1ace21f86b18a3e))) (q (q (w 0x3a357c6af098d 0x2bc05886b58bee 0x181c00746b78b92 0x1aee2e1800e8d73) (w 0x114c11884270949 0x1afe294840c8d7b 0x1b0617982ef0479 0x4e4361c42d08c9)) (q (w 0x14942384495892a 0x1b1e0c7848f0d8b 0x63c364c42f08f1 0x145425b46cb888a) (w 0xadc367c4410d9b 0x1b4e29284b28da3 0x64236ac42b0881 0x1b5e0aa84450d92))))) (q (q (q (q (w 0x119436cc4fd0a55 0x1b7609c86db881a 0x4e4234c43108d1 0x189a370c4bd0dbf) (w 0x1b8e2ee85ad0346 0x1112372c51f0a39 0x19a425946e7885e 0x1bae36880c68dd3)) (q (w 0x111409c842f08cd 0x1bb624e8230885f 0x109e071842708a5 0xb34229c3bd07d1) (w 0x1bc61e083e88ddf 0x1bce0eb803d03a9 0x11ca37ac1470431 0x6440e686f78d62))) (q (q (w 0x1bee1de83a88df3 0x130237ec30d06c9 0x1c0625a86ff8a3e 0x17aa381c6d50189) (w 0x1962382c413081e 0x312383c64b0686 0x51c32c47098d12 0x10642f5470b8b42)) (q (w 0x1aac221470d882a 0x188c1a1861e8e1f 0x1c4e33d84b88e23 0xfa223ac66508e9) (w 0x10442a7466582fe 0xb3433247158aaa 0x1c5e0db80d70436 0x119421684430199)))) (q (q (q (w 0x119636880cc885b 0x512368c0f90669 0xa14316471981f2 0x19a4291471b8c8e) (w 0x7bc334c40d0422 0x177c14285e88e3b 0x155c0f785a08e3f 0x8a411783368e43)) (q (w 0x125e24b80cc8e47 0x4e2392c5f1001d 0x1344296442d885a 0x332393c4450a5b) (w 0x57c0ea47298d2a 0x5a40cb472b83e6 0x123c109472d80fe 0x145428144338866))) (q (q (w 0xe32398c4850e5f 0x1244107473386d6 0x3b4316449187f6 0x147c23947358b5e) (w 0x13fa39cc5010e6f 0x143c1ee44ff8d52 0x5c40bc81d68d53 0x144637285108e77)) (q (w 0x4ea39ec48f041d 0x4ac0ed447588ea 0x1d0628b841c8e7f 0x1d0e07180010892) (w 0xf62088c1110236 0x7740eb411b8672 0x1d1e28f85008e8b 0x136e280851f09b5)))))) (q (q (q (q (q (w 0x842280c6e70189 0x1d2e0f78749891e 0x107620f841d0001 0xfe220fc6e509f5) (w 0xecc1cd44fb8762 0x10ce21984708e9b 0x11c60d081a30aa5 0x1d3e2ea81190b3d)) (q (w 0x1d462c281a30b11 0xfea218c4310915 0x3b4194448b8766 0xf401f83688ea7) (w 0xe401d83688eab 0x1d660d182128eaf 0xd92354c33b0d51 0xec41cc475b86ee))) (q (q (w 0xec40ee84088ebb 0x1d8637b818a8ebf 0x6323b1c3770809 0x5dc20447658e06) (w 0x1da627e84f08ecf 0x5fc202476b890e 0x5540e6476d8816 0xd643b581ce8edf)) (q (w 0x13b628f84ec8ed7 0xd54281851509dd 0x10c40e544ef872e 0x1dc61a2838a8a07) (w 0x4da3b9c0e50665 0x1862214c42908c2 0xce41ee47758766 0x1de60fb84088eef)))) (q (q (q (w 0x179a3bdc1a90bd5 0x145426e477d84f2 0xecc1f285ea8eff 0xd3c1c547818762) (w 0x1e1623a818e8f07 0x13023c3c2c90479 0x10a424147378e6e 0xf940bd83ea8853)) (q (w 0x1e2616083da8907 0xf923c5c6c509f1 0x1da41ac478d869a 0x1e4636181368f1f) (w 0x8723c9c1030335 0x12723cac21f02f2 0x127611880010e82 0xea23a0c1530e85))) (q (q (w 0x5ac0cd47978606 0x1e6e0b581da8f33 0x73a35ec6bd01c5 0x102a3cec1190852) (w 0x27c2b0479f83ba 0x92412347a18c36 0x1e9613c859a8f47 0x2ea3d3c2a7074d)) (q (w 0x1c406444398872 0x1eae0b583ae8f53 0x10fa0b0c161032d 0x1acc06547ad8a3e) (w 0xf6a3d8c1cd0f5f 0xecc33cc40d0cf2 0x1ed637f85268f67 0x6323dbc40d05aa))))) (q (q (q (q (w 0xa140aa82d70e6e 0x94c12b849c8e6f 0x7bc04e84388f73 0x1ef618683a68f77) (w 0x26c3d486b3039d 0x63436a80cc8f7f 0x1f0e0bc83e88f83 0x1f1620981ef041d)) (q (w 0xf5a3e3c26d0701 0xd523e4c3390762 0xd0c1c747cb86da 0x1f3e068821a8f9b) (w 0x19ac3d6c7ad0981 0x12723e8c0a905b2 0x8f23e9c2870502 0x84a3eac2cb058a))) (q (q (w 0xb0c3c347d7835a 0x95404e82d88f0f 0x1f1e3e3838a8fb3 0x13123edc4f9070d) (w 0x752278c4f109fa 0x3223eec17702fe 0x1c9c06547df8136 0x5dc1d74727881a)) (q (w 0xf1c1d347e1874e 0x5441d547e3861a 0x1b2636484ba8fcb 0xec43f247e7831a) (w 0x143c23c83db031a 0x12cc25d852509a2 0x164412082c1056e 0x6a43f1859700de)))) (q (q (q (w 0x9d2259c5850a6e 0x12a625b85150952 0x1f9613c838f0b35 0x1d9236ac6d50319) (w 0x155c1d5809d02a2 0x2340ce806b0552 0xddc2d0406b8122 0x16243a88496811b)) (q (w 0x1f4162806b01ae 0x12cc2c280090112 0x1ae2c785910b26 0x632044c17107d1) (w 0xc8c19c83e7033a 0x12ec268847909c2 0x125e0a88585056e 0x125c16380730a6d))) (q (q (w 0x22415d85910482 0xefc1d383ab0606 0x166a24bc5970b0a 0x23620a840f011a) (w 0x163c24b859f00d6 0x1b3c066406b8fc6 0x322259c2b5092f 0x1f437547e98d2a)) (q (w 0x1fb603e87e88fd7 0x8c23f7c1270f35 0x1e1c04444a5894a 0x8ec3f8c3bf0756) (w 0xcf407947f38b1a 0x115c18583230652 0x421184cf09ae 0x1374064807b00ee))))))) (q (q (q (q (q (q (w 0x14a424d8515088e 0x164c20680a90a5e 0xe442ca85710b16 0x9042c3802706a6) (w 0x1fcc2cf85910b1e 0x1f8c2cb81850fde 0xf1c1d5433d80d6 0x133c22b47ef82d6)) (q (w 0x408480f30846 0x1ec03b83290646 0x111428a866b09ba 0x1a4c20684d10a52) (w 0x162c2c987ef0b0e 0xc0c0c280270ae2 0x163c120803d06d2 0xcf43f185970b22))) (q (q (w 0x1fc42cf406b80d6 0x163403580f3811a 0x149c206406b8476 0xcf628e851f0213) (w 0xb9c0ee80c10aad 0x146c060c3f707f2 0x23420685230a4a 0xaa4153859f0b42)) (q (w 0xe9c1d883bf0786 0xd401f835d0b26 0x12ea01ac36b00d6 0xadc035c40d0a5a) (w 0xebc1af81da854f 0x1a54335435d8d3e 0x161c2c9807d088b 0xd762c8858d06ba)))) (q (q (q (w 0x16441ae80950fd9 0x1a7c094435d806a 0x3ca296c3af06d2 0xada079c23b0b1a) (w 0x14dc26882c10976 0x184036807f0d26 0x1a7e2c6800f02da 0x90434f80550f25)) (q (w 0xaa42cf85910b1e 0x16140b683ab077e 0xc342cb80f306ba 0x163401a800f0a5a) (w 0x5b42c6825e82db 0x155a01ac0350476 0x7d43e7416d83fa 0x147428f852683eb))) (q (q (w 0xd7619e83f68553 0xf1c28ec1630755 0x14b63dc8274878f 0x12b425d82b9050e) (w 0x161403e869309a2 0x16441208593078e 0x16542b8858b0b1e 0x165c01a80110522)) (q (w 0xf1e0108330806b 0xd63f180f30069 0xc8c20686d909bd 0x12b62cd80f38676) (w 0xa9a25dc4d10975 0x1ec067469f80fa 0x103415483fc8db3 0x1f3e17385568553))))) (q (q (q (q (w 0x7443f1c4310a5d 0x12ac13a47ef881a 0x11ea3f8c52b09fa 0x634297847b8936) (w 0x1cc0d487f3881a 0x1fde0f481cc8feb 0x1fe615b84fd0971 0x10323fdc0d70435)) (q (w 0x7408147f18fe2 0x163a3fec195032e 0xb4c15c47ff84f2 0x111c25b83f70192) (w 0x149424d85150a36 0x1034291852f0a52 0x2a43f7480180fa 0x20042c2816b0b0e))) (q (q (w 0xe9c1b483b1021a 0x1c4153480382a2 0x1e3415d82cd0a6e 0x2016295840c854f) (w 0xe8415380f30b3d 0x166c20888030606 0x1fe426f40f38b2e 0x137e0bd87fc854f)) (q (w 0xeac1d888010b0a 0x163c2c8824101e6 0x166c208826b06d6 0xde42cb837b0b42) (w 0x164c2c68035047a 0x3ce18687e0806b 0x1f40644035806a 0x1e1c150878c8ff3)))) (q (q (q (w 0xcec1914801847a 0xea42cf83031007 0xacc1d882bb0f1a 0x146c25b84dd0182) (w 0x148c29485250a2a 0x17402f8053081a 0x9b4137828f0b42 0xdac2c6823b06f6)) (q (w 0x164c2cd803504fe 0x165c2c8858f0482 0x3063f2858e80a7 0x52a291c3ef0705) (w 0x10240608301042a 0xa7c1a585230b42 0x8f4400829d0542 0x14e01a858d00a6))) (q (q (w 0x167c2d0837b1001 0x166c029808d0822 0xad2029c0350b1a 0x1dc29640c18d9a) (w 0x12dc25582b900f6 0x14a4295851509fa 0xd2e06b83008297 0x163c120814b0819)) (q (w 0x16542b8858b0297 0x16442c9829104fe 0x16340298379047a 0xfa2255c597006a) (w 0x167c2c484b7837e 0xa84255808d0826 0xde42d0823d053a 0xd42c6805306ee)))))) (q (q (q (q (q (w 0x12ae02c819680a7 0x1022291c12906d1 0xa7414f85258f86 0x14ae1bd83bd047a) (w 0xea2296c07d0319 0xc3402f878d8782 0xa3c11d83828fcb 0xd429580530fca)) (q (w 0x84123452b8b1a 0xce43f2c32f0662 0x201e1a8832e9003 0x1f92404c0a9039d) (w 0x14ac2c6880b86a2 0xf92295c053061a 0x97c291480d8686 0x204607f8336901f))) (q (q (w 0x5944078003048e 0xa841d4830d02c6 0x16342958379047a 0xd6029830d006a) (w 0xd9a029c3bd0809 0x1b04029452b84a2 0x203e2c684110b42 0x33228ec3c10a39)) (q (w 0xc8a223c49b088e 0x1c429b449b8606 0x166a40ac2b71027 0x128c11848178ffe) (w 0x206618183a68947 0x101a40dc67f07ad 0x20761de83ab02e6 0x5cc40fc2ff0435)))) (q (q (q (w 0xf040df83ab07d2 0xc0c1e083a69043 0x14a428a84dd0646 0x20842c48413081a) (w 0x163c1c582410672 0xd440e85a10b22 0x161a26ec8170b2e 0x5b6054809d02da)) (q (w 0x205c01a84dd0f05 0x131e26884c689bb 0x166a268c7e30819 0x12b42cb45298d02) (w 0x14a62948596895b 0xd941b1804104bd 0x134626881cc8fc7 0x20762cb88030b35))) (q (q (w 0x12b2410c2ef0809 0x1ed416b44ad8482 0x1b0420247b5881a 0x74e0e981289047) (w 0xe2a26ec0f309b9 0x27416b48258686 0x1034293851f0982 0x209e21f80ca8a4f)) (q (w 0xb5c260c4c10a3e 0x32a414c557013a 0x740ca482b813a 0x10542cf482d832e) (w 0x6e41f4480f901e 0x8f4148814a905f 0x16342ca85710b16 0x165c2c884dd04fe))))) (q (q (q (q (w 0x8bc188414b8b26 0xa3e116828e8523 0x91a122c2290489 0x8ac12f42478452) (w 0xa36116828c84bf 0x482188c2290f45 0x105433a412181b6 0xcfe18b833e8ceb)) (q (w 0x96a1dcc31b0771 0xc5c1a0425b8446 0xd0618d83ba862f 0xdd20adc0dd02b5) (w 0x89414543198632 0x47e06d811e8517 0xc2207ac0d901e9 0x37c183430981be))) (q (q (w 0xc2e06f830a860f 0x44206ec0dd02b9 0x88c3dc411181b6 0xdd611287d282bb) (w 0x21ddc4130e39 0x109400044238846 0x62108000884b 0x142017c435005d)) (q (w 0x11240714051886e 0x10d622580e28843 0x38a21bc44d01c5 0x11440714449889e) (w 0x8c624f823081c7 0x106a206c52f0819 0x147c21d441b8a62 0x14628a80508877)))) (q (q (q (w 0x134a017c4fd005d 0x145c22a444b8a2e 0x113e28b8458889b 0x8c221ac5190869) (w 0x143421b42318a32 0x114627b84d4886f 0x222ac4f709cd 0x13dc224400189ee)) (q (w 0x108e26784228893 0x109222cc4cf0945 0x89c1844425891a 0xc1e11383068613) (w 0xc22185c2270615 0xc541834309862a 0xc2e18a830a860f 0x3a246c22f061d))) (q (q (w 0x17e4007449f845e 0x133e300800e8947 0x1a82269c5fb001d 0x1c4c19144d58826) (w 0xc0c03982b909cf 0x1f8c29b85850482 0xce40e181b90b1e 0x167c2c483e507d2)) (q (w 0x9fc0a5840f0826 0x16842cb8591053a 0x137411e82a11046 0x20720a5c58d006a) (w 0xce41f2859f0f06 0x1dfc15983230576 0xea418186bf0d9a 0x165c26e827f006a)))))))) (q (q (q (q (q (q (q (w 0x13f615e845889ef 0xe7c1b182510fe1 0xa3c02f803509ee 0x90426e814b0476) (w 0xe7e2cb85910b1e 0x19ec19183030f19 0x161403e82b90972 0xe2c19c81030336)) (q (w 0xe7c407859b0f06 0x1402c805f0482 0xd42c8828f0b1e 0x8ec2cb84dd04fe) (w 0x5ec0cb41038296 0xea419b80ff0297 0x1402c805f048e 0x10412f823b051e))) (q (q (w 0x40c18686fd06c6 0x732081c03509ba 0x27c3fb439f8d62 0xa3c02f83a889ef) (w 0x2a43d4450d874e 0x145e06985370a2b 0x1eda28cc6ff0211 0xdf4411451f84aa)) (q (w 0x103c20a85a10b36 0x1bc3e0452f8b1a 0x17e601e812a8a63 0x1c4e00280590f25) (w 0x1cfa38ec0b303ad 0x123a3c1c00900ba 0x19bc16b47a38cee 0x146c37f866f87f6)))) (q (q (q (w 0xd623dbc6770212 0x1b9c34d41c98392 0x6623e9c6930f73 0x1b9c3d447f781ca) (w 0x26c0e6481d8d26 0x20ce03882b49063 0x1c4066483580d6 0xe7e1cf843e906f)) (q (w 0x1e9a41cc09d0ff1 0xa841d747a7853e 0x1f642ab42a18752 0x164c2c782dd05ea) (w 0x20f63c1828e9077 0x163c12082550fe1 0x16642c985970b22 0x103c2cf483f8206))) (q (q (w 0x21061e183bf0b42 0x161c16d86af0399 0x10240ee81f702da 0x103c20b85a10b12) (w 0x1abc044859e8d5f 0x21041d3827f053a 0x8f43d382a102a2 0x163c12a858d061e)) (q (w 0x20fc08185990b26 0x9d438780ca8d5f 0x3542ab809d0e1f 0x163418787e0907f) (w 0x1c0416d48438206 0x161c03e80a90572 0x17c38987830b0a 0x8ec421827f051e))))) (q (q (q (q (w 0x164c12a82410d5e 0x16642cb85910b1e 0xe041c546af8206 0x1e0e1bf88208e27) (w 0x33403d80770849 0x21160f684269087 0x1272423c3bf1019 0x14643ec48498486)) (q (w 0xb7417885571097 0x213e17387d8909b 0x34c2c487d70a6d 0xc04427855701aa) (w 0x42433b86ff091e 0x205c423859f109a 0x163c2c6823d0d5e 0x213608185990b26))) (q (q (w 0xb6c1aa827f1031 0xdac08486ff09da 0xf0c204882102da 0x8f442685a10d82) (w 0x164c2c782550b1a 0xb6240cc1030b32 0x2a40e685a107ea 0x5ac1b585871042)) (q (w 0x1bfc276858506aa 0x54408487f50d62 0xeac29b859f0606 0xb143c382a5074e) (w 0x164c12a8819053a 0x163411e85910b1e 0x1f621fac1030b32 0x206604e87f58982)))) (q (q (q (w 0x2002410c2e71095 0x146441d48018606 0x1c4394483b8b32 0x213606985371097) (w 0x20ec18088210aae 0x16641fa85910b1e 0x109426c483b8206 0x107e20f83f890a3)) (q (w 0x32a429c7a30425 0x83c42ac48f0cc2 0x77404a80be90af 0x21660de821a817f) (w 0x216242dc27f0755 0xb46168885d83fe 0x1c41aa844709e5 0x1f9429b836b0606))) (q (q (w 0xb441a182cd0716 0x9542c882ff0b1a 0x20ec2c788210aae 0x1abc40b83f50476) (w 0xcd2168c1030b32 0x8fc19c844781ca 0x1f434f83dd031e 0x1f721eec5850ea2)) (q (w 0xeac181835b021a 0x1d460b5883d0fc2 0xec41ed81ab01b9 0x44c13f82870756) (w 0x7340e782db02a2 0x1d442c380a903c6 0x143c21583dd030a 0x1afc35886ff09da)))))) (q (q (q (q (q (w 0x16542cf81090cee 0x16242c885990722 0x84405f87a881bb 0xd5427984990d12) (w 0x14dc1b5826f0606 0xd0c166838b0fca 0x155c168858901ba 0x16442c782551042)) (q (w 0xaec40b82ff05f6 0x8ec357858d1076 0x2fe081859907ea 0x73c14981130d79) (w 0x161c16c82db0216 0x7dc0b6867907ae 0x208c20583b103ba 0x15c42c585950b1a))) (q (q (w 0x167c12a82f304c2 0x143c08486ff0d62 0xfd405f85a10cee 0x37608185990b1e) (w 0xdac1aa83031015 0x1abc2c682bb01ba 0x163c08484ed04aa 0x1ea206ec1030b32)) (q (w 0x14dc2ab82d1813a 0xe2a1eec0d701aa 0x3741be88230f92 0x16341ee83010576) (w 0x1b9c2cf859105e6 0x168434986770a1e 0xd5206ec3f5017e 0x116418180e306de)))) (q (q (q (w 0x6ac19c82930fca 0x19e41eb82d905b6 0x208c20583b102da 0x15c42c585950b1a) (w 0x95417982610d5e 0x42427686ff0b3e 0x2fc2d086770a1e 0x40c2cc858f07ea)) (q (w 0x32206ec0dd0b12 0x3740b682db055e 0x42437f85910816 0x1a4c179859b0dce) (w 0x166412a80bf0b42 0x3761fa858f0206 0xc0c3f283390fb5 0x166c06e836b06aa))) (q (q (w 0x13b433b86af0b1a 0x40c2cc82550212 0xf1441140dd8b1e 0x16842c680dd06fa) (w 0x1e5a06ec3f5017e 0x13b40e6835502a2 0x161c3d4843f0d62 0x205a157c1dd03ee)) (q (w 0xbcc06e805306fa 0x2fe05f85a107ea 0x16642cd836d0551 0xaa61a187c681bb) (w 0x30622082c10181 0x164a1b7c1f70815 0x211c2cf40bf817e 0x1684208840f0b36))))) (q (q (q (q (w 0x211a151c2a305de 0x166c2cf83f58586 0xd2a35ec411081e 0x5b415785370faa) (w 0x16642c8858f04aa 0x105c2c4882306d6 0x40c3c183f50b3e 0x168442082a30812)) (q (w 0x2fc2c6823d0d7a 0x167a151c5930d5e 0x16842cd840f0552 0x163413686c1101e) (w 0x2fc15186af0206 0x14bc1e285a08553 0xabe05f82a3081e 0xc0416688370a6d))) (q (q (w 0x13cc2c4868907ba 0xc0c2d083550826 0xe2c3f2836b06fa 0x167c3ff859b0686) (w 0x163c2c98255055e 0x40c2cc858d0b22 0xaa405f82a30d5e 0x40e1b583f6817f)) (q (w 0xb5c151c7010569 0xaa614282c100e2 0xfdc181836b0fc5 0x12fc397851b072e) (w 0x86a157c2d70986 0xa14293434b833a 0xbc42ab82dd0b22 0x16742c6823d0b26)))) (q (q (q (w 0x131c27043f7817e 0x954120832305aa 0x1af63d1820e8a5f 0x1ea43a8c7ad05ad) (w 0x1e0e06b8537013a 0x1d1c3cbc1510735 0x84a3dbc1090f6e 0x6b403882b50dd2)) (q (w 0x34c2c485370582 0x1b3c06346e981aa 0x1f1e04e8726818f 0x1ba637487c98aae) (w 0xa142cf83f70602 0x1d923edc0bf0b3a 0x1f6c2c8476582aa 0x202e40385968fb7))) (q (q (w 0x155a407c3f70601 0x1c40604817813a 0x14dc14283dd0183 0x64007482381ae) (w 0x1a660a886989077 0x20f629b82bb1069 0x8f42c88285058a 0x1f6c05f859d0b1a)) (q (w 0xc0c1d88396858b 0x13a622c84e88fb7 0x210616080710965 0x20061cb880107ad) (w 0x14dc423c0d30f91 0x6b43d9485f8582 0x83c3af83da90c3 0x12f436984990a1e))))))) (q (q (q (q (q (q (w 0x6b443085a11066 0x162442f88470a6e 0xc1a369c2851046 0x1b4c2c8484790a2) (w 0xd543b484b88da7 0x95412083050566 0x9043754851850a 0x8fc120880a90bf)) (q (w 0x218642085369017 0x87a162c2c50b25 0xb0c4074863829a 0x203e2c6823d058a) (w 0x1492432c1790811 0xb9c3c148678792 0x155a434c0d50aae 0x162442685a10776))) (q (q (w 0x16842c8828510d2 0xb1416183f710ce 0x164c407858d047a 0x1fe2162c0bf0b3a) (w 0x21642c443f7812a 0x146c1fd81dd0e42 0xaa416b8537097e 0x155c2d0809d0766)) (q (w 0x163416e82f50d82 0x2fc2ce8285058a 0x27417382d6897f 0x164425f83008e43) (w 0xbd43e444bf8b3e 0x102a3e4c593058a 0x34c430480f82fe 0x155c1738828909b)))) (q (q (q (w 0x167c3e486d29053 0x164c25f80bf0b3a 0x1b4e39784c2897f 0x1afc39785131001) (w 0x206a294c58d0a52 0xecc1bc838b0672 0x90440085968f93 0x1afc3f8872f0a26)) (q (w 0x14a43e4859904aa 0xb142c68591050a 0x16741d982bb0b1e 0xaca294c59f017e) (w 0xc4c35f86cd1016 0x2fc2c6837b06fa 0x16742c88285058a 0xb14179876d017e))) (q (q (w 0x164c2c785290b42 0xd8a25fc4bf0576 0x42c19f452984d2 0x1f2613f82d4867f) (w 0x20061b1825105a9 0x137626e830d04fe 0x1f8a405c17703ad 0x163418684dd046e)) (q (w 0x206e121827489bb 0xf5a430c30d06c5 0xf141d443b98772 0x142419c83b890d3) (w 0x165c184844b065e 0xcfc1ed43b98606 0x8dc1c1433f87ae 0xcc201ac861006a))))) (q (q (q (q (w 0x762284c3370496 0x1f4066486b83ee 0x218413487e290db 0x934351486f861a) (w 0xb2c41a853690e3 0x1ec15c48358576 0xc1c0ac815d0482 0x1bfc1cb839b05b6)) (q (w 0x1afc08486cd0e5e 0xb8c16f845909ae 0x12fc11b80a9055e 0x15c42c585950b1a) (w 0xa142d083b306a6 0x16742cf85910b26 0x95405482da82b3 0x1bfc2c98285055f))) (q (q (w 0x16440ac85990212 0x165a0acc5870b3a 0x78c33444ad895a 0x3fc0a583a890e7) (w 0xa3c010805900be 0x3cc1a285090ce6 0xada0a5c239061a 0xc0429b82bb00e2)) (q (w 0x155c2c4851710b2 0x21d60ee81e903c6 0x205615d82cb1029 0x145c2ab82e70871) (w 0x2a42c888750602 0x95c36c83748873 0xb7416c82d704a6 0x1b3437f88150872)))) (q (q (q (w 0x1afc08486770d12 0x52c2cb8241081a 0x16842b885950152 0x2fc2c985870b22) (w 0x9fc3f0443982b2 0x2a418782db0a2f 0x42437f8713068a 0x163421c859904aa)) (q (w 0x56405f82370b0e 0x9443e4430f8b26 0x13f221cc03501e6 0x9fc15982d504a6) (w 0xc0c18584d70fc2 0x10e42cb84ad0482 0x167c2c5859506a6 0x164c0ac83910b22))) (q (q (w 0x42437f86bf0d9a 0x72416c4439861e 0x166406e825506da 0x164c2c385a10872) (w 0x166c08484ed0dfe 0x2414740dd861e 0x12b401a80f304be 0x16442cf83530616)) (q (w 0xc3c11c82370722 0x165416f845909ae 0x168406e82e30b16 0xd60ac80bf0b26) (w 0x1f2c16d83030a2d 0xd42cc80a904aa 0x166c08486ff09da 0x161c0ac8593061e)))))) (q (q (q (q (q (w 0xb743db40358b42 0x167c426882881bb 0x5720acc591050a 0x37418041c980f6) (w 0xa1425f883502b2 0x167c2ce83b30b26 0x37601a85910b42 0x1eea0acc2410565)) (q (w 0x14dc069855705ce 0xc3e1ee85890fae 0x9fc0b584df0755 0x164434f82b30b0a) (w 0xb5405181c88873 0xe2a0e4c2d70572 0xc8c19c83d30206 0x72413f87e10606))) (q (q (w 0xc0416e8439057a 0x1bfc3728815061e 0x126434486cd0efe 0x103435f81090cee) (w 0x15c42ca85970482 0xd42c885a10b3e 0xd62c980dd017e 0xd41a2814b0e25)) (q (w 0x1e9406e80bf046e 0x3761c18362806b 0x40e10d817d0125 0x155a0a5c37d0ed9) (w 0xd1414841c99056 0xc3e1bb86a30fc6 0xaec16588130569 0xbdc40b82d687a7)))) (q (q (q (w 0x131c1e9830105ba 0xd425f86930976 0x16742c98591050a 0x16442c982850dd2) (w 0x65221cc59f0b3a 0x90c24d44ad82d6 0x5741b183390b2e 0x9441bb86a309ba)) (q (w 0xb642cc8281050e 0x155c04e87d905ae 0x15c42ca82dd05ee 0xd5225fc5930b22) (w 0x9041b582550772 0x20541c585990502 0x924126887107a6 0x13b425f83010576))) (q (q (w 0x1b343bf85130dfe 0xfbc2cf86bf0212 0x2fc2c985910722 0xd63d280350872) (w 0x1f5c29b80d30391 0x1b9c24c83dd0b12 0xd42cf8693081a 0x83a01ac5930b22)) (q (w 0x6e410c41c9833a 0xcbc01080fe8773 0x5c40cc43d38662 0x1dc15c44398336) (w 0x90413a44bf8512 0x137e1a4823c89bb 0x92619782490fc9 0xb1e16782c70479))))) (q (q (q (q (w 0xe2a167c3490905 0x70c1f544fd86f2 0xf2c0fd84088a2f 0x1084227811e8ae3) (w 0x1afc3978396823f 0x16160da83e8889f 0x161e0fc815f03ad 0x1f8c13483cb0ec5)) (q (w 0x162e2c6837706c6 0xb7418083dd0291 0x1b9c2638801071a 0x120c1a182910d26) (w 0xd416782c506f2 0x1e942c9859d050a 0xf2c1f242c58b22 0x120c1a187a487bb))) (q (q (w 0x9042c84595806a 0xc8c19c84828db3 0xc1435f877f0db2 0x16642ce85950b2e) (w 0x562162c035058a 0xb3441e4159850a 0xb1401a8591050a 0x562162c5930b3a)) (q (w 0xf042c2459580d6 0x1b6603780c88b0b 0x9d2374c16b03ad 0x5941d547a584aa) (w 0x19ec19147b78782 0x1ff23ddc4b90606 0xf041f247c982d6 0x9e42cd87d78692)))) (q (q (q (w 0xd416280bf0592 0xb161828322806b 0x7523f1c3cd07d1 0x6e410d480183ee) (w 0x20561ef850c9027 0x86a40bc07d0cd5 0x11b40ad482982fe 0x1d160b58744906b)) (q (w 0x20f6197824d100d 0xe6a426c4bb0a09 0xa1415a48718762 0x21de14282b290eb) (w 0x1c4259c2850965 0x1aa633b86a890f3 0x143201ac0350b1d 0xf2c1f4487b87fe))) (q (q (w 0x21fe1e5840890fb 0x1e0a440c2010815 0x21442cc4783850a 0xaec3c383790b22) (w 0x167c208859b0b1a 0x1012441c36b081e 0xf14204488586f6 0x22261e28406910f)) (q (w 0x73a445c8190b31 0x85c1f5488d8862 0x3543c18556911f 0x1be60aa86f88f07) (w 0x6fc10d816d0f51 0x104420c85a10b12 0x22460ff821a82db 0x9242cb43e387c6))))))))) (q (q (q (q (q (q (q (q (w 0xe2c27e88830626 0x1c842c4855707c6 0x16343c3858f0826 0x5b42cd84b50dfe) (w 0xa1415a84bd0d12 0xaec16480bf0b3a 0x1644166853700e2 0xe2a1f1c03505fe)) (q (w 0x220e1be840507be 0x5b42cd83e30b42 0xa1415a84bd0d12 0x2fc29b859d00e2) (w 0x16341648787059a 0x164417f82fb0576 0x80410e416d806a 0x10240bd821a87c7))) (q (q (w 0x16842c482010b1b 0x5b42cf840f082e 0x164c01a82fb05fe 0x3543e7878282db) (w 0xd24357859d0602 0x1ffc2cd816d0686 0x164c2c884130b12 0x6fc1f54783806a)) (q (w 0x20a641483e88f9f 0x1e0c17e8893837e 0x168420985890f9e 0x9d23c1c16d006a) (w 0xc1419184e10d5a 0x16742c5859904aa 0x165c35782910482 0x163c19c83430692)))) (q (q (q (w 0x166c3c185930b22 0x5b43c183dd0ffe 0x217c1a285968b17 0x1c4160809d017e) (w 0x208c29b85570b3a 0x105c2c480d701aa 0x16442c784150b36 0xd42c5859f0b26)) (q (w 0xe240bd84068a6f 0x14dc100821d0436 0x105c2c4840f0b42 0x162c2cf84150b36) (w 0x5b41804537806a 0x8fc12780be8b2f 0x165c411883f0b3a 0x2204046859904aa))) (q (q (w 0x162420785a102da 0x164c2c8858f082e 0x14dc01a858b0b3e 0x1a8c4458556811b) (w 0x14dc04682dd05ee 0x16842cd858f0b26 0x162c2cf840f082a 0xc344034035806a)) (q (w 0x5b60868136811b 0x16ea127c2790b55 0x48c0ed4537835a 0x162e18683688aaf) (w 0xff22c9c7a309a9 0x117c09b459783d2 0xbd4178823c88bf 0x99e133831885e3))))) (q (q (q (q (w 0xbd60ec817303b5 0x1666152829d074d 0x5122cdc29d051d 0x8142044145825a) (w 0x167e03884648b3b 0x56227ec4fd0f0d 0x752254c2410952 0x9ac12f45a182ca)) (q (w 0x75a357c36906ca 0xe0c430478382de 0x1ffe0b2878c8f9f 0x208e0ec805b03a9) (w 0x122241fc469026d 0x39409c48818a02 0x22560aa83989117 0x63a26dc4db072d))) (q (q (w 0xec40ce83970e72 0x84a39cc3e507d6 0x15c00746c78d8e 0xdc61b883f8912f) (w 0x1d0a363c1a10d8d 0x3e40cc48998262 0x227633684f29137 0xe6a3b0c7610399)) (q (w 0x107c1c3489f82aa 0xfac1f483390762 0x22863a3839a883f 0x101a451c1550315) (w 0xc543a148a582ee 0x1b140c548a7844e 0x6c19b48a9891e 0x14441fc48ab8032)))) (q (q (q (w 0x8c4257827c8a23 0x22be1a4838a915b 0x9ae1b2826b06d1 0x1b7236dc6db0269) (w 0x1f415a46dd81da 0x16662cc850c9163 0x22ce2e2809b0abd 0x22d62e8809b0ad1)) (q (w 0x2262cc80890751 0x32a2ccc4190cb1 0xe0c1b248b78d12 0x140c20648b984d6) (w 0xdc41d450383c6 0x7644118141027e 0x144628883d8806f 0xcda41dc509048d))) (q (q (w 0x9042ee48bb861a 0x5e40ea48bd8bc6 0x230602e83aa917f 0xa3a461c23f066d) (w 0x9bc021429f853e 0x22fe0b888be8087 0x101a3bac7750c29 0x9042d548c5877a)) (q (w 0x232618285b2918f 0xdd2465c1f30435 0xdfa466c25704a6 0x48c35748cf84da) (w 0x7cc45f821a91a3 0x2356091836891a7 0x15a242dc3b110b5 0x23043c148d784f2)))))) (q (q (q (q (q (w 0x101c46784088f07 0x22a6454820c9183 0x225c00b801d0285 0xfa4126834c912f) (w 0xf40eb48cf87ce 0x23660bb817f0fba 0x86219dc33b070d 0x203c3b148db83ee)) (q (w 0x7ec203476386ee 0x10ec05d480f8796 0x237612a82d88177 0x83226dc4db0645) (w 0x4641ab445f88be 0x91c002828e91bf 0xde41a2823c91c3 0x23960dc819491c7))) (q (q (w 0x19f6182867d1009 0x239e2ea82c10a75 0x23a62dd82c10a71 0x194a475c1b907d5) (w 0x5dc0ca48ed84aa 0x13fe27f83f891df 0xe60a18039027d 0x30c20580310085)) (q (w 0x21341ce4031817a 0x1fea021c28510ea 0x93404940bd8386 0x8bc189484d869e) (w 0x346068885c8627 0x229a245c40f0915 0x105419d485d81be 0x1a0620a86808677)))) (q (q (q (w 0x12423d9c40f0f65 0x8cc18744918826 0x107e208841e861f 0x11e02380030091) (w 0x1260428005010d 0xd8c1b2804104bd 0x21e0b78782810b 0x21ca0b7c237061d)) (q (w 0x104c281430f8826 0x1e0e0f086688a07 0x19cc18683c7048d 0x21ce1828324878f) (w 0xcb6010832d0209 0x229e0d882010431 0x23c609f80390259 0xe02479c1b10431))) (q (q (w 0x9041934381846e 0x1864120864a91eb 0xd3e1c0834e91ef 0x6ba1c0c0f9119d) (w 0x4a221ac43508fe 0xd941b180418082 0x1bf4020886088ff 0x21860bf83e68083)) (q (w 0x65247cc2f70811 0x20ec19b48fb82c6 0x23f612a82da9077 0x23fe31283b30c51) (w 0x1c4a480c25506b5 0x1022137c38b04de 0x1540eb471385fa 0x240e2fc81d680ab))))) (q (q (q (q (w 0xe5a482c3770719 0x9e430c4907850a 0x15b417386349213 0x1cac09e82189217) (w 0x4c408f490d83e6 0x16ea016c0db005a 0xfc059411f8766 0x21d201fc82303b2)) (q (w 0x23a42d6482380e2 0x24460918036921f 0x8bc115823501b9 0x8d602e83ae81bb) (w 0x6620edc15f03b5 0x740cb401f803e 0x65a489c16b095a 0x245e00e891582be))) (q (q (w 0x21d248cc1dd03a9 0xb34041491b8582 0x247e142852e923b 0x6521a7c34f071d) (w 0xcf4245492181f2 0x216c1fd4923881e 0x131c28d83fb85ae 0x63242dc6930cee)) (q (w 0x13fc1cc492582aa 0x249e0df83e689ff 0x104c0f1815509fd 0x24a60fd81d689ff) (w 0x16aa24ac4950419 0xf9a495c60f01da 0x158a496c4070712 0x32c34d892f8136)))) (q (q (q (w 0x247e182891e9263 0xf4a496c92d0431 0xf2c49649338686 0x1cbc220492d8402) (w 0xef41f349358732 0x1dae08c876a926f 0x18b2274c4e9062d 0x2a44974939860a)) (q (w 0x24b60df892c925f 0x151249dc2550fa1 0x74249ec07d00de 0x16d237bc18d0dee) (w 0x50249fc5a30232 0x4b60018019025a 0x4124a0c09d0ab5 0x171a096c101025a))) (q (q (w 0x16b24a1c53b00e2 0x251649e853900e2 0x251e09b86970d35 0x21e24a4c2010435) (w 0x3b436d494b8582 0x16ec0768648929b 0x251e08c8946929f 0x1b624a8c07d031d)) (q (w 0xa409049538136 0x38a090c1cb039a 0x3a4aac31b020e 0x740bf88d900aa) (w 0x5dc0bd8195032e 0x1e463c8844292af 0x5b24acc7ad0e41 0xa1444f495b8d86))))))) (q (q (q (q (q (q (w 0xf6419088a2913f 0x19dc206850f08f6 0x164e209859292bb 0x257e20c84170cad) (w 0x214a4b0c36d11bd 0x8b43f049638346 0x5ac1d54965845e 0x16b44a2876492cf)) (q (w 0x3f404081988ecb 0x48407080f492d3 0x24940aa88a3002a 0x186a070c4810d8a) (w 0x69c213496b8d36 0xf6647f83d892db 0x8f24b7c0af0d4d 0x23fc44a49718a12))) (q (q (w 0x22ac41d48958c4a 0x25d6054861a92e7 0x20224bbc0a50839 0x424404c61b0d62) (w 0x25ee1a183e692f3 0xe324bec2cd07d1 0x104c4bc497f91c6 0x25e608685dd03c6)) (q (w 0xe3a4c0c30f0bb9 0xc744c1c6230e22 0x2236446840c930b 0xfe24bcc9790b8d) (w 0x1b8c2c9433d867a 0xb3437849878bba 0x6740d085451313 0xec419e498b8b26)))) (q (q (q (w 0x16b44c58986931b 0x11ec45149878bba 0x115c22e80e09317 0x5403a80290846) (w 0x62c49281cb039a 0x1cf40aa86c50902 0x78c209857b0be6 0xc844c5852081c3)) (q (w 0x23fc28883f909fe 0x104c1f786270dc6 0x16b431285dd03c6 0xb1c4c683e88643) (w 0x164c0ce81a10a8a 0x9ac1b2836b0642 0x16b42fa861f0522 0xc862ee81e30826))) (q (q (w 0x16b431280e10bb9 0xe64398812081c3 0xd9421b830308b6 0x146c1fc836b06e6) (w 0xfa438883b10cee 0x6842a282cd07d6 0x3840ce86e3033e 0x15ec30e8321063a)) (q (w 0x18842ee81e30826 0x261c2d6862502aa 0xdac41240e18266 0x164c3c686e28243) (w 0xc861a985dd091a 0x107a21bc9450191 0xb341f5871106da 0x67437181a10a8a))))) (q (q (q (q (w 0xc8420fc31d0b26 0x3842ee81e30b5a 0xedc258828a8643 0x2a41cc839d0892) (w 0x13443a381130142 0x78c20981090a06 0x187c1828593033e 0x5542ee857b0c3a)) (q (w 0xc8420f85ad0c4a 0x78c2d6897901c2 0x1a6a070c5c70bba 0x78c20987490cc2) (w 0x7343dc84888227 0x2a4268428b8152 0xa8414743218c36 0x51c10e441f875e))) (q (q (w 0xfea22bc0d50c46 0x4121fdc6e50dfe 0x4fc3e680198032 0x189c31181470282) (w 0x4343e9840f0822 0x1a6c21f86b1039e 0x104422b41058152 0x7740f485610fa6)) (q (w 0x171c070861b020a 0xbfc0bf87c281c3 0x86a082c6f5043e 0x22040e7445781aa) (w 0x117613c860888b7 0x186a258c3c1096d 0x6843e044ff85ce 0x144603c841c8a07)))) (q (q (q (w 0x123c24089750399 0x104c07081510422 0x14862ee85c703c6 0xe7e4ba839f0191) (w 0xe7a2c9c1710435 0x3544a2859303ba 0x3840a885c701a2 0x26c3d8439f8a42)) (q (w 0xe7c2b081e90a43 0x38607081510b8e 0xe7e0b981710de9 0x188a398c3b10235) (w 0xf1447c473d88ba 0x18a410280e10c52 0x100c1c6474981c2 0x1c4e1e287128f1b))) (q (q (w 0x189c3d8c41712c5 0x10141c489370f73 0x177417e87c3878a 0x8420a7c179029e) (w 0x2156311841910aa 0x18a42d6814f0e25 0xb2c049414f81c2 0x5e42fa87c30d82)) (q (w 0x10643c1471382fa 0x53c38987c38c46 0x18a42ee87490ac2 0x53e2e385ad01c2) (w 0x188430487f50c35 0x102420382dd06ee 0x53c39e809b078a 0x1d242b080e10c52)))))) (q (q (q (q (q (w 0x105c206414f8b8e 0x5e445b86f10c4e 0x17d4202837d0faa 0x26c2ee80e10c52) (w 0xe32389c5c70ac2 0x38431487130802 0x215407086290f1a 0x15840f0809b029e)) (q (w 0x1c4e2e385dd0e92 0x1bec1a189050919 0x1bee0ce86e3126e 0xddc478880d0259) (w 0x189c1de88c5059a 0x177437d8857082e 0x1c4c3e180e10c52 0x15840f0809b029e))) (q (q (w 0x4b62ee85c70e92 0x123c330866b0c35 0x6840ee820b029f 0x53c10946fb8b5a) (w 0x10241de8627082e 0x68431482f70df6 0x1984062414f8b5a 0x78404d820b091e)) (q (w 0x16b40d0814f0ac2 0x3842e38545128a 0x312096c5dd025a 0x2ec21f414f812a) (w 0x189c16683008177 0xa541a0420b882e 0x1a4c373896a852b 0x171c2ee80d30416)))) (q (q (q (w 0xd0637380ca8417 0x82c2b081e10a41 0x4b431281550bba 0x1d9a37dc5c70b5a) (w 0x34c180471382e6 0x82c29085608e7b 0x82e37d81510b8e 0x1bec10581dd0ecd)) (q (w 0x1892105c0e10c52 0x171c0a88155025a 0x2514281412d8b5a 0x82c2ee85450b5a) (w 0xa2c30d420b825a 0x140e1a4838e8517 0x784290c2f70ac1 0x4b410585dd0516))) (q (q (w 0x4b607086290b8e 0x82e0ce86ef0dc5 0x1512145c3bd0811 0x6740d4821b01ae) (w 0x1bee0de87fa8ddf 0x1bbc06a87a10ec9 0xf1410d86250df6 0x16b4100840902f6)) (q (w 0x38431485c70c4e 0x1e843934749825a 0x51c311841505ee 0xbf41f147658c4e) (w 0x18a42e387490eca 0x21fa1f1c12d01c2 0x1ac43b747498402 0x18a43a483e28ecb))))) (q (q (q (q (w 0x12da3a4c12d01c2 0x17d436082c90796 0xf8c09680e10c52 0xdac27d40e18e92) (w 0x18a2096c6fd0112 0xc921f1c5c71302 0x9b411e4317862e 0x4b6186812c896f)) (q (w 0x1f0208dc5130235 0xe241e944fb928a 0x62a3a4c30d0082 0x18823b3c1a701ce) (w 0x54c3f7478d8d3a 0x39c42e47a18142 0x2940f3813b01d6 0x11a43d087ef0396))) (q (q (w 0x2172052c40d0862 0x6440d3807500f2 0x103423d80ed12ba 0x39c45141a782aa) (w 0xc1c26c896d084e 0x15ec30e8353034e 0x43c08b840d08f6 0x25da052c155014a)) (q (w 0x13f41f540a18142 0x25d42078726834f 0x144603a85108f43 0x171c31487a10c4d) (w 0x25140e189888f43 0x119c3e1c6e7019e 0xc923fac975026e 0xce4185c4d70616)))) (q (q (q (w 0x187c16685170846 0x4b44a280790312 0x1b9c28d877f019e 0x17cc34986770d7e) (w 0x18841c885ad0af6 0x3ac0738740825b 0x4e43fdc10f022e 0x16b42bd861d0be6)) (q (w 0x7343e1848890ab 0xc2c38847c392ea 0xb3428b84230672 0x1b9c067894500f2) (w 0x118c23384110efe 0x54c3fd8855025a 0x15ec30e85f30f86 0x4344ba83910b5a))) (q (q (w 0x242096c119022e 0x1b44a282cd0386 0x187c3a489828123 0x64420880ed0c46) (w 0x1104373842b0d26 0x158406a8091019e 0x16b409681e9038e 0x1fd408c862112ea)) (q (w 0x171c31483e30f42 0x742048c0e10b22 0x16b40aa89750852 0x1cbc44a40cf8c4a) (w 0x103c31286bf014a 0x2512052c8ff0c52 0xd2c492412d817a 0x158406a85ad025a)))))))) (q (q (q (q (q (q (q (w 0x10ac0e681dd03d2 0x32c21f84410d62 0x18940aa862912ea 0x18842d680a50c4e) (w 0x2442c880cf0232 0x2461f180e10b8e 0xc1a052c1bf0435 0xa541ce40cf8896)) (q (w 0x142c183812d8732 0x54e21084270896 0xc341d487310661 0x11aa185c78d052b) (w 0xcee076833b0f16 0x186a1a5c47508d5 0xe1c3114429815a 0xcc43ad836b0672))) (q (q (w 0x16421c3c30d0dfa 0x103423480e10276 0x5440c3830a88c7 0x1fba185c0e50c3e) (w 0xe1c310447592ea 0xc2c23a810d0232 0x144c20684690c3e 0x39433b84f90d7e)) (q (w 0xe1e20b84948617 0x71c342447581da 0x125623a80ed082e 0xdac1bb833b0c45) (w 0x464346433b8816 0x11dc361833b0c42 0x158417b849508d6 0x3b423a81dd03c2)))) (q (q (q (w 0x177437183868677 0xe1e07085910c4e 0x17cc1c387fb08bd 0x1b8c20b857b0c3a) (w 0x3842c886270bba 0x1d0a1c3c5c70b5a 0x72c0258117021e 0x1b14240818d039a)) (q (w 0x18742f9820d091e 0x22a407380eb0af6 0x17743718387082e 0x16b407085910c4e) (w 0x39423143878b8e 0xc341bd823d0a12 0x187c0e384170bea 0x164431386e30676))) (q (q (w 0x10241e1840b01c2 0x17740f0856105ee 0x554312838703ba 0x117e04885c70b5a) (w 0x237a231c4170d09 0x10842258309113a 0x117c310846301ce 0x5540e3840b06d6)) (q (w 0xcec20b857b0c3a 0x3842c886270dc6 0xbdc0ef81dd0b5a 0x171c1c381e10ac2) (w 0x25c222fc0910bba 0x141a1e1c30d0786 0xf0c31283990cda 0x39c210844b060e))))) (q (q (q (q (w 0x15ec30e834b01ca 0x188430f84170bea 0x144421043c38762 0x10cc3b3818d08c7) (w 0x10241bd83c3022e 0x18742f986210816 0xbdc19d84170af6 0x12c21484228677)) (q (w 0x15ec2f987f30fde 0xd2c07580e701c6 0x158422f833b0232 0xe1c0ee81df03c2) (w 0x18742ee86e3082e 0x16442d685c70af6 0x38e313809101c2 0x77e09d880908c1))) (q (q (w 0x3b430f867f0529 0x21a214ac62501ca 0x189436e861f061a 0x804444433b8b5a) (w 0xcec310434b86ee 0xcee2d6815502a2 0x116a0efc11903bd 0x4640ef818912ea)) (q (w 0xcee2d6833b03bf 0x188c1a581df0c41 0x554312833b082a 0xa5436d41df8b5a) (w 0x16b41a58623082a 0x3b418542958c4a 0x16b44a287848617 0x1f4219dc1dd0df6)))) (q (q (q (w 0x186c0f2874104b2 0x17cc16e82f70ac2 0x624443857b0c3a 0x188419d80eb01ce) (w 0x77c0ee81c7052a 0x55431281510c4e 0x80437741898b5a 0x16b42e38189038f)) (q (w 0x189c04880e10b22 0x80437d418981c6 0x10ac0c6894503bf 0xa562d681cb090a) (w 0xd2c31184150641 0x71c14a81190c42 0x11ec20642958b5a 0x16b4185818a8643))) (q (q (w 0x251437b418b8642 0x188408c85ad12ea 0x1054311834b0df6 0x1bbc14a81dd0316) (w 0x16b42e3829503ba 0x189c04880e10b22 0x1d0a0c5c18901c6 0x1d408b810f0ece)) (q (w 0x1fcc3f7847b00f2 0x43c2314075881a 0x63409b8079822e 0x39c361842b022f) (w 0x1dbc3b08487090a 0x15ec2d6862512ea 0x1d7214ac5f30c3a 0x1d6c203830b8606)))))) (q (q (q (q (q (w 0x43408c862106ee 0xc86358874703a2 0x11842398767022d 0x188c14a81dd0642) (w 0x17cc4ba8075082a 0x189c2d6857b0c3a 0x1fa203ac5910c4a 0x18742f987ef00f2)) (q (w 0x71c31340798af6 0x38c0c4818b00ea 0x24407085ad0b8e 0x784290828a80eb) (w 0x7044be40e383ba 0x11e40c74117877a 0x32422d86e70ff6 0x18742f98117128a))) (q (q (w 0x38c4ba85ad0af6 0x68410585448313 0x25120c5c5dd0b5a 0x1214215818d022e) (w 0x38c0c58189039a 0x38e2ee85ad12ea 0x228c05480e700f1 0x554206847b0c36)) (q (w 0xc2c40641178b5a 0x1cbc30f87110662 0x1d8424280e501da 0x55416689750ede) (w 0x55427d41898c46 0xc84413418b8b5a 0x62c4ba818903ba 0x55408b84190c46)))) (q (q (q (w 0x55403c41178b5a 0x1e64ba85ad0c4a 0x1e410487af0edd 0x189408b819f12ea) (w 0x16442d685c701c6 0x177403a809101c2 0x38e0e1897c80f3 0x1e1c17982010515)) (q (w 0x2442fa81bf08a6 0x2f208bc07900ea 0x122437384370402 0x6264ba85ad0ede) (w 0x1d1c361869d02a5 0x158421f844303ca 0x15ec30e80d50192 0x6740d280ed0436))) (q (q (w 0x251438189250322 0x6240ee80bd0a8a 0x5541e883ef12ea 0x1e408b86250b5a) (w 0x3842c885c700ea 0xc3441d40758122 0x65401c889680f3 0x101a048c0f91136)) (q (w 0xe72070c17b02f2 0x1fc3534117860a 0x62e07283268313 0x6360b981790329) (w 0x71e30d87d30b8d 0x8262ee8627082e 0xfa41f583c909bd 0x17d41be8787036a))))) (q (q (q (q (w 0x1b0417d86a48417 0x188c10583cb080a 0x1d42fa81c70832 0x71e10483e30bba) (w 0x6e41a181470ff9 0x33434b813a8413 0x88411282b88277 0x1f436a87f88417)) (q (w 0xa56186826a844b 0x222185c2410ea5 0xc42190c3a3074a 0x7cc37a43118036) (w 0xd2e344882a8677 0x1c821c3c86d0b79 0x14dc29c43a3850a 0x1dec29e43c388e2))) (q (q (w 0x7041f443c988e2 0x1b3c43a43e38796 0x195c1bb86508853 0x7ae0f584268867) (w 0x75221bc1b3032d 0x1df42ed445f9206 0x11ae12a870e88c7 0x11c62b4809d0c61)) (q (w 0x10da23ac1f91015 0x544268447982be 0x3940ce81988903 0x125609c8213090f) (w 0x244c20f86f3093d 0x1f42d744df82d6 0x28c24e44f98c36 0x137e39684de893b)))) (q (q (q (w 0xcba27dc6611055 0x117a288c22f0452 0x2c44b7452182ca 0x14de05485a28163) (w 0x157a336c74f0ca1 0x5ac21b467f9056 0x1bcc416800e8d0b 0x1a763c880ca8d2f)) (q (w 0x1252243c48709a9 0x1bc224ac49908d2 0x3b447a46c58382 0xca612083288dab) (w 0x1bbe005800d0945 0x1bde308836d0c25 0xe7237ec1f90abd 0x1572381c155050a))) (q (q (w 0xf041f346638cc6 0x23611b808c8e5b 0xb6a398c0e51185 0x21ca12cc0a704b2) (w 0xd2c264474181da 0x5cc0bf83a88697 0x1d260f988588e87 0x32a3a7c20110b1)) (q (w 0x1d9421f47538136 0x20b403f800e8ebb 0x1bcc0594761832e 0x544400476583ae) (w 0x1dee0da887c8ecf 0x1e162a188b30f51 0x15ba3c5c0e511f5 0x1bdc1fe478d9056))))))) (q (q (q (q (q (q (w 0x9042cf43fd8c32 0x175c08c86528f43 0x1f0e04e85c88f5f 0x1fc0b047ef8ab6) (w 0x5861a188ea80ff 0x1fce3ef866b0ac5 0x8621aec36d06b9 0x9408847f583e6)) (q (w 0x202606c89548ff7 0x1d6202ac05700a9 0x6c44864057882e 0x202e0d889488eb3) (w 0x21562aa88f70b3d 0x232a42bc22d074d 0x239c2e348598362 0x217604f856e8b8f))) (q (q (w 0x18da439c0711235 0x145431b478d8f1a 0xf9a28ac5550bae 0x6e40b9817f0412) (w 0x82e10585f290fb 0x220631082c10a99 0x22262b2809f0c59 0x3a063c09d018d)) (q (w 0x441a489582d2 0x20d604d87a88003 0x1c8e07c87230121 0x18a21a7c34f0719) (w 0x225e160885590aa 0x1e5244ec1b10435 0x22a601a88a3828e 0x20c222bc1ff08ad)))) (q (q (q (w 0x1b4394483183d2 0x22460d888909167 0x22de2e4882b0ab5 0x752063c0c71235) (w 0x111430548c3827a 0x23f42ed48c58b8a 0x45a473c5e50bbe 0x6b43c44117850a)) (q (w 0x23ae08e81ce8f13 0x176a02fc05f0955 0x16c11a44ab917a 0x8d6182890080b7) (w 0x165a46ec4c111b9 0x182c2af85c505ce 0x10bc06245978dee 0x43448c83f8818b))) (q (q (w 0x93e12785b6885f 0x211a47ac3770109 0xf242d24847844e 0x105420786588793) (w 0x217642e863691f3 0x23ee20784110cad 0x165e2cb84110c25 0x292481c0a905ad)) (q (w 0x120442d490d83fe 0x216e1e0880c8903 0x1202489c5191205 0x179a48cc1e9013e) (w 0x197a4aac4110826 0x9543e548f991f2 0x1c344af85e68f97 0x1b2e36580c88bcf))))) (q (q (q (q (w 0x184a386c6b303a1 0x18c24aec617082a 0x17b24afc635082a 0x1c16382865f082e) (w 0x23e21a5c34b0e41 0x1f6432948f991f6 0x1aa24b1c6190ade 0x150c30785ab0352)) (q (w 0x27436c46a98c2e 0x25ae2a9856d0b76 0x1e962ed87a50bc9 0x25b631b84130bbd) (w 0x16aa4b7c7210abd 0x75a4b8c6170f62 0x2bc007497582ca 0x2be34886e9007a))) (q (q (w 0x186430886f706ad 0x25542cc85ec92ef 0x1bfc372866e8b33 0x1b1e03786c68cdf) (w 0x20662ae88190bc9 0x6f60fb81bd0de9 0x65a3bac7750c2d 0x20824aac15f117e)) (q (w 0x220c3c348218826 0x25e6076842c9107 0xf724c0c7090991 0x8f24c1c2c90692) (w 0x1db4300837d10ce 0x1baa433c6010d82 0x220c433498780e2 0x219e30089830d82)))) (q (q (q (w 0xe3c1898217034d 0x8fc3238343065e 0x1854300859f10be 0x17a406b855100e2) (w 0x69e433865d0826 0x197415687210c65 0x18f401288cc855b 0x1c415c86150b02)) (q (w 0xab413a86330d9a 0x17a406b85510c2a 0xab6433865d0826 0xab40d3809d0c65) (w 0x110422186ff0d56 0x154403880cd087e 0x197420985e901ae 0x15420d3c62510ce))) (q (q (w 0x224c15d82cd130e 0x17a431286150482 0xab6433865d0826 0x23741f584fd0c9d) (w 0xab43238343037e 0x180431982e7013a 0x197420985e90c2a 0x24320d3c1a710ce)) (q (w 0x17a40d3856b01aa 0x69e433865d0826 0x145a156c1bf0fc5 0x27c3ce4517859a) (w 0x191e11788568c03 0x14c1de837d047a 0x12340b8897a8fc7 0x1cc153485786f2)))))) (q (q (q (q (q (w 0x14f42d285e30646 0x104c42a42a78956 0x5940b18075054e 0xb243f182cd0576) (w 0xcc1b342a78606 0x8c24f825d04e2 0x59c08080470092 0x914153814702c6)) (q (w 0x20941c5848d0672 0xe9c3c38857071a 0x191c16682c90756 0x90441b854a8047) (w 0x24ac1b3825104ea 0x1aac09b8139021a 0x12f425c84690d12 0x25e43884033856a))) (q (q (w 0x2fc4a280330b5a 0xaec1c281470412 0x1772019c2cd0592 0xaca023c6290826) (w 0x23dc32580bf89ce 0x12ac05f85e28203 0xcc02381010826 0x13f41bc8339071a)) (q (w 0x1e1c18182bb091a 0xd5412a896c8067 0x1cc15a84b90ed2 0x17942ed85a5017f) (w 0x2fc30c41018a7a 0x104c32985550b7a 0x249c0da80470202 0xd0c4bd830d06d6)))) (q (q (q (w 0xc0c1d28033104a 0xb243f182cd0576 0x8e011827f0c8e 0xce2de84130b49) (w 0x155205fc7e70569 0x178a080c53d0826 0x20da104c64b0826 0x97625e82458d12)) (q (w 0x1762011c0230a19 0x7a138c6070826 0xf04011401f8042 0xa9e1e086468047) (w 0x139e2818349111d 0xde41c682170de1 0xc0415384e7047a 0x139e1e0850c854f))) (q (q (w 0xa9c273885b0919 0x1a943f142a78046 0x104c2ed4503877a 0x9fc15c46a58c32) (w 0x5c40e083ab128a 0x138425d87e3836a 0x138618182410646 0xfa428682090672)) (q (w 0x11c1e0880d07ca 0x8c15385030d4a 0xcc0dd81008047 0xae2019c07d00e2) (w 0x9fc0198101892e 0x82412084e1074e 0xa2a153c0470d4a 0xab4153449782f2))))) (q (q (w 0xf9419c83f5092e 0x8c16183bf07d2 0xfa2153c1a70047 0xbe43d383bf09c2) (w 0xfd63f183e885f3 0x104c2f287d90ab9 0xfd224bc6a512c6 0x104c3c643f58782)) (q (w 0x131434486ab0f4a 0x9044b684970992 0x125e02386a50412 0x125c1b187bb07e9) (w 0xb7417c826d04d2 0x11c35282090482 0x8f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602532670644250820614),(12,126456052375695),(15,109413756493959),(17,1121529914053066881),(22,30225912776728251994562600),(23,1914070526381473803),(24,9335043396579886342292),(25,76171513979063187301654551),(26,1425454),(27,7158183480145401471146),(28,96768768655499),(31,914334090999971996),(32,8966180598543021457582),(33,34760233285634986286137366),(35,41875732788924539744161903705641197672),(36,12215058583),(40,127242468005662085500534803),(41,1139547611231781084),(42,103366643605651),(43,175929981149239),(45,133605830647955),(47,116010826260627),(53,2809984),(58,12483739734),(60,1094503917570801798),(63,101167351931027),(66,129758144512204),(67,1099011912359174291),(68,136905574211810),(70,74962367014719950362878150),(72,8523269561548874842287),(80,14351864159359312551942),(82,136902151209120),(87,73449401725068868234485894),(88,842259452384034902),(93,1292583674616979482),(94,136902151209113),(95,26599578134316626766872598),(96,1292599619347955737),(98,25841073602582),(99,36574249204354882524618774),(103,213862125977699),(104,12953297049),(110,138554573152451),(112,16980476089),(113,136905573802137),(121,133606435250386),(122,10847144907794660253702),(128,47834259308566),(129,972883634733449369),(130,9187564022332774547631),(132,3408000),(136,264949393987743655112111964166),(137,68725584175163),(139,111829881547431942942285874),(141,15533207919153485086776),(143,9150404784419448447030),(144,136905372786797),(150,112443752373287390525800498),(157,25841342136342),(162,8633913992245169733770),(165,139104395952333),(167,19194404886),(169,503638508511097502809358322311511610294306),(172,103367400792108542938767439),(173,1378133375436873746),(174,247615514018881117781284241414),(176,9187564043225643098295),(182,20268277807),(183,1139543762806857929),(196,6752197464743073595478),(197,1612380482799722566),(198,12685074598),(211,1121529364296507506),(222,9335137974922652278937),(227,12886425686),(228,1441253594174595132),(233,851278747542053002),(237,102816619511962),(239,16980123801),(245,123616354697178088592392221),(250,869297544769020057),(261,22951780374),(274,391843957598208026),(280,1769969634775760962),(282,109412029908202684592807978),(290,29058850841),(291,13423403142),(292,1044962122311344322),(295,16107618358),(300,1558304301049856011),(301,12175328519691929477130),(302,23019053081),(303,13691871370),(307,1639378441600868396),(309,129207784546474),(311,1135039612953886861),(312,138551552901249),(325,1139547611231649980),(326,16242082003),(327,14228807826),(328,16242229475),(330,1094503917571121322),(335,14832787602),(336,133605831123122),(337,1562797455048327190),(339,1121528813131407474),(340,36574249208860685067567129),(342,136903694917825),(343,12765628834200420999227),(354,13208386729564038815814),(355,1121515617918664857),(359,136905372664009),(360,1288079527045734425),(373,30226576990133590396780572),(376,121509458231453),(378,12550750362),(387,194620672491619),(388,194621209362531),(389,108202661326189092844003375),(391,8389140539),(392,14564253839),(393,16242262243),(395,891425031574052344718489354278),(396,13429788193594314162220),(400,136905506840755),(404,13208332681419566997542),(406,128106460790951),(413,1085473625619234991),(414,576529479565672508),(415,931039717589282765553613455448),(416,3514394),(421,68725584314397),(423,9298276038364058402992),(430,4722929496602325114972),(439,1139540462862344379),(440,114852675792886373519163437),(442,247615514129579597171806781446),(448,75264635363083714307678375),(451,1288168044107890775),(463,132504104624303),(465,12765709912188457246749),(476,1121502422705299632),(477,8389140509),(481,1116992773347090489),(483,1094503917638443208),(484,9150449851754151936057),(489,1044962122311057582),(492,931007080798042347317307818040),(494,139104932921560),(497,139104932790425),(507,157240565358647),(509,8458366497383761163934009743867930),(510,940910601039015798629649203260),(518,3539072),(525,14905550244087023403072),(526,14351864145614343323654),(527,133605830836370),(528,1747451633954258978),(529,14942159955973048975366),(530,15089733908562725388294),(531,1842027226129039394),(532,10588949062300115591190),(533,3449143),(534,3154427926),(535,940890953706573412557417971755),(536,3547451),(537,9335169524304802873450),(538,247607352773361932021327478808),(539,100617260572822),(540,12282282134),(541,3416349),(542,3121439),(546,70374851567638),(547,127558852591655),(548,1805998429110075426),(549,3187043),(550,3186983),(551,576524531696156754),(552,3285347),(553,1139547611231617208),(554,3285353),(555,12953518237),(556,1824012830304206914),(557,270248416054034454),(558,925782),(559,1053945679448522926),(561,16107700288),(562,48384350666774),(564,3547439),(565,481935193209880602),(568,131951865233435),(570,134702725046426),(572,102816619372694),(573,3547447),(575,1062978719843827886),(576,601677549331022881359477039130),(577,16712007896),(579,96720817753109979617255463),(581,14020088512500852293692),(582,15705358563),(584,4612208486566060326968),(586,15975704609036243050543),(588,3547457),(589,1612413468148555846),(590,2028466290842563395867442206031878),(591,124804368777350),(592,1139543212648317130),(593,1035908187906162790),(594,1837523629186318402),(596,34760417753075723381891146),(597,126456722677824),(598,1094477526137757862),(600,136905506881729),(601,517963990832963606),(603,1067474621950394562),(605,3514711),(607,1540294300318351379),(608,2842650),(611,3514715),(614,2629654),(615,1089951383434608754),(616,576493741612089370),(617,1053922586415644778),(618,1441220604597854264),(621,35063091988392191936053318),(622,1504258906229694538),(623,8965964399369474465945),(627,136905506963668),(628,297139463225707137219013656616),(630,3416427),(631,35063092006408789468790858),(632,2974043),(635,11585118278274758623261),(636,12214550551),(637,27716706333),(638,9187564045425740292290),(639,68725718564893),(640,28789915670),(644,127008761258150),(646,134156727894228),(648,15571148995),(649,3449209),(650,10552672619532743835735),(651,136904768495769),(652,2842752),(654,136905506832567),(655,4722848418613416312911),(656,1094503364929478830),(657,8670987639222433071242),(658,1139547611298758872),(659,576511335945879581),(660,1062978719844114637),(661,129758144053323),(662,1396163716999209010),(663,2170475350252355925755882562535503),(664,30790016974873),(667,837769592356388891),(683,1058448728716075162),(696,139104932823227),(706,136905506881719),(707,102816619405466),(709,1094503917571096746),(710,1139531664957341856),(713,106115490013344),(714,38689869442725882091987023),(715,114856808354489730037948494),(716,138554572800129),(717,14564352146),(718,139104597278877),(719,48384350666777),(720,133603280773290),(739,1116994972370542650),(755,136355549544577),(764,128654538793115),(768,3948013092329243402269),(803,16376553667),(816,3383583),(817,7084400972808057208860),(818,136903694721208),(819,2941231),(820,8590467132),(821,157236270161942),(822,9150639005139001606187),(823,8458227848099361201356415248851026),(824,4722911482203211309112),(825,1094503917638443206),(826,13872496542763753201752),(827,3383424),(828,576527280542253112),(829,3481959),(830,4722884455657577693222),(831,157240632500302),(832,544999334170386520),(833,15200693644017212915768),(834,1094477526070403222),(835,15839617219),(836,3547423),(837,1058448728514674830),(838,1360143716006092842),(839,828762948495417479),(840,1094478076094898346),(841,3506304),(842,2351232),(843,58639839069355527435075730),(844,101167351095319),(845,19193880635),(846,3154460698),(847,576509136654090295),(848,11806492736650255753272),(849,139104396075240),(851,80273610948694),(852,614087779435475917877476524110),(853,3481935),(854,3514703),(855,129207784259722),(856,3416379),(857,2580767),(858,80273610948698),(859,707150362641645626),(860,1134987379708313724),(861,837749804301860922),(862,70373106745400),(863,3440768),(864,139103053611202),(865,3481903),(866,136905506881689),(867,576496490122625049),(868,2810167),(869,252231818252861462),(870,3449175),(871,2810143),(872,1044962120432017583),(873,3039579),(874,108202698242195238399959087),(875,10588949044705714552854),(876,157233853972505),(877,70371898638374),(878,70375656841263),(879,29058523174),(880,23018725414),(881,1116998272918667321),(882,3416445),(883,3514655),(884,1094478076094898330),(885,396364600662245398),(886,1747451636638908482),(887,126456924520550),(888,136905506881720),(889,103366643826827),(890,1085473625686343855),(891,1080992561818869838),(892,34758831188952051053969430),(893,12953551001),(894,103916398821404),(895,3416411),(896,2842967),(897,111829881506892948957519927),(898,138555109671041),(899,9298280537558256320614),(900,29058351126),(901,9298028305192797995054),(902,1292565532004139034),(903,43435675926554),(904,1121524407836917846),(905,16980345011),(906,1135039057694302232),(907,136902151168153),(908,1040432130981970062),(909,1089997560506671187),(910,6936818042712114741386),(911,1089976668779077696),(912,1558314196654506013),(913,1040432681274704047),(914,80273610948686),(915,1048602),(916,1048598),(917,106115422937258),(918,136905507012792),(919,3449203),(920,127008760193063),(921,16174678125),(922,1035927975893524519),(923,2332704912893443004169322554933270),(924,5050894460773731803735194545209366),(925,12550873242),(926,120960775856281),(927,8633918497494601515146),(928,108203104088588605979025455),(929,16309305533),(930,1094477526070411325),(931,3416435),(932,106115422748825),(933,1855553423609962525),(934,13651153631026661179442),(935,139101174235289),(936,1292583676697788442),(937,19193618461),(938,129207784136843),(939,129207784038539),(940,869297544702058663),(941,1139543212648317098),(942,10588949045255738941466),(943,139102985822269),(944,7158165463548002771082),(945,139104396075228),(946,846779546229506194),(947,1139516821147566131),(948,3481963),(949,32644945066126123295170586),(950,16980476124),(951,11585073225236054728730),(952,132506990731465),(953,1044962122311188519),(954,1135043461780512846),(955,13873000952519625211960),(956,1139544860908855483),(957,139104932790455),(958,131954280882240),(959,3449191),(960,70125667395848190443806784),(961,70373106737181),(962,10552375365464662663246),(963,136903761952962),(964,113643749955257344492838937),(965,133603012304935),(967,1914089222441615402),(968,19260629034),(969,8486326530506415587462),(970,12953452704),(971,1666430276203339858),(972,1094477526070509718),(973,1094477526070542490),(974,481918149437284378),(975,139104060407869),(976,463919145969901593),(977,2629760),(980,157236001456153),(981,1094498968359362743),(982,2842911),(983,9298212957725321977899),(984,8120705079),(985,563016481593032760),(986,576511335945879578),(987,136905506832571),(988,136345213739063),(990,1099011915513651410),(991,3210003717241516040217),(992,30790016974870),(993,102258473934875),(994,1441220604597829661),(995,8590680093),(996,8966153550553824026798),(997,109412398870107956041179215),(998,136905372786864),(999,76171292834334579537576138),(1000,414381198463688726),(1001,8590680123),(1002,119310703411353),(1003,1121529914053034185),(1004,12765628834750780792861),(1005,1666466567536140370),(1006,16443203754),(1007,157234122432534),(1008,16309305554),(1010,1044962122311205058),(1012,8590147606),(1013,396364600662482970),(1014,70374583099418),(1015,102265050841115),(1016,70374046384198),(1017,157240632238102),(1018,106115422945456),(1019,101167351906343),(1020,157236001693722),(1021,264949393987743655112112021522),(1022,1035929081647349934),(1023,136905506963643),(1024,1139516821147631786),(1025,13208413754460270772294),(1026,3473536),(1027,9150666051479267770566),(1028,1819518574713471015),(1029,139101174423712),(1030,1121530463808970968),(1031,139104932954299),(1032,8523413684433464967302),(1033,1121502422705299616),(1034,9187573051525080752340),(1035,1288079527045980215),(1036,70729244699792236700360768),(1037,1504250109599760391),(1038,70374582861849),(1039,119309965164728),(1040,4612167953620597743645),(1041,12618090910408166268953),(1042,136905372827879),(1043,3407898),(1044,1121515067424571552),(1045,19193880605),(1046,101167352135815),(1047,1121530462130938039),(1048,1414199006430904349),(1049,1540279456911474713),(1050,1288077326143430681),(1051,19193847833),(1052,1288079527045947421),(1053,127008760971398),(1054,9150666051479267909830),(1055,29058523178),(1056,66526292623385),(1057,15090724729621026455562),(1058,123617277192009961460531234),(1059,32040297801453765893636102),(1060,16617114724944771795730637837180223498),(1061,8590647321),(1062,74961998034774437586477204),(1063,12765709907790410670109),(1064,284758853980834210783664201807),(1065,8590467128),(1068,106115422937248),(1069,1121529914053157080),(1070,1134992876326314011),(1071,3800425643785433858070),(1072,136904768463032),(1073,1080970025790455968),(1074,139104597278905),(1076,139104530219186),(1077,1139516821147566234),(1078,19193847863),(1079,8966180598543021744322),(1080,1666466560019677234),(1081,12618117945200271351833),(1082,12618090910408166268950),(1083,12618090910408166268998),(1084,517963990832963609),(1085,9335147006313780453588),(1086,9187564022333110149297),(1087,139104932823228),(1088,1053925883809448025),(1090,1139544861915709645),(1091,139104530170044),(1092,1035913683047768091),(1093,20268245039),(1094,576493741612023834),(1096,106115154313373),(1098,7158178974346951868550),(1099,76170812822610865602355225),(1100,2028404386888058061867123749240838),(1101,1040432681274695830),(1102,106115490046112),(1103,111829918476942290041921591),(1104,1878064824006098994),(1105,132504104591520),(1106,139104060145843),(1107,139101174423728),(1108,132504104468526),(1109,127008760782983),(1110,4132521078658400092226),(1111,136905372827849),(1112,1540279456911474743),(1113,1237120),(1114,1080966175620202523),(1115,157242646298682),(1116,1135039063265132714),(1117,1094503917571063974),(1118,1035933472713662528),(1119,12550873258),(1120,1139544862251368636),(1121,6936818042713524265127),(1122,102263171956758),(1123,819711762869313590),(1124,8486321992267675230262),(1125,106115422945440),(1126,247615514129579598823825883142),(1127,1121530463741853880),(1128,1058470169796796554),(1129,106115422830752),(1130,1058470170803527855),(1131,131951864963100),(1132,16443203723),(1133,1139516821147680944),(1134,481935743771074586),(1135,13355929156955920621615),(1136,116562394153159),(1137,72846525446946367144100034),(1138,1121502422369714342),(1139,12766200846878434131994),(1140,9150404799260976144438),(1141,11585037196439035527179),(1142,9298212923638247186507),(1143,134702523932838),(1144,1053944579198673062),(1145,106115490046128),(1146,1139543212648317132),(1147,1135033558256771143),(1148,138555110064257),(1149,136355549028477),(1150,12765628834200420999194),(1151,1135040155125456982),(1152,13355924648408021327914),(1153,1558296054712647739),(1154,139104396075184),(1155,13651113095330339184727),(1156,16912449649),(1157,1116978477884440669),(1159,1116992773347287094),(1160,8670843516337842946223),(1161,576511335945879611),(1162,102816686727318),(1163,842274297670328455),(1164,73446966471072129072193565),(1165,103367622207080622914215958),(1166,1121515614361501830),(1167,284758551638698843234070356047),(1168,1040432681274720431),(1169,563016481593065532),(1170,11437499272096421175318),(1172,139100771729562),(1173,1035927975088218151),(1174,139104932995265),(1175,10469466139),(1176,19194413115),(1177,9187564043226314096814),(1178,1292596872448065586),(1179,1139547611231748280),(1180,1035891143395270746),(1181,3948017612972643278870),(1182,10200997911),(1183,8633913996085943459883),(1184,837755298705260571),(1185,102264782405655),(1186,12215058455),(1187,58829979476015),(1188,139101174431904),(1189,544998782938046489),(1190,576517380843626538),(1191,9150620988537844391975),(1192,1396163716999208998),(1193,1288061932712206361),(1194,102816619511958),(1195,134703195054263),(1196,1292601818639646749),(1197,28522668079),(1198,136355549028430),(1199,136355549028442),(1200,109412398870107956040917039),(1202,1990851),(1203,1099011913835569335),(1204,1040432681274515591),(1205,86447346507247450219020379),(1207,12765849529274463830094),(1208,136351656296513),(1209,127008760971407),(1210,133603280773274),(1211,109417084915129649931599914),(1213,1121530463808970936),(1214,136905573728409),(1215,72846451650961772264308912),(1216,23286988822),(1218,1121523312620339286),(1219,396364600662245401),(1220,136905506619545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084361,get4 s2084361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf941c583bf096d 0xce41a180468413 0xbec3eb82f10412 0x11e13882a7034e) (w 0xae2104c77f0935 0x1e1c3eb426d8d9e 0xef432382f30d82 0xf941a486c085f3)) (q (w 0xbe4258804687eb 0xa9c17d81a7054e 0xa9e1208464834f 0x58441781770ff9) (w 0x6fc19d41618372 0xcee17f83e885f3 0xcea24bc4fd07d9 0x640a0449b82fe))) (q (q (w 0x6fc0824019827e 0x182c142896e820b 0x1bd225bc6090c32 0xbfc0dc81610936) (w 0x1ac43b785af02c3 0x151c41a81e9087e 0x24bc49685630c6e 0x138606a80d7034e)) (q (w 0x140e064866b1281 0x8fc40687db065d 0x1b3443a82b90576 0x140c21f84410e8e) (w 0x35c1a18161128a 0x191e0d3828501aa 0x23dc12087210ac9 0xae4335c285096e)))) (q (q (q (w 0x10fc22086ff0d9a 0x24b414286470a06 0x1722323c0d5034e 0x10c427b44e189c2) (w 0x65c39081510992 0x1c40dc85330aaa 0x191c03689451286 0x35c06a84e1050a)) (q (w 0x1d2270c92d034e 0x1520b0c4e102c2 0x239448b808303e6 0x13860dc815f032e) (w 0xd40ea810d0d39 0x6041468061012a 0x138402483e9055a 0x5840d3839101ae))) (q (q (w 0x236438e404985fe 0x35402482ff07d2 0x5dc19d404982c2 0xa144ac40498092) (w 0x7cc02440619072 0x412024c1bf02c2 0xd2a024c049028e 0x18c42b48623050a)) (q (w 0x6fc3fa41058822 0x16dc030862282c3 0x18620886310ad2 0x1952146c2ff0961) (w 0x1c2a030c41100c2 0xbf403085711212 0x12406a8161051a 0x9e432a40618266))))) (q (q (q (q (w 0x6d447783e882c3 0xab63c880cc851b 0xd2e00180090105 0xa400a81071131) (w 0x32c09c81370096 0x8443448469019a 0xb6200ac4990426 0x7743344029919a)) (q (w 0x1a7643a85de8c8f 0x1a9611f86d11179 0x1ed2367c0f9066d 0xbcc205470b850a) (w 0x9b4064471d810a 0x64439882b884db 0xd2398c42b0d9a 0x1a24168478d826e))) (q (q (w 0x55404d82248f23 0x1e9e0aa82248f4b 0x21d418188690bd1 0x130c3b486cd06aa) (w 0xcbc45e47bb898a 0x1b2415b47d7847e 0xae418187d68fb7 0xc0c1aa85e48fc7)) (q (w 0x14343de88cd06d6 0x12ac1218053077a 0x21d415b827f0bd2 0x110427686cd056a) (w 0x17742bb85e1087e 0x198a029c5db0bbe 0xb6a331c0a9013a 0xeac3dd85e9050a)))) (q (q (q (w 0x1c420481730cc6 0x8f429e82a5053a 0xdac1be82550faa 0x1764482838d0bca) (w 0xaec2ed85df0bba 0x1db214ec3ef05f6 0x93417d829d0712 0xd8c12884a8849b)) (q (w 0xc8c18285e506f2 0xa4415984b90cf6 0x8c14285e30956 0x1c1402383430f0e) (w 0x177c2ee85d9049a 0xbec15d83390bb6 0x814168855c8047 0x102429e807100a6))) (q (q (w 0x16641ef82cd0586 0xaec17d80230bce 0x1492011c5df0bba 0xa416b424d8796) (w 0x1b2c21f80f10dfe 0xfa2078c94505a2 0x21214ec3cb01c2 0x32c40c84410412)) (q (w 0x177c2ae809d0bb6 0xbcc1a285e30956 0x1db416e82f70d82 0x82623183390bb2) (w 0x143433d82c50bd1 0x178c255848d098a 0xffc2ae83450fb2 0xb7417b82ef0d82)))))) (q (q (q (q (q (w 0xce42ed85df0bb2 0x118c10483770bca 0x1a2440b85a4854b 0x239c2c484c90122) (w 0xaac2df827f0ed6 0x7740bc817d03f6 0xd1411e83cf0812 0x17742ec870f0956)) (q (w 0x9541c4837d06d6 0x176c2ef83770bca 0x8c2318209054a 0x82623a84088123) (w 0x27433185bf0aba 0xa9404880950152 0x11d2048c5df07de 0x177c05485bf012a))) (q (q (w 0xaae39d83e8854b 0x25405485bf054a 0x24438285df0046 0x11c142826c854b) (w 0xd0c25585df0bba 0xb1623180910e0a 0x14f40698069011d 0xb1403680710066)) (q (w 0x1c1401185dd054a 0x1fdc2d240238122 0x1b403e8033064e 0x27426282c50cf6) (w 0x12ac011855d0e42 0x11c1a182850bc6 0x118c04885ed0e0a 0x8e2ef85dd0672)))) (q (q (q (w 0xfac1cb80330fc5 0xb4429e82cd0f02 0x130c34486cd0e5e 0xb9c14282d70992) (w 0x17b42cc8705008e 0x8c2ed85df0bba 0x141c3c8853c811f 0xec42d283970376)) (q (w 0x2212048c3e50e72 0x24417d878707c2 0x17742ec83910626 0x176c3eb83030bbe) (w 0x8c11f833501ca 0xaec15140918956 0xef433983e511ce 0x8c2ee80910bd2))) (q (q (w 0x246255823f011e 0x17a41de81710755 0x1774048827f050a 0x1baa048c08f0bbe) (w 0x2441ee85dd0576 0x2462ae808f0046 0x1f429e81bb0b49 0x2462ee809100e2)) (q (w 0x1cda151c0230715 0x16942f485bf00fa 0x4340d9850d117e 0xd541ac853d0606) (w 0x1314344876905a2 0xb7417782d90992 0x9540bc817b0812 0xa8c1b583770bca))))) (q (q (q (q (w 0x17740ce80910bce 0x157404785db0bbe 0xc0c3eb82748123 0x1314355876906aa) (w 0xdac01182dd05b2 0xa8c1bb85e504aa 0x176c2ef855d011e 0xae438088e6854b)) (q (w 0x1d0c2f48285058b 0x16243528921091a 0x7740fd85bf0ed6 0x9541b580230bba) (w 0x176c2ef83770bca 0x1c4c048819700da 0x157404782a3054a 0xa143eb82c4866b))) (q (q (w 0xf14162c5e90626 0x65c03683350812 0x8c2ed85df0bba 0xa9438983770122) (w 0xcd62ae808f0546 0x176c2ef82c50bb9 0x13c41aa42c58046 0x21a413f830311ce)) (q (w 0x1f416283c50756 0xa9438983350b4a 0xdac1bb85e504aa 0x176c2ef85dd0546) (w 0xb42152c55d011e 0xb0c29e807100a6 0xfac15d82fb059a 0x23c04882a50bce)))) (q (q (q (w 0x8c2ef85dd0aba 0x23e1e583e680a7 0x93417b83e110c9 0x14c17b8023011e) (w 0x1f40cb85a4811f 0xf140bd82c500da 0xddc10287130812 0xbdc04785e70546)) (q (w 0x30a047c0530bba 0x13f40bf818104de 0xf9c048c2ff05f6 0x5ec1f240c387d6) (w 0x30c01982c509fa 0x166438280470722 0x17742ec8053011e 0x1cec06140538046))) (q (q (w 0x8c2ec85990e0a 0x157405485bf012a 0x8e2ef8053013a 0x8c17b82050411) (w 0x2a404e85bf0aba 0x8e2ef8053012a 0x34c2a980710201 0xcbc124823f0602)) (q (w 0x13bc1828649068a 0x95411e82850626 0x185c0a5865b06a6 0x189c21986570c6a) (w 0xf2c1e283cf0c0a 0x8141b584090762 0x106420b82f70eda 0x130416d40538046))))))) (q (q (q (q (q (q (w 0xf1432d8285011f 0x185c12a809d0c4e 0xb6c08e83748187 0xb9435886ff039e) (w 0x1c3c46e843f0486 0x47612a809d0196 0x10240ee81fb0baa 0x189c3b684330186)) (q (w 0x30e31f85830c2e 0x1f44086852b0ca1 0x154c03887bf1276 0xe2c3b885d5109a) (w 0x5e4201817d03f6 0x19420a5c2dd03ba 0x90414284db060a 0xce4324865b02de))) (q (q (w 0xe2c3b883b1078a 0x60630b8635080e 0x52c0c088dd0865 0x30c16e86c105fa) (w 0x27430b86270c0a 0x106420b856d0c6a 0x52e2b881c68187 0x23a0c0c7ad05b5)) (q (w 0x932047c28504aa 0x8262f881cf8f0e 0x73a124c5f7039d 0x824124808f0bf6) (w 0xdf41bb84030296 0x8c02980c3034e 0x1db417d829c839f 0x8c02980c304df)))) (q (q (q (w 0x73c04e8248853b 0x30c14e837d0806 0x15920e7c02300a6 0x5e415d897b10a2) (w 0x100c2008567049a 0x1584137836b06ee 0x69c0e7855f0ac6 0x73e01180530186)) (q (w 0x134a137c3050a5d 0x17c438e86ef123e 0x2c00685f50bee 0x1b041488339000e) (w 0xb7445788250716 0x17ea005c3910816 0xce41a486c104de 0xb7417d83ff07ca))) (q (q (w 0x23a137c28506ee 0x21fc061408f813a 0x190c0478564853b 0xbec1ff826f101a) (w 0x69c0058377053a 0xf2c1fa408f8186 0x9be2fa87870296 0x1e1c10483ff07e9)) (q (w 0x922104c37d0be2 0x17dc3c383cb07ea 0xdf41378209011e 0x30c0d381cf0016) (w 0x16da005c0530046 0xf8c0da854f01e2 0x674311863b0afe 0xf941f483470c8a))))) (q (q (q (q (w 0xb7417d83ff0d82 0x23e30985ff0c62 0x9fc18183a70ca9 0x1b3416d835510ea) (w 0x110412a86ff09da 0x1c4168864d087e 0xb343c3854f06f6 0x17fc318824d0576)) (q (w 0xf2c1b586230c26 0xd8c326408f811e 0xe5c12882550606 0x209c37f874705b6) (w 0xec41de8655050a 0x77405d80ca8187 0x30c202840705ba 0x18c43098623011e))) (q (q (w 0x2c23885690bce 0x2e011841900a6 0x14e1a184fd1019 0xae415d803307d1) (w 0x14c325866b02b2 0x11c14282710c32 0x18a438284190cb2 0x8c209800b0c6e)) (q (w 0xb3c1e6823c8067 0xc0c1b183790f0e 0x194c01983b1072e 0x1b3416d825104aa) (w 0x10fc22086ff0e8e 0x11c14282710c32 0x18a438284190cb2 0x8c209800b0c6e)))) (q (q (q (w 0x1cf42aa40338196 0xb3c178862900e2 0x104c20c86590e0a 0x14e00582710046) (w 0x23dc1818707065d 0x9b41cb823f0482 0x14c064843f0e8e 0x196402382850c32)) (q (w 0x18dc31487050832 0xcc01184130016 0x2ec1ef80908177 0x106432c82710762) (w 0x2c38280230826 0x10a43d440918066 0xaec166855500e2 0x14c47b826c8177))) (q (q (w 0xcc04880bb101a 0x106432c8047050a 0x2c31b86290e0a 0xaaa019c0230826) (w 0x15bc04a870508ea 0xcc05485d7013a 0x2c01184130c6e 0xb3443c85548067)) (q (w 0x1c1402380330576 0x2c32c86290c6e 0x2e01184130832 0x20e2011c1390069) (w 0x32a019c09d0302 0xd0c2884047926a 0x2461e183c880a7 0x17ea05dc155017d)))))) (q (q (q (q (q (w 0x1dc436040bf8d0e 0x56628887e481e3 0x15840c0c8370a65 0x82604a80ca839f) (w 0x1ca211ec9450e51 0xa1415c42498016 0x9c603e872884df 0xa763f985030b91)) (q (w 0x18641b5879f1119 0xa8e4b088df0232 0x21ea152c2f10601 0xaae186886f05de) (w 0x1dd414287970cdd 0x16aa162c6190c2a 0x1c403e85430d0a 0x111c4a842ef80da))) (q (q (w 0xb042d586a90352 0x20ca19ac6170a86 0xbbc30a43458582 0x171420e86ed076a) (w 0x18341a080a9014e 0x185c30585790bde 0xad403d807704f6 0x66444580348683)) (q (w 0x19e4307819d1136 0xd0440286c30d02 0x1b445885ab0c2e 0x1ac3498609056a) (w 0x19a40d581ea8683 0x183413d84a510a6 0x182415e85790bde 0x176c069855f0c2e)))) (q (q (q (w 0xd0415d830101ae 0x9ee04a874483d7 0x1ed4334872f058a 0x157a162c6bf0212) (w 0x182c16282f70a4e 0x1712162c2dd0c12 0x25c21a0c60b1226 0xb1616e8341058a)) (q (w 0xbf417d81b70205 0x40c13885aa8207 0x7ac30482c50bb6 0x6de17e87488207) (w 0x25c40ce81dd09bd 0x6dc2ed88530cd2 0x257408182850c2a 0x6de30586090c26))) (q (q (w 0x1b9c30582f70cfd 0x3442ed41eb8d26 0x2464240855f03c6 0x171405481eb0c32) (w 0xa1430a82dd036e 0x184c4ae85430206 0x1c620dbc60b0c12 0x4342c786d10622)) (q (w 0x18444bb83510546 0x16ac401860f01e6 0xc0c462807d0562 0x34c18082cb0fc2) (w 0xa1430a827f0c2e 0x182430985430206 0x182c2e280a9036e 0x42427686bf0efe))))) (q (q (q (q (w 0xb9c48c41eb92ba 0x18640f5855f0547 0x150c08182850c2a 0x182c304861312ba) (w 0x20ac30541eb8b8a 0x60a162c6930dce 0xf143898069040a 0x32403e85ab0366)) (q (w 0x1b9c0f582c50abe 0x18542e286930152 0x25742a18103050a 0x6dc30586090c26) (w 0x6de3d885da8307 0x19a43f4827b0b55 0xbbc3a485db036e 0xa1430a861701a6))) (q (q (w 0x40e30586090206 0x60c08187c70abd 0x257430586130a86 0xc3433a860e8207) (w 0x60e4b387ab0762 0x6de305809d1039 0x60c0ee81fd07f9 0x257430b86130dd2)) (q (w 0xcd40d487768307 0x185411f81830b56 0x246c15b827f05a6 0x10ac3728095068a) (w 0x4243f484bb0a26 0x6dc2af86930d7e 0x22c1608071118a 0x182430586130206)))) (q (q (q (w 0x1402081c95d0c2e 0xbfc1f541838152 0x7ae2088618836f 0x6ec005881d0a85) (w 0xb241a6427b8372 0x227c0c18504858b 0x60e304860b0b8a 0x67413d87a70b55)) (q (w 0x544438897c84f7 0x1b403881970a86 0x40c35f88c50e5e 0x182c3048615050a) (w 0x1dec17f880a8597 0x2c208861905a7 0xb2e08186130596 0x104419d89490c31))) (q (q (w 0x60c46283b10016 0x184c16585ab00fa 0x9ec30a81030c12 0x2a408186090c2a) (w 0x2a0c1c60b0b8a 0xb2e081827b837e 0x40c0dc81c30479 0xa2c30c42ef8596)) (q (w 0xa2e10786a103ba 0x1ea42d581bb0a85 0xbdc2af43118ff2 0x1a8414581e10c32) (w 0xc44330848f041e 0x182417785db033a 0x182c2e280a90206 0x18220f0c1830596)))))))) (q (q (q (q (q (q (q (w 0x182c2e280a9103a 0x1e1421e8596841f 0x8040ff830d0c32 0x233c161821b0a1a) (w 0x18241e084b10676 0x26240f081830206 0xa2e0f081830206 0x83e145800b041d)) (q (w 0x12042af82dd0e79 0xef430c81e30546 0x83c2a1897d059a 0x182c2e280a90206) (w 0x176c00581e10306 0x1ea42a141838516 0xb340e483ea83c3 0x72441b85428393))) (q (q (w 0x182420686890932 0x83e42586088393 0x40c10785170a85 0xb340e083ea841f) (w 0x5440d0852c8517 0x25437481d70b56 0x77414585430f52 0x11ec10785db0392)) (q (w 0x60c081840d0d12 0x24dc30c41c98c12 0x184c0e484110596 0x207c1f541c98206) (w 0x18640fb81bf041f 0x150a145c00b0822 0xaec166887500e2 0x1a4c25d84830597)))) (q (q (q (w 0x184c0e486150516 0x60c08186090c16 0x1ae03582ca8393 0x60a145c42f12ed) (w 0x1bf2177c1030f6e 0x75c25e868905a2 0x166c1d2805d056a 0x60c30582ef04fe)) (q (w 0xb342a180710576 0xa2a177c6090206 0x1bdc08484ed0dca 0xa2e30986190822) (w 0x1f42c7814f0aad 0x39425685ab1256 0x1afc344877f064a 0xa2c186860f081a))) (q (q (w 0xec41d086190822 0x184c17783e908a6 0x72418183390206 0x20520a7c6090306) (w 0xefc273428b8586 0x7240a7828b07d2 0x2540f0414f8206 0x77418081d701a6)) (q (w 0xe6c1fc82dd02a2 0xb2c1f483b106ba 0x1b9437384bb096e 0x42434986ff0e8e) (w 0x184c30c84110dee 0x185414281830206 0x18443058609029e 0x7241e581028393))))) (q (q (q (q (w 0xa2e005869283c3 0xbec16587790976 0x40c0e481e107d2 0x53c30a860b0306) (w 0x22143c341c98c12 0x7861e583e905f6 0x1b9c1fb42cb8be2 0x255c34981d70b56)) (q (w 0x10442f8817f02ee 0x18240e482cb0c32 0x60e08186130306 0x10440c1806b07d1) (w 0x40c30982cb0c32 0x18240a786150c16 0x214c2ed406b8392 0x40c0ce81bf0016))) (q (q (w 0x16c20f406b80d6 0x103407286de80b7 0x53e00587268207 0x42200ac0150819) (w 0x96424e41839142 0x1bfc17182df05b6 0x1fc4084851f0486 0x5cc1d541c984aa)) (q (w 0xc54227425982fe 0x37c1ad42cb8636 0x8840e442ef81b6 0xbbc14287f10596) (w 0x72612a810909da 0x602165c0d51121 0x17c041418181ae 0x65c41687170a3a)))) (q (q (q (w 0x2c109405f82c6 0xc463c7880485df 0x1512192c17910c1 0x6740d083eb059a) (w 0xd060df872c866b 0xcf61b684110679 0x544221895b1001 0x25140d48531019a)) (q (w 0x1d431385ad0a8a 0x16c0eb43458b22 0x103202dc1650e86 0x23021a3c10d107e) (w 0x1ec42d643498796 0x7ec3ee840686bb 0xdee091875a86db 0xd661ac82550c35))) (q (q (w 0x188430488050ed2 0x17d401b810d06f6 0x51c10c80e106d6 0x188c1ae85dd03ee) (w 0xd621d0c07508ba 0x1824066843f09da 0xdc086837b0c42 0xdac0fb81470bea)) (q (w 0x7dc10c80e1128a 0x188c0058147037a 0x6f61d0807508ba 0x4341ab836b101d) (w 0x151416383ec86b3 0x1d41ac8018858f 0x24b400588050ed2 0xb1a1acc45d0c46)))))) (q (q (q (q (q (w 0x6740d0837d0712 0xd6410983cb101e 0x187c1828677091e 0x18842d685f500ea) (w 0x188c49685dd0016 0xbec40642c788ba 0x24b4163814b0796 0x18941bd81bd0c4e)) (q (w 0x52e22e862300ea 0x6fc00586c70bb9 0xf9c0e0854501ca 0x6f631383430662) (w 0x5fc0bb88c3071d 0xcc42d68075037a 0x117431186270686 0x7063d885dc837b))) (q (q (w 0x117431185ad028e 0x17743718670858f 0xdee33b868286b3 0xdea1acc3d106b1) (w 0xd640f986f5033a 0x23fc163838f0672 0x188c03a81bd081e 0x6f60a5862908ba)) (q (w 0xd3a1bdc1470031 0x1d40a3837b0246 0x7041e8845d0c46 0x7060de814b0b5a) (w 0x22fc3ee8389092d 0xc5a1bdc5f506ca 0x21141cc84eb030e 0x19a433d872f033e)))) (q (q (q (w 0xc1440286bf10a6 0x187c2bd861d0c42 0xc5c091837a862f 0xc5a1bec6270c46) (w 0x17741be80190246 0x1d431285ad0016 0x6f40a5862908ba 0x70431382f90382)) (q (w 0x70622e862300ea 0x117431182f900e9 0x1da4399835685f3 0x48c3108305100a) (w 0x188c03a8019021a 0xbe4005861f08ba 0xc5e31483b30c4e 0x19a43b483f306ad))) (q (q (w 0x48c3108305100a 0xd5a1bec61f021a 0x67c1f98355005a 0x201442986690ed2) (w 0xdf41bd8621060a 0xbe400585dd062e 0x187c0e083b30c4e 0x18740a58629037a)) (q (w 0x188c03a81c50b5a 0xb6099862508ba 0x12420a5c2c70c4d 0x1774371856109fe) (w 0xdc0ee81f303f2 0x17d431488ff0296 0x22fc3ee897b0c4e 0x48c22e86230522))))) (q (q (q (q (w 0xde03a802d0626 0x48c01b837706d9 0x188c03a802d0626 0xce4338402d88ba) (w 0xf2c1c586270dc6 0x101c1d885dd0016 0x7ec22e862306ee 0xdba01bc31300ea)) (q (w 0x1d41bb803701e2 0x117431183130bea 0x1bec11e40378522 0x52e0d4867881e3) (w 0x2094313840f01e1 0x18a4148845d0c46 0x23fc02340f1806e 0x25ec04a81510c4e))) (q (q (w 0x22fc0ec81d50fba 0x189422e862306be 0xdc18982910606 0x1d40f980f100ea) (w 0xa4422e8984808f 0x3c6023802d0292 0x15c1c7811b0925 0x3c431386e311fe)) (q (w 0x188c01685ad0292 0x1774005803708ba 0x1dcc30f4037808e 0x188c0b6875a808f) (w 0xb42c8803708ba 0x6fc1ec862680af 0xce40f98219033a 0x46e47f835881e3)))) (q (q (q (w 0x5b601683470b21 0x46c31386dd0e21 0x164422e85ad0672 0x5241c7411b805a) (w 0x103423480570236 0x46e22e8623005a 0x11a078c38901e1 0x9d411f81390dba)) (q (w 0xd94128811b01e2 0x1ab402b816d06d2 0x1034349850f08d2 0x188c2d680750cee) (w 0x1644304803708ba 0x13c0654047805a 0x24cc0ab86270e9a 0x39c075861f0222))) (q (q (w 0x187409b81390dba 0x117431185ad0be6 0x1a2423480370c4a 0x164435f872f081a) (w 0x11c3108629005a 0x434104886a808f 0x11a403a8047026e 0xb42c8840d0d12)) (q (w 0x187c3888330808f 0x189c09c86dd01ca 0x16b420684690f62 0xb42c8803708ba) (w 0x214a01bc0470bba 0x16b2023c5dd0dc6 0x7cc052404f8dba 0x103c31380578092))))))) (q (q (q (q (q (q (w 0xddc2fc40e78016 0x38607088bf0e76 0x7dc01686fb0689 0x1d40738629125a) (w 0xdc005845d0c46 0xeac043829e805b 0xa7c1d540378ef2 0xc42078c08702ca)) (q (w 0x3c4204411b84aa 0x7ec03a802d078a 0x7cc03a40f180ea 0x18a407386688293) (w 0x77422e862301e2 0x5260a485dd00ea 0xf404380d50165 0x86445f873b02f6))) (q (q (w 0x52403a802d043a 0x189c1ae85dc807b 0x13a01ec03d02db 0x188c078862901ce) (w 0xf422e871100ea 0x244424687fe809f 0xf41a1804f006a 0xb422e86230bea)) (q (w 0x123201ec14900ea 0x5943ff81d50246 0x13c36e8590809f 0xb42d683430e22) (w 0x1d4078862901ce 0x67e22e86230292 0x187c0dec30d00b5 0x75422f810d129a)))) (q (q (q (w 0xb42d6813302ca 0x188c078862901ce 0x5260a4807508ba 0x52401a8147008d) (w 0x18a4073803d033e 0x1d422e862301e2 0x1edc043859a807b 0x51c0b6885b0782)) (q (w 0x1d4016845d0c46 0x3c431480e70c8e 0x188c0a385dd00ea 0x191c2ee404788ba) (w 0x1d4078862901ce 0x21e22e8623028e 0x11c043804f0f71 0x188c2d681470bba))) (q (q (w 0x11e03a802d08ba 0x1ec442983350c4d 0x188c073803d0b5a 0x3c4314807508ba) (w 0x17740f98520809f 0x11c03a802d009e 0x187c18683d2809f 0x13c023803d005a)) (q (w 0x16b402385910dba 0x188c078862901ce 0x188a016c07508ba 0xb401e845d071e) (w 0xf638f88e6805b 0x16ac2da828511f9 0x16ba023c5b90b5e 0x11c416c404f90ea))))) (q (q (q (q (w 0x99a03ac2dd0c62 0x13d44808355022a 0xc341ba84590c9a 0xa0416c865504ca) (w 0x18c42388303018e 0x13b436682b5107a 0x10fc22086450dfe 0x8fc121824104e6)) (q (w 0x17f42b4859f019a 0x23ec309863b0afe 0x21e32b82c100e2 0x2c17b82030b19) (w 0x10fc37f807481cf 0x167c066830104e6 0x184c03882c1010e 0x21e47c80e70cae))) (q (q (w 0x23e4043874f0a9d 0x80420340878016 0x18c4238808f0186 0x12c2073c5690016) (w 0xb6413989870576 0x41421f86550dfe 0x11c4005854f05a2 0x3c62b4863105ce)) (q (w 0x416071817f0179 0x39c32c800b01e2 0x2a073c613010e 0x39c00580a503fe) (w 0x1aba043c623010e 0x45418c40e7861a 0x434073864d06aa 0x13d41848027005e)))) (q (q (q (w 0x9cc322844b083a 0x195437684590486 0xa1c2cf885f09da 0x10fc22180c70502) (w 0x9dc03888410582 0x18c423886230196 0x18ec2bf85fd00d6 0x3bc19340278ad2)) (q (w 0x195c47d8026805f 0x21c06b854f01aa 0xa4c05c40278016 0xb6431840e780ca) (w 0x3bc173863081df 0x2c06a85690132 0x18c4061840481df 0x1d4035808f0c46))) (q (q (w 0x10fc37f80ef0cb2 0x3542b480990196 0x1d6013800b010e 0xad2047c27700d5) (w 0x116404cc2bf01ce 0x106c3118071011e 0x15a4103863b0bfa 0xf4406b854f01aa)) (q (w 0x1b3421f843b004e 0x2c04380cb0882 0xba403280b88187 0x35c2a780d50ad2) (w 0x2c065843f0876 0x2e41f880b680cb 0x188c121841d00c6 0x1bb4257827d0e1e)))))) (q (q (q (q (q (w 0x18ec2bf85fd0462 0x35c2a780d50ad2 0x32c21f843b00ea 0x21c06180650016) (w 0x21c06a8471011e 0x35423840658016 0xdd203ac00b010e 0x188c31d857f004a)) (q (w 0x188c038826d0c62 0x35c2a7861304e6 0x21c03a806504c6 0x26445640258016) (w 0x18ec2fe862300e2 0x19413180d70a9e 0x1104366843f0876 0x3542b480750196))) (q (q (w 0x18c203ac00b010e 0x94032807504ae 0x1960058852804b 0x191a03ac06d0491) (w 0x5fc1c0408f8016 0x2de00581088133 0x2e643b84f9056d 0x1b341ed83930569)) (q (w 0x89436c84410a26 0x20c2061c2c100de 0x39e0aa89530d66 0x1cc15b86c91249) (w 0x69c32d40ef8582 0x3c6208840f0caa 0x236a08ac0810311 0xddc05f4149829a)))) (q (q (q (w 0xe6c3a380b6817f 0x20c35382850e2e 0xfa41d884cf0d6a 0x5ac0c98151123a) (w 0x1384124416d82d2 0x5b60b6808100da 0x17720c4c24104dd 0xc04141938d3a)) (q (w 0x1d438b816902da 0x49e09388b88107 0x15aa0b4c00b0929 0x5b60a8816309ee) (w 0x10b20cfc163086d 0x11fa0e0c0e500da 0x7ac309421d8522 0x218c04c818c83d7))) (q (q (w 0x5440d881948133 0x1d4c21f86b11062 0x35420785d50ada 0x6c40c6821a844b) (w 0x8f6078865c8463 0x1342132c40f0c2d 0x1852133c7e90d32 0x103c154843f07f6)) (q (w 0xb9c30b85430f0a 0x157c19d80d703ba 0x23cc0b9817f0c32 0x6c445382cb0f2a) (w 0x171430580a90c12 0x202c17e876284df 0x17c13283fa84e7 0x7a4173861502da))))) (q (q (q (q (w 0x1bfc1398619096e 0x251c21f86110d62 0x6c4165855f0ea6 0x2a41378147006a) (w 0x17e03585c50c16 0x5b60dc815f0ff9 0x245404187590329 0x20c0cc426f8372)) (q (w 0x18dc4a586288107 0x1a5a13bc65f0aaa 0x6c40f9819700aa 0x15602f85f102be) (w 0x5ac0cb81790dd1 0x20e041819480bf 0x1fa024c0490015 0x184005407f8366))) (q (q (w 0x3be0d480ee80c3 0x31a0bcc8590015 0x9ec47c40c780e2 0x9f60f9800a84f7) (w 0xdc201bc1f7006d 0x225c31441e783ce 0xa1e06b840f0aaa 0x154149c279004d)) (q (w 0x3540c08560853f 0x186c42585468303 0x60641581808553 0xade06b82a90d2a) (w 0x9fc142825901e1 0x274120826d11e6 0x1924313863500e2 0xa1c32f85530ada)))) (q (q (q (w 0x51c06a80d700aa 0x1c8a078c2b711f2 0x23e40a380f10362 0x103c33640f1856e) (w 0x4a411e86af04ee 0x1b41a5813b0e86 0x6340cb80e50656 0x6c4479827d02e6)) (q (w 0xd447c80d7071e 0x89209dc2b701e2 0x10b408680e50e56 0x154c3138071055a) (w 0x3c401a80d7081e 0x1e2c2164225856e 0x18a413b8071047a 0x35c10b82250aaa))) (q (q (w 0x85e15b80f1006a 0x1c3c3bf802f1199 0x274120844104da 0x189c31a8071106e) (w 0x18fc2a9856d0c92 0x4ec19c82870b06 0x35406b8217071e 0xadc078803511f2)) (q (w 0x213c328402f80aa 0x3c632f856d0c6a 0x15542b780c70c51 0x103c31b40c78cbe) (w 0xb8422c413b8c6a 0x70401a421785ca 0x1c4c37a8197032a 0xbc17e81b10402))))))))) (q (q (q (q (q (q (q (q (w 0x2372013c415004e 0x19420cac09d042e 0xe1420d819504e6 0x18fc2b68635053e) (w 0x15410380270c06 0x9e01783ef01aa 0x151a017c27900a9 0x35c066818100e2)) (q (w 0x9e01382b68303 0x175a0cac201110d 0x15b20e0c5d5081e 0x4ec04f885d081e) (w 0x22a40818230813f 0x9c44e4217804e 0x394062422583e6 0x6c4118819700da))) (q (q (w 0x22740b988a9004e 0x9c0bc81c1013e 0xb2c013880b042e 0x31649787c2804f) (w 0x32c37382930d25 0x1541128027018a 0xb2c02a802711ae 0x5e60178024804f)) (q (w 0x15a20d8c4710195 0x21a10bc56f0822 0x6e404c408784f2 0x99a04cc0271026) (w 0x174432c88b503d2 0x9c0dc802f0ad2 0xbe04c80d502f2 0x119c37382790361)))) (q (q (q (w 0xd407280d50272 0x6e4017808301f2 0x15602a8099004e 0xbc013826f02d9) (w 0xb4c013402f80aa 0x21f410f402f805e 0xbc01381b91026 0x9c02488b280ab)) (q (w 0x662041c02f00aa 0x51c01a80830206 0x15401380490372 0x126c02a402f805e) (w 0x9c0dc802f0772 0xbe1428750804f 0x76202ac3830109 0x2a42e240838412))) (q (q (w 0x24c445b40998c16 0x4e604e85588207 0x10320b6c8ed0c6d 0x1a540814179892a) (w 0x6c618785de8333 0x2120dcc3c50b39 0x766180836304d2 0x6cc03f868f001d)) (q (w 0x6ce03e85b280ff 0x71e0e380270059 0x2220f4c27f0569 0xce40c540898782) (w 0x22c446381b28317 0xeb2104c2b50566 0x43408d422587be 0x9660dd897c8463))))) (q (q (q (q (w 0xb42032c20700c9 0x2c0cc42698f5a 0x9be3d285ae8333 0x334036847909f1) (w 0x1d92081c2f70206 0x19e049817500ce 0x8442e4819d03ba 0x158c2ef87830426)) (q (w 0x40c330848f0016 0x40e17b82fb05fa 0x274054873b0ab5 0x12ac1914175812a) (w 0xaac18183390bc6 0x5bc47a86a30efe 0x176c41588190882 0x1b0417b82f305ba))) (q (q (w 0x24c0be806682df 0x24e17b819880cf 0x15742ed816f0ef9 0xbba0b7c2f70bb2) (w 0x2c0b787a3033a 0xbdc17e82fb00ce 0x1aa033c1030126 0x24bc3f740938526)) (q (w 0x19e0ef80668207 0xb5a0b7c2930fd1 0x9c4a282dd1302 0x90c014417d80ce) (w 0xb0421f87eb0dfe 0x16042dc85510ff2 0x5f414286150c7a 0x19c013802d05ba)))) (q (q (q (w 0x196c017896a8053 0x9c01682dd0052 0x80410d8175037e 0xa617b82fd00ce) (w 0xa41d5827f02f9 0x5ec0b882f702ea 0xa617e82010436 0xdc13f80c10539)) (q (w 0xbe013802d0756 0x30c4af814701c1 0x9bc2e481d7012a 0x18d42a3802f0c66) (w 0x5ec01485630b5e 0x86c0ce81bf02e2 0x251401687950402 0xbdc17e8067004e))) (q (q (w 0xa400582a88053 0x20ac0e7402f80ce 0xa400586930dce 0xa601782f700ce) (w 0x1dbc0aa87310909 0x146401e402f80fa 0x90440140378016 0x57201ec62d0c6a)) (q (w 0x1dc0cb85b10ae6 0xa5c036807d00f6 0x652033c2b30572 0x185a060c1990052) (w 0x150c49687a50352 0x1ac2e286150b56 0x66401381c70abe 0x1b4c15740c38182)))))) (q (q (q (q (q (w 0x662070c285022e 0xaec126411783be 0x3bc375863502eb 0xa412080e10a8e) (w 0x9c4a281c70206 0x55408b80c30332 0x1b643d682ae81c3 0x3be2a5871b0c5a)) (q (w 0x904070846b0c65 0x30c0e380c10206 0x95431940e1822e 0x1aac0e8827502aa) (w 0x32421f84430d62 0x8fc0a280350232 0x25cc41d83370006 0x40c0e380e101de))) (q (q (w 0x30c0cc8027128a 0x3860608313022e 0x1cc415c82410c85 0x55414284410d9a) (w 0x1534327862f0db2 0x25140e3810301c2 0x45c0618199004e 0x11a070c0c10626)) (q (w 0x14e42d7855904d2 0x66401381c701c2 0x38608b80c10206 0xad415d824d11d1) (w 0xb4414284410d9a 0x14e42dc85af0ab2 0x1dbc3af889e81df 0x196a0a2c7470d62)))) (q (q (q (w 0x19541e58693082a 0x804205840906ee 0x5f621f86e7028a 0x6a420483cb0c69) (w 0x18cc3b7892503ba 0x384077817d0a8e 0x30408181c70052 0x1104215843f0d62)) (q (w 0x45c0138945053a 0x5d42ea40e18332 0x17242e9891b10ea 0x110436680e10a76) (w 0x3040e38029053a 0x45c0cc8027128a 0x17540f085ce81c3 0xcc0ce81a904aa))) (q (q (w 0x156c2d182850d96 0x170c29d85c90ba6 0x25140e380c10206 0x45c0618199004e) (w 0x642019c0e101ca 0x5160aa814508e6 0x6a432d892d02c1 0xa40a285510d96)) (q (w 0x25140e380c10206 0x45c0618199004e 0x30e01980e101ca 0x18cc0a2c6d70fbd) (w 0x251406080c30ac6 0x3940cc8027022e 0x2514077803301c2 0x66401380c1022e))))) (q (q (q (q (w 0xa2a019c1c70052 0x3542c640c1804e 0x1a4c00580c38406 0x33437380330052) (w 0x3be183844e81c3 0xbb414d82970b2a 0x107421184cb09ae 0xb6c481825304ae)) (q (w 0xa1406084c7055e 0x14fc2a8800b0152 0x9c2a185470a6a 0x251403d807100ee) (w 0xcc05a83ef01c2 0xa40dc40c1838e 0x177a060c0330182 0x922070c5470342))) (q (q (w 0xa406180c11286 0xa401840c18066 0xc601980c101a6 0xc2061c5370b5d) (w 0xcc060820500d2 0xc401485708063 0x2c33484628067 0x3060a4803080d3)) (q (w 0x2c206883f0069 0x5ec08681230182 0x1c4c0fd840903aa 0x1932060c0310052) (w 0xb6a08bc6310236 0x1c2c142824100ce 0x46c310864f0c86 0x1a4c25d80b70dfe)))) (q (q (q (w 0x24e431740678016 0x19c30d8633007a 0xd4404a8159022e 0x1c4c11b810d1252) (w 0xdac1bf817b0fba 0x1dfc189840b0812 0x1a201ec00b0d7e 0xa4018803d03ba)) (q (w 0xf6019806b0182 0x24a44a2809502dd 0xf4013871303be 0xcc018802900d6) (w 0x117c0bd86f4807b 0x19c014871280cf 0xa4204803d0062 0x17c408d85fa80cf))) (q (q (w 0x1fe402340698bee 0x5ec0348761005a 0x7543798095021a 0xdac204803103ae) (w 0x2dc37f80290816 0x19c00586930dce 0xc2023c0290e26 0x2c34986e70106)) (q (w 0x1e242a3406980ce 0x2c30d85df0c6a 0x2204411854c8107 0x2de32886210c9e) (w 0x102c1b5823100d1 0x19dc2878083016e 0x11c01484090762 0x19c00586930976))))))) (q (q (q (q (q (q (w 0x21cc2a140698066 0x1a430486150c2e 0x143c25d80470106 0x19c00586770d26) (w 0xcc01484090762 0x23c33180368067 0x11c04785dc808f 0x11c33485de808f)) (q (w 0xcc0ee81f70016 0xf43b1803107de 0x7dc04740338052 0x1f1c2ae403d8062) (w 0x7f4005803d0bbe 0x32a018c03103ee 0x33403e84f90272 0x21b42ac403d805a))) (q (q (w 0xc444340479056 0x5a2014c0290066 0x12410b4031804e 0x19e0dd89688067) (w 0x1a62e783050b99 0x17a047c8c90b69 0x14a447a40b780da 0x7cc2d040c186ee)) (q (w 0x1d60138074822f 0x187209cc0770191 0xc54315863d120e 0x2c0bc41498636) (w 0x208c2a94159804e 0x586313865b0c6a 0x17a0b4c4bb0569 0x1eac20f805d00b2)))) (q (q (q (w 0x1c24283405982d6 0x103c0d3856c80bb 0x2ee14280ba82df 0x3ba0bac225065d) (w 0x108c0ae84d7076e 0x107a077c25704aa 0x39c2b6416382c6 0x69410d815301aa)) (q (w 0x1bec2a98531033a 0x1dbc0e881dd0262 0x1a6c21f86b10e8e 0x55431f85830152) (w 0x54e03782ac8263 0x5e616682cf0549 0x28c3f4804d05b5 0x13a2026c693098e))) (q (q (w 0x1a2a0bec10b07aa 0x16e200bc01d002e 0x1b9c312858710da 0x254014823d0d26) (w 0x2a42e9809d0ad6 0x1a4c37380cb0c66 0x86a00ec029047a 0x10e20cac1bf064a)) (q (w 0x162403ac0f900ea 0xecc19e4199804e 0x6e645d801c8343 0x73e117822b11a9) (w 0x16da0e8c9450559 0x20a20efc54f00e6 0x124166800b0386 0x904054826c83c3))))) (q (q (q (q (w 0xb43088945050a 0x24cc321800b004e 0xe4418981e10c5e 0x2c0138133034e) (w 0x1f6c0c741e18c9a 0x103c01487ae83ef 0x4cc2e781e10cda 0x103c02b865083fb)) (q (w 0x19340fe80290ca6 0xa432940578016 0x181202bc0570822 0x2a0fec607081e) (w 0x9e40f5420191a6 0x1ae043806a8407 0x1862043c10d0401 0x20a4005420184ca))) (q (q (w 0x16f420885b6840b 0x1712108c00b004e 0x84e23b867b0616 0x6440d281570ff5) (w 0x172c0398213031e 0x55e07681190b82 0x14ec0e182cd0409 0x7040d3800b02ae)) (q (w 0x1a401681190b9a 0x69c1c883131266 0x1ebc0e084110ba2 0x9c0148087127e) (w 0x15c08c81330016 0x18ec208864080d3 0xa41018024810f 0x12401481c082af)))) (q (q (q (w 0x55c03480570232 0x54413e81d48233 0x75608c810d0a62 0x2c08c810d022d) (w 0x144144802c822f 0x61c0888063012e 0x45c00e842d01d6 0x110401380d50ada)) (q (w 0x2c0d48069019a 0x1240ea81a500ae 0x82a028c15700d2 0x14c202bc4410d9a) (w 0x103c0d486410ece 0x12431f40638016 0x55c086805100c6 0x46403480cd00ae))) (q (q (w 0x55c024806880a3 0x1554207855280af 0x25e00580d700c7 0x1a402880570052) (w 0x15e01485bc80a3 0x9c02485bb081e 0x1f401641118016 0x1a40ab811100a2)) (q (w 0x1d02028c00b004e 0x16ea034c68d0cce 0x1bc088c5bd081e 0x9c0248097055a) (w 0x5c410d806f8016 0x45e028800b0052 0x74208cc4110aa9 0x2c01388f9017a)))))) (q (q (q (q (q (w 0x45e014811700a2 0x2c01380d703a1 0x192c208864482af 0x2c0138110830f) (w 0x45e0b981168223 0x19220b7c16f0add 0x1e720b9c64b081e 0x86c0ee81ff1112)) (q (w 0x1bc0df86430b9a 0xe44189893300a2 0x4cc0058027034e 0x1bc0d2c1bf1196) (w 0x15620e8c00b00a2 0x7cc0ff85a30c02 0x6fc39a821b03ba 0x1bc0e880ed0b6a))) (q (q (w 0xe44189893300a2 0x4cc0058027034e 0x16bc12a85aa83a3 0x9c2da808f06b6) (w 0x173a047c1a70016 0x2c0df81e11196 0xce40ca800a83ab 0x7540d281a700d2)) (q (w 0x4d423084ed011e 0xe44189893303a2 0xe140998027034e 0x1a6028800b00de) (w 0x23e329840f0ca1 0x45c099827d08bd 0x4d61d7801c822f 0xb409d88170221)))) (q (q (q (w 0x9c09b84670dce 0x45c0e0800b00a2 0x1932034c02900d2 0x9208bc6530822) (w 0x1044318402580d2 0xc0c1ca8134826f 0x1cc08c419584fe 0x844005802703be)) (q (w 0x69604d870c8233 0x218a0abc05102ad 0x10440a985550386 0x144099800b004a) (w 0x1a4014821111f2 0x10442eb402582ae 0x4dc31b40518ba2 0x43c211880880d3))) (q (q (w 0x227c07580ad0156 0x7740c881cd0396 0x86c23d84310e8e 0x12f425a80df044e) (w 0x2ec43a8043033a 0x872021c1550016 0x7cc19283430712 0x4cc0df87950436)) (q (w 0x69c1c8800b004a 0xa413d406b80d6 0x862055c06b0092 0xcec005814d02fe) (w 0x4cc03580490156 0x246c38185d480d7 0xd9c00e8303007e 0x1bc086829504d6))))) (q (q (q (q (w 0x941bc838d042a 0x35404b813b0222 0x1104366843f0e8e 0x2c013802d0302) (w 0x86201fc02911f2 0xe24150874302e2 0xc341e9808511c6 0x94099800b004e)) (q (w 0x246c390856c80df 0x1ba055c285018e 0xa40fe88f9007e 0x217c0be86ca807f) (w 0xb641408253129e 0x15b4485809d0e42 0x2c013865f0c7e 0x23e41c2813b0222))) (q (q (w 0x5cc36a828702e6 0x82c055801d007e 0x110437f86cd0efe 0x25c06a8181087e) (w 0x2c0138945005a 0xa4100813b0222 0xb040fb403f80d6 0x25e20785550352)) (q (w 0x1f82055c0ed0dc1 0x914271830b0606 0x154c05582b904fe 0x4440768241012e) (w 0x1bc1bc81d8812f 0x2ae012830d0576 0x12f415a827f01e5 0x940058027005a)))) (q (q (q (w 0x7f447c86df0156 0x74c2c940ab8052 0xc00286af083e 0xc3405580e500f2) (w 0xb4099809702e6 0x8040058027128a 0x1ac014803f004a 0x4340a98110812f)) (q (w 0x70442081308157 0xd4c07680ab11a6 0x18c01f8111004a 0x4ec04b801d050a) (w 0x9c016806b0052 0x9c4a2842d0016 0x9fc0b4403f8016 0x105405f85fe80d7))) (q (q (w 0x25e1a9860503fa 0x70402080430039 0x35c09982bb0e92 0x4ec0058025007e) (w 0x10e014811100fa 0x1f4054805d0e05 0xb4021830080bb 0xfc00580d7004e)) (q (w 0x2c13e86fa8087 0xb5c142802c8157 0x743b78489098e 0x3440ee809f0082) (w 0x44409980270df6 0x9409d80ab0382 0x2c02182dd0052 0xc0c0174041807e)))))))) (q (q (q (q (q (w 0x34404f805d03ba 0x2c05581c10df6 0x7409d82850222 0xde4013802d00de) (w 0xfc01280970082 0x9601480930016 0xc0c017c7e10039 0x9b4185827f050a)) (q (w 0x70436f80a909c6 0x804120807d01da 0x4440b980ab0276 0x9c0128029005a) (w 0xfc082800b007e 0x228c47c40258016 0x2c01280350052 0x1060148200807f))) (q (q (w 0x72c04d815502dd 0x1ac406a88f908b6 0x24f400580cd087e 0x10e01f80290222) (w 0x6a400e858b01e1 0x6440c7803b02aa 0x50407d80e5008a 0x10c0868019027e)) (q (w 0x9c0ee81f30382 0x9401a88f9028e 0x10fc37f80d500c6 0x2c06684410856) (w 0xfc0148111127a 0xea400e403b8082 0x704478892506be 0x39409f817b073e)))) (q (q (q (w 0xec37a819d031e 0x24f406684410856 0xa447c81470222 0xfe0058025006a) (w 0x23c1ab8303066d 0x6c01f8123069e 0x50c01c810d008a 0x6740c780e5027e)) (q (w 0x51c1b5803b0dea 0x13b4012803511f2 0x334220842b087e 0xa4088893d0016) (w 0xd447c8147071a 0x6e014800b004a 0x51c00d80d70f29 0xd401488f90016))) (q (q (w 0x9c00c401b804a 0x9401a81470033 0x51c00d87cd0016 0xe60058025006a) (w 0xe4005827b043d 0x6401a403b8052 0x7aa00cc00b004a 0x1bc400e403f823a)) (q (w 0x6440f9805102aa 0x10ac0c7819d0432 0x24f407280cd0882 0xe401d821101ae) (w 0xd409f801b0052 0x5d2020c00b004a 0xcac02082bb03d2 0xb40a886cd065a))))) (q (q (q (q (w 0x7cc0288155003a 0x63c0ce82190322 0x39406684410856 0x4fc10880d7127a) (w 0x9401a80190036 0x9c01480390076 0x63c0ce81b70016 0x39406684410856)) (q (w 0xec06b893d027e 0x6c0058025006a 0x6601480390422 0x184019814500a1) (w 0x7449e803b81aa 0xc941a080bd0436 0x9ec108801b004e 0xd400580390052))) (q (q (w 0xec01a4041804a 0x9c4a28211004a 0xe400d82cd0016 0x26c37c403b8052) (w 0x7fc0f9821700a2 0x84401d821b03ba 0xe4166894504f6 0x2c013801b0052)) (q (w 0xec273801c8077 0x394020832b0586 0x514108403b8036 0x142020c0290072) (w 0x35401980410fba 0x5fc05e821b127a 0xec25883e9003a 0xa413d821101ca)))) (w 0xee00d800b0072 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602532670644250820614),(5,1572993),(10,4722816879120628441122),(11,1058448728514551943),(12,11812552833),(13,2031745),(14,1982578),(15,109413756493959),(17,20268302374),(18,1056815),(19,1581239),(20,253),(22,1491030),(23,15168323698),(24,1950159254032228399),(25,9298280497977985343516),(26,1425454),(27,8929278079547182940186),(28,16174628993),(29,127005002883201),(30,19194626204),(31,343044505312875306913244464204355991781405),(32,51384107111539152280330262),(35,1288129559455817815),(36,136905372213377),(38,70374851690515),(39,103369872709855966212309014),(40,1135039059976003642),(41,136905372786883),(42,1135039063265132748),(43,12214829110),(44,133605830910135),(45,16309305531),(47,1094477526070411414),(48,9187320821904978485377),(50,532536),(51,1121523313090437255),(52,138554572283994),(53,1932160244524965910),(58,15503646895),(60,1094503917570801798),(63,873798944769122442),(65,13873068541700488462426),(66,129758144512204),(67,138554572284005),(68,16712098018),(70,74962367014719950362878150),(72,1116998272919207993),(76,12482887707),(80,14351864159359312551942),(82,136902151209120),(87,73449401725068868234485894),(88,842259452384034902),(91,1094477526070411287),(92,12618392664777339625542),(94,136902151209113),(96,1139543212648317149),(97,102266795638811),(98,102265050603547),(103,213862125977699),(110,138554573152451),(112,864774697379110967),(113,136905573802137),(115,4612203964823819755545),(119,11693407051768969978620065752865354713032713977862),(121,133606435250386),(122,10847144907794660253702),(128,47834259308566),(129,12483526683),(132,3408000),(137,68725584175163),(138,824242854582894678),(139,1135039063197229162),(140,9298239960631724400663),(141,4722852930459380867114),(143,9150404784419448447030),(144,136905372786797),(147,9298240006267967332491),(150,112443752373287390525800498),(154,124258908258418),(156,157236001456147),(164,24832262245),(165,4722911482202137485337),(167,1572890),(172,100615380803631),(173,1378133375436873746),(174,247615514018881117781284241414),(176,12618689972176029679704),(177,133605830877330),(180,1932092624492707862),(182,1135035757279961163),(188,9187564022880919593113),(193,576524531696025650),(195,1135039062928793702),(196,103367400792108542871592982),(197,1612416770911297606),(198,12685074598),(201,12618437700773613142038),(202,97863179329587),(204,127005874454574),(207,133602944950422),(208,4612231017211802509372),(210,1292565532004139037),(211,136905371951218),(216,105561505611835),(217,1035927976699158551),(220,1058472919313989746),(222,133606435250363),(227,1523798),(228,38690238431659348105814095),(231,129205704024239),(237,102816619511962),(243,114852675792886373519155245),(250,869297544769020057),(258,1121515066820395137),(260,12618608874393092939858),(263,1121523863517626552),(264,138554572283958),(267,1135039057962737692),(282,109412029908202684592807978),(291,13423403142),(292,1572886),(295,16107618358),(300,136905573720217),(301,12175328519691929477130),(302,23019053081),(303,13691871370),(307,6789226048229694988314),(309,129207784546474),(312,8590647351),(317,138554572742785),(325,3506368),(326,136903694672038),(327,14228807826),(328,16242229475),(336,133605831123122),(337,8965694149300729634845),(339,463919145969901590),(354,1121528264248836313),(359,136905372664009),(373,30226576990133590396780572),(376,121509458231453),(378,12550750362),(387,194620672491619),(388,194621209362531),(391,8389140539),(393,16242262243),(400,136905506840755),(404,13208332681419566997542),(406,128106460790951),(413,136905573728417),(415,931039717589282765553613455448),(416,136905507012801),(420,1139547611030438076),(451,1288168044107890775),(465,12765709912188457246749),(477,8389140509),(483,1094503917638443208),(489,1044962122311057582),(518,3539072),(526,14351864145614343323654),(527,133605830836370),(528,1747451633954258978),(529,14942159955973048975366),(530,15089733908562725388294),(531,1842027226129039394),(533,3449143),(536,3547451),(538,247607352773361932021327478808),(546,70374851567638),(548,1805998429110075426),(549,3187043),(550,3186983),(551,576524531696156754),(552,3285347),(554,3285353),(555,12953518237),(562,48384350666774),(564,3547439),(572,102816619372694),(573,3547447),(575,1062978719843827886),(579,96720817753109979617255463),(581,14020088512500852293692),(588,3547457),(591,124804368777350),(592,1139543212648317130),(593,1035908187906162790),(594,1837523629186318402),(598,1094477526137757862),(600,136905506881729),(601,517963990832963606),(605,3514711),(607,1540294300318351379),(611,3514715),(614,2629654),(617,1053922586415644778),(618,1441220604597854264),(622,1504258906229694538),(630,3416427),(636,12214550551),(637,27716706333),(644,127008761258150),(646,134156727894228),(650,10552672619532743835735),(657,8670987639222433071242),(683,1058448728716075162),(706,136905506881719),(707,102816619405466),(709,1094503917571096746),(714,38689869442725882091987023),(719,48384350666777),(739,1116994972370542650),(818,136903694721208),(820,8590467132),(825,1094503917638443206),(827,3383424),(828,576527280542253112),(830,4722884455657577693222),(834,1094477526070403222),(840,1094478076094898346),(841,3506304),(847,576509136654090295),(851,80273610948694),(854,3514703),(855,129207784259722),(856,3416379),(858,80273610948698),(859,707150362641645626),(860,1134987379708313724),(861,837749804301860922),(862,70373106745400),(863,3440768),(865,3481903),(866,136905506881689),(870,3449175),(871,1040455772025577647),(877,70371898638374),(883,3514655),(886,1747451636638908482),(901,4722884447410435317786),(906,1135039057694302232),(912,1558314196654506013),(914,80273610948686),(915,1048602),(916,1048598),(919,3449203),(925,12550873242),(926,120960775856281),(927,8633918497494601515146),(931,3416435),(933,1855553423609962525),(934,13651153631026661179442),(937,19193618461),(938,129207784136843),(939,129207784038539),(942,10588949045255738941466),(945,139104396075228),(951,11585073225236054728730),(954,1135043461780512846),(959,3449191),(966,20268302378),(969,8486326530506415587462),(972,1094477526070509718),(973,1094477526070542490),(976,463919145969901593),(985,563016481593032760),(987,136905506832571),(991,3210003717241516040217),(992,30790016974870),(994,1441220604597829661),(995,8590680093),(996,8966153550553824026798),(997,109412398870107956041179215),(999,76171292834334579537576138),(1001,8590680123),(1002,119310703411353),(1006,16443203754),(1007,157234122432534),(1012,8590147606),(1014,70374583099418),(1016,70374046384198),(1026,3473536),(1027,9150666051479267770566),(1032,8523413684433464967302),(1037,1504250109599760391),(1040,4612167953620597743645),(1045,19193880605),(1046,101167352135815),(1051,19193847833),(1053,127008760971398),(1055,29058523178),(1057,15090724729621026455562),(1058,123617277192009961460531234),(1059,32040297801453765893636102),(1060,16617114724944771795730637837180223498),(1063,12765709907790410670109),(1078,19193847863),(1082,12618090910408166268950),(1098,7158178974346951868550),(1101,1040432681274695830),(1106,139104060145843),(1109,127008760782983),(1112,1540279456911474743),(1116,1135039063265132714),(1117,1094503917571063974),(1128,1058470169796796554),(1136,116562394153159),(1141,11585037196439035527179),(1152,13355924648408021327914),(1153,1558296054712647739),(1159,1116992773347287094),(1169,563016481593065532),(1172,139100771729562),(1182,10200997911),(1185,102264782405655),(1186,12215058455),(1194,102816619511958),(1195,134703195054263),(1202,1990851),(1210,133603280773274),(1215,72846451650961772264308912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9c0f980610435 0x2c01c802904f6 0x10e00d8025006a 0x1084226801301e9) (w 0x21c04d876f03ca 0x740218051063a 0xa401c80250422 0x9ec22b401381b2)) (q (w 0x11600580390052 0x1f040c881070025 0x1ac4220842b02aa 0x85c1088753087e) (w 0x740218051008a 0x2f449e80290072 0x10fc358876f03ba 0x10c02887530136))) (q (q (w 0x85c108801b003a 0x2c0148039008a 0x9ec19d821a8027 0x4c005801b0782) (w 0xfa021c0290072 0x10c0ee87bf01b6 0x9fc08b87b700a2 0x1b3411f82b51176)) (q (w 0x24f401684410b3e 0x38c15d882b0e2a 0x4c1e084b100d2 0x84400d80270076) (w 0x2c0228217010e 0x12c2009c0290072 0xe400d8341058a 0x1d7201dc0130016)))) (q (q (q (w 0x7cc02887530136 0x11410b821103ba 0x2c014803b003a 0xb241a6820f0072) (w 0xe4005827b0036 0x6a01fc0130052 0xa401c827b07d6 0xd943294043807e)) (q (w 0x109c285812d060a 0x1ac43a3876f03ca 0x39c21f80d901d2 0x5543ef809b0082) (w 0x85c043801b07a2 0xa4400e8187008a 0xd3411b83830076 0x24f438a80130086))) (q (q (w 0x4e01480390422 0x4c02887dd07d1 0xa413d801b017a 0x4e01c800b007e) (w 0xfc00982150409 0x2c01c801904f6 0x6a009c01b0052 0x66014827b0cca)) (q (w 0x4340aa81a50fbd 0x18402840398026 0x9c258801d0072 0x29449e80d50066) (w 0xd400d8019017a 0xa4108800b004a 0x6c0df821e8033 0x9401a800b028e))))) (q (q (q (q (w 0x64019c01b0092 0x85c3df80508033 0x77406a80610077 0x9401a8219043e) (w 0x9c0168013021a 0x6416687150016 0xfe13d80290036 0xe4400d81a70052)) (q (w 0x7fc0f9803a8083 0xb4009810d03ba 0xb3438a800b004e 0x4e014801b0032) (w 0x51c00982ff0149 0x6c0058025006a 0xfa01dc0410032 0x85a019c0290066))) (q (q (w 0xec00e80d50072 0xb416681190422 0x51c013801b0032 0x2c01280350066) (w 0x4c10d40198052 0x51c13d80510032 0x2c01280350066 0x18405240138052)) (q (w 0xd400d801303e6 0x2e0058027004a 0x660ee80138cd2 0x1c9a00dc00b0e51) (w 0x1f400d40258016 0x1694342853c8067 0x16fc036807d00e2 0x2742ee82a30fd2)))) (q (q (q (w 0xa42f685df0016 0x2c3e340398aba 0x1b402f84f88077 0x2c04a80c50e52) (w 0x11a01fc03b004a 0x1a4c3738729016e 0x10604a81030016 0xfe01f8563029e)) (q (w 0x188431488210c35 0xe401f85610c12 0x2c3a5403f8052 0x1cec3e4404389f6) (w 0x1f12022c79b0246 0x16bc27c81a3099a 0x53c04a80c5008a 0xfc01c80430c6a))) (q (q (w 0x158c02085608087 0x10c34986e70196 0xb3436240418016 0xec2d786bd01c2) (w 0x2c020803903de 0xe413885588073 0x1fb201cc00b005a 0x15bc31b85bd013a)) (q (w 0x2c01680290072 0x25402281028073 0xe60a78039007e 0x201c04283890281) (w 0x8e411d81250eae 0x5dc0b3850d001e 0xee03c832d061a 0x106186808d00a9)))))) (q (q (q (q (q (w 0xc3402d81030049 0x83201cc03f0072 0x21b406140438016 0x2c34986e70e4e) (w 0x11e15e815c808b 0x1260e380590059 0x2c14283b3089d 0x29c12b82da80a3)) (q (w 0x16e051813880ab 0x7202ec30d0111 0x59c00e405f82ca 0x18e1d5801c80c3) (w 0xc4a034c30d0039 0x2c1eb406f8722 0x21e00583f880f3 0xa42044c16b0039))) (q (q (w 0x1e6400e408d8722 0x24e005869e811f 0x7204bc0f30039 0x2c3f8409b8ce6) (w 0x27e0058676813b 0xcfa051c00b0cf1 0x2c20640a58016 0x2b600586be8157)) (q (w 0x1a4a05bc00b0211 0x2c40240bb8016 0x2fe150801c817b 0x72061c00b0fd1) (w 0x161400e40c58a1a 0x3460058594818f 0x19f206ac7cf0039 0x2c22740d78016)))) (q (q (q (w 0x3861e3801c81b7 0x72071c6910039 0x259400e40e7895a 0x3ae20f801c81d3) (w 0x1b6a076c58b0039 0x2c22240f18016 0x2be057801c81e7 0x7207ac9750039)) (q (w 0xe443ba41038642 0x41e005870a820b 0x72084c00b0391 0x2c08d410f8682) (w 0x45e00582668223 0x79a08cc00b0305 0xe4401b411b8016 0x47600586bc806f))) (q (q (w 0x1f4a096c00b0295 0x2c00a41318016 0x4de0b1801c802b 0x58209cc3910291) (w 0x2c077413b8722 0x16602c801c81df 0x72005c00b0099 0xfc00e404d833e)) (q (w 0xee01d801c807f 0x72020c0410039 0xe400e413f837a 0x126024801c8073) (w 0x10a00ec05d0039 0xb344a240438932 0x30e04a80c280bb 0xaec05d84bb009d))))) (q (q (q (q (w 0x16ba02ec05d005a 0x10d20a0c48b05ce 0x1c41dd814103e2 0x146c2ac85730b62) (w 0x27c28780790216 0x16ec3d9802d023e 0xaec01485bd00ba 0x284064405d8036)) (q (w 0xad412182830dda 0x2ec25d86e708ca 0x50625d80b8823f 0x10d423e811b019d) (w 0xac412080db035e 0x16ac2d1811f0282 0x15cc2d8820703ea 0x146c0ce80bb0b4e))) (q (q (w 0x27c28780790216 0x22c15d87b30766 0x1f54130805d005a 0x23ac183408b8b52) (w 0x286225841d0142 0x139421083730149 0x21e0f180870142 0xc1c05281ed0341)) (q (w 0x11b422884550892 0x36c18f808702b6 0x15cc2d882b10e9a 0x2b4397851b0b4e) (w 0x1e408580ab0862 0x1ecc1d9809f0a1e 0x1de03b807b0576 0x248a043c0b90059)))) (q (q (q (w 0xa0c25282eb108a 0x21c03b8875056a 0xb4130808b0b4a 0x169c2b985b10faa) (w 0x12ec02e80b50b52 0x143c03c810b0176 0xaec3d983b3013e 0x1dc22b809080ef)) (q (w 0xaec1e887b3033a 0x251400d405d80ba 0x1742dd82cd00ef 0x29c065405780ae) (w 0x18e0a8806280bb 0xb5203cc0d300ed 0x34403d85bb008e 0xb4167805b050a))) (q (q (w 0x16bc05d86e7098e 0x16ac16e82f10036 0x16cc12780790602 0x15c2d485730b62) (w 0x16ec1838050808f 0x210c069817909b2 0x16f401689450212 0x16a42d385730052)) (q (w 0x29c0668047063a 0x16bc05d86e70196 0xb2023c24f0b56 0x7e407a4045808a) (w 0x9404a8047008a 0x14641f80aa808f 0x18a02bc10d01e1 0x6a43d940638762))))))) (q (q (q (q (q (q (w 0x1cc25986370c6a 0x21e142811880f3 0x6a045c19d022d 0x6b4032409180da) (w 0x88c110809c8143 0x4fc29140a58bde 0x5dc062823b04be 0x6e407d806901d6)) (q (w 0xea002c003000a 0x1a401780eb0206 0x25fc020403b81d2 0x4f4030801d017e) (w 0x3a401d80090d5e 0x26c03488110052 0x11fa002c0050372 0x16429186af06c2))) (q (q (w 0x740048136803b 0x6e400280f900d2 0x24147802e800b 0x1a413580ed04be) (w 0x97c0018246803b 0x8e4002826b01da 0x25a00ec069003a 0xee002802f91c2)) (q (w 0x1a40428237005d 0x8ec042402f800a 0x148a017c069005e 0x841c4813f0286) (w 0x91c07080031156 0x8ec06a8239000a 0x7401783610052 0xee01d802180d2)))) (q (q (q (w 0x3ac02c80090251 0x31409e817707a6 0x142412580d5071e 0xa40028069046e) (w 0x8400e802f06c2 0x1f412440058076 0x760fc80e28013 0x1da010c30f0b91)) (q (w 0x1c400d402f804e 0x10606087628077 0x10e480804309e5 0x18615e815d0139) (w 0x36406f83290af9 0x2160fc80ae80d3 0x192a045c08b0239 0x18b430f80290212))) (q (q (w 0x1bb204bc6430c1e 0x3bc16a829705c6 0x1540808243083a 0xa1410481b300b6) (w 0x1b9c25d84c70c3e 0x18b431c857d0176 0x29404680410c96 0x2d605288488137)) (q (w 0x1c415d873d0a95 0xb8c05a81010566 0x18e42be82dd05be 0x15437384bb00b6) (w 0x2ec26387210aca 0x2542c385cc8173 0x159405c81071206 0xa1405d84c70e42))))) (q (q (q (q (w 0x104325862d0c3e 0x1e32020c09b011a 0x19204dc0bd0d86 0x29421140b9833a) (w 0x2fe0528424817b 0x52060c0a50839 0x2940004015814a 0x28c03187c08003)) (q (w 0x28e05881c680c7 0x5a2052c1dd0239 0x4b43e080bb0726 0x18d2058c1a900e6) (w 0x8431b40c581e6 0x18dc01381b08043 0x33e01481310197 0x1940f681ab0841))) (q (q (w 0x174009c0c10026 0x16c05d86e70022 0x16fc2ea80bb0dce 0x172c2ba85d70b92) (w 0x71c0148027019e 0x9640bb882c80cb 0x32a032c0650376 0xa2c37385150226)) (q (w 0x19401481c7004e 0x30441b853a8183 0x194013828b0dce 0x3cc2ef40c1838e) (w 0x3042df853d00e2 0x19601381c700ca 0x30604480050e7d 0x57405a82e305a9)))) (q (q (q (w 0xa140c98101057e 0x32404a80a70182 0x194008800300e2 0x16c09985e10aee) (w 0x1b9c2ee84bb098e 0xa42f685df0176 0x4601385db0332 0x23c1d98151010d)) (q (w 0x19c04085eb0336 0x17742ef80110a7a 0x19401480270bda 0x424423401181fa) (w 0x16c02a839d0b06 0x1b9c263872f0766 0xa1405d80ad010e 0xc1c0ad839c80cf))) (q (q (w 0x2fc05e84d908de 0x42402d80550a6a 0x131c3738285106e 0x156056872f0176) (w 0x4400d806d02b1 0x5c03783368103 0x2e407e889b003e 0x440328081006a)) (q (w 0x5c05c80e6802f 0x4603280fd0022 0x15a00bc10d00a1 0x23c01c801d01ca) (w 0x7e0488065004e 0x23400180170d5d 0x2552008c011003e 0x19400180110256)))))) (q (q (q (q (q (w 0x30a001c0910266 0x6340cd81d700da 0xd403280f702be 0x48c40840038006) (w 0x5e074800e8023 0x10ac0c8807d038d 0x39435d8155015a 0x127c0078229066e)) (q (w 0x1b3c291812e803f 0x8a424f801f0b52 0x5e00b800f0456 0x127c11486cf0135) (w 0xd2200fc00f021a 0x7ec11480530022 0x3fc1a8833280a3 0x201a029c1230942))) (q (q (w 0x4442f84057893e 0x4f41c6806586d6 0x134c0868057066e 0x7c02880530256) (w 0x3c11982290456 0x71435b8017093e 0x24a405980171252 0x1944524057802e)) (q (w 0x134c02b86b5021a 0x127c0fd805100a6 0x3c11582290466 0x4d2028c017003e) (w 0x1a9a029c22d00be 0x4426987250212 0x1ad402886b90452 0x3c00b801f00a6)))) (q (q (q (w 0x43404d4011893e 0x1a9c120809c802f 0x1ad40e784d304aa 0x128c392800f002e) (w 0x4c435d400f8022 0x16fa007c6b5001e 0x642008c5df0152 0x255c1f4401781ca)) (q (w 0x71c2fa801f836a 0x78c0454051805a 0x202bc0a900a7 0x6043801b00f6) (w 0x17e16080710189 0x19601380530a79 0x151c07980a9128a 0x171c0e3851500be))) (q (q (w 0x17e05d86e70052 0x189c2a280a10bb9 0x16c02e80008103 0x154c2a385550766) (w 0x9c040803b0a6a 0x2ec3738029030a 0x603b805f038a 0xec00082bb00a1)) (q (w 0x16e054806480a3 0x155402d801f0a75 0xaec02885410a8e 0x603b80010052) (w 0x9c00180850071 0xec01681c70bea 0x5440ca401f8002 0x14f400c80ae80a3))))) (q (q (q (q (w 0x401380030072 0x6600f805f0a82 0x1b9c00c886d121d 0x6600f85450176) (w 0xaec00c80c700ed 0x2c402740018002 0x2ec25d813b128a 0x2ec03580628033)) (q (w 0x1ecc314401f8352 0x294057404f8052 0x17740d6804f0072 0x71c2fa80270006) (w 0x4ea02fc02d0c4e 0xecc041406384ba 0x27c01386370a1e 0x18c01480190966))) (q (q (w 0x17c038800100be 0x1e8432440198002 0xa9c2f140638c2e 0xa9c2d940658bb6) (w 0x284032406b8b56 0x1ac0008005004e 0x18c03880050002 0x402f8019000a)) (q (w 0x6401480788033 0x18a032c00100be 0x1cc0328005003e 0x66000805f0032) (w 0xc0c08681dd0085 0x12401f801d015e 0xc2ee81ad009e 0x186c3048621004e)))) (q (q (q (w 0xb431381c70bea 0x6600080190076 0x13540ee80af1285 0x27c2478945023a) (w 0x224098853a803b 0x2514036819d032e 0x12cc002401f8032 0x151c01fc2a70a96)) (q (w 0x65c0a880668087 0x1240ce87b28093 0x15142a9800101a2 0x72024c0190aaa) (w 0xe400c8541003e 0x251403d80030092 0x15542a1804300da 0x151400085470052))) (q (q (w 0xfa00ec0190a7a 0x9c2a28001128a 0x150c00c8547003a 0x206c009401d8032) (w 0x2ec37386ad00ba 0x151c2a182550016 0x15142a985350a92 0xa42aa853d0a9a)) (q (w 0x4e017801d0032 0x6c03681b5032d 0x71c016801302be 0x11c01c40198076) (w 0x14400b8336803b 0xd0c08740178606 0x1ec02d8054803f 0x1554259894500fa)))))))) (q (q (q (q (q (w 0x150c2a280d10052 0xbe00c85470002 0x1f2c1aa81210a9d 0x206c05f84d90612) (w 0x1b9c35684ed00ba 0x4c05d80b70016 0xa42aa85450a6a 0x142a68255063a)) (q (w 0x642a38543005e 0x21402d853a8017 0x152c15389450006 0x401780390016) (w 0x15542a385450a82 0x2e00c85430052 0x5c3e5801f0a9d 0x12ec276847b1162))) (q (q (w 0x2dc055854d047e 0xbc00280930176 0x14e44a282a70a96 0x15542a1800b004e) (w 0x642a280290a8e 0x11e2000c0010026 0xb400081c7022a 0x4302807e800b)) (q (w 0x8ac00783688017 0xa32003c007001a 0x40dd83eb0316 0xc423c8010801b) (w 0x401280cd00da 0x1b9c0558075006a 0x1d5417a400f8176 0x160e380050246)))) (q (q (q (w 0x1841b481250015 0xaec03d8251001a 0x1dfc0688189013a 0x12ec12084bf015a) (w 0xa4010800b8176 0x1405b87470272 0x57c3aa8556801b 0x2c2ef401391a2)) (q (w 0x1dfc0208069001a 0x2dc3a38139015a 0x3c0468013000a 0x176c0298618800b) (w 0x4c00285c50132 0x16007808d0052 0x2e2bd80150bb9 0x344043829902b9))) (q (q (w 0x2fc13184a704b6 0x1a426e807b0056 0x12c3c981510016 0x10401280cd00da) (w 0x1ab437383530006 0x4e4056877f0176 0xd400780b70e8e 0x15e400a400b800a)) (q (w 0x1401a800b0bb6 0x1605b87470272 0x22e4092800700fd 0x42003c0290002) (w 0x49c44a400b8062 0x1b43c9800b01ba 0x1b9c0558025019a 0x1400380350176))))) (q (q (q (q (w 0xc014800f011a 0x2ac2348022800b 0xc41d80e501f2 0x76a003c00500de) (w 0x213c08685610146 0x188430d8629046a 0x2e0018029038e 0x173a006c16d0139)) (q (w 0x35a007c10900ae 0x3c31785c9090e 0x3e120809f091e 0x340078011006d) (w 0xa400280970482 0x2c00d806d08f2 0x131c00280970002 0x1c05b84ed0176))) (q (q (w 0xec412c81048017 0x18441428305072e 0xa400086090c16 0x25c05b87470016) (w 0x11a002c005000e 0x2ec373803d10da 0x160028007805a 0x11c2d783a30ab1)) (q (w 0x131c014838710da 0x2e01680bb0dce 0x2a003c027000d 0x71a002c005004e) (w 0x2400e400b8066 0x334036804c8013 0x2ec37380050002 0x4005801c8003)))) (q (w 0x9c0224001800a 0x2401640018002 0x16411780848013 0x400480050006) (w 0x380050072 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h90 h95 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have good : Claims4 f s2084361 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1539 90),Z3221,Z4098⟩,⟨Z546,Z2065,Z3589,Z546⟩,⟨(R (R Z965 u81 81) u84 84),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3835,(R (R Z965 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2804 u86 86) u114 114),Z4011,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1663 1) 34),Z3323,(R Z4119 u107 107)⟩,⟨(R u15 Z630 15),(R u98 Z2151 98),Z3635,(R u15 Z630 15)⟩,⟨Z1046,Z2598,Z3879,Z1046⟩,⟨Z1400,Z2947,Z4033,Z1400⟩⟩,⟨⟨(R u65 Z239 65),Z1763,Z3463,Z4151⟩,⟨Z722,Z2233,Z3735,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2673 u36 36),Z3927,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1436 90),(R u90 Z2995 90),Z4051,(R u90 Z1436 90)⟩⟩,⟨⟨Z455,Z1905,Z3538,Z455⟩,⟨(R u18 Z890 18),Z2336,Z3791,(R u18 Z890 18)⟩,⟨(R u90 Z1264 90),Z2736,(R Z3950 u107 107),(R u90 Z1264 90)⟩,⟨Z1503,Z3113,Z4071,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1619,(R (R Z3226 u125 125) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨(R (R Z564 u79 79) u107 107),Z2080,Z3595,(R (R Z564 u79 79) u107 107)⟩,⟨(R u18 Z974 18),Z2512,Z3842,(R u18 Z974 18)⟩,⟨Z1355,Z2898,Z4019,Z1355⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1689 65) 98),Z3331,(R Z4123 u107 107)⟩,⟨(R u15 Z634 15),(R u98 Z2163 98),Z3683,(R u15 Z634 15)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2620 u55 55) u59 59),Z3883,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1404,(R (R Z2960 u123 123) u125 125),Z4037,Z1404⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R u98 Z1827 98),Z3488,Z4156⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u112 Z2266 112),Z3741,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u86 86),Z2690,Z3932,(R (R (R Z1229 u72 72) u84 84) u86 86)⟩,⟨Z1455,Z3003,(R Z4055 u109 109),Z1455⟩⟩,⟨⟨(R u90 Z497 90),(R u98 Z1936 98),Z3543,(R u90 Z497 90)⟩,⟨Z926,Z2348,Z3799,Z926⟩,⟨Z1273,(R (R Z2752 u119 119) u125 125),Z3957,Z1273⟩,⟨Z1510,(R (R Z3120 u123 123) u128 128),Z4076,Z1510⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1630 u16 16) u24 24) u31 31),(R u63 Z3266 63),(R Z4109 u103 103)⟩,⟨(R Z616 u68 68),Z2117,Z3615,(R Z616 u68 68)⟩,⟨Z1027,(R (R Z2538 u81 81) u114 114),Z3859,Z1027⟩,⟨(R (R Z1367 u31 31) u59 59),Z2912,(R Z4023 u107 107),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3339,(R Z4129 u109 109)⟩,⟨Z652,Z2185,Z3703,Z652⟩,⟨(R u18 Z1081 18),(R (R Z2642 u119 119) u123 123),Z3891,(R u18 Z1081 18)⟩,⟨(R u90 Z1421 90),Z2965,Z4042,(R u90 Z1421 90)⟩⟩,⟨⟨Z429,Z1852,Z3495,Z4160⟩,⟨Z815,(R Z2273 u107 107),Z3763,Z815⟩,⟨Z1235,(R (R Z2699 u84 84) u114 114),Z3937,Z1235⟩,⟨(R (R Z1473 u31 31) u61 61),Z3071,Z4061,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z519 15),(R Z1955 u104 104),Z3572,(R u15 Z519 15)⟩,⟨Z937,(R u112 Z2368 112),Z3806,Z937⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2762,Z3981,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1520,Z3193,(R Z4080 u103 103),Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3273 63),(R Z4113 u103 103)⟩,⟨(R u15 Z620 15),(R u34 Z2131 34),Z3619,(R u15 Z620 15)⟩,⟨Z1038,(R u34 (R u18 Z2560 18) 34),Z3868,Z1038⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4029,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),Z3451,Z4141⟩,⟨(R (R Z693 u6 6) u16 16),(R (R Z2196 u47 47) u59 59),Z3721,(R (R Z693 u6 6) u16 16)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2647,Z3923,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1427,(R Z2990 u26 26),Z4047,Z1427⟩⟩,⟨⟨(R u65 Z447 65),Z1872,Z3517,Z4164⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2300 u47 47) u61 61),Z3774,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1254,(R (R Z2724 u55 55) u61 61),Z3944,Z1254⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3093 u59 59),Z4066,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z529 15),(R u40 (R u8 Z2021 8) 40),Z3578,(R u15 Z529 15)⟩,⟨Z961,(R Z2380 u109 109),Z3826,Z961⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2782,(R Z3993 u103 103),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u90 Z1532 90),(R Z3199 u61 61),Z4092,(R u90 Z1532 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1542,Z3223,Z4099⟩,⟨(R (R Z560 u79 79) u107 107),Z2067,Z3591,(R (R Z560 u79 79) u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),Z2488,Z3837,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1337 90),(R (R Z2805 u86 86) u114 114),Z4013,(R u90 Z1337 90)⟩⟩,⟨⟨(R Z139 u68 68),(R u34 (R u1 Z1666 1) 34),Z3325,(R Z4120 u107 107)⟩,⟨(R u15 Z631 15),(R u98 Z2154 98),Z3639,(R u15 Z631 15)⟩,⟨Z1064,(R (R Z2615 u55 55) u59 59),Z3880,Z1064⟩,⟨Z1401,Z2948,Z4034,Z1401⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z1764,Z3464,Z4153⟩,⟨Z723,(R u112 Z2261 112),Z3737,Z723⟩,⟨(R (R Z1180 u95 95) u119 119),Z2678,(R Z3928 u103 103),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1439,Z2997,Z4052,Z1439⟩⟩,⟨⟨Z460,(R u40 (R u34 Z1906 34) 40),Z3539,Z460⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2337,Z3792,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 Z1265 90),(R (R Z2747 u119 119) u125 125),(R Z3951 u109 109),(R u90 Z1265 90)⟩,⟨Z1504,Z3117,Z4073,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z3227 u125 125) u128 128),(R (R Z4104 u103 103) u109 109)⟩,⟨Z565,Z2086,Z3596,Z565⟩,⟨(R u18 Z985 18),Z2513,Z3849,(R u18 Z985 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4020,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1692 65) 98),Z3333,(R Z4125 u109 109)⟩,⟨Z637,Z2166,Z3684,Z637⟩,⟨(R (R Z1072 u81 81) u86 86),Z2624,Z3884,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1412,(R (R Z2961 u123 123) u125 125),(R Z4038 u103 103),Z1412⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1828 98),Z3489,Z4157⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u112 Z2267 112),Z3742,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z2694 u114 114),Z3934,(R (R Z1230 u84 84) u86 86)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u90 Z3004 90),Z4057,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z498,(R u98 Z1937 98),Z3553,Z498⟩,⟨Z934,(R Z2351 u48 48),Z3800,Z934⟩,⟨Z1274,Z2753,Z3958,Z1274⟩,⟨Z1514,(R (R Z3122 u123 123) u128 128),Z4077,Z1514⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z1631 u16 16) u24 24) u31 31),(R u63 Z3268 63),(R Z4110 u103 103)⟩,⟨(R Z617 u68 68),(R u34 Z2122 34),Z3616,(R Z617 u68 68)⟩,⟨Z1032,(R (R Z2539 u81 81) u114 114),Z3860,Z1032⟩,⟨Z1370,Z2922,(R Z4024 u109 109),Z1370⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1730 98),Z3341,(R Z4130 u109 109)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z2191 u47 47) u59 59),Z3716,(R (R Z666 u79 79) u109 109)⟩,⟨Z1129,(R Z2643 u119 119),Z3918,Z1129⟩,⟨(R u90 Z1423 90),Z2966,Z4044,(R u90 Z1423 90)⟩⟩,⟨⟨(R u65 Z441 65),Z1854,Z3496,Z4161⟩,⟨(R u112 Z816 112),Z2283,Z3765,(R u112 Z816 112)⟩,⟨Z1247,Z2700,Z3938,Z1247⟩,⟨Z1478,Z3085,Z4062,Z1478⟩⟩,⟨⟨Z522,(R u40 Z1959 40),Z3574,Z522⟩,⟨Z938,(R u112 Z2369 112),Z3809,Z938⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2768,Z3983,(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u90 Z1527 90),Z3195,(R Z4081 u107 107),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1655 u95 95) u128 128),(R Z3290 u48 48),(R (R Z4114 u107 107) u109 109)⟩,⟨(R u15 Z621 15),(R u34 Z2134 34),Z3620,(R u15 Z621 15)⟩,⟨Z1039,(R u34 (R u18 Z2561 18) 34),Z3873,Z1039⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),Z4030,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1739 98),Z3452,Z4145⟩,⟨(R (R Z695 u6 6) u16 16),Z2223,Z3722,(R (R Z695 u6 6) u16 16)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2652,Z3924,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1430,(R Z2991 u26 26),Z4048,Z1430⟩⟩,⟨⟨(R u65 Z449 65),Z1877,Z3521,Z4165⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2302 u47 47) u61 61),Z3786,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1256 u26 26),(R (R Z2726 u55 55) u61 61),Z3945,(R Z1256 u26 26)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3094 u59 59),(R Z4067 u103 103),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z530 15),(R u40 (R u8 Z2027 8) 40),Z3579,(R u15 Z530 15)⟩,⟨Z962,(R u112 (R u111 Z2462 111) 112),Z3827,Z962⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2787,(R Z3995 u107 107),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u90 Z1533 90),(R Z3200 u61 61),Z4094,(R u90 Z1533 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1545 90),(R (R Z3224 u125 125) u128 128),Z4100⟩,⟨(R (R Z561 u79 79) u107 107),Z2076,Z3593,(R (R Z561 u79 79) u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),Z2499,Z3840,(R (R Z967 u81 81) u84 84)⟩,⟨Z1341,Z2859,Z4017,Z1341⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u34 (R u1 Z1668 1) 34),Z3327,(R Z4121 u107 107)⟩,⟨(R u15 Z632 15),(R u98 Z2157 98),Z3641,(R u15 Z632 15)⟩,⟨Z1065,(R (R Z2616 u55 55) u59 59),Z3881,Z1065⟩,⟨Z1402,Z2958,Z4035,Z1402⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z1793 u103 103) u107 107),Z3465,Z4154⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u112 Z2262 112),Z3738,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2679,(R Z3929 u107 107),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1447,(R u90 Z2998 90),(R Z4053 u103 103),Z1447⟩⟩,⟨⟨Z472,(R u40 (R u34 Z1916 34) 40),Z3540,Z472⟩,⟨Z917,Z2338,Z3793,Z917⟩,⟨(R u90 Z1268 90),(R (R Z2748 u119 119) u125 125),Z3955,(R u90 Z1268 90)⟩,⟨Z1508,(R (R Z3118 u123 123) u128 128),Z4074,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1628 u24 24) u31 31),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4106 u103 103)⟩,⟨(R Z613 u68 68),(R (R Z2111 u107 107) u109 109),Z3613,(R Z613 u68 68)⟩,⟨Z1023,Z2525,Z3854,Z1023⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4021,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 (R u65 Z1694 65) 98),Z3335,(R Z4127 u109 109)⟩,⟨Z638,Z2172,Z3686,Z638⟩,⟨(R (R Z1074 u81 81) u86 86),Z2630,Z3885,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1413,(R Z2962 u123 123),(R Z4039 u107 107),Z1413⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1839 98),Z3491,Z4158⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u112 Z2268 112),Z3745,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R Z2696 u84 84) u114 114),Z3935,(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u90 Z3007 90),Z4059,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z512,(R u98 Z1948 98),Z3559,Z512⟩,⟨Z935,(R Z2355 u48 48),Z3803,Z935⟩,⟨Z1277,Z2755,Z3959,Z1277⟩,⟨Z1515,(R Z3123 u128 128),Z4078,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1646,(R u63 Z3269 63),(R Z4111 u103 103)⟩,⟨Z618,(R u34 Z2125 34),Z3617,Z618⟩,⟨Z1033,(R u34 (R u18 Z2551 18) 34),Z3861,Z1033⟩,⟨(R (R Z1389 u95 95) u123 123),Z2932,Z4026,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1731 98),Z3366,(R Z4131 u109 109)⟩,⟨Z671,(R (R Z2193 u47 47) u59 59),Z3718,Z671⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2645 u119 119) u123 123),Z3920,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u90 Z1424 90),Z2968,Z4045,(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z443 65),Z1866,Z3498,Z4162⟩,⟨(R u112 Z819 112),(R (R Z2297 u47 47) u61 61),Z3771,(R u112 Z819 112)⟩,⟨Z1248,(R (R Z2721 u55 55) u61 61),Z3939,Z1248⟩,⟨(R (R Z1495 u95 95) u125 125),Z3091,Z4063,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3575,(R u15 Z524 15)⟩,⟨Z940,(R u112 Z2370 112),Z3816,Z940⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2779,Z3985,(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1529,Z3197,(R Z4082 u107 107),Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1656 u95 95) u128 128),Z3317,(R Z4116 u107 107)⟩,⟨(R u15 Z622 15),(R u98 Z2145 98),Z3632,(R u15 Z622 15)⟩,⟨Z1043,Z2594,Z3874,Z1043⟩,⟨Z1394,(R (R Z2938 u59 59) u61 61),Z4031,Z1394⟩⟩,⟨⟨(R u65 Z237 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3460,Z4147⟩,⟨Z720,Z2226,Z3724,Z720⟩,⟨Z1156,Z2656,Z3925,Z1156⟩,⟨(R u90 Z1432 90),Z2992,Z4049,(R u90 Z1432 90)⟩⟩,⟨⟨(R u65 Z450 65),Z1888,Z3524,Z4166⟩,⟨(R u18 (R u1 Z838 1) 18),Z2329,Z3787,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1259 u26 26),Z2732,Z3946,(R Z1259 u26 26)⟩,⟨Z1500,(R Z3096 u59 59),(R Z4068 u107 107),Z1500⟩⟩,⟨⟨(R u15 Z531 15),(R (R u40 (R Z2032 u36 36) 40) u48 48),Z3581,(R u15 Z531 15)⟩,⟨Z963,(R u112 (R u111 Z2465 111) 112),Z3830,Z963⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2793,Z4005,(R u90 (R u82 Z1331 82) 90)⟩,⟨Z1536,(R Z3201 u61 61),Z4095,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1606,(R (R Z3225 u125 125) u128 128),Z4102⟩,⟨(R (R Z563 u79 79) u107 107),Z2077,Z3594,(R (R Z563 u79 79) u107 107)⟩,⟨(R u18 Z972 18),Z2511,Z3841,(R u18 Z972 18)⟩,⟨Z1343,(R (R Z2881 u24 24) u55 55),Z4018,Z1343⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1669 1) 34),Z3328,(R Z4122 u107 107)⟩,⟨(R u15 Z633 15),(R u98 Z2160 98),Z3670,(R u15 Z633 15)⟩,⟨Z1069,(R (R Z2619 u55 55) u59 59),Z3882,Z1069⟩,⟨Z1403,(R (R Z2959 u123 123) u125 125),Z4036,Z1403⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z1794 u103 103) u107 107),Z3467,Z4155⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z2265,Z3739,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1217,Z2681,(R Z3930 u109 109),Z1217⟩,⟨Z1452,(R u90 Z3001 90),(R Z4054 u107 107),Z1452⟩⟩,⟨⟨(R u90 Z488 90),(R u40 (R u34 Z1917 34) 40),Z3542,(R u90 Z488 90)⟩,⟨Z922,Z2339,Z3797,Z922⟩,⟨(R u90 Z1271 90),(R (R Z2750 u119 119) u125 125),Z3956,(R u90 Z1271 90)⟩,⟨Z1509,(R (R Z3119 u123 123) u128 128),Z4075,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1629 u16 16) u31 31),(R u63 Z3265 63),(R Z4108 u103 103)⟩,⟨Z614,(R (R Z2112 u107 107) u109 109),Z3614,Z614⟩,⟨Z1025,(R (R Z2537 u81 81) u114 114),Z3858,Z1025⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4022 u103 103),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),(R u98 (R u65 Z1695 65) 98),Z3337,(R Z4128 u109 109)⟩,⟨Z650,Z2174,Z3690,Z650⟩,⟨(R Z1075 u81 81),(R (R Z2641 u119 119) u123 123),Z3886,(R Z1075 u81 81)⟩,⟨(R Z1415 u26 26),(R (R Z2964 u123 123) u125 125),(R Z4040 u109 109),(R Z1415 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1850 u68 68) u104 104),Z3493,Z4159⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z2269,Z3756,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u86 86),(R (R Z2697 u84 84) u114 114),Z3936,(R (R (R Z1234 u72 72) u84 84) u86 86)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u90 Z3010 90),Z4060,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1950 98),Z3560,(R u15 Z518 15)⟩,⟨Z936,(R u112 Z2367 112),Z3805,Z936⟩,⟨Z1280,Z2757,Z3960,Z1280⟩,⟨Z1516,Z3177,(R Z4079 u103 103),Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1649,(R u63 Z3271 63),(R Z4112 u103 103)⟩,⟨(R u15 Z619 15),(R u34 Z2128 34),Z3618,(R u15 Z619 15)⟩,⟨Z1037,(R u34 (R u18 Z2557 18) 34),Z3866,Z1037⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),Z4028,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),Z3405,(R Z4132 u109 109)⟩,⟨(R (R Z692 u6 6) u16 16),(R (R Z2195 u47 47) u59 59),Z3719,(R (R Z692 u6 6) u16 16)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2646 u119 119) u123 123),Z3922,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1426,Z2971,Z4046,Z1426⟩⟩,⟨⟨(R u65 Z446 65),Z1867,Z3505,Z4163⟩,⟨(R u112 Z822 112),(R (R Z2299 u47 47) u61 61),Z3773,(R u112 Z822 112)⟩,⟨Z1251,(R (R Z2722 u55 55) u61 61),Z3943,Z1251⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3092 u59 59),Z4064,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z525 15),(R u40 (R u8 Z2015 8) 40),Z3577,(R u15 Z525 15)⟩,⟨Z960,(R u112 Z2371 112),Z3823,Z960⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2781,Z3987,(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1530,(R Z3198 u61 61),(R Z4084 u109 109),Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1657 u95 95) u128 128),Z3318,(R Z4118 u107 107)⟩,⟨Z628,(R u98 Z2148 98),Z3633,Z628⟩,⟨Z1044,Z2597,Z3875,Z1044⟩,⟨Z1399,Z2946,Z4032,Z1399⟩⟩,⟨⟨(R u65 Z238 65),Z1746,Z3462,Z4149⟩,⟨Z721,Z2227,Z3733,Z721⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2670 u36 36),Z3926,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1433 90),Z2994,Z4050,(R u90 Z1433 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1900 u103 103) u109 109),Z3536,Z4167⟩,⟨(R u18 (R u1 Z840 1) 18),Z2335,Z3789,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1262 90),Z2733,(R Z3949 u103 103),(R u90 Z1262 90)⟩,⟨Z1502,Z3111,(R Z4069 u109 109),Z1502⟩⟩,⟨⟨Z541,Z2064,Z3582,Z541⟩,⟨(R (R Z964 u81 81) u84 84),(R u112 (R u111 Z2468 111) 112),Z3833,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2802 u86 86) u114 114),Z4009,(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u90 Z1538 90),Z3220,Z4096,(R u90 Z1538 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
