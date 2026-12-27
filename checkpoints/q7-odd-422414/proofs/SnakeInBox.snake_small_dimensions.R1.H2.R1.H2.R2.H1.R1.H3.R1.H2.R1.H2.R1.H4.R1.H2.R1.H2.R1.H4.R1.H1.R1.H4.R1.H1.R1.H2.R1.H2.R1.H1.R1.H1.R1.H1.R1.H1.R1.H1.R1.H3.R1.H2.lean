import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2082677 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879702673) (lf 136903762043033) (lf 3506539)) (node (lf 927837190414786694) (lf 33539064487979) (lf 62129454243913) (lf 102265050841116)) (node (lf 32437673615379) (lf 1646665) (lf 2007157) (lf 133053792796736)) (node (lf 56628540137479) (lf 114912858316945) (lf 3440943) (lf 56628540137479))) (node (node (lf 13355901063) (lf 133603213631667) (lf 1810525) (lf 3342709)) (node (lf 10403111059) (lf 35738222026797) (lf 1630362445917470794) (lf 548894)) (node (lf 981870491076804746) (lf 50033081294923) (lf 136905574121688) (lf 131955757547606)) (node (lf 1515697) (lf 102158438002440724053245970) (lf 3506491) (lf 1515697))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 6510321753) (lf 3539327)) (node (lf 47832446984211) (lf 106115490054320) (lf 13429734148748914294828) (lf 105564793733166)) (node (lf 2080563215) (lf 1679437) (lf 8657969217) (lf 16643981413)) (node (lf 129205167022219) (lf 14832836821) (lf 3342667) (lf 129205167022219))) (node (node (lf 25840603750411) (lf 66524816023607) (lf 1892455) (lf 100065759117336)) (node (lf 119307280507029) (lf 56630151028807) (lf 132506990543024) (lf 117660227125306)) (node (lf 4362313745) (lf 1504246261309063238) (lf 3162391) (lf 4362313745)) (node (lf 1360113478899384334) (lf 14430134471) (lf 3318163) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 132503030849681) (lf 1117012018828214424) (lf 3342701)) (node (lf 936845489248256140) (lf 1414163272303001642) (lf 136905372803303) (lf 119857237147676)) (node (lf 50031738740763) (lf 7047159881) (lf 13724918087123332661300) (lf 16107044931)) (node (lf 15503581351) (lf 132505178579089) (lf 3178801) (lf 15503581351))) (node (node (lf 10268778631) (lf 133053390700723) (lf 14832853205) (lf 3449251)) (node (lf 14161436819) (lf 12953559227) (lf 130307900334283) (lf 786462)) (node (lf 86322065875085) (lf 50033081278475) (lf 16443613405) (lf 14630559834)) (node (lf 1908921) (lf 133605092909203) (lf 3375425) (lf 1908921))) (node (node (lf 13624369291) (lf 101717107957927) (lf 63229100089443) (lf 95667175669776)) (node (lf 47832446984199) (lf 106115490054320) (lf 16175177933) (lf 102266795671606)) (node (lf 2080612369) (lf 7315529805) (lf 3195139) (lf 131957099724906)) (node (lf 3288703019) (lf 16443416725) (lf 3490127) (lf 3288703019))) (node (node (lf 43433863536647) (lf 11511056563710617616408) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 828746454143238280) (lf 56630687883271) (lf 64329148424243) (lf 128655343566906)) (node (lf 6509764625) (lf 14027448523) (lf 3473695) (lf 6509764625)) (node (lf 96768768688270) (lf 1777753) (lf 3162467) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 132504104607889) (lf 1558296054712647754) (lf 3457393)) (node (lf 1812127763) (lf 103916399648939) (lf 16712016103) (lf 131951865233436)) (node (lf 85232590957988797898440714) (lf 13490512009) (lf 136355885498580) (lf 126457662455886)) (node (lf 100617059360903) (lf 50033618231379) (lf 3424567) (lf 100617059360903))) (node (node (lf 1138699) (lf 7852171315) (lf 14832803997) (lf 3219847)) (node (lf 116558702747794) (lf 1581121) (lf 129758144512202) (lf 16107044894)) (node (lf 846763051944411276) (lf 129206509478091) (lf 16376496316) (lf 827488)) (node (lf 32438747504683) (lf 1744981) (lf 3227973) (lf 32438747504683))) (node (node (lf 112710479093899) (lf 101167352135830) (lf 133606435250403) (lf 113259361976336)) (node (lf 100615582834823) (lf 811075) (lf 62129722695729) (lf 119858981978166)) (node (lf 4362330137) (lf 15906480331) (lf 3326211) (lf 4362330137)) (node (lf 7315267629) (lf 48934106488855) (lf 3342675) (lf 7315267629))) (node (node (lf 113809185431691) (lf 16711622839) (lf 127008828350631) (lf 126454038577176)) (node (lf 972878684850667656) (lf 127008023060679) (lf 1666395090623021106) (lf 113262583201856)) (node (lf 352291) (lf 62127843434573) (lf 3195173) (lf 352291)) (node (lf 35737416622125) (lf 66526426882073) (lf 3424615) (lf 35737416622125)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 14832853203) (lf 3506547)) (node (lf 10134659219) (lf 103366643761306) (lf 16712016073) (lf 11677319198)) (node (lf 120407060603019) (lf 15638143177) (lf 13872528070710125068344) (lf 14362083414)) (node (lf 1450151) (lf 50033618214931) (lf 3277113) (lf 1450151))) (node (node (lf 5033385995) (lf 1499191) (lf 1794255) (lf 3408255)) (node (lf 47830836387863) (lf 4362543153) (lf 129207784521898) (lf 14362001443)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 8658034801) (lf 16241279072)) (node (lf 58827026554891) (lf 14564368595) (lf 3211591) (lf 58827026554891))) (node (node (lf 25839664226315) (lf 35737953558581) (lf 827491) (lf 131951059927056)) (node (lf 118209782145159) (lf 1745097) (lf 13577380161131920359472) (lf 131953610063926)) (node (lf 6510092319) (lf 15906611405) (lf 3514795) (lf 6510092319)) (node (lf 26941189316623) (lf 1540278906820018198) (lf 3490135) (lf 26941189316623))) (node (node (lf 113811198697611) (lf 136902151184537) (lf 127558852591782) (lf 136349643374616)) (node (lf 50029859676187) (lf 127008023044231) (lf 134156727894226) (lf 12885729344)) (node (lf 1368103) (lf 53331750412305) (lf 3326245) (lf 1368103)) (node (lf 62126769446959) (lf 136903762043093) (lf 3309929) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 16174686383) (lf 136903762026649) (lf 3178861)) (node (lf 792713258540826760) (lf 33539064487963) (lf 66528037642313) (lf 105563585773596)) (node (lf 50029859659795) (lf 5436416071) (lf 66528306159701) (lf 136352327729216)) (node (lf 10847144907794593103878) (lf 132505178595529) (lf 3457327) (lf 10847144907794593103878))) (node (node (lf 13356032135) (lf 133602945163411) (lf 53332555817045) (lf 3252619)) (node (lf 12013723795) (lf 11658617006051033448476) (lf 1630362445917470762) (lf 13825064990)) (node (lf 981886983818403986) (lf 58829174317131) (lf 136905574121656) (lf 133055269191766)) (node (lf 1450121) (lf 133605092925651) (lf 3522875) (lf 1450121))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 8657838169) (lf 83572547584016)) (node (lf 30238650327047) (lf 12953551032) (lf 16175177963) (lf 117659421818926)) (node (lf 17044242358287) (lf 5436448843) (lf 8657838145) (lf 128658296356966)) (node (lf 102266259726474) (lf 16443449557) (lf 3359055) (lf 102266259726474))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 57731273482311) (lf 102264782405656)) (node (lf 101715094462601) (lf 56630687899719) (lf 132506722107568) (lf 119859250413626)) (node (lf 6509797393) (lf 1504246261309063182) (lf 3277079) (lf 6509797393)) (node (lf 1360112928808026126) (lf 14430134423) (lf 3375457) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 12953460881) (lf 1794139) (lf 3285391)) (node (lf 936845489248256136) (lf 1414163272303001626) (lf 132506789404873) (lf 10469769244)) (node (lf 50031738707987) (lf 14027399367) (lf 16712114419) (lf 117661569302606)) (node (lf 12282290311) (lf 132505178546321) (lf 3309873) (lf 12282290311))) (node (node (lf 10268844169) (lf 133053122240658) (lf 14832853197) (lf 3473785)) (node (lf 86321931657363) (lf 12685107357) (lf 130307900334251) (lf 827422)) (node (lf 103914386186389) (lf 58829174300683) (lf 16443613373) (lf 126458467762266)) (node (lf 1908873) (lf 133605361344659) (lf 3522881) (lf 1908873))) (node (node (lf 13624500363) (lf 101717107957911) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 84023517438318590189256710) (lf 581699) (lf 131957302051020) (lf 105565330604086)) (node (lf 4362330141) (lf 7315628109) (lf 3227907) (lf 136355146301546)) (node (lf 4094009387) (lf 9003002018649834406036) (lf 3539279) (lf 4094009387))) (node (node (lf 43433863667727) (lf 11511308769138242387992) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 1666395641519816786) (lf 131953878499386)) (node (lf 6510092313) (lf 13893197967) (lf 3490079) (lf 6510092313)) (node (lf 96768768655502) (lf 53332287348821) (lf 3260771) (lf 96768768655502)))) (node (node (node (lf 10134560903) (lf 1080969475564880016) (lf 1558296054712647706) (lf 3482023)) (node (lf 5570224147) (lf 102816351084699) (lf 136905372803273) (lf 133051376877596)) (node (lf 102814874558611) (lf 14564335817) (lf 2039929) (lf 131955220676686)) (node (lf 127005875364007) (lf 63227757764691) (lf 3473719) (lf 127005875364007))) (node (node (lf 2885804043) (lf 4094107701) (lf 14832738461) (lf 3416479)) (node (lf 1237015) (lf 4362575929) (lf 129758144512170) (lf 16241279006)) (node (lf 990878240020267148) (lf 129207314784459) (lf 16376365244) (lf 15435874400)) (node (lf 58827026571307) (lf 6241820755) (lf 3293509) (lf 58827026571307))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 15705358563) (lf 117657408552976)) (node (lf 118207768879239) (lf 696393) (lf 13577380161132188991568) (lf 12214599734)) (node (lf 6509813785) (lf 13758980237) (lf 3350935) (lf 6509813785)) (node (lf 7315365933) (lf 1540279456911474758) (lf 3359063) (lf 7315365933))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 127558852821190) (lf 128653061865496)) (node (lf 972878684850651272) (lf 118210990497927) (lf 134706483716275) (lf 117660629778496)) (node (lf 417827) (lf 53331750412361) (lf 3227941) (lf 417827)) (node (lf 26941189365777) (lf 66526963769429) (lf 3457383) (lf 26941189365777)))) (node (node (node (lf 11208351879) (lf 63225878470707) (lf 14698569931) (lf 3539315)) (node (lf 10403094675) (lf 102816283967642) (lf 1117024664621465800) (lf 12214255646)) (node (lf 120409073885339) (lf 14564270217) (lf 13872528070709319761976) (lf 14362124374)) (node (lf 1515687) (lf 63227757748243) (lf 3391803) (lf 1515687))) (node (node (lf 5033517067) (lf 31339772796967) (lf 1761487) (lf 3441023)) (node (lf 47832447000599) (lf 8657575993) (lf 1941613) (lf 786467)) (node (lf 990895282651824268) (lf 129207314768011) (lf 8658034785) (lf 16643981408)) (node (lf 102816082649227) (lf 14832804051) (lf 3293511) (lf 102816082649227))) (node (node (lf 25840603766799) (lf 31339772813337) (lf 860261) (lf 136349106503696)) (node (lf 819738705199775878) (lf 1745101) (lf 132507057660081) (lf 136351656640566)) (node (lf 1946361873) (lf 15906480269) (lf 3547567) (lf 1946361873)) (node (lf 25841409253391) (lf 14564384979) (lf 3391835) (lf 25841409253391))) (node (node (lf 783705509597364358) (lf 16711622809) (lf 127008761233574) (lf 10469228572)) (node (lf 32437539397651) (lf 963883583378350214) (lf 134156727894194) (lf 126456722931776)) (node (lf 30239724199943) (lf 62128917192781) (lf 3211559) (lf 30239724199943)) (node (lf 62125695688721) (lf 119311441764505) (lf 3342697) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 136903761928345) (lf 3244397)) (node (lf 936828446616682632) (lf 33539064422427) (lf 13282196222757368004680) (lf 113260167282716)) (node (lf 32437673615371) (lf 7047028807) (lf 66528306159669) (lf 14362001475)) (node (lf 12282355879) (lf 114912858284177) (lf 3506479) (lf 12282355879))) (node (node (lf 7305658333200028598407) (lf 133603213598867) (lf 53332555817037) (lf 3375481)) (node (lf 14161207443) (lf 11658630518499183001628) (lf 1630362445917274154) (lf 14362001438)) (node (lf 981886983818403978) (lf 58829979623499) (lf 136905573990584) (lf 136353804124246)) (node (lf 1908913) (lf 133605361361107) (lf 3277117) (lf 1908913))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 12987084341976316444752) (lf 85771570872336)) (node (lf 47830836371463) (lf 12953551024) (lf 132507057873101) (lf 11677728814)) (node (lf 1288046537603203086) (lf 6241755211) (lf 3162371) (lf 131956831289446)) (node (lf 128654538793098) (lf 14564368533) (lf 3440975) (lf 128654538793098))) (node (node (lf 43433863536651) (lf 66524816023605) (lf 57731273482279) (lf 105563317338136)) (node (lf 119307280507017) (lf 56630687948871) (lf 1085497268139327664) (lf 12483035194)) (node (lf 6510092317) (lf 1504246261309030414) (lf 3293463) (lf 6510092317)) (node (lf 792729753094504590) (lf 14430036119) (lf 3490145) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 16174817457) (lf 51133398278171) (lf 3375473)) (node (lf 936845489248239752) (lf 1414163272302936090) (lf 16175145191) (lf 126454307012636)) (node (lf 50031738707979) (lf 14564270279) (lf 16443662549) (lf 119860592590926)) (node (lf 15503646887) (lf 941365585509941392) (lf 3359031) (lf 15503646887))) (node (node (lf 110511187435657) (lf 133053390676114) (lf 121510733389981) (lf 3539321)) (node (lf 117108525703317) (lf 12953559197) (lf 130307900137643) (lf 15435874334)) (node (lf 103914386186381) (lf 58829979607051) (lf 15906611389) (lf 131956025983066)) (node (lf 1044936280432230536) (lf 981902380739747986) (lf 3547567) (lf 1044936280432230536))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 106994141352965631956762658) (lf 102264245534736)) (node (lf 100615582834835) (lf 614467) (lf 1974385) (lf 113261912113206)) (node (lf 6509813789) (lf 14027432139) (lf 3260675) (lf 136355548954736)) (node (lf 7315234859) (lf 1761367) (lf 3162451) (lf 7315234859))) (node (node (lf 81605370651179753903570950) (lf 12953526455) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 972878684850667668) (lf 98531217821732469624815622) (lf 1666395641519816754) (lf 136351925076026)) (node (lf 6510092305) (lf 936862535504150670) (lf 3522847) (lf 6510092305)) (node (lf 96218677297294) (lf 53332287348809) (lf 3309923) (lf 96218677297294)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1558296054712582170) (lf 3391859)) (node (lf 3422773267) (lf 103366643826858) (lf 16712081641) (lf 136349911810076)) (node (lf 120407060603027) (lf 15638077641) (lf 13872528070710125199448) (lf 136353267253326)) (node (lf 127005338427527) (lf 63228026200147) (lf 3522871) (lf 127005338427527))) (node (node (lf 5033287691) (lf 7852204085) (lf 995415378645057692) (lf 3359103)) (node (lf 30238247673875) (lf 4362575921) (lf 129758144315562) (lf 16643981342)) (node (lf 990895282651873428) (lf 120410282221707) (lf 15839494332) (lf 15704342624)) (node (lf 32438747488267) (lf 7852433491) (lf 3342661) (lf 32438747488267))) (node (node (lf 112159850864778) (lf 100617260679318) (lf 16242229475) (lf 9664462864)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 13577380161132188991536) (lf 126456051843126)) (node (lf 4362330129) (lf 14832771277) (lf 3449251) (lf 4362330129)) (node (lf 1433647) (lf 1540279456911474710) (lf 3424599) (lf 1433647))) (node (node (lf 113809185431687) (lf 12953526425) (lf 127558852821158) (lf 131951596797976)) (node (lf 1269787) (lf 127007083520135) (lf 134706483585203) (lf 119859653066816)) (node (lf 811043) (lf 62127843434569) (lf 3260709) (lf 811043)) (node (lf 62125695688749) (lf 66526963769417) (lf 3506535) (lf 62125695688749)))) (node (node (node (lf 13355835527) (lf 63225610002451) (lf 14698504347) (lf 3277173)) (node (lf 12013707411) (lf 1548349) (lf 1925227) (lf 12482723870)) (node (lf 120409073868947) (lf 8560262142083443769480) (lf 136905641238713) (lf 126458199326806)) (node (lf 1368201) (lf 63228026183699) (lf 3440955) (lf 1368201))) (node (node (lf 10403029131) (lf 31339772698647) (lf 14631485646) (lf 3473791)) (node (lf 30238650327059) (lf 11806492703664571351088) (lf 62129722712109) (lf 15435874339)) (node (lf 2080595991) (lf 981897982156300426) (lf 8658034753) (lf 16107044965)) (node (lf 129205167055019) (lf 16443416787) (lf 3342663) (lf 129205167055019))) (node (node (lf 43432789811215) (lf 66524279136309) (lf 893029) (lf 85772107743256)) (node (lf 963870385950048390) (lf 14228750536) (lf 132506990739664) (lf 105565599039546)) (node (lf 4362313753) (lf 1695823) (lf 3383707) (lf 4362313753)) (node (lf 1360113478899417126) (lf 14564384967) (lf 3490139) (lf 1360113478899417126))) (node (node (lf 927820697673220230) (lf 1116998273120780440) (lf 1908841) (lf 95667980976156)) (node (lf 32437539397643) (lf 1035941177416278150) (lf 134156727763122) (lf 128655746220096)) (node (lf 56628540203047) (lf 62128917192777) (lf 3359023) (lf 56628540203047)) (node (lf 11216124835161333661712) (lf 136903762043081) (lf 3391851) (lf 11216124835161333661712))))) (node (node (node (node (lf 1204363) (lf 132504104607919) (lf 1117012018962530504) (lf 3309933)) (node (lf 7674638247921714299016) (lf 32439015923739) (lf 13282196226605860028488) (lf 117658213859356)) (node (lf 50029859659787) (lf 7047094345) (lf 13724904574675183108148) (lf 786499)) (node (lf 11745419399) (lf 132505178595473) (lf 3522863) (lf 11745419399))) (node (node (lf 84122371432583) (lf 102266796662930) (lf 53332555816989) (lf 3424633)) (node (lf 12013756563) (lf 106115557187741) (lf 1630361895557480490) (lf 14630469662)) (node (lf 981886983751221386) (lf 58829979639883) (lf 136904768684216) (lf 14630518874)) (node (lf 1515657) (lf 133604958691475) (lf 3350935) (lf 1515657))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 1859683) (lf 9663922192)) (node (lf 47832447049751) (lf 12953518256) (lf 15906726093) (lf 136351119769646)) (node (lf 2080612377) (lf 7315497035) (lf 3187075) (lf 136354877866086)) (node (lf 128655344099466) (lf 16443482325) (lf 3457359) (lf 128655344099466))) (node (node (lf 25840603750407) (lf 66524816023577) (lf 1612345848116297798) (lf 10201096216)) (node (lf 119307280490633) (lf 47834057990151) (lf 1990771) (lf 126456320278586)) (node (lf 4362280977) (lf 1504245711217672206) (lf 3244315) (lf 4362280977)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3514795) (lf 96768768688294)))) (node (node (node (lf 2617434119) (lf 16174686353) (lf 50033349713947) (lf 3441009)) (node (lf 1204243) (lf 1414162721943142426) (lf 136904835915977) (lf 128653330300956)) (node (lf 85231410240267290920763402) (lf 15638012103) (lf 16712114389) (lf 13825212494)) (node (lf 15503515783) (lf 1728595) (lf 3408183) (lf 15503515783))) (node (node (lf 13490069641) (lf 4094074931) (lf 14832853149) (lf 3187075)) (node (lf 116558434312338) (lf 105565801365660) (lf 129207851638955) (lf 15704342558)) (node (lf 121508719730829) (lf 99740291179273090748661770) (lf 16376496348) (lf 136354072559706)) (node (lf 1400875) (lf 1089988771796639890) (lf 3178821) (lf 1400875))) (node (node (lf 112709673787531) (lf 101167352135846) (lf 106994141370980030466244642) (lf 105562780467216)) (node (lf 118207768879251) (lf 680003) (lf 70926084186217) (lf 117659958689846)) (node (lf 2080579601) (lf 14832738507) (lf 3293443) (lf 2080579601)) (node (lf 4094042157) (lf 48934106587159) (lf 3293523) (lf 4094042157))) (node (node (lf 96216999387275) (lf 12416639129) (lf 128108608643239) (lf 10201333784)) (node (lf 7969822186296669536392) (lf 127007486189767) (lf 1666395641519685682) (lf 12885450816)) (node (lf 319523) (lf 1712209) (lf 3178789) (lf 319523)) (node (lf 1450033) (lf 66526963769431) (lf 3342691) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 1558295504352788506) (lf 3424627)) (node (lf 5570256915) (lf 103366643826842) (lf 16175145161) (lf 286750)) (node (lf 102814874558603) (lf 14027399305) (lf 13872528070710125199416) (lf 119861129461846)) (node (lf 127005875298439) (lf 63228026216531) (lf 3211577) (lf 127005875298439))) (node (node (lf 2885902347) (lf 7852236853) (lf 1794263) (lf 3383707)) (node (lf 30238650343447) (lf 8657575997) (lf 1062978719843958954) (lf 12885426211)) (node (lf 990895282651873420) (lf 129207314800843) (lf 3129472) (lf 16107044960)) (node (lf 58827831894059) (lf 7852466261) (lf 3162439) (lf 58827831894059))) (node (node (lf 1171471) (lf 1515577) (lf 16242262243) (lf 126453501706256)) (node (lf 118209782145171) (lf 1679561) (lf 13577380161132188794928) (lf 128655075131446)) (node (lf 6509813777) (lf 15906513101) (lf 3482023) (lf 6509813777)) (node (lf 26941189349415) (lf 1540279456911376406) (lf 3473751) (lf 26941189349415))) (node (node (lf 113811198713999) (lf 16711688377) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 32437673631771) (lf 127007486173319) (lf 133605898215603) (lf 12885688384)) (node (lf 1315106070263595042) (lf 62128917192783) (lf 3309861) (lf 1315106070263595042)) (node (lf 35737416622097) (lf 66526963769369) (lf 3539303) (lf 35737416622097)))) (node (node (node (lf 11208417415) (lf 102816619585683) (lf 990912328639266970) (lf 3309941)) (node (lf 14161191059) (lf 35738222026805) (lf 58830516477995) (lf 12885426206)) (node (lf 120409073868939) (lf 1663051) (lf 136905641107641) (lf 128657222615126)) (node (lf 1908903) (lf 102157552558725185994768402) (lf 3473723) (lf 1908903))) (node (node (lf 11476770955) (lf 30239992635415) (lf 53332555800657) (lf 3506559)) (node (lf 47830836371475) (lf 106115490054320) (lf 13429720636300764741676) (lf 16107044899)) (node (lf 2080595983) (lf 1053955576194228362) (lf 8657969249) (lf 16241279077)) (node (lf 129204361715851) (lf 14295916693) (lf 3162443) (lf 129204361715851))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 958565) (lf 10200793112)) (node (lf 1253401) (lf 1630279) (lf 132506990739632) (lf 113262180548666)) (node (lf 6509797401) (lf 44535523139655) (lf 3211535) (lf 6509797401)) (node (lf 1360113478899417102) (lf 14564384919) (lf 3539291) (lf 1360113478899417102))) (node (node (lf 927837190414786698) (lf 1531963) (lf 66528037642343) (lf 100066027552796)) (node (lf 50031738724379) (lf 1035945575462789254) (lf 133605831098546) (lf 131954281152576)) (node (lf 56628003266567) (lf 132505178595533) (lf 3408175) (lf 56628003266567)) (node (lf 12953460911) (lf 119311441666201) (lf 3457387) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3e32a81fb0d89 0xd823a8c45d097d 0xc4c16e475386ee 0x1d5e31485808eab) (w 0x11fc39d47598be2 0x10c03d475b8e66 0x1d7e05082968ebb 0x189a2d5c55b0b55)) (q (w 0x18a430747618c52 0x424372460f8c4e 0x1d8e22884728c4f 0x15f21ffc3ff05b9) (w 0x11fc28a457d8c6e 0x157431a85368ecb 0x1d9e31b86248abb 0x178c31ac6370c69))) (q (q (w 0x17842bb47698a6e 0x1dae16a81770b66 0x11b42f9c5570be5 0x1dbe0cd82508edb) (w 0x14dc31ac6350c49 0x16323b9c7650ee3 0x18dc30647758ece 0xe041c282dc8eef)) (q (w 0x15b62ad856c8ef3 0x12fc2d886230c09 0x6f40f644bf85aa 0x1dee0be81dc8b63) (w 0x1df6068819104a5 0x1a423bfc2210529 0x14da3c0c72d084e 0x156c32047838c7e)))) (q (q (q (w 0x184c2b447858a6e 0x33412845698b06 0x1e2605982508f0f 0x1a743c5c1b703bd) (w 0x55432a478d8d32 0x894004478f82b2 0x1e4e13082408f23 0x11d23cac4c309b9)) (q (w 0x100429347978326 0x1e6e28584fc8f33 0x1e7615682ab0db9 0x171a2f2c5e70bc9) (w 0x1e7e31e85c78c26 0x17223d0c287048d 0x15542c845c98bce 0x1e8e319859a8aab))) (q (q (w 0x14da3d2c2ab0dc9 0x1e142ca463b8c76 0xffe1fd83fe8f0b 0x48a3d3c5570b05) (w 0x1632091c125000e 0x1dd412241258c6e 0x175631485d48b1b 0x18942e9c6370ba5)) (q (w 0x37605080dc8eeb 0x14dc2c186130c79 0x161a3d4c1e10b07 0x17542e245878ab6) (w 0x9522e2c36507ae 0x10ac16e47ab8326 0x15662ac856a8f5b 0x1b4c37b82610e75))))) (q (q (q (q (w 0x1ebe2d782d48ad7 0x154e0bb85530af1 0x14922bcc04103d9 0x47c14c47b18a16) (w 0x1ed60cf85268f67 0x1ede14b80470529 0xb023dcc1bd03cd 0x1e8c2c747bb840e)) (q (w 0x1efe28584fa8f7b 0x170a3e0c4510965 0x18cc2ed46378c6e 0x1f0e28585208bb7) (w 0x1f16354853b0d69 0x1f1e29c853f0e75 0x1a9a3e4c4c909c1 0x14ec38147cb872e))) (q (q (w 0x14f439d47cd8dee 0x1b6a3e6c7cd0a86 0x16423e7c6d30a76 0x7b22c8c1e10eae) (w 0xe5c35947578326 0x1c0c23f86fe8fa3 0x6ec2bc82988fa7 0x1bcc2e286f08af3)) (q (w 0x1acc22486ae8b8b 0x1f5e22487348fab 0x1d1a216c42d0265 0x138a3ecc7330a76) (w 0x179c31f47db833e 0x1cdc29d874c8c7f 0x87c12847c78f8e 0xc6427147dd819a)))) (q (q (q (w 0x155c30847df8626 0x184631486168aaf 0x185e01f80430105 0x1f860d782150529) (w 0x15bc3f1c62f0a89 0x6e43f2c1770002 0x11f428b47e78366 0x1fae1fb85188fd3)) (q (w 0x13823f6c6330c29 0x151400047ef83de 0x18cc2bf45458a8e 0x19e22cdc59b0a8f) (w 0x1b1a12fc25f04c2 0xb72363c6ed036e 0x156c2d147f18706 0x168e13187ea8ab7))) (q (q (w 0x12e23f5c17d08d9 0x12e23f9c0470092 0x12ca022c043008a 0x140427647f58986) (w 0x1dde3bb85c28fef 0x1a7a3fcc4c30a5d 0x10a43d647fb84c2 0x1734317856e8f5b)) (q (w 0x151c30a47fd82ee 0x108428085328c2b 0x17fe30985fe8fff 0xa2a309c19903d1) (w 0x6dc25248018436 0x18ce31985fc9007 0x140429848058b1e 0xeba404c4bb100f)))))) (q (q (q (q (q (w 0x136c265480b877a 0x203625d853489b7 0xc6c0d6480f853a 0x204e2ad82889023) (w 0x11da40ac48b09b9 0x151c2fe447782f2 0x17f61e385348a8f 0x17362d7862f0b99)) (q (w 0x16fa40bc47d08cd 0xaa429945bf8c5e 0x206e0f784d69033 0x2076188830f0359) (w 0x17c240fc2630e05 0x163428b45f18c52 0x170e3b385c28b1b 0x18a626e81a509c1))) (q (q (w 0x149a3b3c21504a9 0x694293482188fa 0x1dbe3b782549047 0xb5400087e30b5d) (w 0x85c10c87e48b5f 0xb140d082c28fc7 0x209e1108254904b 0xa6a414c47d0a45)) (q (w 0xf0c297482b8442 0xbe01782dc905b 0x13e2417c30d05f5 0x6a42924831878e) (w 0x88427f45218a42 0x14dc31a85189067 0x10442ed86388c6b 0xca42d748358a6e)))) (q (q (q (w 0xc2c23c48378642 0x114427c4839862a 0x20f627a85109077 0x137a41fc5010a29) (w 0x12242714841841a 0xe641c885ae9087 0x211e23e84e2908b 0x212632181490cb9)) (q (w 0x1462309c61303d9 0x169c2e0484b84ae 0x1706000832f0aa2 0x13ea426c4c70961) (w 0x1e14121484f8442 0x214e15682c290a3 0x20aa42ac37709a5 0x123423a482b8382))) (q (q (w 0x143427c4857831a 0x14dc31f85d890b3 0x14da42dc3d70c7f 0x9bc12946398c72) (w 0xb0a42fc18b10bb 0x16d416a4861854e 0x218e22384b88b6b 0x216a2ecc5e70bb1)) (q (w 0x7043c8485b818e 0x219e2ad864090cb 0x1652434c537051e 0xddc26b45958b5a) (w 0x10ec17f836c8b5b 0x21b6084886890d7 0x1b02437c4c705b9 0x119a438c159058a))))) (q (q (q (q (w 0x684129487388fe 0x11d40cd852690eb 0x63423a48778922 0xbea43dc49110f3) (w 0x21f623984750046 0x111243fc50b09f1 0x142c29747698ed2 0x6bc18f84b49103)) (q (w 0x2216084828e9107 0x1052443c27304a5 0x16cc16a48898212 0x222e22384f88b67) (w 0x177216ac5cd05a9 0x219c29b45cd8bce 0xf2e05683ca8bbb 0xcf22f3c4290a5d))) (q (q (w 0x219e25984b10096 0x11122eec5dd0515 0xb943a9488d8842 0x224624484dc911f) (w 0x93a3cfc79f0a6d 0x2c2449c251003e 0x14e43b24895813a 0x141e22f85068ecb)) (q (w 0xcba176c2cb05d9 0x116c242432f859a 0x121e22d8486890b 0x1302284c45f0a11) (w 0xb3c1cf44c188ba 0xe8616783a0873f 0xbaa0c1c16f0305 0x5d422642cb8596)))) (q (q (q (w 0x112e0ba844a85d7 0x168a226c175089d 0x34442f444f8a76 0x170616685c08b47) (w 0x20da3f3c1710fcd 0xb3c4224837859a 0x153e2a78000908b 0x22a8c5510001)) (q (w 0x152c00045498a92 0x62a680008a97 0x5da2a6c56f02ed 0x15cc0bb456f8ae2) (w 0x15ce2ba81768ae3 0x14da0bbc57702ed 0x18f429b45758c82 0x15de31785e88a6f))) (q (q (w 0x15822dbc62f0b6d 0x18c42a445618c5e 0x15be318856e8a93 0x15c22a5c6230a95) (w 0x182c2f545718c46 0x630580008bd3 0x15922b9c60b0ae5 0x17842dd45658bc2)) (q (w 0x173e2f085ce8b77 0x16ca2a7c5e10a9d 0x169c2a845b38bc2 0xbae16882ea8aa3) (w 0x1132225c2d10895 0x1164175444d85a2 0x112e22c844a85d7 0x20f2226c4590899))))))) (q (q (q (q (q (q (w 0xd5c26d45a7877a 0x17861ac84e089b7 0x1dba2f5c0470389 0x11c090460b814a) (w 0x1dd41ea4623852e 0x1324314462f8a32 0xeee1dd88308c63 0x18f627d83bd09fd)) (q (w 0x18e2320c4830ed5 0xe3c445476f8bb6 0x20c605483ac8eeb 0xbac41ec5510bdd) (w 0x148c237824e90bf 0x222e154853488df 0xf621cec39d106d 0x18ba41bc2df0166))) (q (q (w 0x12ec40d40bb8176 0x206e25d84b08c5f 0x2244bc2570581 0x8543c448998036) (w 0x2ee13180ba8f13 0x17ea2fcc5b30bf1 0x130c433489b8aa2 0x15442de82ca913b)) (q (w 0x182e054860a913f 0xe82450c215052d 0xc9c41a42d585aa 0x1da61bb8768906b) (w 0x228e218843305b9 0xe8c1e548a58a6a 0x154c30443cb8a1a 0x22a60c6885c914f)))) (q (q (q (w 0x11ca416c3c11059 0x13b2245c2f10916 0xb12455c21b088e 0xab436048ad8422) (w 0x138418a84de915f 0x22ce22884b09163 0x22d628d82350a0d 0xe8e28683a309f1)) (q (w 0x154245ac8b50a29 0xd941b080350016 0x22e616f8472916f 0x128219fc351067d) (w 0x1a621a2c34b068a 0x11d245dc67d029a 0xa62187c47b061e 0x46c14b48bd8552))) (q (q (w 0x205e40b8794917f 0x1144459834f10cd 0xa5c27985309183 0xc4c18c879489e7) (w 0x231608b82989187 0x134428b48c78382 0xcf400383ac9193 0x17ae2f582969197)) (q (w 0x93a466c5010c69 0x26405848cf8442 0x135a468c0f101e6 0xfa429247778eee) (w 0xf6246ac25711a7 0x12c246bc39b017e 0xfe416e48d9898a 0xc3443e43f987fa))))) (q (q (q (q (w 0x100c16e48db88e6 0xd543aa48dd880a 0x7bc16347558782 0x238613c82c891bf) (w 0x18be29a862f0591 0x8aa426c3331099 0x238e14a8299014e 0x239631d861109d5)) (q (w 0x210a40dc31f1035 0x68429348e786de 0x23a6261849509be 0xe72475c02b01e1) (w 0x844174395872a 0x20be308863a873b 0x2202476c3ab09fd 0xd5416e48ef8f5a))) (q (q (w 0xb74264888091e3 0x13ea479c3a50f5a 0xb72418c4f91062 0x16fc19748f58662) (w 0x143c16e432f8f5e 0xf4c00882ca8b7f 0x20b420348f787aa 0x2362203c4c31186)) (q (w 0xb6421a48d98662 0x23ee154829491f3 0x19f2274c4e90485 0xdfc3f8467d915e) (w 0x230c41682dc8fe3 0x1234420482d8986 0x23f63b8851a915f 0x55c324820b10e1)))) (q (q (q (w 0x187a324c1590d82 0x19f432445b38b66 0x1b1434c8159029a 0x18662ec86188c93) (w 0x19f6248827b0a4d 0xf52438c2370a2d 0xe5c1e948ff872e 0x240e3c882969203)) (q (w 0x14c2482c215049d 0x1724300490786b2 0x24262ad828c8c03 0x104a485c1ef0581) (w 0x15ac28b490d81fe 0x7c0528008921f 0x244e0d781de9223 0xa6a48ac2670db5))) (q (q (w 0x114425c4917837a 0x40408285509233 0x24760f8854c9237 0x40e08181070a9d) (w 0x1f2248fc3490981 0x46c14c47c98712 0xf0c1dc84f89243 0x248e03981ea8787)) (q (w 0xf0a492c1bd0531 0xee41d6492788a2 0x24a610481ea8773 0xcf2495c18908e9) (w 0x24b625c84b306a2 0x1b4a2d9c5b31169 0xb1a497c69b02a6 0x24ce105893184ea)))))) (q (q (q (q (q (w 0x24d615581130269 0x26e09b809b0275 0x249c46d831905b9 0x6240f3493788a2) (w 0xa6405382949273 0x24f60bc81ec9277 0x135a0b1c1630cf5 0x51c345493f8976)) (q (w 0x250e2c381de9283 0x19524a2c1490d15 0xd341c649478292 0x252e05180089293) (w 0x1f924a6c22709fd 0x64c129494f8396 0x254e0cf847a92a3 0x5ac336495588e6))) (q (q (w 0x25662cd828c92af 0x256e37281b70e69 0x12e22cdc59b0511 0x151c252495d8386) (w 0x258618c847892bf 0x1f92483c9070a65 0x86c277496382fe 0x259e2c381dc92cb)) (q (w 0x1f924b4c21b0481 0x129a168c2d108b2 0x494120496b863e 0x75c14445a98b52) (w 0x201e403851892db 0x11ea2cdc59b03c5 0x13524b7c01b003a 0x5e4482497188fa)))) (q (q (q (w 0x156c0ee8289120b 0x5f439949738b0e 0x211e1b7884692eb 0x1d9a4b0c2ef12c1) (w 0x142c427476782f2 0x25de24984dc909f 0xd3c25b8291044d 0xd3e263852f0a62)) (q (w 0x12e414884190a65 0xfe441882270836 0x13ec27c80a9069e 0x142c29083c30a16) (w 0x12cc1a884b8869f 0x17c035864686a3 0x1a8c02d86508787 0xb941b243f98786))) (q (q (w 0x106e4ba86d28833 0x193a25bc0c707a9 0x194637b869f02ae 0xd8a4bac08d0f1e) (w 0x7e4378497986ee 0x25ee26984d506ee 0x21524bec1650cf5 0x204c2ba48558a7e)) (q (w 0x1bc4035869e9027 0x12ec3bb875292ff 0x14fc25c84b3063e 0x10444c477786ee) (w 0x24ec44cc1e903ce 0xf1c28849818532 0x924c1c5350a62 0xc3c17d498585ee))))) (q (q (q (q (w 0x26262288474930f 0x262e0d0819b03cd 0x1c024c6c2df08f5 0x14424c7c38f09fe) (w 0x1d8440345118bfa 0x1b9421386808bfb 0x264626184de900f 0xd824c9c5ef05d5)) (q (w 0xc9c1b14995864e 0x26660c88254932f 0x1b324cdc50b0a61 0xd64265499d85ca) (w 0x26860de892c933f 0x20424d1c1bd0971 0x9dc16348118632 0x14c44cf8532934b))) (q (q (w 0x26a60c38922934f 0x224d5c1bb0012 0x7a44d6c07300de 0x16a415e49ab9356) (w 0x6400f81ea8b53 0x93c4d8c94b135f 0xf1c47849b384a6 0x26d60cf852291e3)) (q (w 0xe324dbc50f0a49 0x1d400449b985b6 0x10c0e349bb80e2 0x66c4c589bd83d6) (w 0x11fc26a49bf8342 0x24824e1c1f91383 0xaa416049218556 0x271e0cc84e2938b)))) (q (q (q (w 0xb260cd81990591 0x23c629888f10a69 0xd8a4e4c16d0d3d 0x272e19387830b92) (w 0x58633d81610c8d 0x197c4e6c16b0d3d 0x27460b5865e939f 0x274e13b827b139d)) (q (w 0x275635484950a4e 0x191a4ebc9d30d51 0x1394107820d1392 0x1d544eb85230a52) (w 0x1396354849513aa 0x148a4e4c2771389 0x27424e9c49513a6 0x25f24ecc4c911ba))) (q (q (w 0x276429a89db8556 0x8344e249d989ca 0x274c28f89d90d3e 0x275c293451f8d52) (w 0x273228fc4950a3e 0x1aa44e6c52304ee 0x14bc26488dd0cbe 0x18e431984a293a7)) (q (w 0x1a7c3ea8543036e 0x83435686a90d32 0x271c23a84bb0406 0x142c22b84dd09c6) (w 0x1a743ca86af13a6 0x271e0b686a889bb 0x8344e9c6470d3e 0x9dc29149d7841e)))))))) (q (q (q (q (q (q (q (w 0x1aa428789cc93b3 0x132446e82dd0cbe 0x137418989d709be 0x13760b4865e8627) (w 0x12544ea851f0625 0xc9c20a431389ca 0x147e1c582dc89cb 0x1d8a4e6c1b70945)) (q (w 0x1aa24eac319061a 0xc7c29b85c70ea6 0x1ad429c84c71166 0xcc426388b28ea7) (w 0x114443d834e93af 0x19ec14e813893bb 0x21a43d180ff0512 0x130c35885390c72))) (q (q (w 0x2194023803f0d3a 0xce445984b9035e 0xefc1d386a70012 0x18f410a83bb074a) (w 0x275c16e885908a2 0xbdc17789dd0d6a 0x1d4c19e413988a2 0x4e435182df0816)) (q (w 0xe9c21b86a6874f 0xc3c24682fb0d62 0x11440e1818908ea 0xe9e002804b0272) (w 0x89c1ddc1a904a5 0xbe443e80210046 0x12c1d3800905ea 0x21621d3c4510272)))) (q (q (q (w 0x273a3a9c2dd074a 0xf2416086a901de 0xb7449b83a509f2 0x216609c84510666) (w 0xd4c043888b13a5 0x2164460833d069a 0x8443e81a9034a 0xbe417a896f002e)) (q (w 0x11441d382910f22 0xd4e02584ad0272 0xe9e17d80050759 0x216617c83a90011) (w 0xe9e16e8333074d 0xbd443383ab0011 0x18f442c83a705ae 0x12b4025835309fe))) (q (q (w 0x221a9c13908a2 0x232c1d3c3ab0676 0x1a7c0fc877690b3 0x62434c82c10d52) (w 0x14ac358819b0332 0xc3c42c84f90986 0xb7c16c82f105ea 0xd4425981390d46)) (q (w 0x1d4c3bbc45106a6 0x1d4e228835306a2 0xcf400183a305f5 0xd443bb82dd0ea6) (w 0xd4e09c845106a6 0x22cc43784510745 0xdc42d9475386a6 0x155c31284d306ea))))) (q (q (q (q (w 0xfc41e985d70ba6 0xe3c1df80ef0cbe 0x1ac427c85390352 0xec449384c30a1a) (w 0x11f400b802110de 0x1d4c352887d05f6 0x114427386ab0d42 0x1ad409c86a305be)) (q (w 0x861a988b30976 0x7741fc81ef010d 0xde4354437183c6 0x21c32383c306ca) (w 0xdc42c285c90332 0x1140df803f0d32 0x12e40d786a305be 0x4e4188830b06a6))) (q (q (w 0x1144010830f02f2 0x29c294841e807f 0x21e1d584f909fe 0x3bc32f83f10175) (w 0x13fc1c78911013e 0x62434d895d044a 0x1ac429c819b031a 0x140422888b30986)) (q (w 0xfc00480871062 0xbd4188830f0d4a 0x8416c830d05e2 0x114435a83531166) (w 0x161c2ef402193ba 0x844a98762807f 0x124093402188a2 0xfbc29386b48093)))) (q (q (q (w 0x1db429b408787d2 0x9b4163409f8892 0x10e02181e68177 0x94c12780a30459) (w 0xbd640485168273 0x3c21a9c3ef0e05 0x7aa1b8c02901a6 0x220c35740438086)) (q (w 0xde43c681df06c6 0x1a6432386a307f2 0xec601086b286eb 0x186427843bf8d5a) (w 0x114a1e1c39711fe 0x6ec4a545578312 0x21822e9c2970532 0x271c323427984f2))) (q (q (w 0x203426b46198f1e 0x15743b4860d0842 0x1864328475386ee 0x179e28685e68ca3) (w 0x26621c1c38312ed 0xfec1e5476381b2 0xb460ba82d08797 0xb521fdc5391385)) (q (w 0xb3419742d5859e 0x1db629c8772865f 0x25ea3b4c53f0ed1 0x5bc4b147738a7e) (w 0x1fc00180808eef 0x20621883ca80ff 0xd921e5c53f0ea5 0x1d4e172837900be)))))) (q (q (q (q (q (w 0x79a3c7c44908d1 0x641294809937a 0x22ce285852290b3 0x9a2023c0471131) (w 0x1a9a134c56f0b2e 0x12c0e1456f8872 0x21120e1c4b30962 0x261c23d459785c6)) (q (w 0x1c9c47f8718908b 0x244619384169197 0x482493c1bd1301 0x10445e40a18142) (w 0x13ae1cb84ea917b 0x169249bc199119d 0x7fc16049538ae6 0x145a4bbc27712c7))) (q (q (w 0x17641ec497b88fe 0x266610481e8930f 0x9424e1c07303d9 0x271e11088cf003e) (w 0x274e22982f908f1 0x93a00dc01b10b1 0x63412948598326 0x277614882c093af)) (q (w 0x1a8a4efc18d1089 0x86c12149e185ca 0x9bc0c2825293c7 0x6dc4af878a93cb) (w 0x13b430a81dc92bf 0x279e10689a48c2b 0x27a638783270e4d 0x9024f5c38905b9)))) (q (q (q (w 0x11240be89cd100a 0xed42fc48058436 0x13b41828487068e 0x11a423684a709e2) (w 0x17cc22481b7100a 0x163c3f685930bfe 0x163e0be821b0482 0x17e60bc81af03cd)) (q (w 0x201606380b70cd5 0x4ec09a803d00a9 0x3fc084867a80ab 0x198405c86ce93db) (w 0x54c32a40b9900a 0x259c2ba4805829e 0x27be1c384e292cf 0x27c6172806b06cd))) (q (q (w 0x253a4f9c0c70489 0x253e0f081dd0066 0x1aa24fac19903d9 0xc7c43149f782a2) (w 0x27e617289f108da 0x91a0c5c18b04a5 0x224fdc0910432 0x19ba4fec0cf01a6)) (q (w 0x31c38c49f793ee 0x25924ffc4370d52 0x14044694965872e 0x2240d1808491a7) (w 0x280e10282c49403 0x7aa502c22109f9 0xcdc3854a07830e 0x282e19d84b89413))))) (q (q (q (q (w 0x28360cb80d104a5 0x60a507c4e70271 0x7343a8400f801e 0x284626c84d506f6) (w 0xa5a509c25d0aa5 0xd2c3a84a158226 0x1d460e087b28697 0x7a23d9c109073d)) (q (w 0x25bc4224a17837e 0x1ff63fe839e92df 0x148a50cc1050a89 0x24242ba4a1b8912) (w 0x287619884b49213 0x177250fc1590e31 0x288635287170212 0xeb627f863d0759))) (q (q (w 0xb12511c179048d 0x26f449c4a25840e 0x289e0bc81e6937b 0x19ac514c1ff1261) (w 0x30c2a24a2b82a6 0x28be2468990945b 0x1eb23f4c5010fd1 0xa0c4284a319162)) (q (w 0x237426384529467 0x28de213890c946b 0x149a51cc3b50a11 0x9ec264849511ba) (w 0x1bcc50f86a49477 0x28f60868868943f 0x177251fc50b0a65 0x26444df4a418436)))) (q (q (q (w 0x28ac38c4a438352 0x1132515c6a5143e 0x440f1846d036e 0x15dc2b080cb0016) (w 0x25a410b8219123a 0x15860be8241048a 0x165410c89fb0bb9 0x8444f7491d8aea)) (q (w 0x28660808a1893f7 0x2f45164a458a9a 0x291e2268468945b 0x6c40da817b0fc5) (w 0x292e1fa84449493 0x854409c1b71025 0x111c1a787bf0e3e 0x142c291847d08d2))) (q (q (w 0x1b3c31d85f102fa 0x293e4c88720949b 0x101446e84c711dd 0x13b451c84f094a3) (w 0x294e310844b1473 0x29562a685530aee 0x11d252bc451069d 0x1fa622884fb0fd2)) (q (w 0xe7c2a781b51479 0x13b427885030126 0xe7e2e786390fda 0x1c5c252842f1019) (w 0x1a92281c10d0072 0x3dc35245cf8286 0xb0415680f78d0e 0x173c12282570583))))))) (q (q (q (q (q (q (w 0xa340ee81e303de 0x293a51ec17d101b 0x11ac0f7847d08fe 0x293e005801103c2) (w 0x1c840f081ef1321 0x11b423e847f001a 0x284c2f7844d08d2 0x6c43f18a4f048a)) (q (w 0x1c1438f8a3d036a 0x28f60be86b90e36 0x1f9252cc1b71019 0x6d40d8825d149e) (w 0x1c141448241048e 0x293e0be86b90e36 0x1c7c527821b1479 0x161c2ca85f114b2))) (q (q (w 0x15d431d891d0f46 0xe9a51ec17d0c72 0x105c1878717031e 0x24641a8831f05ba) (w 0xe3c40681af050e 0x173410a84ff0c7a 0x296438f84510f06 0x165431c87a30b0e)) (q (w 0x14ec51e871d0aea 0x7840f782c0850f 0xb0612382570b9e 0x161c14385dd0482) (w 0xa1e29d85750b2a 0x1c8445188391029 0x273425d84bd0a6a 0x153c3f185ed05d6)))) (q (q (q (w 0x1c7c07b82ad0a06 0x8ec52487e9051a 0x1c6c38282150432 0x5e438e84e70d72) (w 0x135439040f782f6 0x11d43fa84bb08fa 0x75c1a8c4510f82 0x204c144871f035e)) (q (w 0x1c74143817901ee 0x18e431987a3147a 0x1574306863b0ec2 0xb044b440f78a76) (w 0x141427642878436 0xb062f681770896 0xb042a781010d49 0x6d40d8828702f6))) (q (q (w 0x86c40088130512 0x161c2ca80f70e46 0x18e42ba87a30fda 0x1ae438d8705147a) (w 0x28ac36186cf0dc2 0x1c64392853b143e 0x22c42f389ea81ef 0x1c8432984c309c2)) (q (w 0x7d60f781f503e6 0x2642143c0610d49 0x11f423f8721041a 0x1134008883c874f) (w 0x141a235c46908d6 0x11341f985e90c3a 0x14ec23485170a36 0xa1c00587e2889b))))) (q (q (q (q (w 0x1ae438d8705048a 0x2554177870a850f 0x257225ec6c300d2 0x1f8c01880651412) (w 0x78c0ee81f5097a 0x1b8435c871b0e0a 0xb7451586c30d9e 0x114442682150c7a)) (q (w 0x7d613b8a4c8063 0xc7c19b89790e15 0x6bc51084b9066f 0xa2412385cf0e3e) (w 0x115410d88011026 0x1e8c2ca81f50e46 0x1e0c31c85750b92 0x14fc367846102fa))) (q (q (w 0x27620fac9e70e42 0x141e28584bd8922 0x1c722f4c0a9044d 0x1c6450f81f50a0e) (w 0x3dc3708a2b0d86 0x8d41da87fc8c3b 0x12e422384ed09e2 0x173c510840b066e)) (q (w 0x1c6c4b4891d048e 0x1e0c2e485dd0d72 0x1c7c2ba85950fda 0xa240d881af1026) (w 0x86c29f86390f46 0x284423e89d8846b 0x140404b854f0c0e 0x1c1422384ed09e2)))) (q (q (q (w 0x279c390853f0d72 0x11d425d8970866f 0x5ec0eb83370966 0x6bc0da823502f2) (w 0x1fb4306871f0512 0x157440985dd0f46 0x1874391821b0c72 0x1b3c37081f50e3a)) (q (w 0x1c8429f8a2b0d86 0x1c6450f80f713ce 0x19c030854e81ef 0x73c0d881dc83eb) (w 0x7bc44b8286846b 0xa7414081e303ba 0x291a143c17d046a 0xcde273849d074e))) (q (q (w 0xe9e43485cf03c5 0x17bc19b871f036e 0xa1c12082471426 0x161c2ca85f1046a) (w 0x1c9429d85750c76 0x5f438c86b90e36 0x11f413b88b2850f 0x132c1a7844708d2)) (q (w 0xd6429f863b0be2 0x279c4cd8a3f0e42 0x287c38c86e1050e 0x1b3c0be80f7053a) (w 0xe9a143ca2b0d86 0x1a9219bc5750b0e 0x153419b81b5145a 0x25a412ec24704ba)))))) (q (q (q (q (q (w 0x15d42c38595046a 0x1c6c38287250a76 0x9aa1d3c21b0d72 0x15cc4a78599016a) (w 0x8cc0be81e10016 0x25a412382571216 0x15d42c38595046a 0x144c4f387210a7e)) (q (w 0xa1c391821b074e 0x1ae438d870502fa 0x28ac36186cf0dc2 0xa7450f82b10e32) (w 0xd420b426b81ee 0xe3c01887e30e2e 0x1c6c382845109fe 0x8543c185cd0d72))) (q (q (w 0x1b3c2ca82450016 0x161c51586c303c6 0x1f8a018c6e10aea 0x32a143c4a7006a) (w 0x14042b281f5089e 0x111c17584fb0bda 0x2c018871f050e 0x7740f78897048a)) (q (w 0x864141828103c6 0x1ae438d8705042a 0x165431c8633053a 0x161c11a863b0ec2) (w 0x1c8c392853b0aea 0x3dc135871d074e 0x28ac3618719143e 0x902018c6e10d9e)))) (q (q (q (w 0x1c1411a803104ba 0x1b0c36786b90e36 0x16542c380f71456 0x1c64392853b0aea) (w 0xd442f40318dc2 0x74c3c584a5139a 0x1404464425d839e 0xd429884c10f16)) (q (w 0x273425384bb068e 0x154c2bb860905d6 0x1c7c12e87e30a9a 0x864140823b0fd2) (w 0x1c6c3828215042e 0x5e438e829d0d72 0x14ca01ac4e702f6 0x21343d682dd0a1a))) (q (q (w 0xc3c35281090e2e 0x1344260421788a2 0x154428086090a2e 0x12ec1a380390a62) (w 0x1a1a10cc9cd094e 0x86207ec0fd0a06 0x1e2c12e85511326 0x1c1412185cf0122)) (q (w 0x86614e80fd0d72 0xa9212ec29d0585 0x97207dc5a501f6 0x1c7c10c825d84ae) (w 0x1c7414e8869042e 0x16542c386390c66 0x139c31d87610aea 0x75c1a8871e842f))))) (q (q (q (q (w 0xd410b81af036e 0x161c31c86330e3a 0x183431d87610aea 0xd60bd81790aba) (w 0x32c2a98237089d 0x153c22581050bde 0x73c1608565073e 0x1c142e7809103be)) (q (w 0x18e43f686b90e36 0x18ec3b085750b0e 0x85e29d821b10d2 0x127410b825d1465) (w 0x85e29d821b10d2 0x113c1f987b30195 0x153411b863509de 0x15140e785d10ac6))) (q (q (w 0x2443c585510002 0x1c6c38289e30b9e 0x161c31c87ed0d72 0x18ec3b085750b2a) (w 0x3f412e821b0a76 0xa7443482170e3e 0x86c29d86390c66 0x14142a940018e46)) (q (w 0x24c22584ef0bde 0x18e43f682c1073e 0x32c0a286a48197 0xa140ed82c10a9e) (w 0x40db81b50362 0x5ec01a87230436 0x18e42ac87ed0062 0x1c14392853b0f06)))) (q (q (q (w 0x1b3c37086b90e36 0x287c38c8a2b0d86 0x1c8a000c26b01ee 0xc6367821b0a0e) (w 0xd64cd899f147d 0x279c07b829d14ae 0x9ac38e8001143e 0x76e2f78a528197)) (q (w 0x8cc19b81b714a9 0x1c6c11a8241048e 0x161c31c87ed0d72 0x85e29f85750b2a) (w 0x7bc35288e10171 0x1a9205cc5cf03be 0x86635c87051236 0x135c26a83070909))) (q (q (w 0xb4212ec1cf03a6 0x3f412e857301f6 0x17ec31081db1472 0x2e451982330432) (w 0x1b3c35c871b10d2 0x1c84289829d0562 0x15d42c387ed13ce 0x18cc018855d0c1a)) (q (w 0x278a05cc71d0c72 0x17bc2a882330126 0x8dc27684ef0896 0x6dc0da81b114aa) (w 0x1c8c10b817b0172 0x1fb42ca80310196 0x1c6c38286390aea 0x3dc36786e10d72))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c13585130e3a 0x279c390853f1456 0x638c8a1f0002 0x17cc31288710899) (w 0xc61208593024a 0x1532049c4c309c1 0x111c3fb40b9945a 0x2e60d880b88197)) (q (w 0x211207bc59112d1 0xc9c44440fb88a2 0x4961c4851e81fb 0x26c20edc1b70511) (w 0x64c4a8824f0086 0x8661018a42842f 0x13c2119c0431365 0xc64451425d8892))) (q (q (w 0x9ae3d888b3147e 0x2052141c1a910f1 0xddc26c42878716 0xac645384c0854b) (w 0x149a143c2871149 0xb06139848f080a 0xbae31c8633094d 0x18341f4882109b1)) (q (w 0xddc2ae83cb060f 0xcde17084668633 0x23b21a8c49705b9 0xc9c401439f8446) (w 0x11360c28138874f 0x12160db89590f15 0x6000826d143d 0x287c000820b058d)))) (q (q (q (w 0x123e0dd88c48003 0x442259c48d13dd 0x1922088c54b0ace 0x15c0bc81d903d6) (w 0xebc20f44c183de 0x134616f836c875f 0xa8a281c9430ae9 0xb943f542a392a6)) (q (w 0x147e0de89c28a0f 0x26a22b1c8dd0a49 0x234c27745658402 0x95c2ec861107aa) (w 0x15ce42887830c76 0x218a2bbc2151445 0x78c236831f035e 0x16460be82e513e2))) (q (q (w 0x138a2c9c49108f1 0x16661c38495041e 0x169612f89150cc1 0x97e12f881f0cc9) (w 0x173e100818503d5 0x12c2281c1af0a05 0x20bc27745fb91ea 0x1a9c35983970c0f)) (q (w 0x187629285010c13 0x224c310c7b70011 0x1b0e43785fa8d73 0xe3c1cb879b0e01) (w 0x1c160be87a88d9f 0x2402281c5030531 0x9bc128470b85be 0x1c0e2893a8e3b))))) (q (q (q (q (w 0x17ac14a471f8456 0x125410784de8e43 0x1c961f4867c8e47 0x100c2488a351061) (w 0x142c13d85211166 0x1ea651d87228f37 0x107c02584ad0389 0x14cc14b85350b4e)) (q (w 0x248421782ab0236 0x1eb624b84e28b4f 0x107c02584ad067d 0x14cc51f85351016) (w 0x248421782ab0236 0x1ac40fc83188097 0xcfe0fc85ac8633 0x62a256c33b0969))) (q (q (w 0x22520c5c27301a2 0xbf41f345ad8792 0x1f06025843c8f67 0x94a3f4c5a70879) (w 0x1f6e137820f0fb6 0x1ac23f5c3870f29 0x1f8a3fbc1f90626 0x8542ee47fd836a)) (q (w 0x1dae211876a9007 0x1452405c18d0271 0x137a406c45f08b6 0x29443d848158332) (w 0xa7c52a8738903f 0x2924399828b14ae 0x1aec39886d302fa 0x144c0d887350e0e)))) (q (q (q (w 0x208406a88869043 0x271c310482182f2 0x31c36846218442 0x6bc0f147178e2e) (w 0x20f62618534905f 0x2812422c9130531 0x217e28587b10772 0x23741c080530109)) (q (w 0x1052431c02b0cfa 0xd5c50043438686 0x101446e88ef06b6 0x271c004486f8f62) (w 0x1d40cb898490e3 0x22520cbc02701a2 0x5407880e9078a 0x56068889304a6))) (q (q (w 0xf160018005024d 0xe0416e88dd136d 0x4c06e4381870a 0x4a446e80ed01e6) (w 0x124c29340dd80a6 0x149a094c8dd05ba 0x23740794493892a 0x2ac099802b00a6)) (q (w 0x124020886a90f3 0x12621c83c5024e 0xb72053c0a70f0d 0x12642df43c5815a) (w 0x9cc46e85270a4a 0x1ec40cf81388b7f 0x67c45947878a4e 0x3841288253045a)))))) (q (q (q (q (q (w 0x168c00480510266 0x14621982730f0e 0x334129819d01d1 0x22028c0510156) (w 0x142070c119022a 0x168c070805184e6 0x1b1c3a540e18b7e 0x1b1e47383628233)) (q (w 0x21ae12087e103c5 0x23aa443c48d09c5 0x67c129489584de 0x225e06a82730f32) (w 0x1d9e0ee8767051d 0xad4345811b0a05 0x1c3c035814b056e 0xa740ac86490872))) (q (q (w 0x1ccc03a88628a07 0x1edc0be81130012 0x165410a8245052e 0x1d6063857510a2) (w 0x1c402683811401 0x9cc0c587dd0012 0x1a2c03a86d30317 0x52c30c82b70566)) (q (w 0x192414e8503087a 0x1d60ac873b0e32 0x8ec14a81af12cd 0xe5c15e8573042a) (w 0x9ac39b873903f2 0x16ac13d87a50f52 0x9fc32487270aea 0xade38c80c70e76)))) (q (q (q (w 0x25c281c725096d 0x1ccc0bd80370222 0x1aec38281e103be 0x161c2ec827f0e0e) (w 0x1e0c2ac81450aea 0xe43634863818e 0x5ec0be81110e66 0x21444f98737012a)) (q (w 0x218c0f782b903f2 0x15642e48595028a 0x1c3c03587830aea 0x192415b840b0872) (w 0x1cec13f87070d76 0x31c0a5868b0c32 0x1ea439b42b78e32 0x1b4c15b86c78a82))) (q (q (w 0x56430c80750e76 0x1f740c587c080eb 0x1864345807504e6 0x1d60ac873b0296) (w 0x28520c5c20f0965 0xade4638009043e 0x228c107849713dd 0x85427785010a66)) (q (w 0x188439c83970d72 0x12ce39387190fba 0x74e26a81d30545 0xe1c1b684af0e41) (w 0x11e423e81d30e6e 0x2402b82f708f6 0xa5407a8113028a 0xad411787b7052e))))) (q (q (q (q (w 0x9fc35d8731053a 0x52c34586190a7a 0x62c39b41d3842a 0x1ccc0e982bd03f2) (w 0x18344f9817902fa 0x21442ac85ab0b2a 0x10f43c185750aba 0x31c30c853d0c92)) (q (w 0x221a0c5c7190da6 0x7e41b1873706de 0x1ccc15e803903de 0x5ec0be829d0222) (w 0x5144f98297012a 0x17242d58595042a 0x1e0c2ba88510ab2 0x10e408d870f00d6))) (q (q (w 0x15ac063818b0816 0x1c1c35d86490da6 0x1d429e851304fe 0x5640a5868b0e32) (w 0x1d6c17a89c08073 0x25614e85130e66 0x45c088c1130011 0x5044c683d88317)) (q (w 0x7740ef839702f2 0x8840d7873908ae 0xadc0c582970532 0x74e21c8727032e) (w 0x1cdc21c826f0965 0xacc15a81d3012a 0x161c3c185d9053a 0x1574312860d0aea)))) (q (q (q (w 0x1a2c30c863b0c22 0x14f432480390296 0x2560ac871900ea 0x1ccc4e084bb1305) (w 0x176428981d30c42 0x18342ba85870f06 0x1f7438c86490aba 0x7e415e82570f4a)) (q (w 0x18642ba85ab04fe 0x14f4324814b0d16 0x24038808a83a7 0x1f742d1802b041e) (w 0x74c39b838704de 0x56430c8075012a 0xad442240398072 0xe43f44095853a))) (q (q (w 0x1d4289814b0d16 0x9ec135403982b2 0x74e261873480eb 0x1ce41cb821b0ae5) (w 0x1ea439b854100ea 0x1d606384390e4e 0x292448482a10fc5 0x5144f9806700c2)) (q (w 0x15d442885590b2a 0x1d43e6856b0f06 0x192436980c70c32 0x1c6438386bb0e62) (w 0x1b9421c87270212 0x12203ac1590072 0x4e4028809b031a 0x10cc29a835706b6))))))) (q (q (q (q (q (q (w 0x9ac2df804985ae 0x3341d6413984e6 0x11c417f422f84a2 0x21425c836d005a) (w 0x2402b804d0672 0x94405980cd028a 0xa3a15bc893049e 0x15d42ad8967120a)) (q (w 0x1d6c17a83fa85ef 0x2217ac73b0e66 0xbfe11189190672 0xe5c27787ff0825) (w 0x114417f822e86af 0xbd40cb83570e72 0x1c9c38c82b30502 0x6dc39a81af0872))) (q (q (w 0xe1449f88f0832f 0x134042428186de 0x34406680e30012 0x1e2c3b382f700ae) (w 0x15d42ad8587036e 0x65c40182b6810b 0x17342ac82f7035e 0x18ec30886250f06)) (q (w 0x183414080850e6a 0x42430c81f90aba 0x38e13784390e4e 0x6dc04282b51211) (w 0x1cd41078092810b 0x38c39b8387010a 0x1d430c81390f9a 0x10e439381090c92)))) (q (q (q (w 0x1d60ac80390dca 0x1d4042c14b0d15 0x19c3f1407582b2 0x15640da81b1028a) (w 0x38e3c189090bba 0x19243d487370a82 0x42438386bb0e62 0x38a09cc4390e4e)) (q (w 0x192430c81390f9a 0x42438386bb0e62 0xe437284390e4e 0x1b4c0638075053a) (w 0x22071c1590e32 0x2804053807180e2 0xe042d1805100a6 0xfea028c2730b7e))) (q (q (w 0x1ccc25a87370976 0xadc0c68369070e 0x85439a826f049e 0x156430681af036e) (w 0x1e0c2ae89090bba 0x192402887cd0e76 0x1d40718619053a 0x1b9421c87270212)) (q (w 0x56404281590072 0x6c40bd8a4480a3 0x6c40ef407584b2 0x161c308881314aa) (w 0x18ec38282b304b2 0x15040fc88510aea 0x28ec39c87370436 0x1aec3988513147e))))) (q (q (q (q (w 0x7c43f140858a6a 0x414519817b057a 0x16ac2ca814513e6 0x1e0c2ba88510ab2) (w 0x1aec39887cd0ad6 0x29e36980c70e0e 0xaf40ef807503c1 0x15642d58587028a)) (q (w 0x15040fc87830aea 0x21414e87a90e6e 0x1864345842f014e 0x1cc436980c70296) (w 0x1d603587070d76 0x15642ee87890289 0x24140f140858f06 0x161c0db8813014f))) (q (q (w 0x29c14440e38aea 0xfa40598894814f 0x14041428635028a 0xacc15a853303be) (w 0x156430c8649053a 0x4e62ba85870f06 0xcec39989190459 0x344066894b0eee)) (q (w 0x21412782530202 0x6bc0da81b102f2 0x78412b82650e6a 0x1cc415e878b03be) (w 0x161c2d586e50e0e 0x27e439941018aea 0x1cd40d781d7145e 0x1cdc13780e3014e)))) (q (q (q (w 0x4e408081ef03f2 0x17242c3855b0be6 0x1cec3c185750a6e 0x1ac070842f0f9a) (w 0x14421e870f00ea 0x192438c80390dca 0xe60ac814b0d16 0xffa028c44710e5)) (q (w 0x3ac4ba80758712 0xa6c096812b0056 0x21ac10a80b3035e 0x1ac3c9824503c6) (w 0x52c345843b0e1e 0x406223898c814f 0x1c3c4f484a706ce 0x4b641c88f08257))) (q (q (w 0x13dc39d840107cd 0xa8c11b822b0a2e 0x11ec15e847d0396 0x34c17c823d08f2) (w 0xa5407a818b028a 0x6bc0bc82991276 0x161c31281df03c2 0x157439985590b56)) (q (w 0x1cc438287830aea 0x10ec387806b0d76 0x1a2c3d286d30dca 0x4e436387cc8273) (w 0x74a09cc14b0c32 0x1e9439982870256 0x1a2c0bc817d03ae 0x16542ff814b014e)))))) (q (q (q (q (q (w 0x15d429b85c90b0e 0x1f3439d856b0f06 0x7dc39b86550f52 0x1b4c09c81ef03f2) (w 0x10ec387806b086e 0x56437286490072 0x1e6424a8736814f 0x4ae3e6854104e6)) (q (w 0x78409cc17910b9 0x10ec387858300d6 0x4ac06a86490317 0x65e0ac8039014e) (w 0x35444a80750fb5 0x7dc39b865500eb 0x1924053819703f2 0x11d2053c1590072))) (q (q (w 0x1ff20cbc1a90336 0x72e48485dd0186 0x1cd425d89e912bd 0x1f920e9ca571336) (w 0x30c150829f036a 0x51415e81df017a 0x15d42ac85ab0b0e 0x1aec398856b0f06)) (q (w 0x782116c6d30e0e 0x156c30881b71042 0x15d431d88690b0e 0x8b40e987390436) (w 0x1c3c03587050e66 0x10dc39381090876 0xaec07b41d38da6 0x1ccc096889081ef)))) (q (q (q (w 0x1ce407b817902fa 0x150439b8a3b1336 0x1c3c03581d30f9a 0x1ce207bc6d30876) (w 0x8b4520873314ae 0x121439a86d30e0a 0x10044748736825b 0x1cd409687cd0a82)) (q (w 0x1ac07b829d090a 0x1c9c084843b0e1e 0x3540c540f7886e 0x29c32480f70256) (w 0x72a07bc1590072 0x1e0c2ac8145056a 0x1cc40f8810900d6 0x1b4a095c7070d76))) (q (q (w 0x1ea43e6812b00ea 0x10dc393843b0e1e 0x7dc32a81f90e6e 0x56401c80a701ee) (w 0x15bc35140398c92 0x96406087e6814f 0x4ae46d887681ef 0x3da096c02b01d1)) (q (w 0x85412382410192 0x16544b381af052a 0x15242af40f78aea 0x91c06480c100da) (w 0x6bc0198295042a 0xce2ba859512ce 0x1b62a58567021d 0x25f2087c11b12f9))))) (q (q (q (q (w 0x28c074418b8b4e 0xac437822b013a 0x62c087829704f6 0x15bc34c86a707f2) (w 0x14d20e5c03900ae 0x11f425d8087111a 0x179430684d9067e 0x9ec2c2857d06ee)) (q (w 0x6bc18981df0d62 0x1a9c0c5810f0532 0x21e05385430d4a 0x21a087c79b1335) (w 0x21e01c86990396 0x12441f4870b08f1 0x5e40be86ad0cfa 0x176447181af12ce))) (q (q (w 0x102c08786b30f06 0xbbc18e410f8d4a 0x11f41c2802d12c2 0x14cc28d86ad1146) (w 0x1404312817902fa 0x1a8431a855d01ee 0x264207bc2610d56 0x11f423f86b1041e)) (q (w 0x150c10a85a90062 0x8435684e704c2 0x12ac2fe40318d5e 0x44c0ee83ad0b02) (w 0xc414a8297035e 0x150c01086ad02fa 0x1abc13086a507de 0x5f423c86ac8063)))) (q (q (q (w 0xcc43541cb82f2 0x146c16f847d0396 0x16542ec86251202 0x15d43c1855d0b0e) (w 0x19ec07b80310d66 0x9840b2816d0c32 0xd7408786b507de 0x1a9434b86a1087a)) (q (w 0xa5a018c40b0a86 0xc434c40338e3e 0xe434d80870072 0x12843ba88348063) (w 0x266c51f84bb0842 0x1482043c3270a16 0x142c4cd84c711ba 0xe4018869c81ef))) (q (q (w 0x13bc28089068063 0x1a9c30e839711ba 0x1ae411086b3042a 0xc62087c2730fba) (w 0x43c20580a70626 0x150c139863b0c22 0x88439041cb8d4a 0xd5c10a871c83a7)) (q (w 0x8b60bc896683e3 0xa6413781af04a6 0x23fc05981f101ea 0x18443c185cd0bb2) (w 0x62c35341f18c76 0x74c0c5c6b303e2 0x150c0e586b507de 0x184408741cb8d4a)))))))) (q (q (q (q (q (q (q (w 0x1d44004410f8c76 0x43c21c804b002a 0x43e35282730fba 0x3440e9c0cd0011) (w 0x1dfc11081c10e3a 0x1ad41f7818b03e3 0x150c35281cb021e 0xc434e80390d32)) (q (w 0x19f435640318072 0x238c0d7896702fa 0x1a6c2008087021f 0x10ec35185370bfe) (w 0x21e21b86a70d5e 0x108422088cd0a65 0x194034806c8317 0x105407a8097012a))) (q (q (w 0xaf40b2818b106a 0x161c04386b504c2 0x1e0c2ba85cd0b56 0x1a8434b869d0a86) (w 0x1a9c35783270d36 0x21e21d86a3086e 0x16543c987e112cd 0x3dc08741cb8aea)) (q (w 0x292a087c69b0802 0xe54209423786e6 0x244036423d882a 0x25410a806510a2) (w 0x8dc11e80f5052e 0xaf435680210d66 0x5940c5817b02fa 0x17342f285ab0b0e)))) (q (q (q (w 0x150c3c185750396 0x1aac35086970d3a 0x21c08786b504c2 0x1a9c34e85430d36) (w 0x1b621d86a3086e 0x1dfc41381af0459 0x1f5442b86ac810f 0x12ec19f84a10d62)) (q (w 0x17fc04384571306 0x150c2ae85370c1a 0x1abc19388970d5e 0x1a8c21b86a70d3a) (w 0xcfa043c0d50876 0x130c2ae86b10c1a 0x7c444b89830976 0x1a74351806d010e))) (q (q (w 0x1a642a180310876 0x211c22240318072 0x1794312818b0a36 0xfbc036c7830aba) (w 0x1fdc35a808784c2 0x7e435881ef0a86 0x124a048c69b0d4a 0x244018409584f6)) (q (w 0x146a048c0390d32 0x43e2a1826107de 0x11b2043c543010d 0xc54478417b85ca) (w 0x72e4c880930986 0x4a429283c901d9 0x1f2a076c27311ba 0x1f5414c84f1023e))))) (q (q (q (q (w 0x18ec35686170c22 0x168c01588570012 0x88410f86b308ae 0x260a116c721042a) (w 0x1fdc11681f10986 0x1a9434e86b10c8e 0x2440fb81f903de 0xc401c86990a86)) (q (w 0xd9c08086ac8123 0x75c0ec817d094e 0x16542ff824102f2 0x1e0c2ba85370b92) (w 0x1abc3908327042a 0x1fdc35a82610396 0x1ac40f785430d36 0x1a9c21d86a303f2))) (q (q (w 0x1ac43238075086e 0x7e40fb80910d3a 0xc601c86990062 0x24616e80ad01e5) (w 0x1da2080c03913b5 0x75e1bb855d060e 0xc401c81010d39 0x9ec24885228063)) (q (w 0xa9405341018a16 0x157420586b10c1a 0x11f410d86090252 0x149c35985010a1e) (w 0x4a646e826b0a4a 0x184419f8965014d 0x18ec28084bb0c1a 0x10cc29985350aba)))) (q (q (q (w 0x150c13581290d66 0xc4c358827b0fee 0x23da094c97d0d36 0x154c2db85b50722) (w 0xa7c0ecc47f0a9a 0x43c1be837b0542 0x16ac3128445057a 0x15740c585d90bca)) (q (w 0x150c05387830aea 0xcfa0c5c26107de 0x140425d85190c1e 0x10f421785330a6a) (w 0x1a5c2a1818b06ba 0xfbc13086ab0d42 0x7c6107806c8317 0xfbc34d82610a86))) (q (q (w 0x1a6c30c818b0d62 0x7e404386b08317 0x1a6c50f818b03de 0x1a64094897d0d6a) (w 0x21e0188a1f0072 0x1da424184250ed5 0x86c1cb84f08253 0x8b628089648317)) (q (w 0x6bc0db8a1d0d5d 0xddc09484d8847b 0x16fc024843c8253 0x25f413980e104d6) (w 0x76428d404984fe 0x1114159837d06f6 0x1e0c2f285d907de 0x7662a1855d0c4a)))))) (q (q (q (q (q (w 0x14cc28086410a29 0x76421084250846 0x150c2ae862507de 0x186415981f083b3) (w 0x15bc0ec86b10a86 0x1aac350869706ba 0x76614f82a107de 0x14cc28082b30c69)) (q (w 0xfbc0ec843d085e 0x19ec2a180490d6a 0x843e841d982ca 0x11fc24186ad11ee) (w 0x7c635783ef1422 0x130c1c3820f09c1 0x7c60f886b104d7 0xa06357835d0ade))) (q (q (w 0xf2c217883d0d61 0x181414086a3087a 0x1abc2a685710b6e 0x9944b981b70362) (w 0x76415e861904ae 0x1aac34b81650cf6 0x176402486b507de 0x18342ba85ab0f06)) (q (w 0x1b20ecc5430aba 0x7bc0fc86b10572 0x1ad41f7854303b2 0x287c01c86990092) (w 0x259a024c0870062 0x1b60db88130476 0x26ec06e812f10f1 0x21e015808b011a)))) (q (q (q (w 0x22cc291822d0d65 0x1a8c1c08087034a 0x1aca043c69b014e 0x22040e185011156) (w 0xcfc21084bb0a5e 0x1b4357808703ae 0xaf412b83130d62 0x1834308867b0c32)) (q (w 0x157431d81650b56 0xa7413f85430aea 0x287c024869b0fee 0x21e01c86990062) (w 0x16fc21e84c70479 0x19ec0db80e10d5e 0x150c2ba816512e6 0x9cc3fb829d04fe))) (q (q (w 0x1a640188049010e 0x18f435940878072 0xb7422382150436 0x1abc1c589cd1026) (w 0x1f244c884e30976 0x7e423e86b109be 0x186415e810f03de 0x14dc2d586250bfe)) (q (w 0x9842a185750aba 0x1a8a06ec6b50d36 0x29e35780a703e2 0x150c19f834b0ed1) (w 0x12b40e98894825f 0x4bc35884c3080e 0x1814053835d087a 0x1abc0bb85710b76))))) (q (q (q (q (w 0x6bc0db81b10b46 0x95c132861912e6 0xfbc3558697057a 0x176414e80dd0d6a) (w 0x18342ba85ab0f06 0x22053c5430aba 0x334041812f809a 0xac071825100ae)) (q (w 0x204c10a826f0b46 0x22c40484177853a 0x9bc01584c3080e 0x59433d81770d5e) (w 0x7dc35886470f92 0x150c05381ef03f2 0x1a64043829d01ba 0x1240188a1f0072))) (q (q (w 0x14ac26385628093 0x86c4b68968810f 0x13e42f484fa8123 0x20410d86b2814f) (w 0x22c40bb82dd0d36 0xe9c48484bb13da 0x14dc2ff81b71026 0x10ec35184370d4e)) (q (w 0xefa040c7c9053a 0x1a5c13085610122 0x1d434d40918d56 0x1ad404086af0122) (w 0x7dc3fb86b10c8e 0xf3406f81ef03f2 0x15d42ad85950b0e 0x20614e85370be6)))) (q (q (q (w 0x6dc03689730d35 0x70a036c2570aea 0x1ec4043867d08aa 0xfa409440878802) (w 0x25cc44a86b10362 0x99434d80d500ea 0x1abc04386b504c2 0xaf430c825700da)) (q (w 0x1a5c13f829d0102 0x15d42d586ab0d42 0x10dc353855d0c1a 0x1b62a1843b0d46) (w 0x22c41e388a30869 0x1aba040c5310a6a 0x20425d84c3074e 0x7dc35886470f92))) (q (q (w 0x20635381ef03f2 0xe8435a83f30a29 0x112423285d11336 0x25c35685510faa) (w 0x228c41a8415061e 0x14d422385010842 0x12ec25381790a62 0xc9c4b3806500d2)) (q (w 0x1abc0db878d074e 0x1734350869704fe 0x18942ba85870f06 0x19629b85ff0aba) (w 0x10cc276844710cd 0x12ec29885350a02 0x86c18986b1067e 0x225c34d80f70d66))))))) (q (q (q (q (q (w 0x10dc21d86a30a86 0x228c10788b080d3 0x21e261853506ea 0x14c435680210a21) (w 0xcfc26c84bb08fe 0x1ad404386b106ee 0x59433d806500d2 0xf3413f806d0102)) (q (w 0x15d42c387830b92 0x14dc2ff855d0c1a 0x10dc353863b0c22 0x12421d86a30a86) (w 0x8601880390d32 0x20a018c3b909f1 0x12607288dd009e 0x4aa027c10d0a9d))) (q (q (w 0x8435440658912 0x42c02740218072 0x13e08084568073 0x109c299879d0d05) (w 0x295c38040698842 0x141c24f81e280db 0x1a7c378897f13e2 0x1404472408182fa)) (q (w 0x1c041f484490a4a 0x176436787bf096e 0x23fc4c740878f06 0x21c38183ef096e) (w 0x85404084390dea 0x31c4f9824704ae 0x17642e4817d0d3e 0x15d42ca85870f06)))) (q (q (q (w 0xd42040c5370be6 0x128422487010746 0x138427184bb0992 0xd8c0f786ff06de) (w 0x1bd4193870512f2 0x10ec21b86f112fe 0x1e0c2e480810de6 0x1bf436085370bfe)) (q (w 0x1642040c6fb08a6 0x21e34f86f112fe 0x1b0a048c4c70bf5 0x149c292850f0932) (w 0x23fc1f483ef0e06 0xf5204bc4390dea 0x13fc381838f07de 0x85404b8701069e))) (q (q (w 0x1bfc3f58650812f 0x11f4459870308fe 0x25c223845508d2 0x17cc3c185d90dee) (w 0x95c06382470a6e 0x1bec2ba859513e6 0x5f4043869f0d96 0x15d42c387830b92)) (q (w 0x1bec36585370be6 0xc7c4bc86fe810f 0x1f0a04bc4b90fea 0x26443e940dd8802) (w 0x1154234847d01ba 0x1bc437d8097088e 0x78c0f781af0876 0x10ec4bf870501bb))))) (q (q (q (w 0x161c2f980870de6 0x1e0c2ba85370b92 0x1b2c37d817d0dee 0x1a0c15584f2810f) (w 0x3960a2814d01ea 0x1b0437b80870101 0x252040c0210d96 0x1942043c43d0802)) (q (w 0x14fc37f87cd0f52 0x8404086f701ef 0x236446e88e88103 0x4a60a686828203) (w 0x10f4200804f10ed 0x11ea095c0810816 0xb7c4aa4177831e 0x1e0c2e48365031f))) (q (w 0x1bfc1bb86c112fe 0x1bdc21b808100ca 0x1e72032c0210de2 0x220451f84bb139a) (w 0x17fc0a68683085e 0x115c360869f0a6e 0x4ac37a8065088e 0x19601086fd0dee)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227608662),(7,1324114368627269655),(10,828762947220349063),(13,101167351849095),(16,105564794462273),(23,116561923940489),(24,73753441132045579616698514),(25,73148646009691107637969050),(26,1121529913986072764),(28,122407096840672632358789126),(31,2842927),(33,96768768655499),(34,129207784038539),(35,792729752087707787),(36,616559730283776518244101374091),(37,75263712908798533414658194),(39,1121524965579710617),(40,13208891140419489685574),(42,8117486230120816607376),(50,616564869325490182270510899328),(52,73751558983116981377957946),(54,75264303281162388868317248),(56,932325396946477190),(58,1085485719978451089),(63,113261375783055),(64,1035933479626719385),(66,455617247535904041732581572622),(67,1121528812997820569),(72,8670987644721400750280),(73,132506923434160),(74,136905372663961),(75,6774906707749515173943705625690126),(77,990895282651816076),(79,4722884455657577693222),(80,981870491076845706),(83,1099011914909302966),(92,136123914096138966678841088830667051163658),(93,12953510064),(101,1666466567536140338),(110,267917916330616892516175965842332328348271964787621902),(112,9187464939292614434969),(113,455617247536115711466703020046),(114,389323407845136318296708647407872421052430),(118,9187564028380021203094),(123,864775249752498240),(125,73450914551752541345202310),(126,104576031414278396255363103),(128,9187564045425337557145),(129,122407096840658888262115334),(135,113643491624268673533354039),(136,842259452384067718),(140,9150639005139001606187),(145,119859250954395),(146,132505379938449),(148,864776896872185887),(150,828746454143238289),(151,707145415577936006),(156,100615582826535),(176,85771571175454),(177,85768416772113),(187,127008761233543),(189,13208332681419566997542),(193,1324114368627269638),(197,111829881506892948957519927),(199,15503999047),(203,15503999161),(225,1062978719843827886),(229,132506923270320),(237,11585037196439035723823),(250,122406174417886809864421391),(267,1040432681274704047),(268,132503634911407),(279,601707171445247327774319198361),(281,828762948562706598),(282,11142108172536586280998),(283,106390195037559124419797065),(302,13651108587333000773682),(303,1116998270905163831),(308,247607352773361936419642425368),(309,132506923425937),(316,1121502422637977753),(321,127008761127095),(344,33853944789819433242951714),(352,1121523314298642585),(356,12953551015),(357,12027736546106405347334),(360,3652689537965578338310),(362,282280555275775397087943393298),(373,576519582752784426),(374,12027736550504451858438),(393,16712081438),(407,262473514573395310948597170186),(411,13208337187768711635017),(417,12765561280205943316506),(418,1630361895557636173),(423,1121529913650462902),(425,9150449805020680085568),(440,972895729361297543),(449,1121528814205788361),(462,977398780709626007),(463,1094498968963309715),(465,133605831139541),(467,109411771653779054783848495),(470,8966135553199758000274),(471,599229478014840648822615654546),(472,129208119345182),(476,981904030141407378),(477,128105386918038),(481,34760233285634986286137366),(482,918844285683703957),(511,119311441690777),(524,12322888959833724805134),(525,1035927976296177703),(534,8080597228530393317516),(549,194620672491619),(550,1089973376754573487),(551,13872496542762679066649),(565,487303293079916755378264737578398718771210),(567,75264635322574957228515506),(571,1044962122311188519),(579,1621361844068098120),(581,1085494518957662409),(583,846779546028187787),(603,12617969311018801094687),(606,136905574113473),(607,269902968788159846498022473772),(608,3288653839),(616,936862535503691847),(621,130307833077937),(622,83569393516561),(626,12765628834750780792858),(628,93696068076206599713513494),(629,13651113095330339184727),(641,846826251026555979328186146847),(644,1675405039931916340),(655,8670811983992216232071),(656,16712106200),(667,3473536),(674,14351864145614343323654),(675,2973999),(676,14499438098204019736582),(679,14942159955973048975366),(680,15089733908562725388294),(682,3449143),(683,128658095595687),(684,3514655),(685,3547451),(686,3383424),(690,11745239175),(692,2482463),(693,1116998272918749241),(694,3547423),(697,616532829433490040237800701974),(698,3539072),(699,1396214301983170582),(700,846779546028261515),(707,3547439),(710,316949224343213723158590046230),(711,163354646046384696539016463816118745096239),(713,136904701427878),(714,3547447),(715,17115838912022541379696567684838801414),(716,136905372590225),(717,18136064235225958058344462),(721,12282175623),(722,1116992773347090489),(723,1117013116661907613),(725,3547457),(726,134702188167317),(727,2028448957264014187361744988487686),(728,1058448728514674830),(729,511805949951477851509452113648690531991618),(730,15052993570294320398402),(735,136902889365657),(736,262466865186225991416331452422),(737,3088719),(738,4340945744509329376183600873127950),(739,3481935),(740,3514703),(742,3514715),(743,100617059180686),(745,6936818041062713122950),(746,3449175),(748,3514711),(749,3416411),(750,576493741612089370),(752,1085489020191482032),(754,3514721),(755,133606502260949),(757,8633923006042299809963),(760,3449191),(761,3481959),(764,96768767647783),(767,3481963),(768,2974031),(771,576524531696025650),(773,14161469587),(776,3449203),(777,11745443982),(778,287236849347309189185243791398),(780,1179713),(785,65893393987040003142942866),(787,837722313356206107),(788,16175169744),(791,911190366955408677275857461328),(792,16174940365),(793,3416427),(794,576527280542253112),(795,3383631),(796,3408000),(797,3440768),(798,133605831123122),(799,2809984),(804,1425454),(808,1573008),(830,136904701575321),(907,8043744286519219970071),(911,73148646009691107638010030),(913,136905372827793),(914,136904701059161),(935,783705507583754289),(937,100949106403997718168330257),(938,14832836817),(939,1040432130981970062),(940,2941231),(941,1117019159009239136),(942,783720353071489158),(943,846779546229465235),(944,3449209),(945,968374537145409671),(946,13872496542763753201752),(948,508960090381549647),(950,544999334170386520),(951,2842752),(952,3088512),(953,911186135677808726171221499951),(956,116562259992721),(957,11142297321521979711530),(958,828762948495417479),(960,8855419025868775497821),(961,3506304),(962,2547840),(963,1121515066954809527),(964,101167351095319),(965,11142315338119512449038),(967,13208386729564038815782),(968,1094477525801844870),(969,11437526296992653131814),(970,132506923630800),(971,1044962122311065775),(972,1121523864993988761),(974,103914385440826),(975,2744448),(976,93693927983656080322551830),(977,3416379),(978,103914385702970),(979,3481903),(981,1040432131183337622),(982,132505111437488),(983,14315123807345938333762),(984,136905506881720),(985,569517707998579937309006938246),(986,136903694680231),(988,1058448728581857446),(989,1085473625686343855),(990,2580791),(991,136905506963634),(993,136905507012824),(994,16644055070),(995,16644964481),(998,16644571265),(999,136351656714294),(1003,1053905541636317280),(1004,136354877939814),(1005,8892267492866079768721),(1006,842274297670213779),(1007,132505715417264),(1011,264949393987766175309473398790),(1014,3416435),(1015,132506990542897),(1016,132505379938511),(1017,129207784136843),(1020,134156593750236),(1021,864757652734271518),(1024,11585073225236054728730),(1026,9663930393),(1027,837755298839748666),(1028,1053944579198673062),(1029,1089998115900424375),(1030,1693423836756484184),(1031,14764843069),(1032,977391632407462054),(1034,132506990739623),(1035,108207753244613107694452806),(1036,134155184119995),(1037,129207783759947),(1038,905332938857906342),(1039,9187573052624122347673),(1041,136903694680241),(1042,1581244),(1044,136905573728361),(1045,8966176068551893532811),(1046,132506923507916),(1047,1360181098864492558),(1048,9003105606939157643476),(1049,1094498968359362743),(1050,4722848418613416312911),(1051,1540340484101824594),(1052,127007620407462),(1053,1099011915513651410),(1055,13873054995715153789016),(1056,132506990739649),(1057,1121528813870252208),(1060,702645114417438744),(1061,13872784779737511657560),(1062,129207784661197),(1063,1121529913046163639),(1064,576491542320398358),(1065,12953518237),(1066,13577312604388730871887),(1068,1040432681274720431),(1069,4722762847470307696671),(1071,616567589851405254896435781778),(1072,106115422945437),(1074,8966176068551625236614),(1075,8707921672962785788108),(1076,576493191252230170),(1078,4722776342874684735519),(1080,8965959894120512241802),(1081,13208413754460270772294),(1082,100617193570454),(1083,136904701657304),(1085,136904701657271),(1086,8560329705974331457736),(1087,136905506963666),(1088,136905507045596),(1089,129758143275051),(1090,11584965138294637936671),(1091,132506654998704),(1092,12765561280205473407007),(1093,129757137608891),(1095,100949475365906288218857546),(1096,1121528814205984976),(1098,972878135094853777),(1099,136903627563161),(1100,792729753094414482),(1101,13318846477486608433158),(1102,8892389113699881304268),(1103,2068998919981883390543564107759622),(1104,103366643630131),(1105,14832697501),(1108,127005875183766),(1110,132504104698001),(1111,132506990731457),(1112,132506990485680),(1113,136905507012792),(1114,931043344366741608341088960596),(1115,8296332496021207130562548075782162),(1116,127558852821063),(1117,95667981393966),(1118,869297543829381259),(1119,986391685037965469),(1120,73450951463264434129682638),(1121,132506923507913),(1123,1058449279075721355),(1125,103371201321300480420937750),(1126,1103452285570842680),(1127,1094477526137757862),(1128,7969948304129068834952),(1130,136905572950073),(1131,12618090908207934595091),(1134,136903761952921),(1135,12953518129),(1138,576524531696156754),(1143,1121529913717514440),(1145,9187573055922657452232),(1147,846849518089030855946956030024),(1148,995415378108162204),(1149,106115422896298),(1150,576527279736946744),(1151,12618090910408166268950),(1152,12618090910408166268998),(1153,8965964399367460831366),(1156,576493741612023834),(1157,106115490054193),(1158,12765561280206010277917),(1159,7626800087267668160892827654226016),(1160,12765628834200420999194),(1163,1058448728716075162),(1164,1094503917571096746),(1167,1639371844329545772),(1169,792729752825897095),(1170,1058449279075868826),(1171,1058449279075877039),(1172,1085463728604979342),(1173,127558852821167),(1174,8670987648019868237962),(1175,12214255641),(1176,12953452697),(1177,12953264273),(1178,990894732896010387),(1179,1094477526137757873),(1180,127005405601962),(1182,96218677100583),(1184,85768349671449),(1186,85768349671441),(1187,79171279904797),(1188,941365585442832528),(1189,98416425255046),(1190,8966135548799832473746),(1192,1040432681274695830),(1194,15503999174),(1195,981868288160776257),(1197,1053944573828915243),(1201,106115490054319),(1202,111829918476942290041921591),(1204,11437499272096421175334),(1205,1630414672719790122),(1207,8523413693231168536719),(1211,136902151209135),(1212,12322934001327489499150),(1213,113643749955257346237980728),(1215,927847080649941007),(1216,846779546095444138),(1219,1932092074401251350),(1220,1094503917638443174),(1221,12416573610),(1224,132506923630768),(1226,12322906976431257542726),(1227,12322906976431257542670),(1228,1085463728873414798),(1229,136905507045564),(1230,7600878270131204579382),(1232,71032730812578761746538634),(1233,1058470170803527855),(1234,16711688368),(1235,134156526633148),(1237,842269899086774417),(1238,96217066512527),(1239,96768768532615),(1242,136905573728423),(1244,959381633421082768),(1246,8634116660276386717862),(1247,128655344214191),(1250,106115422945456),(1252,136902151200944),(1253,4722848418062922276878),(1255,105563317608478),(1256,83569393803294),(1257,8634121186418619629703),(1258,1094503917571219657),(1259,127005942538390),(1262,7121285486749288890539),(1263,8523413693231168675974),(1264,927798153926205470),(1265,11437499272096421175318),(1266,100617059246230),(1267,16712081601),(1268,981897975645864011),(1270,85768014356507),(1272,100949106358957323512569887),(1273,11437373169657520111647),(1274,97318524502158),(1275,10201333825),(1277,1085495067438227601),(1278,118207768879242),(1279,120402966142999),(1280,114358941237388),(1281,106115489980561),(1282,1099011913835569335),(1283,96768768458887),(1285,1058470171944239243),(1286,1040432681274515591),(1287,837770698042949747),(1289,123617129618052973334986786),(1291,1058442681200525451),(1292,117570471193471488694116358),(1293,1121530463808970936),(1295,14362869846),(1298,132504104698031),(1299,96768768688167),(1300,12953444505),(1302,117570471175457090184601610),(1303,132506923622576),(1304,1085497267401220272),(1307,12765583798204147130397),(1309,136905372835993),(1311,136905506914492),(1312,4722884429816101527578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082677,get4 s2082677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b743018a2d01c9 0x6cc0dc84bb123e 0x115c25384a1036e 0xd9c16f8955088e) (w 0x17242ff897906c6 0xc9c3c185370ab2 0x1bf436586ef0d6e 0x63c42d40e58d82)) (q (w 0x1a7c21b86f30257 0x10dc37983ef0d96 0x25aa0d8c6f70e06 0x10bc36e841f036e) (w 0x1a0c07a838f0b4e 0x17fc0a6814507aa 0x1e0c29b85590bb2 0xfbc360897f0d3e))) (q (q (w 0x6ce38184370de6 0x1bcc06381b1088e 0x19407286f5086e 0x20434f86cb0dee) (w 0x1b044bf86f10dfa 0x63c1b340658042 0xc7c210841e81cb 0x227a0c7c363088a)) (q (w 0x15cc1ec83ed043a 0x1e0c2ec839711fe 0x2a41dc88768363 0x6e628587bf09f2) (w 0x19c03081b10e02 0x1b0423086ef0d6e 0x10ec37980c706ba 0x6c621c86f50d96)))) (q (q (q (w 0x1b740dc82ab0065 0x53407a81090d06 0x20437b81b1028a 0x1b2c34f86f3018e) (w 0x10e437a87830ab2 0xce01080650876 0x1c0423d857709fd 0xf5447f82df071e)) (q (w 0xcc38183ef10b6 0x1bcc06380810dee 0x1e0c2ec86cb0d3e 0x10e437a85750b2a) (w 0xce01080650876 0x16e416583051169 0x1840fa85490c3e 0x284c42841b180ce))) (q (q (w 0xc0c14d85b5042a 0x11141a481cd035e 0x103436e84a1094e 0x51407a8109081e) (w 0xf541c883990362 0x13c38183ef10b6 0xcc223845709ce 0x17642f286250bfe)) (q (w 0x1e0c2ae85370ab2 0x10e437986f5018e 0x1bf4032835d0876 0x1bdc37786b70df2) (w 0x8434f86cb0d82 0x1dca019c08108c2 0x172430680e51036 0x1bc436087830aba))))) (q (q (q (q (w 0x10f4200867c809f 0x107a032c0810816 0x23741ea8333071e 0x204217867d07d2) (w 0x1a7c21b86f3018e 0x3d434180210d96 0x1bcc0638145029a 0x176403286f5086e)) (q (w 0x1a7c37b87830ab2 0x1b2c01986c112fe 0x130c37f40658042 0x11d423e804f0363) (w 0x12c40d781e302f2 0x1b04072831f0972 0x161c3c185c90de2 0x83c328404f8aea))) (q (q (w 0x141405c40e5945e 0x424276828f028a 0x1e7445040b98436 0x3d4207868309e2) (w 0x25fc34f8145029a 0x18443c185590d82 0x1a20dcc6dd0c76 0xfd411b8305107e)) (q (w 0x30c2a885bd05da 0xf3405c81b9017a 0x1be42058329087a 0x1a7c37b86ef0d6e) (w 0x1564360897f0de2 0x15d42ad87830bca 0x18ec308855d0c4a 0x3d41c7818e8173)))) (q (q (q (w 0x31c1f7814507aa 0x2e437a84370de6 0x1bfc1bb897906ca 0x118434f86f701ca) (w 0x1c0c360897f0de2 0x17942ec85c90ab2 0x111c22887010f06 0x25fc36586f7009e)) (q (w 0x20401080650d82 0x18fc47f404f8066 0x176439283d480cb 0x1bd41cb80c70f06) (w 0x1b2c21d86f30872 0x84040804f0d3e 0x84040803300da 0x10e403286f480db))) (q (q (w 0xfbc34f86cb018e 0x10ec379806d0e06 0x19601086f7009e 0x19438084510255) (w 0x1bcc036870307de 0x1bdc019804f0876 0x204010869f0d96 0xce01086f701ee)) (q (w 0xdcc0bf889b090d 0x235c04f84670656 0x112417289f10832 0x175429b85f30b8e) (w 0x10dc043404f8c76 0x133402786f300cb 0x144c37b86ef0d6e 0x1b04378897f0d3e)))))) (q (q (q (q (q (w 0x10dc37a404f8042 0x25e420c83270de6 0x171c02786ff06ee 0x1b0437b897f0a6e) (w 0x1b02027c0210de2 0x28640a2406d92fe 0x7f412985890166 0x78c0e7817902fe)) (q (w 0x1e9c0db80e30f16 0x2063c185590a6e 0xddc040884f0db9 0x1bbc35b84190ea6) (w 0x14dc2e384530dfa 0x1ec2043c6c10df6 0x2f613980b98802 0x1a7c05e80870de5))) (q (q (w 0x9cc027870100da 0x1bf437d80330dee 0x16ba027c0210de2 0xdcc0bf80878726) (w 0x27c1e9832b0646 0xfbc4f8841911ae 0x175429b85c705ca 0x1d432740bd8c76)) (q (w 0x1d64bc83790dfe 0x10dc37a83271396 0x14dc2e380bd0de6 0x1adc37c869f12fe) (w 0x2f637886c10dde 0x1b74280884b0101 0xddc1c7883309f2 0x17541b2875307a6)))) (q (q (q (w 0x14dc31d86250b8e 0x1a7c37786b70aba 0x1c0403683ef05ca 0xcc22986f7017a) (w 0x1bf4378804f0e06 0x13e01086fb0d82 0x14dc2e3807506c5 0x1bcc21b86f5064e)) (q (w 0x1bdc03686f1009e 0x13e01080330dfa 0x1d613989b5049d 0x50417487e703c5) (w 0x2cc05f825502f2 0x1c0c1f7890111fe 0x140410a823100ea 0x11241cb88e509e2))) (q (q (w 0x14dc3d386ef0df2 0x1b0431d86110baa 0x6dc43640818df6 0x2f610a82210dba) (w 0x2f427f860b0759 0x1bd434f80810e02 0x13c21d84390de6 0xcc37b86fd08a6)) (q (w 0x12c2027c0210d82 0xc7c1bb80818362 0x1e7c17289f106ca 0x1b04378869f0dee) (w 0x225c37940c38042 0x1bec019806d0186 0x1b622a8021009e 0xddc05987db0dfd))))) (q (q (q (q (w 0xd941eb864f06de 0x18ec2e385d50ea6 0x25fc17286c10a6e 0x1bc437d86c107de) (w 0x172404b40c38e06 0x4e40f140e38f06 0x15d42c380e3035e 0x30c37980d512fe)) (q (w 0xcc37b845500da 0x84378804f0d82 0xf3440f843c80db 0x2e437940c384e6) (w 0xcc01082730186 0xddc19d80808173 0x34406685c50012 0x25a040c6f10166))) (q (q (w 0x1e9c2e381e3035e 0x1e5418b80f0812f 0xb7437f847d1186 0x140428687650a2a) (w 0x175c1e9838f09f2 0x94c0bc80970c56 0xb941e6884d0102 0x2061f786f10df6)) (q (w 0xddc2f988170dfd 0xf5c2e285d706de 0x1bc437d82e5079a 0xddc04986fe812f) (w 0x78420c81ef06de 0x17dc2fa85870b92 0x2cc129817908da 0xb940408447012e)))) (q (q (q (w 0x9bc1f786f10df6 0x1c0c37b83cd087a 0x13c03680b912fe 0x1b601086c10066) (w 0x94c0bc80dd03c1 0x171c3d386f301aa 0x1b0413785370be6 0x1b0437b897f00da)) (q (w 0x1b602780210066 0xcbc2e082e311ad 0x104c20b8423084a 0x231c0044081872e) (w 0x9cc3ce85a30fba 0x1a0c47f83530dba 0x20407c81090286 0x1adc37c806100ce))) (q (q (w 0x176c31d85d5093a 0xb6c04840818c72 0x24622a85bf05ae 0x14140e482690a35) (w 0x13bc0f081e308c6 0x94c10a817909e2 0x2cc137823904a2 0x1c0c1f7890111fe)) (q (w 0x175430880810122 0x14dc31d86250f4e 0x37c38083970aba 0xd7436086b70df2) (w 0x1bcc34f84390dea 0x1772040c6fb0876 0x131c10a899b053a 0x1ec428588dd00ea))))))) (q (q (q (q (q (q (w 0x1ed2048c10904e6 0x233c12888710092 0x9cc11087dd126e 0x12404886dc8093) (w 0x16c32780570dea 0x165c1eb40498d82 0x19c030814107aa 0x18631d85d507de)) (q (w 0x1094222813f0685 0x18e42f185db00c2 0x12438183ef0aba 0x1bd436086b70df2) (w 0x217a024c6fb0de6 0x9cc04886dd0fba 0x11fc0fe40618dea 0x6d42a7846b0b16))) (q (q (w 0x5e443481e1046a 0x2141288253042a 0x2cc29b85f30f4e 0x9bc3c18559028a) (w 0x5140ab80c5017e 0x127437786b70212 0x1bdc3c185590d3e 0x51407a882a80cf)) (q (w 0x9443ee80b310e2 0x19c36e826f0442 0x1e0c2ac80610e06 0x1bec37986f50d82) (w 0x1a7c040804909ce 0x13c036843b0872 0x12601086f70066 0x13e13f80e10251)))) (q (q (q (w 0x10ac19a811f075d 0x542df800905b6 0x13c36e87dd0096 0x1f34139869f087a) (w 0x8437b80490066 0x13e44798830802b 0x1ec428584050806 0xcc3e68273002a)) (q (w 0x1bdc024853f0dfe 0x1f3403284530042 0x1bdc024853f0dfe 0x21342df40158042) (w 0x12e139881f08aa 0x13e13984950f31 0x13c00a804b0879 0x8437b853f0dfe))) (q (q (w 0x5601980490f9a 0x143c51d87f10c51 0x6dc442404b80ea 0x16c2cc864e80c3) (w 0x110c1e140658d3e 0xdfc3f781e080cf 0x94c07681790992 0x161c03280670166)) (q (w 0x11241cb84f10c36 0x1bcc13986c10df6 0x85421c86f5009e 0x14fc37f80150096) (w 0xcc02487cd0dee 0x88c01840658042 0x19438087b10a16 0x13c13986fd08a6))))) (q (q (q (q (w 0x1bfc00a804b0872 0x1243e686f70a7e 0xaba018c0210066 0x22044cd82211146) (w 0x40426184550706 0x1bfc00a804b0062 0x1bdc02487cd0a7e 0x22ca00ac0330042)) (q (w 0x6342c940318922 0x2834160889705f6 0x854237404984e6 0x52025c4f10a02) (w 0x94a024c0330092 0x21ea027c47b106e 0x54139803108ae 0x132444840318066))) (q (q (w 0x149c28788dd0fe2 0x14fc37f84891436 0x12a032c2730dee 0x111c31d88e50c22) (w 0x9cc380839710f6 0x10e437a88970de6 0x142c20188308097 0x9cc02584510f62)) (q (w 0x1940188439112e 0x5401980210092 0x12650689de8063 0x111c4eb80b30365) (w 0xcc37b843d0092 0xc437e87cd002a 0x92423a40498042 0x140428d84fb08fa)))) (q (q (q (w 0x95c2ae86350c4a 0xcc13780488097 0x3544eb80148093 0xcc024826f0066) (w 0x1a409e84128093 0x85428a80610a02 0x2cc239825108fa 0xe5c48088ff05be)) (q (w 0x18941f7870108ae 0x1e8c31d85d50aba 0x18637e86390bb6 0x18405e818d049d) (w 0x1bcc37b869f0dfa 0x18621c86f50876 0x1c0422b88b91201 0x41c196841680cb))) (q (q (w 0x19c182889e80cf 0xf541e980c5017e 0x19405e84fd071e 0x18d428d850108fa) (w 0x17542ed806104ae 0x157431d86390c4a 0x1bcc37a869f07de 0x1241ae843b0872)) (q (w 0x1bdc37786b70dfa 0x5423080330d82 0x8401887030f9a 0x1a0c217841e8093) (w 0x5341c780f50676 0x3341ea81450012 0x1b044bf869f0166 0x15d42b6863b0baa)))))) (q (q (q (q (q (w 0x1bcc1f7804913ae 0x283421e86f70e06 0x843e68033002a 0x186019826f0062) (w 0xcc03080d51151 0xec0f14061802a 0x40c2a781f5082e 0x854278844b0bda)) (q (w 0x4405980bf04a2 0x13c48088ff02f2 0x175430885db0b0e 0x118431d86390aea) (w 0x1b0437786b7072e 0x1bd421d86f3093a 0x13c2008c69f0872 0x175430888ff0f12))) (q (q (w 0x44223863b072e 0x1c0c21d86f307de 0x9bc21c86f50e02 0x5402480610f9a) (w 0x8437b80310066 0x24640d788688023 0x1b7400481090672 0x8bc10a82210446)) (q (w 0x10e437a843b141a 0xfbc02584510d3e 0x44228843b0de6 0x1f34381804900c2) (w 0x1bdc01980150062 0x5f43c740118042 0x860a6869c802b 0xc63a489e70e95)))) (q (q (q (w 0x1a22019c2751389 0x1d2a01dc6a7029a 0x1263a1874912f6 0x1b9c375897b0dd9) (w 0x13e0a686848097 0x1860a681570c89 0x19637581b70e91 0x18603081630c8d)) (q (w 0xb12034c1b70b35 0x251432a406d854e 0x20603080758d52 0x24cc13a885300c1) (w 0x9d442980750022 0x251a008c0111266 0x54c33240619266 0x5644e8407582b2))) (q (q (w 0x4403a869e810b 0x53432e409183aa 0x57c33d409782a6 0x22ba04bc0970cbe) (w 0x4404b40b38986 0x9b416140b983aa 0x24604880b9055a 0x190a05cc15709b9)) (q (w 0x2e605c864702a6 0x2205ec4c30385 0x23f205fc0d701b2 0x201c37140c388fe) (w 0x6340d28474818b 0x376051875e81b3 0xac2070c2710f0d 0x20342d940e388ba))))) (q (q (q (q (w 0x3b616c89b881cb 0x1ab205dc20b0175 0x53c32240f793c2 0x406424865e81f3) (w 0x3e6080814701f1 0x1b92081c21f0011 0x191a083c6e107de 0x3e4080867b02b6)) (q (w 0x40608386ec81f3 0x273a083c06f142d 0x564358407580ea 0x2ac074411f8dfe) (w 0x4a6094869e81d3 0xa6a095c1bf1415 0x19ea09cc1bd043e 0x4a6094816502b2))) (q (q (w 0x4f637881590d45 0x50637d81590d59 0x1bf437a89110de1 0x53e0ac86b48287) (w 0x220adc39704b9 0x20d435741398272 0x18c416e41638d46 0x5fe2968a3082cb)) (q (w 0x63e186831101dd 0xbe24b802f0639 0x5b60b6816b0c85 0x6c635784e50d45) (w 0x7aa043c39b010d 0xea427f41b38342 0x202a0dcc223036b 0x242c26a41c38506)))) (q (q (q (w 0x7360dd86128393 0x73e4f187bd1001 0x19120e9c25f0d95 0x1a9a0aac1550296) (w 0x424209416382c6 0x19bc40286a883af 0x4f438740b98172 0x1cd40ac86fc827b)) (q (w 0x7860ac86f483b3 0x7c637b81510cdd 0x1aba0f0c1e10d4d 0x51c34f41f583b2) (w 0x19720fbc6830cca 0x3f435841fd82a2 0x59c32a40fd8e5a 0x220b3c16d0cde))) (q (q (w 0x1c9a0b6c0730446 0xd542f0422183c2 0x192402e878a845b 0x7bc10882070caa) (w 0x18a202ec6a90e1e 0x1eca117c35506b2 0x58a118c0050146 0x54c334423583ae)) (q (w 0x75a11bc70f0d46 0x208c4d242398ede 0x52c0fe423b84ee 0x19d40a986b083fb) (w 0x3f43a4423d8ed2 0x1bd44ab872681fb 0x1a2c0a586a88493 0x1aa20a5c1290dee)))))))) (q (q (q (q (q (q (q (w 0x94639a89e91112 0x9764a680a309fd 0x97e00880d513c9 0x20a132c76f04a1) (w 0x24026806f0402 0xe3c1f380cf01a6 0xbc431c85db046a 0x1d401680110296)) (q (w 0x9a632887cd04ca 0x3aa140c2091161 0x2252142c0ab019e 0xe3c142894d01aa) (w 0x114c31c85db046a 0x1d4451802d04d2 0x1f3413f842104ca 0x8d6110814b0ca2))) (q (q (w 0x10d2134c4c31161 0x230422883590746 0x20ec1c78238850f 0x8e621088c10a52) (w 0x1ac2147c2d711f1 0x243214ac6a306ee 0x12fa14fc68b0ede 0x136444481d10642)) (q (w 0x18342e683f310aa 0x1e0c1bb876908fe 0x1a7c38186ff0aba 0xa020e8c6f90dde) (w 0x5e401242818986 0x11a44fe82f300e6 0x12d422381bf0012 0x1420dfc02d10ce)))) (q (q (q (w 0x14a426984f906be 0x1cdc3ad81bf0976 0x22241c7831f0502 0x18342e685f103ae) (w 0x18ec008802d050a 0x1ccc337855d0f06 0x1bdc354823902a2 0x1f3421087270e76)) (q (w 0x8d416e8651027a 0x1460a584330862 0x114412f8529014d 0x41c19e41d79182) (w 0x136425d81ef037e 0x11fc30685f110aa 0x1ac414a855d0c76 0x5040e881590d6a))) (q (q (w 0xb4142828103ae 0x1440f080750022 0x10cc21882dd0602 0x1f3409e86510296) (w 0x9fc2108235093a 0x14fc2a186fe80a3 0x1442858520837f 0x1d2c29c874880a3)) (q (w 0x1c3c29d871483a3 0xee01d872683af 0x6dc08c853b0e69 0x1c9a11ac27f0c92) (w 0x20211cc72f0a76 0x51c337427f9266 0xa0604b868b0d52 0x54c33642a184fe))))) (q (q (q (q (w 0x142151c7270d4e 0xab441242a18542 0x14602882a1054b 0x1cca150c42104c9) (w 0x230c4ea87370186 0x1bdc337826704ca 0x1d43e683e90e76 0x52c451843307fe)) (q (w 0xffc124842100a2 0x926028814b0866 0x102411682070021 0x1441e0828f086a) (w 0xfc02e42078492 0x1cd416e87df04a2 0xf0421082070866 0xa8201fc24900a2))) (q (q (w 0x20b201fc03f0f8e 0x111c19b405d845e 0x18942f884f901ca 0x157431d8501076a) (w 0x1d6c1a0838f0eda 0xa1c21a829f0e66 0xf041f484e70842 0x1cdc3e387070e76)) (q (w 0x14401f870f00ba 0x14c425d81c881cb 0x157428082570c1a 0x1ccc3ad876d0186) (w 0x39415688a313aa 0x1cec02e87c70e6e 0x92402883e9007e 0x1a143b48690807f)))) (q (q (q (w 0x27b40d8805d829a 0x81c3e386390bb6 0xfc02883e90842 0xab445680b881cb) (w 0x10cc1ff824901ca 0x8da0d8c05101ca 0xffc0d881c9847a 0xfa421080e50866)) (q (w 0xa52072c03f00a2 0x1e0c2f2844500ba 0x108421a822f0f8e 0xfc02883c107d2) (w 0x20b41ff81c880bb 0xfc072805d0866 0xfe02883e90842 0xffc151403b8076))) (q (q (w 0xfc028803b0866 0xfe25e84528077 0x14401d84010501 0x14401d83fd1146) (w 0x197c0ae867a8077 0x1ad2028c1f703fa 0x17633c8695028e 0x39632b817d0c95)) (q (w 0x248a0aec48f1205 0x6242c94195832a 0x123c088815c8363 0x5764fb86f68223) (w 0x7263a2817d0db1 0x1b940fbc1590d39 0x81e01d81fd8dba 0x280c00881530cc5)))))) (q (q (q (q (q (w 0xab434e81570c9a 0x7de0fb86dc845b 0xec34080210dc9 0xec3728207045a) (w 0xee02187908043 0x1a6a0a7c14f0e75 0x442103c6d302b2 0x27da116c2ab0aca)) (q (w 0x19441168011010a 0x1942042c14b0042 0x4403a422f8402 0x1bdc0ab864f045a) (w 0x840a580850d3e 0xaa431188fa810b 0x8de1548824845b 0x2182010c021010a))) (q (q (w 0x20c328408584ea 0x92629d86e4847b 0x220aac15502c1 0x35e12a876301ae) (w 0x934004801903d9 0x7a43244161843e 0xdbc02b841884a3 0x67e0cf81e684cb)) (q (w 0x8c2099c04d0265 0x68422642318876 0xa3e0ac86b2850f 0x23214fc27510a5) (w 0x1a4a150c0eb0eaa 0xa3c380814d053e 0x54c359428f8d66 0x512147c28f0cee)))) (q (q (q (w 0x15b42ba42a381ea 0xa3c39c42b1828a 0x11e0038046851f 0x1992048c0910ded) (w 0x193c101801102d2 0x1f3424a872309be 0x59a0b4c6f7037e 0x1c8c26f82030022)) (q (w 0x150c2a08737092a 0x2520b3c7cd02d2 0x13244fb809591ba 0x59c37b85410e6e) (w 0x37c03a41698f9a 0x132404a866502d2 0x59c0b481bf0a86 0xc4c35a40958f9a))) (q (q (w 0x5a6155814a82cf 0x6fe0be821b0c29 0xd9a0e9c5a503a5 0xb7c23b42b785be) (w 0x1d40a886f68573 0xaee00880b882a3 0xb06258834d10cd 0x11d2165c1850465)) (q (w 0x129a16dc179088e 0x280a0b8c17102ea 0xe7429342ed854e 0x9c04542ef84a6) (w 0x57c38c402780e6 0x57e34382750cd6 0x57a178c5690289 0x82c16282c7054e))))) (q (q (q (q (w 0x1a92000ca1f0002 0x4329871902ae 0x14c1c4808c8003 0x57e09284e2811b) (w 0x16d2179c7850481 0x4217ac3eb07da 0x1a4433a86ff05da 0x5340a981590cb2)) (q (w 0x38a0abc73702ae 0x1040b040e3868e 0x18e20b0c24d03da 0x1c5c35342ed812a) (w 0x21a217bc90107ae 0x6943ca42fb8436 0x6642d840938126 0x4c217fc1bd03d2))) (q (q (w 0x22f403d41138226 0x644e4820b0eba 0x1ec0ff89c480f7 0x14fc354407b8496) (w 0x82c4e243018d62 0xc1603a815c8607 0x344181c0b90606 0x1cca068c1030496)) (q (w 0x92c18141038fae 0x7fc4ee81e4860f 0x79445d86c483cb 0x92c126807b04f2) (w 0x123c0a5407b860e 0x5a403d864901a2 0x44181407b80f6 0x1ee03d81d50496)))) (q (q (q (w 0x4ca068c3e508f5 0x45e0a58651022e 0x8621b843b0041 0x7fc0c2826d0465) (w 0x7964a0866e8267 0x4cc00880bb0171 0x4ce0a986788177 0x46608c82350491)) (q (w 0x202211ac9e703ad 0x14ec32d4249830a 0x1ec129424b8caa 0x9361f7876480f7) (w 0x13f203dc07b049d 0xafa136c50d074a 0x22fa13cc20b04ea 0x52432742bf8556))) (q (q (w 0x5260aa86830d3e 0x5420aac0bb0129 0x8d404a40df81be 0x8c6054823082a3) (w 0xba0b0c29302c1 0xf3417b402f85b2 0x21e1678086846b 0x30a167c1bd03d1)) (q (w 0x74402440c38a72 0xbe1c5802e8093 0x1a6a0e8c2d70935 0x2ec32842d98ff6) (w 0xc0e05d814a85ef 0x1aa20f2c09703c9 0x11417f4307812e 0xb0431440459342))))))) (q (q (q (q (q (q (w 0x142160c89d098a 0x1fcc14c430d826a 0x2dc428430f925a 0x19bc39d82630623) (w 0x8c0d980ee8627 0x34c1f38017003a 0x15e40cc8980802f 0xc4c35440238376)) (q (w 0x48c01e813a8627 0xa9c412403d824e 0xea091c075012e 0xee0c4892b034a) (w 0x42153c2ab0221 0x69449c403b8076 0x8dc08b43159256 0x2401d80af0042))) (q (q (w 0x5da01dc2250746 0x1ad201dc03b05f2 0x16541208263147e 0xf844aa41178aea) (w 0xee01d817789fe 0x1a8c38681090dbd 0xc5e084891085f3 0xf84113818d08f5)) (q (w 0xc660bb803b0752 0x65c0c680d104a5 0x94e18986d281a3 0x1f1c12982c700e9) (w 0x6940d580ef0627 0x11d42858215091a 0x11d423d83dd0352 0x3444a680a3013a)))) (q (q (q (w 0xc6427c81770076 0x132424688148077 0xc4a077c48b05ba 0x65c0cc81890022) (w 0xe8c285803b01de 0xc6406884f9042a 0x6d4058403b82ee 0x89427f40b18b5a)) (q (w 0x66443a40d18752 0xf601e830c81df 0x5de002800700f9 0x2be057809d0369) (w 0x26541b1800d0a89 0x18d4184843f0f5e 0x26fc42982d90a2e 0x1a6c227865f0022))) (q (q (w 0x43435086ab02ce 0x172408489ed0216 0x108c31d87610f06 0x18e43198171084a) (w 0x56436e400d864e 0x198c00889bf10a6 0x1b2437680c5089e 0x1d8420b800d0d3a)) (q (w 0x18e431d88350bb6 0x28a4008400d864e 0x1f1429d8133018b 0x7a2006c00d012a) (w 0x19e4008893302ee 0x1f1429d820d02a6 0x57c0bb4133812a 0x57e10181e9033e))))) (q (q (q (q (w 0x59e0ed880f074d 0x198c364844f0dd9 0x57c008864902ce 0x18ec3d186330ec2) (w 0x1c0e381330c72 0xe3c27f894d042a 0x1e4c378400d801a 0xa740f387bb02f2)) (q (w 0x4ce43485dd035e 0x28dc34288530279 0x4cc10a84ff071e 0x19a400889bf0406) (w 0x176c2ca8761089e 0x1c5431c85750c76 0x1b3417c81d70dbe 0x214c0ec400d801a))) (q (q (w 0x57a099ca370d1e 0x25340afc007038e 0x444df8133071e 0x176c3b0844f0ce6) (w 0x1d2c29d86390c76 0x3435786d70dd2 0x4ce0ce80f0801b 0x80c4df81c70086)) (q (w 0x59c09981e682cf 0x57c4a683db07c6 0x19b400889bf0406 0x14ec31d8761089e) (w 0x8400686d10e5e 0x67a006c4370876 0x14ac14684df035e 0x156c17687bb053a)))) (q (q (q (w 0xe3c20b85df0bb6 0x26fc101815f129a 0x2dc17881e28267 0x19bc20d81b700d6) (w 0xc9c09980110c92 0x1cd436986e50212 0x3435487270e1e 0x142c21b843b0746)) (q (w 0x2e2006c03b014e 0x4ce2708011024a 0xf6c1f0802f0171 0x4429584f905ba) (w 0xe8c12481330992 0xb7409287ac82bf 0x8402a830282cf 0x4cc264815f02ce))) (q (q (w 0xe8c1248011015e 0x35405c4133801a 0x3409980ef041e 0xf8c077815e801b) (w 0x140427c80a70a66 0x19ba006c021001a 0x1d40a782bd04ce 0x5ac33a40d583f2)) (q (w 0x15d42d580d50e6e 0x35605d81550122 0x924077c2010171 0xf206ac0d50c92) (w 0x10dc01080d5053a 0x2bc05d81b9001a 0x38201ec3a304be 0xf443f80d587b6)))))) (q (q (q (q (q (w 0x38609b814a807b 0x243a099c3e304b9 0x1f1c39b873b0eb6 0x53e0a7870282ab) (w 0x18d44bd844101f9 0x1d8431c85db0096 0x1104444415f8c76 0x1bfc36e83270eda)) (q (w 0x57c16c815903b2 0x4f40a081e1029e 0x1d840aa86390bb6 0x25320b5c7c70c76) (w 0x1ad2047c2d5011e 0x25ec35a417185b2 0x25ec38a41778d5a 0x10ec0b541978e22))) (q (q (w 0x29c285803b0a02 0x5ae21b800d007a 0x67e399897b0e75 0x1cac084844109c9) (w 0x18e42ed863512f6 0x23a0dac63b0ec2 0xe3c1d982e1084a 0x42418b899509ca)) (q (w 0x6d43a387410e5e 0x5dc0cb819f06ee 0x172431c85db09ce 0x23e31d87610f06) (w 0x1c4c3a2815f0e99 0x124025808f0e6e 0x1263e3863b0ec2 0x1c4c07e88530f01)))) (q (q (q (w 0x1a32025c7370dd6 0x136423f86ad029a 0xddc31782ad11be 0x95c3e3855d0c1a) (w 0x16b40c78230811f 0x13fc4a683e710a6 0x98c1c783e90cde 0x1b4c37283170eda)) (q (w 0x1aa439387330e6a 0x12c0998021011e 0x176c1e6804904ae 0x140428587c70c72) (w 0x172047c43b086e 0xddc062862f055a 0x1834010808f0e76 0x12412b804b0aba))) (q (q (w 0x18e42ed816b079a 0x140428587c70076 0x10dc006803d014e 0x214c027404b8876) (w 0x95c02586a30e1e 0x1404285816b0092 0xf34006803d014e 0x3601d84370876)) (q (w 0xf642980c5012d 0xf413a82a5012d 0x5c43b88176807b 0x95c07840498d62) (w 0x1db4015897b07d2 0x56431d86ff0ec2 0x194403a814f0282 0xec099803d0092))))) (q (q (q (q (w 0xf63e380a70a02 0x19bc42980610d15 0x25ec0aa825704c6 0x1cdc39d863b0ec2) (w 0xf435487330da6 0x29c280803b0f8e 0x1d405d815c807b 0xf405d804984be)) (q (w 0x10ec21b800d0582 0x21fc06a834e807b 0x1482006c00d007a 0xf6285887f07b6) (w 0x8440c81690a65 0x27d444c404b801a 0x10614d81210082 0x6ec004802901d5))) (q (q (w 0xe8c21b80b10082 0x13d41f1800d01a2 0x1862020c0110096 0x3d4012814300e6) (w 0x44414b81870052 0xbb42ed80410556 0x1141f083e3071e 0x10ec21b800d0022)) (q (w 0x8b2020c04b09ea 0x34421b8041010a 0x10602584f5001a 0x34421b822d0295) (w 0x48c0f8404f801a 0xb74017805480bb 0x174354402f8992 0x13c15588250246)))) (q (q (q (w 0x12c27a800d0082 0x494185838c8083 0x12e26f84e30992 0xa4413e898b0021) (w 0xc3a027c5351116 0xbf416b84cb0382 0xb1413e40558006 0x1e4400e81b30022)) (q (w 0xec1d1804b00aa 0x13fc01e843b086e 0x13e4295800d1066 0x34c412827c80bb) (w 0x14ac01e800d1066 0x2402e83e709f2 0x36a030c00d01a2 0x18400185790022))) (q (q (w 0x13c295805d07ce 0x840d0819b0352 0x13e427f803d01a2 0x13e00680411066) (w 0x10c15581a311a1 0x3202ec0110af2 0x2342030c4ff0f22 0x174011819d0556)) (q (w 0xe8c00880d300c2 0x8e027800d0082 0x28401781d10995 0xc32017c1c50532) (w 0xbc02ec30f0526 0x7ac0d681690a6a 0x10ec21b8021138a 0x13c01d803d09fe))))))))) (q (q (q (q (q (q (q (q (w 0xc1d180af07ca 0x36c0098019003e 0x34402088330046 0x10dc02e4003801a) (w 0xe8c057800d0876 0x2804109401f8042 0xc7416e816506b6 0x14d41d1801f09b6)) (q (w 0x641f288250042 0x20cc01180db0026 0xc0d2800d01a2 0x5a2009c04109fe) (w 0x3400980198552 0xe011800301de 0x1e4400e80ef140d 0x12a009c53500aa))) (q (q (w 0x132410182dd092e 0x6429a8013003b 0x13fc21d84370042 0xc1f3803b001a) (w 0xbca009c3a30082 0x7e338866102fa 0x8e36d83f70c69 0xc44356817d022d)) (q (w 0x2540e9801f0046 0x209400fc09504a6 0x8400986490032 0x13e428084ff042a) (w 0xec01e800d1066 0xdc43c840138082 0x8429a801d00aa 0xf9c00980110076)))) (q (q (q (w 0x10427f804f0006 0xe8c21d8437001a 0x63c00b82fc803b 0x4400e82ab0162) (w 0x13c00183e70026 0xec1d1804109f2 0x32001c00d0876 0xf6c03040138032)) (q (w 0x6613a8962802f 0x61c01280730ca1 0x52c24780170052 0xc1ee83df0032) (w 0x1f7a00bc00d0026 0x102416b84cb0406 0x10dc21d8045002e 0xc01e800d0746))) (q (q (w 0x5e01080130a6a 0xa4c41280110619 0x10dc3ef84cb061e 0x4c29a800d0876) (w 0x2bc1ed84ff0042 0x5c008840905ae 0x66001803d0746 0x9403f820b0619)) (q (w 0x132c18788650526 0x7a00ec1990022 0xc6c00c801d041a 0x1924057840905ae) (w 0x4c29a80170022 0x13e441982150a02 0xf6c1ef83dd09fe 0xec1d180210006))))) (q (q (q (q (w 0xf4006843b086e 0x3630083628007 0x5b412a40138942 0x5e0c285cf017e) (w 0x102200cc81d05f9 0x9f400c83e71022 0x18d40a740198876 0xa1412b83e9012a)) (q (w 0x159400c802b01d2 0x6629785010402 0x143400c80cf0609 0x14d4440852f055e) (w 0x840f381bd0956 0x241d4801708a2 0x80408380030aca 0x6606780e8802f))) (q (q (w 0x159400483050296 0x41c00b819b033a 0xffc14240178402 0x5e00b8650803b) (w 0x5c00fc0110609 0x861ee87c2802f 0xac02180190011 0x52c1828201032a)) (q (w 0x5c22981890ca2 0xa140a540238006 0x11e44e983dd0012 0x6a40d3827d0086) (w 0x62402480230342 0x8e001801708a6 0x8c24880210361 0x7c001801708a6)))) (q (q (q (w 0x114c2ab89bc8007 0x7e0628002802f 0xc41282ad0501 0x31c3564003803e) (w 0x28a4328401f8daa 0x12dc4ce801e8043 0xf4c07b83d507a6 0x8e10182ca803f)) (q (w 0x142010c0210171 0xc12012c2a90556 0x58a012c0251406 0x22c352839700ee) (w 0x10cc3aa83ff0d4e 0x3ac3598421085e 0x2ac06e82a7126a 0x26ac1558927000a))) (q (q (w 0xac10080950296 0x8040128033004a 0xb942248872804b 0x15c03582508053) (w 0x1cfc275871a805f 0xce22f84590e52 0xee32c805b0d61 0xc604a853b0061)) (q (w 0x245a01ec0790399 0x262c42c40419296 0x64c0d081e6808b 0xaac0a44049837a) (w 0x584004892500de 0x87c02489510036 0x11405d81930b62 0x2ec06f401b837a)))))) (q (q (q (q (q (w 0xa1a022c0bb0d3e 0x6e05d86c10036 0x199400d826f042d 0x6e05d86c1008a) (w 0x26240d281a9042d 0x2ec360801b0326 0x6c22b81c28037 0x174c06c89ae808b)) (q (w 0x11414882930776 0x6c22b87970326 0x2162022c0bb0d82 0x6c22b80450506) (w 0x115c18a80bb0d82 0x11605d801b0d82 0xbdc05d82010d81 0x28141f888cc8093))) (q (q (w 0x199413889bf0e06 0x35c05280cd0de6 0x95c00482230f56 0x12410b8043032a) (w 0x64c00d804505ee 0x6e05d80950d82 0x14fc33c89e70ce9 0x1b4a022c66f0a76)) (q (w 0x256a024c6d90a7e 0x4644f380650a7e 0x14fc018404f8c92 0x13c04a40318e6a) (w 0x8dc04a404f83aa 0x252027c04f00a3 0x1d6400a4045808a 0x15641480158ef6)))) (q (q (q (w 0x1c7a02ec20d0129 0x8a401a80950176 0x25405d87c7006a 0x1f1202ec05d03aa) (w 0xb1404a406180d6 0x14ec376405d80ba 0x9d409640658dca 0x28c04e81e50102)) (q (w 0xab44f382270f8a 0x17404a80bb0552 0x142c01f887e80d7 0xaa411382290152) (w 0x1ac04a80bb0f8e 0x13fc147405d80ba 0x1ce0ea82ba80d7 0x27ec0d482c70129))) (q (q (w 0x54404a80730422 0x25410682c480e7 0x421b823880f3 0x16142e48419132e) (w 0x494125805f03c6 0x2ec3e7817d06de 0x17431e84e1012a 0x22bc3ec8453041a)) (q (w 0x279c02780730062 0x184034407f812a 0x2ec3e7817d0436 0x1fc1474085812a) (w 0xa7445787d9010a 0xc403c82a900ca 0x1e604a89e700e6 0x17427d852b0589))))) (q (q (q (q (w 0x114c04a8079041a 0x59c07c407f88c2 0xc9c11c826d0022 0x25410689e703aa) (w 0x2140308012810b 0xab429584fb088e 0x12ec018807300ba 0x221c1b780790992)) (q (w 0x279c03f87d9041a 0x342524013812a 0xb741648838801b 0x34193823904da) (w 0x1cc02e804f00c2 0x1e426484bb0062 0x1fc3ec888706de 0x4c04a820d13ce))) (q (q (w 0x1a415c83648027 0x1234443836f00c2 0x17fc25184490fb2 0x86c144859f0b8e) (w 0x1f3c14e82a900ca 0x25410680bb13ce 0x2dc151841e80d3 0x15b402287c5077a)) (q (w 0x10a42e582790a66 0xb7c025836501da 0x2ec4f387cf06ba 0x128a025c095041a) (w 0x5f422481e30a8e 0xc9c025823880ff 0x2544f3800d063e 0x1234443847306de)))) (q (q (q (w 0x1a4030807f0fb2 0x12ec009828f08ae 0x1cc027820d00f2 0x2ec4f387cf0062) (w 0x17ac47d400d812a 0x1bac29f86e48027 0x1a4429f868a8097 0x3940fd81c880c3)) (q (w 0x25405d81e303be 0xea034c00d009e 0xc0402d86550a7e 0x16e10580948077) (w 0x6fc12b850100a9 0x128c16684cf0b1e 0x15fc22d8633094e 0x144c3bd8449002a))) (q (q (w 0x1ccc29f8744802b 0x1ce0cc847480ab 0x269c04a851d0585 0x5402a8073001a) (w 0xa3c0f7804f0096 0x4c006803508ae 0xb1404a81d500ba 0x2ec0248031012a)) (q (w 0x122009c00d012a 0xd604a800d0176 0xfe3df850b007d 0x2c05a805905a1) (w 0x78c27681f304b6 0x14040ee8969048e 0x124423a852302f2 0x25413b821b009e))))))) (q (q (q (q (q (q (w 0x7cc12d80e28017 0x542c784a70946 0x196400580550892 0x13c35f873d0e12) (w 0x1260188513001a 0x195400a800b00a9 0x754024853f0e9e 0x2e018800d009e)) (q (w 0x56006803b00d1 0x416f84390469 0x1014200847310fa 0x5443b849107d2) (w 0x1554308800b008a 0x16743d385ff0bb2 0x86c144859f0b42 0xfc14784570096))) (q (q (w 0x3402e804f0176 0x25400982a9053a 0x24cc022400b806a 0x340308301028e) (w 0x2c04a8013055a 0x252005c00d0f8e 0x254163800d84ee 0xab402d80808027)) (q (w 0x25400682c3058e 0x2c0598094801b 0x72a00ac00d0f8e 0x1f1c04a8031841a) (w 0x2f201ac00b001a 0x75404a80350552 0xd600687c70016 0x34345853b0d29)))) (q (q (q (w 0xa3444184148077 0x10840bf823901fe 0x83414e805100ca 0x17d42e685f70ab6) (w 0x130c420847d08d2 0x1f3c0be87c70016 0x1f6401a84470176 0x34156803b002a)) (q (w 0x20bc25a403b812a 0x92c0a8894900be 0x1fe428681250fe2 0x11a42fb85870076) (w 0x24c420826908fa 0x1f1c00584c3041a 0x343e787d902fa 0x115422380950176))) (q (q (w 0x1f1c0188015006a 0x2e04a800b001a 0x2c3248a250f8d 0x192404a8977012a) (w 0x8643e3400d8016 0x2c32482c70026 0x7fc04a800d0552 0x2e04a800b0c92)) (q (w 0x15d2006c0a7051d 0xc14740138016 0x560d480f28007 0x15c0bc87a10289) (w 0xc60d781e903ce 0xd600880770879 0xa3a011c26f0045 0x139c22b403b89f2))))) (q (q (q (q (w 0x11600582bc807f 0xa3a024c4e70455 0x1434147404b8a16 0x1460058518809f) (w 0x135a02ac3ab051d 0x2c22240598016 0x17600584d880b7 0x214202fc4e708a9)) (q (w 0x2c42d40618016 0x1a6005855c80cb 0x18ea039c00b0c69 0x2c31c40798016) (w 0x206005878280ff 0xa3a042c00b10d1 0x2c04f408f8bce 0x25600588e48127))) (q (q (w 0xa3a04bc8b3051d 0x1ec4147409f91de 0x28e00589088143 0x1132052c00b1481) (w 0xe7c14740a789ce 0x2be00582fa8153 0xbaa058c00b0b19 0x2c15840b38016)) (q (w 0x2e0058606816b 0xca05ec2a7051d 0x3ec147403389ce 0x26c0938136817f) (w 0x34623f878e8137 0x34e47f85d500f1 0x1b4a06ac92f0cc1 0x1b2a06bc69b029a)))) (q (q (q (w 0x35c33f8207053e 0x25a434e40d581aa 0x3c12040d793e6 0xfbc061400f8486) (w 0xc1415281e48187 0xc1c152830481b3 0xe5c47b40d981b2 0x9c097808881b7)) (q (w 0x902044c209004f 0x2bc15981af127a 0x1e8c03c85551002 0x12206ec21b00fe) (w 0x12614b8135013a 0x86c4b485f90511 0x6e048801a813b 0x7ac0de803f12dd))) (q (q (w 0x1c4328409183ce 0x37e4c3808080e3 0x14ba071c1590dfd 0x140401d40e58956) (w 0x3a601286188077 0x54c3778a290ccd 0x199a075c70702b2 0x1c1c075801102a6)) (q (w 0xddc02e40eb8d42 0x4e408e800880bb 0x2352076c1910256 0x2c03080d30a02) (w 0x34e09284e08017 0x25a077c0030879 0xc1413b82c7034a 0xd4038807c812f)))))) (q (q (q (q (q (w 0x4402181eb135e 0x69407980f10132 0x8ec3da85270356 0xe04b827b0006) (w 0xac03b87790115 0x4407780210402 0x25c00184030087 0x63417784788007)) (q (w 0x1af2038c49104e2 0x1f60b7817502f6 0x44045c26f014d 0x26610286fe812f) (w 0x19d435881530e6d 0x24c11f83d8814f 0x4451480e281e3 0x29e3588737014e))) (q (q (w 0x38e150802d1145 0x1eba079c0eb0aa1 0x3ac2a240f781d6 0x3ee075854881f3) (w 0xe207ec0eb116d 0x3ac17a403981d6 0x6e05d801a81d7 0x142038c43700e1)) (q (w 0xa2a028c26109d2 0x26201bc289006e 0x9c03a40998412 0x9e32889ad0252) (w 0x5641680151321 0xac094808d015a 0x2b610180750ca2 0x3fe3288125004d)))) (q (q (q (w 0x2b407f80ab0029 0x1d4094802b011a 0x91200ac2030ca2 0x1e405185550566) (w 0x278c159828880eb 0x1e400985550ab6 0x624081408d8436 0x6bc39a83270166)) (q (w 0x15c01781eb059e 0xc9c15b402f8e4e 0x1ee401f873508f6 0x4240e740578312) (w 0xb1c14e86e504ae 0x2dc10582c500da 0x19bc05c80bb01aa 0x1b635483050502))) (q (q (w 0x3ba051c29d0149 0x1c9c084843b014a 0x25a2052c6a9086e 0x2bc2ca81af144e) (w 0x42405282b30026 0x24c437b80110d52 0x10ec077872700da 0x15c08140a5886e)) (q (w 0x20401780b30b92 0x249c0d781f5064e 0x4438786a91302 0xaac077872700da) (w 0x24c40a580a50dca 0x10dc077872700da 0x97c369402f8876 0x3bc393806d005e))))) (q (q (q (q (w 0x82017c43b086e 0x4401780218402 0x10ec077872700da 0x14c00e402f886e) (w 0x194401580ab0226 0x2202bc8250296 0x1b600886510aca 0x52a02bc057104a)) (q (w 0x4402b848f04fe 0x44514822e80af 0x14c015801c814b 0x28a403686510296) (w 0x33c071401d8022 0x26c32880ab014a 0x1b421b8057003a 0x760088a290296))) (q (q (w 0x3841aa802d0789 0x11c013823d0262 0x74003804d00de 0x28a40a58651014a) (w 0x8f200ec011005e 0x1944026806f0056 0x4432882010296 0x62013c0111452)) (q (w 0x52c013806d0056 0x35200cc0c50ca2 0xaac0fb809d04be 0x3140a5829d0022) (w 0x10dc21d80ef005e 0x7400c8257014a 0x364009855b0b2a 0x761c7806a8033)))) (q (q (q (w 0x28a013c1410e65 0x1441ea402b81ea 0xb63b085550baa 0xbe4d1836b05fd) (w 0x1042023c6270e4d 0x824323404d864a 0xdbc14a83791086 0x41405a40518d46)) (q (w 0x60c2bd80fb00c6 0x4c2ca821b048e 0x26423e805c80af 0x624048847903de) (w 0xb9c1cd805703fa 0x31c03284b705be 0x56435b801b0d96 0x36400881d507de))) (q (q (w 0x1a4306865108c2 0x4f400080810bb2 0x25c06c40578032 0x174100809080bb) (w 0x6406c80110326 0x85415f810080c7 0x31c03089e3005a 0x1bdc03180d50ad6)) (q (w 0x1e40a5865100ae 0x10f400080130b2a 0xda02bc14f0032 0x15ec29980fb053a) (w 0x324280800f085e 0xb410d80730182 0x7f402e80d502e2 0x1a7c35480e907de)))))))) (q (q (q (q (q (q (w 0x7540a780570d2e 0x52c23080d90022 0x165403f87a300f2 0x6421e80010026) (w 0x2340108030801f 0x2042ac80d90022 0x406380130b2a 0x19f406c40218032)) (q (w 0x19416f81b0805b 0x18c06a802d07d2 0x194400080d90022 0x25ba018c00f0032) (w 0x5e429281ed0196 0x2341238257035e 0x165403f87ed13c6 0xde10d80190026))) (q (q (w 0x17bc07583230895 0x30407e84f106c2 0xfa401b83cf07a2 0x1fb404085c908c2) (w 0x86c00c800100fe 0x4ec015842c806f 0x26b4041402b80a6 0xac05580e70402)) (q (w 0x108401688dd00a6 0x7f406a803700b6 0x1aa4074807100a2 0xc435586970d3e) (w 0x4409e843d001e 0x178c328814b01b2 0x1b2a007c01900d2 0xfbc0ac84b70036)))) (q (q (q (w 0x173a015c0190002 0xfc23d402d80ee 0x4040bc82df0b62 0x12dc4f989e301be) (w 0xb406a856b018e 0x2042ec814f0056 0x4403b80130b2a 0x8841cb865101b2)) (q (w 0x64000800f0872 0x7f402380848057 0x56403d81af042a 0x6c0c9875710b2) (w 0x6e06c801104e6 0xac00d850301a9 0x4403b80810bb2 0x8841cb865101b2))) (q (q (w 0x64000800f0872 0x25a423e82da8037 0x3540b8810f0316 0x64000814f005a) (w 0x1aa421c82210ca2 0x4434f80e903fa 0x64c507402b81b2 0x3aa016c0d904e6)) (q (w 0x1422018c441009a 0x11ec0bc80d704b2 0x240406d82df05a6 0x187c2dc844b0062) (w 0xe407d80f30bda 0x434223800b0192 0x62c4b2821b0216 0x144c01680d501ba))))) (q (q (q (q (w 0x1aa407481fd0056 0xe5c00d86970d3e 0x10e403b80330442 0x1fb42ca800f06ba) (w 0x4c31285d90b9a 0x44034808100fe 0x4328846101b2 0x8c06c400b8032)) (q (w 0x107428f8040801f 0x3644d180ed13ca 0x22c06c40138256 0x283a011c02f0037) (w 0x24c39d817904e6 0x1c6406c82e50052 0x9cc03d402b8032 0xa4049873b02f2))) (q (q (w 0x4c00d402985ca 0x364008843d0ca2 0x8c00c800b00be 0x2c02f80d90022) (w 0x6e10488088027 0x5e4100826f0465 0x194409e82e50126 0x2c06c80110282)) (q (w 0x4c0fa80190002 0x22400381c68047 0x1e06c8999070e 0x10e432880350b9d) (w 0x6406c80110046 0xac00d87368047 0x6e39a80d90022 0x6c014800f02ad)))) (q (q (q (w 0x1c3c172809302f2 0x6400080d90022 0x53a00dc6a90e6a 0x93c0bc89b501a2) (w 0x4c39a800b0e66 0x342014c0230e6e 0x9cc0d9814f02f2 0x36400887370052)) (q (w 0x4c39a800b0e66 0x854280800f0046 0x8841cb815b012a 0x194400d843900ee) (w 0x1ccc00080d90022 0x8c00981030e6a 0x1e42f8807f0fda 0x42007c0190016))) (q (q (w 0x1a7a009c0d9002a 0x2bc14482b5027e 0x268c0fe40158436 0x12ec0d78059002a) (w 0xc7c20c84b10972 0x4c08f888f06ee 0x17c06c8011027a 0x183400780d50002)) (q (w 0x1e8c04085c900d2 0x2c0a0801900fe 0x30c25b81708027 0x5606a814f07de) (w 0x8d43bc833109a1 0x6e1f4840311ba 0x8e4b285010a41 0x6c011802f03f9)))))) (q (q (q (w 0xe5c135811f002a 0x4c21c80770442 0x36400881410ca2 0x3c06a800100be) (w 0x1fc3f680810bb2 0x138a009c0190016 0x56104892904ca 0xcac04380f109e1)) (q (w 0x47c44784810646 0x60422d847d002a 0xb94049846702f2 0x406c801100fa) (w 0x17642e4800f01aa 0x17c403f87ed0102 0x1124328801900f2 0x4c0fa800b0282))) (w 0x2b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(1,16711893106),(3,596757828733790560572348178574),(5,15503720563),(6,1099002566376079474),(7,12886401139),(8,1425561),(9,129205502107745),(10,105560834580559),(11,1053967119858139311),(12,215),(14,124256760250451),(15,103371644007166285533864018),(16,517949695235383327),(18,102816082436126),(19,15436611686),(24,8276079805139522476525978659774546),(25,1666451723256750181),(26,981902376779784335),(29,124258907758706),(30,113812004266123),(33,119860995760242),(34,1441187618913452080),(35,981886979790856219),(36,66497856896849515814010995),(37,16712114290),(39,16443416690),(42,120410684416114),(48,30790016974870),(50,396364600662482975),(51,12765628834200420605963),(52,413),(54,105563385118858),(57,66528238829624),(58,19647221532259493615976470),(63,416),(64,428),(71,129757070663794),(74,63779392733266),(79,1121526064285810802),(80,136903694680178),(83,1966192),(84,1017933924591100018),(88,36574286156372784414244886),(94,842269348122902642),(95,71032915262005098922950770),(97,4464621029226963460152),(98,1581209),(105,1085497266796888209),(106,1490998),(108,152),(110,52895744001406655141437466),(111,47834259308566),(114,1099007516930179243),(119,14631420018),(120,6936868843000473018281953585455155),(121,1841990940500246534),(123,1747451636638908488),(124,1751918947952836614),(129,1053968764360220768),(131,1058442681200550027),(158,13825998926),(160,126456722931809),(165,1573020),(167,16644571256),(170,931005871798895162593184219232),(173,111829881547431942942285874),(184,1116998272918429726),(197,111829881506892948957519927),(250,15705047146),(254,12886425658),(272,14631305306),(283,1581243),(294,113643491678320666228826199),(309,132506923425937),(383,129205167054990),(418,1630361895557636173),(472,129208119345182),(603,12617969311018801094687),(608,3288653839),(690,11745239175),(693,1116998272918749241),(721,12282175623),(725,3547457),(737,3088719),(742,3514715),(743,100617059180686),(748,3514711),(793,3416427),(795,3383631),(808,1573008),(941,1117019159009239136),(958,828762948495417479),(978,103914385702970),(1014,3416435),(1028,1053944579198673062),(1095,100949475365906288218857546),(1125,103371201321300480420937750),(1134,136903761952921),(1238,96217066512527),(1266,100617059246230),(1279,120402966142999),(1300,12953444505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x12dc03380f30061 0x3c40fe82e9004a 0x56c0c58173043a 0x10e41108033072e) (w 0x19442248015027a 0x406c80110282 0x4c0fa800f01aa 0x1fb404085cd0bb2)) (q (w 0x4e00c800b00fe 0x4c35480210ded 0x12200ac00f01aa 0x7f408d87a5085e) (w 0x4c0a5843d002a 0x37200ac00f0032 0x3c06a81fd008e 0x10e400986a90dee))) (q (q (w 0x364008801500ee 0x1dc17f401b8ca2 0xc941a284108043 0x87407c83b701ee) (w 0x40c0ad8067012a 0xba400d80210e6a 0x232c1cb80df05c6 0x31c00a84390442)) (q (w 0x36400886a90ca2 0x1aec00780d50002 0x176400987330e62 0x1fb431980810b9a) (w 0x2e00c800b00fe 0x2c007ca2901b1 0x362005c0d90022 0x173c0084013818a)))) (q (q (q (w 0x36400c8651006a 0x8040c481ea802b 0x6432880350022 0x9ac003401b81b2) (w 0x32003c0d90022 0x10c027843101ca 0x8040f4800b0296 0x6432880350022)) (q (w 0x93437f402181b2 0x1d428086250dee 0x84229800d00d2 0x7a40f581af02f2) (w 0x6c01380070402 0x53c00a80d5018e 0x52c07780010022 0x6432880350016))) (q (q (w 0x7f4110810901b2 0x3200dc00b0006 0x14041d88201002e 0x1ac40618073004e) (w 0x5401a8171000e 0x1ad41f7814b0ca2 0x6400080d90022 0x6c354800b01de)) (q (w 0xe009800b0006 0x1b2003c20901a5 0x2c00180ef007a 0x2f2009c0d90022) (w 0x52c0058013000a 0x8dc06c80110006 0x23c00340038006 0x159405f8808800b))))) (q (q (q (q (w 0x2c00c81890402 0xc21c80d90022 0x4e217852e800f 0x22003c0070ca1) (w 0x3640088201020e 0x27942d180cd0ca2 0x35200ac0d90022 0x130c0024017818e)) (q (w 0xc06c80110016 0x14ac254800c800b 0x170c447401b8016 0x53c09e8027049a) (w 0x29c00c80010872 0x140418f8005000e 0x15420f801b0026 0x2408a80ab026a))) (q (q (w 0x15940058201020e 0x10bc06c80110ca2 0x86001814b002a 0x18dc02284c106cd) (w 0x5c17280b10b56 0x15ac3ad862d0c4a 0x1ccc387873b0da6 0x840aa86f70d52)) (q (w 0xc7c00d80130a02 0x2ac09a841f053a 0x1540a5842f022a 0x159408380a70012) (w 0x4432880050402 0x4001843901b2 0x2c00a80070032 0x2374263809e800b)))) (q (q (q (w 0x2c06c80a1080a 0x1400180d904f6 0x444d685ce800b 0x2c22980a901b2) (w 0x1c00180050ca2 0xe3c01d80728027 0x2c032801f02e2 0x5604085d90872)) (q (w 0x18406f82150039 0x541f7856b13fe 0x35409e802705ca 0x40058013029e) (w 0x10e400284530032 0x173a000c0070006 0x2a43be800900de 0x364008800b04e6))) (q (w 0x12c00640038006 0x432880030016 0x6003800508a6 0x52c32885650179) (w 0x36400880010016 0x6c8011001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h31 h55 h59 h61 h79 h84 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 Z1214 84),Z2259,Z3808⟩,⟨(R Z351 u79 79),Z1452,Z2653,Z3945⟩,⟨Z630,Z1799,Z2965,Z4076⟩,⟨Z937,Z2041,Z3539,Z937⟩⟩,⟨⟨(R u65 Z129 65),Z1274,Z2329,Z3849⟩,⟨(R u65 Z443 65),Z1502,(R (R Z2721 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨(R Z666 u79 79),Z1854,(R (R Z3118 u123 123) u128 128),Z4120⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2088,Z3595,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),(R u16 Z2448 16),Z3886⟩,⟨Z528,(R (R Z1654 u95 95) u128 128),(R Z2779 u62 62),Z4019⟩,⟨(R u16 Z729 16),Z1905,(R u63 Z3273 63),Z4149⟩,⟨Z1069,(R u98 Z2154 98),Z3670,Z1069⟩⟩,⟨⟨Z314,Z1401,Z2594,Z3923⟩,⟨Z595,Z1752,(R (R Z2909 u119 119) u128 128),Z4054⟩,⟨(R u16 Z791 16),(R (R Z1979 u47 47) u55 55),Z3422,(R u16 Z791 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u111 Z2207 111),Z3756,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1218,(R Z2275 u112 112),Z3817⟩,⟨(R Z403 u80 80),(R (R Z1469 u31 31) u61 61),Z2678,Z3951⟩,⟨Z634,(R u34 Z1813 34),(R Z2991 u62 62),Z4095⟩,⟨(R u84 Z950 84),Z2053,Z3545,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1283 u81 81) u90 90),(R u126 Z2361 126),Z3861⟩,⟨(R u65 Z452 65),(R u126 Z1530 126),Z2732,(R (R Z3972 u79 79) u112 112)⟩,⟨Z702,Z1867,(R u126 Z3220 126),Z4125⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2106,Z3614,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1369,Z2499,Z3900⟩,⟨Z532,(R (R Z1658 u80 80) u128 128),(R u126 Z2793 126),Z4034⟩,⟨(R u16 Z779 16),(R u34 Z1917 34),Z3319,Z4158⟩,⟨(R u18 Z1077 18),(R u98 Z2163 98),Z3686,(R u18 Z1077 18)⟩⟩,⟨⟨Z319,(R Z1415 u20 20),(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨(R Z612 u80 80),Z1766,Z2922,Z4060⟩,⟨(R u16 Z795 16),(R u111 Z1986 111),Z3464,(R u16 Z795 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3765,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1228,(R (R Z2297 u47 47) u61 61),Z3829⟩,⟨(R u1 Z417 1),Z1478,(R u84 Z2682 84),Z3957⟩,⟨Z643,(R u98 Z1829 98),(R (R Z3015 u90 90) u114 114),Z4108⟩,⟨Z960,Z2065,Z3575,Z960⟩⟩,⟨⟨Z194,(R u18 Z1297 18),(R u126 Z2374 126),Z3868⟩,⟨(R (R Z510 u66 66) u90 90),Z1606,(R (R Z2747 u119 119) u125 125),(R Z3977 u79 79)⟩,⟨(R Z718 u80 80),Z1881,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4133 u112 112)⟩,⟨Z1025,Z2117,Z3635,Z1025⟩⟩,⟨⟨Z282,(R (R Z1390 u95 95) u123 123),Z2525,Z3906⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),Z2872,Z4040⟩,⟨(R u16 Z783 16),(R u98 Z1937 98),Z3327,(R u16 Z783 16)⟩,⟨(R u18 Z1089 18),Z2179,Z3706,(R u18 Z1089 18)⟩⟩,⟨⟨Z330,(R u84 Z1429 84),Z2636,Z3934⟩,⟨(R Z616 u80 80),Z1780,(R (R Z2938 u59 59) u61 61),Z4067⟩,⟨(R u18 (R u1 Z836 1) 18),Z2014,Z3489,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,Z2233,Z3787,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,(R u111 Z2303 111),Z3840⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),(R u84 Z2693 84),(R Z3963 u79 79)⟩,⟨Z653,(R u98 Z1839 98),(R Z3094 u59 59),(R Z4115 u112 112)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2077,Z3585,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),Z1341,(R u127 (R u111 Z2422 111) 127),Z3882⟩,⟨Z519,(R u16 Z1623 16),(R (R Z2752 u119 119) u125 125),Z3995⟩,⟨Z722,Z1894,(R u63 Z3269 63),(R Z4138 u112 112)⟩,⟨Z1039,(R u98 Z2145 98),Z3644,Z1039⟩⟩,⟨⟨Z303,Z1395,(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨Z558,(R u98 Z1736 98),(R Z2884 u55 55),Z4046⟩,⟨(R u16 Z787 16),(R u98 Z1948 98),Z3337,(R u16 Z787 16)⟩,⟨Z1135,(R (R Z2196 u47 47) u59 59),Z3722,Z1135⟩⟩,⟨⟨Z342,Z1439,(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨Z622,Z1792,(R (R Z2959 u123 123) u125 125),Z4071⟩,⟨Z917,Z2020,Z3496,Z917⟩,⟨Z1191,Z2252,Z3799,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1215 84),Z2265,Z3810⟩,⟨(R Z400 u80 80),Z1453,Z2664,Z3946⟩,⟨Z631,(R u34 Z1800 34),Z2968,Z4077⟩,⟨(R Z940 u20 20),Z2043,Z3540,(R Z940 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1277,Z2330,Z3854⟩,⟨(R u65 Z446 65),(R Z1525 u62 62),(R (R Z2722 u55 55) u61 61),(R Z3969 u79 79)⟩,⟨(R Z667 u79 79),Z1855,(R (R Z3119 u123 123) u128 128),Z4121⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2093,Z3596,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),(R u16 Z2454 16),Z3895⟩,⟨Z529,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u126 Z2781 126),Z4023⟩,⟨Z735,(R u34 Z1906 34),(R u63 Z3274 63),Z4153⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2157 98),Z3680,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z315,Z1404,Z2597,Z3924⟩,⟨Z599,Z1754,(R (R Z2910 u119 119) u128 128),Z4055⟩,⟨(R u16 Z792 16),(R (R Z1982 u47 47) u55 55),Z3427,(R u16 Z792 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u111 Z2209 111),Z3758,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u84 Z1225 84),Z2276,Z3823⟩,⟨(R Z404 u80 80),(R (R Z1470 u31 31) u61 61),Z2679,(R Z3952 u112 112)⟩,⟨Z637,(R u98 Z1826 98),(R u126 Z2992 126),Z4103⟩,⟨(R u84 Z951 84),Z2056,Z3550,(R u84 Z951 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1285 u81 81) u90 90),(R u126 Z2363 126),Z3862⟩,⟨Z486,(R u126 Z1536 126),Z2733,(R Z3973 u79 79)⟩,⟨Z703,Z1868,(R u126 Z3221 126),Z4127⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2109,Z3619,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z239 65),Z1370,Z2511,Z3901⟩,⟨Z534,(R u34 (R u1 Z1663 1) 34),(R (R Z2802 u86 86) u114 114),Z4035⟩,⟨(R u16 Z780 16),(R u34 Z1922 34),Z3321,Z4160⟩,⟨(R u18 Z1081 18),Z2166,Z3688,(R u18 Z1081 18)⟩⟩,⟨⟨Z320,(R Z1420 u20 20),(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨(R Z613 u80 80),Z1769,(R (R Z2933 u59 59) u61 61),Z4061⟩,⟨(R u16 Z796 16),(R u111 Z1999 111),Z3465,(R u16 Z796 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2224,Z3771,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1232 u86 86),(R (R Z2299 u47 47) u61 61),Z3830⟩,⟨(R u1 Z421 1),Z1490,Z2690,Z3958⟩,⟨Z650,(R u98 Z1836 98),Z3071,Z4110⟩,⟨Z961,Z2067,Z3577,Z961⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R u126 Z2375 126),Z3875⟩,⟨Z512,(R u16 Z1618 16),(R (R Z2748 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨(R Z719 u80 80),Z1886,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4135 u112 112)⟩,⟨Z1027,(R u34 Z2122 34),Z3639,Z1027⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3907⟩,⟨Z547,(R u34 Z1720 34),(R Z2880 u55 55),(R Z4041 u112 112)⟩,⟨(R u16 Z784 16),(R u98 Z1938 98),Z3328,(R u16 Z784 16)⟩,⟨(R u18 Z1094 18),(R (R Z2191 u47 47) u59 59),Z3716,(R u18 Z1094 18)⟩⟩,⟨⟨Z332,Z1430,(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨(R Z617 u80 80),Z1781,Z2947,Z4068⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,Z3491,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1185,Z2235,Z3789,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1248,(R u111 Z2313 111),Z3841⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R Z2694 u114 114),(R Z3964 u79 79)⟩,⟨Z654,(R u98 Z1840 98),(R Z3096 u59 59),Z4116⟩,⟨(R u84 (R u82 Z998 82) 84),Z2080,Z3591,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1343,(R u127 (R u111 Z2425 111) 127),Z3883⟩,⟨Z522,(R u16 Z1625 16),Z2753,(R Z3999 u112 112)⟩,⟨(R Z723 u80 80),Z1898,(R u63 Z3270 63),(R Z4139 u112 112)⟩,⟨Z1063,(R u98 Z2148 98),Z3649,Z1063⟩⟩,⟨⟨Z308,Z1397,(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨(R Z559 u79 79),(R u98 Z1739 98),Z2901,Z4048⟩,⟨(R u16 Z788 16),(R u98 Z1950 98),Z3339,(R u16 Z788 16)⟩,⟨Z1141,(R u111 Z2197 111),Z3735,Z1141⟩⟩,⟨⟨(R Z347 u79 79),(R u84 Z1440 84),(R (R Z2646 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨Z624,(R Z1794 u97 97),(R (R Z2960 u123 123) u125 125),Z4073⟩,⟨Z934,Z2025,Z3500,Z934⟩,⟨Z1192,Z2253,Z3800,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,Z2269,Z3813⟩,⟨(R Z401 u80 80),Z1455,(R Z2671 u20 20),Z3949⟩,⟨Z632,(R u34 Z1802 34),Z2969,Z4081⟩,⟨(R u84 Z948 84),Z2044,Z3542,(R u84 Z948 84)⟩⟩,⟨⟨Z139,Z1280,Z2331,Z3858⟩,⟨(R u65 Z447 65),(R Z1526 u62 62),(R (R Z2724 u55 55) u61 61),(R Z3970 u79 79)⟩,⟨(R Z668 u79 79),Z1860,(R (R Z3120 u123 123) u128 128),Z4122⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2096,Z3602,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),(R Z2456 u47 47),Z3896⟩,⟨Z530,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2782,(R Z4025 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1910 34),Z3317,Z4154⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2158 98),Z3683,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z316,Z1407,Z2598,Z3925⟩,⟨Z600,Z1763,(R Z2911 u128 128),(R Z4056 u112 112)⟩,⟨(R u16 Z793 16),(R (R Z1983 u47 47) u55 55),Z3428,(R u16 Z793 16)⟩,⟨(R Z1176 u95 95),(R u111 Z2214 111),Z3762,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 Z1226 84),Z2283,Z3826⟩,⟨(R Z405 u80 80),(R (R Z1471 u31 31) u61 61),(R u84 Z2680 84),Z3955⟩,⟨Z638,(R u98 Z1827 98),(R u126 Z2997 126),Z4104⟩,⟨(R u84 Z952 84),(R Z2059 u112 112),Z3572,(R u84 Z952 84)⟩⟩,⟨⟨Z185,(R (R Z1286 u81 81) u90 90),Z2364,Z3864⟩,⟨Z498,(R u126 Z1542 126),Z2736,(R Z3975 u79 79)⟩,⟨Z705,Z1872,(R u126 Z3223 126),Z4129⟩,⟨(R u84 Z1021 84),(R Z2112 u97 97),Z3620,(R u84 Z1021 84)⟩⟩,⟨⟨Z275,Z1381,Z2512,Z3902⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),Z2859,Z4038⟩,⟨(R u16 Z781 16),(R u98 Z1932 98),Z3323,Z4163⟩,⟨(R u18 Z1083 18),Z2170,Z3697,(R u18 Z1083 18)⟩⟩,⟨⟨Z322,(R u84 Z1425 84),(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨(R Z614 u80 80),Z1770,(R (R Z2934 u59 59) u61 61),Z4063⟩,⟨(R u16 Z797 16),(R Z2007 u119 119),Z3467,(R u16 Z797 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2228,Z3773,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R (R Z2300 u47 47) u61 61),Z3835⟩,⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),(R u84 Z2691 84),Z3959⟩,⟨Z651,(R u98 Z1837 98),(R Z3092 u59 59),Z4112⟩,⟨Z962,Z2070,Z3579,Z962⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R Z2377 u112 112),Z3880⟩,⟨Z515,(R u16 Z1620 16),(R (R Z2750 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨(R Z720 u80 80),Z1887,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4136 u112 112)⟩,⟨Z1037,(R u34 Z2125 34),Z3641,Z1037⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1393 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3909 u112 112)⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R Z2881 u55 55),Z4044⟩,⟨(R u16 Z785 16),(R u98 Z1942 98),Z3333,(R u16 Z785 16)⟩,⟨Z1129,(R (R Z2193 u47 47) u59 59),Z3719,Z1129⟩⟩,⟨⟨Z333,(R u84 Z1437 84),(R (R Z2642 u119 119) u123 123),Z3936⟩,⟨Z618,Z1782,Z2948,Z4069⟩,⟨(R u18 (R u1 Z840 1) 18),Z2017,Z3493,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1186,Z2240,Z3791,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1251,(R u111 Z2317 111),Z3847⟩,⟨(R u65 Z440 65),Z1500,Z2700,(R Z3965 u79 79)⟩,⟨Z663,Z1850,Z3112,Z4118⟩,⟨(R u84 (R u82 Z999 82) 84),Z2083,Z3593,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1349,(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3884⟩,⟨Z524,(R Z1628 u31 31),Z2757,Z4005⟩,⟨(R u16 Z725 16),(R Z1900 u97 97),(R u63 Z3271 63),Z4145⟩,⟨Z1064,(R u98 Z2151 98),Z3651,Z1064⟩⟩,⟨⟨Z309,Z1398,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R Z564 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),Z4050⟩,⟨(R u16 Z789 16),Z1958,Z3341,(R u16 Z789 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u111 Z2201 111),Z3739,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z348 u79 79),(R Z1443 u90 90),Z2647,Z3943⟩,⟨Z626,(R Z1795 u97 97),(R (R Z2961 u123 123) u125 125),Z4074⟩,⟨Z935,Z2028,Z3536,Z935⟩,⟨(R Z1208 u20 20),Z2257,Z3803,(R Z1208 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1217,(R Z2270 u112 112),Z3816⟩,⟨Z402,Z1464,(R Z2673 u20 20),Z3950⟩,⟨Z633,(R u34 Z1811 34),(R Z2990 u62 62),(R Z4085 u112 112)⟩,⟨(R u84 Z949 84),Z2047,Z3543,(R u84 Z949 84)⟩⟩,⟨⟨Z172,(R (R Z1282 u81 81) u90 90),Z2333,Z3860⟩,⟨(R u65 Z449 65),Z1529,(R (R Z2726 u55 55) u61 61),(R Z3971 u79 79)⟩,⟨(R Z670 u79 79),Z1866,(R (R Z3122 u123 123) u128 128),(R Z4124 u112 112)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2100,Z3613,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),Z2488,(R Z3897 u79 79)⟩,⟨Z531,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u126 Z2787 126),Z4032⟩,⟨(R u16 Z778 16),(R u34 Z1911 34),Z3318,Z4156⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2160 98),Z3684,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z317,Z1413,(R (R Z2615 u55 55) u59 59),Z3926⟩,⟨Z606,Z1764,Z2912,Z4059⟩,⟨(R u16 Z794 16),(R (R Z1984 u47 47) u55 55),Z3445,(R u16 Z794 16)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2220 u123 123),Z3763,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1227 84),Z2294,Z3828⟩,⟨Z406,(R (R Z1473 u31 31) u61 61),Z2681,Z3956⟩,⟨Z639,(R u98 Z1828 98),(R u126 Z3003 126),(R Z4105 u112 112)⟩,⟨(R u84 Z953 84),Z2064,Z3574,(R u84 Z953 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u18 Z1293 18),(R u126 Z2365 126),Z3866⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1547 u86 86) u90 90),Z2745,(R Z3976 u79 79)⟩,⟨Z717,Z1875,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4131⟩,⟨Z1023,(R Z2114 u97 97),Z3632,Z1023⟩⟩,⟨⟨Z277,(R (R Z1389 u95 95) u123 123),Z2513,Z3903⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),Z2870,Z4039⟩,⟨(R u16 Z782 16),(R u98 Z1936 98),Z3325,(R u16 Z782 16)⟩,⟨(R u18 Z1087 18),Z2174,Z3704,(R u18 Z1087 18)⟩⟩,⟨⟨Z329,(R u84 Z1428 84),Z2624,(R Z3931 u112 112)⟩,⟨Z615,Z1778,(R (R Z2935 u59 59) u61 61),Z4065⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3488,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2229,Z3774,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,(R (R Z2302 u47 47) u61 61),Z3837⟩,⟨(R u1 Z424 1),(R (R Z1496 u95 95) u125 125),(R u84 Z2692 84),(R Z3961 u79 79)⟩,⟨Z652,(R u98 Z1838 98),(R Z3093 u59 59),Z4114⟩,⟨Z963,Z2076,Z3582,Z963⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R u127 (R u111 Z2420 111) 127),Z3881⟩,⟨Z518,(R u16 Z1622 16),(R Z2751 u125 125),Z3987⟩,⟨(R Z721 u80 80),Z1892,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4137 u112 112)⟩,⟨Z1038,(R u34 Z2131 34),Z3642,Z1038⟩⟩,⟨⟨Z300,Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3912⟩,⟨Z554,(R u98 Z1735 98),(R Z2883 u55 55),Z4045⟩,⟨(R u16 Z786 16),(R u98 Z1943 98),Z3335,(R u16 Z786 16)⟩,⟨Z1130,(R (R Z2195 u47 47) u59 59),Z3721,Z1130⟩⟩,⟨⟨Z336,(R u84 Z1438 84),(R Z2643 u119 119),Z3937⟩,⟨Z621,Z1791,Z2958,(R Z4070 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2019,Z3495,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1190,Z2242,Z3792,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1273,(R Z2327 u125 125),Z3848⟩,⟨(R u65 Z441 65),Z1501,Z2719,(R Z3966 u79 79)⟩,⟨Z664,Z1852,Z3113,Z4119⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2086,Z3594,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),Z1355,Z2446,Z3885⟩,⟨Z525,(R (R Z1653 u80 80) u95 95),(R Z2778 u62 62),Z4009⟩,⟨(R u16 Z726 16),(R Z1901 u97 97),(R u63 Z3272 63),Z4147⟩,⟨Z1065,(R u98 Z2152 98),Z3661,Z1065⟩⟩,⟨⟨Z310,Z1400,(R u34 (R u18 Z2561 18) 34),(R Z3919 u79 79)⟩,⟨Z565,Z1746,(R (R Z2907 u119 119) u128 128),Z4053⟩,⟨(R u16 Z790 16),Z1959,Z3384,(R u16 Z790 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u111 Z2203 111),Z3741,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z350 u79 79),Z1447,Z2652,Z3944⟩,⟨Z628,(R Z1796 u97 97),(R (R Z2964 u123 123) u125 125),Z4075⟩,⟨Z936,Z2040,Z3538,Z936⟩,⟨(R u84 Z1213 84),Z2258,Z3806,(R u84 Z1213 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
