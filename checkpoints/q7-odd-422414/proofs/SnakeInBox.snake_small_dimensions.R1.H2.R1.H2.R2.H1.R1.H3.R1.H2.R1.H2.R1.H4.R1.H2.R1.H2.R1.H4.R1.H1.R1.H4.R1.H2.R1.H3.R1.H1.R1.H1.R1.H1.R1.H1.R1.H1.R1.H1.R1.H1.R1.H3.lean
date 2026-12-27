import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1389246 : Store4 := (node (node (node (node (node (lf 155655) (lf 35738222026781) (lf 139104664576213) (lf 155655)) (node (lf 46731190542357) (lf 129207314768011) (lf 3391773) (lf 46731190542357)) (node (lf 160532187676712) (lf 123709622493337) (lf 131951865233436) (lf 160532187676712)) (node (lf 63225878470707) (lf 1044962122311188646) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 22541666230281) (lf 139101174472861) (lf 2039929) (lf 22541666230281)) (node (lf 6107144219) (lf 1504246261309063238) (lf 3359035) (lf 6107144219)) (node (lf 12416524455) (lf 999920078253867162) (lf 1687630) (lf 12416524455)) (node (lf 16443154611) (lf 1117020816129196200) (lf 16443154611) (lf 16443154611))) (node (node (lf 918828892453707914) (lf 178126521466952) (lf 139104664395965) (lf 918828892453707914)) (node (lf 85837127663781805736280076) (lf 123709085573325) (lf 3391835) (lf 85837127663781805736280076)) (node (lf 1053944578930204810) (lf 139103053717661) (lf 138553095848026) (lf 1053944578930204810)) (node (lf 1107986675685277846) (lf 139104396091565) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 114909770817679) (lf 13490512009) (lf 925793) (lf 114909770817679)) (node (lf 6509830169) (lf 63228026183699) (lf 3383707) (lf 6509830169)) (node (lf 12953460909) (lf 1013431976714764496) (lf 12953460909) (lf 12953460909)) (node (lf 136902151184553) (lf 1990771) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1204363) (lf 106115557187765) (lf 136905641074869) (lf 1204363)) (node (lf 1237015) (lf 5167996941) (lf 3440927) (lf 1237015)) (node (lf 12081004712) (lf 136904298930329) (lf 1523770) (lf 12081004712)) (node (lf 133603213615283) (lf 66527500755017) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 110512261243017) (lf 9298023808194401697964) (lf 136905775456441) (lf 110512261243017)) (node (lf 102814874558611) (lf 114912858300615) (lf 3350935) (lf 102814874558611)) (node (lf 15637881001) (lf 51133398294557) (lf 138552290541646) (lf 15637881001)) (node (lf 16443220149) (lf 1630362445917274154) (lf 16443220149) (lf 16443220149))) (node (node (lf 113809185431691) (lf 14228750536) (lf 139104597278908) (lf 113809185431691)) (node (lf 1288047087359016974) (lf 132506252353743) (lf 3318163) (lf 1288047087359016974)) (node (lf 12685025453) (lf 15101321435) (lf 133055940280416) (lf 12685025453)) (node (lf 66524816023607) (lf 1135037413930401964) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1204243) (lf 14564270217) (lf 3187075) (lf 1204243)) (node (lf 88521223381137) (lf 119860996235410) (lf 123154966773776) (lf 88521223381137)) (node (lf 12953460881) (lf 1013430876934635680) (lf 12953460881) (lf 12953460881)) (node (lf 9150418326558640242840) (lf 135806129692851) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 4764852231) (lf 103916399665309) (lf 1135041812513849524) (lf 4764852231)) (node (lf 1253401) (lf 14832738507) (lf 3178789) (lf 1253401)) (node (lf 12282306727) (lf 1117012018828214424) (lf 119859653066816) (lf 12282306727)) (node (lf 1089973376620331187) (lf 132506789404841) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 11476787339) (lf 106115557171377) (lf 136905641107641) (lf 11476787339)) (node (lf 120409073868939) (lf 122609439662223) (lf 3178821) (lf 120409073868939)) (node (lf 58827831877675) (lf 123709890977997) (lf 1917034) (lf 58827831877675)) (node (lf 1396146124410372118) (lf 129758144315562) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13892706443) (lf 113812943986823) (lf 2015454) (lf 13892706443)) (node (lf 157231907782670) (lf 132505178579089) (lf 3539307) (lf 157231907782670)) (node (lf 11879669927) (lf 123710025212113) (lf 131957099724906) (lf 11879669927)) (node (lf 106115288719529) (lf 132507057856689) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 10403111059) (lf 58829979623499) (lf 3350935) (lf 10403111059)) (node (lf 123708011454621) (lf 14832804051) (lf 85772107743256) (lf 123708011454621)) (node (lf 132504104607917) (lf 16242229475) (lf 132504104607917) (lf 132504104607917)) (node (lf 1414163272302936090) (lf 1108019665061036210) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 11208351879) (lf 106115557138589) (lf 16577880295) (lf 11208351879)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3359031) (lf 7969822190145161576584)) (node (lf 127005875314855) (lf 121510733439179) (lf 131954281152576) (lf 127005875314855)) (node (lf 1482805) (lf 136905372803241) (lf 1482805) (lf 1482805))) (node (node (lf 15944059559947) (lf 106115490054320) (lf 1121531562716496056) (lf 15944059559947)) (node (lf 981886983818403978) (lf 999912930287337614) (lf 3342663) (lf 981886983818403978)) (node (lf 129205167038635) (lf 139103053766861) (lf 2064508) (lf 129205167038635)) (node (lf 101717107859607) (lf 132507057873101) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 26939175854093) (lf 4899528713) (lf 1024065) (lf 26939175854093)) (node (lf 4362346525) (lf 8265082710607389065360) (lf 3252619) (lf 4362346525)) (node (lf 11812552846) (lf 123710025113761) (lf 136355683172466) (lf 11812552846)) (node (lf 106115288703129) (lf 132506990739632) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 14161436819) (lf 129206509478091) (lf 3178765) (lf 14161436819)) (node (lf 123708011454609) (lf 16443482325) (lf 105563585773596) (lf 123708011454609)) (node (lf 132504104607889) (lf 1612345848116297766) (lf 132504104607889) (lf 132504104607889)) (node (lf 103366643826842) (lf 2007157) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 141838208024582) (lf 33539064504349) (lf 139104664576181) (lf 141838208024582)) (node (lf 10182981059645284720658) (lf 981897982156300426) (lf 3522845) (lf 10182981059645284720658)) (node (lf 1417385) (lf 136903762026649) (lf 138548935098396) (lf 1417385)) (node (lf 11289920813158069854226) (lf 1108013067185733798) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 84122371432583) (lf 139100905971869) (lf 136905775554793) (lf 84122371432583)) (node (lf 50029725442067) (lf 1504246261309063182) (lf 3391803) (lf 50029725442067)) (node (lf 15637749927) (lf 999920078253801626) (lf 123159127523406) (lf 15637749927)) (node (lf 12685090997) (lf 58830516477995) (lf 12685090997) (lf 12685090997))) (node (node (lf 1171471) (lf 1679561) (lf 139104127525053) (lf 1171471)) (node (lf 103914654638235) (lf 132505178595533) (lf 3473755) (lf 103914654638235)) (node (lf 11879686315) (lf 139103053652125) (lf 126458870415456) (lf 11879686315)) (node (lf 1107986675685179542) (lf 132507057627309) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 7674638247921714299016) (lf 14564335817) (lf 925761) (lf 7674638247921714299016)) (node (lf 4362346513) (lf 1522279351851835410) (lf 85771570872336) (lf 4362346513)) (node (lf 16174686381) (lf 1013431976714764448) (lf 16174686381) (lf 16174686381)) (node (lf 136902151184537) (lf 1666395641519685682) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 9799024774) (lf 106115557187757) (lf 139104664330421) (lf 9799024774)) (node (lf 3691192343) (lf 5436448781) (lf 3473695) (lf 3691192343)) (node (lf 1368103) (lf 136903761928345) (lf 136351925076026) (lf 1368103)) (node (lf 133603213631667) (lf 66527500754985) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 900812294652502150) (lf 9298010295745849426076) (lf 136905775325369) (lf 900812294652502150)) (node (lf 120407060603027) (lf 114912858300559) (lf 3375425) (lf 120407060603027)) (node (lf 15637749897) (lf 51133398229021) (lf 1785946) (lf 15637749897)) (node (lf 1499191) (lf 130307900137643) (lf 1499191) (lf 1499191))) (node (node (lf 9731956871) (lf 1630279) (lf 139104060407996) (lf 9731956871)) (node (lf 157232310468630) (lf 123709085573265) (lf 3424615) (lf 157232310468630)) (node (lf 15906250925) (lf 15101321423) (lf 136354475212896) (lf 15906250925)) (node (lf 66524279136281) (lf 1135039063399170220) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1543675923) (lf 15638012041) (lf 3227907) (lf 1543675923)) (node (lf 106113677893785) (lf 133055135768722) (lf 131951059927056) (lf 106113677893785)) (node (lf 16174817457) (lf 63229100089443) (lf 16174817457) (lf 16174817457)) (node (lf 1531963) (lf 134706483716275) (lf 1531963) (lf 1531963)))) (node (node (node (lf 11208302727) (lf 139100906021045) (lf 16712130803) (lf 11208302727)) (node (lf 119307817394327) (lf 15906480331) (lf 3309861) (lf 119307817394327)) (node (lf 11342766215) (lf 1558296054712647706) (lf 123158187999296) (lf 11342766215)) (node (lf 1089971177462849682) (lf 136904835915977) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624270987) (lf 106115557171361) (lf 1121531563521933528) (lf 13624270987)) (node (lf 837755303000948874) (lf 999913480378728646) (lf 3260741) (lf 837755303000948874)) (node (lf 58827831861259) (lf 139103322218715) (lf 1966192) (lf 58827831861259)) (node (lf 101717107957927) (lf 129207784521898) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13892706439) (lf 113263121064070) (lf 1024121) (lf 13892706439)) (node (lf 1318945) (lf 132506252353737) (lf 3285391) (lf 1318945)) (node (lf 11879669903) (lf 123710025212065) (lf 138554169589866) (lf 11879669903)) (node (lf 106115288719513) (lf 132507057660081) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 12013723795) (lf 58829979639883) (lf 3449251) (lf 12013723795)) (node (lf 106113677861009) (lf 16443416787) (lf 105563317338136) (lf 106113677861009)) (node (lf 106114751733905) (lf 16242262243) (lf 106114751733905) (lf 106114751733905)) (node (lf 103916399648939) (lf 1108019665060905138) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 13355835527) (lf 139101174472885) (lf 16577880247) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 3408183) (lf 7969822190145161560200)) (node (lf 15503646887) (lf 121510733439131) (lf 133053792796736) (lf 15503646887)) (node (lf 3557187605) (lf 132506789159081) (lf 3557187605) (lf 3557187605))) (node (node (lf 24740957921293) (lf 106115490054304) (lf 1121530463204868280) (lf 24740957921293)) (node (lf 1286173) (lf 1712209) (lf 3457359) (lf 1286173)) (node (lf 12550758539) (lf 139103322218709) (lf 123159932829786) (lf 12550758539)) (node (lf 135802102669479) (lf 132507057873069) (lf 135802102669479) (lf 135802102669479))) (node (node (lf 82209907429036952849072140) (lf 14027399367) (lf 991345) (lf 82209907429036952849072140)) (node (lf 6509830173) (lf 8855378520966094717072) (lf 3449251) (lf 6509830173)) (node (lf 11812520078) (lf 123709890961569) (lf 138555109113976) (lf 11812520078)) (node (lf 136902151184565) (lf 132506990543024) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 7748434236364146507923) (lf 129207314800843) (lf 3244303) (lf 7748434236364146507923)) (node (lf 864779649611399312) (lf 14832803989) (lf 1277980) (lf 864779649611399312)) (node (lf 8855301943827363070096) (lf 128108608643239) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103366643761306) (lf 139104933028083) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1138823) (lf 33539064438813) (lf 139104933028053) (lf 1138823)) (node (lf 86321931657363) (lf 1053955576194228362) (lf 3359007) (lf 86321931657363)) (node (lf 1482921) (lf 136904298930377) (lf 1490998) (lf 1482921)) (node (lf 102816619602099) (lf 1108012517094375590) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 92918464454791) (lf 139100905906333) (lf 136905775554777) (lf 92918464454791)) (node (lf 50031738724379) (lf 1504246261309030414) (lf 3506491) (lf 50031738724379)) (node (lf 12416589993) (lf 1810525) (lf 131955220676686) (lf 12416589993)) (node (lf 16443187381) (lf 1630362445917470794) (lf 16443187381) (lf 16443187381))) (node (node (lf 5301739535) (lf 1745097) (lf 139104597410012) (lf 5301739535)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 3490139) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 8265136760400524181660) (lf 128657893703776) (lf 12684992683)) (node (lf 1515577) (lf 139104127393965) (lf 1515577) (lf 1515577))) (node (node (lf 7674638256168252850312) (lf 15638077641) (lf 794689) (lf 7674638256168252850312)) (node (lf 6509830161) (lf 133605361361107) (lf 105562780467216) (lf 6509830161)) (node (lf 12953460905) (lf 1013431976714698912) (lf 12953460905) (lf 12953460905)) (node (lf 136901614182553) (lf 135806129692899) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 4764803079) (lf 106115557187741) (lf 1135043461982863540) (lf 4764803079)) (node (lf 83573018345606) (lf 7315496973) (lf 3490079) (lf 83573018345606)) (node (lf 56628540153895) (lf 1117015867454554312) (lf 138550948364346) (lf 56628540153895)) (node (lf 133603213598867) (lf 136905372803303) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624254603) (lf 1581121) (lf 136905641238745) (lf 13624254603)) (node (lf 102814874558603) (lf 114912858267791) (lf 3522881) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 68725718605853) (lf 1835104) (lf 8560118009301034123400)) (node (lf 1396146674501828630) (lf 129758144512202) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 113809185431687) (lf 1468229558448218118) (lf 1139544861982818492) (lf 113809185431687)) (node (lf 157232310468622) (lf 132505178595473) (lf 3391851) (lf 157232310468622)) (node (lf 15906349229) (lf 14967070927) (lf 138553498501216) (lf 15906349229)) (node (lf 106115288719541) (lf 1974385) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 12013707411) (lf 1663051) (lf 3293443) (lf 12013707411)) (node (lf 123705863938201) (lf 5704933397) (lf 136349106503696) (lf 123705863938201)) (node (lf 16174686353) (lf 133606435250403) (lf 16174686353) (lf 16174686353)) (node (lf 1414163272303001642) (lf 134706483585203) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 13355786375) (lf 139100906021037) (lf 16712130791) (lf 13355786375)) (node (lf 6789122479188201341064) (lf 13758980237) (lf 3326245) (lf 6789122479188201341064)) (node (lf 15503532199) (lf 1558296054712582170) (lf 126456722931776) (lf 15503532199)) (node (lf 1089973376486105234) (lf 136904835915945) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 13624369291) (lf 106115557105825) (lf 1121531563521933496) (lf 13624369291)) (node (lf 981870491076804746) (lf 999913480378728590) (lf 3293509) (lf 981870491076804746)) (node (lf 12550774955) (lf 123709890977949) (lf 1982578) (lf 12550774955)) (node (lf 101717107957911) (lf 1941613) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 927820697673220230) (lf 126457260597382) (lf 1024113) (lf 927820697673220230)) (node (lf 2214830105) (lf 132505178546321) (lf 3482023) (lf 2214830105)) (node (lf 11812552870) (lf 123710025179345) (lf 136355548954736) (lf 11812552870)) (node (lf 136902151184567) (lf 132506789224625) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 12013756563) (lf 50033081278475) (lf 3514795) (lf 12013756563)) (node (lf 123705863905425) (lf 14832836821) (lf 1245208) (lf 123705863905425)) (node (lf 132504104607913) (lf 1892455) (lf 132504104607913) (lf 132504104607913)) (node (lf 103916399583387) (lf 1099011914909499570) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 11208417415) (lf 106115557073053) (lf 16577781943) (lf 11208417415)) (node (lf 1269787) (lf 15906480269) (lf 3424567) (lf 1269787)) (node (lf 1035927981128999046) (lf 122610245066907) (lf 136352327729216) (lf 1035927981128999046)) (node (lf 12416622771) (lf 136904835670185) (lf 12416622771) (lf 12416622771))) (node (node (lf 9887797121270329483274) (lf 106115489988768) (lf 139104664527069) (lf 9887797121270329483274)) (node (lf 85837127537679366701088780) (lf 44535523123217) (lf 3162451) (lf 85837127537679366701088780)) (node (lf 15772115115) (lf 139103322218701) (lf 131956025983066) (lf 15772115115)) (node (lf 828762948696850582) (lf 139104127639725) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 82209907429036952849072136) (lf 14564270279) (lf 991329) (lf 82209907429036952849072136)) (node (lf 2214797329) (lf 1728595) (lf 3187075) (lf 2214797329)) (node (lf 11409866894) (lf 123709890896033) (lf 11409866894) (lf 11409866894)) (node (lf 136901614280857) (lf 132506722107568) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1220629) (lf 120410416439435) (lf 3457297) (lf 1220629)) (node (lf 1008894837687255184) (lf 9003002018649834406036) (lf 119857237147676) (lf 1008894837687255184)) (node (lf 1466419) (lf 1108013067185963206) (lf 1466419) (lf 1466419)) (node (lf 102816283967642) (lf 136905641320661) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 139104933028021) (lf 1204359)) (node (lf 99516071190675) (lf 1053962173263995018) (lf 3408159) (lf 99516071190675)) (node (lf 1482925) (lf 123709622395033) (lf 105565599039546) (lf 1482925)) (node (lf 102816485367955) (lf 1908841) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 92919001391241) (lf 7084401006900703232156) (lf 136905775456473) (lf 92919001391241)) (node (lf 6107389979) (lf 1504245711217672206) (lf 3522875) (lf 6107389979)) (node (lf 15637815465) (lf 53332555816989) (lf 136353267253326) (lf 15637815465)) (node (lf 12685058197) (lf 1630362445917470762) (lf 12685058197) (lf 12685058197))) (node (node (lf 9961593089371192508422) (lf 1745101) (lf 139104597409980) (lf 9961593089371192508422)) (node (lf 8117414155484147122316) (lf 132505178595529) (lf 3539291) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 9298154428528259072156) (lf 131956428636256) (lf 15906218155)) (node (lf 35737953558553) (lf 1080994218401956012) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674638256168252833928) (lf 15638143177) (lf 3162371) (lf 7674638256168252833928)) (node (lf 6510092321) (lf 120410819158163) (lf 1179664) (lf 6510092321)) (node (lf 16174686377) (lf 1013431976446263456) (lf 16174686377) (lf 16174686377)) (node (lf 7084382990303170461848) (lf 135806129692883) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 1543626759) (lf 139101174472891) (lf 1117027414004367540) (lf 1543626759)) (node (lf 100065692762246) (lf 14027432139) (lf 3522847) (lf 100065692762246)) (node (lf 56628540137479) (lf 1008925627771322520) (lf 1572928) (lf 56628540137479)) (node (lf 837769598330101906) (lf 132506789404873) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10403045515) (lf 11806208974138999439392) (lf 136905641238713) (lf 10403045515)) (node (lf 120409073868947) (lf 122609573945487) (lf 3547567) (lf 120409073868947)) (node (lf 1400875) (lf 123709890978005) (lf 1884262) (lf 1400875)) (node (lf 1396146674501730326) (lf 129758144512170) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 13892722831) (lf 127007486189767) (lf 2023647) (lf 13892722831)) (node (lf 157232310435854) (lf 132506252353741) (lf 3457387) (lf 157232310435854)) (node (lf 15906218125) (lf 123710025212121) (lf 138553901154406) (lf 15906218125)) (node (lf 136901614297269) (lf 132507057856721) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 14161191059) (lf 50033081294923) (lf 3326211) (lf 14161191059)) (node (lf 123705863938193) (lf 14564368595) (lf 138548129792016) (lf 123705863938193)) (node (lf 106114751766673) (lf 15705358563) (lf 106114751766673) (lf 106114751766673)) (node (lf 1414163272303001626) (lf 1108019665061036242) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 10134610055) (lf 139100906021021) (lf 16712130743) (lf 10134610055)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 3309875) (lf 7969822186296669536392)) (node (lf 100616656707719) (lf 1558295504352788506) (lf 128655746220096) (lf 100616656707719)) (node (lf 1089973376620322962) (lf 136905372803273) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 13624500363) (lf 106115288670369) (lf 1121531563521802424) (lf 13624500363)) (node (lf 981886983818403986) (lf 999913480378695822) (lf 3162439) (lf 981886983818403986)) (node (lf 15772000427) (lf 139103053766869) (lf 2031736) (lf 15772000427)) (node (lf 135802102669491) (lf 139104396091627) (lf 135802102669491) (lf 135802102669491))) (node (node (lf 1187857) (lf 1646665) (lf 1024097) (lf 1187857)) (node (lf 2214830097) (lf 132506252353681) (lf 3391859) (lf 2214830097)) (node (lf 96768433111182) (lf 123710025179297) (lf 138554572243056) (lf 96768433111182)) (node (lf 136901614297257) (lf 132506990739664) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 14161240211) (lf 120410416455883) (lf 3547567) (lf 14161240211)) (node (lf 123708011454617) (lf 16443449557) (lf 123155503644696) (lf 123708011454617)) (node (lf 132503030800529) (lf 1612345848116297798) (lf 132503030800529) (lf 132503030800529)) (node (lf 103366643826858) (lf 1108019114164240562) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13356032135) (lf 139101174472877) (lf 1117028513516142774) (lf 13356032135)) (node (lf 3959660571) (lf 1695823) (lf 3506487) (lf 3959660571)) (node (lf 11879653543) (lf 999920078253867210) (lf 138551351017536) (lf 11879653543)) (node (lf 12685058227) (lf 1080992019110232232) (lf 12685058227) (lf 12685058227))) (node (node (lf 918828891648401546) (lf 106115221553312) (lf 139104664527037) (lf 918828891648401546)) (node (lf 85837127663781805736280084) (lf 62127843434513) (lf 3293523) (lf 85837127663781805736280084)) (node (lf 15771984011) (lf 139103322218653) (lf 136354072559706) (lf 15771984011)) (node (lf 1107986675685277862) (lf 139104396091597) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 97317584773263) (lf 15638012103) (lf 991297) (lf 97317584773263)) (node (lf 4362346521) (lf 63228026200147) (lf 3416479) (lf 4362346521)) (node (lf 1450033) (lf 123709622460577) (lf 1450033) (lf 1450033)) (node (lf 106115288604825) (lf 1085497268139327664) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 15944596496403) (lf 129206509461643) (lf 3277077) (lf 15944596496403)) (node (lf 1008911880453062800) (lf 136904298930389) (lf 123155772080156) (lf 1008911880453062800)) (node (lf 32439284424723) (lf 1108013067185963174) (lf 32439284424723) (lf 32439284424723)) (node (lf 1548349) (lf 136905641320629) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad22aec2630491 0x12122afc2b904b6 0x29c065448589c2 0x12b623b84ac8ac3) (w 0x124a250c4e10941 0x90408084b50992 0x158e13d831e896b 0xadc2aec28f0ab9)) (q (w 0x123e23b848e8acb 0x3322b3c18b03ed 0x159415c4569814e 0x39c07184e88acb) (w 0x56401983b089d3 0x15b60ce818e8ad7 0xf5a250c4a10955 0xe341ec456f876e))) (q (q (w 0xd94177855c8ae3 0xd24191832106c6 0x15ce0ec81088abb 0x11fe23f84d30965) (w 0x10ca259c2c906cd 0x135425d44d3872e 0x15de0ba823e8aeb 0x13da2bcc2d306cd)) (q (w 0x127227bc4f308ca 0x11d4252447388e6 0x128e26f84a2893b 0x1274262457b890e) (w 0x131622c854c893b 0x14ee29d84650a21 0x2a605480ad0015 0x20e120847f0105)))) (q (q (q (w 0x8ec11f81490455 0x15f6162824888ff 0xd8c1b3833d0676 0xcf416083648aff) (w 0x15fc18383010492 0xcec124457f8696 0x52c11e4581867a 0x15ca2c1c21f0896)) (q (w 0x71404b457383be 0x2e400480b68b0b 0x2e61608248816f 0x126625584e10931) (w 0x8f2270c4730911 0x72429b458782c2 0x9220e4c50f0a0a 0x11d424645898672))) (q (q (w 0x1236091810888eb 0x4222c5c1650211 0x9022c6c16502c2 0x77c084458f8962) (w 0x164e10f823c8b23 0x11c608084710929 0x10da24ac41b08a1 0xffc246459587f6)) (q (w 0x552246c4370872 0x5ac11c4597827a 0x166e251849a8b33 0x11422cec3fb07e1) (w 0x137c260459f8696 0x92416783608b43 0x10e420283970b02 0x117c29b45a3886e))))) (q (q (q (q (w 0x169e0b585568b4b 0x16a622d84630a39 0x152a2d5c5750915 0x152a2d6c45708a6) (w 0x14722d7c45b08c2 0x152a28ec51308ba 0x147628e846508be 0x152e084858d0b25)) (q (w 0x10e40d481270211 0x8f22c9c149086e 0x16ce10f85b182e2 0x8fc18484170b25) (w 0x164e0e980f70476 0x46c2c6819f037d 0xf6c0a381548b6b 0xe822dbc2c902c6))) (q (q (w 0x16e61ed83d904ca 0x16ee088816502b5 0x16bc2a3845d0aa9 0x8240c281f68b5f) (w 0x98c13383dc8b7b 0x5140a683b08b7f 0xf6414c83c88b83 0x12840f745c387ba)) (q (w 0x171609281088943 0x12442e3c4dd08cd 0x135a248c1010006 0x105429744d789be) (w 0x104c29a45c98a6e 0x14d22e6c5370b97 0xa2e7c5050836 0x952233c46908ce)))) (q (q (q (w 0x6042e6446984b6 0x17460d781b10396 0x6c60f6859b0361 0x7b615c84690569) (w 0x8ae0ba822b0471 0x922234c103020a 0x11dc25345d3858e 0xc401983b288ef)) (q (w 0x17561db83ae894f 0x5622ebc01f02b5 0xedc22245d9827a 0x177620b85048bb7) (w 0x177e20a841306e1 0x178620d841d06e1 0xc7c2c4c3370b11 0x179617b840e8bc7))) (q (q (w 0xc8224cc4990359 0x135426745e7815e 0x112c0d48444899f 0x5140a481588bd3) (w 0x17b608f81588bd7 0x13322f7c18103dd 0xbcc17544cd89be 0x17ce0e882388be3)) (q (w 0xf5a2fac3d3078d 0xbe422545f7871e 0x12c426e84bc8bf3 0x17ee1648360897b) (w 0x132a2fec20f0891 0xcc412444cb89b6 0x136e17a82488663 0xf5c1ed81270741)))))) (q (q (q (q (q (w 0x180618282488bff 0x10cc21c81a50821 0xcbe19783308c07 0x79a198c12503cd) (w 0xb1405c4605833a 0x182616482b28c0f 0x182e11f81a30479 0x90400185c70961)) (q (w 0x171e16982488963 0x183611f81490475 0x13ea307c2f70889 0x147a308c52b014a) (w 0xfba28fc45708ca 0x104c2ca461385f2 0x185613d82b28b2b 0x10da30bc3330891))) (q (q (w 0xfda30cc4330252 0x137c243461b8316 0x9bc13a84b08c3b 0xc7c01a828484df) (w 0x138406742758642 0xfb420744b1835a 0xa6c1e4461f8342 0x188e0ba83d88c43)) (q (w 0xf72304c34b0c11 0x18742604625871a 0x29c18a85610983 0x189e20a84348c3b) (w 0xc0618383010491 0x171a300c2ff0c01 0x28418a45c7859e 0x6a40fb462984e6)))) (q (q (q (w 0x17b40ae462b8342 0xd401782b48bdb 0x32c27081ac8c5b 0x4641c8837e89c3) (w 0x18c620984508c5f 0xaca319c3cf0865 0xb2431ac2b50036 0x18e607b823a8c6f)) (q (w 0x18ee159863504a9 0xdf41bf801f04a5 0x18f61c68432803f 0xe7a31fc3fb0889) (w 0x122c06646418246 0xa9425dc4bb09aa 0x12f412042a5808a 0xeb401b82828483))) (q (q (w 0xd2422844bd875e 0x17ee1a585fa8c87 0xf5a322c41908a1 0x1140664647871a) (w 0x192e0ea84368c93 0x18f230dc41b0c35 0xd2c31b463d882a 0x158e1a685628c6f)) (q (w 0x16d2246c4130919 0x11b400142318462 0x11be237800288db 0x402001c46b0005) (w 0x137c24041018926 0x11f626a847c88d7 0x12da240c4af0905 0x1364001448389ba))))) (q (q (q (q (w 0x124e26484be8007 0x11ba236c4c908d9 0xbcc30f446f8952 0x12be14c85f48953) (w 0x7ba118c41d0461 0xa6c1ed44b78946 0xba403c83f0897f 0x13561df85fe8993)) (q (w 0xe261c4838b0969 0x18ea1c5c4c10199 0x12dc24344b584ee 0x13661788612896f) (w 0x13761f882f307ed 0xa1a153c4bb054d 0x137e15b82b30066 0xf5c1ee814b0791))) (q (q (w 0x11240a683c68b6b 0x184e1fe863c8beb 0xa8a30fc32d0c51 0x12ee02282bf0976) (w 0x184a326c20f0895 0xd44228461385fe 0xa9606b82a48c9f 0xcc0028255056d)) (q (w 0x18ec328c28704ab 0x13860c084e08ca7 0xeb41d981470795 0x195600c800a8797) (w 0x114232bc3b70979 0x82c11e4659883a 0x17d4222465b82e2 0x101422245f5880a)))) (q (q (q (w 0xf2e13d83ca8cbb 0xf6232fc38d003d 0x6a422546618776 0x112c0d4840e8cc7) (w 0x9041714665888a 0x46008824c8483 0xd061a083430491 0x8f21a1c2f50c1d)) (q (w 0x96c1eb417982f2 0x9941ec425b84be 0x44150460f87b6 0xa4c14240118546) (w 0x199e21e83d68543 0xa0605882810645 0x19a61c2825f06fd 0x15ba335c19f0325))) (q (q (w 0x7ea336c26304ce 0x1dc17540ad815a 0x171c1b2466f8646 0x19ce175831e8ce3) (w 0xa4c337c66f063d 0x19961df86648ceb 0x2403b82850645 0xdc2142c27505d6)) (q (w 0xedc2b784bd071e 0x106c0c581be897b 0x19e60ea82388cef 0x92233dc3bf0889) (w 0xe4c1be467d872e 0xdf412e801e8727 0xc2c18182488cff 0x1a060f1823e8607))))))) (q (q (q (q (q (q (w 0x180e12283970c05 0x1a0e20381cf0869 0x1a161de82150895 0x1a1e20382130891) (w 0x7dc0fd80750325 0x1a260d484108327 0xf64345c1250871 0x1122346c3b70732)) (q (w 0x19141b7468f829a 0x32a348c41307de 0xf0422346938116 0x9241df863e8d2b) (w 0xb9617285890d2f 0x8e2264c4c907dd 0x49c1cf46998416 0x1a761dc82488d37))) (q (q (w 0x1a7e159825d0c75 0x922204c409086d 0xef422346a1880a 0xbe417985628d47) (w 0x17d62fa82488ac7 0x162432ec65d0491 0x1a9e01882b48d4b 0x8ea354c20f03ed)) (q (w 0xa4426d46ab83aa 0x1ab612f82b289b7 0x9222e9c2c30ba5 0xedc33686af8686) (w 0x1ace09283dc8d63 0x199235ac3910c45 0x93c1c94665848e 0x1ade12383c68727)))) (q (q (q (w 0x137a24ec49d03e1 0x19b6121825d0cda 0x112235cc407086d 0x101c21d46bb880e) (w 0x1afe045861c8d7b 0xd9c1b283050b01 0x109621284508d83 0x1112361c08b0961)) (q (w 0xe2c30f46c5879e 0x187e11b84388717 0xefc1eb842d0889 0x1b260f084388d8f) (w 0x1042365c3330bf5 0x1b3e21a86cd85ee 0xfa368c41708a1 0x2941894295852a))) (q (q (w 0x1b4e20b8438814b 0x55236ac33b0895 0xbbc1f746d782d6 0xd3430a46d985ee) (w 0x1b6e0b181588c2b 0x10541be869106e5 0x4740ae4691871a 0x1dc18f415d8bda)) (q (w 0x5040aa45ed8646 0xdbc1fa841e8dbb 0xebc14982828dbf 0x77c11f43af8766) (w 0x8640ec823a8dc3 0x1b8e0c681f883b3 0x422372c2190475 0x47210cc21d0432))))) (q (q (q (q (w 0xffc1f846e78246 0x4540aa46e98312 0x7ec03a81f68dd7 0x1bbe0a483da8ddb) (w 0x103a378c0a10199 0xc821f3c3e705e6 0x58c2dc46f38b12 0xa3c16c46f58206)) (q (w 0x1bde039800a851f 0xfdc1f781a1031d 0x1bee08d81c28df3 0x79a37ec1710d31) (w 0x10dc30c81a30466 0x1a2622086888dff 0x1c0600c801b0709 0x1a721e2c3c50895))) (q (q (w 0x67c0ca469d8b7e 0xe401d84908e07 0x28c03f80be8073 0x28e1cb83d680ff) (w 0x124628980e509c9 0x10d2272c4130c85 0x13a42484705824a 0x55401786548923)) (q (w 0x1bb409a802f82b2 0x13a609a81fb026a 0xbe0fd86ed005d 0x195622382f9081d) (w 0x10741c247078896 0x19a633482528e13 0x552385c1a303ed 0x1a12386c1250242)))) (q (q (q (w 0x195610a83bd0caa 0x103a342c2f105d1 0x1a3c22245f98bf2 0x1bd61e086f48d1f) (w 0x1032385c19d0e15 0x171c1ee440d8bf2 0x1c3e1db83d88bf3 0x422388c33b0bf1)) (q (w 0x111a389c1db03c2 0xa6c1e3471587f6 0xebe09e83ae8537 0x4221e3c4190dbd) (w 0x9141a346df8e1a 0x78411f43478486 0x4f420c836e8e2f 0x1dc37683f507e6))) (q (q (w 0xa6c22446e38dc6 0x4f42e1429b888e 0x1a1238dc1550e33 0x740ad46858636) (w 0x1c7e37b871d802e 0x1c8622781c3037e 0xd1236ac6d50b8d 0xd0414b85810b12)) (q (w 0x99c320434585f2 0x502320c435086e 0x40c386815b0062 0x8e2391c1250242) (w 0x198c2ed4725841e 0xd142254663876e 0xd40594345888e 0x101c10984468e4f)))))) (q (q (q (q (q (w 0x1ace1cc86b28e53 0x3ea395c1e10e49 0x10ec22481e5042e 0x1cb616b8363080a) (w 0x1b4a397c5c706c1 0x1014397473183ae 0x1cd60ea86988e67 0x16b42a6845d0ab5)) (q (w 0x147c26285128ab7 0x147e0ea81be898b 0x8fa2d6c1d50da5 0x65239bc16503a2) (w 0xfb60d083ed00f2 0xb6e122824705b5 0x1ce60b0821f0471 0xf6c39dc14d0211))) (q (q (w 0xc601881548e7b 0x70c0df80730329 0x55408d85b88e7f 0x1d060818145029a) (w 0x56a09fc13f0ad5 0xa7401f40318062 0x10d417b869c807f 0x56a2b5c4390b86)) (q (w 0x157a34ec1270246 0x170a3a1c243050e 0x35434947458732 0x78e0f186388d27) (w 0x18e61b781150211 0x7e40fd813b0ded 0x1d1e135809a8def 0x1a22257c14b095d)))) (q (q (q (w 0xb414a468985f2 0x1a0e20b8682852b 0x7621c9c4150725 0x104c2ce41d981d6) (w 0x1d2616380a28b3b 0x19b2325c4170c95 0x41c32a466d84c6 0x1d1608187448cab)) (q (w 0x1ba225ac2430969 0x63437146e98826 0xd361a684b4831b 0x2ca25ac2430979) (w 0x17e2059c005000e 0x86c11c44bd82da 0x1d2e08486e3839a 0x55401881470281))) (q (q (w 0x4240e682388e9b 0x1d46300864a8e9f 0x1d4e30a83470e5d 0xf223aac08d0381) (w 0x4442dc47578486 0x106c38147598236 0x1c00b81c3037a 0x1c0e3ab83a0837b)) (q (w 0x19023abc35708a1 0x7b23adc4170236 0x1d6c0e1475d806e 0x6ec228475f882e) (w 0x1bee20e86fa8377 0x7b21c2c6690709 0xba0f6c00504fe 0xd24191427f827a))))) (q (q (q (q (w 0xb3416480fc8cd3 0x10614e80408ec3 0x4223b1c04f00c5 0xeb23b2c20b0412) (w 0x1cd23b3c3db0556 0x1c40fc473582e2 0x17ce0ba85f280e3 0x1da61e0840d0d29)) (q (w 0x6de0db814703ed 0x1a623b5c1850211 0x54411c469982c2 0xae23b6c2090b7a) (w 0x8e215cc0530bae 0x1dbe0f085d782ca 0x1bb40fd80350169 0x1d5e3ab84368ee3))) (q (q (w 0x9961cf82650d59 0x1ab61a5835f0d3d 0x70215cc44f0571 0x1dce0c58677003a) (w 0x7408b876b0381 0x4e42b38654822f 0xc6c17441398416 0x1c1c35b840e8637)) (q (w 0x5c0e145678536 0x49c0aa40178032 0x1ade2c681548cab 0x159e2b3814b0e0d) (w 0x6fa381c7030b85 0xf723bac41d0236 0xb241ee47778ec2 0x1dee36785ac8ef3)))) (q (q (q (w 0xaac02a477d8732 0x10e2155c3b3094e 0x10541ca86270d9a 0x3dc11f477f83c2) (w 0x784313478183be 0x1e160c081ac8f07 0x189c3c181db0211 0x73c0eb81088f07)) (q (w 0x1e1e10981f883af 0x5523c4c4150b3d 0xb623c5c1750226 0xb661ec83dd077e) (w 0x3342b4809f09f9 0x1e3610f810889fb 0x1e462cc878f8436 0x10d2311c43f0c45))) (q (q (w 0xb623c9c41307f6 0x3f4311843b0616 0x5d42cc87170442 0x10ea16cc7910732) (w 0xb0c1ec843f0606 0x88407e82d907ba 0xe640ba85990e2e 0x188c2cc40fd8f22)) (q (w 0x14c216cc7910732 0x1e440ba83990e1e 0x9cc19386be8c47 0x14b427d852b0bba) (w 0x9d4284852109ea 0xefc221830f05de 0x113c1ec85bf0eee 0x88410784350876)))))))) (q (q (q (q (q (q (q (w 0x3f407980d30e1e 0x1e440ba83990e2e 0x3ce16c86230b32 0xf7421f835f0875) (w 0xe6438b80f307b2 0x3ce2cc879102ea 0x7840ed83c10211 0x83c22340fd81e6)) (q (w 0xc9e38980f285b3 0x1776085812f02a9 0x3cc1ec842f0d29 0x3f4193821f02e2) (w 0x22e04584f481e7 0x1400c814102b1 0xc9e090811d01fb 0x8ea311c08b0a09))) (q (q (w 0xb341ee46bf8436 0x1e4604f86928eef 0x14723cac3950d91 0x1552262c4c5080e) (w 0x8f23cbc46308be 0x1e6e07c879982d2 0x1e760fb81b302a9 0xc520b7c16f0479)) (q (w 0x188c270449d893a 0xbb404144e18a0a 0x2fc0f780a50336 0x1a423584a30b42) (w 0x13f40058091090e 0x13c021805101f6 0x9c4290855f0c6a 0x29c069826d04e6)))) (q (q (q (w 0x1a605d82570a56 0x441d2836b0305 0x3d4145828d0116 0x34c32484e7007a) (w 0x3ec2c2822e8023 0x137c02b805904c2 0x12e40088521008e 0x11bc23c847b092e)) (q (w 0x1ac233800308da 0x7bc007807d0336 0x133c2b480bf0182 0x123c24084770aea) (w 0x131c2618089095a 0x2ec03483150c3a 0x4c429580a701a6 0x95c12185310266))) (q (q (w 0xd6c1a9835d064a 0x16b42824003845a 0x13ec29a80690302 0x914303833f0b3a) (w 0x121c25181ef02fa 0x9b42af80430ad2 0x34c13985210696 0x3e192852b014e)) (q (w 0x16d4008c4550a65 0xbb41c4403d8a72 0x13ec29b80bf0336 0xddc01e833f001e) (w 0xe8c1b083250626 0x132c0f881ef0262 0x122423584a30b42 0x14bc1b78569090e))))) (q (q (q (q (w 0x97c127825d0086 0xd2c26f855f0496 0x9cc13885210c0e 0x14ac05380d304da) (w 0x3e12282430a62 0x42201ec18703f1 0x1c041c240478222 0x16625c824c80af)) (q (w 0x126024827d0569 0x189a034c17b0571 0x27c27d406b871a 0x59c0b1810880fb) (w 0x22e06c84fa8107 0x8f2048c4590a1d 0x4c6078853302d6 0xf8422884530b99))) (q (q (w 0x189430985c68267 0x61e10e81088307 0x182c2f587810211 0x139c07b879b02d2) (w 0x15a432486230086 0x188a0cdc0a70ac2 0x640d7811d0f02 0x5640aa81830216)) (q (w 0x115429b853302d6 0x11cc0f8812f08a6 0x66c24384890946 0x115c296859f0a42) (w 0x4cc22780a70a0a 0x1154098852c8307 0x7fc10384fb08ae 0x60e29581830263)))) (q (q (q (w 0x8f411f821d0b21 0x1572075c0eb03b2 0x27c27d833501e2 0x115c296419b813a) (w 0x60c0998349045b 0xd320c1c5090122 0x166c2e8424b8582 0x56c097810b03e2)) (q (w 0x17740d7424f82b2 0x1224251847303e2 0x7642c64261890e 0xe640d4873a84e3) (w 0xd6421c86ff07b6 0x166411f80f706ae 0x14b429b853302d6 0x4cc22b845308aa))) (q (q (w 0xa362cc80108517 0x60c0e2828b0121 0x60c22781328307 0x60e16486248267) (w 0x8f43058717030d 0x3dc340418781e2 0x5ac2b086230517 0x14b429b853308ea)) (q (w 0x115c2298455094a 0xae629580a703de 0xa32075c27101d5 0x13ec07584e1038a) (w 0x29c15c81ff040e 0x81e28281810a56 0x14da138c16b0021 0x32c22986230516)))))) (q (q (q (q (q (w 0x66c0f784a508ea 0x81c0c08271045a 0x4c428485350a0a 0x42c0d841318a12) (w 0x6c60ac815b025e 0x4c604881330261 0x38427d80eb09e9 0x15ec068413381b6)) (q (w 0x76427d40d183e2 0x42406e80d709ea 0x5940b4816109ce 0x81e229853683b3) (w 0x2440ec80d30d02 0x66c295422d8262 0x10c06840a7814e 0x29c0aa815b025e))) (q (q (w 0x35427d82190242 0x142411684f50c46 0x7fc11f81330a5a 0x34c04881d9047a) (w 0x76c21b40a78262 0x10c25840d187fe 0x6742cc41218362 0x8940844131833e)) (q (w 0x183c1a041338446 0x143a0cdc3c10896 0x1194296419d88ca 0x76628780ed0363) (w 0x49429987930b51 0x8660998167024e 0xcfc0cec19d0a59 0x59c08484030892)))) (q (q (q (w 0x8b6053853902c6 0x8b4138c4630a65 0x143c05385390432 0x26438e80548433) (w 0x171c124830d05a2 0x4ac20080310ba6 0x18fc09481230d3a 0xf6c1ec860f088a)) (q (w 0x8b622f85cc8257 0xedc3a6863907e2 0xf84287812b087e 0x183a095c0a70a72) (w 0x88c09583410886 0x29c29c8133044a 0x764287821904e2 0x23e042808e8257))) (q (q (w 0xa407e80990136 0x4243a687230b7e 0x100c1df83b70492 0x66c224844b0802) (w 0x6c2014c0a70a72 0x14e4014828b867e 0x8640958271014e 0xa014c50f03b2)) (q (w 0x111c30b8581076e 0x3fc08484030892 0x13ec100816d02c6 0x1e4c2d240038a1e) (w 0x4ae201844507a2 0x4ac1a9822d08a1 0xf84287816d01fe 0x52411381a304e2))))) (q (q (q (q (w 0x3c24e41d98a1e 0xc942c083b70a56 0x100c22484470c2e 0x59c00180ff0212) (w 0x143c100816d02c6 0x76413884fb013e 0xa428780a70a72 0x1d1c1eb40038a12)) (q (w 0x110c2c082d3060e 0x69c0d181b10256 0xc0a4822704e2 0x29c29c850f0052) (w 0x19242608628801f 0x15fc30b85210a56 0xc941db85310362 0x4242018449088e))) (q (q (w 0x5b40b1816709ce 0xc0078271013e 0x13ec28780a70a72 0x1692001c5090052) (w 0x89c18081a3091a 0x176c0a683bf0e9a 0x143c0538539088a 0x10fc2e383da801f)) (q (w 0x14e400780ff8802 0x64373400f814e 0x110c30785808257 0xa4001819d001e) (w 0x143c13880a70a72 0x1d3431e8326801f 0xc2421b8695076e 0x14dc2e683fb0e2a)))) (q (q (q (w 0x14e41f0850f08be 0x3c0ce8271014e 0x9c2001c50f0006 0x1692007c13302ce) (w 0x3c014c44907f6 0x3e29c81b1067e 0x8bc25584850d25 0x3c27d8201013e)) (q (w 0x3e28281c702be 0x18fc2ed86390e99 0x14dc29983fb0b3a 0x88c112845f08c6) (w 0xcfc28484f5001e 0x1d320d8c0a70a72 0xedc2fc81090246 0x66e19f844b0336))) (q (q (w 0x67419f81b10051 0x29c28780030a72 0x1a4c0e382608363 0x6c427d8201013e) (w 0xc27a8623001e 0x143c05385050a12 0x3e30383608007 0x29414480810481)) (q (w 0x168406080bf00fe 0xf4c36a407f88d6 0xc240b383690266 0x117c23185370a66) (w 0x14e4287819d01da 0x3062038108817f 0x4cc21f839907b1 0x7941cc843a81db))))))) (q (q (q (q (q (q (w 0x14b429b85330612 0x6c6232845f08c6 0x4ce0d881330891 0x101c20280ed0335) (w 0x118c29685370a66 0x2fc099846508be 0x2fe05385390a1e 0x3d4076c2d706d1)) (q (w 0x1484099c64909ce 0x14dc29983090bf6 0x119422f84630a5a 0x27c0f784a508ea) (w 0x143c05f84fb0402 0x141400185350302 0x684224419b8a12 0x11d409941b1833e))) (q (q (w 0x13ec04f81ef094a 0xc242fd8521017e 0x118c29685370a66 0x143c284846508be) (w 0xfa05fc19b02fa 0x314063844d01d2 0x1d403681070342 0x4ce0cb81910012)) (q (w 0x31c074814f007d 0x2403a806d018a 0xfac1f483ed0df2 0x13ec09984490896) (w 0x66c05f81ff0402 0x143c05385390a12 0x6040018534807f 0xe282850902fa)))) (q (q (q (w 0x188c0af8499045d 0x48428284f5038e 0x13d42828623038e 0x7fc014853880db) (w 0xc01f850f00da 0xc82014c509014e 0x119404e852d0692 0xfe41f182dd09c2)) (q (w 0x135c2b0852b0892 0x1e1424f849b08ea 0x1b40ff80290a6a 0xfc27a8623038e) (w 0x29c29c85050a12 0x1282014c0030a1e 0x1af4084403f813e 0xc240b18167072e))) (q (q (w 0x72429685330b02 0x8bc2328463038a 0x17e2036c50f02be 0x160419d80bf872e) (w 0x118c29685370a66 0xfc036846508be 0xfe287828b09f6 0xfc100828b09f5)) (q (w 0x12dc3c8403f8a1e 0xa2c27d8201013e 0xc014803f09ea 0x29c29c85050a12) (w 0xc2407640038a1e 0x117c23185370a66 0x13d427384fb067e 0x37c07180d90a5a))))) (q (q (q (q (w 0x14e400180d301ce 0xd8a001c50f014e 0x1122014c67105fe 0x172c228403f87f6) (w 0x31621e843280db 0x72c11d80f709e9 0x116c29940ed838a 0x4ce29b816b0243)) (q (w 0x69422441818006 0x4a438787228323 0x66e22e8536832f 0x64411c41c78a5a) (w 0x176c0a041918436 0x4840aa803101fe 0x122423981af0216 0x27c27086930a6a))) (q (q (w 0x13ec06a86230a12 0x1e0427a81cb0442 0x14e410d821f0212 0xc0e38181014e) (w 0x48207fc5050a6e 0x14e40c881e9032e 0x3dc29b8239014e 0xc0c080ff047a)) (q (w 0x138403f40ff838e 0x188c06a84870c3a 0x13d419285050d26 0x1e0427a81cb00ff) (w 0x7fc10d821f0212 0x60429b80030a0a 0x14ac2c0825709f6 0xcfc28483330c22)))) (q (q (q (w 0x3fc0538539038e 0x124c04082e28323 0x43401c8101017a 0x6bc297817f021e) (w 0x11cc32280a5035a 0x122429a846b0b42 0x13841018205090e 0x13d427386930c46)) (q (w 0x34c07b80f900fe 0x18440c8823d01da 0xccc27d82570a56 0xc940e3833f0b02) (w 0x1414284818101fe 0x14dc00180a70a72 0x72c13087908073 0x13ec3c084f50c46))) (q (q (w 0x86c10f82210212 0x184411e850503fe 0x71c1a4833f06a6 0x14dc01c80ff0266) (w 0xc05385390a12 0x42410d86ba8073 0x14b203fc16502c2 0x3cc299808188c2)) (q (w 0xc05385390072 0x14242f7806c817b 0x3b60ff80390a0a 0x324021824f08a1) (w 0x141407684a508ea 0x7fc0c384fb013e 0x2f43c0862309ea 0x87c084871701a6)))))) (q (q (q (q (q (w 0x14e401c807f0436 0x3260018509014e 0x121c29a84a30bdd 0x3241ab87910b2a) (w 0x1e0438b81e109ea 0x7fc10d821f0212 0x61c27d809f0a0a 0x14e401c807f017a)) (q (w 0x3262848003014e 0x34c0e284e10a69 0x8f411c803f03c6 0x61c27d809f0192) (w 0x14e401c807f017a 0x1fe0018509014e 0x4240f0839d0875 0xc1410d821f0882))) (q (q (w 0x9bc29040c98b02 0xb7c1708265021e 0x14d420a85c90ba2 0x165421b843b06a6) (w 0x108420381db0476 0x1604182825701e6 0x78c27a83330a56 0x1b2076c26d0192)) (q (w 0x71411e84e106a6 0x3b4084873902c2 0x12242d08473014a 0x3543c8861d090e) (w 0x1dbc0f184f50c46 0x13ec29586110192 0x142405e833f0666 0xc05385390a0a)))) (q (q (q (w 0xe03f83250072 0x8ea01cc34b0965 0x63a03fc10903b6 0x100422440a580f2) (w 0x2f61db83da814f 0x19f2064c58106c5 0x3b61ed83dd0786 0x1bec0df80310e3d)) (q (w 0x68c22340ff8236 0xc43904101834a 0x44401886dc821b 0x1a6a099c109021f) (w 0x5fe2ca879304ce 0x101c1cf8267086d 0xf720c0c4170d06 0x18ba0c3c38f05aa))) (q (q (w 0x100c084418f883a 0x67c0d181be8323 0x143c22c8538832f 0x7263688002835b) (w 0x7240e5c5a50a1d 0x1b4c202867c8393 0xf0430081d7086e 0xd3c26941d7877e)) (q (w 0x76622784450b02 0x101c2e3808307b5 0x14cc0eb81d9080a 0x674287800308c6) (w 0x72c0e4844f035a 0x75e33686508393 0x14e20ecc2070a71 0x7a629981e388aa))))) (q (q (q (q (w 0x5ba0f7c56b07b1 0x7340e881090f1e 0x1e3a100c0030392 0x80411d823f02e6) (w 0x4ec05642018392 0x4ee1c88776815b 0xe0a101c7650b31 0x11542a34205872a)) (q (w 0xbd4133830e840f 0xf7210cc437086a 0x896166839902ee 0x113c1fd86190211) (w 0x8be10a8108845b 0x93e01b83ab0541 0x95e28080a10a79 0x10e208cc1190e7d))) (q (q (w 0xe6421c4261871a 0x4ee0bb813a84cb 0x99202bc44f00ad 0x10da132c44f03ca) (w 0x1e42b6426f87fe 0x1e622783ef07e2 0x113c1f780a507e1 0xa2606d84f8814b)) (q (w 0x422145c3bf0c8d 0x87c3b4428d8286 0x9cc05084ba8543 0x36c07284e28573) (w 0x67c0d483f081cb 0x115c2ab419f889e 0x1f428442d188c2 0x5be105816e80fb)))) (q (q (q (w 0x13ca10cc2190891 0x13c216ac0e701c2 0x1ae206dc0e101b6 0x1d841ed40e1839e) (w 0x49c33b877a85bf 0xb860e88105023e 0xa82171c1d10aed 0x129c0f642a1820e)) (q (w 0xbb6136861c83db 0x466082841d0231 0x1df2186c4170a6d 0x1a8a187c1d1020a) (w 0x87c1de840d043e 0x8ae081822a8627 0x10218ac21d0b61 0x105c28f4041829e))) (q (q (w 0xc9e20a8794829f 0xc4a150c0f30541 0x640de4313820e 0x1c60398070837b) (w 0xc3a039c1050efd 0x41c3b4430f81e6 0x2fe12280be866b 0x1dca15cc0d70571)) (q (w 0x107407f434d8836 0xc3e20b830e81ff 0xb821bbc1cd0ed9 0x51c08442e1882e) (w 0xe161e083da8707 0xb6a1c4c1cd0d7d 0x179420783610ac6 0x42216dc3330c2e))))))))) (q (q (q (q (q (q (q (q (w 0xb84084439d83a2 0x165a170c1490412 0x1c0c2dc439f8222 0xf8e2f6800a8757) (w 0x4221f4c1cd0475 0xfae171816b0c16 0xfac0b887410479 0xfbe10e858687db)) (q (w 0x8e21f8c1530569 0x46210ec21d02c2 0xae42a0411983a2 0x154c281852909de) (w 0xfe60e686e48573 0x8aa200c1d3047d 0x152115c10503a2 0x594087440d8e02))) (q (q (w 0x103e39b8108821f 0x6fc0a8c15103ed 0x44401844358ed6 0x21407480948883) (w 0x2560738288810b 0x922074c0370d4d 0x59c220428989aa 0x90c14985fe8883)) (q (w 0xa22233c4df0566 0x552144c2470586 0xaca235c1670222 0x1dc1fb42b38ba6) (w 0x39c287407580ea 0x126166804881cf 0xecc1e581f50c2d 0x91c33a41f584f6)))) (q (q (q (w 0x9f431683228797 0x11b62ef84508647 0xfa1d9c7710765 0x7f2237c3fb0dfe) (w 0xf1c1f941fd8cd6 0x114c22a8554878f 0x11de02284ee88eb 0x1c5a23cc3ff0c79)) (q (w 0xa5c25f447b82ea 0x12061cc8730852f 0x121629f845f0a21 0x124e2d487970a31) (w 0x25428980d909fd 0x125e1db860e812b 0x126623084650a31 0x126e293845b0a49))) (q (q (w 0x1276291845d0a4d 0x1142a882570715 0x148c22b852884af 0x81608a82048717) (w 0x81e16882070a99 0x16640b584e90ae5 0x6242c5449f841e 0x83c09e86a9005e)) (q (w 0x5fe092817e8943 0xf6c31d82930ca1 0x1b1c30044a58592 0x12b6323863a8957) (w 0x1b22258c1a30211 0x76c20444b38732 0x78436784b28813 0x12de07981050732))))) (q (q (q (q (w 0xee41ed816b0359 0x12e630085c706de 0xe341e187830359 0x171c30084b90c8e) (w 0x132225cc3050d2e 0x12e620984b90c86 0x5ac098873d0b31 0x59c08444bb86be)) (q (w 0x17e41eb83c3097f 0x10b41ff85c70c02 0x171c1b443c38972 0x2fc1cb861e8973) (w 0x8dc13781088983 0x9241dc83db02e2 0x12cc25c85c70982 0x5c4076426f8826))) (q (q (w 0x13241ff810881db 0x11e408444b98826 0xd2407684b906de 0x104c25985c70e5e) (w 0x1a5a076c3c304de 0x9be20983fb09a6 0x10cc21c83ff0b89 0x2fc05183970296)) (q (w 0x9bc0d644798826 0x8b2076c3c301da 0x18fc01f83c10346 0xdbc0178078845b) (w 0xf6c1c181090776 0x102432582370466 0xd841b4822d035a 0xff421b86190c26)))) (q (q (q (w 0x1e607682ff0826 0xdbc1d8813f0505 0x196c11e80a5028a 0x91c1a483590212) (w 0x102432584510bf6 0x10cc1ea86190c26 0xbfc1fe80790c66 0x18fc0d6841301da)) (q (w 0xff417f80790c66 0x1e629a841301da 0x11e2052c33107bd 0xcf42e385810c02) (w 0xe5c2c040ed8676 0x139429a413f8866 0x4240788314845b 0xffc259822d068e))) (q (q (w 0x6b420983970866 0x8b629a807901da 0xf6a068c41301a1 0x13641b783bb0c9e) (w 0x34408481710c26 0x3b40d684130966 0xa5c12480790a6a 0x104c259810902e2)) (q (w 0x3b40d680d1045a 0x1b2068c53500f2 0x1b603c80d1069e 0xcbc014c3490051) (w 0x8d405f832e80f3 0xa04089805481a3 0xe643a2871b0bb2 0xc07986990eca)))))) (q (q (q (q (q (w 0x3e432184170692 0x17ec2cc80d1046a 0x10ea068c59901a2 0xa41b3868907aa) (w 0xf842cc80d1047e 0x1e2068c34900da 0xf2c3004079860a 0x1e41af835b07ae)) (q (w 0x1b41f080d1084e 0x47203cc6430692 0x1b5c068c1590032 0x105c11b83d90706) (w 0x10a40ed81e1082a 0xcba076c64300f2 0x10ac07680290af2 0xa6321834900f2))) (q (q (w 0x4241dd8373003d 0xa642fc86010812 0x1cc2b8818307ba 0x2fc0798415071a) (w 0xd642148450803f 0x8e411e83db07b2 0x80a039c145028e 0x56403980fd0e26)) (q (w 0x1d1400f811d0032 0x76c101407981e6 0x55403981090282 0x3cc3a280790062) (w 0x113c1ab843680e7 0x1cc09e800280f3 0xeba05fc06d07c2 0x1b9c2348779094e)))) (q (q (q (w 0x5540ac8019023a 0x1c4c11f80bf01e2 0x1cc00f837101e6 0x2fe03683e10052) (w 0x3b60aa812b02b1 0x2fc1dd813707b2 0x1b41f0801f00e6 0x1ce1398530803f)) (q (w 0x15400481950ea9 0x1a6400f85eb002e 0x3dc0b581090b32 0x2fe1f084b701f2) (w 0x166407ec1a90ead 0xbe42fd80be8227 0xf8421b81130822 0x3cc0ea841700da))) (q (q (w 0x4741ab8658823b 0x47425d81c08257 0xc20b81d50456 0xa09bc0f301e2) (w 0x44c05f411d823a 0x7c0ea806d082e 0xcb417640bf82d6 0xc284812b0c76)) (q (w 0x474182853909f6 0x22405f834b0592 0x3cc07880d3026e 0x1c2014c0290a56) (w 0x45c04681090412 0xc3c3b581c1029e 0x1c620b81d50e6a 0xa4038816b003d))))) (q (q (q (q (w 0x7e07b806d07c2 0x64a036c7650471 0x1c6392820f03b6 0x236038801f03d1) (w 0x7a405fc7130e49 0x23600f808d026a 0x14e40388135017d 0x2fe02280ce80e3)) (q (w 0x8cc105848d02a9 0x14f2089c27f027a 0x1404275852504ae 0x11bc089853908aa) (w 0x11441a4835306ae 0x34c04684130b3e 0x7c07c80f701e2 0x44e09e83b2811b))) (q (q (w 0x44c29c80c10535 0x30430b41138bbe 0x7c07881130a72 0x2340b28161046a) (w 0x30600f801108a2 0x1a1c09e82b90b4d 0x1e408480110c56 0x3041a4834b06a6)) (q (w 0x23411b816102ca 0x4600f80f901e2 0x17e2046c48f017d 0x3cc20281e7024a) (w 0xb3c14540c1834a 0x1be03780c68227 0x1bba063c09f0199 0x101431e41178782)))) (q (q (q (w 0xae134802a823b 0x113c1cc870507b9 0x10cc06084388257 0x12aa060c3990e62) (w 0x113c060834f06aa 0x101c08084368183 0xafc1524137889e 0x4ac1aa8618828f)) (q (w 0xc24132412b889e 0xd5434540c18182 0x113c1cc83d707b2 0x60e10b81c882e3) (w 0x7860e486870211 0x534221843f0256 0x4ae0ce850f0b4a 0x4220f3c5e90211))) (q (q (w 0x4de0f3834f026e 0xd4416782d30cb9 0x16940b88137022e 0x4ae095819d0a1e) (w 0x112c1a880a30b01 0x784203813e826f 0x113c06086010212 0x4ac09b83c1077e)) (q (w 0x14cc287819d0b4a 0x116429c850f08c6 0xb402040c18a1e 0x1d8a016c2b500c6) (w 0x77407d406382da 0x1314084412b80be 0x1d241cb83c10866 0x5240844137835a))))))) (q (q (q (q (q (q (w 0x151c2318512827f 0x8bc22341498932 0x141a0b8c1ad0e52 0x18740f0c50b08be) (w 0x111c04b82130112 0x2c1f28101010e 0x3ec2ea83710212 0xc9437a805302a6)) (q (w 0x121401c80d3067e 0xf5c1cd826b0c1e 0x182415b803304da 0x17dc199825b08ce) (w 0xb2406085fb0b02 0x167c0d684930a3a 0x117c2ac40338a3a 0x7ac0e440878a36))) (q (q (w 0x1bb431680b48113 0x147416480c103f6 0xcfc04481e10926 0x17ec19980330886) (w 0x226249851d035a 0x22407481530e85 0xedc26f825f0ef2 0xccc19e85810066)) (q (w 0x147424982c90bf6 0xfc2019c1ad0182 0x15f4044c0e9050e 0x6b4060833b067a) (w 0x4940808108812f 0xf4c2e984050876 0x12b205ac14307aa 0x22412183bf0522)))) (q (q (q (w 0x30404b8149016a 0x108c33d4097835a 0x5241df83d708a2 0x6b406083610112) (w 0x2d605a81ac8113 0x1a7409286a10875 0x5ec16282c102a6 0x25c04480b50292)) (q (w 0x22601981ad0286 0xb04124833b0be9 0x25e0d68149058a 0x50400280510eb9) (w 0xf641cc8170800b 0x150c2328514816b 0x25c164819c8287 0xa1c31d40978066))) (q (q (w 0xf7407483bf072e 0x143a074c62507b6 0x25c074815384e2 0x6b406080330112) (w 0x22409e81c88113 0x1a608280688113 0x494080813f0689 0x6b425783d50876)) (q (w 0x15142328516812f 0x114420b80ec81d3 0x47404483d90182 0xb0c1248405012e) (w 0x4fe01982c7035a 0xf3c21d81a30dbd 0x1014044813f0782 0xcc16382c30492))))) (q (q (q (q (w 0xf3c1a2413f835a 0x3440aa41718876 0x5ee20b870d01a3 0x14405b807b0015) (w 0x3b400c81b90366 0xbc417d815502b2 0x10cc05a844d0682 0x4fc0b8817b0c66)) (q (w 0x4742028089012e 0xcc16382c30492 0x11b42ea4019835a 0xcc0d680c10032) (w 0xe5c32940198112 0xf6c31283dd077e 0x45c2584051817a 0x4ac041407b835a))) (q (q (w 0x10cc128841702ba 0xedc21e84df0c7a 0xcf42c08749072e 0x6742fd8039067e) (w 0xcc00c80510112 0x12fa01cc0c1035a 0xf041e8843b080e 0x45c0844097835a)) (q (w 0x2d60d6844b0bd2 0x9542ea82870522 0xf5c31d83710732 0x165404b87490c8e) (w 0x30400c80510072 0x54c0448033035a 0x10dc34784b08033 0x101419b84490c32)))) (q (q (q (w 0xe5c0624039835a 0x10e2044c5890e92 0x9241cb81370d66 0x224137866f04ee) (w 0x6b406086cb0ba6 0xccc00740898072 0x30401c80890292 0x1a4113400f835a)) (q (w 0x17b40fa80c30016 0x9ec1de84490cd2 0x17d4352840503da 0xd8c12582c50492) (w 0x3040a4833306c2 0x3c2ef8415035a 0x33a007c0330032 0x146a019c4910c46))) (q (q (w 0x67201cc54908ca 0x6b400c800f0d96 0x124c1828148801f 0x30407d83648033) (w 0xc1c0d6833304c6 0x1bc1904069801e 0x424111800b0156 0xccc034816700a6)) (q (w 0x30412285650b7e 0xf0414a827d04ba 0x6b4131826707ae 0x1122029c00f0032) (w 0x147406081ad084a 0x1b42034c00f00a6 0x123c019406f8182 0x50c1b583a509a2)))))) (q (q (q (q (q (w 0xdcc01c83930067 0x3a41368043076a 0x97412285650c2a 0x1474037830b0182) (w 0x6413183d700a6 0x1812044c00f04ce 0x1e4c20983f30d66 0xc6421e806f0112)) (q (w 0x98c13383d700d2 0x147418581ad0032 0x1ea034c00f00a6 0xe203dc51d0d66) (w 0x1ec3c986270066 0xc2c034843f00de 0x9b4029851d01d2 0x10c13383d7076a))) (q (q (w 0x30412280190aca 0x9741318615035a 0x64159866d001e 0x6b4060824504ba) (w 0x188c0654019801e 0x1bcc04e84170922 0xbbc060830305fe 0x6413b8249035a)) (q (w 0xce0608451001e 0xdac01c84130db1 0xcc24384cd074a 0x1a44074836f0286) (w 0x9ec13680c105fe 0xd0c1da82ef05ee 0x3c00c82770492 0x30c07d4033835a)))) (q (q (q (w 0x14e1b283010073 0x1124019851d0592 0xbbc379858905ee 0x6400782770492) (w 0x1472019c1ad0182 0xbdc22480c100a6 0xbfc0ce4053835a 0x1bcc01982a900a6)) (q (w 0x3042c4824905de 0x9dc0d68019001e 0x124c30081488067 0xce00782770066) (w 0x19bc1b28039007d 0xccc17f86690c0e 0x30424981490612 0xe601981ad001e))) (q (q (w 0x17b417782e505d5 0x3c06085890bc6 0xe401981ad0032 0x18dc19183e2807f) (w 0xfc28e82c90666 0x6b406080330072 0x18ec08982488067 0x72c0ce82c905fe)) (q (w 0x3040d6800f0032 0xbfc0a4403982a6 0x9e435882490926 0xe400c800f035a) (w 0xfc1448650807f 0x30428e84930592 0xe40198019035a 0x42411180fa80a7))))) (q (q (q (q (w 0x58c0b3842d089a 0xc24019805107ae 0x6b4360801909b6 0x3c30082930182) (w 0x118c299803900a6 0x3c17f80b90a1e 0x14e0ce80530032 0x84c084818f03f9)) (q (w 0x6b422284490782 0xf841b981c90926 0x1a4322808680d3 0xa1c0048037006a) (w 0xbdc17a82ff007e 0xcc00780c1048e 0xce0ce80530072 0xf5c1c8816303cd))) (q (q (w 0xc0426d829307b6 0x6b424983110592 0x14c01c8019001e 0x6743c48033033a) (w 0x44c0a9400f80a6 0x3041b081ad0c02 0x90c12383108033 0xd62fb86ae8067)) (q (w 0x97401bc05f0ac9 0x18a01cc249030e 0x72201fc0490082 0xe417b84490426) (w 0xcc01a83c10212 0x6b400c84930276 0x3041b280f506c2 0x4140154019801e)))) (q (q (q (w 0x3bc11380b3007e 0xd0c1e0800f01ea 0xa1c37982f70892 0x641b286ad04aa) (w 0xbbc12282470d62 0x30424981ad06c2 0x940bb802c8067 0x84c0058109009a)) (q (w 0xf0414380330bce 0xd0c12a86b10892 0x91412382f705de 0x6b4356800f01de) (w 0x3041b283610926 0xdc2df40198032 0x124c00c831104ba 0x3041b280f506c2))) (q (q (w 0x12ac0a94019801e 0x6b406083610032 0x13c0b681568033 0x75c01f802b0026) (w 0x304181869f000a 0xedc1118687077e 0x1314224807b00d6 0x6b405a83c10212)) (q (w 0x14740078149044a 0x5415b40058032 0xb9c005804d005a 0x18ec02882fd04aa) (w 0x10ec1cb83d10492 0x88c0d3806b000a 0x424262844900f6 0x89405a83c1077e)))))))) (q (q (q (q (q (q (q (w 0x30400c851d0292 0x522002c1ad001e 0x4e00782cd0596 0x16241cb816d07b9) (w 0x1474009800f035a 0x5b402840158292 0x3040d68013002a 0x1428e8149001e)) (q (w 0x17c15b40158026 0x12f200cc3db04b6 0xedc26f825f0676 0x19b42bc8019067a) (w 0x1400a85810666 0x6b4060800f0026 0xb3c300400582a6 0xf1a007c1cb033a))) (q (q (w 0x4e1fa83f30bc2 0x199200ac3330509 0x18040e54019867a 0xcf43634025833a) (w 0x72c00781ad004a 0x185a007c153033a 0x292012c4070346 0x15e4064402b887a)) (q (w 0x1cbc217802a805b 0x3c06085a30b8e 0xae0d68405080e 0x108c2e386670e5d) (w 0xedc13a4033880a 0xd7425a4035877e 0x192201bc3330b02 0x139a01cc2a30b56)))) (q (q (q (w 0xe5c25e803f808a 0xfa020c33b0b02 0x674020836105ae 0x54c00781ad0182) (w 0xccc0ce403f8396 0x37c2894041835a 0x23a024c4f705aa 0x4b404d8099003a)) (q (w 0x12040bb81e5004e 0x1a3c084401d8732 0x1a941e7843b004a 0x10141b082cf05a6) (w 0x1040a9800f0e5e 0x6b40e5819d0182 0x7940c180fa804b 0x11241e7843b004a))) (q (q (w 0xb4c16b84050d4a 0xd841b1872f059e 0x6b40608041033a 0x960e58153001e) (w 0x724397872d06c1 0x3c0d680c1033a 0x1060e581530732 0xa8c039802b0a75)) (q (w 0xaec067848b0aea 0x4940f283df0c46 0x1a3430c8439087a 0x1042408399007e) (w 0x3c0a981cb004a 0x1c4429d402b835a 0x122c2ba82a300e6 0x1c3c31182bb019e))))) (q (q (q (q (w 0xfc09281e507ba 0x9402084810732 0x6b400781530396 0x10ec019819c804b) (w 0x54c0e58399004a 0xac06081ad001e 0x25400e8048804b 0x72c0a9800f0922)) (q (w 0x34c016802501a6 0x3c0d680c1004a 0x1ccc222401d82a6 0x16042e380a2804b) (w 0x6741e081cb0676 0xf0401281ad02a6 0x68c362843a804b 0xae20383610892))) (q (q (w 0x10ec0ee84bd01f5 0xcec19f8581072e 0xb40e584070056 0x6b40078153033a) (w 0x94084402b8182 0x72c00e819d0056 0x3c0d680c102a6 0x3c0028520801f)) (q (w 0x3e20b80e0800b 0x148200ec16309d1 0x16340ad40258696 0xce10a83c48057) (w 0x175a01fc0f10e6d 0x10d411c404183a2 0x10634c844f0082 0x16ec088803100a9)))) (q (q (q (w 0x10610480408093 0x14e2026c0f107f1 0x116c22985330542 0x14606e84f4809f) (w 0x1bac1bd86610211 0x14e09e808302aa 0x8e025802300c9 0x8c00580a90079)) (q (w 0x21201ec16d015a 0x2c08480270252 0x2b401e801d0dee 0x5b401180a907ba) (w 0x1e64287808b01a6 0x1b843b2402381a6 0xa7409e83c8807b 0x9c091806702aa))) (q (q (w 0x13ec10882170212 0x53401e850f01b2 0xf741ed80d30046 0x1004001402382da) (w 0xf40bc40278392 0xb5c29680e702da 0x5b406980270046 0x1c3409487188047)) (q (w 0x1d94105820f047e 0x34c06f850f02f2 0x8e01184f502da 0x8fc1f581d50e81) (w 0x8c0e4800302f2 0x13d2011c0d302da 0x9e27d81df01aa 0x8c069820103d1)))))) (q (q (q (q (q (w 0x34c0b4860a8047 0x8fc1068026807b 0xf40848173047a 0x14069802302de) (w 0x38c075850e8047 0x13ea013c02309ce 0x8c273802701ae 0x8e01184e700a2)) (q (w 0xa340c9814b0e29 0x14dc29c81db0212 0x494001845b08aa 0x82c0b0802e804f) (w 0x6c129403d826a 0xc9c015825d0562 0xf40848115040a 0xa6c0f1401b8c8a))) (q (q (w 0xdb41ff8107079a 0x12015c0030dd2 0xc015804b8412 0x106400d80048057) (w 0x14da00dc02b0006 0x6e00d802b88b6 0x137403b831d05d1 0x6240cf81f907ee)) (q (w 0x17e250800480a3 0xaa031c1650009 0x78c00280030e56 0xf4002406580c6) (w 0x144032810900cf 0xa028c003089e 0x12c0fb406580ce 0x12e001813d0312)))) (q (q (q (w 0x12c03180650211 0x12e00d805106de 0x40c22a805f0a71 0xdbc09e804b01a2) (w 0x6e00d800300a2 0x1c400880270475 0x14e42968537041e 0xc22a846108b6)) (q (w 0xaa008c00507c2 0x4429a801b0c62 0xf7415683808023 0x20c1c8811502b6) (w 0x18ac223401b8212 0x4f42ea40278426 0x12e08087068057 0x1de2028c3e708a1))) (q (q (w 0x17f202fc581071e 0x8e400d805f034a 0xd202fc20f02d6 0x2bc30b83330be2) (w 0x42c295815b00ae 0x7e41d481af04e6 0x12240be84cd08e6 0x11405f86c3090e)) (q (w 0x14c4011805f0a42 0x71424f84f50056 0x139c017812f0472 0x83c0b5823d01f2) (w 0x2342684057876a 0xdac2cf83a70a42 0xed402b852f083e 0x12c09784e70c46))))) (q (q (q (q (w 0x8f411c802f01f2 0x5ac24f820f0a5a 0x8c002845d009e 0xac29885350a0a) (w 0x108400180110a66 0x14cc07980048047 0x8e01185370022 0x562015c1db0009)) (q (w 0x6c3128135055a 0xdd42e4837d0106 0xac00dc537071a 0x1724313863d0cfe) (w 0xae29b838d06ea 0x694301801b0cbd 0xdd42e485370862 0x6840a881ee8037))) (q (q (w 0x98436681070352 0x8c001802b0036 0xe341ba85c906fe 0x6e00885330a6e) (w 0x14cc0b5845f0a1d 0x114c00d402b8022 0x14e200dc0230a72 0x184155404b88a6)) (q (w 0x1c341ee85c3047e 0x3b40ac81030f16 0x12a027c16b01a2 0x1c4c03640578046) (w 0x5ac09e81350e8a 0x15c29b8005009e 0x8c00885330006 0xac29b401b8036)))) (q (q (q (w 0xbc3b280908047 0x1ac08285390046 0xdc4029870b0c56 0xdcc09e80110a66) (w 0x9a011c0030036 0x14c09e8023076e 0xc00d837306e2 0xf2a00dc0110a66)) (q (w 0x1fa011c3c90c42 0x7c32d847b0eca 0x114c22b85370a5a 0xd74053401f800a) (w 0x3cc1ee81c70bf2 0x5d411c8129047a 0xc00d8109041e 0x72013c0110a66))) (q (q (w 0x442998003041e 0x4c0c68684803b 0x1e1c16c85fd076e 0x7401381890806) (w 0x4429980f3041e 0x4e00280030036 0x7e41fb80750635 0x4c00f85388037)) (q (w 0xe00180110a66 0x12008c0450071 0x12a40fc40138c1a 0xccc10785fd0642) (w 0xc7c3938320803b 0x43401e839c803f 0xae36786d2804f 0x16e2017c1a90eb5))))))) (q (q (q (q (q (w 0x8fa01cc1030782 0x13e0ea86ab05c2 0x9a029c7650e9d 0xf402981050222) (w 0xf60e68040804f 0x58409a820b0f39 0x59401340418d32 0x9e01e80410212)) (q (w 0x10605e81270add 0x42408886b70451 0x195420b802a80a7 0x42408880530316) (w 0x1a64084402b83e6 0xaa029c1b5030a 0x40c0b2876f0e4a 0xae0da818500a6))) (q (q (w 0x12019c33d0065 0xf4023402b8056 0x4440e8810c807b 0x392023c10902ca) (w 0x34c0e9823f02d2 0x14e06983ef01b6 0x53415783db05a1 0x19e40ea87390bd6)) (q (w 0xe8c2a9405782c2 0xde415185c103e2 0xaec030828f013e 0x1434281854f070e) (w 0x115c30783d907b6 0x46c02b82070716 0x17ac0aa80430216 0x8fc0ff8145029a)))) (q (q (q (w 0x75433c8739043a 0x128c26585750336 0x9c24384890916 0x1f4066405782c2) (w 0x14c10e85eb0086 0x58401381d50cf2 0x14e296819b00ae 0x4c40d0875f0b5d)) (q (w 0x15e0e6844f0382 0x81a02fc16b0b5d 0x24c10c406382d6 0x18c227800f080e) (w 0x15c0e6823500be 0x14b422b8538801f 0x17a007c00f0dc6 0x65c0d482310c82))) (q (q (w 0x3c1f5823f0476 0x3e029844f039a 0x3e0078053008d 0x11e08f817f0e7d) (w 0x14e24e80f30715 0x15e07c8169047d 0x13e355820f009d 0x17e2cf800f08a1)) (q (w 0x70434c81110ed5 0x88435540638386 0xe24084406581e2 0x1a61c4854a80cf) (w 0x14cc02f845b0619 0x75439c405f8936 0x17e368805e80d7 0x1b60e681970475))))) (q (q (q (q (w 0x19a037c4170ab5 0x149a033c2e30b66 0x14c02f407188a6 0x16ec0de804880a7) (w 0x14a439c86e30212 0x8fc02b802900e2 0x14c02f816b0b32 0xc41b9840c8053)) (q (w 0x3e4189841d02b6 0x16cc24a80390eb2 0x1c408485290782 0xa40e681d503a2) (w 0xa602f816b00a6 0x74408481bb0b6d 0xab43844031839a 0xe1408d837302b6))) (q (q (w 0x156c24a80390626 0x7540e881090062 0x1d2a018c16b039a 0x1bc22840538e72) (w 0x1be0b5803100a6 0xdc42ad83b70ecd 0x16ec0998495061e 0x3fc03781050206)) (q (w 0x4ca037c16b0062 0x5ac082822b076e 0x16fc12f875280e7 0xee43a883a1048a) (w 0x1d616483db0ef2 0x6a403a86d10755 0x53403980530212 0x1bc16480f107b6)))) (q (q (w 0xc42cc823f01fe 0xa602f816b0052 0xa4029c025001d 0xe241a986628053) (w 0x105c2d7406f801e 0x1d4013845080eb 0xddc08440758052 0x18c01581bf0222)) (w 0x18e20b81d50d32 0x9603a802500bd 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,182),(2,192),(7,123160269168823),(8,2951834876848168452113),(9,12349448352),(10,5132048863433349223520209798283468),(11,1107986675684991111),(12,9335169527061703041229),(13,609139949910872417367949271218),(14,626472621581253278803839901850),(15,67103500542408130997485714),(17,76171255927335082876690604),(18,131954348843086),(19,122608500039863),(20,106115355828302),(21,1121499123834839191),(22,9335137992517187469472),(23,75264487559447543635419303),(24,8892330556457687130295),(25,1139534414541709485),(26,626470506403790811523314237646),(27,626470808782878217314353397921),(28,9335169526511208628397),(30,8228117154419162054823),(31,1013416031312748701),(32,1139543212648169641),(35,344407132535425573768744785938222381670569),(36,62266800977621354558914694),(37,2064505),(38,1013416031312847005),(39,1121502422638190752),(40,1117027412662182068),(41,122608500006990),(43,123708011643025),(44,1837524727892598790),(49,136902151200951),(50,9335174021312260006045),(51,1139543209829392544),(52,1139516820879114400),(53,1139547607875903661),(54,9076667379610643906720),(55,76473450479737344236118197),(56,136353267294286),(57,596758734911646441879415103644),(60,9187577550726460014753),(62,12483526683),(64,1835121),(99,1288061931168702478),(126,75264709082508763581554849),(135,8633945523491016376489),(140,8929264569304701395113),(144,1966201),(152,132504104640691),(153,8633913996644156047532),(156,76473708734137883092770989),(163,4169319983513774276625),(167,1121502422369714342),(192,626472924366146514227314466984),(200,1139545412208001192),(216,139102986346675),(219,74659913964673836565061805),(236,2064632),(288,4206235996809310306322),(295,130305953980587),(314,70730351792736862400528588),(322,599233709365916789913710870732),(327,8265082710607321956496),(336,1139543762806513837),(339,2914918868503589240846),(365,344406966300796463752250282979164241166480),(367,72846488427326089379152024),(369,1085473625350676640),(390,16577388664),(393,9335169527061300125869),(410,9335169527061702738093),(422,1094477526137757831),(449,130304208887976),(452,1139516820879220896),(463,1058448729051627689),(500,869298094457921696),(502,1117025211692540064),(519,869295345477451936),(538,609123325741840029337582403752),(544,132503433453707),(565,132503433461929),(568,224853617901608),(570,16644964477),(571,1134986279256711183),(574,3481873),(575,76169447916704787734986908),(577,3187015),(586,16309272759),(587,1139543212648112304),(594,4888640139939974792733265130750128),(596,136355885244595),(622,1108019114164265138),(685,16913465568),(691,626472622208523650349258932401),(705,1139531664957218976),(711,213310893555784),(713,1121520015226888345),(716,132504104698040),(720,3416411),(726,1121523865061171383),(727,16644964576),(732,9150670557827942449320),(733,106115154387086),(734,869297544702107818),(739,132506252378321),(743,16576823350),(749,1139544862318485724),(752,16577749175),(760,134706416476306),(761,1085473625686335657),(766,1139544860908855483),(781,1094498968359362743),(788,12765628834750780792861),(805,1121530462130938039),(806,1139540462862344379),(811,76473450479738995181469900),(812,15503966391),(813,1085473625619144864),(817,1139543212648267957),(818,9335169527061703000269),(825,73148203431966120884125842),(828,1121502422705299632),(852,1139516821147631786),(853,1121502422705299616),(858,1085497268072095913),(860,9335174032858675609781),(872,16711925943),(877,132502762373262),(881,1139516820879220912),(888,1288079523354746894),(890,1139547061341700269),(894,1085473625619234989),(899,9335169527061367193780),(914,1139516821147680944),(922,9187564022332975931565),(923,106115154387104),(927,74357866968202067710476454),(938,74355727132375417904840838),(946,106115557187752),(954,127005942538418),(956,1085495068646301872),(966,1139516821281865896),(969,1139547611231748280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1389246,get4 s1389246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1389246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x125422881b70e0d 0xac0e1405f841e 0x75420b814f0057 0xa4013849480eb) (w 0x1cd401e8450804f 0x94014841700ea 0x4240e68598807b 0x156c10782a10be6)) (q (w 0x1d601e80250052 0xb7c1cd80230949 0xf403880238ef2 0x196403a80f101ee) (w 0x14a203bc02502ea 0x4240ba80770046 0x196403a80f101ee 0x8243b2839f004a))) (q (q (w 0x1bf40b585990e4a 0x14a2011c0250052 0xc4038810900be 0x73401e80250052) (w 0xfa2011c02303a2 0xb8c32d81090eca 0x14c01280290046 0x6c2254023804e)) (q (w 0x106c26e82150782 0xbcc142401b8316 0x6fa012c66504ea 0x12013c4170056) (w 0xce43324029801e 0xc603380048057 0x7201ec103021d 0x40c039401d8692)))) (q (q (q (w 0x17e1a482da80a7 0x52033c1cf0301 0x59402440158692 0x86c11a81328093) (w 0xccc15080250892 0xb4011829f0842 0x5401282ef0bfa 0x8c14f833304ea)) (q (w 0x14200ac4210056 0xa3a012c5db0cc6 0x10424b83ad00c2 0x1c94110814100a6) (w 0x17cc2dd844108d6 0x1784371810903a2 0xa7c228816b0dea 0x156c01886590046))) (q (q (w 0xdbc00d400f801e 0x6e10783350272 0x12a007c00f0b5d 0x1144186800f0666) (w 0x1142015c00f0692 0xb60078349061a 0x6442f840318096 0x196400d85f3006a)) (q (w 0x83c1a48023053e 0x2bc015864d0bfa 0x6e018800f003a 0xcc35484a904e9) (w 0xa7c08483830272 0x17f400783490046 0xce018802b0c9a 0x16f4201824f0ce5))))) (q (q (q (q (w 0x17f4011829f0816 0x17c2b340358c9a 0x7440058725069a 0x2bc00d80350066) (w 0xc4107801d0162 0x2e015800f0692 0x6e276845b09d5 0x12200ec1210059)) (q (w 0x5ac00f85b9000e 0x8c14f83b7004a 0xc432c800b0056 0x14da003c00f0692) (w 0x3e400e8007002a 0x3c1a4803101e2 0x1e0078349092a 0xc42c18389081d))) (q (q (w 0x4ca003c0070056 0x2e0b586f50dc6 0x34c37880f109f5 0x76003852a802b) (w 0xdd41b7861b0015 0x9042418001049a 0xca415e82dd0b1e 0x4415383170656)) (q (w 0x14d429882730c52 0x121c2d080a109ce 0x3e40ec801d002a 0x13ec011800f01a6) (w 0x116c299800f01e2 0x112c020878c8003 0x11441a9835900de 0x6ac29985cf076e)))) (q (q (q (w 0x116c0ec800f0002 0x198c35a81088003 0x6432b803706e2 0xa7c1898121076e) (w 0x764003800f0046 0x1662003c00107c2 0xf2005c1cd0436 0x76400385f3041e)) (q (w 0x1c0058108800f 0x41f081d90542 0x629b845b0a66 0x4240ad811b0071) (w 0x6c0b585bb0dc6 0x7640008043008a 0x6007802301f2 0x1a429c847507da))) (q (q (w 0x1ac000c0010e6e 0x75420b8046800f 0x2005c1050002 0x462007c0290da2) (w 0x40ea83950f26 0xe24084800b8016 0x200ac23f0023 0xdd402c401980c6)) (q (w 0x4240cc806708e2 0x8401d80070016 0x17402d800d04b2 0xafc0a3848b08fa) (w 0x13d4273807d018e 0x34c011815f0a12 0x42c980bb0032 0x1252006c08101f2)))))) (q (q (q (q (w 0x75439f83fb00f2 0x44400086e3082e 0x1b8c10f81090037 0x400c800d0cf2) (w 0x3622a85390102 0x8fc00980110a71 0x40ea800d009e 0x2c00d400d88aa)) (q (w 0x153407c84768017 0x1dd41ad81b08023 0x2c08486b900ce 0x3c00081d5082e) (w 0x2e0118011000e 0x5600081d50029 0x5423f802f00d9 0x75400586ab0026))) (q (q (w 0x11542308001082e 0x1c08f84348017 0x13c0088725041e 0x1154006800b004e) (w 0x105c0ea802308c2 0x1e29980bb0002 0x2e28184550a01 0x4003806509f5)) (q (w 0xfc005400d801e 0x460078007001a 0x13400880130211 0x3c006800b01e2) (w 0x1e00081d5000e 0xd7c2e383fd0c95 0x654084814d07b6 0x642cc800f0262)))) (q (q (q (w 0x754003816b047e 0x15400487550002 0x8c14f80570092 0x105c00b800f0b26) (w 0x8fa004c00103aa 0x1c00081d502d6 0x360b580068017 0x51400380090db5)) (q (w 0x26000800d0cf2 0x1c2d6835f07b9 0x4006800f0016 0xe6407e81088023) (w 0x3c00580070022 0x75420b800d0cf2 0x1400180090002 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h43 h55 h59 h61 h64 h79 h95 h97 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s1389246 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1503,Z2997,(R u1 Z9 1)⟩,⟨Z472,Z1898,Z3452,Z472⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2262,Z3957,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1248,(R Z2643 u119 119),Z1248,Z1248⟩⟩,⟨⟨Z158,Z1542,Z3071,Z158⟩,⟨(R u15 Z622 15),(R (R Z1979 u47 47) u55 55),Z3589,(R u15 Z622 15)⟩,⟨(R u82 Z998 82),(R Z2325 u125 125),(R (R Z4103 u43 43) u107 107),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R Z2697 u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3222,(R Z298 u66 66)⟩,⟨Z695,Z2039,Z3735,Z695⟩,⟨(R Z1074 u81 81),Z2374,Z4132,(R Z1074 u81 81)⟩,⟨(R Z1390 u95 95),Z2794,(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨Z388,(R u98 Z1829 98),(R u64 (R u63 Z3272 63) 64),Z388⟩,⟨(R u15 Z784 15),Z2083,Z3881,(R u15 Z784 15)⟩,⟨(R u87 Z1210 87),(R Z2482 u128 128),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1438,Z2912,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1527,Z3007,(R u65 Z28 65)⟩,⟨Z512,(R u34 Z1912 34),Z3463,Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2268,(R (R Z4054 u43 43) u107 107),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1268,Z2655,Z1268,Z1268⟩⟩,⟨⟨Z187,Z1548,Z3106,Z187⟩,⟨Z650,Z1985,Z3613,Z650⟩,⟨(R u82 Z1011 82),Z2336,Z4113,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z330,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3226 u125 125) u128 128),Z330⟩,⟨(R (R u15 Z745 15) u31 31),Z2045,Z3756,(R (R u15 Z745 15) u31 31)⟩,⟨(R u82 Z1113 82),(R u127 Z2411 127),Z4138,(R u82 Z1113 82)⟩,⟨Z1401,(R Z2804 u114 114),Z1401,Z1401⟩⟩,⟨⟨Z406,(R u98 Z1840 98),Z3318,Z406⟩,⟨Z814,(R (R Z2112 u97 97) u107 107),Z3909,Z814⟩,⟨(R u87 Z1216 87),(R Z2487 u128 128),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1444,Z2942,Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1532,(R Z3016 u114 114),(R u1 Z101 1)⟩,⟨Z565,(R u98 Z1936 98),Z3488,Z565⟩,⟨(R u87 Z948 87),(R Z2273 u107 107),Z4069,(R u87 Z948 87)⟩,⟨(R Z1283 u81 81),Z2680,(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1643,Z3113,(R u65 Z232 65)⟩,⟨Z664,Z2002,Z3632,Z664⟩,⟨Z1032,Z2357,(R (R Z4119 u43 43) u107 107),Z1032⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z342 87),Z1779,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u87 Z342 87)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2053,Z3809,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u87 Z1156 87),Z2463,Z4158,(R u87 Z1156 87)⟩,⟨Z1425,Z2898,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z443 65),Z1860,Z3328,(R u65 Z443 65)⟩,⟨Z819,(R u98 Z2148 98),Z3918,Z819⟩,⟨Z1223,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1223,Z1223⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2960 u125 125),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1538,(R u127 Z3055 127),(R u65 Z126 65)⟩,⟨Z616,(R u98 Z1943 98),Z3572,Z616⟩,⟨Z952,Z2307,Z4075,Z952⟩,⟨Z1288,Z2691,Z1288,Z1288⟩⟩,⟨⟨Z249,(R (R Z1654 u95 95) u128 128),(R Z3122 u128 128),Z249⟩,⟨(R Z668 u79 79),(R Z2010 u119 119),Z3651,(R Z668 u79 79)⟩,⟨Z1058,Z2363,(R (R Z4123 u43 43) u107 107),Z1058⟩,⟨Z1375,Z2782,Z1375,Z1375⟩⟩,⟨⟨Z356,(R u34 Z1803 34),(R u64 (R u63 Z3268 63) 64),Z356⟩,⟨(R u15 Z780 15),Z2059,Z3854,(R u15 Z780 15)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2470,Z4165,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1432,(R (R Z2907 u119 119) u128 128),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z452 65),Z1881,Z3372,(R u65 Z452 65)⟩,⟨Z823,(R u98 Z2160 98),Z3946,Z823⟩,⟨Z1228,(R (R Z2616 u55 55) u59 59),Z1228,Z1228⟩,⟨(R (R Z1496 u95 95) u125 125),Z2965,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1506,Z2998,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z483 u2 2),(R Z1900 u97 97),Z3458,(R Z483 u2 2)⟩,⟨(R u82 Z906 82),Z2265,Z3960,(R u82 Z906 82)⟩,⟨(R Z1259 u17 17),(R Z2645 u119 119),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z172,Z1545,Z3099,Z172⟩,⟨Z625,(R (R Z1982 u47 47) u55 55),Z3591,Z625⟩,⟨(R u82 Z1000 82),(R Z2326 u125 125),Z4105,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2719,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z3223,Z300⟩,⟨Z700,Z2040,Z3738,Z700⟩,⟨(R u82 Z1103 82),Z2375,Z4135,(R u82 Z1103 82)⟩,⟨(R Z1392 u95 95),Z2795,(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨Z402,(R u98 Z1836 98),(R u64 (R u63 Z3273 63) 64),Z402⟩,⟨(R u15 Z785 15),(R (R Z2088 u33 33) u43 43),Z3896,(R u15 Z785 15)⟩,⟨(R u87 Z1212 87),(R Z2484 u128 128),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1439,(R (R Z2935 u59 59) u61 61),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1528,Z3010,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z518 15),(R u34 Z1918 34),Z3464,(R u15 Z518 15)⟩,⟨Z917,Z2269,Z4063,Z917⟩,⟨Z1274,Z2656,Z1274,Z1274⟩⟩,⟨⟨(R Z191 u66 66),Z1551,Z3107,(R Z191 u66 66)⟩,⟨Z651,Z1988,Z3614,Z651⟩,⟨(R u82 Z1012 82),Z2338,(R (R Z4114 u43 43) u107 107),(R u82 Z1012 82)⟩,⟨Z1341,Z2736,Z1341,Z1341⟩⟩,⟨⟨(R u87 Z332 87),Z1746,(R (R Z3227 u125 125) u128 128),(R u87 Z332 87)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2046,Z3787,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R u127 Z2416 127),Z4139,(R u82 Z1115 82)⟩,⟨Z1404,(R Z2805 u114 114),Z1404,Z1404⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1841 98),Z3321,(R u1 Z408 1)⟩,⟨Z815,(R (R Z2114 u97 97) u107 107),Z3914,Z815⟩,⟨(R u87 Z1217 87),Z2499,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1447,Z2947,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1533,(R u127 Z3045 127),(R u65 Z117 65)⟩,⟨Z598,(R u98 Z1937 98),Z3495,Z598⟩,⟨(R u87 Z949 87),(R (R Z2299 u47 47) u61 61),Z4070,(R u87 Z949 87)⟩,⟨(R Z1285 u81 81),Z2681,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1644,(R Z3118 u128 128),(R u65 Z233 65)⟩,⟨(R Z665 u79 79),(R Z2005 u119 119),Z3637,(R Z665 u79 79)⟩,⟨Z1043,Z2358,(R (R Z4120 u43 43) u107 107),Z1043⟩,⟨Z1369,(R (R Z2752 u119 119) u125 125),Z1369,Z1369⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z1794 u97 97) u107 107),(R u64 (R u63 Z3265 63) 64),(R u87 Z345 87)⟩,⟨Z777,Z2054,Z3823,Z777⟩,⟨(R u87 Z1158 87),Z2465,Z4161,(R u87 Z1158 87)⟩,⟨Z1426,Z2901,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z446 65),Z1866,Z3333,(R u65 Z446 65)⟩,⟨Z820,(R u98 Z2151 98),Z3925,Z820⟩,⟨Z1225,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1225,Z1225⟩,⟨Z1478,(R Z2961 u125 125),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1539,(R u127 Z3057 127),(R u65 Z127 65)⟩,⟨Z617,(R u98 Z1948 98),Z3574,Z617⟩,⟨(R u87 Z961 87),Z2309,Z4076,(R u87 Z961 87)⟩,⟨(R u18 Z1296 18),Z2692,(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z261,(R (R Z1655 u95 95) u128 128),(R Z3123 u128 128),Z261⟩,⟨Z671,Z2011,Z3684,Z671⟩,⟨(R u87 Z1063 87),Z2367,Z4124,(R u87 Z1063 87)⟩,⟨Z1376,Z2783,Z1376,Z1376⟩⟩,⟨⟨Z377,(R u98 Z1826 98),(R u64 (R u63 Z3269 63) 64),Z377⟩,⟨(R u15 Z781 15),Z2060,Z3861,(R u15 Z781 15)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2474,Z4167,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1433,(R (R Z2909 u119 119) u128 128),Z1433,Z1433⟩⟩,⟨⟨Z455,Z1892,Z3385,Z455⟩,⟨(R Z824 u79 79),(R u98 Z2161 98),(R (R Z3950 u43 43) u107 107),(R Z824 u79 79)⟩,⟨Z1234,Z2624,Z1234,Z1234⟩,⟨(R (R Z1497 u95 95) u125 125),Z2992,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1508,Z3003,(R u65 Z24 65)⟩,⟨Z486,(R Z1901 u97 97),Z3460,Z486⟩,⟨(R u82 Z907 82),Z2266,(R (R Z4039 u43 43) u107 107),(R u82 Z907 82)⟩,⟨Z1262,(R Z2646 u119 119),Z1262,Z1262⟩⟩,⟨⟨Z173,Z1546,Z3100,Z173⟩,⟨Z628,(R (R Z1983 u47 47) u55 55),Z3595,Z628⟩,⟨(R u82 Z1007 82),Z2329,Z4110,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),(R u15 Z309 15)⟩,⟨Z720,Z2042,Z3739,Z720⟩,⟨(R u82 Z1107 82),Z2377,Z4136,(R u82 Z1107 82)⟩,⟨Z1394,Z2799,Z1394,Z1394⟩⟩,⟨⟨Z404,(R u98 Z1837 98),(R u64 (R u63 Z3274 63) 64),Z404⟩,⟨(R u15 Z786 15),Z2096,Z3903,(R u15 Z786 15)⟩,⟨(R u87 Z1213 87),(R Z2485 u128 128),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1440,Z2940,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1529,(R Z3013 u114 114),(R u1 Z92 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1924 34),Z3465,(R (R Z560 u79 79) u107 107)⟩,⟨Z926,(R Z2270 u107 107),Z4064,Z926⟩,⟨Z1280,Z2678,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z227 65),Z1606,Z3111,(R u65 Z227 65)⟩,⟨Z652,Z1991,Z3619,Z652⟩,⟨Z1021,Z2339,(R (R Z4115 u43 43) u107 107),Z1021⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z333,(R (R Z1770 u33 33) u43 43),(R Z3229 u128 128),Z333⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2047,Z3803,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R u127 Z2422 127),Z4140,(R u82 Z1120 82)⟩,⟨Z1421,Z2859,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z440 65),Z1852,Z3325,(R u65 Z440 65)⟩,⟨Z816,(R u34 Z2126 34),Z3916,Z816⟩,⟨(R u87 Z1218 87),Z2525,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2948,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1535,(R u127 Z3049 127),(R u65 Z118 65)⟩,⟨Z612,(R u98 Z1938 98),Z3496,Z612⟩,⟨(R u87 Z950 87),(R (R Z2300 u47 47) u61 61),Z4073,(R u87 Z950 87)⟩,⟨(R Z1286 u81 81),Z2682,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1646,(R Z3119 u128 128),(R u65 Z238 65)⟩,⟨(R Z666 u79 79),(R Z2008 u119 119),Z3639,(R Z666 u79 79)⟩,⟨(R u87 Z1051 87),Z2359,(R (R Z4121 u43 43) u107 107),(R u87 Z1051 87)⟩,⟨Z1370,Z2753,Z1370,Z1370⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1796 u97 97) u107 107),(R u64 (R u63 Z3266 63) 64),(R Z348 u79 79)⟩,⟨(R u15 Z778 15),Z2056,Z3830,(R u15 Z778 15)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2466,Z4163,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1427,Z2904,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z449 65),Z1867,Z3337,(R u65 Z449 65)⟩,⟨Z821,(R u98 Z2154 98),(R (R Z3929 u43 43) u107 107),Z821⟩,⟨Z1226,Z2594,Z1226,Z1226⟩,⟨Z1481,(R Z2963 u125 125),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1540,(R u127 Z3062 127),(R u65 Z128 65)⟩,⟨Z618,(R u98 Z1950 98),Z3575,Z618⟩,⟨(R Z967 u81 81),Z2315,Z4077,(R Z967 u81 81)⟩,⟨(R u82 Z1316 82),Z2693,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1656 u95 95) u128 128),Z3220,(R Z270 u2 2)⟩,⟨Z693,Z2018,Z3697,Z693⟩,⟨(R u87 Z1064 87),Z2369,Z4129,(R u87 Z1064 87)⟩,⟨(R Z1388 u95 95),Z2788,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z378,(R u98 Z1827 98),(R u64 (R u63 Z3270 63) 64),Z378⟩,⟨(R u15 Z782 15),Z2064,Z3866,(R u15 Z782 15)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2476,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1436,(R (R Z2910 u119 119) u128 128),Z1436,Z1436⟩⟩,⟨⟨Z459,Z1893,Z3395,Z459⟩,⟨(R Z825 u79 79),Z2166,Z3951,(R Z825 u79 79)⟩,⟨Z1235,(R Z2641 u119 119),Z1235,Z1235⟩,⟨(R (R Z1499 u95 95) u125 125),Z2994,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,Z3004,(R u65 Z25 65)⟩,⟨Z488,(R Z1903 u97 97),Z3462,Z488⟩,⟨(R u82 Z910 82),Z2267,Z4050,(R u82 Z910 82)⟩,⟨Z1267,Z2647,Z1267,Z1267⟩⟩,⟨⟨Z184,Z1547,Z3105,Z184⟩,⟨(R u15 Z634 15),(R (R Z1984 u47 47) u55 55),Z3596,(R u15 Z634 15)⟩,⟨(R u82 Z1009 82),Z2333,Z4112,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R Z323 u23 23),(R u98 Z1739 98),(R (R Z3225 u125 125) u128 128),(R Z323 u23 23)⟩,⟨Z722,Z2043,Z3741,Z722⟩,⟨(R u82 Z1109 82),Z2380,Z4137,(R u82 Z1109 82)⟩,⟨Z1400,(R Z2802 u114 114),Z1400,Z1400⟩⟩,⟨⟨Z405,(R u98 Z1839 98),Z3317,Z405⟩,⟨(R u15 Z787 15),Z2097,(R (R Z3907 u43 43) u107 107),(R u15 Z787 15)⟩,⟨(R u87 Z1215 87),(R Z2486 u128 128),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1441,Z2941,Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1530,(R Z3015 u114 114),(R u1 Z99 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1932 98),Z3467,(R (R Z564 u79 79) u107 107)⟩,⟨Z937,(R Z2271 u107 107),(R (R Z4068 u43 43) u107 107),Z937⟩,⟨(R Z1282 u81 81),Z2679,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1627 u31 31),Z3112,(R u65 Z231 65)⟩,⟨Z663,Z1993,Z3620,Z663⟩,⟨Z1023,Z2356,(R (R Z4118 u43 43) u107 107),Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z336 87),Z1778,(R u127 Z3258 127),(R u87 Z336 87)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2051,Z3806,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1121 82),Z2462,Z4157,(R u82 Z1121 82)⟩,⟨Z1424,Z2897,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z441 65),Z1854,Z3327,(R u65 Z441 65)⟩,⟨Z818,(R u98 Z2145 98),Z3917,Z818⟩,⟨Z1222,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1222,Z1222⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2959 u125 125),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1536,(R u127 Z3051 127),(R u65 Z125 65)⟩,⟨Z615,(R u98 Z1942 98),Z3560,Z615⟩,⟨Z951,(R (R Z2302 u47 47) u61 61),Z4074,Z951⟩,⟨(R Z1287 u81 81),Z2690,(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1649,(R Z3120 u128 128),(R u65 Z239 65)⟩,⟨(R Z667 u79 79),(R Z2009 u119 119),Z3642,(R Z667 u79 79)⟩,⟨(R u87 Z1053 87),Z2361,(R (R Z4122 u43 43) u107 107),(R u87 Z1053 87)⟩,⟨Z1371,Z2781,Z1371,Z1371⟩⟩,⟨⟨Z353,Z1799,(R u64 (R u63 Z3267 63) 64),Z353⟩,⟨(R u15 Z779 15),Z2057,Z3835,(R u15 Z779 15)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2468,Z4164,(R (R u87 Z1178 87) u119 119)⟩,⟨Z1429,(R (R Z2906 u119 119) u128 128),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z450 65),Z1880,Z3339,(R u65 Z450 65)⟩,⟨Z822,(R u98 Z2157 98),Z3931,Z822⟩,⟨Z1227,(R (R Z2615 u55 55) u59 59),Z1227,Z1227⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2964 u125 125),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1541,(R Z3068 u107 107),(R u65 Z130 65)⟩,⟨(R u15 Z621 15),Z1958,Z3578,(R u15 Z621 15)⟩,⟨(R u82 Z997 82),(R Z2323 u125 125),Z4078,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R Z2696 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1657 u95 95) u128 128),Z3221,(R Z296 u66 66)⟩,⟨Z694,Z2021,Z3704,Z694⟩,⟨(R u87 Z1065 87),Z2371,Z4131,(R u87 Z1065 87)⟩,⟨(R Z1389 u95 95),Z2793,(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨Z387,(R u98 Z1828 98),(R u64 (R u63 Z3271 63) 64),Z387⟩,⟨(R u15 Z783 15),Z2070,Z3875,(R u15 Z783 15)⟩,⟨Z1182,Z2479,Z1182,Z1182⟩,⟨Z1437,(R Z2911 u128 128),Z1437,Z1437⟩⟩,⟨⟨Z460,Z1894,Z3417,Z460⟩,⟨(R Z827 u79 79),Z2261,Z3952,(R Z827 u79 79)⟩,⟨Z1247,(R Z2642 u119 119),Z1247,Z1247⟩,⟨Z1500,Z2995,Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
