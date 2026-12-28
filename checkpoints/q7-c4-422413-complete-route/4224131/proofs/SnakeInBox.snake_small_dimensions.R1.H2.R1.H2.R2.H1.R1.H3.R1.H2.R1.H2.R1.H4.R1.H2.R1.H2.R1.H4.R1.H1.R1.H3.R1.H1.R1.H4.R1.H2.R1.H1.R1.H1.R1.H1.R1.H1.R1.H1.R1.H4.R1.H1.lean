import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2568614 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816351084699) (lf 134156727894194) (lf 90119)) (node (lf 5838675991) (lf 13758980235) (lf 3514795) (lf 5838675991)) (node (lf 1384489) (lf 119311441764505) (lf 3342691) (lf 1384489)) (node (lf 1466419) (lf 136904835915945) (lf 105565330604086) (lf 1466419))) (node (node (lf 11208417415) (lf 68723839311901) (lf 139104933028021) (lf 11208417415)) (node (lf 963870386017198214) (lf 5033746447) (lf 3211559) (lf 963870386017198214)) (node (lf 58827831861259) (lf 122060556288154) (lf 3375473) (lf 58827831861259)) (node (lf 133603213598867) (lf 130307900334251) (lf 128655746220096) (lf 133603213598867))) (node (node (lf 112160656171146) (lf 12953460897) (lf 14020102025498824900700) (lf 112160656171146)) (node (lf 51131384569883) (lf 14430150867) (lf 3506487) (lf 51131384569883)) (node (lf 1360113478899417126) (lf 194620672491619) (lf 3416479) (lf 1360113478899417126)) (node (lf 170427993604118) (lf 138554371817676) (lf 131956831289446) (lf 170427993604118))) (node (node (lf 7674638256168252850312) (lf 1646665) (lf 8658067577) (lf 7674638256168252850312)) (node (lf 1368103) (lf 16443449557) (lf 3490127) (lf 1368103)) (node (lf 35737416622097) (lf 8781695141208057757862) (lf 117657945423896) (lf 35737416622097)) (node (lf 12953395353) (lf 132507057856721) (lf 12953395353) (lf 12953395353)))) (node (node (node (lf 1204363) (lf 102816283967642) (lf 2007157) (lf 1204363)) (node (lf 47832446984211) (lf 6241755211) (lf 3244315) (lf 47832446984211)) (node (lf 7046832169) (lf 136903762026649) (lf 3178857) (lf 7046832169)) (node (lf 63225475784723) (lf 1080992019110232232) (lf 128655075131446) (lf 63225475784723))) (node (node (lf 92918464454791) (lf 139101174472891) (lf 1135041812513849524) (lf 92918464454791)) (node (lf 1946378259) (lf 1712209) (lf 3408175) (lf 1946378259)) (node (lf 129204361715851) (lf 1567303803253391388) (lf 3473779) (lf 129204361715851)) (node (lf 4094074901) (lf 1071986469458690218) (lf 138551351017536) (lf 4094074901))) (node (node (lf 3154239499) (lf 1679561) (lf 139104664527069) (lf 3154239499)) (node (lf 19193348118) (lf 14430134419) (lf 3522875) (lf 19193348118)) (node (lf 97318524510351) (lf 15705358563) (lf 3441023) (lf 97318524510351)) (node (lf 100617260679318) (lf 16040943847) (lf 136355146301546) (lf 100617260679318))) (node (node (lf 5570224147) (lf 14027399367) (lf 8658034753) (lf 5570224147)) (node (lf 30239724199943) (lf 1540279456911474758) (lf 3293523) (lf 30239724199943)) (node (lf 62126769446957) (lf 1908841) (lf 136349643374616) (lf 62126769446957)) (node (lf 1116992775226982552) (lf 1085498367650955440) (lf 1116992775226982552) (lf 1116992775226982552)))) (node (node (node (lf 1543626759) (lf 35738222026781) (lf 68727597867061) (lf 1543626759)) (node (lf 47832446984199) (lf 14832738507) (lf 3473695) (lf 47832446984199)) (node (lf 15637815465) (lf 14967087259) (lf 3441003) (lf 15637815465)) (node (lf 11289668611578937106450) (lf 58830516477995) (lf 105565599039546) (lf 11289668611578937106450))) (node (node (lf 5033385995) (lf 139101174472861) (lf 1693423836756607080) (lf 5033385995)) (node (lf 3959644171) (lf 132505178579089) (lf 3522863) (lf 3959644171)) (node (lf 128655344099466) (lf 14832738461) (lf 3375481) (lf 128655344099466)) (node (lf 16443154611) (lf 1941613) (lf 136353804124246) (lf 16443154611))) (node (node (lf 122887) (lf 1630279) (lf 139104597410012) (lf 122887)) (node (lf 88521223381137) (lf 5973385299) (lf 3522881) (lf 88521223381137)) (node (lf 1071953480082866318) (lf 57731273482279) (lf 95667175669776) (lf 1071953480082866318)) (node (lf 12953510057) (lf 1974385) (lf 138554572243056) (lf 12953510057))) (node (node (lf 10403111059) (lf 14564335817) (lf 3195139) (lf 10403111059)) (node (lf 10847144907794660253702) (lf 999917878962176198) (lf 3490135) (lf 10847144907794660253702)) (node (lf 132503030849705) (lf 66527500754985) (lf 1277980) (lf 132503030849705)) (node (lf 33539064422427) (lf 63228563054643) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 4764917767) (lf 68723570860061) (lf 136905641320629) (lf 4764917767)) (node (lf 118209782145171) (lf 14027432077) (lf 3227941) (lf 118209782145171)) (node (lf 58827026571307) (lf 14967005387) (lf 3178861) (lf 58827026571307)) (node (lf 133603213615283) (lf 1630361895557480490) (lf 131953878499386) (lf 133603213615283))) (node (node (lf 11476885643) (lf 175930450911292) (lf 16712114393) (lf 11476885643)) (node (lf 12550643867) (lf 63227623530515) (lf 3359031) (lf 12550643867)) (node (lf 1433647) (lf 1135028616360984732) (lf 3187075) (lf 1433647)) (node (lf 1499191) (lf 139104396091627) (lf 1982578) (lf 1499191))) (node (node (lf 79174434898054) (lf 127008023060679) (lf 1139544861982818492) (lf 79174434898054)) (node (lf 88521156264080) (lf 14564368595) (lf 3293509) (lf 88521156264080)) (node (lf 35737416622125) (lf 1612345298024710182) (lf 126453501706256) (lf 35737416622125)) (node (lf 16711606425) (lf 13577380161132188794928) (lf 16711606425) (lf 16711606425))) (node (node (lf 14161436819) (lf 7181279307) (lf 3326211) (lf 14161436819)) (node (lf 100617059360903) (lf 1777753) (lf 3318163) (lf 100617059360903)) (node (lf 106114751733905) (lf 136905372803303) (lf 105564793733166) (lf 106114751733905)) (node (lf 1414162721943142426) (lf 1666395090623021106) (lf 1414162721943142426) (lf 1414162721943142426))))) (node (node (node (node (lf 141838208024582) (lf 103366643826858) (lf 134156727763122) (lf 141838208024582)) (node (lf 47832447000599) (lf 15772246155) (lf 3547567) (lf 47832447000599)) (node (lf 3288670247) (lf 136903762043081) (lf 3424615) (lf 3288670247)) (node (lf 32439284441139) (lf 136905372803273) (lf 117659958689846) (lf 32439284441139))) (node (node (lf 13355901063) (lf 68723570745373) (lf 139104664330421) (lf 13355901063)) (node (lf 1261056275853262868) (lf 183623811153934) (lf 3309863) (lf 1261056275853262868)) (node (lf 10994736881380184383498) (lf 120960373571738) (lf 3482023) (lf 10994736881380184383498)) (node (lf 837769598330101906) (lf 130307900137643) (lf 131954281152576) (lf 837769598330101906))) (node (node (lf 1171471) (lf 106115489988768) (lf 14020102025498824900668) (lf 1171471)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 3522871) (lf 8117414157133615939724)) (node (lf 1360113478899417102) (lf 194621209362531) (lf 3359103) (lf 1360113478899417102)) (node (lf 1396146124410372118) (lf 16175194347) (lf 136354877866086) (lf 1396146124410372118))) (node (node (lf 1812111379) (lf 5973286983) (lf 8658067569) (lf 1812111379)) (node (lf 30239724216359) (lf 16443482325) (lf 3539279) (lf 30239724216359)) (node (lf 62126769446959) (lf 1044962122311188646) (lf 1245208) (lf 62126769446959)) (node (lf 16711688361) (lf 1085498367919587536) (lf 16711688361) (lf 16711688361)))) (node (node (node (lf 9799024774) (lf 1548349) (lf 68727597867123) (lf 9799024774)) (node (lf 3691175943) (lf 7315497035) (lf 3359007) (lf 3691175943)) (node (lf 1384615) (lf 136903761928345) (lf 3309929) (lf 1384615)) (node (lf 32439284424723) (lf 1117020816129196200) (lf 131953610063926) (lf 32439284424723))) (node (node (lf 1812062219) (lf 139100906021045) (lf 1135043461982617780) (lf 1812062219)) (node (lf 1946378251) (lf 7583965261) (lf 3440943) (lf 1946378251)) (node (lf 129205167022219) (lf 16980353237) (lf 3539315) (lf 129205167022219)) (node (lf 7852236853) (lf 1071986469458493610) (lf 1753174) (lf 7852236853))) (node (node (lf 122891) (lf 1745097) (lf 139104664527037) (lf 122891)) (node (lf 19193348110) (lf 133605092909203) (lf 3350935) (lf 19193348110)) (node (lf 131403384971407) (lf 16242229475) (lf 3473791) (lf 131403384971407)) (node (lf 12953510069) (lf 16040943791) (lf 138554169589866) (lf 12953510069))) (node (node (lf 3422773267) (lf 14564270279) (lf 8657969217) (lf 3422773267)) (node (lf 56628540203047) (lf 1540279456911474710) (lf 3342675) (lf 56628540203047)) (node (lf 62126769446953) (lf 66528037642343) (lf 138548666662936) (lf 62126769446953)) (node (lf 1531963) (lf 1085497268139327664) (lf 1531963) (lf 1531963)))) (node (node (node (lf 2617368583) (lf 68723839311931) (lf 13724936103172250435636) (lf 2617368583)) (node (lf 118207768879251) (lf 15906480331) (lf 3490079) (lf 118207768879251)) (node (lf 1384585) (lf 14832787659) (lf 3457387) (lf 1384585)) (node (lf 11289920815357093109778) (lf 1630362445917470794) (lf 1523770) (lf 11289920815357093109778))) (node (node (lf 11476770955) (lf 1581121) (lf 1693423836756607064) (lf 11476770955)) (node (lf 10404224881745549475850) (lf 132505178546321) (lf 3162419) (lf 10404224881745549475850)) (node (lf 3288703019) (lf 16980353181) (lf 3424633) (lf 3288703019)) (node (lf 1548469) (lf 68727060930667) (lf 1884262) (lf 1548469))) (node (node (lf 3154239495) (lf 6912811079) (lf 139104597409980) (lf 3154239495)) (node (lf 106113677893785) (lf 6241820755) (lf 3547567) (lf 106113677893785)) (node (lf 1071953480082833550) (lf 1612345848116297798) (lf 100065222246416) (lf 1071953480082833550)) (node (lf 16711688375) (lf 62129722695729) (lf 138555109113976) (lf 16711688375))) (node (node (lf 12013723795) (lf 15638077641) (lf 3227907) (lf 12013723795)) (node (lf 10847144912192706764806) (lf 999917878962176150) (lf 3539287) (lf 10847144912192706764806)) (node (lf 106114751783057) (lf 66528037642281) (lf 126454307012636) (lf 106114751783057)) (node (lf 32439015923739) (lf 1666395641519816786) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 10134610055) (lf 35738221977629) (lf 139104664576213) (lf 10134610055)) (node (lf 118209782145159) (lf 15906611405) (lf 3309861) (lf 118209782145159)) (node (lf 32438747488267) (lf 14967005339) (lf 3244397) (lf 32438747488267)) (node (lf 102816619585683) (lf 131407546245323) (lf 138550948364346) (lf 102816619585683))) (node (node (lf 13624369291) (lf 1441222253865304112) (lf 136905574121688) (lf 13624369291)) (node (lf 12550627475) (lf 63227757748243) (lf 3408183) (lf 12550627475)) (node (lf 26941189349415) (lf 1827031) (lf 3219847) (lf 26941189349415)) (node (lf 30239992635415) (lf 132507057873101) (lf 2031736) (lf 30239992635415))) (node (node (lf 114909770817679) (lf 118210990497927) (lf 3129472) (lf 114909770817679)) (node (lf 160532187676712) (lf 14832804051) (lf 3342661) (lf 160532187676712)) (node (lf 62125695688749) (lf 128108608643239) (lf 131951059927056) (lf 62125695688749)) (node (lf 12953493657) (lf 13577380161131920359472) (lf 12953493657) (lf 12953493657))) (node (node (lf 1237015) (lf 7181262859) (lf 3350935) (lf 1237015)) (node (lf 127005338427527) (lf 66526426882133) (lf 3514795) (lf 127005338427527)) (node (lf 132504104607913) (lf 132506789404873) (lf 1425454) (lf 132504104607913)) (node (lf 103916399648939) (lf 134706483716275) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 103366643826842) (lf 1099011914909499570) (lf 1138823)) (node (lf 3691175955) (lf 128656552321162) (lf 3383707) (lf 3691175955)) (node (lf 7046766631) (lf 119311441666201) (lf 3457383) (lf 7046766631)) (node (lf 63225610018867) (lf 136905372803241) (lf 1490998) (lf 63225610018867))) (node (node (lf 13356032135) (lf 106115557187765) (lf 1135043461982863540) (lf 13356032135)) (node (lf 1261056275853262856) (lf 183623811121166) (lf 3162411) (lf 1261056275853262856)) (node (lf 102816082649227) (lf 122059885199514) (lf 3391859) (lf 102816082649227)) (node (lf 1089971177462849682) (lf 131407411765419) (lf 133053792796736) (lf 1089971177462849682))) (node (node (lf 139279) (lf 696397) (lf 14020102025498824769596) (lf 139279)) (node (lf 1812127759) (lf 16309199059) (lf 3391803) (lf 1812127759)) (node (lf 1360113478899384334) (lf 194621209395299) (lf 3383707) (lf 1360113478899384334)) (node (lf 12282388631) (lf 16175194343) (lf 138553901154406) (lf 12282388631))) (node (node (lf 1812127763) (lf 7047028807) (lf 8658067521) (lf 1812127763)) (node (lf 56628003282983) (lf 1761367) (lf 3162451) (lf 56628003282983)) (node (lf 62125695688721) (lf 1071984270166769830) (lf 126454038577176) (lf 62125695688721)) (node (lf 16711688345) (lf 1085498367919587504) (lf 16711688345) (lf 16711688345)))) (node (node (node (lf 1105927) (lf 35738222026805) (lf 66528306159701) (lf 1105927)) (node (lf 5838659591) (lf 7315628109) (lf 3408159) (lf 5838659591)) (node (lf 15637749927) (lf 1117012018828214424) (lf 3342697) (lf 15637749927)) (node (lf 63225878470707) (lf 1117024664621220008) (lf 136351656640566) (lf 63225878470707))) (node (node (lf 5033287691) (lf 139100906021021) (lf 2039929) (lf 5033287691)) (node (lf 3959660571) (lf 7583965257) (lf 3457327) (lf 3959660571)) (node (lf 102266259726474) (lf 14832803997) (lf 3342709) (lf 102266259726474)) (node (lf 1482931) (lf 1062978719843958954) (lf 126458199326806) (lf 1482931))) (node (node (lf 3154239499) (lf 1745101) (lf 139104664395965) (lf 3154239499)) (node (lf 19193315342) (lf 16309182611) (lf 3375425) (lf 19193315342)) (node (lf 792729753094504590) (lf 16242262243) (lf 3506559) (lf 792729753094504590)) (node (lf 12282405017) (lf 16040911023) (lf 133057014022256) (lf 12282405017))) (node (node (lf 5570256915) (lf 15638012103) (lf 3162371) (lf 5570256915)) (node (lf 56628003266567) (lf 1540279456911376406) (lf 3424599) (lf 56628003266567)) (node (lf 62126769446929) (lf 62129454243881) (lf 100066027552796) (lf 62126769446929)) (node (lf 33539064487979) (lf 1990771) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 4764852231) (lf 68723570860085) (lf 139104933028083) (lf 4764852231)) (node (lf 100615582834823) (lf 14832771277) (lf 3522847) (lf 100615582834823)) (node (lf 1908905) (lf 14832787611) (lf 3506539) (lf 1908905)) (node (lf 102816619602099) (lf 1630362445917470762) (lf 126456320278586) (lf 102816619602099))) (node (node (lf 10403045515) (lf 175926223011888) (lf 1693423836756508760) (lf 10403045515)) (node (lf 10537361555) (lf 114912656949392) (lf 3277107) (lf 10537361555)) (node (lf 4094042157) (lf 139103053717661) (lf 3449251) (lf 4094042157)) (node (lf 2007221) (lf 13429734148749316948012) (lf 1917034) (lf 2007221))) (node (node (lf 385039) (lf 6912925767) (lf 139104597278908) (lf 385039)) (node (lf 106113677893777) (lf 7852433491) (lf 3178821) (lf 106113677893777)) (node (lf 1071952929991475342) (lf 1612345848116297766) (lf 105562780467216) (lf 1071952929991475342)) (node (lf 12282306713) (lf 13577380161132188991568) (lf 12282306713) (lf 12282306713))) (node (node (lf 12013756563) (lf 15638143177) (lf 3260675) (lf 12013756563)) (node (lf 100617059377319) (lf 999917878962077846) (lf 3244381) (lf 100617059377319)) (node (lf 132504104607919) (lf 13282160193960348811304) (lf 131951865233436) (lf 132504104607919)) (node (lf 1414163272303001642) (lf 1666395641519816754) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 11208351879) (lf 68723839311925) (lf 139104664576181) (lf 11208351879)) (node (lf 819738705199775878) (lf 14832738445) (lf 3326245) (lf 819738705199775878)) (node (lf 58827831894059) (lf 122060556353738) (lf 3342701) (lf 58827831894059)) (node (lf 133603213631667) (lf 131407546245291) (lf 1572928) (lf 133603213631667))) (node (node (lf 13624500363) (lf 175930450911280) (lf 2072701) (lf 13624500363)) (node (lf 12550627467) (lf 1522263958689046546) (lf 3424567) (lf 12550627467)) (node (lf 26941189349391) (lf 1859683) (lf 3375485) (lf 26941189349391)) (node (lf 170427993702438) (lf 139104396091597) (lf 2064508) (lf 170427993702438))) (node (node (lf 6493974569610265067656) (lf 126458200129735) (lf 1958111) (lf 6493974569610265067656)) (node (lf 1482921) (lf 16443416787) (lf 3244363) (lf 1482921)) (node (lf 35737416622121) (lf 1071984270166999238) (lf 100065759117336) (lf 35737416622121)) (node (lf 16711688373) (lf 132507192107185) (lf 16711688373) (lf 16711688373))) (node (node (lf 1677910035) (lf 1486246156249423882) (lf 3449251) (lf 1677910035)) (node (lf 819750800968704134) (lf 66526426882073) (lf 3162467) (lf 819750800968704134)) (node (lf 132503030800529) (lf 132506789404841) (lf 131953073193006) (lf 132503030800529)) (node (lf 103916399648923) (lf 134706483585203) (lf 103916399648923) (lf 103916399648923))))) (node (node (node (node (lf 1204359) (lf 103366643761306) (lf 133605831098546) (lf 1204359)) (node (lf 5838659603) (lf 5436448843) (lf 3490073) (lf 5838659603)) (node (lf 3288670217) (lf 136903762043033) (lf 3539303) (lf 3288670217)) (node (lf 63225878454323) (lf 136904835670185) (lf 126456051843126) (lf 63225878454323))) (node (node (lf 7305658333200028598407) (lf 106115557187741) (lf 1117027414004367540) (lf 7305658333200028598407)) (node (lf 1269787) (lf 183623408467982) (lf 3309867) (lf 1269787)) (node (lf 129205167055019) (lf 1810525) (lf 3424627) (lf 129205167055019)) (node (lf 4094074931) (lf 1071986469458690250) (lf 136352327729216) (lf 4094074931))) (node (node (lf 3154255887) (lf 178126521466952) (lf 14020102025498287898684) (lf 3154255887)) (node (lf 157231907782670) (lf 16309215443) (lf 3473723) (lf 157231907782670)) (node (lf 1360112928808026126) (lf 133606435250403) (lf 3408255) (lf 1360112928808026126)) (node (lf 12282290327) (lf 16175194287) (lf 131957099724906) (lf 12282290327))) (node (node (lf 3422740499) (lf 7047159881) (lf 8658034801) (lf 3422740499)) (node (lf 56628540153895) (lf 48934106587159) (lf 3277139) (lf 56628540153895)) (node (lf 35737416605713) (lf 1071983720075411622) (lf 131951596797976) (lf 35737416605713)) (node (lf 16711491737) (lf 1085498367919390896) (lf 16711491737) (lf 16711491737)))) (node (node (node (lf 1006706695) (lf 35738222026797) (lf 66528306159669) (lf 1006706695)) (node (lf 5838921751) (lf 14027432139) (lf 3440927) (lf 5838921751)) (node (lf 1450153) (lf 14967087315) (lf 3391851) (lf 1450153)) (node (lf 63225610002451) (lf 1925227) (lf 138550679928886) (lf 63225610002451))) (node (node (lf 2885902347) (lf 139101174472885) (lf 13872528070710125199448) (lf 2885902347)) (node (lf 3959644179) (lf 7583965201) (lf 3506479) (lf 3959644179)) (node (lf 128654538793098) (lf 16980353229) (lf 3252619) (lf 128654538793098)) (node (lf 12685058227) (lf 1071985919098699946) (lf 131955757547606) (lf 12685058227))) (node (node (lf 3154239495) (lf 14228750536) (lf 139104127525053) (lf 3154239495)) (node (lf 157231907782670) (lf 1089988771796639890) (lf 3408193) (lf 157231907782670)) (node (lf 1071953480082866342) (lf 1892455) (lf 3539327) (lf 1071953480082866342)) (node (lf 16711606453) (lf 1080995317913796782) (lf 136355548954736) (lf 16711606453))) (node (node (lf 5570453523) (lf 13490512009) (lf 3187075) (lf 5570453523)) (node (lf 10846928735012546469894) (lf 1540278906820018198) (lf 3473751) (lf 10846928735012546469894)) (node (lf 106114751783081) (lf 66527500755017) (lf 105563585773596) (lf 106114751783081)) (node (lf 33539064487963) (lf 64329148424243) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 2617434119) (lf 68723570860077) (lf 136905641320661) (lf 2617434119)) (node (lf 118207768879239) (lf 15906513101) (lf 3178789) (lf 118207768879239)) (node (lf 1400875) (lf 14832722075) (lf 3539307) (lf 1400875)) (node (lf 133602945179827) (lf 1630362445917274154) (lf 128655343566906) (lf 133602945179827))) (node (node (lf 11476787339) (lf 1441222253865304112) (lf 136905641238745) (lf 11476787339)) (node (lf 10537361547) (lf 1728595) (lf 3309875) (lf 10537361547)) (node (lf 7315267629) (lf 139103053652125) (lf 3539321) (lf 7315267629)) (node (lf 16443220149) (lf 13429788193594314162220) (lf 1966192) (lf 16443220149))) (node (node (lf 96216999387271) (lf 6912794631) (lf 139104060407996) (lf 96216999387271)) (node (lf 106113677861009) (lf 6241853525) (lf 3227973) (lf 106113677861009)) (node (lf 1450033) (lf 1612345848116068390) (lf 1179664) (lf 1450033)) (node (lf 16711606441) (lf 13577380161132188991536) (lf 16711606441) (lf 16711606441))) (node (node (lf 14161240211) (lf 1663051) (lf 3293443) (lf 14161240211)) (node (lf 127005338443943) (lf 999917328870719638) (lf 3342685) (lf 127005338443943)) (node (lf 132503030849681) (lf 13282196226605859799080) (lf 138548935098396) (lf 132503030849681)) (node (lf 1414163272303001626) (lf 1666395641519685682) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 13355835527) (lf 68723839311917) (lf 139104933028053) (lf 13355835527)) (node (lf 963870386017198226) (lf 5436399631) (lf 3162407) (lf 963870386017198226)) (node (lf 58827026554891) (lf 122060556353690) (lf 3285391) (lf 58827026554891)) (node (lf 133602945163411) (lf 130307900334283) (lf 126456722931776) (lf 133602945163411))) (node (node (lf 86321394720907) (lf 12953559201) (lf 68727329366077) (lf 86321394720907)) (node (lf 837755303000948874) (lf 1522279351851835410) (lf 3473719) (lf 837755303000948874)) (node (lf 26941189316623) (lf 63229100089443) (lf 3391869) (lf 26941189316623)) (node (lf 170427993702422) (lf 131957302051020) (lf 128658296356966) (lf 170427993702422))) (node (node (lf 7674638247921714299016) (lf 126457260597382) (lf 1949918) (lf 7674638247921714299016)) (node (lf 1474728) (lf 14832836821) (lf 3457359) (lf 1474728)) (node (lf 62125695688745) (lf 1071984270166999206) (lf 105563317338136) (lf 62125695688745)) (node (lf 16711590041) (lf 132507191877809) (lf 16711590041) (lf 16711590041))) (node (node (lf 3691192343) (lf 15772262603) (lf 3482023) (lf 3691192343)) (node (lf 1035927981128999046) (lf 136903762043093) (lf 3309923) (lf 1035927981128999046)) (node (lf 864788446912512144) (lf 136904835915977) (lf 102266795671606) (lf 864788446912512144)) (node (lf 103916399583387) (lf 134156727894226) (lf 103916399583387) (lf 103916399583387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e22eac2c705e1 0x15520b6c16502da 0x5b60b6855102c6 0x122a2a8c271049d) (w 0xdac2dd448b8a8a 0x151426645798b66 0x134624184d08baf 0x29c10245d9847a)) (q (w 0x14ce29a85328bb7 0x10ba182c305049d 0x150c22d45dd86d6 0x15142984485890a) (w 0x17862a285428bbf 0xd64282c47f0a09 0x17862f085308bc7 0x148225cc5df0971))) (q (q (w 0x12522a2c5430a8a 0x3ac0a045df8906 0x179e05382068bcb 0x116a2f4c1630479) (w 0x120c2a745eb8a9a 0x124224ac49508b6 0x7222f6c4ad0a46 0xbd22f7c35901c2)) (q (w 0x4740a145f1812e 0x17d60d0800a8be7 0x8da259c5390965 0x6d421542378426) (w 0x9a413882f48bef 0x176e10585da8bf3 0x16722fdc1ad0345 0xee41f145fd81a6)))) (q (q (q (w 0x13d429784d68bff 0xe9a27ac329048e 0x76c06f46018772 0x137e29184de8c07) (w 0x12bc270c4fb09c1 0x11f623e84bc895f 0x12f629f8541099d 0x2d605a80b70015)) (q (w 0x116a05bc4650b79 0x78430144cf8a92 0xc0618083048a93 0x702182c47f0959) (w 0x1204260447f8972 0x13b2302c4930382 0x181e24784ed8a6a 0x11f4247460985da))) (q (q (w 0x12b4291854a8c17 0x18360a284ad88b6 0x93a258c4830961 0x1204249460f865e) (w 0x31e30480c68903 0x11ee06d847b0939 0xbca249c2290409 0x1054200449d8592)) (q (w 0x184e20a843a8c23 0x16ea30ac4df0921 0x119c2dd461788c2 0x167423485ba8c33) (w 0x187630480cc8c37 0x116c11d85d70a85 0x175e1b583568a87 0x33230fc33f0b69))))) (q (q (q (q (w 0xe2a310c1450bda 0x188e1f383e504e6 0x18962ca80ad0ae5 0x3322a6c4fb0a99) (w 0x18642db4627892a 0x18a60b0823c8c33 0x362293c5350a4d 0xa5c1e0462b8172)) (q (w 0x454316c3e907ca 0x5fe087817e8c5f 0x10d2318c1810405 0x6cc10246338a62) (w 0x14e42364635835a 0x36c00184970c6f 0x18ee08c811f0c73 0x51a292c5410a49))) (q (q (w 0x3841ac463d823a 0x11bc23680028c7f 0x11be20583f688db 0x12e60e084b90869) (w 0x1314320c5410951 0x190e16d8338898b 0x1322322c20b0471 0x3ac1ac44838906)) (q (w 0x191e1dc83a88993 0x1142324c18d0b25 0xcac307464b8772 0xc92327c31d0c9b) (w 0x81a164c0bb0592 0x102422a4651862a 0x195605d831e8ca7 0x1142289c5230a25)))) (q (q (q (w 0x143a291c457036e 0x196625d86578a82 0x7d232dc2dd059d 0xdec1f1465d8906) (w 0x198607083608cbf 0x6f2287c6410a1d 0xb8c22b464181d6 0x139629c84e48cc7)) (q (w 0x156a332c22908a9 0x4e40b1857d02c2 0x15f61d9844682c3 0x140a333c3b307b1) (w 0x11fc21845038a6a 0x14d616f824e88ff 0xa12334c2930509 0xbf4219466b8076))) (q (q (w 0x167c19f85a08cdb 0x10ec08a83888cdf 0x19c618281428713 0x1352339c1b30485) (w 0x135612380030c6e 0x18de1e683cb0691 0x19d60c1818b0c71 0x19de121810f03d1)) (q (w 0x114233cc19d0391 0xe1c21d467b85c2 0x19f616382f2870f 0xffa2f8c3010be1) (w 0x45421d467f85c6 0xbdc13582f28d03 0xa5414e805e8d07 0xc94148831e853b)))))) (q (q (q (q (q (w 0x1a1e04080c88d0b 0x10ca344c19d080d 0x102c2f0c45b0bc2 0x9cc13483648d17) (w 0xc7c335831c8d1b 0x6fc30580cc8cd7 0x119411082388d1f 0x6c41fe84268d23)) (q (w 0xe640f983f887fb 0x1a4e0bd83e483e7 0x3221c9c3b30725 0x6742004695815a) (w 0x1a6614183ae8d2f 0x32234dc60b037d 0x13c2304c08f0c12 0x1536176845b0a9a))) (q (q (w 0x151a34ec54708b5 0x14fe22d853f0a82 0x136c12345418882 0x151e29e844289b7) (w 0x84c11c84bd088d 0x12f61f0843a888f 0x153a278c4fb09e1 0x7e622d81f90906)) (q (w 0x130a34fc25f05e1 0x6fc2a784c389a6 0x8c17944d388b6 0x1a7e34f802385e2) (w 0x116a350c08f0191 0xdac1a945458a8a 0x135e26b82468d47 0x1142352c3790875)))) (q (q (q (w 0x136412346a7882a 0x136613f831c848f 0xffc20381b10855 0xd6408283768d53) (w 0x152c22d410586a6 0x1aae1e1845e8a97 0x6fa356c0bd0649 0x89c10246af811e)) (q (w 0x1ace1bc83e28d63 0x177235ac0450195 0x11dc00145dd88ce 0x11e623c800288ef) (w 0xa238c4710005 0x11d4001447388e6 0x11d624b80da8007 0x36a24bc49901b5))) (q (q (w 0x153c22d40db8936 0x121e27d848688b7 0x127a24cc53909f9 0x14e4252449b8a72) (w 0x11c629d8470893f 0x125a239c52f08e5 0x14bc26b44978a5e 0xe28f8002894b)) (q (w 0x11da26bc4f909d1 0x13e4123447789f2 0x11e62658478848f 0x8da1fec2dd07f9) (w 0x84411c423788ca 0x13a601c812e8997 0x2403b812f0411 0x13ee24284cc89f3))))) (q (q (q (q (w 0x12da1ecc54507b1 0xb6c33f44b788ee 0x100416e840689fb 0x14be1e2845e8a3f) (w 0x8f210fc21f08f5 0x11e4275453989f6 0x153e11484568a77 0xc7a1ecc3b307b1)) (q (w 0x32233fc0a7056e 0x37a35bc5eb0902 0x1aee0ee86b983c6 0xbd235ec4fb0471) (w 0x7400546bf80f6 0x1b0e20483f28d83 0x1432285c2470a15 0x14941f946c588f2))) (q (q (w 0x95402280c68d8f 0x1b261df8450818f 0xc72365c41f08a1 0x1a82366c2b704ee) (w 0xadc17946cf814e 0x115c0db84268da3 0xcdc12741b788a2 0x11ec28e4337866a)) (q (w 0x19ee16f867a8da7 0xed2220c3b30881 0x9cc1f243b58a36 0xb0c1ff46d587ce) (w 0x107420042c38836 0xeec13f83a68daf 0x17fe1e185fe8777 0x117a36cc33b0a5d)))) (q (q (q (w 0x102c22046db8676 0x1b761e4845e8883 0x1b7e1b3826d06bd 0x812370c229040d) (w 0x6bc0d246e38172 0x17fa372c209040e 0x13e2373c27104ea 0x13a410244f980f2)) (q (w 0x1b4603d86d08dd3 0xc82375c2770641 0xb3c0048077050a 0xcb412746ed8cd6) (w 0x9407e432d8662 0x93a012c35f06ba 0x93a17fc30305fe 0x1542184c30b0612))) (q (q (w 0x1b72198c2df052a 0x84c11c45518676 0x42c0e380fc8dbb 0x8617a83630042) (w 0x8207ec23108ad 0x1d40d2402184b2 0xd2a377c203040e 0x149c1f946f18792)) (q (w 0xda41ab46f3899e 0x43c1f243578876 0xee41e186f5870a 0x1be616684068def) (w 0x1bee14d82930639 0xbfa37ec32f0d4d 0x1bfe163833b0df6 0x100a14ac295049d))))))) (q (q (q (q (q (q (w 0x1bf2380c4190332 0x8e237ec2ff0dfe 0xef435346ff843a 0xb1432686a7849e) (w 0x1c16002809c8e07 0x1b2e32686cb049d 0x1112383c3fd08b1 0x8bc06f44458816)) (q (w 0x5a40b5847a8e13 0xdc407383548e17 0x1c3604780cc81cf 0x93a20bc41707fd) (w 0x1b9e1dc86e70cf6 0x1a4a387c10f07d1 0x12d40c8471186fa 0x9341de81b68e27))) (q (q (w 0x1c5612683be836f 0x114a38bc07f0d1d 0x138428a4719883a 0x1c6e26181c08a2b) (w 0x19aa38ec1e30e11 0x45c1ca471f85b2 0x1c8e09282068e43 0x1c9605780b108f1)) (q (w 0x1c9e0ac815d08e9 0x36a394c20d0471 0x822395c15902ba 0x81a396c207035e) (w 0xb641ff472f8172 0x15c0a9473185c2 0xc8403b831c8e67 0x1876040861c8e6b)))) (q (q (q (w 0x81239bc1990405 0x106420047398342 0x89406f44198332 0x81c03a82028e77) (w 0x1cfe326831e8e7b 0xad23a0c3930b79 0xb6c14a428f851e 0x97a14ac3250642)) (q (w 0x97e17b82f304d6 0x101a3a1c2c7080d 0x1d1616383ff0362 0xb1c3a281a3080d) (w 0x1d2609286e48e8f 0x1d2e2c9811d0b69 0x81c10482250349 0x131626281f48e9b))) (q (q (w 0x16ea3a7c259049d 0x39431c47518bba 0x14941fb40e581da 0x1d5625881408ea7) (w 0x51a3abc18d0379 0x7c1b344c5898a 0x10dc2284367803a 0xb3c16d83208eb3)) (q (w 0xb6c167475b8d5a 0xb6e07585b2859f 0x8560c1821503e9 0xf8a3aec33f07e9) (w 0x7ec1d643e38706 0xc4e22884530626 0xc82328c44f0ca1 0x117a1d7c3af08ba))))) (q (q (q (q (w 0xeba18cc39b0632 0xe6e328845503fa 0x7ec22f830f08a9 0xc4c18c839b073a) (w 0x10041ff80790bf6 0x9541524313882a 0xe6e02a86268633 0x37a1d7c2db0b09)) (q (w 0x19042bd465183ce 0xba427984c30b0a 0x166405685748c83 0x1d7e05685708aeb) (w 0xffa3b0c08f0d1d 0x197422d4763858e 0x1b023b2c2130cbb 0x1cf40a8814f006a))) (q (q (w 0xb8c21346c1840e 0x722171c45708a6 0x17da04ac0f9012a 0xd7a28fc4010a3e) (w 0x6cc1014347868e 0x43c085814e8bef 0x198e33184268e7b 0x4bc14d83c7077d)) (q (w 0x17da3b3c45508a6 0x42c0a645f7835a 0x198c2124769821e 0x198e31b8400884b) (w 0x97a3b5c3b907c9 0x1a14142476d8596 0x3e40e44285864a 0x1dc61e483648edf)))) (q (q (q (w 0x1dce31a81a50409 0x1dd61e183c50691 0x161a3bbc41508a5 0xa640204779867e) (w 0xefa02ec05d00c2 0x114c09382998536 0x6d42fb829b88aa 0x1ce403b84028ef7)) (q (w 0x114c14c84548e73 0x1dea3bfc1b50efb 0x8c04e477b844a 0x193422b478185e6) (w 0x92c12682b48f07 0x54c01b81308f0b 0x43c085873d006f 0xf5e1b583d68f0f))) (q (q (w 0x197a397c22d0e5d 0xf141f2465f878a 0xccc06c478986f2 0xee01d80be8f17) (w 0x2fe210822b08a5 0x114a3c6c64d08a9 0x1084228478f8772 0x1e4e0d984548f23)) (q (w 0xe523cac2b3049d 0xe041af4797823a 0x35401980408703 0x924137806100be) (w 0x10630b85bc8067 0x152a02fc0b70b39 0x1572030c33f0bc6 0x158a05bc58d05fa)))))) (q (q (q (q (q (w 0x16ac137c5bb05fa 0xbc4136869e8bc7 0x185e1e5845e84db 0x54a3ccc33b05e9) (w 0x37a086c111021a 0xf3422f479b81ee 0x175619d85d48f3b 0x1aca1ddc3c30775)) (q (w 0xf1438846b3878a 0x199e23186668e23 0x15f2222c4610889 0xf0c3b5457d88c6) (w 0x26e04d876e8ed7 0x1a2a37fc4610dfd 0x1c050468b88c2 0x68439c409f813e))) (q (q (w 0x110623384408143 0x17a239cc0090e91 0x11943b2474988d6 0x1dbe19f83548ecb) (w 0xf0201bc037029d 0x3840a943c18492 0xf041c5479f8086 0xd7c36f838c8717)) (q (w 0xe9c01e812c871b 0xabc2ab412d8752 0x16fc1b585c88783 0x1e8619984548dbf) (w 0x10a23d1c19501bd 0x102c2e6442985ba 0x102c2c647a58ba2 0x1ea61b584308f4f)))) (q (q (q (w 0x1eae09383cb0d81 0x11e23d6c2c70045 0xc82054c0ab0152 0x2f410440ab8172) (w 0xa0e14186ac8f5f 0x9dc1d586f10759 0xbdc1358534875b 0xabc333426b85e6)) (q (w 0xb8c38a842685ef 0xe2c31644278efa 0x118429f84448717 0xbf404184b8888b) (w 0x14d60c681be8973 0x37a29fc73d01bd 0x1bc60e7866783ae 0x6f2115c22b0409))) (q (q (w 0xcfc07587970cb2 0xf140124659831a 0x1c561148202804b 0xddc14582d50a15) (w 0xfe41fa82650212 0x5041aa83590732 0xc1419f811d0cb2 0x149425f85130a0a)) (q (w 0x3ac0c681bd0976 0x142e1e186468977 0x1582323c3790049 0x16222b0c08f00fe) (w 0x54232cc57f023a 0x3fc002801d0262 0x15740408582803b 0x3ac3ab40ff8ac2))))) (q (q (q (q (w 0x50c25782a28263 0xec413b839682a3 0x160e3aa845a8ac3 0xb1c342826b063d) (w 0x9c42ea473d8676 0x118c2a545d584d2 0x1ec602a82a68eab 0x1b5a3d9c08f0381)) (q (w 0x62c0e146d78332 0x17c210861a8f6b 0x1ee602a80cc8f6f 0x16aa3ddc07f0ac5) (w 0x5b42d147bd811e 0xecc3cb416182c2 0x1efe0ce840282db 0xd0a10fc21d043d))) (q (q (w 0x5c07844ff89fe 0xd7c086838c81e3 0x1f062898394821b 0xe023e1c0b108d9) (w 0x125c1da40f781ee 0xecc3e087548703 0x119410986bc876b 0x1d560ba8242892f)) (q (w 0x11b23e2c3c708bd 0xdf43b547c78116 0x113c36a864c8f93 0x104e16a84128f97) (w 0x7da3e6c49b08e9 0x105422a47cf815a 0x1f4e224843a8fa3 0x1e1a3eac0ad0d69)))) (q (q (q (w 0x1dae08a83c70ed6 0x10243d4c4670f51 0x1f6624a86b48faf 0xd541ac826506ed) (w 0x51c06281c28fb7 0x1f0e05787c28fbb 0x85c07480e308ea 0x7e40fa82150fba)) (q (w 0x116c24184c30962 0x85e04287c6842b 0xfe232ec11d0cb9 0x17ea209c3f50826) (w 0x12423b47c780f2 0xa643e84049809e 0xf0c1f342998eee 0xd341b143e78772))) (q (q (w 0xac43ca47718ee2 0x1e5608e81f48eef 0x1daa3efc1b308a5 0x6d43ef476b82e2) (w 0x1f8e0e680de8fc3 0x17a23f2c6d50f05 0x1b4c1db44fb89f6 0x1b4e14583b68bd3)) (q (w 0x1f9e1bd82b307d1 0xe622a1c1630a85 0x1f6a3f4c69d0cae 0x1fb623d87eb8a1a) (w 0x37a37cc19f0df1 0x64a3f7c1cb03a2 0x9441b24193896e 0x11cc24480b2896f)))))))) (q (q (q (q (q (q (q (w 0x3342f681468167 0x17b60ea87e28913 0x15ea3f1c1d501bd 0x10c070813f02a6) (w 0x1ac0c947f182ae 0x23c34d86a08327 0x1fce12a84c88d37 0x189a3fac02f028d)) (q (w 0xe6c2bd47f7808a 0x121426686288ff3 0x1fee23185b68c53 0xfda306c0eb0c19) (w 0x1ba410146538ca6 0x79c0ef80de8dd3 0xf41d1812e83bf 0x81422b83fd0646))) (q (q (w 0xccc11680b908aa 0xe8c33443fd8e5e 0xef43ac43a3807a 0x1d6608b81468cd3) (w 0x37a3fec4c30f65 0x6d421247ff8362 0x150e2358542884b 0x1ca63e1872908e9)) (q (w 0x10020ccc1990409 0x114a3e3c3ff0f8e 0x3ac3b74425884a 0x200e117877c9003) (w 0x1312402c5df0195 0x1f542b844c5823a 0x12b40a340d381a6 0x1f5620e877c895b)))) (q (q (q (w 0x1702403c3b90e21 0xee4096480984aa 0x1cc4354480b8786 0x936126830c8d53) (w 0xdac186c4850c65 0x5ec1be862c8c67 0x171c3d2875c8e63 0xcec3d6475d8b9a)) (q (w 0x58609c81608f4b 0x1f9a3bfc1b30efd 0x119c1eb47ad878a 0xce134803287af) (w 0xf62234c4690a71 0x1d742e043d988c6 0xecc2da47e78b9e 0x203e05c86b0901b))) (q (q (w 0x1c4a1c6c3cd0719 0xe2c31147138006 0x188e12886be8717 0x1f3a35fc2c70639) (w 0x4943d742198432 0x8140cd800a8f5f 0x2f405d800a8f9f 0xf2c09486989023)) (q (w 0x204e199831e8d33 0x167c2d280610b41 0x1c8e39187ce902b 0x1d603a8077080d) (w 0x54c03bc10f01bd 0x2405e875a8f9f 0x19ac140831c8eb7 0x205e0c281bc8503))))) (q (q (q (q (w 0x206623384610ba1 0x6e00f801b05e9 0x7e23084630b9d 0x174a256c0eb0959) (w 0x20342db48199032 0x96e12d85f0901b 0x1eb22f8c6050191 0xf0c36a417782ee)) (q (w 0x5ec06f46d58772 0x7e00f88189037 0x15662ac80eb0aa5 0x1542cf84ad0b01) (w 0x3ee07d87329033 0x3da01fc03f025d 0x20342de40f7879a 0x2036092800a8e67))) (q (q (w 0x20762e080eb0b15 0x1ee23fdc7fb0b79 0x207e03f86058c0a 0x2a410c3b90f05) (w 0x2660e4809b0132 0x1872411c4f105d9 0x181c177482580aa 0x16b43b085868c0f)) (q (w 0x209e3b0855c8b5b 0x1232414c0450199 0xcec3ce46c78d8e 0x188e31182a49057) (w 0xa922bec3270af9 0xcec17946158c2a 0x20be05680ca905b 0x1356169806d09a9)))) (q (q (q (w 0x322418c41f0d49 0x18e03e80a300c6 0x33a03ec0a7019d 0x13dc19440c9892a) (w 0xca608e81f8819f 0x1bd227bc20b0af9 0x1edc3ef457d88ba 0x15f42db46f580be)) (q (w 0x167437a80df08d6 0xd942d9457d8c36 0xd9622e825104aa 0x70415287f10469) (w 0x13bc26884c309be 0x11741b282ed09e6 0x42c10582f90552 0x37c0eb85850106))) (q (q (w 0xf8419884550366 0xc242b182ff0b56 0x11ac2db83bd097a 0x186c2be805f0b3a) (w 0x195c39086ee846b 0x3340c6848d0b26 0x16e4022807f0e2e 0x16cc2b1833f0b0a)) (q (w 0x9a41ae81d703ce 0x93c2dc834d0aae 0x107c20a80df0eee 0xf8411a844b0842) (w 0xef41d8861b08ba 0x11ac2db83b90b6a 0x8d602f857d0b3a 0xc2622e83850e1d)))))) (q (q (q (q (q (w 0x10ec0d983830f19 0x634056869a86cb 0x81420185930b72 0xccc188830f0ae2) (w 0x6b40e784550b0a 0x1edc30d805f0366 0x1edc1b282ff0b56 0x15f423585b7077a)) (q (w 0xc3e2ce861b00be 0x8d4187830901bd 0x186c2ce846b0b6e 0xc2619f85c8846b) (w 0xc3e02286151051 0xd962db846b0b39 0x16d42dc84bb0b09 0x2fc06f43e18b66))) (q (q (w 0x1a0406f441f80be 0xe161c2841e8897 0x16e2246c5f70ddd 0x4742d98395067e) (w 0x37a25dc5930b6a 0x1bc41f044bd839e 0x13be28c83b687c3 0x1b122bec23508bd)) (q (w 0x41402680130576 0x140c2f9814105d2 0x145c28884b109da 0x186c216811d0976) (w 0xcfc0f5836507a2 0x16cc12a85b50b72 0xf601e875a820b 0x50620a84490dd9)))) (q (q (q (w 0x1e406f81d70bf5 0x17c30883ff035a 0x186c21683e10c36 0x1dd41e183c507a2) (w 0x164c1b283c70af6 0xf601e876683af 0xf42fb86670ddd 0xf0c0a086ed089e)) (q (w 0x8d402f861b06ca 0x60415b8640807b 0xf430883ff0d2e 0x17c11a814103ae) (w 0x1dd41e1861b05f2 0x16cc2d58255078e 0x107a01ec365078a 0xf415dc61b021e))) (q (q (w 0x41420a81d687c3 0xfac0ab83e10b26 0x9d418185ab007a 0x17c124824b04c2) (w 0xf0c1e2861b05f2 0xd942be83c70af6 0x186c21c81d6807b 0xf7415d41058afa)) (q (w 0xe141f5424b86ca 0x1c7a130c3650c36 0x9841de824f05be 0x8d401e81050496) (w 0xd942be83c300be 0x9d43078450807b 0xd9430d83eb086e 0x17c01e83b10cf6))))) (q (q (q (q (w 0x41612581d6807b 0x4120ebc0470aad 0x186c2be803d0872 0xd941ef857c807b) (w 0x1b9c3354105807a 0x92e3bb82b105b2 0xcc41b2805f046a 0x20142954261807a)) (q (w 0x29c204833f07e6 0xa5422885b5056e 0xa3c11a83bb063a 0x1a9c2dc82b5052e) (w 0x186c02f83650f0a 0xa5c3c485b30696 0x9843c282b50d4e 0xd9430d805f020a))) (q (q (w 0x41601e82710662 0x8d4082824b03ad 0xf4198836500be 0x5c43c880de820b) (w 0x5c61b2861b00be 0xa5c0b8866907c9 0x15ec1e38261056a 0xf41988271020a)) (q (w 0xf602f861b06ca 0xc3a082c4af028d 0x9b421d41718102 0x92e128866083af) (w 0x154130c7c50af5 0xfaa136c365046a 0x1edc21d42718fa6 0xe0c138817d01be)))) (q (q (q (w 0x186c197832b049e 0x5f602f803d06ca 0x93c1c1817f04e1 0xd9430d832f0656) (w 0x5f60be805f007a 0x5f41e387d307c5 0xcbc195824f0706 0x17c30d803d06ca)) (q (w 0x23c2fc85aa82fb 0x8d4075860500f6 0x5c612a817082ff 0x1ec15b86c71051) (w 0x5c42d582f505e2 0x5fc2c281d90ac6 0xf1c2d9857b067e 0x1b541f287890b6a))) (q (q (w 0x17c30985b9046a 0x155c21d840904d2 0xd941c182a90566 0x117a0b8c03d0c36) (w 0x10ec224817107be 0xcac127838302fa 0xd9401e8235065e 0x186a0b8c05f0c36)) (q (w 0x105432d417d8de2 0x16cc39a831d0d4a 0x137c151831904ee 0x5f42c2870d0922) (w 0xd9401e82350552 0x5c402f826d0c36 0xef40a0417f85ca 0x20c41bc86b30bfe))))))) (q (q (q (q (q (q (w 0x1b3415341418d4a 0x124427684df05de 0x766386808f091e 0x9540ec817d0b09) (w 0xb940bf81410b66 0x9b430d8365007a 0x50602f8171046a 0xc841288277054d)) (q (w 0x32c03d80a705ea 0x14a42ef84df019a 0xf4225417f8a56 0x76602f84550366) (w 0x37c2d986f70c3d 0xd9402f82350a5e 0x1b441fb42718c36 0x19543c042758d1e))) (q (q (w 0x37c1f981e7056e 0x9d40c6859304e2 0x9b40bf817d0b0a 0x10842048235007a) (w 0x16ac0ec84150b72 0x186c02f81710282 0x164c2658570807b 0x133a02fc03d0b3a)) (q (w 0xbaa0a0c3f50a4e 0x1a1a0b8c2fd0102 0x13442ef82390bb6 0x5fe27882ee82fb) (w 0xfa20ecc7530d39 0x151a11ac37d078a 0x9b61d98463090a 0x1df2138c1b501bd)))) (q (q (q (w 0x69213ac20b0812 0x11ac27d407980f2 0xa5e31a80de852b 0x14e2158c4210ef9) (w 0xee427442bb807a 0xb663f085f70c6a 0xb7e33283150805 0x51a115c41d0456)) (q (w 0xc5420342e580aa 0x125406542f1840a 0xab415584da861f 0xab612a854c8557) (w 0x3c09a81a90c71 0x8f403180a3020e 0x1502007c0cd014a 0xec18f40638816))) (q (q (w 0x6cc06f403b863a 0x1c8a052c0f50147 0x7a052c0a501f2 0x29200fc03d03a6) (w 0x8e2052c0f91022 0x14fa07ac5a3007a 0x1fbc07a41078366 0x3d61058485099a)) (q (w 0x3d401e8229003d 0x1405e8722803f 0x179c35a401f803e 0x55c11e84cd0916) (w 0x156c01e814f020e 0x65405287cf00ae 0x168c00f819b0016 0xa2c2f440f58fde))))) (q (q (q (q (w 0xe6421e83f50356 0x1d7419f8239072a 0x149c268851302ce 0x116c2a585390b82) (w 0x1e8c1b38101099e 0x45c09385c7069a 0x1f3c02b855b01ea 0x2c0ca81810b9a)) (q (w 0x168c01e801f0336 0x29433c85cf0fde 0x6543228426803f 0x1f9c24284cd0b46) (w 0x1fbc01e84cf0a4e 0x19e400f83cb079a 0x6543338181014a 0x3d63bf8426803f))) (q (q (w 0x7e052801f0391 0x1334007c00f0471 0x1adc01584870902 0xf431385eb090a) (w 0x49404c40a58b46 0xbf402185af029a 0x71c03d80a50c4e 0xf4087801f038a)) (q (w 0xd4104410783a2 0x173a0a7c1250ed2 0x17b406f8567020e 0x59e09285f6820f) (w 0x2642d782fd0149 0x173c08381cb02ce 0x7c0e281c700f6 0x7e37885ed0ace)))) (q (q (q (w 0x7e204cc03d0d39 0xe743b340a5831a 0x7dc1068474820f 0x19d426980c5042e) (w 0x8cc01e845b0906 0x65611982ba82cf 0x2405d84f90509 0x2ae19980aa8337)) (q (w 0x4461f381110bfd 0x5420d4c24904b5 0x181c3864151822e 0x190c19241b3811e) (w 0xcfc0a041c58642 0x71e12a88248283 0xf3a0e5c61f0b65 0xf42f541d18272))) (q (q (w 0x17440b185a883a7 0x7e61e085b683ef 0xa9211ec3fd01b1 0x42c14b425b855e) (w 0xaee01e86bc855f 0x7260ce82af0391 0x16842cf81410b49 0xa4c22b4141807a)) (q (w 0x6de19781b68527 0x100a17ec22f0fa9 0x1b8a18ec41b058a 0xcec35f431f845a) (w 0xd9620a83fe8663 0x1cc21a3c3c9068d 0x119436e4367878a 0x3ee1e680fa8707)))))) (q (q (q (q (q (w 0x8ee119803d0475 0x20521c2c4670c65 0x1184031439d807a 0xf3e232844680c7) (w 0x20621eec03d0ff1 0xc1c3d243df807a 0xf8e02a857a87c3 0x6ce12a80450365)) (q (w 0xb7e11482df0409 0x64a1f3c79d0af5 0x1abc10d802b0026 0x8e438686a10f66) (w 0x4e26885df0986 0x16142b1807f09a5 0xb2c0d0840687d7 0x1c00480588343))) (q (q (w 0x158c03f86b680b3 0x15e421842cb8b0a 0xfde30c85b70b76 0xef43bb82690569) (w 0xa8a134c3e507d2 0x145415142b58782 0xf9641485568783 0xc921fec25505d1)) (q (w 0x208a167c321059e 0x161a192c4c104a2 0xc1c179441f811e 0xba412a841e8843) (w 0x52c10342e985d6 0xeb608b83ac883f 0x10de12a833f0d45 0x37c21cc4150d01)))) (q (q (q (w 0x15540b082f68877 0x6d43c941618b46 0x1c19d876c85ef 0x46c02684ac888f) (w 0x22604487b48237 0x28e3e884390145 0x16521b3c36701bd 0x162221cc597067e)) (q (w 0x4742f244498ef2 0xdde28683768897 0x48a227c4e1054d 0x12040e94461894e) (w 0x11961b5880088c7 0x1cda0ccc2250331 0x15141ed4225844a 0x14c43a885b288cf))) (q (q (w 0x72c3a0446b890a 0xbaa245c5b70b6a 0x1aa401142eb89e2 0x64e01881928047) (w 0x17cc2f2804909fd 0x12b41a14491823a 0x11d406d84990092 0x5b4248815b02be)) (q (w 0x45406f416d823a 0x12e42dd43438ce6 0x1aaa23ac5850ac6 0x1b5441044918676) (w 0xaee11982ba892b 0x7ca24cc7ef0b39 0xccc15b832104ee 0x13dc10341f39026))))) (q (q (q (q (w 0xe5413b81170642 0xfe21c9c3b30726 0x11b425281890572 0xedc2f485190a36) (w 0x5409b810907a6 0x51c2c18265005a 0x141422d84b10ede 0xa2c34e85250a96)) (q (w 0x9b200ac33f0fd2 0x188c414402d8816 0xc4c2dc4137808a 0x1d5c09d81f48313) (w 0x47410a426d831a 0x60c0c5816c842b 0x8542588513031a 0x16e20b6c45b0a96))) (q (q (w 0x19fc0ec41838e86 0x18aa0c5c18d014a 0x7a408a83e900b6 0x90c3f782df036a) (w 0x8a436082010d76 0x10c30c80c883d3 0x3fc35d81e9014e 0x1612064c6db0fde)) (q (w 0x209c38b81e98fde 0x1fbc36d85ab0302 0x32602180c90926 0x42c100822b01bd) (w 0x3240a9422b855e 0x32611486c10456 0x1c5c05b80c70aa5 0x3fc41385ad00ae)))) (q (q (q (w 0x29c01a81810bea 0x10c0a5841f0406 0x97201ac3cd0b56 0x153c01383bf0492) (w 0x80403a82f10016 0x2dc30e40578452 0x2de2d588270e2e 0xbb2063c0450aa5)) (q (w 0x1abc26084f10bc6 0x3fc2d580b7018e 0x94412e80330fde 0x124c0c085f5004e) (w 0x15243f7809f00ae 0x44c085877d082a 0x49411486d701be 0x10540858035029a))) (q (q (w 0x1eac2a4877d01be 0x18dc36b83c70452 0x322013c7ef079a 0xa6a013c0270a92) (w 0x5bc06f8225083a 0x9e114802702ea 0x5bc06f81750ef5 0x18d418882f68067)) (q (w 0x16405c8772806b 0xfa40a9805b01b2 0xd406f81150216 0x49c07a83c70f8a) (w 0x90c35d848d0a92 0x9c11487ef0066 0x16dc1b58474804f 0x18642dd83af0b66))))))))) (q (q (q (q (q (q (q (q (w 0xd63f780fe8067 0x954176871b09e5 0x178c2bd85b301d6 0xd401385ab0d76) (w 0x178c0e3857a806b 0x157435d80270b56 0xd63f780350b0e 0x130427884b705d9)) (q (w 0x1f243748181037e 0xc941b14057878a 0x3d40c083fb037e 0x153202cc6e90efa) (w 0x10941d0836104a2 0x1641e48347091a 0x42c08a80570c32 0x15e3f7822902f2))) (q (q (w 0x37c31a80a70d6d 0x178c07f80570c32 0x9c35d803503d2 0x37c16c87ef0b56) (w 0x16ac2f180ff00ae 0xd43f786bb004e 0x1aec013823d03d2 0xda421a85ba80af)) (q (w 0x123c07083610a66 0x182435085f104a2 0x7a401a85ab01fe 0x41c09783a1014e) (w 0x1f842fb86350072 0xb6430c85e3036a 0x15c35d87ef0cee 0xd62a480270452)))) (q (q (q (w 0x1da01cc6bb0079 0x10411482430bee 0x1bba02bc03d0072 0x186411482b10532) (w 0x15c3a540598ff6 0x1fbc02c4057822e 0x1663a58117007a 0x11f411f8631037d)) (q (w 0x15c08b874b007a 0x15c24787b880af 0x16e0f4803c80af 0x10403bc1e50ac5) (w 0x182c065409f807a 0x16cc0758055037a 0x604053833b0a5e 0x1fc04f87150dc2))) (q (q (w 0x16c02b808f0b56 0x1d2c01e811700b2 0x1fbc047858480af 0xc141724059807a) (w 0x16cc07581bd097e 0xf43f78585078a 0x16ac02a8760813f 0x1fbc2c2809f0db6)) (q (w 0x27e01e818100ae 0x6b404f86b90c31 0x207c2b1409f807a 0x16c07581e5016f) (w 0xd9a02dc03d0082 0x16ca063c03d03ba 0x16e02080c700b6 0x1152063c4070b71))))) (q (q (q (q (w 0x37c127822f0846 0x37a083c03d077a 0x41c01e87110a46 0x49e11486e8822b) (w 0xd20a5c7090079 0x2da0b7c03d0db6 0x16cc05bc0eb03c2 0xf43f785850e22)) (q (w 0x1fbc05b8584838f 0xf041cb40b7807a 0x16ac02c848883bb 0x80e34685d501c2) (w 0x15c02a831d049e 0xf140e383bd013e 0x16c05b85b3046a 0xa9205bc03d02f6))) (q (q (w 0xaa402a84c50496 0x16cc1e2837d046a 0x137c2898395067e 0x164c0c681f5098e) (w 0x1fbc2c2820b0452 0xc8a0fac03d02f6 0x158c16e807f00fa 0x138c0f084550bbe)) (q (w 0x94413482a50656 0xf40bd87ef0b0a 0x51c287839480fb 0x1f2112c0eb067e) (w 0xd7415481dd04ee 0x16cc1e2837d046a 0xd340fa8055044a 0x71c1d880b70b72)))) (q (q (q (w 0x16142da805702f6 0x1f601e87ef00b6 0x52c3c1864d020d 0xd3401285b2816f) (w 0x161409c83ed044a 0xf42da80570fde 0x41418c410780fa 0x16ac10185b301d6)) (q (w 0x161408385b90baa 0x15c15480b70fde 0x41602d807d007a 0x101c2d582b70365) (w 0x16cc08385b90baa 0x9cc08283c50eea 0x27c05b82b30aae 0xf403e87ef0b0a))) (q (q (w 0x16417740b780b6 0x37c20e8405056e 0x13b43a185ab04aa 0x8940a385b90956) (w 0x15c1a485b301d6 0x1fbc2c285b5013e 0x16602d803d00fa 0x195c1ca833d0049)) (q (w 0xfa40ab81430952 0x16d402b813906f6 0x2dc01e807d0fde 0x452012c059078a) (w 0x9403e805b0c9a 0x9c4229402580b2 0x15401283b10296 0x1862012c05b00fa)))))) (q (q (q (q (q (w 0x37c01e802503c6 0x1fec01286190562 0xfc40634057804a 0x1fea02cc2b7067a) (w 0xf402b871d004a 0x15640b2881c80af 0x186202dc1470286 0xbaa012c02500ae)) (q (w 0x9dc0a84057856e 0x208203ec3a70752 0x9430c88070296 0x27e01c8041007a) (w 0x137c0a183ad0545 0x55c29585290962 0x27c02a865f0552 0xee424a80df0e32))) (q (q (w 0xf401288070296 0x2de01c86190082 0x6342c985510069 0x10243f7858507ea) (w 0x37c38c85b90f1e 0xee401e88070296 0xe430c80250082 0xcf403e40b7816e)) (q (w 0x197c1548055016e 0x52c24a8157013e 0xee41e1803d100e 0xe430c80250082) (w 0x4b418b849280fb 0x12543c7817b0ffe 0xee401e813908ae 0x10430c83c30c02)))) (q (q (q (w 0x202a04fc0250072 0x4e401e809f0452 0xe40208619004a 0x1c240bd87ca813f) (w 0x10430c80250786 0xeaa05bc03d0072 0x155c14780470eb2 0x2dc325841b0eee)) (q (w 0xda41aa85070962 0x5ec08886930daa 0x1041dc83c30e12 0x16cc0758619004a) (w 0xf43f780390b0a 0x1f404f834b067a 0x125438c881a808f 0x1f404f834b008e))) (q (q (w 0xe430c80410772 0x1e2a012c03d004a 0x5d4121864d02ee 0x15ec01e80df03b6) (w 0x6d422a8619004a 0x7401b404781be 0xf4012857b0fde 0x5d424a804702de)) (q (w 0x942bd83c7007a 0xf1c0b7401d8c32 0x743b580250af6 0xe4012857b0c32) (w 0x37c3b58618803b 0x8bc012857b0072 0x7601e801d0452 0x102012c3430c59))))) (q (q (q (q (w 0x1f6400ec039003a 0xf600e82388073 0x168a020c4470b71 0x11e2d485a1005a) (w 0x1f600e8055061d 0x171a04fc01d08cd 0xb1c2dc40b78dbe 0x4160cb85b8818f)) (q (w 0x16e2083c4010b71 0x100c2dc411187fe 0x4b62fa85b8822b 0x6920a5c3ed0699) (w 0x10542dc415187da 0x5be00e843282cb 0x10c20bbc01d085d 0xb142dc417b803a))) (q (q (w 0x69616685b8832f 0x110a0d9c01d07a9 0x6742dc41c7803a 0x67e0cf85b8833b) (w 0x189a0eec01d07b5 0xfb41a541e3803a 0x80e34485b883eb 0x16e2112c01d09a5)) (q (w 0x74242422b8586 0x8d600e85e0845f 0x133a11cc01d08b5 0x7434e423d803a) (w 0x97600e85ea8497 0x16e2134c01d0a95 0x7435b427189fa 0xa3e37e85b884e7)))) (q (q (q (w 0x16e214cc7030b71 0x1d142dc429b8e8e 0xaa620c85b8854b 0x1ce2157c3ed0e99) (w 0x7403042b387da 0xae600e86f280c3 0x16e2050c0a10b71 0x18442dc42c38a3e)) (q (w 0xb1e33185b8858b 0xb8a166c7630b71 0xfb421342d987da 0xb7e00e866c85bb) (w 0x16e2171c7bf0b71 0x1cf42dc42e58e02 0xbc600e865c85db 0xe6a17bc01d0c19))) (q (q (w 0x743fb430f803a 0xc3600e830c8623 0xe72189c01d0c51 0x1be42dc431787da) (w 0x6de1f681b6863b 0x12b203ac0750b71 0xcc42dc4323803a 0xcae00e85d8864b)) (q (w 0x1232198c3ed0ee1 0xd942dc434387da 0xd2e30985b8868f 0x2921a6c3ed0851) (w 0x7400740a5803a 0xab600e82ac801f 0x11fa0bec01d02f9 0x743f4435d803a))))))) (q (q (q (q (q (q (w 0x4e00e801286c3 0x16e20a0c3ed0281 0xfb437241c98392 0xd961f085b886c7) (w 0x16e20ecc01d03b1 0xfb41674367882e 0xdee21d85b8859f 0xfaa194c01d0651)) (q (w 0x74165437d803a 0x6860d085b88597 0x16e208dc01d0235 0x7423a41998332) (w 0x28e05185b88737 0x1ca21cec67d0b71 0x7423543a1803a 0x1e61f68078874f))) (q (q (w 0x16e21d4c7c70b71 0x7400a40238046 0x85600e8214802b 0x62a0b6c01d02d9) (w 0xfb407a401d803a 0x32606485b881eb 0x920c5c2fd0b71 0x1dea012c3c702ea)) (q (w 0xa1217ec2290eaa 0x102c0bd43ab818e 0x4361e6810c875b 0xede134833f0f81) (w 0x61c3ca81ab03b1 0x1dba0c3c2390906 0x20042c041ab86d6 0xca21dec59f0b42)))) (q (q (q (w 0x84415d4329831a 0x926124824c8423 0x44208ac1810229 0x9fc1924111856e) (w 0xc962828268849b 0x6f21dfc15d0fd9 0x2a078c1bf01e2 0x1cc1764097812e)) (q (w 0x1d614d818300ea 0xeaa08ac4090229 0x45c1db41bf8e0a 0xf0602385a68537) (w 0x15ea1d9c3b3076d 0x89c12143d3861e 0x5fe0bf825c844f 0x19221eac0ad0595))) (q (q (w 0x1fbc2c2818b05fa 0x1ea41c685b28317 0x78a17ec14b0816 0x16ca1c6c1550086) (w 0x55c0a483d7021a 0xcf433985bb0b6e 0xb1c1c68117072a 0x62c2de873305fa)) (q (w 0x148432b81c101c2 0x92c1be853308fa 0x158c03f823d045e 0x16140ed81b5035a) (w 0x16ec3f785b50b6e 0xf92086c0df0d76 0x78c021822700ba 0x6040c68593029e))))) (q (q (q (q (w 0x43c11c837d0bbe 0x7842b1807f0226 0x1763f78585021a 0x18dc33b82290585) (w 0x6040f1804302a6 0x16142b1807f06fa 0x43c06e86bb0fde 0x174086810b03c2)) (q (w 0x16cc3eb8106821f 0xf3431b85330302 0x43c3c3823d06fa 0x16dc08681e100ba) (w 0x17635d85bb0fde 0x5d412182290049 0x943c380de804b 0x1741e381750ce6))) (q (q (w 0x2b43d08570804b 0x1fc01b80e10be2 0x37c0ed81b50ac6 0x5d41e385930f0e) (w 0x1fbc2c28025047e 0x9e415802680bb 0x3ec406410d80ba 0x18d440780bb01b2)) (q (w 0x1b0406f8603035a 0x4343178025047e 0x1d206cc3c702ea 0x1fc2d5835d0816) (w 0x3841ad85630736 0x37c01b836903b6 0x16ec3f785850c5a 0x43431785bd0d76)))) (q (q (q (w 0xde06c83c702ea 0xf1c3c3805d0715 0x17601b86bb02ea 0xa6a06cc62f0715) (w 0x3243f286c10762 0x16cc02e80d90a92 0x5d435d823f006e 0xde01285b5078e)) (q (w 0x1aec2a480f50191 0xdf40c982ca80bb 0x20341cb800d0a92 0x102c05086c1022e) (w 0x195c3d484090822 0x1ccc11e824b0a66 0x1aec2dd805d0b7a 0x7ac2da80370b6e))) (q (q (w 0x8fc12087ef0b66 0x7e41ec400d804a 0x36c11184f480bb 0x91c25180f1030a) (w 0x11f41a781390512 0x2863f78585047a 0x2841cb81170685 0x5ec13382d706e6)) (q (w 0x102c031802d0d16 0x92c32b823d0a66 0x78a050c5b70fde 0x1aec2dd40c980fe) (w 0x3dc2dd40a18142 0x284105873b005a 0x342db85b50296 0xb601b87330b7a)))))) (q (q (q (q (q (w 0x10c0cc879b02a5 0x16ac350870d014e 0x34016845f0676 0x1fbc2c2825d0902) (w 0x55c0b9805c805b 0x16f42da85b7005a 0x11415a402d806e 0x9c016405d8aae)) (q (w 0x3541f2400d801a 0x9cc24080ad0ae2 0x16142d5808f04ba 0x9400685930fde) (w 0xf542b8400d8db6 0x9e3f780d501ae 0x155c18880d30f75 0x164c12e8481004e))) (q (q (w 0x158a013c7ef0b0a 0x1143f785850192 0x10342dd402d8aae 0xbe418384db074e) (w 0x4dc176827904a6 0x29c054805d04b6 0x1204270807b0116 0x15c412e83110072)) (q (w 0x7e4022802d0bfa 0x942c282330aae 0x11742da80370b6e 0x1fbc00683cd0b66) (w 0xfe40c08492805b 0xa141c982b70b7a 0x9c22e82b30396 0x14f411e8527004a)))) (q (q (q (w 0xf341258657045e 0xdc2db87ef001a 0x6fc17640378b6a 0xb2c05380370342) (w 0x34013863708ba 0x9401680d70fde 0x139c01b82be804b 0x12c02880a70006)) (q (w 0x78c13982d100da 0x23c12a82ad02fe 0xf342d980250b56 0x363f78585001a) (w 0xb44036853b057d 0x14412a82ad02fe 0x960f182730056 0xf434381ef0d5d))) (q (q (w 0xb8419a8458804f 0x158c03f8272805b 0x14c026846c806f 0x1f401782168073) (w 0x69c3938039028e 0x7040de846900ce 0xa542c5881d0b9e 0x9a4182823d08fa)) (q (w 0x4fc3fe40398576 0x23c0f18239032a 0xd4c1318176808b 0x604112404d86de) (w 0xc1c19d849c80a7 0xcec210405d8126 0x10603880408143 0xdd2038c33b0755))))) (q (q (q (q (w 0x82c01e40a98a1a 0x34e19f85c68193 0x8e206ac18d0449 0x162c2bd881d0e36) (w 0x8d408a822481af 0x3de19d839c81b3 0xaba07dc33b0591 0x7c40a1410d8fde)) (q (w 0x68403a410f8476 0x456192876e8227 0xbaa09bc0a700f9 0x8d4112825d07de) (w 0xcf42f741498106 0x5520a7c31d033e 0x1a64094833d0c7e 0xf2c021814f0016))) (q (q (w 0xff420481108253 0x541db41118bba 0x954227825c829f 0x6440d3803c82a7) (w 0x5ce03f830e82ab 0x932049c093012d 0x1a0c1274097865a 0x137413e418b8676)) (q (w 0xc41b0419388e6 0x42c3e74199805e 0xc3c0f1857b0086 0xc6c31a419f88ba) (w 0x6b606f81a185ca 0x6d619d84bd0bc5 0x16ac04180d50b25 0x29c14b40838676)))) (q (q (q (w 0x6d42c28083006e 0x2040cf40838ac6 0xcec2d5808301ba 0xdfc32640838ac6) (w 0x1672051c0a30696 0x130c01380dd8d76 0x8bc11c8481099a 0x164c19d85ab04ba)) (q (w 0x73c0cf81b4804f 0x2042f180270b0a 0x9e19d85ab0ac6 0xcec2f18083035a) (w 0x20401381a1033e 0x16ac04185630bc6 0x60402c40278676 0x16607587f30386))) (q (q (w 0x3a041c33b0b55 0x133412e8481090e 0x78c0158499045e 0x97424080810d0e) (w 0x16120cfc0270106 0x67c2d585bb0292 0xb8a0a4c33b004e 0x5c416f8409056e)) (q (w 0x6740be84f30a6e 0x4d402883a082e3 0x78c13984cd0212 0x8bc18681950576) (w 0x5f61998570826b 0x2040b881350b25 0xcec2d58149004e 0x4d63f7859d0b76)))))))) (q (q (q (q (q (q (q (w 0x16ec12e805701b1 0x52401380ff0b0a 0x158c19d81350b56 0x3663f887b280af) (w 0x1334015800f0b39 0x9cc0f184870902 0x20c040825d045e 0x65c1b3400f804e)) (q (w 0xae15685b2804f 0x158c00786bb00ad 0x167406c8194801f 0x1c3411c84c308ba) (w 0x15e2c2825d0902 0x3c0e687e3001d 0x15e19d85ab00ae 0x3e02b8549001d))) (q (q (w 0x3c202bc4970b79 0x11e428040838f9a 0x3c30b40d9868a 0x4d600786aa81e3) (w 0x15ea0a4c00f0f89 0x3c22f417181e2 0x1fd20cfc3c9032f 0x1440b341a181e6)) (q (w 0x78c0b4816b0096 0x15c2c941ad832a 0x6fe10a857a836b 0x1e720e6c00f0a5d) (w 0x29c17641cf801e 0x73c2bd41db80f6 0x7342db829503df 0x33604580cc83e3)))) (q (q (q (w 0x41a0fcc2ed0b55 0x7c42ce4107867a 0x89614a85ce8447 0x32c08787c30e4d) (w 0x7d430b880a821f 0x1f2113c00f0446 0x3c2c982610ebe 0x18f4076810e8477)) (q (w 0x16d42d98055030e 0x19ac15b81490af6 0x8bc266823b0666 0x8e4258825d0902) (w 0x88c0db82270b26 0x45c0a64187801e 0x5fc0628152829b 0x204c19082b704ee))) (q (q (w 0x29c05685710666 0x6ca0dbc00f04aa 0x116438583b10556 0x1024207840d0416) (w 0xfdc234803d0666 0x16ec2d9836b00be 0x148426681870b6e 0x61e111822f0a62)) (q (w 0x7741cc81570299 0xa5414f82a10af6 0x536021822f0a42 0xd820c3c1870369) (w 0x104c0f683950da6 0x83c23d851d0a5a 0x6ce11e8527041a 0x6cc08481030229))))) (q (q (q (q (w 0x6ce19f82bb032a 0x15ba0c3c1870b39 0x164405380ad03e6 0x26432b823d0a4e) (w 0x5242bd41dd801e 0x3c40985708293 0x88c0db85b283db 0x7b40c380c70b56)) (q (w 0x6de2c980a7015a 0x54e0a980c50049 0x7e20dbc1b70b79 0x1f3a0f6c07b011e) (w 0xf2c07c809b020a 0x75408280de8137 0x5a40b340f9812a 0x4160ca804b02d6))) (q (q (w 0x95402580d90d45 0x140c1c785b70b66 0x9cc043808d047a 0x59e12e84810196) (w 0x15ea0b4c2f90709 0x3c3e281d580fa 0x10c04d83e283e7 0x97c12e84810196)) (q (w 0x3c139807b018e 0x102411a85ba8087 0xbe40218349059a 0x10e139807b01ee) (w 0x15ec12a80f90251 0x59c2e182250ad2 0x32c03d823d0a06 0x9cc040825d0902)))) (q (q (q (w 0x3c140800a8103 0xaac0b5809e8137 0x175c17d84a101de 0x954088847908e2) (w 0x1542d985790096 0xd242dd81b90b6e 0x13c411785310102 0x32c008823d0a06)) (q (w 0x16ac043825d0902 0x88c13981f30086 0x1612008c1b7030e 0x62a021c5ab0d42) (w 0xec13f839f005a 0xd24326864f0416 0x3dc3418041007a 0x3c063807505da))) (q (q (w 0x8bc26681870086 0x9cc12e848100f6 0xb60db82230022 0x1a0c1a480970601) (w 0x15ac063807501ee 0x23c03f85770b56 0xb42cd858f0422 0x88c008827300f6)) (q (w 0x4600781b7030e 0x2ca016c0750f79 0xc4032808d0d22 0x8bc2668153004a) (w 0x12439581948077 0x10611784cd0dfe 0xa9c14380310325 0x164a018c08d0632)))))) (q (q (q (q (q (w 0x462ce8011092e 0x82021c0510199 0x28a010c00f0606 0xa3c0eb404b851e) (w 0x14600780c702ca 0x172a040c6f10021 0x1d942e24087892e 0x41439280ca811b)) (q (w 0x10e12e84810086 0x1a7c1c482b70d85 0x20743ab4097801e 0x1b2437d8450813f) (w 0xfd41fc8409056e 0x336006857a8147 0x16d2077c00f09b1 0xc04077800d037e))) (q (q (w 0x15c41798683065a 0x6342378219056e 0xadc32940ef801e 0x15c40be88130462) (w 0x15403e882f014e 0x3bc2de879d0af6 0x63403d808f0b56 0x120c06a800f0b26)) (q (w 0x8e41be84810a4e 0x164c0c6825d047a 0x1baa06ac7ef0b76 0x94412c87b10c9a) (w 0xb043a740ef801e 0x3e600782f305ea 0xbb405381cf03a9 0x1ec04785ab01aa)))) (q (q (q (w 0x3540e783d281ab 0x35403f807681ab 0x1dc18783e680ef 0x1de3f78585001e) (w 0x163a06ac30101f1 0x16242c58659076a 0x8542e240f98892 0x63419487dd01d6)) (q (w 0x8f423e811d01f2 0x3f207cc2390962 0xec42b680fd8666 0x161c02a83b7105e) (w 0x1f72082c11d0fde 0x4140c68329075e 0x11f412e8481023a 0x3e411c84b1047a))) (q (q (w 0x3e63f780770b6a 0xd1c16281a50345 0x4460b685c4820b 0x57c0ad86750385) (w 0x2c4088844b01d6 0x11f42da87ef01ae 0x23c11c84b1047a 0x1204386804f0d42)) (q (w 0xc8206bc57b04ba 0x3c19980fd0ac2 0x57c0ad867481fb 0x112c07581c30aea) (w 0x13c06b80fd0ae6 0x1c3434a80a70162 0x4740f4808f0d42 0x3e403a85ab0b6a))))) (q (q (q (q (w 0x11f412e84810af6 0x195c11c84b1047a 0x1dc3f783490496 0xfd416a82bc8163) (w 0x23c01240d787f2 0xc27380d6804b 0x634052833f0242 0x1204350823d0a4e)) (q (w 0x9cc045808504ba 0x2c600680b0814b 0x4c41a040f181e2 0x1c9428084eb01ae) (w 0x22c293838f015e 0x634058830f011e 0x3c42bd823d08fa 0x2be078857b00fa))) (q (q (w 0x1f405381ed061d 0x1614078857b015e 0x3c3e280af8fde 0x85407e85c48163) (w 0x29c3ee80eb0c4a 0x11f408e8329031a 0x195c11c84b1047a 0x70a078c0770496)) (q (w 0x8f423e81e30f3e 0x34078857a81f3 0x3c63f785850b6a 0x15242b1807f01f1) (w 0xf0c3f7858502ea 0x8f423e875681f3 0x1dc07c857b075e 0x3c43f78585031a)))) (q (q (q (w 0x341e94077815e 0x1614053807703da 0x3605781350fde 0x164c00680b103a9) (w 0x63c0c2863a801b 0x11f40f181c3009e 0xb42bf404f847a 0x11dc230402d8692)) (q (w 0xc8c17b802f0266 0x1de042808b018a 0x563cb80150991 0x364048805902fd) (w 0x9543f9811b0112 0x8e4261838f01d6 0x28a02cc23d0a06 0x3c1904089801e))) (q (q (w 0x28e00786848123 0x193a057c00f0d59 0x3c39f40b1801e 0x366007825e818b) (w 0xa0a078c00f0509 0x3c40940f9801e 0x446007828081fb 0x6a200dc00f0035)) (q (w 0x3c0cd411b801e 0x4a600781c48243 0x8a099c00f059d 0x3c00e4023801e) (w 0x2ae00780aa803b 0x9aa0a9c00f0d05 0x2024264400f801e 0x4be09c812e82cf))))))) (q (q (q (q (q (q (w 0x15ea092c1250af5 0x2542bd416b8566 0x5d609c8646812b 0xfa0bfc13907b9) (w 0x7c2bd403f8272 0x48609c8120803f 0x49a0c3c7af0af5 0x4e401041278272)) (q (w 0x4600680108043 0x342c881310b3d 0x4e614a82390986 0x6e409c809f0b31) (w 0x167a04fc2390986 0x166006859100b2 0x16414a81670b81 0x62419e80510b56))) (q (q (w 0x8f428181b9013e 0x167202cc01102e2 0x16402b809f801a 0x942e240578b26) (w 0x67c09a8056804b 0x834081808280af 0xaec0ca8757041e 0x1660c682390986)) (q (w 0x130c241826d046d 0x292041c21309a2 0x167c2d0866f03ba 0x222052c057001a) (w 0x294108817d0396 0x164c0c6823d0a4e 0xb4c067408980ae 0xf3c02183f904f2)))) (q (q (q (w 0x16f42db81cb0916 0x92c32b82110e66 0x15c11e8527031a 0x342c980890b3a) (w 0x164c044859d010e 0x1702021c057001a 0x4c4046408781a6 0x10a044c18d023a)) (q (w 0x102400e404383de 0x82c2b7833308aa 0xca417880ad0b52 0x16840c6816d023a) (w 0x10c00685910b46 0x16dc021829500ae 0x4140d782b0803b 0x7402b81b9058a))) (q (q (w 0x12c3de81ac8087 0x15c02183490b26 0x16dc04f8011003a 0x1d401285aa803b) (w 0x740da40258372 0x604083401d813e 0x82c1d882f10f2e 0x72021c45508a2)) (q (w 0x5642f2404b8292 0x5941d4408d8232 0xd7c0858174814b 0x16d2056c379078a) (w 0x92c32b80590366 0x474075801480b3 0x140c2d0859f0cde 0x5611e824b0cae))))) (q (q (q (q (w 0x3a4106813f021d 0x13343ab82bb032a 0x130c2ef84b1045e 0x164c02580150472) (w 0x2940068057087a 0x4402b81b90692 0x10c3d68336814b 0x16d402f855702ae)) (q (w 0x5942ce8313032a 0x12c05280ad0296 0x8bc12584cd0cae 0x15c0dc800d0b26) (w 0x157a021c011003a 0x1ec03f85ab0142 0xadc0c685350d5e 0x8e4261866f07f2))) (q (q (w 0x12e11e8527031a 0x8bc266838300b1 0x164c21683d10096 0x4402b801d001a) (w 0x65410e83be8097 0x140c11784cd007a 0x3ac02cc08d047a 0x164421c85950b36)) (q (w 0x741e8800d0b2e 0x15c02182390962 0xbc421f879680bf 0x16840a0866f002a) (w 0x560c6824b0cae 0x5404480830b95 0x44216804b00be 0x10c00682390986)))) (q (q (q (w 0xec2d5401180ae 0x6e4016827300ea 0x164400880570692 0x10c2cd8595001a) (w 0xd240218024802b 0x13341c1801100ae 0x4604f8015045e 0x4200ac21f0151)) (q (w 0x462c2801d039a 0x36008800d0101 0x32008c37f0041 0x8a407a401d83d6) (w 0x9d401e4021801a 0x167429884cd07ee 0xe8c3834025845e 0x2ac18f833301fa))) (q (q (w 0xb600680b9045a 0x860b880210049 0x17242e580b70759 0xeda012c22f0a62) (w 0x94021c5b30e66 0x5c40664025822e 0x11e01e80468097 0x15c42ce82210b79)) (q (w 0x11c10582070172 0x34012822f099a 0x5c4010804b0b76 0x5ac03c80f08043) (w 0x96006872d0412 0x32021c0430b69 0x4b400640478256 0x15e05e800c8097)))))) (q (q (q (q (q (w 0x3202fc0bb0019 0x7f400640758402 0x20e103800c8103 0x32044c2050019) (w 0x74091408d8412 0x28600e8190813f 0x32052c19d0019 0x8a400640a9824a)) (q (w 0x2b60fd800c8157 0x3205bc1ff0019 0x2bc00640b98406 0x2ee154800c815f) (w 0x3205ec10d0019 0x2fc00640cf8dc2 0x34e397800c817f 0x32074c6350019))) (q (q (w 0x7405940f581f2 0x3e6358800c8167 0x3200fc01f0019 0x61c00640fd8242) (w 0x4e00e80128207 0x32082c1c90019 0x124c006410786c6 0x43600e87128217)) (q (w 0x3201ac0350019 0x3ec006410f824e 0x3ee00e8154801b 0x1da01dc01d0075) (w 0x5c42da401d803a 0x113417f838680ef 0x244044832f0c9a 0xcbc18a800e8113)))) (q (q (q (w 0x2dc139845700f6 0x340a88089014e 0xadc078400f817e 0x23c12a80a705de) (w 0x37c00785ab0d42 0xd841d88277017e 0x16142d981cb076e 0x97427882390bbe)) (q (w 0x2a408b802102e2 0x45c0b8804300ee 0x1a422483f8801f 0x25a021c08500ce) (w 0x1a842d583070236 0x16140e5800b006e 0x8f429382390bbe 0x9402f8057014e))) (q (q (w 0x3e0b88021001e 0x102400982cd0b55 0x16142ce83f70ae2 0x60c03a80708027) (w 0x8e429880128043 0xb401a8013845e 0xd2400780a90042 0xec350402582e2)) (q (w 0xee2d9859d0b7a 0x8e42c285df019a 0xd2405480210b56 0x960b8800f004a) (w 0x59416280ad0ef9 0xd2405d86b880bf 0x1d401d858480eb 0x842d582390bbe))))) (q (q (q (q (w 0x941a4805f0152 0x2a010c00f02e2 0x8e06381130046 0x1024117853107ed) (w 0x961a482cd00a2 0xadc17482f906f5 0x97405d834709e2 0x942d580350026)) (q (w 0x34c00781710692 0xa4c05840138042 0x960a9818b0c9a 0x8c21582710221) (w 0x8e15282cd018e 0xbb400286510139 0xd9401b400580e2 0x1405380570096))) (q (q (w 0x44c0c182a50046 0x3c0b883490b0a 0x3342ce400f8026 0x1334041820b007a) (w 0x16142ef86cf045e 0x8400785ab0472 0x5a43cc400f82e2 0x9440a681e300f6)) (q (w 0x10dc35180e10b56 0x15e42ce81cb0356 0x144c2dd85b30b6a 0x7c3f782690a0a) (w 0xff404a826e8027 0x13c42d9800b0b56 0x40c0c182b704ba 0x4c052831d0172)))) (q (q (q (w 0x1bc40b8800f0692 0x1e9c1f9400f801e 0x3a009c4490b1e 0xc242e1400f8292) (w 0x3e0f7800e803f 0x9a4182805500b5 0x1cc00380d88043 0x42c01a815100f2)) (q (w 0x92400d829c806b 0xa409981290122 0x11c0a8800b01f2 0x840f08179074a) (w 0x37c0078117006a 0xcc2d5400b832e 0x37c0f0800b001a 0x7440cb800f074a))) (q (q (w 0x2e35c800f032e 0x78407f85e30055 0x23403980d90b56 0x37c03c8107000e) (w 0x1e35c800b011a 0xe4005c3df001d 0xe42d1400d801e 0x58c02a81428037)) (q (w 0x45c003800c8043 0x7600e80ca801b 0x5fc02a859f0b02 0x74c240838f0072) (w 0x15c00f0053 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(2,616564869657486538500155261042),(3,72544035548446452597604467),(5,1035933479625818154),(6,614090803521047522106546536563),(7,46),(8,9187519004480523280431),(9,7505115550092952816780514607906870),(10,309518863618569940569451634728),(13,74962256289195869042769967),(14,86442107276090613759664142),(15,9150639029324633497699),(16,1360149214235320362),(17,76171477274748769992622194),(18,9335020891779244720278),(19,136904366006386),(20,74962256311734758572212271),(21,9150666053678559396022),(22,139104865312925),(24,6774587282041036326029006121091086),(30,21475369020),(31,8633846428353745231919),(32,4612230989719581900815),(33,111834272426507672301527059),(34,47833118335023),(36,222654258888719),(37,98415552807026),(38,113652235457531251960594505),(39,284758549830665695489943715862),(41,12012937238),(44,411081870862094286523837169177156330577958),(46,136903627317395),(48,517972787932479526),(49,563016481593196636),(60,950359589014364275),(62,385050),(64,12685041819),(65,12617859226),(67,8855491124144945102947),(73,118207768879242),(76,3408064),(77,1053963273177809030),(79,1342130966025822218),(80,1378131176279400466),(81,14094540954),(85,16980123837),(87,14094516363),(89,126115634181390342),(90,10537361542),(93,136904365744242),(94,869288196906827891),(98,139102315413658),(99,14430134386),(100,21476384833),(103,139101174317210),(105,16979935389),(106,1040449725114032278),(107,111838108831314865306353682),(109,222104838832168),(110,2039872),(114,31131758528153741401669642),(115,13208413748962376736809),(116,1482906),(119,100954641030772557899579439),(122,15772303499),(123,118761685434482),(125,11807294344397840605202),(126,15704678447),(127,117659959230487),(130,100615649935474),(133,139101174382746),(134,1992482575180009390086),(135,1139539361538654255),(138,517972787999858726),(151,128654337196079),(154,1974507),(155,1269807),(160,70730646814484620961644594),(165,15705333875),(167,307043890308155370335036063782),(168,819754100241612915),(176,911196411547415071453704880175),(183,206716307144792),(185,3691372569),(187,1693419988130267224),(189,206716307144808),(193,124259243802738),(202,532528),(203,238),(204,58830448975883),(207,1925351),(208,50184320121860138040179832348880232454),(227,1711436585663037500),(229,128658296430691),(230,1974503),(232,1080995317913796655),(233,3506368),(236,63779392602162),(237,118205150617623),(239,2039961),(241,180238),(246,84670046199831),(248,1892417),(250,15436898419),(251,9298239982621621100591),(267,213858702778378),(273,1892544),(277,1139534964968824946),(279,413),(284,432),(286,420),(302,428),(308,424),(313,213014),(330,7583834159),(332,9335174030109561127026),(341,224307956056145),(348,63779392733266),(349,532540),(364,9335169523759611019379),(365,126447528566823),(366,76473708756678421285077107),(379,463901001410535438),(383,136903762043084),(386,3481903),(390,8121024600),(391,385046),(395,70730646814484068185931814),(401,463901001343385614),(405,29058670640),(408,1044962120431878259),(419,1139547610090717298),(422,1135041810433212531),(427,108208048433055081739894822),(432,58830449360938),(434,1121514514984001650),(443,15053083657681976754216),(445,1139547609419382898),(448,33853944816841031007174696),(471,126456051392551),(473,4612203994514123972650),(475,517973337956999210),(477,132506923581645),(478,7261682063566002567025611843829807),(480,623996742056138868812214173756),(544,114852565094406983399596124),(546,563016481593065532),(548,8634112154473641828406),(561,2351296),(562,886401642377635721902182293551),(564,8120705072),(566,213856219643910),(567,13651153631026661179442),(571,222652312666118),(572,224851335921670),(573,224853617901608),(574,3449143),(576,3514655),(584,16175161559),(586,1139543212648005808),(588,1499200),(589,3186983),(591,3186987),(600,3547439),(601,3186995),(609,3547447),(612,13208332681418425950255),(616,3547457),(618,28110587807869520008265734),(619,3318099),(624,3514703),(626,3187027),(631,14315231909132372639788),(642,3481959),(645,1139543212648317098),(658,3416435),(659,3449203),(673,62126769537071),(676,1581209),(751,3547423),(758,1499289),(784,216198623187353614),(796,1918659564040838266886),(797,32340684347767820887670790),(823,8634112159971199967296),(824,1914056233065988110),(837,68727597850712),(840,175930249584669),(866,198463056855046),(869,1139547610761756872),(874,1139543212648112304),(876,16175128791),(877,1949911),(888,2039991),(895,1441220608355999797),(902,157236001693710),(915,1747432393037717551),(917,1819489987075645487),(932,175929444278319),(972,118761685827734),(979,9150404784419448447030),(984,183623408468015),(988,19193520150),(1005,891425031574052344718489354278),(1013,1010267275345448851108805279782),(1015,1581239),(1025,9335151511563211907253),(1035,1396179110094872614),(1037,132504104632497),(1038,8855473083357954695207),(1039,30239724191769),(1046,118761685926038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568614,get4 s2568614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x15400ec01d03c5 0x3c00380288067 0x160423285a08053 0x20a01ac59f0b4e) (w 0x141401a82bb0416 0x3c014801b04d2 0xca006c00d000e 0x74c240801b871e)) (q (w 0x1c2c080298b3e 0xc1c3cc4033801e 0x1fc047855f0b56 0x9440a7804f00f6) (w 0x16841de831706da 0x167c2c080eb0066 0x141421e800d000e 0x3a019c00f04d2))) (q (q (w 0x45c04140218042 0xc142a1820b0042 0xa54019402184d2 0x77c2b34033801e) (w 0x20742c5800d103e 0xa2019c033001e 0xa542c040218042 0x35a010c0210053)) (q (w 0x18ec23c818509d6 0x13c021808b011e 0x3ac1d9836d023e 0x16a42d083bd0cde) (w 0xa5413485050b3e 0x8404c85250052 0x21c02c85c68043 0x9a424083050036)))) (q (q (q (w 0x174440e85a303a6 0xcc010858b0b82 0x342168007001e 0x1254004812e800f) (w 0x42c055881b02a2 0x4d40034009819e 0x6142078140801b 0x13c021808b0c76)) (q (w 0x3ac1b88061029e 0x169c2c085a1077a 0x149c13485050b3e 0xb6c007401b847a) (w 0xce02a83228043 0x10c045815d0c75 0x12040f182f7003a 0x11f440b852704ba))) (q (q (w 0x4f40ca4035847a 0x51a019c033006a 0x1cac045863b0092 0x11a408081c1031e) (w 0x170c2df80df037a 0xc1401088170066 0x3c11e847d04d2 0xec406482d88043)) (q (w 0xd611784cd076e 0xfd201bc13b0655 0xc20784b501f6 0x10c00c80038c76) (w 0x8bc266813d03c6 0x162408f823d0a4e 0xdc1aa837106b2 0x9a428284490472))))) (q (q (q (q (w 0x162401a81950b0e 0x3c01085870b1a 0x2421e800d0036 0x1b5200dc00f000e) (w 0x1b2c005819502ae 0x142c1dd83b9022e 0x1f6c10b85088017 0x53c080804f023e)) (q (w 0x19bc07584c901be 0xf442cf85810b42 0x861348505087a 0x1592019c0eb0065) (w 0x37c0b9803583ce 0x13ba019c033006f 0xd84076828b08da 0x9a41828147076e))) (q (q (w 0x1f6c12b86c48073 0x56401c813b00c2 0x654032819902ba 0x162403e830f00aa) (w 0xf4401985870892 0x9a4282842d087a 0x6c216800b0042 0x1c0fa800f0012)) (q (w 0x974240801c8013 0x5bc13380148017 0x1334298803d02f6 0x11dc07380da802b) (w 0x22c08f8119067e 0x78c191800b0086 0x205c29382690a0a 0x15411e847d01d6)))) (q (q (q (w 0x11e43f5401b801e 0x10c0458109023e 0x149c0f182f70646 0x14140758355047a) (w 0x172402a801d84d2 0x3c1e8801b003e 0x142427282bc8037 0x764168826706ea)) (q (w 0x38c0dd868b02f6 0x86205822f0a62 0x51c31d810902f5 0x22c0108817028a) (w 0x12040f1870d0086 0xc14117853104ba 0x8f4293847d04d2 0x171402a840b0b7e))) (q (q (w 0xf44007801b0b86 0x71c14684d48037 0x1bc08681a7088a 0x3b400c80608043) (w 0x78c06581990042 0xfd429e825d0902 0x1414026823d0a4e 0x86117853104d2)) (q (w 0x16343d3858900aa 0x161c009858f0892 0x3411e85270036 0x360048007001e) (w 0x1e641a6825106ad 0x23c2d582ff105a 0x70400780eb00f6 0x8f423e82690a0a)))))) (q (q (q (q (q (w 0xd2009c00f01d6 0xda00dc1e300fe 0xeec004800f0026 0x260fa8007001a) (w 0x154005833f0039 0x2e007842d07a2 0x154005801b01bd 0x1c0068009001e)) (q (w 0x42423c8376800f 0x4540a2801904ca 0x87415d400980c2 0x3a400385848017) (w 0x43c0d88802800f 0x4e3388268801b 0x1e0078137000d 0x162a00ac40b0029))) (q (q (w 0x154007401b8052 0x167440b872a803b 0x51c0a2811f08ee 0x78c04580850986) (w 0xa600782390962 0x16ea019c0ef001d 0xda417c8307061a 0x159c01983310f32)) (q (w 0xa4070859d0e92 0x974270822f099a 0x32c053807f00f6 0x23c2d582390bbe) (w 0x1682014c00f03c6 0x3c01485c7052a 0x1e400880c48053 0x2ac006810b05ba)))) (q (q (q (w 0x32c2d580a70052 0x8e40f185df011e 0x740e6814b001e 0x1c0cf8585000e) (w 0x460cf8006801b 0x58c0ae80150b9d 0x8cc117819503ee 0xa540f285a8802b)) (q (w 0x2ca00ec5d10ad6 0x9443d8827b0d22 0x171c2b383070f32 0x21403d819502c6) (w 0x138406e808b00fe 0x16ac00e80cb09a2 0x1fc12e84810e1a 0x34008823903c6))) (q (q (w 0x760078055001e 0x18e4155827b0545 0x764207840d08f6 0x51c0af815b0376) (w 0x28c08b82b70026 0x138407e80d5017a 0x3c11c84b104ba 0x174c2b585a900f6)) (q (w 0x1fc04285cb0ba2 0xfc04140138116 0x3042b880d10186 0xf04220820b064e) (w 0x16842d1855f02c2 0x16ea014c0a70b4e 0xadc0a381bb08de 0x35405e80a3022e))))) (q (q (q (q (w 0x149c11c84b101fa 0x158c03d800f047a 0x32c05381e300fe 0x4c014825d0902) (w 0x54117853d0a42 0x16ac0f1807f069e 0x120406580a70e1a 0x7402a800f04ba)) (q (w 0x3c008800d000e 0x4631d8146801b 0x120438686d90b55 0x1c006805504ba) (w 0x34a003c585001e 0x1bc4003400d805a 0x1fbc14a859c8027 0x562db8007001e))) (q (q (w 0xae200ec21b0079 0x7440cb40218042 0xb60e680148053 0x66401c813b0011) (w 0x8e42588065067e 0xc612a80308067 0x1c9c24d80f30021 0x126c0d0401182ba)) (q (w 0x574395872708ee 0x51c1c883f4806b 0x6400b80a10f62 0x4639380110966) (w 0x5c00cc09f028d 0x1c9c01a849f0002 0x42000c15900ca 0x8f4293825d09c2)))) (q (q (q (w 0x4602a82390962 0x104036806b08dd 0x8f4293827303c6 0x19c03481d8802f) (w 0xde24c8006806b 0xca01dc1350029 0x17242e1832b02b2 0x8e402a807d061e)) (q (w 0x18ec12b80608067 0x5640ae803901ca 0x15c41958199003a 0x342da85b30396) (w 0x19411c805509a2 0x3c1e8830f00fa 0x18412b8002801b 0x5740cc80390276))) (q (q (w 0x172c195833f02b2 0x194019800d0b8a 0x6e402a830f00fa 0x149c11c84d107a2) (w 0x1c01d800f047a 0xdc009802d002a 0xcac37f80008007 0x625884d10b86)) (q (w 0x16c2006c0650061 0xf0c1c7800d0db6 0x974270800f00aa 0x154187807d0002) (w 0x3c0dc8239071e 0xb4c1c08062803b 0x28423782bd048a 0x1cac39384d70966))))))) (q (q (q (q (q (w 0x1bfc195815902ba 0x6e4006803189a2 0x8f4293825d09c2 0x1f4032823900aa) (w 0x127c00c400d861e 0xcac0ac872701ca 0x3400e40198962 0x154187807d0002)) (q (w 0x3c11c83d10372 0xd440bb4001871e 0x28423783f505ce 0xbc2598031028e) (w 0x32c19580190e4e 0x14c4258825d0902 0x1bfc11e8527045e 0x5c01a823909a2))) (q (q (w 0x2400580e4801b 0x7c195819902b2 0x12c402a85c90b86 0xc3c03e80650472) (w 0x16fc008832a8013 0xc3c03e80650472 0x3419f80208017 0x102c37f800b0816)) (q (w 0x8e426880550012 0xb401b80030002 0x1c0dc800f0026 0x412000c01507a2) (w 0x1ee4065807b014e 0x3c02a8001001e 0x1e187800e8007 0x3c03e81db061d)))) (q (q (q (w 0x3fc00340098002 0x120400140098012 0x24a004c00904ba 0xc1c06380f701ea) (w 0x1882005c0010012 0xebc02a85b702c6 0x23c0cf800f0b3a 0x3c00d800b0b56)) (q (w 0xaa005c6f1026a 0x1a005c00b033e 0x1244003c5ab011e 0x242f685850016) (w 0xdec18582988017 0x405d8009068e 0x46014800e801b 0x26c05782910671))) (q (q (w 0x460f880108027 0x1740c180130095 0x9c0048365018e 0x2d400240138002) (w 0x241b2805d0026 0x1c00083490176 0x7c41a48011001a 0x162c2800b0b3a)) (q (w 0x1ec0f680810049 0x40298182801b 0x31c006800b0692 0xd2400081830456) (w 0x161400382230016 0x3c022859c800f 0x1c01185ab0b0a 0x88c00583490002))))) (w 0x118c0014001800a 0x485490002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h86 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568614 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1490,(R (R Z2960 u123 123) u125 125),(R u1 Z8 1)⟩,⟨(R u15 Z519 15),(R u109 Z1887 109),Z3337,(R u15 Z519 15)⟩,⟨Z970,Z2253,Z3774,Z970⟩,⟨Z1235,Z2682,Z4035,Z1235⟩⟩,⟨⟨(R u65 Z128 65),Z1516,Z3004,(R u65 Z128 65)⟩,⟨(R Z563 u79 79),(R u39 Z1971 39),Z3500,(R Z563 u79 79)⟩,⟨Z1043,(R (R u109 Z2326 109) u125 125),Z3826,Z1043⟩,⟨Z1280,Z2733,Z4074,Z1280⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u92 Z1649 92),(R Z3198 u61 61),(R (R Z298 u66 66) u86 86)⟩,⟨Z681,(R u109 Z2091 109),Z3578,Z681⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3875,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2804 u86 86) u114 114),Z4154,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z404,Z1799,(R u63 Z3265 63),Z404⟩,⟨Z917,(R u98 Z2157 98),Z3686,Z917⟩,⟨Z1190,Z2643,Z3929,Z1190⟩,⟨(R u92 Z1437 92),Z2897,(R u92 Z1437 92),(R u92 Z1437 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1499 u95 95) u125 125),Z2965,(R u65 Z28 65)⟩,⟨Z528,(R u34 Z1910 34),Z3445,Z528⟩,⟨(R u18 Z983 18),Z2265,Z3793,(R u18 Z983 18)⟩,⟨Z1245,(R Z2696 u114 114),Z4045,Z1245⟩⟩,⟨⟨Z173,Z1530,(R Z3016 u114 114),Z173⟩,⟨(R u15 Z619 15),Z2011,Z3538,(R u15 Z619 15)⟩,⟨Z1065,(R (R Z2351 u45 45) u48 48),Z3839,Z1065⟩,⟨(R u18 Z1305 18),(R Z2748 u125 125),Z4078,(R u18 Z1305 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1735 98),Z3220,(R u15 Z314 15)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u109 Z2103 109),Z3596,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1158,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3883,Z1158⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z2843 127),Z4160,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1826 98),(R u63 Z3271 63),(R u1 Z421 1)⟩,⟨Z934,(R (R Z2191 u47 47) u59 59),Z3704,Z934⟩,⟨Z1197,Z2647,Z3938,Z1197⟩,⟨(R u92 Z1444 92),(R Z2910 u128 128),(R u92 Z1444 92),(R u92 Z1444 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1503,Z2978,(R u1 Z99 1)⟩,⟨Z532,(R u98 Z1936 98),Z3464,Z532⟩,⟨(R u82 Z1009 82),(R u109 Z2306 109),Z3805,(R u82 Z1009 82)⟩,⟨(R Z1256 u17 17),Z2719,Z4050,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),Z1542,(R (R Z3093 u28 28) u59 59),(R u1 Z212 1)⟩,⟨(R u15 Z632 15),Z2053,Z3543,(R u15 Z632 15)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u109 Z2364 109),Z3858,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u82 Z1323 82),Z2753,Z4122,(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1746,(R (R Z3224 u125 125) u128 128),(R u39 (R u15 Z318 15) 39)⟩,⟨Z814,(R u34 Z2119 34),Z3619,Z814⟩,⟨(R Z1179 u95 95),Z2598,Z3900,(R Z1179 u95 95)⟩,⟨(R u92 Z1425 92),Z2859,Z4164,(R u92 Z1425 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1836 98),Z3319,(R u65 Z443 65)⟩,⟨(R Z940 u17 17),(R Z2217 u123 123),Z3722,(R Z940 u17 17)⟩,⟨Z1215,Z2656,(R (R Z3952 u48 48) u112 112),Z1215⟩,⟨Z1455,Z2932,Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1510,Z2995,(R u1 Z103 1)⟩,⟨Z554,(R u98 Z1944 98),Z3491,Z554⟩,⟨Z1027,(R u109 Z2313 109),Z3810,Z1027⟩,⟨Z1268,(R (R Z2726 u55 55) u61 61),Z4061,Z1268⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1629 u16 16) u28 28) u31 31),(R u92 Z3113 92),(R u65 Z237 65)⟩,⟨(R u109 Z654 109),Z2074,Z3572,(R u109 Z654 109)⟩,⟨Z1129,(R Z2381 u112 112),Z3866,Z1129⟩,⟨Z1341,Z2781,(R (R Z4138 u48 48) u112 112),Z1341⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1780,(R Z3228 u125 125),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2145 98),Z3639,(R (R Z825 u79 79) u112 112)⟩,⟨Z1184,(R (R Z2620 u55 55) u59 59),Z3912,Z1184⟩,⟨(R u92 Z1430 92),(R Z2883 u55 55),(R u92 Z1430 92),(R u92 Z1430 92)⟩⟩,⟨⟨(R u65 Z452 65),(R u39 Z1855 39),Z3327,(R u65 Z452 65)⟩,⟨Z960,Z2223,Z3756,Z960⟩,⟨Z1225,Z2678,Z4019,Z1225⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1495 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z522,(R u109 Z1898 109),Z3339,Z522⟩,⟨(R u18 Z971 18),Z2257,Z3787,(R u18 Z971 18)⟩,⟨Z1236,Z2690,Z4039,Z1236⟩⟩,⟨⟨(R u65 Z129 65),Z1520,Z3010,(R u65 Z129 65)⟩,⟨(R (R Z588 u16 16) u28 28),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3505,(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1048 u17 17),(R (R u109 Z2327 109) u125 125),Z3830,(R Z1048 u17 17)⟩,⟨(R Z1282 u81 81),Z2736,Z4075,(R Z1282 u81 81)⟩⟩,⟨⟨Z300,(R (R Z1656 u95 95) u128 128),(R Z3199 u61 61),Z300⟩,⟨Z721,Z2093,Z3579,Z721⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3880,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 Z2834 127),Z4156,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1801 34),(R u63 Z3266 63),(R u1 Z411 1)⟩,⟨Z922,(R u98 Z2160 98),Z3688,Z922⟩,⟨Z1191,(R Z2644 u123 123),(R (R Z3931 u48 48) u112 112),Z1191⟩,⟨(R u92 Z1438 92),(R Z2906 u128 128),(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1500,Z2966,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z529 15),(R u34 Z1911 34),Z3460,(R u15 Z529 15)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2269,Z3799,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1247,(R Z2697 u114 114),Z4046,Z1247⟩⟩,⟨⟨(R u1 Z205 1),Z1533,(R Z3017 u114 114),(R u1 Z205 1)⟩,⟨(R u15 Z620 15),(R u39 Z2014 39),Z3539,(R u15 Z620 15)⟩,⟨Z1069,(R u109 Z2361 109),Z3841,Z1069⟩,⟨(R u18 Z1306 18),(R Z2750 u125 125),(R (R Z4115 u48 48) u112 112),(R u18 Z1306 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1736 98),Z3221,(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2106,Z3613,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1171,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3884,Z1171⟩,⟨(R u92 Z1421 92),(R u127 Z2847 127),Z4161,(R u92 Z1421 92)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1827 98),(R u63 Z3273 63),(R u1 Z423 1)⟩,⟨Z935,(R (R Z2193 u47 47) u59 59),Z3706,Z935⟩,⟨Z1200,Z2652,Z3939,Z1200⟩,⟨Z1447,(R Z2911 u128 128),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1504,(R Z2991 u50 50),(R u1 Z100 1)⟩,⟨Z542,(R u98 Z1937 98),Z3465,Z542⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u109 Z2307 109),Z3806,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R Z1260 u17 17),(R (R Z2721 u55 55) u61 61),(R (R Z4056 u48 48) u112 112),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1606,(R (R Z3094 u28 28) u59 59),(R u65 Z226 65)⟩,⟨(R Z643 u45 45),Z2056,Z3553,(R Z643 u45 45)⟩,⟨(R u18 Z1077 18),(R u109 Z2365 109),Z3860,(R u18 Z1077 18)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2755,(R (R Z4135 u48 48) u112 112),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u39 Z319 39),(R u39 Z1752 39),(R (R Z3225 u125 125) u128 128),(R u39 Z319 39)⟩,⟨Z815,(R u34 Z2122 34),Z3620,Z815⟩,⟨(R Z1180 u95 95),(R (R Z2615 u55 55) u59 59),Z3901,(R Z1180 u95 95)⟩,⟨(R u92 Z1427 92),Z2872,Z4167,(R u92 Z1427 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1837 98),Z3321,(R u65 Z446 65)⟩,⟨(R Z941 u17 17),(R Z2219 u123 123),Z3724,(R Z941 u17 17)⟩,⟨Z1216,Z2665,Z3955,Z1216⟩,⟨Z1464,(R (R Z2933 u59 59) u61 61),Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1512,Z2997,(R u65 Z125 65)⟩,⟨Z558,(R u98 Z1948 98),Z3495,Z558⟩,⟨Z1037,(R u109 Z2315 109),Z3813,Z1037⟩,⟨Z1273,Z2729,Z4064,Z1273⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1630 u16 16) u31 31),(R (R Z3118 u123 123) u128 128),(R u65 Z238 65)⟩,⟨(R u109 Z663 109),Z2080,Z3574,(R u109 Z663 109)⟩,⟨Z1130,(R u127 (R u109 Z2420 109) 127),Z3868,Z1130⟩,⟨Z1355,Z2782,(R (R Z4139 u48 48) u112 112),Z1355⟩⟩,⟨⟨Z388,Z1781,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z388⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2148 98),Z3641,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1186,Z2624,Z3914,Z1186⟩,⟨(R u92 Z1432 92),(R Z2884 u55 55),(R u92 Z1432 92),(R u92 Z1432 92)⟩⟩,⟨⟨Z512,(R u39 Z1868 39),Z3328,Z512⟩,⟨Z962,Z2226,Z3763,Z962⟩,⟨Z1226,Z2679,(R (R Z4025 u48 48) u112 112),Z1226⟩,⟨Z1478,Z2947,Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1496 u95 95) u125 125),(R Z2963 u125 125),(R u65 Z24 65)⟩,⟨(R u15 Z524 15),(R (R Z1901 u97 97) u103 103),Z3341,(R u15 Z524 15)⟩,⟨(R u18 Z974 18),Z2258,Z3789,(R u18 Z974 18)⟩,⟨Z1239,Z2691,(R (R Z4041 u48 48) u112 112),Z1239⟩⟩,⟨⟨(R u65 Z130 65),Z1527,(R Z3013 u114 114),(R u65 Z130 65)⟩,⟨(R (R Z590 u16 16) u28 28),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3517,(R (R Z590 u16 16) u28 28)⟩,⟨Z1063,(R (R u109 Z2328 109) u125 125),Z3835,Z1063⟩,⟨(R Z1285 u81 81),Z2742,Z4076,(R Z1285 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u34 Z1723 34),(R Z3200 u61 61),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z735 15),(R u109 Z2096 109),Z3591,(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3881,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u92 Z1370 92),(R u127 Z2837 127),Z4157,(R u92 Z1370 92)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1802 34),(R u63 Z3268 63),(R u1 Z417 1)⟩,⟨Z924,Z2170,Z3697,Z924⟩,⟨Z1192,(R Z2645 u123 123),Z3934,Z1192⟩,⟨(R u92 Z1439 92),(R Z2907 u128 128),(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩⟩,⟨⟨⟨Z88,Z1501,Z2968,Z88⟩,⟨(R u15 Z530 15),(R u34 Z1922 34),Z3462,(R u15 Z530 15)⟩,⟨(R u82 Z1000 82),(R Z2275 u112 112),Z3800,(R u82 Z1000 82)⟩,⟨Z1248,(R Z2699 u114 114),Z4048,Z1248⟩⟩,⟨⟨(R u1 Z207 1),Z1536,Z3071,(R u1 Z207 1)⟩,⟨(R u15 Z621 15),(R u39 Z2017 39),Z3540,(R u15 Z621 15)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u109 Z2362 109),Z3849,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z2751 u125 125),Z4118,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1739 98),Z3222,(R u39 Z316 39)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u109 Z2109 109),Z3614,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3885,(R Z1176 u95 95)⟩,⟨(R u92 Z1423 92),(R u127 Z2850 127),Z4162,(R u92 Z1423 92)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1828 98),Z3317,(R u1 Z424 1)⟩,⟨Z936,(R (R Z2195 u47 47) u59 59),Z3719,Z936⟩,⟨Z1202,Z2654,Z3944,Z1202⟩,⟨Z1452,Z2912,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1507,Z2992,(R u1 Z101 1)⟩,⟨Z546,(R u98 Z1942 98),Z3467,Z546⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u109 Z2309 109),Z3808,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1262,(R (R Z2722 u55 55) u61 61),Z4059,Z1262⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R Z3096 u28 28) u59 59),(R u65 Z231 65)⟩,⟨(R u109 Z651 109),(R (R Z2059 u103 103) u112 112),Z3559,(R u109 Z651 109)⟩,⟨(R u18 Z1087 18),Z2374,Z3861,(R u18 Z1087 18)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R Z2776 u50 50),(R (R Z4136 u48 48) u112 112),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u39 Z1763 39),(R (R Z3226 u125 125) u128 128),(R u39 (R u15 Z320 15) 39)⟩,⟨Z817,(R u34 Z2125 34),Z3632,Z817⟩,⟨(R Z1181 u95 95),(R (R Z2616 u55 55) u59 59),Z3903,(R Z1181 u95 95)⟩,⟨(R u92 Z1428 92),(R Z2880 u55 55),(R u92 Z1428 92),(R u92 Z1428 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),Z3323,(R u65 Z449 65)⟩,⟨Z948,(R Z2221 u123 123),Z3745,Z948⟩,⟨Z1217,(R Z2670 u50 50),Z3957,Z1217⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1513,Z2998,(R u65 Z126 65)⟩,⟨(R Z559 u79 79),(R u98 Z1949 98),Z3496,(R Z559 u79 79)⟩,⟨Z1038,(R (R u109 Z2323 109) u125 125),Z3817,Z1038⟩,⟨Z1274,Z2730,(R (R Z4070 u48 48) u112 112),Z1274⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1631 u16 16) u28 28) u31 31),Z3177,(R u65 Z239 65)⟩,⟨(R u109 Z664 109),(R (R Z2086 u33 33) u45 45),Z3575,(R u109 Z664 109)⟩,⟨Z1132,Z2488,Z3873,Z1132⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z2793,(R (R Z4140 u48 48) u112 112),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z400,(R (R Z1793 u97 97) u103 103),(R u127 Z3260 127),Z400⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3665,(R u82 Z907 82)⟩,⟨Z1187,(R Z2641 u123 123),Z3923,Z1187⟩,⟨(R u92 Z1433 92),Z2889,(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z1877 u33 33) u45 45),Z3333,(R u15 Z513 15)⟩,⟨(R Z964 u81 81),Z2233,Z3765,(R Z964 u81 81)⟩,⟨Z1227,Z2680,Z4030,Z1227⟩,⟨Z1479,Z2948,Z1479,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1497 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u15 Z525 15),(R u34 Z1906 34),Z3437,(R u15 Z525 15)⟩,⟨(R u18 Z982 18),Z2259,Z3792,(R u18 Z982 18)⟩,⟨Z1242,Z2693,Z4044,Z1242⟩⟩,⟨⟨Z139,Z1529,(R Z3015 u114 114),Z139⟩,⟨Z618,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3524,Z618⟩,⟨Z1064,Z2329,Z3837,Z1064⟩,⟨(R u18 Z1293 18),(R Z2747 u125 125),Z4077,(R u18 Z1293 18)⟩⟩,⟨⟨(R u39 Z310 39),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3201 u61 61),(R u39 Z310 39)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u109 Z2102 109),Z3594,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2525,Z3882,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u92 Z1375 92),(R u127 Z2841 127),Z4158,(R u92 Z1375 92)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1813 34),(R u63 Z3269 63),(R u1 Z420 1)⟩,⟨Z926,Z2174,Z3703,Z926⟩,⟨Z1196,(R Z2646 u123 123),Z3936,Z1196⟩,⟨(R u92 Z1440 92),(R Z2909 u128 128),(R u92 Z1440 92),(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1502,Z2969,(R u1 Z89 1)⟩,⟨(R u15 Z531 15),(R u98 Z1932 98),Z3463,(R u15 Z531 15)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u109 Z2303 109),Z3803,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1251,Z2700,Z4049,Z1251⟩⟩,⟨⟨(R u1 Z211 1),Z1539,(R Z3092 u59 59),(R u1 Z211 1)⟩,⟨(R u15 Z630 15),(R u39 Z2021 39),Z3542,(R u15 Z630 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u109 Z2363 109),Z3854,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u82 Z1319 82),(R Z2752 u125 125),Z4120,(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3223,(R u15 Z317 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z2114 u97 97),Z3615,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),Z2594,Z3886,(R Z1177 u95 95)⟩,⟨(R u92 Z1424 92),(R Z2855 u103 103),Z4163,(R u92 Z1424 92)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1829 98),Z3318,(R u1 Z426 1)⟩,⟨(R Z938 u17 17),(R (R Z2196 u47 47) u59 59),Z3721,(R Z938 u17 17)⟩,⟨Z1213,Z2655,Z3946,Z1213⟩,⟨Z1453,Z2922,Z1453,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1509,Z2994,(R u1 Z102 1)⟩,⟨Z547,(R u98 Z1943 98),Z3488,Z547⟩,⟨Z1023,(R u109 Z2311 109),Z3809,Z1023⟩,⟨Z1265,(R (R Z2724 u55 55) u61 61),Z4060,Z1265⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1628 u28 28) u31 31),Z3111,(R u65 Z232 65)⟩,⟨(R u109 Z653 109),Z2064,Z3560,(R u109 Z653 109)⟩,⟨(R u18 Z1089 18),Z2375,Z3864,(R u18 Z1089 18)⟩,⟨(R u82 Z1332 82),(R Z2779 u50 50),(R (R Z4137 u48 48) u112 112),(R u82 Z1332 82)⟩⟩,⟨⟨Z332,(R u39 Z1765 39),(R (R Z3227 u125 125) u128 128),Z332⟩,⟨Z820,(R u34 Z2128 34),Z3635,Z820⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),(R (R Z3909 u48 48) u112 112),Z1182⟩,⟨(R u92 Z1429 92),(R Z2881 u55 55),(R u92 Z1429 92),(R u92 Z1429 92)⟩⟩,⟨⟨(R u65 Z450 65),Z1852,Z3325,(R u65 Z450 65)⟩,⟨Z950,(R Z2222 u123 123),Z3749,Z950⟩,⟨Z1218,(R Z2673 u50 50),Z3960,Z1218⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1515,Z3003,(R u65 Z127 65)⟩,⟨(R Z561 u79 79),(R u39 Z1965 39),Z3498,(R Z561 u79 79)⟩,⟨Z1039,(R (R u109 Z2325 109) u125 125),Z3823,Z1039⟩,⟨Z1277,Z2732,Z4073,Z1277⟩⟩,⟨⟨Z275,(R u92 Z1644 92),Z3195,Z275⟩,⟨(R Z665 u79 79),(R (R Z2089 u33 33) u45 45),Z3577,(R Z665 u79 79)⟩,⟨Z1135,Z2499,Z3874,Z1135⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2802 u86 86) u114 114),Z4153,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z402,(R (R Z1795 u97 97) u103 103),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z402⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R u98 Z2154 98),Z3684,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114)⟩,⟨Z1189,(R Z2642 u123 123),Z3925,Z1189⟩,⟨(R u92 Z1436 92),Z2895,(R u92 Z1436 92),(R u92 Z1436 92)⟩⟩,⟨⟨(R u15 Z518 15),(R u109 Z1886 109),Z3335,(R u15 Z518 15)⟩,⟨(R Z967 u81 81),Z2252,Z3773,(R Z967 u81 81)⟩,⟨(R Z1229 u86 86),Z2681,Z4034,(R Z1229 u86 86)⟩,⟨Z1481,(R (R Z2959 u123 123) u125 125),Z1481,Z1481⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
