import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2397854 : Store4 := (node (node (node (node (node (lf 155655) (lf 106114751783085) (lf 1827031) (lf 105563317338136)) (node (lf 96217938911367) (lf 136902151184567) (lf 16175177901) (lf 14362001466)) (node (lf 119307817394327) (lf 4899528713) (lf 1949918) (lf 119307817394327)) (node (lf 1876137) (lf 133605092909203) (lf 3490127) (lf 1876137))) (node (node (lf 11208351879) (lf 8855301943827497320592) (lf 1876195) (lf 136349911810076)) (node (lf 5570256915) (lf 1414162721943142426) (lf 132507057856721) (lf 13825065027)) (node (lf 10537361555) (lf 13758980235) (lf 3522841) (lf 10537361555)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3490145) (lf 127005875364007))) (node (node (lf 10403029131) (lf 12148170901) (lf 127008828350631) (lf 12885426211)) (node (lf 17044108140551) (lf 106115221553312) (lf 134156727894194) (lf 133055269191766)) (node (lf 8191075032088930599054) (lf 131405532684431) (lf 3359023) (lf 8191075032088930599054)) (node (lf 58827831894059) (lf 136903762043093) (lf 3277173) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 100617260679318) (lf 136904835915977) (lf 131953073193006)) (node (lf 118207768879239) (lf 56630687948871) (lf 1693419988130267192) (lf 16107044970)) (node (lf 864779649611399312) (lf 62128917192721) (lf 3506497) (lf 864779649611399312)) (node (lf 131403519221903) (lf 122060556353738) (lf 9663963152) (lf 131403519221903)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 14967038111) (lf 15369175064)) (node (lf 7600770206283894702214) (lf 106115288703129) (lf 16175194343) (lf 15435874362)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 3227907) (lf 7969822190145161576596)) (node (lf 1026919682631073954) (lf 7852433429) (lf 3342675) (lf 1026919682631073954))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 1892455) (lf 105563719991326)) (node (lf 12013723795) (lf 1581229) (lf 1085498367919390896) (lf 13825212494)) (node (lf 711654513434574986) (lf 6241787981) (lf 3440927) (lf 711654513434574986)) (node (lf 3288670247) (lf 999917878962176198) (lf 3359079) (lf 3288670247))) (node (node (lf 13624270987) (lf 2007221) (lf 8781695141208057757862) (lf 14362632278)) (node (lf 47830836371475) (lf 811075) (lf 66528305913909) (lf 16241279072)) (node (lf 999886538786652302) (lf 8781650092566125297806) (lf 3277107) (lf 999886538786652302)) (node (lf 11879686315) (lf 136903762026649) (lf 3375481) (lf 11879686315))) (node (node (lf 25840603750407) (lf 35737953558553) (lf 132506789159081) (lf 113261912113206)) (node (lf 118209782145171) (lf 113812943986823) (lf 136905574121688) (lf 136355548954736)) (node (lf 811043) (lf 132505178595473) (lf 3195205) (lf 811043)) (node (lf 1071953480082833550) (lf 120960373571738) (lf 105562780467216) (lf 1071953480082833550)))) (node (node (node (lf 89070240874630) (lf 106114751766673) (lf 193520556802128) (lf 136349643374616)) (node (lf 7674638247921714299016) (lf 136902151184553) (lf 16040911023) (lf 16643981370)) (node (lf 1269787) (lf 15638077641) (lf 3326211) (lf 1269787)) (node (lf 88858040197222780681601030) (lf 16443449557) (lf 3490135) (lf 88858040197222780681601030))) (node (node (lf 110511187370119) (lf 1089970077883973778) (lf 1612345848116068390) (lf 10604068894)) (node (lf 14161436819) (lf 105565197271196) (lf 7852679267) (lf 13825294414)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 3178789) (lf 8117288054694580748428)) (node (lf 11342766217) (lf 1777753) (lf 3211625) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 1396146674501730326) (lf 1908841) (lf 1335402)) (node (lf 47832446984199) (lf 1679561) (lf 16443662549) (lf 1876074)) (node (lf 106113677910169) (lf 53331750412365) (lf 3424567) (lf 106113677910169)) (node (lf 15906250925) (lf 1117012018962530456) (lf 3539321) (lf 15906250925))) (node (node (lf 87420906365063) (lf 66524816023605) (lf 9150634525732254580904) (lf 15369420854)) (node (lf 118209782145159) (lf 127007486173319) (lf 136904768684216) (lf 118209782145159)) (node (lf 1859747) (lf 941365585509941392) (lf 3342661) (lf 1859747)) (node (lf 35737416622121) (lf 53332555702301) (lf 9664544784) (lf 35737416622121)))) (node (node (node (lf 2617368583) (lf 132504104607889) (lf 126459139874978) (lf 117658213859356)) (node (lf 1812111379) (lf 9150449853405433594024) (lf 1657386792527921232) (lf 126456722931776)) (node (lf 32437673615379) (lf 1663051) (lf 3514795) (lf 32437673615379)) (node (lf 127005338443943) (lf 1761367) (lf 3318163) (lf 127005338443943))) (node (node (lf 1138699) (lf 7852204085) (lf 131407277777095) (lf 12214255651)) (node (lf 99516339658901) (lf 175926222979120) (lf 134706483716275) (lf 14362083414)) (node (lf 157232243359758) (lf 1504246261309063238) (lf 3326245) (lf 157232243359758)) (node (lf 15637815465) (lf 53332287348761) (lf 3457393) (lf 15637815465))) (node (node (lf 918828892453732493) (lf 101167352135846) (lf 108807456308923179341512744) (lf 16644333688)) (node (lf 87421443301511) (lf 1876181) (lf 9150688575524852891828) (lf 15435907174)) (node (lf 106113677893777) (lf 62127843434513) (lf 3350935) (lf 106113677893777)) (node (lf 26941189316623) (lf 14832787659) (lf 3383707) (lf 26941189316623))) (node (node (lf 113810124972175) (lf 101717107974297) (lf 7181459531) (lf 136351656640566)) (node (lf 10330573028832560988180) (lf 1035945575462789254) (lf 2007277) (lf 10330573028832560988180)) (node (lf 1417379) (lf 133605092925651) (lf 3342667) (lf 1417379)) (node (lf 35737416605713) (lf 14832738461) (lf 86871619387416) (lf 35737416605713))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524526737) (lf 1827023) (lf 113259898847256)) (node (lf 113810124955783) (lf 101717107875993) (lf 132507057627309) (lf 786490)) (node (lf 119307280490633) (lf 7047094345) (lf 3162371) (lf 119307280490633)) (node (lf 1482925) (lf 16309182611) (lf 3539279) (lf 1482925))) (node (node (lf 13355835527) (lf 8855301943827497287824) (lf 1908965) (lf 10603487262)) (node (lf 5570453523) (lf 12953493661) (lf 132507057660081) (lf 14362001475)) (node (lf 10537361547) (lf 13893197963) (lf 3244315) (lf 10537361547)) (node (lf 127005338427527) (lf 1540278906820018198) (lf 3514795) (lf 127005338427527))) (node (node (lf 13624254603) (lf 16443154611) (lf 131407143297191) (lf 13825064995)) (node (lf 30238650343447) (lf 581699) (lf 134156727763122) (lf 136353804124246)) (node (lf 999887088878043286) (lf 8781650092566125297862) (lf 3457327) (lf 999887088878043286)) (node (lf 96218878664843) (lf 119311441764505) (lf 3309941) (lf 96218878664843))) (node (node (lf 43432789811215) (lf 1515577) (lf 136904835915945) (lf 12214288438)) (node (lf 118209782161559) (lf 47834057990151) (lf 1693419988130136120) (lf 16241279082)) (node (lf 319523) (lf 132505178595533) (lf 3522881) (lf 319523)) (node (lf 792729753094504590) (lf 999920077649821850) (lf 95667175669776) (lf 792729753094504590)))) (node (node (node (lf 1204363) (lf 132503030849705) (lf 14966972575) (lf 126454038577176)) (node (lf 7600842263877932630150) (lf 136902151184565) (lf 16175194319) (lf 868410)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 3260675) (lf 7969822186296669536392)) (node (lf 1368103) (lf 14564368595) (lf 3359063) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 57731273252903) (lf 113260301500446)) (node (lf 14161207443) (lf 1581213) (lf 1085498367650955440) (lf 13825253454)) (node (lf 10805813403) (lf 14832738507) (lf 3473695) (lf 10805813403)) (node (lf 7046897705) (lf 999917878962176150) (lf 3424615) (lf 7046897705))) (node (node (lf 11476885643) (lf 1499191) (lf 1044962122311188646) (lf 1876131)) (node (lf 47832446984211) (lf 696393) (lf 13724904574675183108148) (lf 16643981408)) (node (lf 88521357631641) (lf 8781650092566125265038) (lf 3309875) (lf 88521357631641)) (node (lf 1417387) (lf 136903761928345) (lf 3424633) (lf 1417387))) (node (node (lf 43433863667727) (lf 66524816023607) (lf 136904835670185) (lf 117659958689846)) (node (lf 100615985488007) (lf 127008023060679) (lf 136905574121656) (lf 136355683172466)) (node (lf 1368227) (lf 132505178579089) (lf 3227973) (lf 1368227)) (node (lf 1071952929991475342) (lf 122059885199514) (lf 113259361976336) (lf 1071952929991475342)))) (node (node (node (lf 1105927) (lf 106114751733905) (lf 193520556769360) (lf 100066027552796)) (node (lf 7674638256168252850316) (lf 136902151184537) (lf 16040714415) (lf 113262583201856)) (node (lf 17044376608787) (lf 15638143177) (lf 3350935) (lf 17044376608787)) (node (lf 88859811084653856798556166) (lf 14564368533) (lf 3539287) (lf 88859811084653856798556166))) (node (node (lf 92919001391241) (lf 1482805) (lf 1612345298024710182) (lf 131951999451166)) (node (lf 29139004497941) (lf 1581121) (lf 7852679219) (lf 131955220676686)) (node (lf 1302559) (lf 14832738445) (lf 3195173) (lf 1302559)) (node (lf 15637749927) (lf 53332287348821) (lf 3309929) (lf 15637749927))) (node (node (lf 95117487743115) (lf 1396146124410372118) (lf 66528037642343) (lf 16107044899)) (node (lf 87421443301523) (lf 1745097) (lf 16443662517) (lf 16107044965)) (node (lf 106113677910161) (lf 53331750412361) (lf 3506487) (lf 106113677910161)) (node (lf 1941677) (lf 1117012018962432152) (lf 3187075) (lf 1941677))) (node (node (lf 96216999387271) (lf 66524816023593) (lf 9150666052578913616040) (lf 126456051843126)) (node (lf 7895918115861830975622) (lf 127008023044231) (lf 942187) (lf 7895918115861830975622)) (node (lf 434211) (lf 1728595) (lf 3162439) (lf 434211)) (node (lf 35737416622097) (lf 1567303803253391388) (lf 131951059927056) (lf 35737416622097)))) (node (node (node (lf 4764852231) (lf 7084346957107568115856) (lf 827491) (lf 126454307012636)) (node (lf 3422724115) (lf 9150449853405299277976) (lf 1657386792527921200) (lf 12885770304)) (node (lf 32437673615371) (lf 58829174300683) (lf 3547567) (lf 32437673615371)) (node (lf 100616656707719) (lf 48934106488855) (lf 3375457) (lf 100616656707719))) (node (node (lf 1812062219) (lf 7852171285) (lf 131407277777063) (lf 12215148598)) (node (lf 954862087519248530) (lf 12953526449) (lf 134706483585203) (lf 15369683030)) (node (lf 157232243326990) (lf 1504246261309063182) (lf 3211559) (lf 157232243326990)) (node (lf 15637881001) (lf 66526426882073) (lf 3482023) (lf 15637881001))) (node (node (lf 1171471) (lf 101167352135830) (lf 136905372803303) (lf 11677417518)) (node (lf 100615985504407) (lf 125358554317000) (lf 2039929) (lf 131956831289446)) (node (lf 106113677861009) (lf 62128917192781) (lf 3375425) (lf 106113677861009)) (node (lf 1360113478899417102) (lf 14832787611) (lf 83572547584016) (lf 1360113478899417102))) (node (node (lf 96217938911371) (lf 136901614297269) (lf 7181262891) (lf 12885426234)) (node (lf 10330573028832560988168) (lf 1035945575865442438) (lf 2007261) (lf 10330573028832560988168)) (node (lf 1482915) (lf 16309199059) (lf 3359055) (lf 1482915)) (node (lf 62126769446957) (lf 1810589) (lf 10939990040) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 132503030849709) (lf 1826975) (lf 117657945423896)) (node (lf 113811198697607) (lf 136901614297257) (lf 15906480301) (lf 827450)) (node (lf 119309428072601) (lf 7047028745) (lf 3187075) (lf 119309428072601)) (node (lf 1876141) (lf 6241820755) (lf 3162451) (lf 1876141))) (node (node (lf 11208417415) (lf 1466419) (lf 1941733) (lf 100066161770526)) (node (lf 12013707411) (lf 1581237) (lf 1085498367919587536) (lf 868419)) (node (lf 10671579283) (lf 113263389532298) (lf 3359007) (lf 10671579283)) (node (lf 127005875298439) (lf 119311441649815) (lf 3539297) (lf 127005875298439))) (node (node (lf 10403045515) (lf 1515701) (lf 1071984270166999238) (lf 13825761358)) (node (lf 47830836387863) (lf 614467) (lf 133605831098546) (lf 868448)) (node (lf 999887088878043278) (lf 8191291231262545068174) (lf 3506479) (lf 999887088878043278)) (node (lf 95669055742114) (lf 136903762043081) (lf 3342709) (lf 95669055742114))) (node (node (lf 43433863553039) (lf 35737953558581) (lf 136905372803273) (lf 105565330604086)) (node (lf 100615985488019) (lf 98531217785703672605851654) (lf 1693419987324829752) (lf 16643981418)) (node (lf 352291) (lf 132505178595529) (lf 3547567) (lf 352291)) (node (lf 1071953480082866342) (lf 122060556353690) (lf 100065222246416) (lf 1071953480082866342)))) (node (node (node (lf 1335435) (lf 106114751783057) (lf 53332555800657) (lf 10201415704)) (node (lf 97316511015049) (lf 136901614280857) (lf 16175194287) (lf 16107044922)) (node (lf 7969822190145161576584) (lf 13490512009) (lf 3285391) (lf 7969822190145161576584)) (node (lf 30239724216359) (lf 16443416787) (lf 3424599) (lf 30239724216359))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 1612345848116297798) (lf 117658348077086)) (node (lf 12013756563) (lf 1482909) (lf 1085497268139327664) (lf 15369617486)) (node (lf 10537361557) (lf 15906480331) (lf 3490079) (lf 10537361557)) (node (lf 11879653543) (lf 999917878962077846) (lf 3457383) (lf 11879653543))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 1071984270166769830) (lf 15436374118)) (node (lf 47830836371463) (lf 696397) (lf 16712114419) (lf 15436914790)) (node (lf 106113677910173) (lf 8781650092016033906830) (lf 3326259) (lf 106113677910173)) (node (lf 1450157) (lf 1117012018962530504) (lf 3449251) (lf 1450157))) (node (node (lf 87420906365067) (lf 66524279136297) (lf 9150666052579048063144) (lf 12214599734)) (node (lf 118208171532423) (lf 127008023109831) (lf 136905573990584) (lf 118208171532423)) (node (lf 1400995) (lf 132505178546321) (lf 3260741) (lf 1400995)) (node (lf 1450033) (lf 1810525) (lf 9664462864) (lf 1450033)))) (node (node (node (lf 4764803079) (lf 132504104607913) (lf 1859683) (lf 10469457948)) (node (lf 7674638256168252850312) (lf 136901614182553) (lf 1080995317645164718) (lf 12885688384)) (node (lf 17044376608779) (lf 14564270217) (lf 3449251) (lf 17044376608779)) (node (lf 88859811120682653817520134) (lf 16443482325) (lf 3244381) (lf 88859811120682653817520134))) (node (node (lf 110511187435657) (lf 3825639475) (lf 131407277777123) (lf 133051511095326)) (node (lf 46731190542357) (lf 21475369016) (lf 7718199347) (lf 133054732320846)) (node (lf 17044242358287) (lf 15906480269) (lf 3260709) (lf 17044242358287)) (node (lf 12416589993) (lf 53332287348809) (lf 3285391) (lf 12416589993))) (node (node (lf 112710479093899) (lf 101717107957911) (lf 66528037642313) (lf 16241680498)) (node (lf 100615582834835) (lf 1876169) (lf 16712114389) (lf 16242221170)) (node (lf 88521223381137) (lf 62128917192783) (lf 3522871) (lf 88521223381137)) (node (lf 1433647) (lf 1117012018828214424) (lf 3219847) (lf 1433647))) (node (node (lf 113809185431687) (lf 66524816023577) (lf 7315742819) (lf 12214681654)) (node (lf 7896026205551422750854) (lf 963883583378350214) (lf 942139) (lf 7896026205551422750854)) (node (lf 10773348927599370633250) (lf 47834460741651) (lf 3211591) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 1810645) (lf 136349106503696) (lf 62126769446959)))) (node (node (node (lf 11208302727) (lf 8855301943827497320616) (lf 860261) (lf 10469851164)) (node (lf 5570224147) (lf 3959840795) (lf 1657386792527724592) (lf 131954281152576)) (node (lf 10404224881745549475850) (lf 12175328511995280900106) (lf 3424537) (lf 10404224881745549475850)) (node (lf 127005875314855) (lf 1540279456911474758) (lf 3440993) (lf 127005875314855))) (node (node (lf 5033287691) (lf 12416622771) (lf 131407143526599) (lf 475171)) (node (lf 1237015) (lf 12953526433) (lf 133605898215603) (lf 14362165334)) (node (lf 88521357615255) (lf 1504246261309030414) (lf 3309863) (lf 88521357615255)) (node (lf 8560118009301034123400) (lf 66526963769417) (lf 3506545) (lf 8560118009301034123400))) (node (node (lf 17043571204107) (lf 828762948696850582) (lf 132506789404873) (lf 105564793733166)) (node (lf 118208171548823) (lf 1630279) (lf 66527500640313) (lf 133056342933606)) (node (lf 725166411895472272) (lf 53331750395921) (lf 3440961) (lf 725166411895472272)) (node (lf 1360113478899384334) (lf 14967005339) (lf 85771570872336) (lf 1360113478899384334))) (node (node (lf 113810124955787) (lf 106115288719529) (lf 1941613) (lf 548922)) (node (lf 119307280507029) (lf 5436416071) (lf 16376496348) (lf 119307280507029)) (node (lf 1417385) (lf 16309215443) (lf 3440975) (lf 1417385)) (node (lf 35737416572945) (lf 14832803997) (lf 100065759117336) (lf 35737416572945))))) (node (node (node (node (lf 1204359) (lf 106114751783081) (lf 14967038159) (lf 10201333784)) (node (lf 113811198828687) (lf 136901614297241) (lf 1080994217999302828) (lf 1876026)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 3195139) (lf 6789122479188201341064)) (node (lf 1876149) (lf 7852499029) (lf 3277139) (lf 1876149))) (node (node (lf 13355901063) (lf 63225878470707) (lf 2007269) (lf 10603675678)) (node (lf 10403111059) (lf 12953428125) (lf 1085498367919587504) (lf 117661569302606)) (node (lf 10671579275) (lf 7315497035) (lf 3408159) (lf 10671579275)) (node (lf 8486285992611741450374) (lf 118211661586583) (lf 3342691) (lf 8486285992611741450374))) (node (node (lf 11476787339) (lf 1482901) (lf 1071984270166999206) (lf 14362001443)) (node (lf 47832447000599) (lf 680003) (lf 2007157) (lf 16107044960)) (node (lf 999887088878010510) (lf 8781587041621250719886) (lf 3522863) (lf 999887088878010510)) (node (lf 94569476931722) (lf 119311441666201) (lf 3252619) (lf 94569476931722))) (node (node (lf 25840603750411) (lf 66524279136309) (lf 136905372803241) (lf 12214362166)) (node (lf 118208171532435) (lf 127007486189767) (lf 136905641238745) (lf 133057014022256)) (node (lf 417827) (lf 114912858284177) (lf 3178821) (lf 417827)) (node (lf 1071953480082866318) (lf 122060556288154) (lf 9664151568) (lf 1071953480082866318)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 193520556802136) (lf 131951596797976)) (node (lf 7674566190327676371080) (lf 106115288604825) (lf 16040911055) (lf 16241279034)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 3293443) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 14832836821) (lf 3473751) (lf 56628540203047))) (node (node (lf 92919001325703) (lf 819754100241744018) (lf 1612345848116297766) (lf 126454441230366)) (node (lf 14161240211) (lf 1417373) (lf 1990771) (lf 126457662455886)) (node (lf 14832345237) (lf 15906513101) (lf 3522847) (lf 14832345237)) (node (lf 12416524455) (lf 999917328870719638) (lf 3506535) (lf 12416524455))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 1071983720075411622) (lf 868387)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 136905641320661) (lf 868453)) (node (lf 88521357598865) (lf 1712209) (lf 3359031) (lf 88521357598865)) (node (lf 11879686285) (lf 977398781112287384) (lf 3506553) (lf 11879686285))) (node (node (lf 113809185431691) (lf 66524279136281) (lf 8855486620552901755048) (lf 12214640694)) (node (lf 118209782210711) (lf 118211393151111) (lf 1121530463204868280) (lf 118209782210711)) (node (lf 1466531) (lf 1080978823360118984) (lf 3293509) (lf 1466531)) (node (lf 35737416622125) (lf 53332555767837) (lf 126453501706256) (lf 35737416622125)))) (node (node (node (lf 1543626759) (lf 132503030800529) (lf 106994141370980030466244642) (lf 113260167282716)) (node (lf 7674638256168252833928) (lf 7084382990303170461848) (lf 1974385) (lf 15369502784)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 3482023) (lf 32437673631771)) (node (lf 100617059377319) (lf 14832803989) (lf 3293533) (lf 100617059377319))) (node (node (lf 110512261177481) (lf 7852171315) (lf 128108608643239) (lf 136350046027806)) (node (lf 86321931657363) (lf 21475369008) (lf 134706483716307) (lf 136353267253326)) (node (lf 157232243359766) (lf 1695823) (lf 3309861) (lf 157232243359766)) (node (lf 11879653513) (lf 66526963769431) (lf 3375473) (lf 11879653513))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 66528037642281) (lf 16643981347)) (node (lf 118207768879251) (lf 1745101) (lf 16712114357) (lf 16644874360)) (node (lf 106113677893785) (lf 53331750412305) (lf 3391803) (lf 106113677893785)) (node (lf 26941189349415) (lf 14967087315) (lf 3416479) (lf 26941189349415))) (node (node (lf 96217938927759) (lf 106115288719541) (lf 7315742795) (lf 131953610063926)) (node (lf 1253401) (lf 1035941177416278150) (lf 876603) (lf 1253401)) (node (lf 1384611) (lf 12470512450370236071954) (lf 3195211) (lf 1384611)) (node (lf 62125695688721) (lf 1810637) (lf 85772107743256) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 8855234388183685070992) (lf 958565) (lf 131951865233436)) (node (lf 3422773267) (lf 3959775259) (lf 1657386792259289136) (lf 136352327729216)) (node (lf 10671595675) (lf 13893214411) (lf 3490073) (lf 10671595675)) (node (lf 100617059360903) (lf 1540279456911474710) (lf 3473761) (lf 100617059360903))) (node (node (lf 2885902347) (lf 1482931) (lf 131407143526567) (lf 1335354)) (node (lf 17044108140563) (lf 12953460897) (lf 134156727894226) (lf 131955757547606)) (node (lf 88521357582479) (lf 1504245711217672206) (lf 3326247) (lf 88521357582479)) (node (lf 32438747488267) (lf 66526963769369) (lf 3539313) (lf 32438747488267))) (node (node (lf 17043571204103) (lf 101167352037526) (lf 132506789404841) (lf 11677810734)) (node (lf 100615582834823) (lf 47834058006599) (lf 1693419988130267224) (lf 136354877866086)) (node (lf 864779649745649808) (lf 53331750363153) (lf 3473729) (lf 864779649745649808)) (node (lf 1360112928808026126) (lf 14161633435) (lf 86871082516496) (lf 1360112928808026126))) (node (node (lf 113811198697611) (lf 106115288719513) (lf 16175177933) (lf 13825065018)) (node (lf 88520954929289) (lf 7047028807) (lf 1958111) (lf 88520954929289)) (node (lf 1482921) (lf 14430134419) (lf 3457359) (lf 1482921)) (node (lf 62126769446929) (lf 14832738461) (lf 10201022488) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1972376c37d0751 0x17a232ec1f703fe 0x178e32e85e303ea 0x197616182c90859) (w 0x1bbe0b18169085d 0x1bc61a683070691 0x16a2379c5e3093d 0x176429245a98bb2)) (q (w 0x156a37ac55b0a4b 0xefc30746f78bb2 0x158a374c6e90d8e 0x14642b045638a36) (w 0x172a37cc52d0572 0x1bf62ae86fb8b9a 0x150237fc3c705b5 0x17342ce47018bb2))) (q (q (w 0x1c0e20985cb8b96 0x114c26f470589c6 0x1c26292859a8e0f 0x17342ae470b8276) (w 0x16b628b85ac8e1b 0x96a2a0c6f70a81 0x6cc23946f784c6 0x1c46116825a8e1f)) (q (w 0x14ba389c59b0825 0x7d415c452f8a36 0x150c2dd852a8e2b 0x1c6605e825a8e2f) (w 0x127a379c4530de5 0x16dc15c841309ba 0x52226ec55b0b36 0x9ac12645b781de)))) (q (q (q (w 0x1c7638b81388e37 0x111a38fc23d045d 0x133426147218342 0xadc37a813a8e47) (w 0x1c9e23284e88e4b 0x41a394c6490021 0x168c2d0472b8506 0x15fa397c5610e5b)) (q (w 0x854160457f8b76 0x16062d185808b77 0x104228ac5150aa1 0x175c2ab47318e12) (w 0x175e31f80108aaf 0x18fe1fb831f07cd 0x7921e1c3c30dfd 0x1cbc15b46ff8342))) (q (q (w 0x77428b85428e67 0x192c00845438abe 0x153e2ec854e8c97 0x156a39ac6fd09c5) (w 0x109c27e47378a9e 0x17342c64739884a 0xe8439dc5290b1b 0x162e2ec858a8e7b)) (q (w 0x1454294473f8b92 0x18ee31d80108e83 0x15f228dc51b0a8d 0x68413045478b1a) (w 0x1d0e1fb82da8afb 0x19b433583b70cf1 0x1d1e2c5859a8e8b 0x1b2a28cc5190a59))))) (q (q (q (q (w 0x14b6336869504d6 0x14d4114850d0a91 0x1aec32481888a1b 0x15262b382ce8a6b) (w 0x144e0ba85130a71 0x13b2069c0d30285 0x109c2604539899a 0xdfc1d546498842)) (q (w 0x5ac0b7826086ff 0x1d2624985008d77 0x15ea3a5c4cd0981 0x17662cd857b8bb2) (w 0x1334274474d867a 0x1d462bf852a8e9f 0x11fc2544753867a 0x4be09780ba8eab))) (q (q (w 0x4ea123c247072e 0xc8c1f043978e7a 0x684248844c8eaf 0x1d6e0d081ea8eb3) (w 0x4ea3aec4530861 0x1aec00846f98df2 0x191632280108d77 0x4c2120c2410175)) (q (w 0x109c25f43f987f2 0x1c5c09d475f8842 0x5ac0d3471783ba 0x129c1888470834f) (w 0x45c30d44718952 0x13aa30dc6890c5e 0x12aa3b0c423084e 0x16e23b1c30f0626)))) (q (q (q (w 0xbc41a547658a2e 0xfac19583248ecf 0x156c15a476987ca 0x1db61c980ba8ed7) (w 0xada3b7c55b056d 0xa2a0c1db0a82 0xbe2281c5050a06 0xbe61a68349060e)) (q (w 0x18421a4c1c9038d 0xfaa282c26904d6 0xd9416d4771809e 0x1dd613784e28ee7) (w 0xae23bbc083028d 0x145c2af477984d6 0xfd43a145178b72 0x93a3a1c3e10b73))) (q (q (w 0x79a39bc2b50e6e 0x79a0e5c1cb039a 0xd941a5477b835a 0x128e25184868efb) (w 0x15462a8870d0569 0x159c2c2c5d30b09 0x19840f985f28acf 0xdf41f546618bc6)) (q (w 0x16ae2e685aa8e1b 0xd123bfc38f05b5 0xb6a3c0c0210052 0xeba3c1c391062a) (w 0x5f414d478585de 0x1e261dd84e28f0f 0x886111817d0441 0x69a111c1b5052d)))))) (q (q (q (q (q (w 0x1e2e130825b035e 0xb022fdc5fb0021 0x130c35a478d848a 0x1e4611f822e8f1f) (w 0x423c9c4910831 0x1054260417782ee 0x106621084188f2b 0xde0c0803705b5)) (q (w 0x103a3cbc30905e9 0xd8420947998e66 0x1e762d185bc8f37 0x12fa3cfc37d0755) (w 0xe561bd83e5072a 0x13b23d0c3b9081d 0xeaa3d1c4e90376 0x5d23d2c3af0612))) (q (q (w 0x143611b84b30a1a 0x1cee09b873b073d 0x4dc3d3c709081d 0x1ea61f0811107da) (w 0xcae1f5832b07c9 0x1eae18883070899 0xf941f0804d0649 0x93c3a0813a8f5b)) (q (w 0x90c25d84d88f5f 0x1cd639a82b489b3 0x1ec627f845b0955 0xe843d9c7470825) (w 0x1ede22884aa8f6b 0x9d415c84e503da 0x1eee38484128f73 0x18c1ab87bd8272)))) (q (q (q (w 0x1f0608b81368f7f 0x114c1df870309c9 0x101c17683ae8e07 0x124c3bd81ea8f87) (w 0x1f160a781468ef7 0xce22d0c79d0b41 0x93a3cec4130bb2 0x1eec09b47418e82)) (q (w 0x1cf639e81368f8f 0x134425f47c9819e 0x1f361a984128f97 0x69a3e7c2130581) (w 0x98c39a47d1835a 0x1f56141825e8fa7 0x15c416747d78336 0x16423ecc3510ae3))) (q (q (w 0x15942aa45918b46 0x1f6e02481448aab 0x1f761d480270755 0x1f7e3ee82f70751) (w 0x12723f0c7090271 0x940d347e386aa 0x4da3f2c25904b6 0x16642e147e7819e)) (q (w 0x1fa616784cb0ade 0xe7a3f5c37b05b5 0x9623f6c59d0b1a 0x15ac16747ef84fa) (w 0x1fc6178844e8ad7 0x1c3e222870f089d 0x13f23f9c45b09d1 0x6cc23747f5899a))))) (q (q (q (q (w 0x1fe62dc87f48fef 0x13f22b7c56f059d 0x172c26f47fb87da 0xcec2ec84108ffb) (w 0xddc2b382ce8fff 0x20063a684128acf 0x13f2401c0cf049d 0x1bf415a480587ea)) (q (w 0x2a40a1480789ca 0x202e13a87349013 0x203612d802504b1 0x1d4e03187530271) (w 0x1062052c0a50481 0x5bc118424182e2 0x7160b681c48463 0x8ba0e3c16d038d))) (q (q (w 0x1094243422f82de 0x11b6211846c8833 0x11ca237c42308dd 0x100c31f44738846) (w 0x18fe0b7871e890f 0x1982386c4010e19 0x109c3c146618566 0xd260b683488e3f)) (q (w 0x13623c1c1710f25 0x107422c44d9884e 0x132e20f84ca88b3 0x8a2162c2c50639) (w 0x58c0c8422982ce 0xc7616383768323 0x64a0cac1630329 0xb0c172416382c6)))) (q (q (q (w 0x5a60b484168327 0x1e12172c4030ead 0x10942514377880e 0x128e06f87d6882f) (w 0x14323abc16f0f21 0x143c001450d883e 0x144628880028a1f 0xa283c5070005)) (q (w 0x142c00145098a12 0x142e29881748007 0x5d2298c53302e9 0x15a416741758a6e) (w 0xb3e2b682ce8a67 0x147a28ec5cd0a39 0x1594290451f8b46 0x14de2e985728a43))) (q (q (w 0x141a2b2c5d50aed 0x175429845078baa 0x14ce2ea85328a63 0x15aa284c5c70a11) (w 0x16d400145698b8e 0xb3e2da82ce8007 0x143a2b5c5990b2d 0x16642b7450f8b32)) (q (w 0x14fe2ac853e8adb 0x14422a6c5590a99 0x5ac00845118ab2 0x5ee0bd801082d7) (w 0x420b8c1710021 0x5bc008416d82da 0x5e60bc801082df 0x422acc64d0021))))))) (q (q (q (q (q (q (w 0x1964008456f8caa 0x4632880108ae7 0x622004c0090311 0x3c0c4400d801a) (w 0x106c1648168801f 0x626210878282d3 0x105a164c38d09b1 0x59c286438d865e)) (q (w 0x106e12a863e882f 0x1366006800902dd 0x2ae00380ab0f15 0x1272286c563056d) (w 0x152a2bbc2b70a2e 0xc841f3454b8a1e 0x138c39f839e8b2f 0x168e3a881388b33))) (q (q (w 0x122428045b5867e 0x17360e984188b8f 0x4ec06680c90a21 0x133e26787f28ba7) (w 0x175615c86fd09c9 0x1e522d1c5a30675 0x39412d464d844a 0x10dc12c4651845a)) (q (w 0x19561b9839e886f 0xad232cc0c50e75 0x31c2cc47518ac6 0x1e0e37a82b48b33) (w 0x5aa3c2c0c7073d 0x9bc2cc478b8042 0x1d463a885928b33 0x1ee23c8c071028d)))) (q (q (q (w 0x14a429286fb0ab6 0xb040e6821e8f27 0x87e2e684fc839b 0x145e15c8517093d) (w 0xeba055c0b10155 0x1d1c1ce45cd8046 0x1ee60d584588f2b 0x1f5e20480dd0755)) (q (w 0xff61fe83ff05b5 0x129a3eac19d0fa9 0x12aa407c4a90622 0x8e426548118432) (w 0xde425f423989ca 0x8e426f481389a2 0x205626984c08473 0x5c28848178456))) (q (q (w 0x5e19e8339007a 0xe741d0809d0639 0xc7400b85889033 0x2761ce83a1013a) (w 0x1ee626f87b909c5 0x15a62b4859507e5 0xcf419c803d0589 0xce6397840e807b)) (q (w 0x1cb42094595856a 0xf400b85788e5f 0xf6052810a802f 0x15e6227830b088d) (w 0x196a3f6c7ed081d 0x204232dc65f09ee 0xfb4207465f88a2 0x206e056825a9023))))) (q (q (q (q (w 0xe7240ec2e10739 0xc941f3481f86e6 0x208610c82c0864b 0x8c2411c47f09f9) (w 0x2096130825f047a 0xb6a413c0eb034a 0xf0416d446588ca 0xf2416d43c1878a)) (q (w 0xa4c16043c58796 0x20ae09083e49053 0x20b626b827b09d5 0x1312417c0330219) (w 0x125428048318706 0x20d62e382409067 0xcc6198832d07c1 0xf0419883f70fe9))) (q (q (w 0x16f2198c37d0802 0x10fc28043c18e5e 0x1fd2397c4050b7b 0x16e441bc2db08fe) (w 0x6e4237483986f6 0x123c17684449077 0x20fe26a82da907b 0x14023c2c3b90f09)) (q (w 0x4542e94841891e 0x168424e45d38272 0xff61fe83e69087 0x14022e5c5cb081d) (w 0x33c09d48458916 0x21261be84be908f 0x1952425c0ad07c9 0x3a41d54655817a)))) (q (q (q (w 0xd8c3b9484d8702 0xb4416b83cc86c7 0x1dce2b685c2879b 0x104a24cc3c10931) (w 0x6943f8484f876e 0x20ae1c1882a8fe3 0x21460d282f10899 0x214e05780a70f85)) (q (w 0x1c3e22283130e1d 0x13c23fec7fd0825 0x210242ac463052a 0x100c28048578806) (w 0x1e6c2d0849e90b3 0x3940a145a186c2 0x217609483e490b7 0x11fc27e84e70949))) (q (q (w 0xd84421879a894b 0x217e20a842e9087 0x51c0db808d0399 0x114424f408d821a) (w 0x218617783ac839b 0x11d6258847502d1 0x16e2258c2750cf1 0x9d42ca48638612)) (q (w 0x46c2884865877e 0x7c428548678232 0xdac3aa486983de 0x7bc0f881748eab) (w 0x3c006863a90d7 0x12fa31dc0090ce2 0x7a21c5c3910716 0x1fc1a6439180e6)))))) (q (q (q (q (q (w 0x7a41a481ea80ff 0xf9c05783e08693 0xe5e0628396869b 0xcea436c20f03d1) (w 0xb4c1e9486f8bb2 0x1dcc11c43d187a2 0xf4e338863a8473 0x18ee109828f0581)) (q (w 0x17560fa84530ba9 0xb6a338c19903c9 0x132a3b9c48705ce 0xf922e1c2370b86) (w 0x62c0ee48718b72 0xd961b2834290e7 0x11c243ac51b10e5 0x21c2238c17d040a))) (q (q (w 0x21de1d783ab0612 0x8ba43cc0a902dd 0x21ee26284bf0486 0xeac43ec30905ed) (w 0xdf4262487f875e 0x12fc12184c49103 0x8bc262488386fa 0x97a441c37d1106)) (q (w 0x5ac0f548858342 0x123c3b3488782da 0x222617582da8ecf 0x5fc0d7823104b5) (w 0x179a445c825034e 0x1d8436b488d83ee 0x108c41e86cc8daf 0x8c43e483d8842)))) (q (q (q (w 0x209243ec3af0756 0x113a447c88b0042 0xf9a448c0210046 0x1ca2449c11f07f6) (w 0x21e244ac0eb01ca 0x225e12f825901d6 0x1df624582e90ef9 0x226616d837b10e1)) (q (w 0x1d9a3dbc34f0f6d 0x1ac2ef47678106 0x1842f5489b80ca 0xcf244dc89b0c56) (w 0xd6424f489d85c2 0x12661aa8498913f 0x21be1aa886f0825 0x185a450c0cf073d))) (q (q (w 0x228e33f862b022e 0x1a3431981170c3d 0x229606787ae8c67 0x18a2453c3550675) (w 0x15ba454c69300d6 0x22ae36a800d0012 0x806103820109b1 0x1a1c00680090bad)) (q (w 0x34e09280d2915b 0x240b6816b03c9 0x1143c548af801a 0x22b20f3c1e703ca) (w 0x102c3bb478b801e 0x22b600788ae8eef 0x22be0cf80df04c1 0x5b2458c48d03c9))))) (q (q (q (q (w 0x12340f481c30102 0x51a458c2051162 0x41620487d7020a 0x69a3ebc5cb09c5) (w 0x51c3bb8087810e 0x21e01080868eef 0xbd2178c2f10055 0x6bc0f248b38af2)) (q (w 0x53c3c848b5836a 0x17662ec84128f23 0x98245bc1d309f9 0x123423848b9815a) (w 0x6bc0f144718902 0xd8435948bb836a 0x36c08248bd86ae 0x204118837d020b))) (q (q (w 0x22fe13c8007115e 0x1c0a460c4910a01 0x12243b148c386c2 0x231e248887e918b) (w 0x982464c38110fd 0xa4400448cb833e 0xd5c20948cd8516 0x21e40458148919f)) (q (w 0x234e244824091a3 0xbc086876d020d 0x12841b7476d81b2 0x7a2188c32f0622) (w 0x13fc012c01f004a 0xdbe12f825910f2 0x13ac27683130fed 0x1fde1aa84108943)))) (q (q (q (w 0x23560f48047038d 0x6d40d7817d116a 0x235e229849a916b 0x129a399c7330825) (w 0x18c246cc45b0912 0x237631388db89ee 0x18d246fc04d0251 0xa44275463589ea)) (q (w 0x238e1b682da91c3 0x1662472c31308e5 0x13fc1a345998776 0xa0412c4345868a) (w 0x239e14084f0868f 0x181e1db83bb0c0d 0x181c30883b90d95 0x1ae41df86048c23))) (q (q (w 0x23a613e82c08d97 0x22e442d48eb840e 0x49c0b548b981ca 0x1b2c36148ed824a) (w 0x12443ad46118c22 0xea418587de8d87 0x1f7e12084c48eb7 0x8c2023c04703c9)) (q (w 0x23be12f82590152 0x7a2023c04703d1 0x42478c1b90366 0x1b44466800d001e) (w 0x22b2466c2910516 0x23ce21082410332 0xb6421183cf09d1 0x19a247ac2d5084e)))))))) (q (q (q (q (q (q (q (w 0x1ef247bc67706aa 0xe3247cc06b06aa 0x100437641d183a2 0x1bb60778894871b) (w 0x224a2dbc4090b6d 0x56c31d4893880a 0x1d9e2058766912b 0x2012303c6070d95)) (q (w 0x3c26c46cb89a2 0x12ce25985c289b3 0x1e422e1c4910ce1 0x1014069467181b2) (w 0x11c60c2847081a7 0x231a3c8c0f11195 0x1c413480589fe 0x1dde2058776904f))) (q (q (w 0x1db2250c7610941 0x124c402476d82fe 0x1db6003876c900b 0xb841ab80650679) (w 0x1e2e343878a918f 0x4a22e6c01f0b99 0xf92465c005000e 0xcbc1b848fb87da)) (q (w 0x185a1b8c4ab094e 0x10c247ec5dd06ae 0x1014280443185c2 0x108c21284a691ff) (w 0x240600f825e884b 0x1282481c4cd09d5 0x6842504905899a 0x39411682608943)))) (q (q (q (w 0x1286250825e920f 0x15e6223857908e5 0x206e072881b10b5 0x165a29ac2a90a69) (w 0x50a2cbc8990b72 0x10fc260485b81b6 0x1df6041877c9213 0x225e44b819f02d5)) (q (w 0x17b62f683590d51 0x242e36c84530dc9 0x113a443c00f110d 0xccc02c444f9166) (w 0x96a028c05107c6 0x3c0b8405981c6 0xcce2108009001a 0x341f1c00f02d5))) (q (q (w 0x243620183ea9167 0x1dfa487c37d0fb9 0x24461d583af0612 0x962010c0211201) (w 0xdcc47d49018342 0x244e0ce844e91f7 0x221204ec2e10139 0xa2c199491581de)) (q (w 0xcca470c4eb11c2 0xbd248bc27b050a 0x1c3248cc4010806 0x1dba48dc04b009e) (w 0x24008476f8a4a 0x46368800f001a 0x2476141819704bd 0x5b6007800902d9))))) (q (q (q (q (w 0x3c00680090c89 0x13dc35846458d5a 0x19fa490c67f123f 0x13dc008492389ee) (w 0x1a3a493c78b124b 0x13d43c5468f89e6 0x13643a589299156 0x136c36b800f0666)) (q (w 0x1b8a495c2a50552 0x1a2a496c4f709ea 0x24b6496868f8d1e 0x24ac233892f9206) (w 0x22ac27988cc9257 0xccc140863f0e96 0x2336495828b0522 0x4427988490da9))) (q (q (w 0x13a416c83cf0666 0x109c14982d50846 0xa2c14888cd001e 0x13d436e428b9256) (w 0x33c0618604919b 0xa2e154828a8c0b 0x18142fe80c50cd5 0x19ae00788aa8c0b)) (q (w 0x21de200837d10ed 0x22ae18583130719 0xc3e183830f0719 0xb8419fc06b067d) (w 0x24ce06782509263 0x1c6c21784c70c99 0x1bec28a85ab09c2 0x19360fa82b689c3)))) (q (q (q (w 0x9a415a49358ab6 0x1c5e0358716926f 0x24e60f980610df1 0x13a22a6c54d0b89) (w 0x872211c4270846 0x24e049808f036e 0x171614682950c89 0x1f323c3c1830f0d)) (q (w 0x16c1a543bd877a 0x2246448844e8f9b 0x7a249dc06b0271 0x13aa49ec085033e) (w 0x45c30c493f88b6 0x227e0ff889e8c33 0x14024a0c05b03d1 0x23542e14943891a))) (q (q (w 0xf1426782da8b87 0x133e3d8836b06da 0x1ec634084f70d79 0x9024a2c3d70985) (w 0x251e481874b08b6 0x4da4a4c5250271 0x156c4a5c525053a 0x1b0627a86c0929b)) (q (w 0x11fc23383c509e1 0x118c120494f852a 0x13b41fb83c492a3 0x6341264953899a) (w 0x10140a4418d84da 0x14d6152853492ab 0x23822e0c5c10995 0x2c4117495788c6)))))) (q (q (q (q (q (w 0x256e302862c92b3 0x257625f8383045d 0x12a4255848308c9 0xdae1b588e288cb) (w 0x21cc12f446588ca 0x1c942ad80bd0e02 0x9443c4483856e 0x6844428259008e)) (q (w 0xdbe023836e804b 0x20ea380c0d50e51 0x1ca629c89030626 0x135c237831309d9) (w 0xdb4255482d905a 0x11f43fa445d88ba 0x11443cc849b07da 0x20ee29c89030762))) (q (q (w 0xa1c23083cb09e1 0x238e1d8853890e7 0x23ba418c22d1061 0x2f412f495f832e) (w 0x258e13582b492c3 0x8a24b2c26b0c25 0xd5c389454b8a96 0x259e0f987788e27)) (q (w 0x19a2385c70b0825 0x45428749698806 0x4ec09c80cd0192 0x1424291811c92d7) (w 0xef41a9874c823b 0xd5c4b4450985be 0xb1c1d145238bca 0x7a432d42c78586)))) (q (q (q (w 0x7b402d818b03b2 0x59c04f854a83b3 0x162c40f83e8813f 0x104c3ce859b0632) (w 0x33c3a087e68747 0x1d0603087248a97 0x1ed23a6c3c509d9 0xb7e16f83b506a6)) (q (w 0x207e0c5803f03bd 0x213a3a0c1f30e81 0x17ca47ec62111fa 0x22f645e85eb06aa) (w 0x211a4b4c4630899 0x31c39b41d983b2 0xc4c1e7496d84d2 0x25be27684eb071e))) (q (q (w 0x25c6358886f0dc1 0x12c628284b10bf9 0xe6430280c70bf1 0x17f6035813a8a0b) (w 0x340b64973818a 0x135c14684ec82db 0x135e05d810a851b 0x143233bc1f50ced)) (q (w 0x8dc04f497583e6 0x14bc0ec82b892ef 0x1ad20ecc4ff0ac6 0x1b9a4bcc6b109e6) (w 0x1fd24bdc6e109e6 0x19d24a2c4cd128a 0x211c453849d08ee 0x1d944bc806b06aa))))) (q (q (q (q (w 0x156c2af85250af6 0x129a24ec1f5056e 0x85e27f8467042e 0x4427986d50cd5) (w 0x12744bd8217094f 0x7d41aa8732893b 0x7d41aa857689e7 0x85e4a782168aef)) (q (w 0xdcc25a84c70f1d 0x164c2e888a109c6 0x94412781d9044a 0x33c13583b70aa2) (w 0x76631586690d6e 0x117c12087eb097d 0xfb419c44b588d2 0x7d43f14339856a))) (q (q (w 0x1b560b582588cd7 0x135a399c009001a 0x13fc1b882d30ec6 0xfc41f7857089af) (w 0x1f8e1f684108f1f 0x97a3f5c40502bd 0x1d0243ac5a510ea 0x7cc3b748a7819e)) (q (w 0x226c33185e7108e 0x1d042f8476f8266 0x19d24a7c0cf09ee 0x25f64a7897989ee) (w 0x25fe3d8876f8ede 0x236a4c0c4050c4d 0x25fc4c08983880a 0x1f624bfc65b0806)))) (q (q (q (w 0x1e3c20784110766 0x7bc0f882650a26 0x156c2cd8725056a 0x33c42382df0a4a) (w 0x19f4342861500d6 0x198c33f86270c7a 0x1f2447186e284cb 0x133c36c42df85c2)) (q (w 0x45c16f86e10dc6 0x7d413187610c3a 0x156c39282b503da 0x211c27b84f50a4a) (w 0x236c067891f00d6 0x994267c97905bf 0x1f260a781550cb6 0x1f2433682df0d05))) (q (q (w 0x25fc0a781550cb6 0x105a3e4c7b10806 0x163427188a10146 0x14a40f781f10df6) (w 0x9ac42386f9114a 0x19fc348806b076e 0x9ac3724417819e 0x13dc292855b056a)) (q (w 0x105c0ec806b108e 0x22944a5876a83b3 0x1aa4296868300d6 0x1e3a0ecc0cf03b2) (w 0x9cc13881ef0a26 0x166c15a82b7081e 0x142409c85250ab6 0x1d14309806b022e))))))) (q (q (q (q (q (q (w 0x19b433486630cf2 0x76433786390cce 0x53c20188dd0f62 0x196c3e4897f02aa) (w 0x19ec27b869a83b3 0x104a0ecc1d90a5b 0x199e1d8810110ea 0x199c27684cd0d1d)) (q (w 0x1941ab81f3050e 0x179c0ec84030cfe 0x174c3ec46678cb6 0xe6c28c8581067a) (w 0x1ac0ee87170a8a 0x1a321d9c3b3076a 0xecc0f681f508ca 0x23bc0c581b30f16))) (q (q (w 0x13b429c828d09aa 0x196c27f83b109e2 0x19f431e82870ec2 0xd4c3c743b38d0a) (w 0x1cb42e98413081e 0x158415b43b58a32 0x1a240c5843088cb 0xa34228845b11de)) (q (w 0x10c614384f10a72 0x114425f885f0d11 0x13344818839127e 0x97c0c5868f0ec2) (w 0x1a3421881010796 0xed42d7846503ea 0x19f431e82870766 0x1ac0aa86150d0a)))) (q (q (q (w 0x19fc32d814f0c4e 0x7643d886670806 0x1f9415784d88863 0x13c4146846708b6) (w 0x120a22dc2870ec2 0x13622a2c1331136 0x119c27388b7055a 0x4041e5825b06e2)) (q (w 0x15140f6866108b6 0x1d8427f815f07f6 0x100c32d8133050e 0x11fc3fc415f83b2) (w 0x20ec1e583c50d66 0x1d9427a86b50a72 0xa1c3b082b70abe 0xdc4035848286e3))) (q (q (w 0x1ac48f4371850e 0xfb445b84d888b7 0x96c20781b30456 0xec4080859b04be) (w 0x14e426689030a4a 0x1d8431986e70272 0x1d32233c133050e 0x103c1a783ed094a)) (q (w 0x14e426683b10826 0x1b8c143876109fe 0x1872252c5250b36 0x12942a2c139022e) (w 0x116c27a84f708ce 0x57c0aa837103ea 0x10c40ec865b0806 0x1b120afc4311306))))) (q (q (q (q (w 0x10c634181d989ee 0x674477415f82be 0x156c14f894888cf 0x2062252c2b70a82) (w 0x14442c4878f05fa 0x1606297896a8abf 0xd5c20989750b49 0x16042d245898bce)) (q (w 0x21ac289878f081e 0x7bc0f882b504e2 0x18541da8561056e 0x1ac284858902aa) (w 0x19f4342867f076e 0x16063d886910c7a 0x1626099889b0949 0x7cc2d7c4f70be1))) (q (q (w 0x57c20185810b12 0x13d42af45898cb6 0x1f0420983ef0192 0x1aac30b83b70f32) (w 0x19c35b86a10c86 0x1cb4252806900d6 0x156c2b085250b16 0x13dc30e4067856e)) (q (w 0x174e27b86e48abf 0x16142b682c31031 0x137a161c86910d6 0xa8220ec41f083a) (w 0xb0c0b28167022e 0x142430e83ef083a 0x104c13883290d62 0x156c2cd82b5081e)))) (q (q (q (w 0x14942ab86fb0b1a 0x15141db85270a52 0x116c2e984f509ee 0x16042c4815500ce) (w 0x100c0af87b10cb6 0x101431540678862 0x1fac0a588da82bf 0x236a0b2c0671302)) (q (w 0x19c4c08165029e 0x98c12f40678a5a 0x5960ee82b90316 0x120a033c40100cd) (w 0x19a20b3c06103e6 0x107e35385eb114e 0xec420681cd09e1 0x103637e8714839b))) (q (q (w 0xcd423f832f0125 0xf2c1e287f9090a 0x69417840938a72 0xbc601680df00ea) (w 0x43408383930149 0x4e401f811c814b 0x334064855b0a4a 0xfe2a08725056e)) (q (w 0x292121c24309b1 0x37c406825f003a 0xcd613182b4814b 0x3d2241c3b50ac1) (w 0xd4235810d0012 0x13c427684d505b6 0x13d42eb4035878a 0x24c35a40f58ade)))))) (q (q (q (q (q (w 0x1ab439284f500b6 0x191410b86b303ea 0xab406782af0b8a 0x19fc356866912fa) (w 0x1ec432d80670806 0xadc42386768127 0x25ea086c5630a5e 0x85e23f847d0cd6)) (q (w 0x85c01a82951251 0x8bc39182af093a 0xf7409c852b0eca 0xcdc09981110242) (w 0x1ce4156865b00d6 0x6e404b43dd87f6 0x251418881030666 0x25e48185390e96))) (q (q (w 0x16fc04b82170939 0xd402b83f9021a 0x1ce4156806b045e 0x4cc19b83fb055e) (w 0x15c1e2810e812f 0x2dc00781310066 0x11fc3fc849c8067 0xcc01a809705a2)) (q (w 0xfec1578739055a 0x15ba019c133066e 0x33c3d7874b044e 0x3c26c800d0012) (w 0xa543c583d30666 0xf74157803304c6 0xfec39c876f055a 0x19c049833700d6)))) (q (q (q (w 0x1f92019c7b10cb6 0x1d84439846b09b2 0x2e40834035850e 0x13b401a883e80af) (w 0x1d841e2828d09e2 0x6cc4774035850e 0x5aa049c4f10a72 0x24c477800d0012)) (q (w 0x1cca04bc7610a72 0x6cc48140b989b2 0x3f412d825f0462 0x128c0bb80550262) (w 0xa1c3b080970172 0x6c4083405587fe 0x2dc06a800f04be 0x7402b405580aa))) (q (q (w 0x37c251825f0012 0x25e0b786d480af 0x15205bc1230242 0x2dc15682870ec2) (w 0x1d84157803500ae 0xce0338033050e 0x19fc33482df083d 0xe6c3a940558266)) (q (w 0x148c08b87410f7e 0x133c4a786130bca 0x4cc201805504ca 0x15601987b10cb6) (w 0x23ba02bc1670bcd 0x203c46c87f9034e 0x13fc0c1817d0902 0x92415840b78ec2))))) (q (q (q (q (w 0xd41fb847f09fa 0x198401ac287016e 0x196c02b837103da 0xd43464057850e) (w 0xed423281ed03ea 0x19fc30a806b0766 0x15c31e867d0d0a 0x8cc15840578cb6)) (q (w 0xfb41f782c3116e 0x104c207835106a6 0x14941d8858d0b36 0x4e426685390a52) (w 0x187c37386d30ca6 0xd40fa81330c66 0x116c27a84f70d62 0x100c02b837103da))) (q (q (w 0xcc02a8287014a 0xce3d8865b00ce 0x1cda01ac4170cc5 0x1b9413582b5129a) (w 0xd44bc80cf09ee 0xd63d8865b0806 0xedc01f8483056d 0x18f433e868500d6)) (q (w 0x97c40f850e807f 0x4ec05e80cd0192 0x15628d852f0272 0x15b4228838709bd) (w 0x104c1a783510956 0x1542d285d1081e 0x13fc131827110d6 0x7b40358509076e)))) (q (q (q (w 0x13943db841280af 0x15742b086fb0e5a 0x7d43468057056a 0x1a441db803f03da) (w 0x18f433e86850cfe 0x196c2e9803f89fe 0x19e03584a480af 0x15a2052c65b123e)) (q (w 0x1ee205bc351070e 0xe141c3839d05c2 0x103c1a8878f07e6 0x164c2d285d10826) (w 0x144c2b580550b62 0x98c138886b0a62 0x7c40f781f5076e 0x103a02ac06b0a12))) (q (q (w 0x1cb41da8413016e 0x15415a87350ac2 0x1b3c0358509076e 0x247c27b864f0d4a) (w 0x100c01f8057014a 0x196c3d88033006a 0xd622f84aa8067 0x1d5201fc283105d)) (q (w 0x1004019405589fe 0x100c0af40338862 0x29627f889080af 0x5c205bc47b0675) (w 0x27207ec241034a 0x139204ec57b0b16 0x1882081c26b076e 0x118c275410d92ca))))))))) (q (q (q (q (q (q (q (q (w 0x4c60198980821f 0x1014098803311b5 0x12fc4ac84c08067 0xcc27b867a8263) (w 0x632019c0330d36 0x16c418e84590146 0xb3c29982390b0e 0x59e112825282bf)) (q (w 0x5b20c6c4b909d5 0x2274317416d8392 0x45c09c41c98c56 0x4c40bf846e83df) (w 0x14e426689030796 0x7ba0f8c2930516 0x1ac4318861d00d6 0x85449341ef8d16))) (q (q (w 0x85e16082a9054a 0xa24113c2a9124d 0x92610b8233851e 0x13dc33188470c4d) (w 0x231c2f8426583de 0x231c2f342c38db2 0xb0c27b82df8d12 0x14ac2bf89210587)) (q (w 0x226c20087b104ca 0xc46155824902b6 0xd541db81170f8d 0x1b94318861d019e) (w 0xd4634586750dc2 0xb841aa83b70f69 0x1a343488627019e 0xd4427b86630d12)))) (q (q (q (w 0x10043d882ab1242 0x7c432d84050622 0x7c6019892d0482 0xc4615482a50665) (w 0xb040dc81ad088d 0x249a1a8c4ff051e 0xd441a9c2a9054a 0xdc62e9869086a3)) (q (w 0xedc1b882930a71 0x1eec132439b8762 0xc421d9c89b117a 0x9241a883b30c76) (w 0xe6c20282ab0cb6 0xe8417e815e8493 0xfbc06788a1058e 0x103c47e85230652))) (q (q (w 0x16342cd841d0826 0x14941b886fb0a2a 0x99424b828b0a52 0x9240ad889b0766) (w 0x10143d8839b11ba 0x196c01982ab0802 0x7c4214892d095e 0x15ec05b81da82bf)) (q (w 0x2de2d2859b0a36 0x15ec09c81c90c59 0x7262d2859b0a5e 0x10c20f8c9790cc5) (w 0x9fc10b415f82be 0xedc08b87be842f 0x18c42f886bd0c3a 0x92634586b10dca))))) (q (q (q (q (w 0x1a0405b839b0f35 0x13dc33f868d0bce 0x36c481889b0492 0x22f412f88ef01c6) (w 0xd4c31d81b9035a 0xb0415281ed042e 0x92210bc27f0556 0x3c05c42658802)) (q (w 0x38c01e80588173 0x117c07f81bc807b 0x135a07fc19d0faa 0x97c11681b30362) (w 0xb0a163c0e300b2 0x1a041ab839b0bb2 0x13dc163867f0bce 0xa9405c80ff125a))) (q (q (w 0x99427f84250552 0x85c0ad81510516 0x57c13f82ab0cb6 0x57c10b82bf0066) (w 0x1fda07fc0330cb6 0x1efc3b2859b039a 0x7dc08b852b0a4a 0x17c430e81ef04ca)) (q (w 0x1a2c35886e10c62 0xe6c05b8412839b 0x1a342f3868103ee 0x73449684f70cfe) (w 0x56c44d80ff117a 0xaac32d821702a2 0x10040af803304fe 0x3fe0ad88208067)))) (q (q (q (w 0x57e33f806b0c4d 0x10c20e6c88d0d19 0x3540b540338066 0x85e12d8259101a) (w 0xca132c6190d01 0xa9405c40338806 0x40412f42bf8552 0x43e142810e858f)) (q (w 0x674231890311dd 0x75e0eb849a86a3 0x1eea1cdc59b1021 0xed64b983b386aa) (w 0x13dc2ff43d39246 0xf4c27b868c87bb 0x754019861107ba 0xfce1da86b087a7))) (q (q (w 0x45c3de43f98dc2 0x180c2ff806b06aa 0xfe21ffc5f70c1e 0xcc30883ff07a6) (w 0x99447c43d383aa 0x18441e986a70d7e 0x1a221e9c1d50066 0x104c170834f006a)) (q (w 0x13dc2c6859b0742 0x248c4b985290a4a 0x184427f83dd018a 0xd610a81d50066) (w 0x13e40d984b511dd 0xa9427f84a90956 0x24ea1eec2150302 0x7bc01a86a704ca)))))) (q (q (q (q (q (w 0xd3c20985a50a5e 0xb040ae805507ba 0xcc30883d3042a 0xaa4152892703aa) (w 0x10bc23e81d6806b 0x114420a82a10fea 0x133425f822507da 0x1ad4391840f1206)) (q (w 0x155c2d587650b36 0x14ac29284f506e6 0x1f0432c85270a52 0x1acc30b88a30d5e) (w 0xcc1ff80c50cfe 0xb8436d405583aa 0x1ac1da839702bb 0x75401983ff00aa))) (q (q (w 0xd540e4841280ab 0x1a9c35f826500d6 0x24c1a883b100aa 0x23d449582a5057e) (w 0xd60ea8033006a 0x156359892307e5 0x24e34684f70dc1 0x89a02ac055076a)) (q (w 0xd40e4c27704fa 0x180c1df86b6806b 0xd6200803483af 0x2372113c6350c4d) (w 0xefc3484035806a 0xafe22985a08543 0x100c29682ab0069 0xd4645e8412806b)))) (q (q (q (w 0x17fa01ac4050069 0x418e42a18542 0x75c1aa86e88003 0x16ea1dac40f0822) (w 0x6a40ca43d384fa 0xf7636b84d88353 0xfce44d88bd0e15 0xc441fcc4d90e95)) (q (w 0xffe26688b7054a 0x14e41c5846b079d 0xc441c544159206 0x240c29c8313079e) (w 0xee42e380548623 0xe5a02ac2b3006a 0xfb42e5441785c2 0x105e0358416883f))) (q (q (w 0x13140cd838301e5 0x116e13e87ef04b6 0x119634484f70db1 0x2484035839705c2) (w 0x15424a43978912 0x14041dc81d5072e 0x103a02ac2b3006a 0x166c20c83978ff6)) (q (w 0xe7c088858b090e 0x11ae1b982c90e76 0x12fc27d82e510b9 0x8b420a82ab08d6) (w 0x123c245824108b6 0xee41cc80f700aa 0xd4c13e817d018a 0x24b415980350a02))))) (q (q (q (q (w 0xebc014887e80ab 0x1c241da445b84be 0xf8408883ed026e 0x11fe21f84c488d7) (w 0x10d40c64483868e 0x239c21c838c831b 0x97c22183ae8873 0x95c1d2844a8887)) (q (w 0x634424843909ce 0x9620c6c37d0906 0x11ac1f543a588fe 0x4dc03588a28873) (w 0xb9443c446b8276 0x110622083ae88ff 0x20f425e870f0759 0x120e21487c305da))) (q (q (w 0x90216bc2d707a9 0x3c40b84497887e 0xc843d4449b81d2 0x1ac437449d8656) (w 0x20940d286ba894b 0x2094014888a896b 0x5fc23340298156 0x119e1aa870a8157)) (q (w 0x1afc35384cf80d6 0x5bc24e87ac89ab 0x3c4074837d1102 0x166c20783ed0f62) (w 0x135e05e846b0a4a 0x1ec4273c37d08b5 0xd4c13e82ab09ae 0x1404469848b0912)))) (q (q (q (w 0xf8a26bc2b3006a 0x24b21f1c00d0012 0xdc226bc05509ae 0x135c1df84eb8516) (w 0xc440c6825e89af 0x63648184630876 0x10e41f2804d10f1 0x3c405e837d074a)) (q (w 0x14942cd840f07da 0x2f426a82ab08d6 0xd4280818d1082 0xdf422143a58566) (w 0x67428085350887 0xacc01a83a504be 0x1c7c1878090874b 0x14c02680491132))) (q (q (w 0x12741d484c30422 0x10f424d83330872 0x1404440837d0842 0x2482029c0bd1082) (w 0x14c1f9421186aa 0x210405e825509aa 0xa0413b82b3006a 0x76a029c3a504fa)) (q (w 0x146c29e81df0352 0x104c18d85a50a1e 0x7040358355094a 0x1af435380bf0182) (w 0x1a8c35f84d50d02 0x204c1ea40c18c8e 0xeac1d78309087a 0x3040e0c37d0353))))))) (q (q (q (q (q (q (w 0x21041d2828100a6 0x15407b824b0852 0xacc01a850109ae 0xd40ea883280a7) (w 0x13ec23f40c18566 0x3c41be88811092 0x15406082410f62 0xf52060c05309ae)) (q (w 0x77e1d583af0612 0x21241be8813099a 0x15407b82410f62 0x30402982b3006a) (w 0x204c1be81de80a7 0x306140837080ab 0x3041d8853906e1 0x14e4968053077e))) (q (q (w 0x5aa060c4f50dd5 0x14c46e427785ca 0x1843f0879a80a7 0x1a2c30e85f1022e) (w 0xbbe17781a68613 0x97c1bc81b10079 0x183201ec0e30756 0x14c187c5ff09ee)) (q (w 0x2414163882880a7 0xb1e13f85390e52 0xf218dc0e309cd 0x16e41ff43a58762) (w 0x240c163846308c2 0x13ac1b882c784fe 0xea6029827f0dae 0x136c27b831b0491)))) (q (q (q (w 0xb0c1db85d88493 0x99407188768637 0xe943df42658222 0xd5c18d82650d02) (w 0x1a1c2f3867f0f16 0x234c24588170492 0xaac07f82a90912 0xd4280805304fe)) (q (w 0x110a07fc3a90566 0x926280827f01c6 0x7bc35883b70765 0x7be27b87b10dc2) (w 0x7dc160815b0bcd 0xedc20980b703da 0x19fc0af868106aa 0x9240f7868d0d16))) (q (q (w 0x14c13f82ab1082 0x3fc1d482b3006a 0xb04109835283df 0x1b84184824982b6) (w 0x9fc15583b709ee 0x1ec407f83a900a6 0xc260fb85a084cb 0xedc18482490bcd)) (q (w 0x1a34344868108a6 0xea4029827f04ca 0x9da124c1ef01fe 0xddc1d783ab10c6) (w 0x99627b86d106fa 0x97c01e82ef0759 0xddc13b403d81c6 0x994343837d0b72))))) (q (q (q (q (w 0x97c116803d078e 0x125412480e300b2 0x9fc15581d503de 0xacc01a850100a6) (w 0x304348403d81fe 0x237401e892c80a7 0x1660ad87ce807b 0x25a060c71d03b5)) (q (w 0xb7c33f40ff8646 0x242447f41ef8d02 0x49c3af88768493 0x214c35d426586fa) (w 0x22e2045c0450116 0x51a13bc007034e 0xb7e0778277111e 0xbbe2fa80650d6d))) (q (q (w 0x243a1bbc07d0291 0x102c3be43a58802 0xece12585048753 0x11721e3c4910e41) (w 0x124401243d58912 0xdbe27f836e804b 0xb7a0c4c18911e5 0x107411c42df8812)) (q (w 0xfce20384828473 0x179a204c3570675 0xafa205c68d1086 0x1a442f3844383ee) (w 0x1c4a22ec68d0d12 0x7be0f7867f0af6 0xec430880db0119 0x110c36c408d8582)))) (q (q (q (w 0x13dc1b885f10dc2 0x18440a9844388ba 0x102223fc03d02a2 0x10262f3867f00ca) (w 0x17c4358806512e1 0x14418c840909ee 0x1ec41cf809706e6 0x104c2cd857b0b16)) (q (w 0x2f409f813d01d6 0x674420825f117a 0x7540be81c508fe 0xacc01a8153029a) (w 0xf432881510c22 0x102a028c353125a 0x6762f3868d03ee 0x179a028c2bd00a1))) (q (q (w 0xd5c18d41c583de 0xdc43d885f10d62 0x171c42281c509ee 0x1844159803502a6) (w 0x146028803d02a2 0xc440e2c2410829 0x5440288281031a 0xd44968501007a)) (q (w 0x11dc20440518566 0x14ea0cec68b033a 0x6540df82c50aca 0x7740ed832705c6) (w 0x210c032833b067a 0x1ac418481f708ae 0x67427b85f10dc2 0x146c2bd83710f62)))))) (q (q (q (q (q (w 0x22f420985a50b36 0x92c22184291082 0x2320cac2b3006a 0x23a2046c61104fe) (w 0x2340ca419d8426 0xacc01a803d00a2 0xf4c493408d83aa 0x144152808d0552)) (q (w 0xaa40ce8926811b 0x23602882a5011a 0xb04163818d0e51 0x234140828b0ec2) (w 0xd4496850100a2 0x90402a40518566 0x24b401e815101de 0x70402882b3006a))) (q (q (w 0x140401e815101de 0x1441598035125a 0xebc1a0850080ab 0x2b405885b711a2) (w 0x96c11880070016 0x54c15280ef0502 0x14040c68904811b 0xa04145825f011a)) (q (w 0xd40ea815100aa 0xf402880ef0566 0x223c13e881a80ab 0x236077814705be) (w 0x9fc0ef82d9001d 0x206c05782a9033a 0x23441384b50116 0x50c0a38045054a)))) (q (q (q (w 0x8435d400f81de 0x50c0a380451036 0xdf42e6402181de 0x51c02286bb0117) (w 0x9da046c0ef0286 0x140404683810352 0x9fc13e80ef001e 0x15401082810042)) (q (w 0x75401a803d00a2 0x13d4341400f8566 0xd627a85e68043 0xf941f0822d11bd) (w 0x15fc44e403d898a 0x8601086c880a3 0x15e2007c00f0861 0x1a0a02ac1a10922))) (q (q (w 0x176a046c681076e 0x257a058c3bf06c2 0x9f4055414782fe 0x51e13e81468157) (w 0x1dc2007c00f0cb5 0xe7c0f1809706e6 0x2f409e813f01d6 0x81c0cb858b04be)) (q (w 0x104c3d889270b36 0x18442188153117a 0x124c32882a902a2 0x3c12088170a02) (w 0x49c44b413d925a 0x4f416081e1028a 0x3c49685010ca2 0x23540f2413d8392))))) (q (q (q (q (w 0xedc360808c827f 0x1ed2010c02100a6 0x19fc029c2e106aa 0x14c36241458d06) (w 0x14e0a284f70d62 0xaa412f8197124d 0x2f4062830f04fe 0x1ec446e846500a6)) (q (w 0x5160498241102e 0x1b120c6c08d0d21 0xdc43d884f7076e 0x14042498145031a) (w 0x4f609e800f125a 0xf20a2c2070581 0x22f41f6815902a6 0x1cb42188413081e))) (q (q (w 0x114c26384df0b9e 0xdc4232837d1092 0x1404249813d0482 0xf6049800f125a) (w 0xa9415488eb124d 0x136201ec00f007a 0x22ac1868201037a 0x95412b82f70552)) (q (w 0xe941c6875f0756 0x213440b837d1102 0x90449685010926 0xf41d8800f027a) (w 0xf44a1800e807b 0xf4460800e807b 0x4f60cb8046807b 0x17520acc0e906fd)))) (q (q (q (w 0x6c40d3419584ea 0x69e03b87c4833b 0x5820d4c12307f9 0xd9c1a2407780ee) (w 0x24341f383a70b72 0x176a0d8c06f0646 0x114c2ea830904ea 0x18bc13a8938837f)) (q (w 0x6fe0df860b0bde 0x13740e0c5250275 0x76e0fa835500d6 0x17e40ed81b10c05) (w 0x2f42ea82750c12 0x76c0d886ae83bb 0x6fc0ee86cd0c5e 0x137403081c0837f))) (q (q (w 0xefc0fa80b10bb6 0x75c30481b08163 0x2c62fc80b103b6 0x70609b85251269) (w 0xc3a0edc0e30e01 0x14b423285d504ea 0x196c01e80ef0c22 0x1a4c454846683bb)) (q (w 0xefc18485e90362 0x1a64300862908a6 0x2c20d8c0bd0d2e 0x6c40df80bd077e) (w 0x196c01e81dd01e6 0x1e62058c0bd0016 0xc8c1f381b187da 0xfb43f641bf8bd6)))))))) (q (q (q (q (q (q (q (w 0x7761f583e706e6 0xc8c23283b700a5 0x38c3d883b703ba 0x1a62058c0bd0162) (w 0x158c3b286f3056e 0xfb420885a50b3e 0x1242f188bd07ce 0xf40a4806d00fa)) (q (w 0x78e1e0849e83c3 0x1c3420787950f61 0x24b41b983ed05ba 0x1bc48683e7068a) (w 0xd540df89210646 0x7d418481e3069e 0xdf401441bf88a6 0x1ec4014c3ab075a))) (q (q (w 0x196c0df83b1076e 0xc8c25286ae837f 0x7d40d883e70632 0xeac1be88cc83cb) (w 0x7941d883b70f62 0x14b40df86890c5e 0x196c01e80b103c2 0x6fe01e852c8163)) (q (w 0x5dc0bc817b1249 0x79606a81e18bae 0x7be0b7816b04b9 0x7940f787111259) (w 0x17541318275061e 0x21dc25341e58cb6 0x5dc0bc817b03b6 0x1ec40ac85fb0c96)))) (q (q (q (w 0x7941d883b7077e 0xedc42687b082b3 0xe0c1f281b10762 0x1a242ac84f50dba) (w 0x6fc0fa80b102b2 0xeac3d840b18cb6 0x17e20acc3b1076e 0x6c62ea82750382)) (q (w 0xdcc292839b07c1 0x1ec446e873b026e 0x6c605e81b101c6 0x2420dfc5af08b9) (w 0x97c048c7d1033a 0x98c1a781b1037e 0x114c2ea830903c6 0x10402681f50222))) (q (q (w 0x196c2968045024e 0x10623280b1007a 0x1ec401480e3061d 0x1041d883b7077e) (w 0x10605381e08053 0x24b20cec12503dd 0x4a405680af0fbe 0x6c409081ee8363)) (q (w 0x17541318041033a 0x1aea020c65b08ca 0x17ea090c1250dda 0x3d20cec0a703b6) (w 0x6740ac80af06fa 0x1041db83bf0f62 0xf4058852d0052 0x14c23240298126))))) (q (q (q (q (w 0x18443d881dd0646 0x5242db80bd01b6 0x97a020c02900f6 0x2c63ae818b066a) (w 0x3d60ee832300a5 0x7ec217847511ad 0x142c29d85a70322 0x141c288827304e2)) (q (w 0x107438384e50a06 0x1d9437d865d0dde 0x166c2cf859d0b52 0xc8c490419d88a6) (w 0x103c1aa83ed07ce 0x3240ce41b18826 0x6c401c80f5019a 0x6fe1be892c81eb))) (q (q (w 0x38c05882dd075e 0x9d407a87b1061e 0x754125845309ca 0x166c2d485a50ac6) (w 0x11940d8859d0df6 0x562058c52d11ba 0x1ec418780e3037e 0x10405883b7077e)) (q (w 0x130a020c029007a 0x124c02940b186f2 0x6c6108841281eb 0x237406680c9033a) (w 0x3d60ea849301ea 0x249c0ce820306a1 0x14c40b80cd0192 0x92c12088dd125a)))) (q (q (q (w 0x7ac17c819703aa 0x92c3d880f503ce 0x2f4071843880a7 0x2374496837d100a) (w 0x49c02685010926 0x14a066c0410052 0x49c06687b1076e 0xe4005803d0a5a)) (q (w 0x1040258045009a 0x24b2014c4650052 0x19fa020c2411062 0x1040f0404589ea) (w 0xfec1f240298052 0xdc401480928097 0x14e0a5885a8053 0xe82066c20b0279))) (q (q (w 0xb841b6809112c2 0x1bec27182630586 0x166c2ce857b0b16 0x119432d83b7081e) (w 0x11ac1df87a68123 0x2f407188dd061e 0x2443d888770b6e 0x12402183231242)) (q (w 0xfec44c816f098e 0xfac26284bf07da 0x9041f2832b0ebe 0x1092021c0410cb6) (w 0xda40c081850436 0x122c1b283431132 0xe7416e82e11242 0xfdc207859b0b16)))))) (q (q (q (q (q (w 0xc5a048c3e707da 0x13f201bc469006e 0xa6c3f284810592 0x36c1e88037124e) (w 0xb0c49888dd0292 0xe741a7858f0afe 0x248417d82e10746 0x12419183210b2e)) (q (w 0x1ce418c865b102e 0xdf43d8809107b2 0xa401e846506e6 0x249a01bc241072a) (w 0xedc01b817902ee 0x104021837d0f62 0x90449688170052 0xd0a01bc0291286))) (q (q (w 0x49c090404186c6 0xfb41f040438732 0x166c1ce840f06e6 0x4e429485250b1a) (w 0x13409388dd00d6 0x248417081e10222 0xdc014848b08ca 0x196c3d88501076e)) (q (w 0x2b405784c48123 0x14bc09b88dc815f 0xc3a07ac40f0b4a 0x2f407180f5077e) (w 0xf841f683f71222 0x10c3af816f009a 0x444048837d1102 0xdc4968241015e)))) (q (q (q (w 0xd2201bc0291286 0x10e0cf80850926 0x2c2048c12706ed 0xc841f040b189a2) (w 0x98406d829a81c7 0x5dc0b5816f012e 0x7d42a140f582f6 0x38c3d641218e2a)) (q (w 0x4f61d9895a81c7 0x5ee120876702e1 0x1d9c0b581770af1 0xe320cec76702e2) (w 0xa5c3b041c19112 0x21e20eac1870302 0x2a420d41db81da 0x516147814483bb))) (q (q (w 0x55c15182a70666 0x79e138850a83cb 0x25a20d1c1a30721 0x13820f7c4910332) (w 0x14742ae41f784d6 0x50c03b81488403 0x8460da872880ef 0x126210dc33307f1)) (q (w 0x1ce441b423188a2 0x181409e862484bb 0x1334393825c827b 0xa5e031813a84ef) (w 0x4e215ec05b0df1 0x3c443042c38dea 0x1ac19e42c5880e 0x1c5410080f8858f))))) (q (q (q (q (w 0x3e404c81368403 0x146c0b24099817e 0xd6c3f440bf8ac6 0x103c22a83870476) (w 0x1cb427284e30826 0x8042ae85610df6 0x20020b2c2750e2a 0x1534114420186aa)) (q (w 0x162c1cf42298996 0x14e211dc5c906e6 0x9e412d42d98662 0x34004888685bf) (w 0xb8e1e3865a801b 0x16d217bc75b09d1 0xf8443883190222 0xbee15a869485f3))) (q (q (w 0x111a186c19706dd 0x13fc2bc80a511e2 0xbc06f872a814b 0x117c24484aa8623) (w 0x8e01182f48637 0x1ae2193c3c50a71 0x104a19ac3ed0fee 0x114444f433b86aa)) (q (w 0x112418380228683 0x117c0cc831b03d2 0x16c09c4023891a 0xc6e27a8662860f) (w 0xe741668375002d 0x13dc2bd858b013a 0x5e17084130b36 0xad40fc81fd03cd)))) (q (q (q (w 0xd7c2a4409d856e 0x237c1f241e786ba 0x9ac33d41f987c2 0xc4c23741fd8d22) (w 0xb0e16182b6859b 0xe7a033c1f500cd 0xc408543518f66 0x42418a877e86b7)) (q (w 0x81426c4109820e 0xcc20080f2862b 0x22f42f686c681e7 0xd7e1eb84be86bb) (w 0x81c0cb827d06dd 0x13ec1af833304fb 0x2e21afc2a50552 0x2e627f88ad0576))) (q (q (w 0x2e439c835f094d 0x2e613e82a9054a 0x23ba13ec22b05bd 0x3a108c1ad0422) (w 0xd6419e42bb8172 0xee406383a085bf 0xd7e15d803c86b3 0x2e624980b90a01)) (q (w 0xd8e4568197027d 0x3e00780b91241 0xbb41c080e9075d 0x3a61dd87348173) (w 0x1c1a1b2c4970a01 0x1d243b44367876e 0xdb61db840e86d3 0x3ca020c48b0081))))))) (q (q (q (q (q (q (w 0x1afa079c3e7080a 0x162c396839f066a 0xb3219ac55b0ac2 0x240c14581b30876) (w 0xf414083470a72 0x1d2a0d9c40511fe 0xb36202892d06ca 0x131c262823b0f11)) (q (w 0x23fc124843f0477 0x1a340b286828493 0x9221a3c67d0d0a 0x3bc30887b1017a) (w 0xc3c0d9852d04ea 0xb341b8825b01b6 0x1302124c92d04b2 0x924120823b8476))) (q (q (w 0xb341b8861104ea 0x3bc06d87b1061e 0x14b412c825b017a 0x2052124c92d0366) (w 0x10140d7829b06ca 0x136c124892d0366 0xad4296425b81ee 0xdde2c9856306eb)) (q (w 0x196c1a387d703b1 0x131c1f685c71182 0xe7c1b984c307ca 0x12bc0b8812706ee) (w 0x924131852d080a 0x3bc3d880e501d6 0x24b40d9825b04c2 0x3bc3d8823b0482)))) (q (q (q (w 0x98c496825b04c2 0x224c0b0423b8492 0x5240a1804900da 0xe0c0d280fd11da) (w 0x134c40a84c30482 0x101413081af0536 0x3f6124892d0366 0x2f407786110475)) (q (w 0x3de26d80f701fa 0x1ec41db81d90319 0x1f7435d40fd89b6 0x3f4132837d109a) (w 0x36c202892d0762 0xdf422082408287 0x1cbc12041619102 0x13020d7c92d098a))) (q (q (w 0x172427184c706ca 0x92413184050b16 0xc3c06d82610286 0x1b1a0ecc92d01ee) (w 0x130426387d70b8e 0xf9c09083ed0b7a 0x3d40a4805b0092 0x6840d2865b11da)) (q (w 0x136c13181b3080a 0x12606d82610316 0xf7c15c80410cc1 0x5240a78563033e) (w 0x21c3bb85d102d6 0x131c49084e30122 0x90423284c105c2 0x7641ce82dd0092))))) (q (q (q (q (w 0x6bc1b9838306f6 0x6140a181610f62 0x36c13c8261124e 0x101407b830f0506) (w 0x98c49681b30a5a 0x1e8417d40498492 0xcd41cf858b0b36 0x24843a787b10762)) (q (w 0xdcc1be83ed017a 0x9842478489086a 0x140412084c3116e 0x13341668927061e) (w 0xa1413d82870e96 0x924131804906e2 0x12649684050366 0x314043c751073d))) (q (q (w 0x133439a83708123 0xdcc07ac4c3098e 0x12446e892d0122 0x1ec41be80f481ef) (w 0xc3c496852d01ee 0x16e407140f584c6 0x9040b882ed05d6 0x21341d2838d0842)) (q (w 0x24b4440837d0802 0x22dc23085b88243 0x1d3c21182410287 0x18443a584cd122e) (w 0x72407a83b10242 0x10dc12040f5925a 0x24b40a4c9030e96 0x9d407b416181ea)))) (q (q (q (w 0xc3c3d8861101ef 0x5841af852d06e2 0x196c38a809282d7 0x158c15c81ed004a) (w 0xec426384e30ba2 0xdf409082410986 0x14b413a816b1102 0x24b40b0837106be)) (q (w 0x20d20b0c0f5061e 0x3dc3d888810802 0x3de1878161125a 0x5ae1d881210c21) (w 0x5ac07b835f0a59 0x3d40b0894706e2 0xa1c0a440f5925a 0x130a07bc0f5125a))) (q (q (w 0xca0a4c4d106f6 0x16f412c41619202 0x5ae12080f502c2 0x5620d2c5af0bcd) (w 0x21c40fc8735014e 0x13f426384b7055e 0x10842dc82db090a 0xec409080fc82b3)) (q (w 0x87a090c0f706e2 0x171c09084c70672 0x10c40ac82d10482 0x14b41418279124e) (w 0x5ac13180f504fe 0x12407b83710292 0xc1c1a541af925a 0x1eb4088848f05ce)))))) (q (q (q (q (w 0x87c3c184b707ca 0x1f5c38283ed069e 0x10c40ac82d1035e 0xdc4131827f0a5a) (w 0x48402488dd01ee 0xa0c13c89270b8e 0x524120816b01ea 0xaf40f54121925a)) (q (w 0x5e402381c303da 0x15f445780bd01aa 0x48427f80330342 0xa0c13c852d124e) (w 0x9040b5826304fe 0x48607a804911ba 0x33445982050955 0x9641a7809308a2))) (q (q (w 0x104c19d84df042e 0x1d442cd85c904c6 0x130421384c70b16 0xdc407e843109fe) (w 0xcc457888101ee 0x14b4201892101ea 0x24b409088170576 0xb842be8464819b)) (q (w 0x3341cf839d017a 0xcc20180fd1242 0xdcc07b837101ea 0x48444087b1098a) (w 0x122422240cd925a 0xcec26f809308a2 0x1c620acc59b0b92 0x3f429684c70fa6)))) (q (q (q (w 0x48444083710982 0x3dc066803d125a 0x172437b84e2807b 0xdc407e839f0b16) (w 0x13141b984c1098e 0x24b409088810f62 0x4ea0b5c03d01ee 0x44429787730f9a)) (q (w 0xe7c39d848f0b26 0xdc421880fd006e 0xb8a0d7c0df0f62 0x5642fe82f50616) (w 0xe7c2c9858b0a5e 0x248421880fd006e 0x37c3d88371035e 0x10c407e835082b3))) (q (q (w 0x5ac0ac834f0f62 0x12446e80cd007a 0x52407b837101ea 0x130421384c71102) (w 0x24b409084c506e6 0x234c3b18276807b 0xcbc0e8841905b6 0x1fd40a48739116e)) (q (w 0x126496874b099a 0x1852066c1491259 0x133425f40f58abe 0x1fe249807e81ef) (w 0x38a090c4910345 0x123c1f940e385ca 0x8e105802282b3 0xb5c48f0339)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(6,71939498793112199188775054),(7,12953509966),(8,98967590600810),(11,155185875094005305429377127046689518272535),(16,136355683942489),(17,72846304045474638944657577),(18,1040432681274704047),(20,74962256289212361784475745),(25,14966702233),(26,9664618512),(27,74961887318280646809296993),(30,1499314),(31,65288746528717261354746001),(32,72846193346994698733568198),(33,932345739924816007),(34,13825368142),(35,1071953480082833547),(36,136903963320498),(37,122059884830874),(40,15680196381248863199246),(41,8191178614880561479833),(42,74962256293718160435437736),(43,14965915678),(44,869295894494912657),(51,4169319980767008645151),(59,549703412339126928166935003286),(63,8191286724913870004363),(67,3247018815224801591318),(69,1094496769671291015),(70,117655865073722),(72,26599578134321574636150809),(73,1966192),(75,828762946549137542),(76,86448526675474818955157523),(78,117277610963816738915106833),(79,282270278373146871828672757766),(82,5030631862748276263157399928823974),(85,1089998116370178217),(87,133605830647955),(88,133605092925618),(91,106691651544554202632413198),(92,73450766937268104845516947),(95,130872972157190267312922638),(96,1771099123350428139534),(102,1745074),(105,87971601784979),(113,122060556353675),(116,4464634531227604811801),(121,66498373347121390960132230),(122,1277980),(123,136905506963666),(126,14362288217),(127,7637866378407462453382),(129,113643491624268673533354039),(130,64987511270063823201181838),(132,564567458592767445992035500180),(134,9150404801458388541468),(135,1121530463137489065),(142,163425615864559321056148537350),(144,1040428282691068039),(151,995412077962240146),(152,1099011914909270196),(158,963870386419859479),(159,1071953480082882726),(161,9187577555125043757229),(162,869290946692645017),(163,1089977224978096297),(164,16309199026),(172,614091710584567810178229362838),(174,8855473044873370263623),(175,927828388549615631),(176,8523400165938068603033),(177,10847144907794660253702),(178,164715609380834053907656073093647085805590),(179,1396214294466838550),(180,194621209395299),(181,614090803558058118686878875786),(182,1026919682966642856),(183,98416089710726),(184,124804368777350),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,8375758671996754477194),(196,8375632554165831827623),(198,136353803870266),(200,10846928735012546469894),(201,12027736546106405347334),(202,36574175471422335386771481),(210,1179664),(211,8191142586083274047633),(212,8412715207792929251467),(216,1585380326116171864),(223,1761491),(224,73450766964290252902662348),(226,75264598424576063356346520),(227,11544125578),(229,130853629173902),(230,1080943079298834479),(234,1121522214183026840),(235,9150512885652569923662),(237,968372336846889098),(238,12416606359),(239,74961592138866218084008086),(240,9799024774),(241,4169432588351825379376),(242,1022423230030520473),(243,117269494288329120636485649),(247,1121523314097250473),(248,1490998),(251,1042418959786412277015595376678),(252,8191345276104387821714),(254,1116998264596930615),(256,4169401058206027399182),(264,616566683599627291505471135913),(269,9187573048773214306472),(271,134156526518476),(272,1080969475564880016),(273,7084382990303170535576),(275,16241639454),(276,35365286459710967164330002),(279,100067639189650),(280,8596691704486682099791),(281,12953526425),(284,7626485626920758319577906935300162),(288,1884387),(289,1103507265045233832),(291,14832279698),(302,9187573055922724569288),(306,1094492917622554763),(318,1094475326912929942),(325,16712081601),(326,136903694655641),(331,1288072926217814033),(336,1116976276981882938),(349,14966857911),(351,36574175471427284732608529),(353,292760366138736654),(354,972895730905047175),(355,12322785372643577421855),(356,136355885244595),(359,14794739153262386675778),(363,1117012018358452376),(364,1121529913180610744),(367,12322933991431280402446),(375,9150512881256066572303),(376,8523328107792261324935),(379,616567892525618061064776859854),(380,4624939101508692177580952006156302),(388,4169432588351825109009),(390,8228076619823022727337),(391,1245208),(392,6752269527285920596103),(394,72846193157825370428661928),(397,12214755382),(398,1522279351851835410),(402,8191345273908451557514),(403,9187573048774825017497),(405,122059885224090),(408,1121529913180627159),(409,124806650757288),(413,1585329197751664719),(415,12322780866295170981919),(416,13577853039091116417041),(418,936862535504150670),(420,1071952929722843274),(422,122060556288147),(424,3579064714901121007638),(425,1581224),(428,12618009843414642122777),(429,65289410679054060817121415),(430,131955220938833),(431,16644579511),(433,71939498806625747118448812),(435,113643491678320666228826199),(436,999914577742479498),(437,1085492868750647441),(438,1585333595798208599),(439,8228076619823022727334),(440,2031736),(442,21476409400),(453,133605831155925),(454,133605160050886),(459,1585401225091489880),(466,133605160050823),(468,1085481323139948679),(474,106394622792125097779667036),(478,1585333595798102089),(481,1026940026482163865),(482,1121521666105114777),(486,136354006221005),(490,1085494517279621265),(494,6789212565475876470904),(497,1026919682631073959),(511,9187573048775898833064),(518,1697919186288181295),(522,75264598406561664846864536),(523,31133086873890275574669337),(524,131957301805228),(527,207272773689432),(529,16711983320),(536,96),(551,71939609680763667063554182),(556,13282160193960348811304),(557,569519521387309359251695526038),(562,1884262),(566,1117024664621465768),(568,1117025214175502509),(569,1117024664621220008),(579,13893214362),(588,4169450606599229603919),(592,75264635363083714307678358),(593,100616656593031),(600,1116992773347090489),(601,222109201236019),(615,34155733468823774910734358),(620,1026919683100868776),(633,4169401058206027358255),(641,14351864145614343323654),(643,14499438098204019736582),(646,29058670640),(647,14942159955973048975366),(648,15089733908562725388294),(650,3449143),(651,4169432579004432842800),(652,3514655),(655,3514649),(656,3547417),(658,3383583),(662,1572928),(663,3547423),(667,3187015),(668,136905506881720),(671,3350823),(672,292760367212609550),(675,2810191),(676,14315123807345938333762),(677,3209985700644520189978),(679,3383607),(680,20871389240),(682,3547447),(689,3547457),(691,282280555201983913344918634514),(694,14942313105852063088706),(696,15052993570294320398402),(697,1116972981198831736),(699,4169450602749730758703),(700,74962256325246109491724454),(701,3383631),(702,1040432131183337622),(703,3481935),(706,3187027),(709,3383639),(710,3449175),(712,3514711),(714,436899747295928376),(715,8966144562597096276107),(716,4464634531228745654297),(720,4169432588351825117201),(721,2951834876848101343246),(725,3449191),(726,3481959),(730,2914918868503522131982),(732,15302631624),(736,1801504180029521972),(737,71939609455562242936610982),(739,16175128798),(746,36574175471422335386845231),(747,80273610948666),(766,1288072927291629590),(771,117657945710681),(776,136353804386393),(781,1035914786183626779),(793,1080950782457413659),(799,101717040849042),(804,16309330098),(806,175929444278319),(810,1540347081171599447),(812,3247018815222519644185),(813,1425454),(815,8892402614601480544361),(816,1080959577744744497),(824,999886538719502471),(861,824241204979908742),(865,1040432130981970062),(869,16309387477),(875,15369437304),(888,8781650092016033931406),(893,3449209),(895,8781690611216795689130),(897,36574175471427284195803161),(898,4464634536726706651192),(906,1441214007528063023),(909,11437526296992653131814),(913,136905506832562),(918,3514721),(920,157786428899408),(922,544999332492353592),(923,292764765796057110),(924,1876188),(925,3247018815222519644182),(926,3247018808625449877526),(927,3088727),(929,1026942774925672648),(930,1117010367546597430),(931,2892119),(932,14899863727),(933,136905506963634),(935,136905507012824),(936,23018872888),(939,12215279762),(940,1044962120432017583),(946,3481969),(947,1040445877024710791),(948,999914579822854282),(950,55616823422433217888854151),(954,13872496542762075086873),(956,1441218405574565936),(957,932341341543014542),(960,8191291231262544814215),(962,12618009843415447429145),(963,1116998273120706712),(965,98967590600762),(966,106115020226720),(967,123314123386407213708361757),(968,968374537145409671),(969,710650429112027053534472577049),(971,977398780709625990),(972,436899747295928368),(973,1585329197751664657),(974,3579064711052628934726),(975,1094496769738989718),(976,1585320401323089945),(977,136905573990569),(978,999917328870744214),(981,1071983718934585510),(982,999920077649854668),(984,1753174),(986,3579064714900986707990),(989,157786428866640),(990,3579064711049407315982),(991,3579064710499651502097),(992,1288061931101593622),(995,3579064711049407315990),(997,133605831123154),(1003,4464634536726975152184),(1005,8191268687422998921355),(1007,133606099534002),(1009,193528878342224),(1011,1288077325875011610),(1012,289712427268365160154757873716),(1016,8781690634858376126599),(1017,1121530463808970968),(1018,136905507045596),(1019,1585329197751697487),(1020,1121529913717588168),(1022,4464634540575601393744),(1023,3579082725451138416654),(1025,11437373169657520209951),(1027,544992735422586936),(1028,8191160601031942029459),(1029,544999332492353561),(1035,133605830877365),(1038,12618036865563303231567),(1041,134156593627341),(1045,1094496770006950035),(1046,75264487744095128357609640),(1049,1080990369305968814),(1052,9187573055923261432008),(1056,15503966415),(1059,1288077325875011598),(1060,134156727894231),(1061,999920077649633427),(1063,1585333595798167632),(1064,8781695141206782566535),(1066,1121523315305160857),(1067,1892559),(1068,1949903),(1074,544988887400325145),(1075,123615100291544634567647238),(1078,8892402596457726746766),(1079,4169401058206027431950),(1080,1026942774925656218),(1083,1094500068206264470),(1085,1094498968359321746),(1086,69521425950599287017750671),(1088,133605831139506),(1089,1094498968694866066),(1090,1040432681274695830),(1096,71939609680763667063554191),(1098,106114214731921),(1099,6789226074074862731402),(1100,8966144562597365088410),(1102,12322888959833724805134),(1104,12617969311018801094687),(1105,927828395126538267),(1109,133606300901577),(1110,71939498793112749145948328),(1112,8892118868581690892434),(1114,130854300278953),(1115,16376365229),(1117,833262149740863630),(1119,64986588923848540422348935),(1120,15503966383),(1121,36574175471427282584936465),(1122,1085494518353567920),(1124,601708380518645410685210747014),(1125,86871888846983),(1127,1585320401054588945),(1129,16175194339),(1134,1294366),(1136,9187577554575019221164),(1138,1117024664621359272),(1144,1071984816164249742),(1146,136904567341208),(1147,8855364996965891448886),(1149,122056126210131),(1151,1949855),(1152,1040432681274720431),(1153,136905507012792),(1155,1094475325906346131),(1157,1117019159009247337),(1161,589329282504815960585776996486),(1162,8523364137141049614495),(1163,1121521114201645228),(1164,122608969900166),(1165,133605092581515),(1166,824254950418882710),(1168,1687630),(1171,12081004712),(1174,242),(1175,16712007864),(1176,100949106358957323512569887),(1177,11437373169657520111647),(1179,175926222970905),(1182,8781582524825738797191),(1183,1121530463808970936),(1184,1071953480082833423),(1185,16175055023),(1192,136904835883177),(1193,9187573048775965868185),(1194,87421510402190),(1195,75264635322574957832405161),(1198,9003105606936741445811),(1201,175929981149239),(1203,11806461178466844139537),(1206,391848905400533017),(1207,9187577548526832779416),(1209,10551929466763308425241),(1211,289712426013869455805281026054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397854,get4 s2397854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda0b2c3bf02c9 0x9ec416403789b6 0x1840f982c2833b 0x116426781928347) (w 0x28c129842b02c6 0x16cc2c38537063a 0x15b416785490a7e 0x103c1f883850f1e)) (q (w 0x644bb40a385fe 0xec499880309c6 0x47401d88468033 0x6be17482da823b) (w 0x8dc1c4809b0451 0x9bc3ba80f9049e 0x155429083bb018e 0x6ce2c585c90b26))) (q (q (w 0x3f449088cf0349 0x1cb404180710862 0x47c0a585610282 0xacc20282b1056a) (w 0xdc4135817d01b2 0xe5a038c03d03e2 0xec42718431098e 0x158408586fb0e5a)) (q (w 0x74c15a80bb0aba 0x1c414c8927055e 0x36400382b30732 0x7c41b8826b019a) (w 0x1e6c0494071807a 0x138c26388230862 0x1cb42ae86fb0b72 0x22c404940838ac2)))) (q (q (q (w 0x259c15c865b03fe 0x249c0c282db0106 0xc4016802f034a 0x3340038071003a) (w 0x3f401e81f104d6 0xad200ec39906e2 0x101433881a50106 0x7c413582db030e)) (q (w 0x1192038c187007a 0x1d441ce82e10b8e 0x24841cc80fd080a 0xb440c184190752) (w 0xfb42ca84308107 0x36649684d309fa 0x362085c56d0965 0x130c1b980710106))) (q (q (w 0x9ac07e801d09a6 0xe644968371019a 0x5ea00ec03d03e2 0xcec2098921069e) (w 0x1438a85610e5a 0xf2c3f94071800e 0x2482041c4cd1072 0xfdc279804902f6)) (q (w 0x140388263064e 0x1014460865b000e 0x1d2c12080830126 0x24b432484cd0986) (w 0x21540a183328093 0x1241d8828d0e9e 0x133432482410862 0x76496801d0e96))))) (q (q (q (q (w 0x1fcc46282450445 0x1c40498839127e 0x7c418782690772 0x196c15981d5099a) (w 0x101449682411182 0x1d2c26684c30862 0x12601e801d125a 0x21a038c26901d1)) (q (w 0x1c426384c306e6 0x9a402483710c22 0x24b400e830f018e 0x7601e81f10732) (w 0x12636784f70d09 0x1c61db826b010d 0x20e35284f70cf9 0xbf419483870fd1))) (q (q (w 0xe74271840f0826 0x15842c586fb0e5a 0xad41db855b0aba 0x20c024892d095e) (w 0x144401c8170810f 0xca423285710896 0x10ac16e82fd08a2 0x139420784130316)) (q (w 0x1bec396824d073a 0x132411b854f0b16 0x1cd42ad855d0ac2 0x3440438173056a) (w 0xdcc1c180710196 0x9ac0418049125a 0x131c39a4039876e 0x24b41db80390986)))) (q (q (q (w 0x7c41b8826b003a 0x1e1201cc431007a 0x98c218830f0ea2 0x11843a78903078a) (w 0x5c4093859705a2 0x130c12083730706 0xe43a584cd0c92 0xf40f8892d003a)) (q (w 0x22dc4ab401d880a 0x1d2c26683ff0482 0x42a01cc739125a 0x139412783870606) (w 0xe41b8826f0b32 0x103c20983ed0652 0x162c2aa859b0b92 0x20c02487850b26))) (q (q (w 0x7c4063801d0a5a 0x159a043c3b9007a 0x93c1ac83010136 0x15542c580fb01f2) (w 0xe142e885c90a42 0x1c143eb84e30652 0xdc4261826f098e 0x20c024892d095e)) (q (w 0xee401e81f1018e 0xdcc391809b86e6 0x254a043c92d010e 0x24b414980390c92) (w 0x130c32a81088197 0x54406984fb048e 0x162c1fb892d0c92 0xedc1f6840f0b36)))))) (q (q (q (q (q (w 0x21c18780cb06e2 0xc3c119801d0a5a 0x33600e852d010e 0x3461478289124d) (w 0x41c09387db01e5 0x5143b681b702ee 0xb0415283530176 0x33415480d10556)) (q (w 0x34c202892d0292 0xc3c00e852d02a2 0x24a00ec431010e 0x84c10a81a5057e) (w 0x21e160835303da 0x6cc14e85551005 0x26c45086590b26 0xf40f8892d095e))) (q (q (w 0x2ee26d801d11ba 0x10c405d8233061d 0xa441a940cd84c6 0xdc41db80cc81a3) (w 0x25ba066c43101a2 0x24b426680390196 0x215c26789208197 0x81c23280930cb6)) (q (w 0xb040438353042a 0x21e46e80cf076e 0xdc205dc26f0175 0x10c406680cb010e) (w 0x741cc803d03e2 0x10ac0308162810f 0x14f412984df034a 0x143c04f84c702b6)))) (q (q (q (w 0x99c13684c3061e 0x18f41b9809b0036 0xe8408a81130032 0x1f9c42387c11142) (w 0x14bc2aa858b0df6 0x103c2d2859b0b3a 0x3340658371076e 0xfb41fd843101ea)) (q (w 0x21c1cc892d095e 0x7446e80cf0106 0xf9200cc03d03e2 0xa5c08889210806) (w 0x28a030c0cf0fce 0x161427181ab0002 0x103c20983ef03ce 0x166c26f88a10742))) (q (q (w 0x149437d85150b1a 0x69407a80610a52 0x24b4257815b02ae 0xedc06780830092) (w 0xf405d81f08003 0x6401c8371076e 0xfbc28181e680c3 0x211c207841300be)) (q (w 0x162c31e852f0b36 0x45c08a81130b26 0x26e067873b073e 0xdcc26184c70001) (w 0x55c0d280f50136 0xedc030830f02b6 0xf40f88087125a 0x7446e80830092))))) (q (q (q (q (w 0x10c400c803906e2 0x661dd80908003 0x33c1b980710861 0xf40f8801d11ba) (w 0x3f201cc0010a5a 0x130c26387350732 0x14b4496826b0072 0xe601e81f10002)) (q (w 0x10c404984870361 0x98c187893f064e 0x158c2cd82b5126e 0xe7c08885930b16) (w 0x24b426680cf0e76 0x9140e9892680c3 0x1d3c3d184610ff2 0xdcc03083b10a72))) (q (q (w 0x133432484c30482 0x14b401c83710e96 0xf449681f111ba 0x1d22000c001003a) (w 0xbc0de401d8806 0x131c1be84c2805f 0xad42ae86fb09c6 0xe649680010f62)) (q (w 0x5c2030c2f302e1 0x21c43a18321014e 0xeac12082eb0382 0xdf444083a5071a) (w 0x1ec432480b10802 0x2502038c92d0002 0xec4038408783da 0x9ac0f840398072)))) (q (q (q (w 0x494030403d807a 0x10041328877075e 0xf401c406186fa 0x4a407681708073) (w 0x13ec07183e5014e 0x10f41d784010556 0x130c120852d0a02 0xe4200837d1102)) (q (w 0xe649680010f62 0x1ec41be872306e1 0x601c892d0002 0x5fc1af82810421) (w 0x118c48180aa8073 0x96201ec35f0502 0x136c36b83dd07c6 0xe2038c35f0502))) (q (q (w 0xb641e74039807a 0xe2c12f81010626 0x65c12085391206 0xaa4038803d028e) (w 0xd7c14084db0dae 0x3c19b88328123 0x3e1548071007a 0x3a01ec2a900e1)) (q (w 0xa9404882a50576 0x3e1af82810582 0x3c01c82a50079 0x130a007c35f0516) (w 0x2c044403983ba 0x74c26c403d800e 0x198a038c74b0fea 0x9d4381408983fa))))))) (q (q (q (q (q (q (w 0x26e13788c28123 0x652051c1d30fe9 0x1acc30186b703ae 0x6242e140a78d5e) (w 0x2ae0be84ff0482 0x1542058c20b0629 0x6a205dc71b04d6 0x57435940cb8646)) (q (w 0x16e42108848819b 0x1b5c14982b081a3 0x3440c3818511ea 0x133426d83fb0b72) (w 0xfec15840d1925a 0x914496821b0522 0x1cb4207843081b3 0x98c1ba83b10ac2))) (q (q (w 0xb541f680d90552 0x1e8421840d981a2 0x14b415a85610e5a 0xaa413183ed061e) (w 0x91426687a30436 0x34445587b105aa 0x3a649680d90e9e 0x24b4000824112b9)) (q (w 0x1184074828701e7 0x91426680d90e9e 0x14e206cc92d01a2 0x34406c89030626) (w 0xd5434940d1925a 0xd5434640d98d3a 0x40611f800081d3 0x118c4b688e10a59)))) (q (q (q (w 0x133407981f10262 0x40410d84010f62 0x24b406887390146 0x712079c001044a) (w 0xc3c0798285021e 0x40410d8401099a 0x24b406887390146 0x240c118809281e7)) (q (w 0xf2c1e4829504ba 0x100c490843101e6 0x40410d87a30762 0x11f439c84cd0146) (w 0x3ce068892d0fea 0x4ac0968311012d 0x3c49082b10196 0xd34228822f0932))) (q (q (w 0xcb4481809307ce 0xf1414a825d0862 0x1fd423e83cb0792 0x13643d183b101e6) (w 0x1ce40518001047e 0x25e49684cd01a2 0xcc448184630389 0x411f84d90f46)) (q (w 0x133406887390146 0xac204bc097125a 0xa44142863f1056 0x411f84d9012e) (w 0x34439c892d0146 0x1d1c40e409781e6 0x82c18640cb8676 0xedc1d287b081a3))))) (q (q (q (q (w 0x2e43ef40f38762 0x2e6200822d0702 0x1a6c33a87790dc9 0x42626687a2820f) (w 0x882085c2250001 0x2322047c1cf011e 0x86a087c0070802 0x14e40848423048a)) (q (w 0x18c028852a8213 0xc92028c29706ae 0x100404541139046 0x42605181088117) (w 0x1fc208ac48f10a1 0x1e0412f4129891e 0x9e1a280270257 0x7e013801f0255))) (q (q (w 0xac1e68393035d 0x6040d68311007e 0x37c04a808f043a 0x9e0078075005a) (w 0x24f2015c29f0345 0x214110402d8926 0x1754232403f80ea 0x1d6049837101fa)) (q (w 0x18da021c0050085 0xae2fa86910056 0x150401583b70f31 0x6040c289268057) (w 0x23e2458858810b 0x226416d83df0f95 0x8ac2518926812b 0x1842095c92d0002)))) (q (q (q (w 0x1394096c3b1058a 0x9d438a855d0df6 0x14b4228812b061e 0x24c04b8371001e) (w 0x25c096412b811e 0xc3c13a85d5025b 0x25c1b8800f0a5a 0xba0a1c08f0126)) (q (w 0x45423281430506 0x66c016865b0256 0x24b4000822b124e 0x50c3bd865a805b) (w 0xfc08a84650946 0x71c493802d0372 0x8ac0478005001e 0x1392016c92d0002))) (q (q (w 0x119408a8451081a 0xc3c09682750286 0x25c1b8800f0a5a 0x10c32d808f0126) (w 0xd6c09788b6805f 0xfe16980df000e 0x98c28b83610861 0x239425c81a5007e)) (q (w 0x4a4178845108e6 0x5f404b822b022a 0x10c32d81f5005a 0x4049800f0a5a) (w 0xfe017808f125a 0xc61748031062d 0x3c29682c500e9 0x23c01f80430cb6)))))) (q (q (q (q (q (w 0xec42ea4075812e 0x196c131807504c6 0x1194007852d0086 0x24c04b8371007e) (w 0x3f40f14075811e 0x14b40fa834f0862 0xc7c04a41158126 0xb1408a8031003e)) (q (w 0x10c32d8403001e 0x114c0be846d0482 0x25c1b8803f08ca 0xbc03a808f0126) (w 0xc6496802d030a 0x25625f83d9116d 0xb241b3841f07c9 0x5544658095098e))) (q (q (w 0xc240d28027029e 0xc7c1e184310f62 0x10c32d8403003e 0x25c1b8846508a6) (w 0xbc03a808f0126 0xec4000802d030a 0xfc120892d0062 0xd3c0f18430803f)) (q (w 0x114c01883b1003e 0x196c0fa803f08ca 0x14b41b880930086 0x7e0478097001e) (w 0xac2013c1f503c5 0x181c405402d916e 0x7841168000805f 0xb2018c92d003e)))) (q (q (q (w 0x48c000822b0592 0x25c00783e107ce 0x1ec201fc3230806 0x56432d86610056) (w 0x1fc02d806f00fa 0x123c17386f10082 0xfd42dc8431006e 0x3c000852d06e2)) (q (w 0xc8c2018097003e 0xc4496803f07da 0xc60c380848057 0x1eac1a1402b8056) (w 0x10c401b848f05ce 0xdc4201803f0b72 0x95407f8257012e 0x4116801f0056))) (q (q (w 0x8ac04281e1125a 0x7c4968001045a 0x111c0dd8578803f 0x18409288828057) (w 0x49c0b8403f90ee 0xfc19580ed01ce 0xfe210840106fa 0xd2201cc03909dd)) (q (w 0xe82020c1710102 0x1ffa021c2e1076e 0xfac1f2831907da 0x166c3f183e080df) (w 0x4e42d185250632 0x21b2037c06f0222 0x8f42be4075891a 0x67c0d0803680fb))))) (q (q (q (q (w 0x5e406a878680ff 0x14b2042c00f038e 0x8ac058408f801e 0x4da04ac901004a) (w 0x220449640b1823a 0x17d403186b681ab 0x3b62c1833c81cf 0x3fe17083570f69)) (q (w 0x24b208ac4270485 0x13fc37f410f821e 0x4a648586e0823b 0xa5a068c28301a1) (w 0x179a095c3570e62 0x19fc0af806502a6 0x4be115892c825b 0x24b20a1c4c11259))) (q (q (w 0x12e44964147897e 0x52e25e892c8293 0x24b20aac4b71259 0xe0c4964159899a) (w 0x58e25d892c82bb 0x24b20b9c22d1259 0x1b2c49641778fea 0x606198892c82f7)) (q (w 0x24b20c1c82b1259 0x212449641859106 0x62643d892c830f 0x24b20cac91b1259) (w 0x14e4496419790ee 0x67e40b892c8337 0x24b2098c1311259 0x12bc11341a3882a)))) (q (q (q (w 0x8625780208353 0x24b2057c0af1259 0x3dc49641ab83ee 0x6be3a7892c81ef) (w 0x24b20d8c4af1259 0x28c496406180c2 0x1c6038892c8147 0x24b2079c0f31259)) (q (w 0xe449640b98172 0x426084892c8073 0x24b20d9c79f1259 0x241c496403f807e) (w 0x22e045892c836f 0x24b204ac0951259 0x5fc0ce41bb84fa 0x6f61aa879c833b))) (q (q (w 0x1eea0e0c2d105ad 0x51a0e2c9730772 0x3f43fe41c986e6 0x13920e7c3710862) (w 0x2a40cb41d188a2 0x2a60c280d5015e 0x175a006c8f10019 0x1fda0c2c125024e)) (q (w 0x1d5c00041d387da 0x5560aa821e83ab 0x220ebc0310b71 0xc40c040098062) (w 0x76601883c48303 0x22b20eec0310e85 0xc40cb41e18062 0x78e018836a832f)))))))) (q (q (q (q (q (q (q (w 0x5b20f3c03105f1 0xc41b1416d8062 0x7f601883e283ef 0x1c2030c03100c1) (w 0xc404a40718062 0x2a601880a8812b 0x4ea006c0310019 0x158c29782b9010e)) (q (w 0x21e0f184a88063 0x77e1d5838f03bd 0x68e0d18951125d 0x42e28a810b049d) (w 0xbcc0b7804d03b9 0x65c3d283af015a 0x1362008001037e 0x1b7c30d83b70f79))) (q (q (w 0x166c427837083c7 0x22740f142058af6 0x45c00b873c83c7 0x17842ee83b705c2) (w 0x18c07385ef0bce 0x1a4a073c08303c6 0x33c0ff8669001e 0xedc22987c70b42)) (q (w 0x228c2f586b70d66 0x1ec410280e70d5e 0x100c1ae84050802 0xedc00b80fe81cf) (w 0x189c31b86230bbe 0x1ec4073862f00ae 0x100c1ae84050802 0x18c01a40578106)))) (q (q (q (w 0x1160d4804503c6 0x39e31987bf0be5 0x3fe3ac8341011d 0xb7c42382dd0636) (w 0x1d94073803500c6 0x104c2d2859f0a5e 0xd7402281a90042 0x27404740218f62)) (q (w 0x3242b185030cd2 0x169402f805d019e 0xedc3cd87bd0f8e 0x228c2f586b70d66) (w 0x81401086ab0c86 0x101420087b10352 0x100c1ae84310066 0x3fc0f840218106))) (q (q (w 0x1d9416f884705ba 0x167c03182050a5e 0x69446e80930b4a 0x15c01983b70826) (w 0x10c41ae80211242 0x100c20087b1080a 0x98c0e8402186e2 0xb740f880950eb2)) (q (w 0x14bc42381e3067a 0x1bec2cd857b0b4a 0xd61db84130b3a 0x237401a80630349) (w 0x10c40108033080a 0x8620087b106e2 0x10c401083570349 0x8604b84031242))))) (q (q (q (q (w 0xd60a780790281 0xa022c1a1036d 0x20c28740038106 0x17604182ce80af) (w 0x219a02fc0830a0d 0x20c11c40638106 0x23e041809e80f3 0x5a04ec08302c9)) (q (w 0x20c05840178106 0x27e149819a8107 0x1d5a058c4010365 0x5fc05540c9801e) (w 0x39e1dc84168157 0x3fe00f800b03a9 0xf920a0c1a10061 0x2e40874165837e))) (q (q (w 0x1cc03a40b981ca 0x1d626381c880e7 0x1cb41cf88fb081d 0x3962ad85610b16) (w 0x2641d080150105 0x147c28c859101f6 0x5606188030aa6 0x1ba041c405034d)) (q (w 0x1cfc271409986aa 0x43e1db87ba8187 0x1e4a03ec07d1109 0x6d40b6417f869e) (w 0x20220cdc1e903d6 0x7520d3c0c9024a 0x6e422641a98306 0x34c06441ad835a)))) (q (q (q (w 0x42064c1510002 0x90405441b38f1a 0x7520dbc00f036b 0x6dc007804d01ae) (w 0xedc04f86e4836f 0x3c01981a8813f 0x51400841b987da 0xa940ab81b90552)) (q (w 0xa9415480108373 0x7263a486b08023 0x8446086d900a2 0x4414780590be2) (w 0x6dc35e80cf0372 0x324318800f0cea 0x442581d48023 0x16341f6839f06e6))) (q (q (w 0x6e430e87c10a52 0x6dc35e80cf0d16 0x324318800f0cea 0x1b92008c0110066) (w 0x441d883b70212 0x460db86bd07da 0x83444a81cb0365 0x1ac409585f102b6)) (q (w 0x1af406784ff0806 0x18c40078675036e 0x722028c0110192 0x230436c405985c2) (w 0x211c02d805100b2 0x162c2d2852f0742 0x33c008840f0b36 0x324318800f0cea)))))) (q (q (q (q (q (w 0x2028c1b70d7a 0x17f40c9818f02ce 0xc7416580510cb6 0x17c00185750b0e) (w 0xe8401d801b0142 0x162c42387e7073e 0x16942cd852f0aaa 0x1af4067864f081e)) (q (w 0x18c40078675036e 0xe00881b10192 0xec40db809f0d79 0xaac30e40038006) (w 0x90405781888023 0x1af40268197037e 0x3c33a80bd018e 0x170200dc0030c1a))) (q (q (w 0x2cc182832900ba 0x103c3ba84e5016a 0x172407c80fb0826 0x154c2a7851f0e5a) (w 0x40d88225049e 0x6c028c3bf04de 0x183404b86e50022 0x1b3c00786750006)) (q (w 0x100404b86108007 0x6bc23081d68023 0x7bc32d401b8212 0x17600b87b480b3) (w 0xa6a02fc4010f61 0x3c27f8095116a 0x5fc0e2409f825e 0x13fc04f865b12e6)))) (q (q (q (w 0x50432d409f8022 0x24c19d809d0b4a 0x9d400884ff013e 0x27606280010092) (w 0x51c02184c70185 0xdcc04e824108ca 0x237449080c50032 0x1014201801104ea)) (q (w 0x6c41b8805f0a5a 0x167200cc431001e 0x89439b405f8216 0x640f8409d8002) (w 0x4f4258809c813f 0x100400c8405013e 0x13dc31e8014813b 0x1240288003044a))) (q (q (w 0x9bc29688dd0002 0x4404f8371013a 0x1004202813d0f62 0x25c18784310032) (w 0xc40c582508023 0x1e3415481e0802b 0x84106889502b6 0x7f4227401989fe)) (q (w 0x2620084ff0012 0x2212018c0d10021 0x155400a409d8336 0x2ac011401589fe) (w 0x21a011c4010416 0x15f2043c4ff041e 0x2160bc808502e6 0x1cc0fb8047023a))))) (q (q (q (q (w 0x13fc0d08095041e 0x474090808480e7 0xccc101804706de 0x13fc0d0807300aa) (w 0x12040bd808680ab 0x83c0f080110066 0x1ce008803309fe 0xcea004c3330011)) (q (w 0x7c4067826b00be 0xdc4490809301fa 0xcc02a807311ba 0x8420087b10806) (w 0x404202852d0022 0x28c1fb81d880ab 0x2402a80110036 0x4fa00dc4030202))) (q (q (w 0x13fc0be81990412 0x10c202ac0110066 0x4401080550036 0x22010c2ad0037) (w 0x6c0108403055e 0x101401e81d48013 0xfec27e40218806 0x6b448c82d10832)) (q (w 0x244c0b080250292 0x13fc14184a30062 0xcc0be84010806 0xb440aa40258022) (w 0x48c027891907d2 0x841a481eb000a 0x6c02a802507f6 0x100c2008023014a)))) (q (q (q (w 0x6640be813f035a 0x2427f80110066 0xa54231892e8037 0x2600880090036) (w 0x24c0188471124d 0xb840cf87b506aa 0xdc44908465076e 0x9043d880110066)) (q (w 0x73a00dc4010806 0xd5422980cb00ea 0x249c1db84710126 0x6ec1b8892108ca) (w 0xcc00d80bd123a 0x9043d884030022 0x6e21880090802 0x33c00a85930085))) (q (q (w 0x248423281f104d6 0x44019852d06e2 0x2420087b10806 0x10c420288dd0036) (w 0x43c14b4009812e 0x64019401586ae 0x200cc0090022 0x7940988145022a)) (q (w 0xcc15182a702ae 0x64004800f0022 0x68403e809c8013 0x6600485c68023) (w 0x1402008c4910021 0x42c2ae401b8012 0x8e135802192c6 0x96348836d0d05))))))) (q (q (q (q (q (q (w 0xc6361804f0691 0xd22019c4910cb5 0x12440d086c3032a 0x1bc02d815f0cb6) (w 0x2433f8133037e 0x68401883ea807b 0x16c08883730922 0x4ec3e383510cb6)) (q (w 0xc60048355099e 0x16c448814b00dd 0x2424881a10022 0x196c0fa850c8087) (w 0x14bc01880bd0086 0x63442780010b4a 0x1a341aa803d0f62 0xdc433f86830032))) (q (q (w 0xf600488c08063 0x38c0b7817101a9 0x240df83fb0306 0x248403380928087) (w 0x64018803d0cb6 0x13e01e865a8063 0x1ec2011c0cf0045 0x2f40104055832e)) (q (w 0x16e0f8826b009a 0x16c3d8802303e1 0x14b442b803106e2 0xc600489428047) (w 0x16e004807f04bd 0x17e00480f1006d 0x4440cb8683036a 0xfb42cd836c80cf)))) (q (q (q (w 0x58c40e802d0b16 0x43b4819f06e6 0x19fc34481110482 0x19c3d883b7003e) (w 0x1ce0048037000a 0xc6440e8547067d 0xfec02583e706e6 0xb8408883b700e6)) (q (w 0x19c3d8801f0cfe 0x24018865b0d12 0x1ce01186910d06 0xd5410081350f69) (w 0x1a343418075876e 0x7c33f82e100e6 0x1a4403387b10d12 0x3944b140738046))) (q (q (w 0x1a0c00480cf076e 0x1cc33187b10d22 0x444011869100ce 0x1ce02f819680cf) (w 0xadc2a0813501c9 0x44a03ec0090222 0x43b483fb02c6 0x44401b80050c3a)) (q (w 0x2400f811709ee 0x1d203fc3710862 0x186c451861f05c2 0x4d41a840758266) (w 0x642042c86f06aa 0xad4498843304e6 0x5a42b1857f0b5a 0x169c29e85930b1e))))) (q (q (q (q (w 0x3340318057103a 0x46c04286530db6 0x37c30140638232 0x16e131827500b6) (w 0x5d432d81fb00f9 0x201c138827300b6 0x1aac321845300ae 0xc6403186b30d5e)) (q (w 0xfec02583e706e6 0x3cc00987b100ea 0x45c088803700e6 0x2412581190236) (w 0xa7c27b83710862 0x6c4011807f003e 0x33c02a401380ce 0x4343098737017a))) (q (q (w 0x1541fd81a880ab 0x19c08b829d0026 0x145a009c0090222 0x1a0a02ac36103fe) (w 0xb740f3405780be 0x1e941d781d700b7 0xc432d806b00ae 0x18e00481bf0d22)) (q (w 0x1a0a033c0090131 0x77416e8319037a 0x2c43d283af0762 0x6fc031868d00ae) (w 0x2400f867f0d22 0x39c25185fe80af 0x7c33f8689006e 0x12043c586830012)))) (q (q (q (w 0x10b40f68451095a 0x67c23d84790182 0xb1c1a782410d16 0x14a429585ab0afe) (w 0x196c03581390b6a 0x1ec417086910062 0x1a2400f867f00ae 0x126423b81bc80c7)) (q (w 0x1a0c004803701e6 0x18c34684530d16 0x19fc02b87b105c2 0x15e00f86910d12) (w 0x1e941d783ed00b5 0xdc079805f081e 0x24842188009037e 0x4e4292859b06e2))) (q (q (w 0x1ac490405b803e 0x196c00f805b00bf 0xdb4218405b8062 0xc641b983e107da) (w 0x248407e8931103a 0x15fc2cd837108ca 0x14a429585250b1a 0x196c00f80230272)) (q (w 0x17c00487b10062 0x7c018865b00b6 0x1ff202dc0230026 0x2401480f306aa) (w 0x9040c384c70862 0x7c490809306e2 0x10c41aa801680bf 0x1ec407e82e10e7a)))))) (q (q (q (q (q (w 0x2484094864f00be 0x16c1b884650126 0x4c011805709ee 0x1ec200bc1b1003e) (w 0x2a4112826b0a96 0x9041b8800103e2 0x4e0118013002e 0xdcc3d883b71039)) (q (w 0x241fd804b02ca 0x4e009852c802f 0x196a011c0e90cfd 0x25c00940318062) (w 0x15e12080f68097 0x6fc0ac818105ed 0x1343d8405b8012 0x10c202fc0bd019e))) (q (q (w 0x18e27b80038006 0x7e410c83d503ad 0x1a341ab81a50086 0x19c03780e101ae) (w 0x2409981bf009a 0x122432f80788087 0x179c1a78023070a 0x54427839f0652)) (q (w 0x10c3d8818d004a 0x42c1de826f0bfe 0x166c03186910d06 0x14a429286fb0b1a) (w 0xf432d85fd00d6 0x25c490805f0362 0x24420800f03e2 0x94411a808e802b)))) (q (q (q (w 0xec0c7806904a6 0x57405683688077 0x4152822f0016 0x4ea005c009001e) (w 0x14bc2aa81370076 0xfb42d280248077 0x2b406783e50076 0x2a411787b102ba)) (q (w 0x9040d88001054a 0x54344800b0cb6 0x25c00780630cc6 0x5646e800b8012) (w 0x5400481a70001 0x1eb41f683b4804b 0x904030803f01ba 0xee00480a9037e))) (q (q (w 0x1a342f382a10f35 0x1a4404d8688807b 0x17201fc5ff0bce 0x18c01f404385c2) (w 0x9400a815302a2 0x4b405b403f8126 0x13dc490803d039a 0x5440a9885706ba)) (q (w 0x94460865b002a 0x25c004803f0006 0x243d640038862 0xfe004887c807b) (w 0x116a02ec0090ce1 0x2401b405f8012 0xa60048028806f 0x1da029c00900a5))))) (q (q (q (q (w 0x240ef40618012 0x26004803480cf 0x14405480c70f61 0x1241b880f5061e) (w 0x904001800f0516 0x9400a814d02a2 0x2c47f88dc802b 0x10c400180150912)) (q (w 0x2e040865a8007 0x196a00ac1a10cb5 0x70c32d402580f6 0x12645f865a806b) (w 0x196a028c8bb0cb5 0x11c32d40698f22 0x1ae44b865a808f 0x196a037c4a10cb5))) (q (q (w 0x245432d40738d86 0x186030865a80eb 0x196a00ec01d0cb5 0x20c32d40779202) (w 0x106020865a80f3 0x196a006c00d0cb5 0x4432d4045808a 0xc03186628023)) (q (w 0x1cb419d4003801e 0x3e22984e50b9e 0x19ec38a81ab0ab9 0x114c001824b0112) (w 0x10a031c18f0d22 0x13cc33f407b876e 0x7d4083407d8d1a 0x74011407f8dc2)))) (q (q (q (w 0x40c2e7872d109e 0x90422980a90f62 0xdc4346867b08ca 0x7600180970496) (w 0x42c07f859d0075 0x92c02680bd03b6 0x72011c0970002 0x2200ec683009e)) (q (w 0xc3c2f38767030a 0x31c03e879b069e 0x1ec40c680bd109e 0x1584011810b0e5a) (w 0x189c38a86890aba 0x4c348808900c6 0x19ec346801d0496 0x5da00ec6830006))) (q (q (w 0x158423e872d03a6 0x7201dc64d0aee 0x3f4403401d812e 0x13dc13581290152) (w 0x92c120852d06e2 0x692031c003003a 0x2f4187879b00f2 0x1584010896d0e5a)) (q (w 0x41128093056a 0x14b413580230f62 0x4940b540218006 0xc3c1a781a50012) (w 0x2f4063884f0f36 0x2484085872d01fe 0x1fc279855d0ac2 0x8c3d880fd0042))))))))) (q (q (q (q (q (w 0x24c27b88dd04d6 0x18c29683710862 0x7412580030026 0xc2964009812e) (w 0x7601880088027 0x4c232818f0175 0x60008225003a 0xdc400080190011)) (q (w 0x260f88001812e 0xc025401d803e 0x36c03c401f91ba 0x8e05f80ec8043) (w 0x1e1c14d81c700a1 0x1a4035812f0092 0x2e401480050016 0x9402040498006))) (q (q (w 0x11403a80110056 0x3bc0248033002a 0x7400f800900b6 0x2c01286ba8057) (w 0xac022800b8022 0x4600f800901de 0xc3c02a80210349 0xdc41aa809108a6)) (q (w 0x98c00e892108ca 0xa4002800700d6 0x13c0048013003e 0xfec1ed8060800b) (w 0x1bc143828500e2 0x25bc038400782b2 0x1c06d82550346 0x67402b82410286)))) (q (q (q (w 0x4400f800302b2 0x162003c0050012 0x5b400680390f2e 0x1dc097814b0292) (w 0x11c0398035122e 0x3ac2278041004a 0xcc00a80450016 0x440048005000e)) (q (w 0x17a002c01f003a 0x3cc0df800f04c6 0xc34c801d0d26 0xa407780030d3e) (w 0xec427980a6800f 0x2c4045805f020a 0x1c01480ef037e 0x74002801f0012))) (q (q (w 0x1d12003c01d00b6 0x23dc33980430076 0x199433186390cd2 0x6c400e80010006) (w 0x600387b1000a 0x36434c807b0d3d 0xc33d86410d26 0xd74013400b803a)) (q (w 0x1abc1db845300ba 0x9a006c6b7014e 0x1a44046868908a6 0x184402e82ee801f) (w 0x114c32b4011876e 0x8c0088043004e 0xd540fa80eb05c2 0x1b7c1db84f28023))))) (q (q (q (q (w 0x341aa800f0022 0x140d880290016 0x400387b1003a 0x132000c097003e) (w 0x400f800901de 0x1e03689548003 0x13ca005c01d1241 0x4c005837101fa)) (q (w 0x24c04b80050002 0x1609380068003 0x15ca000c0010861 0x17400280d3006e) (w 0x8a002c0db029e 0x1e03281f306ae 0x119413a8751002d 0xc3c49083710862))) (q (q (w 0x14c00e80030a5a 0x2e00f8009023e 0x41403381c10079 0x2c40df805f007e) (w 0x7400f800901de 0xfb4263802c801b 0xc3c0018865005e 0x3ac00381a5000a)) (q (w 0x11940cf803705c2 0x14b449083710862 0xc018801b11a6 0x7400f80090002) (w 0x6400687b10016 0x970002 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h55 h59 h61 h93 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2397854 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1210,(R u127 (R u109 Z2420 109) 127),Z3925⟩,⟨Z343,Z1427,(R u126 Z2794 126),(R Z4054 u93 93)⟩,⟨Z598,(R u34 Z1803 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z598⟩,⟨(R u82 Z909 82),Z2106,Z3686,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1232,(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨(R u1 Z424 1),(R (R Z1468 u30 30) u31 31),Z2897,Z4079⟩,⟨(R u109 Z651 109),(R u109 Z1887 109),Z3439,(R u109 Z651 109)⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3762,Z961⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2636,Z3987⟩,⟨Z517,(R (R Z1657 u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4121⟩,⟨Z772,Z2003,Z3536,Z772⟩,⟨Z1038,Z2252,Z3847,Z1038⟩⟩,⟨⟨Z308,(R (R Z1393 u95 95) u123 123),Z2681,Z4030⟩,⟨Z547,Z1763,(R (R Z3093 u59 59) u64 64),(R Z4158 u117 117)⟩,⟨(R Z829 u112 112),Z2031,Z3618,(R Z829 u112 112)⟩,⟨Z1165,(R (R u109 Z2323 109) u125 125),Z3898,Z1165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,(R u127 Z2427 127),Z3933⟩,⟨Z348,Z1432,(R u127 Z2837 127),(R Z4059 u93 93)⟩,⟨Z614,(R u98 Z1827 98),Z3321,Z614⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2137 34),Z3706,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1260,Z2594,Z3966⟩,⟨(R u65 Z446 65),(R u126 (R u94 Z1541 94) 126),(R Z2909 u128 128),(R Z4105 u112 112)⟩,⟨(R Z665 u93 93),(R u34 Z1916 34),Z3463,(R Z665 u93 93)⟩,⟨(R u18 Z971 18),(R Z2217 u123 123),Z3784,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u82 Z1332 82) 94),Z2643,Z3996⟩,⟨Z525,(R u34 (R u1 Z1669 1) 34),Z2981,(R Z4138 u112 112)⟩,⟨(R Z776 u95 95),Z2008,Z3559,(R Z776 u95 95)⟩,⟨(R u82 Z1103 82),Z2265,Z3858,(R u82 Z1103 82)⟩⟩,⟨⟨Z317,Z1400,Z2692,Z4038⟩,⟨Z554,Z1779,(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨(R u18 (R u1 Z840 1) 18),Z2047,Z3633,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1180 u95 95),(R (R u109 Z2327 109) u125 125),Z3903,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1222,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3938⟩,⟨Z402,Z1438,(R u127 Z2850 127),(R Z4063 u93 93)⟩,⟨Z618,(R u98 Z1837 98),Z3327,Z618⟩,⟨Z938,(R u98 Z2157 98),Z3722,Z938⟩⟩,⟨⟨Z176,(R Z1286 u93 93),(R (R Z2619 u55 55) u59 59),(R Z3976 u117 117)⟩,⟨(R u65 Z452 65),(R u94 (R Z1547 u93 93) 94),(R u61 Z2917 61),(R Z4109 u117 117)⟩,⟨Z719,(R u98 Z1948 98),Z3488,Z719⟩,⟨(R u82 Z999 82),Z2223,Z3794,(R u82 Z999 82)⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u59 59),Z2647,(R Z4008 u117 117)⟩,⟨Z532,(R u98 Z1735 98),(R u126 Z2997 126),(R Z4144 u117 117)⟩,⟨Z809,Z2013,Z3575,Z809⟩,⟨(R u82 Z1115 82),(R Z2272 u112 112),Z3864,(R u82 Z1115 82)⟩⟩,⟨⟨Z331,Z1407,Z2697,Z4043⟩,⟨Z558,Z1791,(R (R Z3122 u123 123) u128 128),Z558⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2059 u112 112),Z3641,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1187,Z2344,(R Z3913 u117 117),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1228,(R (R Z2537 u97 97) u117 117),Z3950⟩,⟨(R u1 Z411 1),Z1442,(R (R Z2880 u55 55) u64 64),Z4073⟩,⟨Z630,Z1852,Z3337,Z630⟩,⟨Z950,Z2170,Z3756,Z950⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2626,Z3983⟩,⟨Z497,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2947,(R Z4115 u112 112)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3496,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2230,Z3829,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1389 u95 95) u123 123),Z2670,Z4014⟩,⟨Z543,(R u98 Z1742 98),Z3015,(R Z4153 u117 117)⟩,⟨Z817,Z2021,Z3613,Z817⟩,⟨Z1135,(R u109 Z2307 109),Z3881,Z1135⟩⟩,⟨⟨Z335,Z1423,(R u61 Z2717 61),Z4048⟩,⟨(R Z588 u16 16),(R Z1796 u97 97),(R u126 (R u94 Z3221 94) 126),(R Z588 u16 16)⟩,⟨(R u82 Z902 82),Z2093,Z3670,(R u82 Z902 82)⟩,⟨Z1196,(R u109 Z2364 109),Z3919,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1211,(R u127 (R u109 Z2422 109) 127),Z3928⟩,⟨Z344,Z1428,Z2795,(R (R Z4056 u93 93) u112 112)⟩,⟨Z606,(R u34 Z1811 34),Z3317,Z606⟩,⟨(R u82 Z910 82),(R u109 Z2109 109),Z3688,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1233,(R u98 (R u82 Z2583 82) 98),Z3961⟩,⟨(R u1 Z426 1),(R u94 Z1538 94),Z2901,Z4081⟩,⟨(R u109 Z653 109),(R u109 Z1893 109),Z3445,(R u109 Z653 109)⟩,⟨Z962,(R (R Z2196 u47 47) u59 59),Z3763,Z962⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2639,Z3993⟩,⟨Z518,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z4122⟩,⟨(R Z773 u95 95),Z2005,Z3540,(R Z773 u95 95)⟩,⟨Z1052,Z2253,Z3848,Z1052⟩⟩,⟨⟨Z309,Z1394,Z2682,(R Z4034 u93 93)⟩,⟨Z548,Z1764,(R (R Z3094 u59 59) u64 64),(R Z4159 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,Z3619,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1176 u95 95),(R u109 Z2324 109),Z3900,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1215,(R u127 Z2428 127),Z3934⟩,⟨Z349,Z1433,(R u127 Z2840 127),(R (R Z4060 u93 93) u117 117)⟩,⟨Z615,(R u98 Z1828 98),Z3323,Z615⟩,⟨Z917,(R u98 Z2145 98),Z3716,Z917⟩⟩,⟨⟨Z139,Z1265,Z2604,Z3969⟩,⟨(R u65 Z447 65),(R u126 (R u94 Z1542 94) 126),(R Z2910 u128 128),Z4106⟩,⟨(R u94 Z700 94),(R u98 Z1936 98),Z3464,(R u94 Z700 94)⟩,⟨(R u18 Z985 18),(R Z2219 u123 123),Z3787,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R Z2644 u123 123),Z4004⟩,⟨Z528,(R u34 Z1720 34),(R Z2990 u62 62),(R Z4139 u112 112)⟩,⟨Z804,Z2009,Z3560,Z804⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2269,Z3860,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z320,Z1401,Z2693,Z4039⟩,⟨Z555,Z1780,(R (R Z3119 u123 123) u128 128),Z4165⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,Z3635,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1181 u95 95),(R (R u109 Z2328 109) u125 125),Z3906,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1225,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3944⟩,⟨Z403,Z1439,(R u127 Z2852 127),Z4067⟩,⟨Z619,(R u98 Z1839 98),Z3328,Z619⟩,⟨Z940,(R u98 Z2158 98),Z3724,Z940⟩⟩,⟨⟨Z184,Z1288,(R (R Z2620 u55 55) u59 59),Z3977⟩,⟨Z471,Z1606,(R u61 Z2919 61),Z4110⟩,⟨Z724,(R u98 Z1949 98),Z3489,Z724⟩,⟨(R u82 Z1000 82),Z2224,Z3799,(R u82 Z1000 82)⟩⟩,⟨⟨Z276,(R (R Z1367 u31 31) u59 59),Z2652,Z4009⟩,⟨Z539,(R u98 Z1736 98),(R u126 Z2998 126),Z4145⟩,⟨Z811,Z2016,Z3578,Z811⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2274 u112 112),Z3866,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z332,Z1412,Z2699,Z4044⟩,⟨Z560,Z1792,(R u63 (R u61 Z3135 61) 63),Z560⟩,⟨(R u18 Z887 18),Z2064,Z3642,(R u18 Z887 18)⟩,⟨Z1190,(R (R Z2354 u45 45) u62 62),Z3914,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1229,(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨(R u1 Z414 1),Z1446,(R (R Z2881 u55 55) u64 64),(R Z4074 u117 117)⟩,⟨Z632,Z1868,Z3339,Z632⟩,⟨Z951,Z2179,Z3758,Z951⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1308 18),Z2627,Z3984⟩,⟨(R Z510 u66 66),(R u94 Z1643 94),Z2948,Z4117⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1982 u47 47) u55 55),Z3500,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2233,Z3830,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),Z2678,(R Z4018 u93 93)⟩,⟨Z544,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3071,Z4154⟩,⟨Z820,Z2025,Z3614,Z820⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2309 109),Z3895,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z340,Z1424,(R u61 Z2720 61),(R Z4050 u93 93)⟩,⟨(R Z590 u16 16),(R Z1798 u97 97),(R u126 (R u94 Z3222 94) 126),(R Z590 u16 16)⟩,⟨(R u82 Z903 82),(R u109 Z2096 109),Z3680,(R u82 Z903 82)⟩,⟨Z1197,(R u126 (R u109 Z2365 109) 126),Z3921,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1212,(R u127 (R u109 Z2424 109) 127),Z3929⟩,⟨Z345,Z1429,(R u126 Z2799 126),(R Z4057 u93 93)⟩,⟨Z610,(R u34 Z1815 34),Z3318,Z610⟩,⟨(R u82 Z912 82),(R u34 Z2122 34),Z3697,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u98 (R u82 Z2586 82) 98),Z3964⟩,⟨(R u65 Z440 65),(R u126 (R u94 Z1539 94) 126),(R Z2906 u128 128),(R Z4093 u117 117)⟩,⟨(R u109 Z657 109),(R (R Z1901 u97 97) u117 117),Z3460,(R u109 Z657 109)⟩,⟨Z963,Z2205,Z3764,Z963⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R u82 Z1325 82) 94),(R Z2641 u123 123),Z3994⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),(R (R Z4136 u112 112) u117 117)⟩,⟨(R Z774 u95 95),Z2006,Z3542,(R Z774 u95 95)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2257,Z3849,(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨Z310,Z1395,Z2690,Z4035⟩,⟨Z550,Z1769,(R (R Z3096 u59 59) u64 64),(R Z4160 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2043,Z3620,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1177 u95 95),(R (R u109 Z2325 109) u125 125),Z3901,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1216,Z2446,(R Z3935 u117 117)⟩,⟨Z385,Z1436,(R u127 Z2841 127),(R Z4061 u93 93)⟩,⟨Z616,(R u98 Z1829 98),Z3324,Z616⟩,⟨Z922,(R u98 Z2151 98),Z3719,Z922⟩⟩,⟨⟨Z172,Z1277,(R (R Z2615 u55 55) u59 59),Z3970⟩,⟨(R u65 Z449 65),(R u126 (R u94 Z1545 94) 126),(R Z2911 u128 128),Z4107⟩,⟨(R u94 Z703 94),(R u98 Z1937 98),Z3465,(R u94 Z703 94)⟩,⟨(R u82 Z997 82),(R Z2221 u123 123),Z3789,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),(R Z2645 u123 123),Z4006⟩,⟨Z530,(R u34 Z1723 34),(R u126 Z2992 126),Z4142⟩,⟨Z806,Z2010,Z3561,Z806⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2270 u112 112),Z3861,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z328,Z1403,Z2695,(R Z4041 u112 112)⟩,⟨Z556,Z1789,(R (R Z3120 u123 123) u128 128),Z556⟩,⟨(R u82 (R u65 Z862 65) 82),Z2056,Z3637,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,Z2329,(R Z3909 u112 112),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1226,Z2488,(R Z3945 u93 93)⟩,⟨Z404,Z1440,(R Z2855 u117 117),(R Z4070 u112 112)⟩,⟨Z620,(R u98 Z1840 98),Z3333,Z620⟩,⟨Z941,(R u98 Z2160 98),Z3745,Z941⟩⟩,⟨⟨Z185,(R u18 Z1290 18),Z2621,Z3978⟩,⟨Z472,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R u61 Z2931 61),Z4111⟩,⟨Z735,(R u98 Z1950 98),Z3493,Z735⟩,⟨(R u82 Z1007 82),Z2228,Z3823,(R u82 Z1007 82)⟩⟩,⟨⟨Z282,Z1370,Z2664,Z4012⟩,⟨Z541,(R u98 Z1737 98),(R u126 Z3003 126),Z4148⟩,⟨Z814,Z2019,Z3579,Z814⟩,⟨Z1129,(R Z2275 u112 112),Z3868,Z1129⟩⟩,⟨⟨Z333,Z1413,(R u61 Z2705 61),(R Z4045 u117 117)⟩,⟨Z564,(R Z1794 u97 97),(R u63 (R u61 Z3137 61) 63),Z564⟩,⟨(R u18 (R Z900 u2 2) 18),Z2068,Z3644,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,(R u126 (R u109 Z2361 109) 126),Z3916,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1230,(R u34 (R u18 Z2557 18) 34),(R Z3956 u117 117)⟩,⟨(R u1 Z421 1),(R u61 Z1466 61),(R (R Z2883 u55 55) u64 64),Z4075⟩,⟨(R Z643 u45 45),(R Z1877 u45 45),Z3434,(R Z643 u45 45)⟩,⟨Z952,(R (R Z2191 u47 47) u59 59),Z3760,Z952⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),Z2632,(R Z3985 u93 93)⟩,⟨Z512,(R u94 Z1644 94),Z2958,(R Z4119 u117 117)⟩,⟨Z751,(R (R Z1983 u47 47) u55 55),Z3505,Z751⟩,⟨Z1021,Z2240,Z3831,Z1021⟩⟩,⟨⟨Z302,(R Z1391 u123 123),Z2679,Z4019⟩,⟨Z545,Z1746,Z3091,Z4155⟩,⟨(R Z825 u112 112),Z2026,Z3616,(R Z825 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2315 109),Z3896,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z341,Z1425,Z2753,(R Z4051 u93 93)⟩,⟨Z595,(R u34 Z1800 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z595⟩,⟨(R u82 Z906 82),(R u109 Z2102 109),Z3683,(R u82 Z906 82)⟩,⟨Z1199,(R u126 Z2374 126),Z3923,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1213,(R u127 Z2425 127),(R Z3931 u112 112)⟩,⟨Z346,Z1430,(R Z2802 u117 117),(R Z4058 u93 93)⟩,⟨Z612,(R u98 Z1826 98),Z3319,Z612⟩,⟨(R u82 Z914 82),(R u34 Z2134 34),Z3703,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,(R u98 (R u82 Z2587 82) 98),(R Z3965 u93 93)⟩,⟨(R u65 Z443 65),(R u94 Z1540 94),(R Z2907 u128 128),Z4103⟩,⟨(R u109 Z659 109),(R u34 Z1911 34),Z3462,(R u109 Z659 109)⟩,⟨Z966,Z2211,Z3774,Z966⟩⟩,⟨⟨(R u65 Z232 65),(R u94 (R u82 Z1331 82) 94),(R Z2642 u123 123),Z3995⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),Z2965,(R Z4137 u112 112)⟩,⟨(R Z775 u95 95),Z2007,Z3543,(R Z775 u95 95)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2258,Z3854,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨Z314,Z1398,Z2691,Z4036⟩,⟨Z551,Z1778,Z3111,Z4162⟩,⟨(R u18 (R u1 Z838 1) 18),Z2044,Z3632,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1179 u95 95),(R (R u109 Z2326 109) u125 125),(R Z3902 u93 93),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3936⟩,⟨Z401,Z1437,(R u127 Z2849 127),(R Z4062 u93 93)⟩,⟨Z617,(R u98 Z1836 98),Z3325,Z617⟩,⟨Z935,(R u98 Z2154 98),Z3721,Z935⟩⟩,⟨⟨Z175,(R Z1282 u93 93),(R (R Z2616 u55 55) u59 59),Z3975⟩,⟨(R u65 Z450 65),(R u126 (R u94 Z1546 94) 126),Z2912,Z4108⟩,⟨(R u94 Z716 94),(R u98 Z1943 98),Z3467,(R u94 Z716 94)⟩,⟨(R u82 Z998 82),(R Z2222 u123 123),Z3791,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),(R Z2646 u123 123),(R Z4007 u117 117)⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),Z2994,(R Z4143 u117 117)⟩,⟨Z808,Z2011,Z3572,Z808⟩,⟨(R u82 Z1114 82),(R Z2271 u112 112),Z3863,(R u82 Z1114 82)⟩⟩,⟨⟨Z330,Z1404,Z2696,Z4042⟩,⟨Z557,Z1790,(R Z3121 u123 123),Z557⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2058 u112 112),Z3639,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1184,Z2342,Z3912,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1227,Z2513,Z3949⟩,⟨Z405,Z1441,Z2859,Z4072⟩,⟨Z621,Z1850,Z3335,Z621⟩,⟨Z948,(R u98 Z2161 98),Z3747,Z948⟩⟩,⟨⟨Z186,(R u18 Z1297 18),Z2624,Z3979⟩,⟨Z486,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2946,Z4112⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1958,Z3495,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1008 82),Z2229,Z3826,(R u82 Z1008 82)⟩⟩,⟨⟨Z288,Z1381,Z2665,Z4013⟩,⟨Z542,(R u98 Z1739 98),(R u126 Z3004 126),Z4150⟩,⟨Z815,Z2020,Z3591,Z815⟩,⟨Z1130,(R u109 Z2303 109),Z3875,Z1130⟩⟩,⟨⟨Z334,Z1421,(R u61 Z2708 61),Z4046⟩,⟨Z565,(R Z1795 u97 97),(R u63 (R u61 Z3139 61) 63),Z565⟩,⟨(R u82 Z901 82),(R Z2089 u45 45),Z3663,(R u82 Z901 82)⟩,⟨Z1192,(R u126 (R u109 Z2363 109) 126),Z3918,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1231,(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨(R u1 Z423 1),(R u61 Z1467 61),(R (R Z2884 u55 55) u64 64),Z4077⟩,⟨(R u109 Z648 109),(R u109 Z1880 109),Z3437,(R u109 Z648 109)⟩,⟨Z960,(R (R Z2193 u47 47) u59 59),Z3761,Z960⟩⟩,⟨⟨(R u1 Z211 1),(R u94 (R u82 Z1319 82) 94),Z2633,(R Z3986 u93 93)⟩,⟨Z513,(R u94 Z1646 94),(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨Z755,(R (R Z1984 u47 47) u55 55),Z3506,Z755⟩,⟨Z1037,Z2242,Z3832,Z1037⟩⟩,⟨⟨Z305,(R (R Z1392 u95 95) u123 123),Z2680,(R Z4029 u117 117)⟩,⟨Z546,Z1751,(R (R Z3092 u59 59) u64 64),Z4156⟩,⟨(R Z827 u112 112),Z2029,Z3617,(R Z827 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2320 109),Z3897,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z342,Z1426,(R u126 Z2793 126),(R Z4053 u93 93)⟩,⟨Z596,(R u34 Z1802 34),(R u127 Z3260 127),Z596⟩,⟨(R u82 Z907 82),(R u109 Z2103 109),Z3684,(R u82 Z907 82)⟩,⟨Z1202,(R u126 Z2375 126),(R Z3924 u93 93),Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
