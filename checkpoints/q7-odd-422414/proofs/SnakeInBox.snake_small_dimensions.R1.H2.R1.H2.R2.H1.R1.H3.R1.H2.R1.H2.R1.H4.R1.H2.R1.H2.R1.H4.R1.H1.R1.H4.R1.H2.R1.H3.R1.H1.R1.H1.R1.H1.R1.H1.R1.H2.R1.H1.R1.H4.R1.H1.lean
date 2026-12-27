import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2456429 : Store4 := (node (node (node (node (node (lf 155655) (lf 1089973376486105234) (lf 52232775721043) (lf 8657969249)) (node (lf 82208726765350394861289480) (lf 33539064487979) (lf 14832853195) (lf 3342667)) (node (lf 101715094462601) (lf 15638077641) (lf 127558852821190) (lf 3424633)) (node (lf 127005875314855) (lf 62128917192777) (lf 1990771) (lf 1884262))) (node (node (lf 13355901063) (lf 12685058197) (lf 972895731106496662) (lf 3211535)) (node (lf 14161207443) (lf 4094074909) (lf 123709890977949) (lf 3359067)) (node (lf 120407060603027) (lf 129206509478091) (lf 132506789404873) (lf 3408255)) (node (lf 58827831877675) (lf 132506252353737) (lf 2007157) (lf 131953878499386))) (node (node (lf 13624270987) (lf 100617327796375) (lf 66526963769369) (lf 3424553)) (node (lf 47830433718291) (lf 12617973920) (lf 1843297) (lf 3309923)) (node (lf 121508719730837) (lf 100344827939109294114947084) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 90673421238059478307651596) (lf 12470512451469814947858) (lf 13872528070710125199416) (lf 136353804124246))) (node (node (lf 43431850270727) (lf 136901614297269) (lf 136904298930329) (lf 3359035)) (node (lf 1253401) (lf 127008023060679) (lf 194620672491619) (lf 3375473)) (node (lf 15100813465) (lf 12322848423038629232654) (lf 132507057873069) (lf 102265050841116)) (node (lf 1369121227708629008) (lf 5973385299) (lf 133056612221114) (lf 131957099724906)))) (node (node (node (lf 1204363) (lf 7852171315) (lf 52232641470487) (lf 3260675)) (node (lf 114909770817679) (lf 11584834534455803985946) (lf 53332555817037) (lf 3440975)) (node (lf 7969714099905612644488) (lf 15638012041) (lf 127008761233574) (lf 3539321)) (node (lf 1035927981128999046) (lf 123709085573325) (lf 1666395641519816754) (lf 2031736))) (node (node (lf 40133852274697) (lf 31339772796967) (lf 66526426882133) (lf 3490073)) (node (lf 7748434236364146507923) (lf 12685107373) (lf 123709890863261) (lf 3490139)) (node (lf 837755303000948874) (lf 120410416439435) (lf 136905372803273) (lf 3539327)) (node (lf 11611234443) (lf 8265082710607389065360) (lf 8121131093) (lf 119860592590926))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 119311441764505) (lf 3326251)) (node (lf 47832446984199) (lf 1679561) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 1318945) (lf 14832771277) (lf 15772442827) (lf 102264782405656)) (node (lf 12684992653) (lf 118211795902611) (lf 136905641238713) (lf 131956025983066))) (node (node (lf 9731956871) (lf 136901614297257) (lf 1794139) (lf 3522875)) (node (lf 48930482233367) (lf 963883583378350214) (lf 16242229475) (lf 3482023)) (node (lf 1417385) (lf 113813078204559) (lf 131957302050988) (lf 123155772080156)) (node (lf 63225878454323) (lf 7852499029) (lf 1711438234930479164) (lf 136355548954736)))) (node (node (node (lf 4764852231) (lf 93091568025198314593337364) (lf 12617996333166656798742) (lf 3416479)) (node (lf 1204243) (lf 12685107371) (lf 6241869853) (lf 3277139)) (node (lf 1269787) (lf 58829979623499) (lf 62129454243881) (lf 3391869)) (node (lf 3825606697) (lf 132505178595529) (lf 16443662547) (lf 128655075131446))) (node (node (lf 1812045835) (lf 30239992635415) (lf 53332287348761) (lf 3490077)) (node (lf 46731190542357) (lf 12685058205) (lf 995415378645057692) (lf 3375457)) (node (lf 1286173) (lf 1053962173263995018) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 15771984011) (lf 63227757764691) (lf 134706483601589) (lf 131955220676686))) (node (node (lf 42333143965709) (lf 31339772813337) (lf 136903762043081) (lf 3162419)) (node (lf 118209782161559) (lf 1630279) (lf 123709890896033) (lf 3342697)) (node (lf 53328528744465) (lf 14832738445) (lf 1941613) (lf 123155503644696)) (node (lf 11409866894) (lf 120410953375891) (lf 136905573990584) (lf 128657893703776))) (node (node (lf 13892706439) (lf 136901614280857) (lf 50033349713947) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 7047028807) (lf 57731273482279) (lf 3391859)) (node (lf 1368103) (lf 113813011087502) (lf 13577380161132188991536) (lf 133051376877596)) (node (lf 100617462112403) (lf 14295916693) (lf 1056831) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 16443154611) (lf 119311441649815) (lf 3547567)) (node (lf 10134659219) (lf 1548349) (lf 6241820701) (lf 3424599)) (node (lf 50031738707987) (lf 58829979607051) (lf 66528037642281) (lf 3506557)) (node (lf 15637749927) (lf 132505178595473) (lf 16309313747) (lf 119859250413626))) (node (node (lf 5033517067) (lf 11437260579116744491030) (lf 53332287332377) (lf 3227941)) (node (lf 117108525670547) (lf 174826577150006) (lf 6376087639) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 59930565173323) (lf 123154966773776)) (node (lf 4094009387) (lf 50033618214931) (lf 136355885252788) (lf 126458199326806))) (node (node (lf 774704907479523466) (lf 66524279136281) (lf 123709622493337) (lf 3408183)) (node (lf 963853893275631750) (lf 56630151012359) (lf 123709823778976) (lf 3457387)) (node (lf 123705863938193) (lf 52232104534087) (lf 7584194637) (lf 133051108442136)) (node (lf 1360014) (lf 1089988771796639890) (lf 1990843) (lf 128658296356966))) (node (node (lf 44531361898509) (lf 136901614182553) (lf 12765570287405265141786) (lf 3293509)) (node (lf 101715094462613) (lf 14564270279) (lf 1612345848116068390) (lf 3539315)) (node (lf 1324114368224616454) (lf 62128917192783) (lf 132506990739664) (lf 1687630)) (node (lf 133603213631667) (lf 14832803989) (lf 1056881) (lf 133603213631667))))) (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 52232775721031) (lf 3162371)) (node (lf 82209907356971112272592904) (lf 34638576115755) (lf 14698569931) (lf 3457357)) (node (lf 119309428007063) (lf 14027399305) (lf 127558852821158) (lf 3449251)) (node (lf 12282290311) (lf 53331750363153) (lf 64329148555347) (lf 1917034))) (node (node (lf 13356032135) (lf 16443220149) (lf 118761685827734) (lf 3490065)) (node (lf 12013756563) (lf 4094009373) (lf 121510733455517) (lf 3391835)) (node (lf 102814874558603) (lf 113813212455051) (lf 132506789404841) (lf 3441023)) (node (lf 58827831861259) (lf 123709085524113) (lf 8121131123) (lf 133053390143546))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 66526426767385) (lf 3457321)) (node (lf 30238247673863) (lf 1540256) (lf 106390194929471084095537232) (lf 3342691)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 12684992683) (lf 12470512453668838203410) (lf 13872528070710125068344) (lf 123159932829786))) (node (node (lf 1216014781350232070) (lf 12416639145) (lf 136903761928345) (lf 3391803)) (node (lf 13745439023113) (lf 127008023109831) (lf 194621209362531) (lf 3408241)) (node (lf 15100813457) (lf 114912858300615) (lf 130307900154029) (lf 113260167282716)) (node (lf 1466419) (lf 6241820755) (lf 7852630109) (lf 133056611369066)))) (node (node (node (lf 9799024774) (lf 4094107701) (lf 12617996333166656897094) (lf 3293443)) (node (lf 936828446616682632) (lf 11584834533905444192282) (lf 6510321755) (lf 3457359)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 1908841) (lf 3187075)) (node (lf 3288670247) (lf 132505178595533) (lf 1666395641519685682) (lf 113261912113206))) (node (node (lf 92919001391241) (lf 34638441930791) (lf 48934106603545) (lf 3522841)) (node (lf 1220629) (lf 12685107357) (lf 1008927827197329612) (lf 3539291)) (node (lf 981870491076804746) (lf 129206509461643) (lf 136905372803241) (lf 83572547584016)) (node (lf 15772000427) (lf 8855378520966094717072) (lf 8121131061) (lf 123159127523406))) (node (node (lf 1155085) (lf 101167352037526) (lf 123709622509769) (lf 3522861)) (node (lf 100615582834835) (lf 1745097) (lf 106390194929469984315408416) (lf 3457383)) (node (lf 18143888220177) (lf 15906513101) (lf 15772442795) (lf 113259898847256)) (node (lf 15906349229) (lf 120410819158163) (lf 136904835801273) (lf 133055537627226))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 52233044189267) (lf 3244349)) (node (lf 48929945329673) (lf 1035941177416278150) (lf 16242262243) (lf 3506545)) (node (lf 1482921) (lf 114363102478534) (lf 130307833036972) (lf 126454307012636)) (node (lf 63225878470707) (lf 14564368595) (lf 1711438234930348092) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 12416622771) (lf 12617996332616565440534) (lf 3449251)) (node (lf 1812127763) (lf 12685107355) (lf 6510321749) (lf 3342675)) (node (lf 50029725442067) (lf 58829979639883) (lf 66527500755017) (lf 3416479)) (node (lf 7046832169) (lf 114912858284177) (lf 16443662515) (lf 136351656640566))) (node (node (lf 5033287691) (lf 11437260579666835947558) (lf 66526426882121) (lf 3522845)) (node (lf 46732801187861) (lf 12684992669) (lf 6510338139) (lf 3408225)) (node (lf 33537319477275) (lf 1679437) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 1053944578930204810) (lf 63228026200147) (lf 136905641074869) (lf 133054732320846))) (node (node (lf 95118293049483) (lf 66524279136309) (lf 119311441666201) (lf 3309875)) (node (lf 118209782145171) (lf 56630151028807) (lf 123709622460577) (lf 3359083)) (node (lf 10805813401) (lf 15906480269) (lf 7584194667) (lf 126454038577176)) (node (lf 1392806) (lf 133605092909203) (lf 136904768684216) (lf 131956428636256))) (node (node (lf 927820697673220230) (lf 12416524441) (lf 12765570287955625001034) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 5973352521) (lf 57731273252903) (lf 3424627)) (node (lf 30239321546759) (lf 1712209) (lf 13577380161132188794928) (lf 136349911810076)) (node (lf 133602945179827) (lf 14832836821) (lf 778303) (lf 133602945179827)))) (node (node (node (lf 11208351879) (lf 12685090997) (lf 118211661586583) (lf 3383707)) (node (lf 12013707411) (lf 4094124085) (lf 6241755165) (lf 3473751)) (node (lf 10404224881745549475850) (lf 12175256455500821782538) (lf 62129453998121) (lf 3539325)) (node (lf 15637881001) (lf 132506252353741) (lf 16309313715) (lf 123157785346106))) (node (node (lf 11476770955) (lf 101717107957927) (lf 66526426865689) (lf 3309861)) (node (lf 117110136348821) (lf 12685090977) (lf 6376087631) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 7315529805) (lf 59930564976683) (lf 126453501706256)) (node (lf 3020251149) (lf 63227757748243) (lf 2039929) (lf 128657222615126))) (node (node (lf 918820095555379338) (lf 66524279119897) (lf 136903762026649) (lf 3424567)) (node (lf 963870386017198226) (lf 56630687883271) (lf 123709555343520) (lf 3539307)) (node (lf 15100813469) (lf 12322848423588720623686) (lf 7584194605) (lf 136349643374616)) (node (lf 11409866894) (lf 1089990970819895442) (lf 1925339) (lf 131956831289446))) (node (node (lf 26939175837705) (lf 9150418326558640242840) (lf 121510733439179) (lf 3342661)) (node (lf 88520954929289) (lf 15638012103) (lf 1612345298024710182) (lf 3252619)) (node (lf 12282306727) (lf 53331750412305) (lf 16175169768) (lf 1753174)) (node (lf 133602945163411) (lf 16443416725) (lf 1056865) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 52232775720983) (lf 3187075)) (node (lf 88520417992845) (lf 11584834534455804051498) (lf 990912328639266970) (lf 3359055)) (node (lf 101715631349897) (lf 15638143177) (lf 1044962122311188646) (lf 3473785)) (node (lf 15503646887) (lf 62127843385361) (lf 64329148424243) (lf 1966192))) (node (node (lf 13745036271623) (lf 1499191) (lf 118211594469526) (lf 3522833)) (node (lf 14161240211) (lf 11658617006051033448476) (lf 121510733389981) (lf 3440987)) (node (lf 120407060603019) (lf 120410282221707) (lf 136904835915977) (lf 3473791)) (node (lf 1342104577746755594) (lf 132506252353681) (lf 7852679253) (lf 136351925076026))) (node (node (lf 13624369291) (lf 101167352135846) (lf 123709622509781) (lf 3162411)) (node (lf 47830433718279) (lf 1507488) (lf 106390194929471084095537184) (lf 3359079)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 15906726059) (lf 1245208)) (node (lf 11611234445) (lf 120410953392339) (lf 13872528070709319761976) (lf 126458467762266))) (node (node (lf 9731956875) (lf 12416639129) (lf 8265118743802991411352) (lf 3473723)) (node (lf 31337759301653) (lf 118211393151111) (lf 194621209395299) (lf 3441009)) (node (lf 1008894837687255184) (lf 114912858300559) (lf 132507057627309) (lf 117658213859356)) (node (lf 32439284441139) (lf 5704933397) (lf 7852630077) (lf 136355146301546)))) (node (node (node (lf 1543626759) (lf 7852204085) (lf 12617996333166656897046) (lf 3326211)) (node (lf 936836693155233932) (lf 103916399648939) (lf 53332555816989) (lf 3490127)) (node (lf 7969822190145161576584) (lf 1663051) (lf 66528037642343) (lf 3219847)) (node (lf 3825541159) (lf 114912858316945) (lf 1666395090623021106) (lf 117659958689846))) (node (node (lf 900812294115631238) (lf 34638441930775) (lf 53332287348809) (lf 3244315)) (node (lf 15944596496403) (lf 103916399665309) (lf 1008927827197329564) (lf 3318163)) (node (lf 981886983818403986) (lf 1053962173398221003) (lf 132506789159081) (lf 85771570872336)) (node (lf 12550758539) (lf 1728595) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 15944059559947) (lf 100617260679318) (lf 136904298930391) (lf 3211569)) (node (lf 118207768879251) (lf 1745101) (lf 123709890961617) (lf 3506535)) (node (lf 53328528777241) (lf 14027432077) (lf 15772246187) (lf 117657945423896)) (node (lf 1062952877763674252) (lf 133604958691475) (lf 136905574121688) (lf 136354072559706))) (node (node (lf 13892722831) (lf 12416622745) (lf 51133398278171) (lf 3244351)) (node (lf 48932092846101) (lf 1035945575462789254) (lf 1892455) (lf 3539313)) (node (lf 1482925) (lf 114363102478478) (lf 1974385) (lf 128653330300956)) (node (lf 11289668611578937106450) (lf 14832804051) (lf 1711438234393477180) (lf 11289668611578937106450)))) (node (node (node (lf 79187223900077411688054791) (lf 12685058227) (lf 119311441748167) (lf 3482023)) (node (lf 5570224147) (lf 12550758555) (lf 6510321741) (lf 3359063)) (node (lf 50029725442059) (lf 50033081278475) (lf 66527500754985) (lf 3441021)) (node (lf 89464347826477860678582280) (lf 132506252353743) (lf 134706483716307) (lf 113262180548666))) (node (node (lf 2885902347) (lf 11437260579666835947542) (lf 48934106505241) (lf 3178789)) (node (lf 86321931657363) (lf 851282596235411612) (lf 6510338135) (lf 3440993)) (node (lf 15944730714125) (lf 5436448843) (lf 1117024664621220008) (lf 117657408552976)) (node (lf 1417261) (lf 63227623530515) (lf 136355885498548) (lf 136353267253326))) (node (node (lf 112711552835723) (lf 31339772715033) (lf 136903762043033) (lf 3522869)) (node (lf 118209782145159) (lf 56630687899719) (lf 123709823844560) (lf 3391851)) (node (lf 123705863938201) (lf 8707854109071898132620) (lf 7315742797) (lf 128653061865496)) (node (lf 11409866894) (lf 1089990970954121427) (lf 1990891) (lf 133055940280416))) (node (node (lf 1187857) (lf 16711622825) (lf 12765570287955625000986) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 7047159881) (lf 1612345848116297798) (lf 3473779)) (node (lf 56628540153895) (lf 53331750412365) (lf 13577380161131920359472) (lf 1490998)) (node (lf 102816485367955) (lf 16443449557) (lf 210015311609918) (lf 102816485367955)))) (node (node (node (lf 13355835527) (lf 12416622741) (lf 118761685926086) (lf 3408135)) (node (lf 10403111059) (lf 4094124077) (lf 123709890978005) (lf 3490135)) (node (lf 10404369013426299748362) (lf 12175328513094859710474) (lf 13282196222757367775272) (lf 3359103)) (node (lf 1044936279962468488) (lf 123709085556881) (lf 16309182643) (lf 126456320278586))) (node (node (lf 10403045515) (lf 101717107957911) (lf 66526963769417) (lf 3326245)) (node (lf 954862087519248530) (lf 12617973920) (lf 6376054863) (lf 3539297)) (node (lf 85837127663781805736230924) (lf 5436448781) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 4094042157) (lf 63228026183699) (lf 66528306077785) (lf 131955757547606))) (node (node (lf 918828891648401546) (lf 66524279021593) (lf 136904298930377) (lf 3473719)) (node (lf 963870386017198214) (lf 118211393167559) (lf 1859683) (lf 3309933)) (node (lf 10805780625) (lf 12322848423588720623630) (lf 13429734148749316948012) (lf 1277980)) (node (lf 62125695672337) (lf 1089990970954113170) (lf 1925307) (lf 133056342933606))) (node (node (lf 44531361882121) (lf 1531963) (lf 14832853203) (lf 3162443)) (node (lf 101715631349911) (lf 13490512009) (lf 128108608643239) (lf 3375481)) (node (lf 15503532199) (lf 62127843434513) (lf 16175169744) (lf 1785946)) (node (lf 837769598330101906) (lf 9003002018649834406036) (lf 8658034801) (lf 837769598330101906))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 52232641470535) (lf 3195139)) (node (lf 114908697059465) (lf 11584834534455804051482) (lf 1810525) (lf 3408207)) (node (lf 119309428072601) (lf 14564270217) (lf 127558852591782) (lf 3506553)) (node (lf 15503515783) (lf 62128917192721) (lf 1666395641519816786) (lf 1982578))) (node (node (lf 22541666230281) (lf 34638441930803) (lf 1777753) (lf 3375385)) (node (lf 14161436819) (lf 12685107381) (lf 123709890928797) (lf 3473755)) (node (lf 120409073868947) (lf 129207314800843) (lf 136904835915945) (lf 3506559)) (node (lf 12550774955) (lf 8855446076609906966728) (lf 7852679221) (lf 117661569302606))) (node (node (lf 13624500363) (lf 101167352135830) (lf 136903762043093) (lf 3309867)) (node (lf 47832447000599) (lf 178126521466952) (lf 106390194929471084095471648) (lf 3408231)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 130307900137643) (lf 100065759117336)) (node (lf 15906218155) (lf 133605092925651) (lf 136905641238745) (lf 128657491050586))) (node (node (lf 113809185431691) (lf 16711622839) (lf 9150562459341049888920) (lf 3506491)) (node (lf 48929945346069) (lf 127008023044231) (lf 15705358563) (lf 3457393)) (node (lf 160532187676712) (lf 114912858267791) (lf 131957302051020) (lf 119857237147676)) (node (lf 63225610018867) (lf 7852466261) (lf 1711438234930479196) (lf 133057014022256)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 12617969311018801217558) (lf 3350935)) (node (lf 936836693155217544) (lf 12685107379) (lf 51133398294557) (lf 3162451)) (node (lf 7969822190145161560200) (lf 50033081294923) (lf 62129454243913) (lf 3375485)) (node (lf 7046766631) (lf 123709085573321) (lf 16443662563) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 34638307680279) (lf 66526963769431) (lf 3277083)) (node (lf 29139004497941) (lf 103916399599773) (lf 1008927827197264028) (lf 3342687)) (node (lf 981886983818403978) (lf 1053955576194228362) (lf 136904835670185) (lf 1179664)) (node (lf 15772115115) (lf 50033618231379) (lf 136905641320629) (lf 128656685744206))) (node (node (lf 24740957921293) (lf 1515577) (lf 123709622509721) (lf 3244337)) (node (lf 118207768879239) (lf 14228750536) (lf 123709890961569) (lf 3539303)) (node (lf 53328528777233) (lf 15906611405) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 11476983951) (lf 133605361377491) (lf 136905574121656) (lf 126458870415456))) (node (node (lf 13892706443) (lf 16711622837) (lf 51133398212635) (lf 3350935)) (node (lf 84626873552489231146975240) (lf 5973286983) (lf 57731273482311) (lf 3359091)) (node (lf 12081004712) (lf 114363102445710) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 102816619602099) (lf 16443416787) (lf 1056863) (lf 102816619602099)))) (node (node (node (lf 9597689991) (lf 12148170901) (lf 119311441748119) (lf 3514795)) (node (lf 5570453523) (lf 846779546229620890) (lf 6510321693) (lf 3408215)) (node (lf 50031738724379) (lf 58829174300683) (lf 66528037642313) (lf 3473789)) (node (lf 12416524455) (lf 123709085573265) (lf 134706483585203) (lf 117660227125306))) (node (node (lf 5033385995) (lf 11437260579666835849238) (lf 66526426882073) (lf 3195173)) (node (lf 99516339626131) (lf 4228341815) (lf 6510338127) (lf 3473761)) (node (lf 33537051025429) (lf 6241755211) (lf 1925227) (lf 119856431841296)) (node (lf 3288703019) (lf 63228026216531) (lf 134706416484532) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 66524279136297) (lf 136904298930389) (lf 3359031)) (node (lf 819738705199775878) (lf 56630687948871) (lf 123709823844512) (lf 3441003)) (node (lf 10805813393) (lf 1695823) (lf 7315742765) (lf 131951596797976)) (node (lf 1392782) (lf 981902380739747986) (lf 1990875) (lf 136354475212896))) (node (node (lf 26939175854093) (lf 16711622809) (lf 12765570287955624935450) (lf 3260741)) (node (lf 84628054252200188107194376) (lf 14027399367) (lf 1612345848116297766) (lf 3506547)) (node (lf 56628540137479) (lf 53331750412361) (lf 132507057856721) (lf 1523770)) (node (lf 102816619585683) (lf 16443482325) (lf 1056889) (lf 102816619585683)))) (node (node (node (lf 11208417415) (lf 16443187381) (lf 118761685926038) (lf 3424519)) (node (lf 12013723795) (lf 4094124061) (lf 123709890977997) (lf 3539287)) (node (lf 102814874558611) (lf 120410416455883) (lf 136905372803303) (lf 3383707)) (node (lf 1400875) (lf 132505178579089) (lf 1099011914909499570) (lf 128655343566906))) (node (node (lf 11476787339) (lf 101717107859607) (lf 53332287234073) (lf 3326247)) (node (lf 1237015) (lf 1540280) (lf 12913153249393756520526) (lf 3162467)) (node (lf 88521223397517) (lf 7315628109) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 7315365933) (lf 12470404365078758055954) (lf 13872528070710125199448) (lf 133055269191766))) (node (node (lf 1171471) (lf 12416639157) (lf 123709622395033) (lf 3522871)) (node (lf 963870385950048390) (lf 127007486189767) (lf 63229100089443) (lf 3285391)) (node (lf 123705863905425) (lf 12322848423588720590862) (lf 132507057873101) (lf 100066027552796)) (node (lf 62125695639569) (lf 1744981) (lf 1794235) (lf 136354877866086))) (node (node (lf 44533509398541) (lf 34638710399027) (lf 121510733439131) (lf 3244363)) (node (lf 119307817394327) (lf 14564335817) (lf 128108608413863) (lf 3408249)) (node (lf 100616656707719) (lf 62127843418129) (lf 16175136976) (lf 1835104)) (node (lf 1089971177462849682) (lf 1761367) (lf 8658034785) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3a3f6c3cf0839 0xbdc1b647ef85fe 0x1c7c36247f186e2 0x1f3c28687d68fe7) (w 0x1fde22087528feb 0x1fa43e984410ead 0x1b41c6836c8ff3 0x170430a87048ff7)) (q (w 0x1fdc3e747fd8d96 0x1c0c38047f78fbe 0x1c0438186e48fff 0x114e22982ce9003) (w 0x200e38087030d69 0x201e2e188058992 0x17d2404c50d0b7d 0x1bf2405c61b0e3a))) (q (q (w 0x1c042e1480d8e3e 0x1c7c358480f8c26 0x204e38f871c9023 0x132440ac5f50d62) (w 0x20663f986fc902f 0x206e286880909ea 0x1cea330c71f0cc1 0x1cba39dc7db070e)) (q (w 0x207e3c2881d870e 0x59c33c86ad0c75 0x18543654821858e 0x1c14412c4fb1047) (w 0x204e40986fc904f 0x20ae40488298bea 0x195a416c6fd0b81 0x1ff427b480d901a)))) (q (q (q (w 0x20be0cc85348ffb 0x1fba418c01906dd 0x20d61b788338686 0x1c7441bc71f0dc1) (w 0x188e35d86229073 0x1ca241dc7270be9 0x1dda41ec5f50c32 0x544264483f835e)) (q (w 0x33c2114841870e 0x20d641a83709087 0x21163bf84b30ef9 0x14ca328c70b0ca1) (w 0xdaa423c2fb09fe 0x87c2dc48498646 0x16ac14d85e89097 0xd2c2bd484d8bee))) (q (q (w 0xbfc211484f8afe 0x20dc362485185ee 0x13e4429c56f0d8b 0x21562fb85530a1a) (w 0x135a42bc21303f9 0x147c2bd485982c2 0x21761f5883290b7 0x1aca42fc1850a05)) (q (w 0x131c430c7110e26 0x21961ca84da90c7 0x1ae2433c61b0e1d 0x1ba434548698d76) (w 0x21ae1d084da8d17 0x196a346c6bb0d19 0x12e43be465b8c26 0x21be15b877690db))))) (q (q (q (q (w 0x21c609081250015 0x1ac4350c71f0d41 0x21d630b866690e7 0x1aa2331c7130cc5) (w 0x48c005487590ea 0x1a843874877823e 0x21ee263877e90f3 0xdaa43ec38f059d)) (q (w 0x127c43e487f85c6 0x1c8e39185f490fb 0x114a41ec83d0cbd 0x6140e944538892) (w 0x4bc004812c9103 0x4be1c482ce825b 0x220e3bc84bd0ef5 0x1a6232bc71f0cad))) (q (q (w 0x1c7c34a46998e06 0x1a22442c6fd0d2b 0x6a40eb48878d32 0x222e34a86b09113) (w 0x5ba446c7130e21 0x1ae4263488f8332 0x19cc16346178c2e 0x59c307863c9123)) (q (w 0x12d625a877e8c1f 0x17442e985af111d 0x223e1e8841e8c7b 0x1962449c1af03a5) (w 0x198e11c82870cc6 0x1a1244ac8610995 0x1c7c342489790ce 0x1a8a44dc6b11133)))) (q (q (q (w 0x227634b86a38e26 0x227e30986c909f1 0x22862fd85f70fad 0x228e3c383b70ef9) (w 0x104427c88230d35 0x229e0b082c4914b 0x50405e48a984ca 0xb3a0a0c22107f2)) (q (w 0x88626c836b068a 0x882455c2150489 0x2640a042218712 0x127c09680488283) (w 0x1c0c3444049868a 0x22be436877a915b 0x76a458c1850a0d 0xedc3e248b3830a))) (q (q (w 0x176445148b58fba 0x71c0e948a38bbe 0x13e245bc3950afa 0x1e043c288b98a1a) (w 0x22ec36285749177 0x1b163c087850a1a 0x1e0a25ac4b50ef5 0x22f63c388bb89be)) (q (w 0x1e2205ec2170179 0x6b40eb42178d8a 0x153a45fc06f0d8b 0x158e19081ab0ac6) (w 0x112622483c9083d 0x15f42bd83010a65 0x8642c982009183 0x23160bd81d89187)))))) (q (q (q (q (q (w 0x15fa393c6bb0e4d 0x232617f88c7860a 0x1f0a373c6150dcd 0xc2a465c7690922) (w 0x1b4a185c3910a42 0x233637e86d38e3e 0x233e2b788010b89 0x23460b4816d04f5)) (q (w 0xcc2379c7030de5 0x234e1b783710686 0x15aa38fc71f0ddd 0x23562bf857b0696) (w 0x1b4c38748d78336 0x1c7c37048d98a7a 0x1bc4389865891b7 0x219e43386ee91bb))) (q (q (w 0x7ac14f85890bd6 0x86c15a48df8bde 0x17ac309871491c3 0x143446746138e02) (w 0x1bfa380c5ef0aa6 0x23962f388e3911a 0x1c2c30148e78b82 0x59c001863511d3)) (q (w 0x23b622085c291d7 0x1bc2477c5a30f11 0x1c7c37e48f18e26 0x8d247ac58911e7) (w 0x23762f9858911ba 0x19642e184050469 0x1bc430d86110dfa 0x10162f985ef0dde)))) (q (q (q (w 0x100411a880d0b85 0x17bc202858b0812 0x5c427d44058be6 0x1bc438986c68813) (w 0x1966186853c8c23 0x180e30286030005 0xafa302c80f0e29 0x110426546f18552)) (q (w 0x23de44686e2901f 0x101247cc5a10bd1 0x168c2c548fb84b2 0x8dc40685c491fb) (w 0x1c0612c870091ff 0x5ac480c2b5057d 0x7ac46e490382d2 0x24161c882ce91bb))) (q (q (w 0x17aa30cc6190cd1 0xa7c2f546698b46 0x23b2483c5ef092e 0x198438748ed84b2) (w 0x185630a865c9213 0x10160f585a30809 0x132c32ec8030b89 0x243628685c49217)) (q (w 0x1de2342c8370d09 0xc9c41bc77f096e 0x1ba436c490f908a 0x75a488c6650db3) (w 0x185436549138386 0x1b2e0f582868c2b 0x14fa36ac7130da9 0xf62488c2891222))))) (q (q (q (q (w 0x98c15f491587de 0x24662a88578922f 0x19cc347c70b0d1d 0x247616383bf1237) (w 0x242e1c3850d1215 0x21f233ec70b0cf9 0xe5426a487d893a 0x2486183808e923f)) (q (w 0x67617e82fb0339 0x17b2486c5ef1219 0x111416749238aa6 0x2496212841f05ba) (w 0x109420f82f905d5 0x112c16e8422924f 0x24ae2a985729253 0xdc2496c7030d91))) (q (q (w 0x127c167492f85c6 0x24ce1f982ce9263 0x24d61a48851083e 0xdaa49bc4df09f5) (w 0x2174211493985ba 0x111422582ce90bb 0x24f617284249277 0x161a49fc45d059d)) (q (w 0x186e26f861b0dde 0x16da377c3ed059d 0x25062e685d3043e 0x170a4a1c49d1261) (w 0x17cc4884945886e 0x195e32b86e09223 0x17342e8819b0a61 0x17bc46c85ec928f)))) (q (q (q (w 0x252636c854091b3 0xb0a097c38f025d 0xe541b5494b8396 0xb1410d82c2929b) (w 0xc4748672929f 0x23a60128673858e 0x3d405880ad0052 0xb024a8c14b01e6)) (q (w 0x7f642b81fd042a 0x14e02982b30285 0x254e20f83ed09ad 0xb3a4aac3a1059d) (w 0xd2426b49578602 0xb34233895989b6 0xbfc26b495b8592 0x674176495d89b2))) (q (q (w 0x257e24885ec833b 0x12b625682cd095d 0x1baa257c3870991 0x114c42149618d76) (w 0x258e193836a9087 0x25962e6819b0ba1 0x259e0b1839d09b1 0x204e2fa88130b85)) (q (w 0x205426249698b46 0x25b6351872092d7 0x19ca4b7c5f508e6 0x107a187c30f062a) (w 0x5641d54315889a 0xb3416584d509ae 0x25ce1a7856a92e3 0x25d620d841907f9))))))) (q (q (q (q (q (q (w 0x15fa4bbc5530a79 0x54c16049798a3e 0xee41d7867292f7 0x117c22c82ce875f) (w 0x25f6285857e8773 0x255249fc457127d 0xd2c2a749558736 0x25fe17f8833059e)) (q (w 0x26062ed85d507b5 0x143422088050b89 0x23400b802e900b 0xb8c212408f811e) (w 0x11401e836c9307 0x11d443984c4930b 0x25864b086b8930f 0x17d241ec83d0469))) (q (q (w 0xde42b747258e4a 0x60429185029313 0xdde1bb84c89317 0x1a724c6c4410989) (w 0x17d2393c5f50e4e 0x125c4b5498f8e42 0x264e245896a9323 0x1c824cac2ab12f5)) (q (w 0x17d4390c7110e26 0xb1a4ccc5e7132f 0xdcc26a467b8cf6 0x214e42984f49337) (w 0x130a4cec5770b99 0x1a7238ec71d1022 0x1c842f6469d8d76 0x186439447218bea)))) (q (q (q (w 0x267e2fa828b1023 0x143440488010add 0x197e338865e9003 0x268620e8021083d) (w 0x268e168837306d5 0x26961b6801d06d5 0x24f4172801906e1 0x26a614f8286934f)) (q (w 0x17b24d5c24f0589 0x17b2388c7130e22 0x1ae635c86bb0e32 0x1c4e4d082eb0839) (w 0xbb24d6c4270839 0x251a4d7c36b134a 0x113426a49b1889a 0x26d621384d49367))) (q (q (w 0x13524dbc873098d 0x17d24dcc34f0696 0x143427a48399072 0x26f605082469377) (w 0x179a33ac675058d 0xba24dfc56f11ee 0x270628085030046 0x20be280882f0a11)) (q (w 0x17324e1c50b0add 0x1ac426349c58a3e 0x272613b82c4938f 0x14c24e5c321135d) (w 0x273e2e989cd8332 0x16fa33cc679058d 0x113438949d19006 0x1c7638e85f493a7))))) (q (q (q (q (w 0x226e1ae889b098d 0x1aa248dc91b058d 0x20442fa46a98d76 0x22b43644811850e) (w 0x22b60b488c08d93 0xafa40ac815098d 0x25b423a49d58532 0xfcc26d496d8bea)) (q (w 0xb5c1ad49d789b2 0x276e171841c93b3 0x2f24eec2670ba1 0x17f440440bd8136) (w 0x112606684489013 0x23b2185c2df0615 0x180442048ed8bfe 0x206e2fe881a9083))) (q (q (w 0x25c2257c601095d 0x12a40244971894e 0xade15b86628093 0x261a331c4b31325) (w 0xb2411049878966 0x20162ff88048443 0xa485c6011215 0x1834001460b8c16)) (q (w 0x181e30380028c1b 0x52001c6090005 0x187400a46098c3e 0x187631a8166802b) (w 0x59a30fc63702cd 0x18ec0b346358c72 0x18de321819482cf 0x7020cac6410329)))) (q (q (q (w 0x195410841c18c96 0xae633682b88423 0xd02163c677058d 0x1abc25f43418d06) (w 0x17d639485f4897f 0x652304c7030c11 0x1ba431b41958e06 0xd0637483408c6f)) (q (w 0x18c2314c6bb0c51 0x19c431246318d76 0x18ae338862a8c4b 0x702319c6710c65) (w 0x19c410841c18ce2 0x18e638586be8423 0x181a31dc70b0c89 0x1c3430f46078e1a))) (q (q (w 0x18d637d86348c3f 0xa320c6fb0ce9 0x1b7c16340038dbe 0x182e356860a858f) (w 0x18fa321c6ad0cf1 0x19bc324463f8cde 0x1836337860c8c8b 0x122324c199108d)) (q (w 0x17ec331404986a2 0x10cc21486428c97 0x10ce168836a8853 0x15ba32ac31313b1) (w 0x1a8c34346638aa6 0x5a4299857e8cdb 0x19c62be866f8ad6 0x15f233ac1171351)))))) (q (q (q (q (q (w 0x19e626a8677869e 0x25ba341c6a3131d 0xbcc41046ad8626 0x144c28a88208d5f) (w 0x1afe41c85728d77 0x1032329c60b0ca5 0x26ba36fc5c3110a 0x197c11a46e9863e)) (q (w 0xd8644383608df7 0xdac381c0410661 0x21e423b470b86de 0x124408b85ed0e1b) (w 0x16b44e24729853e 0x221615982c2908f 0x15ba443c3c713b5 0x137441748399072))) (q (q (w 0x2841eb496f85a2 0xe740ac84d89327 0xa642f649a98952 0x277e47b85e893b3) (w 0x278628581710a0d 0x1afa4eac24f13a9 0xf4c21246bf8aa6 0x279622b884693c7)) (q (w 0x162a4f3c51f109d 0xb0a4f4c413045e 0x23dc2b749eb8532 0x18416c835e91ef) (w 0xef61de830e80c3 0x1b1a4f6c2d106b5 0x21e423a49ef911a 0x1b7e06386de90f3)))) (q (q (q (w 0x13d423986a90d99 0x17aa4f8c31305ae 0x21e614f811710f2 0x179a4f9c2590b81) (w 0x223423985870a72 0x19d42c284748a73 0x1a141ad45858bd6 0xaac16146858ade)) (q (w 0x27de28c882093eb 0x2a4fcc24f057d 0x96436f49fb8036 0x184e30985c28dbf) (w 0x6fc2ae86430db9 0x20244668976837f 0x1c4a2aec5a309be 0xdcc26c46dd878a))) (q (q (w 0x21e62488878919b 0x15662ad85591041 0x27024fec2a90585 0xeb420f49ff8a3e) (w 0x93c2d085d09403 0x124408b85849407 0x281613385d28b0b 0xf02503c2d10849)) (q (w 0x5c4281491b9236 0xde438e4a098a16 0x282e1b9857c8e3b 0x179a506c88d0bcd) (w 0xeb420e4a0f8aa6 0x284e2398a1185a2 0x108c20e80a107b5 0xb842908500942b))))) (q (q (q (q (w 0x28662708588942f 0x15ea1e0c6910781 0x183250dc57d0602 0xd7c1ad8033001a) (w 0x104404a83c30d26 0xd1c197400d8816 0x161c04b83be8787 0xac40b740978b12)) (q (w 0x1a4e0a482c4877f 0x108a50ec1570589 0xcdc29e4a1f85a2 0x183c3684337867e) (w 0x17ac43084c48da3 0x28860a482c290c3 0x42a507c5a3141d 0xbec2814a23817a))) (q (q (w 0xb9c2114a258a12 0x28a610a81fe944f 0xb0a515c95509b1 0xb5c2054a2d82b6) (w 0x4340a0810e945f 0x111426b41418582 0xbdc50a4a319456 0xb8450a4a338596)) (q (w 0x14842bf4a358596 0x280605f8a00946f 0x131a51cc1f90489 0x128c1674a3b892e) (w 0xde440a44a3894a 0x28f613382be894b 0x125c14f86b9098d 0x92c1098200947f)))) (q (q (q (w 0x93c2e74a41849a 0x291629482ce9487 0x291e2288447059d 0xb3a524c0d5144d) (w 0x2502231c46308b6 0x147c4e28a4b87ee 0xfcc1a487ee949b 0xb2c29489408fdf)) (q (w 0x294613b85d2949f 0x2502529c4ff0495 0x69252ac2cb0602 0x161a31dc61d0c76) (w 0x174252bc7230de6 0x88c2db4a5984c2 0xd0c1a289b294b7 0x14c40b585b694bb))) (q (q (w 0x1c641b9861694bf 0xc601886728c2f 0x10921dec3b30779 0x21cc23b4a5394a6) (w 0xedc5174a61898a 0x2962393c727145f 0x105c1234a598b5e 0x299605f842494c7)) (q (w 0x15fa331c3790cc5 0x135a533c9550a52 0x18e430e4a6982b6 0xc3421944e589ca) (w 0x161614f85848867 0xb3a535c30d06d5 0xb8c2804a6d8abe 0xdac17c89ae94df)))))))) (q (q (q (q (q (q (q (w 0x29ce2d985d094e3 0x108a30fc61f0c99 0xb3a326c2e51062 0x19f418e483187de) (w 0x15442be467d9122 0xe1c0a784c694eb 0xb2c16e8a1494ef 0x29ee01f836c94f3)) (q (w 0x131253ec0d31305 0x25f427a48039006 0x5d427b4a7f85a2 0x8a42e045158a2a) (w 0x2a061a289328453 0xdaa4f0c9e10b89 0x34c20f4a8385f6 0xd1c2bc4a8587a6))) (q (q (w 0x2a1e1c5851f10fe 0xdaa544c41506d5 0xe2c4824a8b8642 0xe461c88938920b) (w 0x215a49cc2c91395 0x17442cf85d9013e 0x1c0c1b749cb883e 0x8da381c2e310fe)) (q (w 0xb7438549e193c2 0xd1c3374a8d8592 0xdac1a3857c8cdf 0x2a462b2857c951f) (w 0x15f2547ca8f0e15 0xc341b8466f8cde 0x2a561a286ee9527 0x171254bc2d10821)))) (q (q (q (w 0x25842644a999052 0x29fc1b749618ade 0x10941b4848494ff 0x2a760d185429537) (w 0x276a54fc3eb07b5 0x2a8617184230142 0x2a8e052809d1305 0x2a962808305105d)) (q (w 0x1bda4e8c9d10991 0x1b9c2b74aa78d3a 0x2aae1db840c9553 0x2ab616e83d30839) (w 0x1b7e2d183b70dbd 0x2abe239889d0825 0x2ac616f848106d5 0x912559c2f90e15))) (q (q (w 0x18641444ab583c6 0x2ae632f8236956f 0x15e6167834f0af1 0x2aee11a861509e9) (w 0x250255ec389127d 0x9d42e94abf8bae 0x2b0e1fb8a5a9583 0xb12562c5d10582)) (q (w 0x1ae42624ac78b96 0x16da564c4970d73 0x2b362e78acb87ea 0x2182567c2230b9d) (w 0x89c0f64861892e 0x13842c38589076a 0x183c30e86c30ca2 0x168c30942278ab2))))) (q (q (q (q (w 0x16a42ac43b58be2 0x145c11346518b56 0xa8c150829f0a32 0x179c2e185bf1012) (w 0x17c42d185eb141e 0x1acc44686b10e3e 0x2862113c6b50ffe 0x22442ac8639040a)) (q (w 0x124c24a85170aa6 0x170c2df88090bd2 0x1c7c2f885a30bd6 0x1ffc359888d0d62) (w 0x9742e242058d6a 0x11d231cc5f10a32 0xa3c1224a19822e 0x7c050800a95a3))) (q (q (w 0x2b56220864a95a7 0x156256bc29f0bd9 0xdb256cc5170a32 0x1b40eb4adb80de) (w 0x12a425382ce95bb 0x1fea570c4d515bf 0x12344c347fb8642 0x2b962eb84ea95c7)) (q (w 0xf5a573c06f06e1 0xfcc4984ae987d6 0x2bae0d981d29263 0x74c576c5450af9) (w 0x282e2a88a0a95df 0x28ba4c9c3eb1325 0x102a1b0c2d706c2 0xb1244ec479113a)))) (q (q (q (w 0x9b41604a2f84e6 0x47c0a24af18562 0x2bce15983be828b 0x13e20a2c0b70289) (w 0x62240cc5c51032 0x5f40e94af58332 0x1816127860495ef 0x9b457cc27302dd)) (q (w 0x2bf6037800a95f7 0x76a57fc17103b5 0x1c40054b01833e 0xb8c1b8803d1607) (w 0x2c1641b84b51546 0x1e02583c14f0eb9 0x291c3c4882f0aba 0xc341b1841d084e))) (q (q (w 0xb3c1e28785106e 0x13ac3c38783096a 0x2c2642285db0bae 0x23bc58288010f01) (w 0x1fbc52384850f12 0x211425a85ef084e 0x99c3ba480186e6 0x4943ae849711be)) (q (w 0xfdc242809d0016 0x1e244a385d30b42 0x22f4429850b0a1a 0x107c4ed82d10f02) (w 0x2c244d38801083a 0x1ddc3c187870aa6 0xf142ef85db0bae 0xe4c1cc82cf0f0a)))))) (q (q (q (q (q (w 0x12d42f78373071a 0xe363bf8845106e 0xe4e242809d0015 0xdb2400c29f0eb9) (w 0xe3441b8b0980da 0xb94035836e9617 0x150c57a8b00961b 0x1b1c20f86d501a6)) (q (w 0x19bc2bf8a7f088e 0x1e0416785d7117a 0xc341b782e305ba 0xf444878783063e) (w 0xca41c68b0d0016 0x12d442288371616 0x2a223c83700da 0x12d4580c0d301aa))) (q (q (w 0x2c46586800a961f 0x13ec589c17103b1 0x2c564bb86d7125a 0xda43c085d7117a) (w 0xc3425a82d105c6 0x111c3c28837108a 0x2c5e585890f0f06 0x157458cc5d70f0d)) (q (w 0x10742138a470f12 0xe3425a8b1107a2 0x2114194831f061a 0x2c2c4878783106e) (w 0x2c4658b84470f0a 0x2a845238ae51549 0x20dc25a8b0d0016 0x2c443c04ae5908a)))) (q (q (q (w 0xca42238b1715ca 0xe34585890f063e 0x19ba1c6c845106e 0x269c1c94447918e) (w 0xe4e4228837096a 0x22f43bb88ef11b9 0x9642eb85df0f0e 0x2fc4228b0f0eea)) (q (w 0x1d145238789084a 0x237625a841d08a6 0xdc43f7803d0909 0x23744d3c32906d6) (w 0x12d420e8845106e 0x269c3f7839291bb 0x109446e831f06d6 0x211441b84b5083a))) (q (q (w 0x1acc446892291bb 0xdcc1c584cb0f0a 0xe1c44a8922934f 0x12c2a88354912b) (w 0x18cc446813b0bda 0x12e2f786bd0d66 0x1904059818f0c69 0x19fc09c84fb09ea)) (q (w 0x1c3c18d86330fe6 0x17b40d181a10e36 0x15f42a888d91222 0x269c02584cb0706) (w 0x22543c283570666 0x1d7414f814f092e 0x1022025c5ef0e5e 0x1dd4387824d0fe6))))) (q (q (q (q (w 0x291c47788df120e 0x22f43ae84970096 0x28c09087770f0e 0x12142ef85d70222) (w 0xe343bf884508d2 0xb9400582d10f06 0x237420c8427106e 0x15f43c2404b896a)) (q (w 0x177c3bb829f112a 0xb3c3ae834f029e 0x121c49a83f30946 0x17bc21384190096) (w 0xe34397877f108a 0x12d446e82dd0f06 0x93c55d404b906e 0x23bc2e685d10a16))) (q (q (w 0x1ddc0f588df0b42 0x1d743c388bd0bbe 0x1dd424384a30bae 0x107c05f8b0f0726) (w 0xb4442285f30096 0x12d441b88dd05ba 0x99c13b80d68097 0x241c2d088ef0ba2)) (q (w 0x1732059c6c7111a 0x203c3a2418f9496 0x15fc068886906e6 0x241c3c287750e32) (w 0x1e24477850d11be 0x2cc27a850b031e 0xb9416885ef0832 0x128c3ae814f090e)))) (q (q (q (w 0x211425a883705ba 0x1e1c1c6872f0efe 0x24d456d41a3917a 0x175c2ef87770346) (w 0x20dc46e804b0012 0x25d20d1c845096a 0x2bfc27d43838b42 0xb9416884190166)) (q (w 0x175c3c38837096a 0x1dfc42285df0eee 0x223447789068167 0x132c4d386b3148e) (w 0x125c059841f084e 0x1d741b9829f029e 0xf43bb8787117a 0x175c09289850086))) (q (q (w 0x240d184850bbe 0x20dc25a85ef0096 0xe34397877f108a 0x241a025c8dd0f06) (w 0x107c44680990706 0x19bc53f8a470d8e 0xa7c46c85530f0a 0xd8c18684ed092e)) (q (w 0xb7418f82cf06d2 0x4960f585888167 0x23c458785a10eea 0x291c363841f07fa) (w 0x13b425a866f14fe 0x20dc18f82cf0652 0x2c543c2414f908a 0x2cc3ae80b9029e))))))) (q (q (q (q (q (q (w 0x12043bb8787117a 0xb3c00585df0bae 0xc7c194836306d2 0xb9416e804b061a) (w 0x20dc25a88dd05a2 0x12e3c1877f108a 0x2ce4a08a5f128d 0x161c05cc8db0add)) (q (w 0x17bc3c488ef0a1a 0x68e0378b02829f 0x20dc0598415106a 0x53c1e283d109da) (w 0x1cbc1c387830aa6 0x22f43c2877f071a 0x12d442283cf0f0e 0xdaa1c1c04b075a))) (q (q (w 0xe0c16e845114aa 0x1e141c38553029e 0xe34397877f106e 0x22f43c383ad0f06) (w 0x211424184b5079e 0x269457e414f8096 0xe44167838b06da 0xf4441b8483029e)) (q (w 0x12d4422804b078a 0x53e30885868097 0x176c025438389f6 0x18d433f404b908a) (w 0xb3c50b8aa4871b 0x243c18f84eb148e 0x20dc025878105c6 0x211425a83c5079e)))) (q (q (q (w 0x107456984228727 0x1c2412c8ab88813 0x2fc58785bf0eea 0x260c3c488ef0e8a) (w 0x109c1c98a4708a6 0x142428581710812 0x17bc3c384eb0a02 0x12c3c082e30be6)) (q (w 0xca418f890f096a 0x21142eb8837108a 0x2c1e884848727 0x2114204801b0fde) (w 0x12d4171837110fe 0x1e041c98b05106e 0x176c27544538096 0xb8c22984a38a12))) (q (q (w 0x12c3c085d7106e 0xdc403784b5108a 0x1e0425a82e30726 0x23fa025c8370096) (w 0x1404284850b02e2 0x114e2ef879a8727 0x13ea25ac0190015 0x75a265c2370c2a)) (q (w 0x23cc2c346118366 0x27c00546159012 0x19fe42e836e8c83 0x170235ec5570bd1) (w 0x7740b3480f8ffe 0x10402381da906f 0x217628f8af4908b 0x92a44ac32f0909))))) (q (q (q (q (w 0x11c0eb48d9830a 0xfac21148db86da 0x142246ec2e5127a 0x137c2c348df85c6) (w 0x23fe0f5858a91e7 0x15c2483c2dd0165 0x174428585a113be 0x23c42c5490f8ba6)) (q (w 0x269e0f5823292eb 0x260a31bc0270c6d 0x19fe171892f0cfe 0x277e1f584151069) (w 0x141a525c30d0a85 0xbec2114a5f85c6 0xaec2e84ab9860a 0x8d4501858a9577))) (q (q (w 0x280e2f9865b0de6 0x7600d801d0a11 0x140a471c8e30bd1 0xdcc4be4ae58a3e) (w 0x136c253812e95fb 0x2c1654084d895ff 0xcc2536c8c914d9 0xbec1764b0b868a)) (q (w 0x2c3e2a985e8961b 0x4bc55e83f70ba1 0x13402788ea9623 0x44c0568138962b) (w 0x2c6e26f8588962f 0x2c76025844d1105 0x258258fc37d0ae9 0x13124b0c60106f2)))) (q (q (q (w 0x18044c44b21892e 0x227e44f86889313 0x17c424689b708ed 0x182c32349b78be6) (w 0x70c0d94647834a 0x5841614b2383a6 0x21be4378774964b 0x58416182650552)) (q (w 0x21a437b4b2795f6 0x228c217858b098a 0x23bc053841f0ef6 0x78c3c381ff092e) (w 0x17cc2f882970bb2 0x10bc4c346f78f12 0x1df43bd84911146 0x2c03981271542))) (q (q (w 0x74c00d8189007a 0x1bdc08885f103ae 0x69c3bf87890eba 0x74c01e89fa8def) (w 0x41c37b498783ae 0x52407e815d02a6 0x9940b782a90586 0x2c9c139827704da)) (q (w 0x7fa37bc26510de 0x2a4fdc2970bb2 0xfb41ed4b27835a 0x23bc3fe447f88fe) (w 0x17742ec8787117a 0x248a3fec7890be2 0x17cc2f883130e1a 0x23d647a85c08e1b)))))) (q (q (q (q (q (w 0x2ca62f888e30b81 0x203e38a850d101d 0x2cae0e9823b052d 0x2ca62a9850d1651) (w 0x21e2596c29103a5 0x2cc61db8b2f8b46 0xe0e16b83b70705 0x226a401c8030b85)) (q (w 0x17cc2f8837b0626 0x2cce51282e89137 0x74a43cc3b710f1 0x1fcc27b4b35832e) (w 0x2ce621183d6966f 0x1ec61bd83870f61 0x230259dc18303b5 0x5343b04b3d8ac2))) (q (q (w 0xc4c3944b3f8e92 0x2b8e2f88ae29683 0x2d0e3b984410e85 0x2d163e684410e9d) (w 0x15fa5a3cab90a65 0xe1c4024b4992aa 0x2d361b384249697 0x1d825a5c1511695)) (q (w 0x20da5a7c79b091a 0xc4c1ad48378c86 0x2d4e0cb81d896a3 0x5ba5aac1830499) (w 0x29ba5abc26f04ea 0xb3a5accaa10b96 0x125c3b34b5b8792 0x168c3f14b5d8916)))) (q (q (q (w 0x2d862d1873e96bf 0x2d8e2f985f11005 0x2d9626b89590961 0x10dc2f985f10dbd) (w 0xa5c04f89fa8dbf 0x2da615382c096cf 0xa4459a4b6b82de 0xd461a8805c96db)) (q (w 0x2dbe16482cb0961 0x2572465cb5d1195 0x23bc5b14b7196de 0x1d743c38441029a) (w 0x9d41624b738f12 0x2dde2ee878296eb 0x23525bcc5530f05 0x35a5bdc1d3035e))) (q (q (w 0x7625bec41f1342 0x5ba5bfc01d030e 0xb1415482a716da 0xe8c1674b6d8586) (w 0x7c0ec4b81873a 0x2e163208b838032 0x13a25c3c24b048a 0x27325c4c54f0baa)) (q (w 0x173c2e88b8b860a 0xfd416589ce971b 0x1aba4e7cb8d0b6e 0x6f40c8820b0672) (w 0x15c42f485e70ade 0x10bc403420b8bf2 0xb341d446af8ef6 0x19c035800a971f))))) (q (q (q (q (w 0x1ae1bc84c680cf 0x2e4638c88691442 0x2cd40ec803f0365 0x15c25c9c19702d2) (w 0x58c26d4b958a1a 0x2e662128882972f 0x2e6e1658955146d 0xafa5cec95509a9)) (q (w 0xc4c3be4b9f8426 0x2e8e18984769743 0x19024ecc55113b1 0x914125806f00e2) (w 0x99c0c28ba583b2 0x1de413e899710de 0x2dbc26a4ba78626 0x16b409789af14e2))) (q (q (w 0x32c2cf80d302ca 0x1b400581fb0152 0x113443d40cb80de 0x1fc431e837305da) (w 0x32c1b8891306da 0x4e450c80ab075a 0x1c6431986a110d2 0x4b408b871b0e1e)) (q (w 0x524098827d08d2 0x118c0b240ab8306 0xe2c1ca83990ba2 0x17ac3c285a10afa) (w 0x2e9405589d91246 0x4c418683130ef2 0x11a42f08491053e 0x17cc2f8853709ce)))) (q (q (q (w 0x99c16282bf04fa 0x1744269877e8157 0x17ac1b985a1136e 0x1a843c2870f0afa) (w 0x1ca423b85510aa6 0x99c16281490156 0x45c14f85f10be6 0xfdc5b240ab8922)) (q (w 0x154c5bb40cb89ae 0x1c7c4f4880a825b 0x18f62f3870f0d2a 0x2ca3f8c88d0d2d) (w 0x1774480487b92aa 0x171c43d85b30b92 0x4c4180853102d2 0x12444df85530f06))) (q (q (w 0x142c2fc85a106e6 0xa8c32349b78f0a 0xb6c01c83bb0502 0x14fc2c385890bd2) (w 0x1c7c446877b0a7a 0x1b84371841d0da6 0x154c429856f05a2 0x1df42ed8783117a)) (q (w 0x142c2d08373136e 0x1e142fc83ef0b8e 0x4bc2d68787072a 0x56c3ae42818f02) (w 0x172458884d70502 0x154c42942818b8e 0x26dc4b8875c93d3 0x26de14085ad08ae))))))))) (q (q (q (q (q (q (q (q (w 0x22f432a86c909e9 0x1b2616b84bb0f06 0x153a0a7c14f09e9 0x14ac2bb816f0356) (w 0xc3443d85b3136e 0x171c180837306b6 0x13a414087790976 0x8c412487748aef)) (q (w 0x162c20981e3017e 0xbaa118c171076e 0x9261ed8a15000e 0x13e243dc9d307de) (w 0x23c434c892d0462 0x1b22118c6870d12 0x1dec16b82310aee 0x16841b9878710f6))) (q (q (w 0xc042e4850b08d2 0x1de425d87810b8e 0x154c41c42318502 0xc1429a42818bf2) (w 0x1df22bbc5cb0336 0x149c28146878916 0x20e60a388008d93 0x2bd243dc2470ee9)) (q (w 0x26de00380a1048e 0x2082588c5df0eed 0x1e0a014c029004e 0x154c3be8ba98bb6) (w 0x17ac2f4848b1757 0x232c2634bad8bf6 0x1e0c0a481530bb6 0x21a42b78553058a)))) (q (q (q (w 0x2eb438b87190dce 0x168414c850b070e 0x1dfc2fd804b0b92 0x125c43185ea975b) (w 0x1d741b9814910c7 0x72c159857d058a 0x2eb43c2852b02de 0xa64025877f0bf6)) (q (w 0x2eb62e482230b42 0x21662e383f710b2 0x58426d895912ad 0x21662e38859175a) (w 0x1cbc4abc15d0589 0x2cb242cc5c910b2 0x88c0b782b50332 0xfbc4ed8530975b))) (q (q (w 0xb742984baf8596 0x16dc2c8841d13b6 0x1e140358779175e 0x2eb40b481cb0afa) (w 0x13141b984310ef6 0x17ac38c8869098e 0x1dfc3ae85fb092e 0x5240b181570096)) (q (w 0x88c2d08299058a 0x21643a285c90b8e 0x1dfc5cb872e90b3 0x1c2c3bc866306fa) (w 0xdcc29882c905f6 0x1e0c2a985f90ade 0x1ca25cbc50b0f0a 0x1df42ec8777174e))))) (q (q (q (q (w 0x2e9e2ea87830bae 0x17e45d382b30eb9 0x2e9e2ea87830aa6 0x22bc25d89db0ef1) (w 0x1c5c3738b97174e 0x1e142fc85530bd2 0x175c3be81690532 0x19525cbc5d50f06)) (q (w 0x122c3bd85eb112e 0x1dfc3bc87130bf6 0xdcc4aa89050096 0x286c28f857d0f02) (w 0x16443be8783172e 0xa642eb85d50b5a 0x225e2e381cb0b42 0x1c2a50dc2670de1))) (q (q (w 0x2e5e4d782ed068a 0x1c925d3c2670489 0x2aba412c4df104a 0x10dc3a44aaf876e) (w 0x10dc3a34bad8f4a 0x8c20447478f26 0xc0429a4baf800a 0x2ece13e886e9763)) (q (w 0x74a5dac1cb1181 0xb0c20f823f0386 0x1dec162825f02de 0xfb44ee8789086e) (w 0x2ecc3a282cf07ee 0x2ede21384d712b2 0x2dbc5dcc47d0839 0x5bc21b82b30ef6)))) (q (q (q (w 0xb0c133825f0f12 0xbdc3a28427058a 0x109c26d84d7176e 0x99c1624bb79766) (w 0x10bc21b87509777 0x1d6c21887d6977b 0x11043a64bbf977a 0x11043a24bc18f6e)) (q (w 0x2eec3c4877f1787 0xb125dbcbb3176e 0x2ecc5db8bc584c6 0x165c0538200976f) (w 0xc044e645978432 0xeaa5e3c4d5173a 0x13545e4c2cb059a 0x1f025e5c18f1282))) (q (q (w 0x91a5e6cbbf1782 0x2f4620f8bcf8b2e 0x10c5e9c03d03ad 0x354069800b17ab) (w 0x1dec13389dd17a2 0x109c22084310f12 0x230a5ebc7450efe 0x4a25ecc2470146)) (q (w 0x2f6404e80d9000a 0x10dc3c4826713ba 0x2f663a284270ef6 0x1fb43f988bd09ed) (w 0x21542b782d10dc2 0x215628687830aa6 0x4a406980a5083d 0x2f5c0ad8bd917aa)))))) (q (q (q (q (q (w 0x2edc5d9827d084e 0x2f66069800a97af 0x29025edc41f1342 0xf44005818301aa) (w 0x1e125edcbdb079e 0x22f45ce814f0a1a 0x1e042ed847d11de 0x108c52082d1030a)) (q (w 0xeb45ed80090f12 0x2f761e78787078a 0x2e741b988550f09 0xf142ed847d09aa) (w 0x21560b881850f02 0x2aa25efc8670bd1 0x1e1437a850d0aa6 0x13545ce858706e6))) (q (q (w 0x11f44778783117a 0xeb43c485f10bb6 0x128c3c04aa98f0e 0x2f7420d88551552) (w 0x1e242f883cf078a 0xc9424244a384fa 0xdf44294325893e 0x1e1445e850d0aa6)) (q (w 0xb742bf87810ef2 0xb4417b82e105f6 0x211424248558f06 0x176c42a82cf093a) (w 0x1cbc3c483250bae 0xca4242484582c6 0x21541678713093a 0x21140c285d70bb6)))) (q (q (q (w 0x2f6c251841d064a 0x1dec3bf81630e5e 0x109c3c484370882 0x2edc5d985f104fa) (w 0x274a251c74517ae 0xd8c02380411166 0xb3c24e84d5090a 0x281420e832505f6)) (q (w 0x61423e8bc6864b 0xc941e28597048a 0x28144ee826717b6 0x2840c180d8864b) (w 0x165e2cb8247048a 0x13dc2ed85d71179 0xa0c5258484908b 0xa7c2f58589090e))) (q (q (w 0x176c3c38783117a 0x23c444685f10bae 0x1e0442286c70daa 0x230a42ac171030a) (w 0x21541258245013e 0x56c3ae83250b2e 0x27742d0826704fa 0x1c4a192ca050a16)) (q (w 0xb1a2cbc41d05f6 0x1a4429f85eb067e 0x162404b828304fe 0x1b1c36a88f1111a) (w 0x6143c088bd09ee 0x1e1c3c1824502e2 0x34c2eb85db1186 0x10c421c877b17a2))))) (q (q (q (q (w 0x142c192877f087e 0x99c4ee8a050b42 0x9f421387450946 0x2f5c5db8bb30be2) (w 0x27bc27b427f88d2 0x1f4421887548507 0xafc489816e867f 0xe1c42c872e8947)) (q (w 0x72c0b74691898e 0x1e1429586c78afa 0x21a426383730d22 0xa6411185eb0e32) (w 0x16840a4848b057e 0x215601f81d28d23 0x281413386910efd 0x1dfc220878913ba))) (q (q (w 0x1a463be8745084e 0x1dc2ac82ef06bd 0xdf458f89bf03be 0xc7242cc5f30be2) (w 0x15d42a981df071a 0x243a18ec5f1137e 0xbcc03f867d0aa6 0x22642138859063a)) (q (w 0x17ac38b86e70e1e 0x16b4118431d8be2 0xad40e5857d12aa 0x1e1415f851f0446) (w 0x13c05783e5063a 0x286423b8051009a 0x18cc350813b0272 0xa7c2f5871b0e1e)))) (q (q (q (w 0x17cc2f8827d0922 0x142c2d0875d022e 0x91404f8200863b 0xc74502438d8496) (w 0x1d140a4842713ba 0x58c397815b0efa 0x17cc5d9827f0d22 0x5ba18ecbb70be2)) (q (w 0x22ce1c6885982f6 0x14402789f70b81 0x1ffc09c813b01da 0x19a438d87150c66) (w 0x1e2421d844311de 0x1bc097836c9187 0x1ca43bc83c7061a 0x139c2a9870d0b3e))) (q (q (w 0x230c3c385d50f06 0x10dc3bd85f30be2 0x45c248829f0f12 0x13c35d85c093df) (w 0x4ec47780ed00a2 0x18cc3ff87870272 0x15ac38d87150baa 0x1e1446089b913b2)) (q (w 0x614005878113de 0x91c12280d501a6 0x10ec0a482bf042a 0x58c3978491053e) (w 0x56c3ae8117084e 0x1e2421b877b0efa 0x9fc3488745063a 0x17c42f98bb3176e))))))) (q (q (q (q (q (q (w 0x80e101816d02d6 0x80c4ecc223057d 0x2c5c1e08a188407 0xc4431986a1058e) (w 0x248c394871b0e1e 0x1e1c2ea87830aa6 0xa7c24885f30be2 0x2bc0f48210858f)) (q (w 0x19a4461871b04b6 0x45c2f882c711de 0x1e2421d8443086e 0x23021e0c29f0922) (w 0x70c0e581d3030a 0xafc15a88c382d2 0xc7410183c10f0a 0x58c39787450292))) (q (q (w 0x2ecc348815b0eba 0x2edc13e85f10be6 0x1ca101c27f0efa 0x7640e988b70352) (w 0x1de218eca49030a 0x6c4f7c00b00de 0x75c0e98313150a 0x71c3c185e10e52)) (q (w 0xc744568b3d0aa2 0x52421383c10f0a 0x56c3ae81630e5e 0x97c131816f0efa) (w 0x99c3c484370ef6 0x9fc34887450406 0x17c42f98bb3176e 0x284423c420384fa)))) (q (q (q (w 0x17cc44c86a106b6 0xc76181802c84ff 0xb121e0c6f7114d 0x108c3bd46918dee) (w 0x28143c4842f1423 0xf043bf830905fa 0x21bc34880fb084e 0xb217ec20304fa)) (q (w 0xbf4125817b0306 0x1a440ae86f701f6 0x3ee13e886f0406 0x1e24217841f0ef5) (w 0x2f41f883fb13ba 0x2f621382470216 0x72c2f586170af9 0xa6411182b5092e))) (q (q (w 0xbf62d0875d057e 0xfc62d0829910c5 0x5a44804617857e 0x1e141c3861690c7) (w 0x10bc3c489dd05fa 0x3ec05e80d10ef6 0x5740a9872f0eba 0xf043bf86910292)) (q (w 0x1bdc2f985f1084e 0x2f613e886f0406 0x1cbc3ae83871475 0x3ee0a4815d02a6) (w 0x762101c06f11b5 0xee443543c190aa 0x17543c346178592 0x173c1fa8a6c8d23))))) (q (q (q (q (w 0x227242ac5d311aa 0x1df41d681170626 0x21ea44ec5d70b3e 0x1a7420880bf018e) (w 0x227445e84f50d9a 0xd1c4d7877905ae 0x15f43ae850b0b8e 0x109c5ab815b109e)) (q (w 0x1d1449f839b08ba 0x139c226877b08c2 0xe3243dc7810f06 0x2cb4437489d95a2) (w 0x2a9c2c648db913a 0x762480c3b71556 0x14ac46a4a3b8332 0x107417d85d29493))) (q (q (w 0x5bc0d38b2a9497 0x29b615f826304be 0x2a9e26c8445025d 0x24c2554c93b09b5) (w 0x105c4c94ad18896 0x11fe052847e882f 0x2f024c9c15315e1 0x17e44954af1977a)) (q (w 0x51615681449257 0x248a334c5f70cd1 0x12e45554b1f8bf2 0x2cae0d581d69557) (w 0x19525aac0d516a9 0xbfc51946558976 0x258625b89609467 0x292a035c60100d5)))) (q (q (q (w 0xb341104a4b88a2 0x198e30086628443 0x184a393c4bb0e4d 0x5a459e46138be2) (w 0x29260b48a48967b 0x25a2415c5fd1055 0x17e44df49698bee 0x1ba616486e8937f)) (q (w 0x274238ec6010e39 0x180407d49d18bfe 0x27c625e89f081f7 0xbf2487c5f9121d) (w 0x1c06e42fd8b92 0x114453c40db81b6 0x1ae25b806a81bb 0x2e7a228c5fd141d))) (q (q (w 0x55c4fa45c9842a 0x1c7625b871c93eb 0x28fa356c4bb0d59 0x12f41b04a0f8bf6) (w 0x28fe25c8aae86c3 0x8240f680370ca5 0x11d42398093018a 0xedc555858d0b0e)) (q (w 0x29020f6c5f309be 0x4a2104c86f0306 0x1562094c005000e 0xedc57146538932) (w 0x2b8e26f84f6955f 0x2bd25dbc8d1057d 0x1b1a011c02309fe 0xb14161894f04c6)))))) (q (q (q (q (q (w 0x13125dec3731766 0x2f06383849710d2 0x2b262f985f11591 0x71c0d94bc7853e) (w 0x2f1e05e8bc697a3 0x2f5e0e983c117a1 0x122c5edc5d70ef9 0x21a427b84c5117a)) (q (w 0x171437e87070fe6 0xafc12782670f12 0x6140bd878115e6 0x17cc2f88bd702e2) (w 0x142c13e8bb3017a 0x2f762a88bc70eba 0x5bc5f0c25f057d 0x15140e94be395e6))) (q (q (w 0x15845f1817b17cb 0x2ecc5e3875d17ba 0x15442bf8bbd0292 0xdaa5f3c3730afa) (w 0x22ac15a4be9961a 0x97c0b748ab857e 0x24fc4ee4beb84c6 0x2fbe5b78b9c97db)) (q (w 0x15140eb4bf192c6 0x2fd606c824697e7 0xc145ce85db16dd 0x6145f685330596) (w 0xad4111816b1156 0x15842af8beb057e 0x9f42be857f1766 0x2fde164856a9157)))) (q (q (q (w 0xb244dc887b0a65 0x72c15a82150ad6 0x121c388487b84fa 0xc142e28b9d0dfe) (w 0x99c29987890596 0x17c443d82bf049e 0x154428580bd0be6 0x5ec0ad875d053e)) (q (w 0x2ecc13e8bd7030a 0x1dfc0ad88ab060b 0x15f42bf8bbd17ce 0x15340eb471186e6) (w 0xafc10a82468a9b 0x23025decbeb02de 0x75c0e38913147a 0x2f9e0ec8185118a))) (q (q (w 0x22f42d083ad0b3d 0x24b427d85c30816 0x5c411d87ff0d32 0x15845eb868909ce) (w 0x13b416b88c106be 0x1c4405e85f30be2 0x17c131824f0f12 0x2ecc13e8beb17ce)) (q (w 0xb0c044857c8817 0xf040e181c700e6 0x1e0427dc18503a6 0x2fac5f387790816) (w 0xd9c284440b9766 0x71c0fd857d09d6 0x6140e9824d0356 0x1e1c1e6859e8d13))))) (q (q (q (q (w 0x1dfc35785a111de 0x17cc2f88395120a 0xc143bf43cd8f12 0x5241e6857f17ba) (w 0x139c5eb82c30476 0x1a2446085610396 0x1dec205806f0016 0x2f9c131824f0e22)) (q (w 0xc165d9827d17d6 0x241421283eb0811 0x15842bf8bd706ce 0x2c34488c1168e) (w 0x2f743bf43cd80de 0x524044857f02c6 0xe8417584228817 0x21441d446899276))) (q (q (w 0x102c5a3857f0d12 0x15840e585650586 0x2f9c18283cd1182 0x9f45d9826317d6) (w 0x98c18283cd09f6 0x2ecc13e8beb17ce 0xf36264877e860b 0x22b4205c59b0039)) (q (w 0x8240e9824d038e 0x2f9c18280070306 0x82613e8bb317d6 0x22dc182c8690799) (w 0x2242e280730e0e 0x15ec2be81490a16 0xf040e181c70586 0x82400c823f03a6)))) (q (q (q (w 0x17c41278beb17ce 0x1c445d980bd0be6 0x5ec46042098f12 0x2e9403943cd830a) (w 0x92a27dc3c103b2 0x22427d86898032 0x13ee2be83cd03b2 0x2f5a357c39500e5)) (q (w 0xb1427d81d30a8a 0x2e9613e8bb30412 0x13bc3be83bd0b0d 0xd741af80610bb6) (w 0x15fc46a83950ef2 0x1ffc2df850b0a26 0x1c3c38a88990e3e 0x17c43c388ef0bd2))) (q (q (w 0x1e0414c8789017a 0x1dfc0b1872f030a 0x15440a485f3141e 0x5ec5f1875d09f6) (w 0x2ecc15f88c3174a 0x17c10482c50e22 0xd2c2ea856a80c3 0x144e5fb8532877b)) (q (w 0x1dfc0c2857f1156 0x15440a485f3141e 0x5ec5f1875d09f6 0x2ecc15f88c3174a) (w 0x283e10482c50e22 0x15ac1de806117e5 0x230c27d8a0f0696 0x2ecc10482c5057e)))))))) (q (q (q (q (q (q (q (w 0x1cc01e832480c3 0x236c251877d0306 0x14ac28f82230462 0xe5426985d30ba2) (w 0xafc162816102c6 0x8265d9806104ce 0x116c45e88330a9d 0xfc428589dd09ee)) (q (w 0x5942bd878109d2 0x5c40c280890eba 0x2f9c15981cb0386 0xafc13e88b3071a) (w 0x1dfc26486b10fe6 0x1c442f880bd0412 0x99c16281490be6 0x1dea118cbb300c2))) (q (q (w 0x6c416b800b01a6 0x13dc0eb8779117a 0x1e04044839909f2 0x142c28f817102ca) (w 0x173c122801f01fe 0x8541588bbd13ba 0x8c40b5816d0446 0x1dfc26486b10fe6)) (q (w 0x2f42f985f10412 0xb140a482bf0e22 0x8265d9806104ce 0x2f1c3bf88ab10f5) (w 0x15440e58be30eba 0x15fc2be852b0a3e 0xb140a482bf0be6 0x8c65d9806104ce)))) (q (q (q (w 0x174452c88970569 0x99c0ad84d30ba6 0x7ec16b89ee864b 0x115427c82470ef6) (w 0x5940b8818301fe 0x70c4ee808903a6 0x5bc3c082fd17ce 0x142c295851f15e6)) (q (w 0x1dfc26486b10fe6 0xafc1188209064a 0x1c442f880bd04fa 0x99c16281490be6) (w 0x23e217ecbb300c2 0x17c42bd85cf0aa2 0x167c2eb8416877b 0x9140b884f709ba))) (q (q (w 0x88c10a8a59177a 0x147c17e878102da 0x22341de850b0a56 0x132435886b30fe6) (w 0x8c410483250efe 0xb1415f81490532 0x17c4388806104ce 0x2ecc05e827d0be6)) (q (w 0x914344864080c3 0x7641e082098496 0x17cc2f888608463 0x1e0c055877c85fb) (w 0x2bcc3ae85d50bae 0xafc118818502f6 0x2c7a055cbb304ce 0xef63598325911a))))) (q (q (q (q (w 0x273a1f8c1851719 0x8c41f881850446 0x1840558267147a 0x17cc45240ab9766) (w 0x128e2a584ea88b7 0x13ee2818a250a69 0x2fac0d5859b09d5 0x92c126826309f6)) (q (w 0x74c5d980ab00c2 0x142c16888b08a6b 0x1ffc34c85c50822 0x1e0c2a9853f0dae) (w 0x1dec27d81ab09ba 0x97c3c2878902de 0x914069824f04c6 0x2fc00c86410016))) (q (q (w 0x74c1e0819f0a6a 0x2f42f985f103b2 0x14d605580611766 0x139c0d58beb0411) (w 0x1c461e081d303b2 0x2f6a419c26302dd 0x1bf444c835d0626 0x1de4286837d0b8a)) (q (w 0x1e143c487810f06 0x17c403480710e5e 0x2ac03080bd0be6 0x2fac0d5800b00be) (w 0x20e2430c24f1766 0x1e0c2dc8b2907ee 0x6ac0e181c50b42 0x1e240b787810b3e)))) (q (q (q (w 0x27405080990f0a 0x97c43081fb049a 0x184118824f04c6 0xf040e981d90156) (w 0x2665d985350e22 0x1bf436985530a7d 0x22f43c1850d0b8a 0x17c43c287890f02)) (q (w 0x93c0558061017a 0x74c0cf85350356 0x98c12f816f0132 0x7645d982091766) (w 0x58c39740998782 0x8261bc837d0efe 0x23a118c4871199 0xb0c21181c90896))) (q (q (w 0xde41be877f0e5e 0x2c142a7453586e6 0x11142a9878312fe 0xb0c21181c30896) (w 0x6ac0e6454f8aa2 0x154c57980570f06 0x1324397814d0eba 0x15442a7877f1082)) (q (w 0xb5c3bd85350ade 0x1b9c05e85f30be2 0x137438388690e0a 0x1fcc27c82d109ee) (w 0x1e2428681710dfa 0x1e0403087850156 0x1bdc3a2823f030a 0x2640bd825f02de)))))) (q (q (q (q (q (w 0x6ac3c140579766 0x1cbc03681d70aa6 0x1e1405e85f31082 0x1944309453580c2) (w 0x1df4397849103be 0x211416a875d00da 0x1dec14c8af31226 0x14d43bf854f0586)) (q (w 0x1c1437385750ade 0x13dc26e870710d2 0x1bf43f984f905a2 0x1bdc3a2823f02e2) (w 0x1de40bd825f02de 0x1e1428685c500ae 0x2640c2878100c2 0x1e2405e85f11766))) (q (q (w 0x2dc454045358156 0xdac26d8af30902 0x2322a7c2c309b2 0x1cbc03681d7038a) (w 0xdcc2a7877f1082 0x5bc02b87790a6a 0x17cc37b825f0e8a 0xb44383886902f6)) (q (w 0x171437e87f309f2 0x14340b880bd0be2 0x1843c280ab0f12 0x2ecc04c81850f02) (w 0x139202bc9ab058a 0x1ffc4048205041a 0x17c440c408d8d6a 0x1d144fc8804840b)))) (q (q (q (w 0x2bcc0ad81530efe 0x1e240a4817b0be6 0x2640c287810156 0x1e1402b82091766) (w 0x64432844e580c2 0x22e42ba85c505a6 0x1ad43f986e70ffe 0x27444b086b10d6e)) (q (w 0x2f42f985f10992 0x1e24286814902e2 0x2640c287810156 0x1e1402b82091766) (w 0x1674100453580c2 0x2412382bf042a 0x6a402a81cc8a9f 0x15612f82bb02de))) (q (q (w 0x154102893b143d 0x9f42a8854f049e 0x15c0bd8171017a 0x1e0405587890a1a) (w 0x1843c28099030a 0x257c3be40559766 0xa6410a8201079e 0x17141278247057e)) (q (w 0x1b8c372888d0ffe 0x17c449380550ade 0x14340c180bd04fa 0x6143c080ab0f12) (w 0x1e1402b82090132 0x2ecc272875d00c2 0x243bc85350efe 0x9fc189878280ab))))) (q (q (q (q (w 0xf1c3be8981022e 0x23bc3c3427f879e 0x167c20b827e879f 0x13742d083cf0bae) (w 0x1fcc3ff84f71012 0x5c405e86e10dca 0x1e0405587890a1a 0x1e1402b8209030a)) (q (w 0x904272875d00c2 0x135213fc0991766 0xb2c16683ed0756 0x2e2402081d68a9f) (w 0x15442a987830362 0x2402a827f0ade 0x2ac3c4850d0be2 0x2ecc04c81850f02))) (q (q (w 0x1843c280570412 0x123c18740558ef2 0xb6435084791432 0x171410286fd05a6) (w 0x91c3be824f022e 0x249c1d680a707a2 0x154005809101a6 0x5c405e85f30be2)) (q (w 0x2ac3c4850d0306 0x2ecc04c81850f02 0x13943ae80610f0a 0xcc30540558ef2) (w 0x1a340b3835b06be 0x1b3406080c504b6 0x116c10281dd03be 0x1dec16b82171172)))) (q (q (q (w 0x58c3a2872f00aa 0x82429a877f02c2 0x2f42f985f10ef2 0x1e24286805702e2) (w 0x2640c287810156 0xce03087851766 0x124402acbdb0f0d 0x2c54404813d11de)) (q (w 0x31407286330dfa 0x116c36787f30182 0x97428680bd1172 0x20da060c78904b6) (w 0x19442b7857106fe 0x1b8437e88090b52 0x2862062c50d0be2 0x1ca41888319075e))) (q (q (w 0x17543be87830922 0x23bc3288787108a 0x1e2428685f30be2 0x17a432985ea81cb) (w 0x39440486ff111a 0xb5406286a10fe6 0xafc14c80c105b6 0x17c4127825d04b6)) (q (w 0x1e140a48171017a 0x1e04055878900c2 0x1d145d98099030a 0x1d740b1872f02c2) (w 0x1df2060c05702b6 0x1e0c24880c58bb6 0x39414f8b290c26 0x1a8410282d505b6))))))) (q (q (q (q (q (w 0x17c42e286fd0fe6 0x3963c4850d017a 0x1c1407281df0c6d 0x1cbc3ae80c10b8a) (w 0x5840b1815b0e8a 0x15c0b880bd0be2 0x1e0405587890a1a 0x1e145d98099030a)) (q (w 0x1b41b740c180c2 0x85e1b9872f01cb 0xb4443484c9095e 0x17c42e282050e0e) (w 0x14340a480bd0be6 0x12bc168821684ff 0x1fcc43488b90992 0x17cc2f886fd0e0e))) (q (q (w 0x23459b4217817a 0x13142a9855b0d62 0x17c414f8497178e 0xb4e28680bd0be6) (w 0x1b9c0ae881d0ae9 0x18e40c886b70e8a 0x85c24b82d3098a 0x52405e85f30be2)) (q (w 0x194210bc27f0a1a 0x1b9c45c856f05aa 0x274435886b70fe6 0x1d141c3884104ba) (w 0x1d740ab81530e5e 0x3043bf827f042e 0x5c405e85f30be2 0x1e2428680570292)))) (q (q (q (w 0x2640c287810156 0xcc03087851766 0x154c2f2808c8183 0x13dc2ba856f03ba) (w 0x1ac435b87f30dce 0xe1c420825d13a2 0x55c0a9872f0e8a 0x17cc2f882170eba)) (q (w 0x2362868149017a 0xb1c2f6838511ed 0x1e0c3be85530922 0x16a41e785d50bae) (w 0x14340a485f111de 0x1cbc0b087450182 0xa640ad875d02c6 0xcc046877f057e))) (q (q (w 0x1e245d981850f02 0x15c03087850156 0x306127809902e2 0x17ac2f484911755) (w 0x17c440486ff111a 0x124458f4217817a 0xa640608216858f 0x1dfc0ad82bf0eba)) (q (w 0x15c0b8824f011a 0x6143c080ab0f12 0x2ecc03087850132 0xb1c3be408d8066) (w 0xf3c2ea85d70f06 0x56c3ae829f042e 0x9fc37f877f111a 0x1434019808d0b8a))))) (q (q (q (q (w 0x15c3c287890f02 0x17c404c8171030a 0x2ac0308bb3017a 0x3dc03d813c8067) (w 0x186368851c80af 0x2982046cb150279 0xdf43d54099891a 0x86412340ab8e72)) (q (w 0x2bcc16040bd8b9e 0x14342e787888183 0xa7c33442178a16 0xb1e2ed87cc84ff) (w 0xb4e3ee850d0fd5 0x139a16acb330a11 0x168c3df42d98baa 0xebe1898542861f))) (q (q (w 0x26222dc5b10b3d 0x167a04cc5f30be2 0x1abc3bf448f8b42 0x12442bf8b730112) (w 0x47c3fe875d0a16 0x614005877d0f02 0xf42ec85df02e2 0x2f9c53681d30036)) (q (w 0xaec1338745034e 0x1ddc12786f717d6 0xa3412144e58066 0xa9c0b7817b03a6) (w 0x139428ec2bf0de2 0xafa29ac0330eee 0x150e0198777165a 0x16c60cc85dd11a9)))) (q (q (w 0x1bc4153816f0a86 0x150e0198777057e 0x1943bc889b0e5d 0x17c0198777117e) (w 0x234442e81d28b73 0x11045b1460b834e 0x17643c3878911de 0x1ddc2ef877d0916)) (q (w 0xd9c03946138066 0x75c04485010b72 0x74c2bf82750312 0x184c5ab81a70c16) (w 0x177c275877d0916 0x1d1412781490bb2 0x1ddc2ee87830dee 0x2dcc77f0066))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(6,465561775529095293003344236878575050547270),(10,125730867955240634914242567),(14,127008760782983),(17,128106460790951),(20,25390246351217788077613065),(24,25390246441280434306392070),(25,516155),(36,68010231737543660301041803),(37,1835103),(41,6383294111765882896523),(42,933978),(43,3167086949730206889318536343312767618132377617),(48,36271648864101102147436584),(51,113809252556943),(53,12987016787981905813536),(70,386576056161210955100556771191501174743046),(71,62871522074282909435568268),(75,916177787583101432530488442964),(76,240187873930720264126225162266),(85,8265069165717538734161),(89,75264561576132710451806408),(92,13688060625574446301264),(94,9187523484988258820246),(96,101166345355421),(98,1925210),(101,9039918025895102906524),(109,117659959230615),(110,9187568539678377894089),(114,114363102445713),(125,12987232991551754608734),(146,13651113095330338922551),(148,102265051635847),(150,12550283373),(151,123709286916303),(160,8154433759264942268552),(162,8117409665079062012051),(167,35063091988392191936053318),(179,222104838832168),(199,1121529363693281496),(202,127243279689435022388150280),(206,69521130730622217492938886),(209,13892731023),(223,33853944816845430664527933),(224,130870204740245898366631948),(246,276898478962457506218146157910980581873302523649376281),(254,837769598262837394),(257,13960339595),(258,299612925378797641322641948710),(260,88518270001231),(261,7708226808319567020413126003294265),(264,130870499888155476302905364),(267,1098979471732318311),(272,1013423729370775712),(275,874022241984781910905847275549),(276,930969599633468175430514532391),(280,123705796304977),(292,4908912642396202648349303235002568),(319,14020070494802264154141),(320,4169446102999400841278),(321,1715928639545819174),(347,18136064257745605194104854),(348,217707530633270),(355,136355213410394),(361,9150675058121249792105),(362,8523413693231168536710),(364,16309338339),(382,35062427833525951571165213),(386,129665558871526436122525728),(389,8892371093803075444872),(391,1089988765688963158),(394,1121520016703504534),(398,941344690761965702),(402,1878063174201868348),(411,1630361895557636173),(415,8634085116382599127127),(416,128452353245149422426865676),(424,995390085313699978),(432,284757342233196325944452268046),(443,871548476862227118711013711904),(449,287236849531992826346637746214),(454,8929061902373466046630),(456,1085485721589465289),(457,38386042693122816755359914631568482326),(471,13355924648408021327914),(474,36574249208859034189791288),(476,123709622419609),(478,1589832798050156604),(479,103915392925853),(480,1360011),(481,1067481768373346442),(486,1117025214578221223),(487,16644980853),(504,9187577558970179969191),(514,36574249222369283047620663),(516,972895730300936330),(517,1094501715057696903),(523,119861331779735),(532,1824024375511933004),(537,114363101438023),(547,74962293200719308041879755),(548,118211795427475),(552,14020070494803673833564),(553,123159999938618),(557,8966135550450710519986),(561,136903761952921),(575,133055739748507),(583,1094498968359288949),(593,16242204843),(594,316946805790553202895824076832),(598,123160135155868),(599,106389641527148872540094481),(602,83022926962826),(607,15052975561944064507982),(613,255045269358192319330250965014),(626,1085469227304099903),(637,9150666051479267508390),(649,74962145626768368505028776),(650,13208413748962376736809),(654,102816686727318),(666,1085468126315987007),(668,567652471836961079992657672206893076668498),(673,16174743615),(678,15772246158),(679,72543851184605551442641040),(684,4169455099202062680104),(686,36574249303445074409619530),(689,1058470171139219629),(699,131957033476281),(700,8892375600151817486536),(706,63145348290971401981518527232611934237),(715,8597218685024632193230),(728,1085470326077595815),(732,72846045606392427082465343),(740,1482931),(762,237503102304318),(769,213856219643910),(770,14057252220474607173720),(771,216055242899462),(772,127242025229758921382625287),(773,596757525764461394216409563270),(774,224851335921670),(775,224853617901608),(776,1053944578929967242),(777,9150021944362167173145),(778,299616552599090951114170499154),(779,1085491218744606873),(780,3547451),(781,15237533085669964701778),(782,213308745809960),(783,167679013257256),(785,3514641),(786,3547409),(788,3514649),(789,3547417),(792,3514653),(793,3547421),(794,218256548134952),(797,2140056523923073073162),(798,21270000976831531061399413917523427383),(799,3350823),(800,98416425255046),(801,222656742391880),(802,3350827),(803,2140020494574620327942),(804,136355079839911),(805,436899197540089888),(806,972895730972352647),(808,4464639049123836264488),(810,100949254004974105169363023),(811,3023159),(812,1630414672786972770),(813,3449143),(814,13023977843318680387640),(815,3547447),(816,3383611),(817,13577312603838975057999),(820,1711434386572542012),(822,2842959),(823,74962293200719307437859016),(824,74962293200719307437867208),(825,3099395317538511470598),(826,11584965139944509423645),(827,132505983910093),(828,1085491219751633101),(829,224306009833544),(830,32039633624114613744893962),(831,1040449725315334286),(833,190773858123838),(834,2596428236361126785952045410631750),(835,14630527069),(836,828762947891355783),(837,3481935),(838,3514703),(839,3187027),(840,1925234),(841,1507361),(842,3383639),(844,3449175),(846,3514711),(848,3383643),(849,3416411),(852,3514715),(854,38689574245281106435366974),(860,316945294633278684609959657504),(861,36573880323514957748928556),(862,14020102020550418202669),(863,38689795673765634493628464),(866,12550520971),(867,1085481872090628264),(868,1121523315976249510),(869,94904919870141509616984090),(873,3383659),(874,3416427),(876,3481963),(878,69521315274641193637101768),(879,36574249204354884806565913),(883,3481969),(884,8486488679886492393677),(887,121510196510920),(888,12550865069),(889,3449203),(891,12416393279),(893,15975159621799385645078),(896,2454451368833296749100607679684633),(897,70730683825120790760251596),(901,8634058125577939419334),(902,279806791038781414021211324442),(905,8486475169637500305608),(910,4169401060405654708286),(911,3383667),(912,4722852923312622256188),(913,230906032537662),(914,233105055793214),(915,316947410474810426097557692478),(916,38689611147776452572176413),(925,8855473062466563088465),(931,9150404799260976144438),(984,1080977166776803345),(1014,1094495120471548102),(1015,14832836817),(1016,3121495),(1017,3383655),(1018,9150621011627119288416),(1019,9150621011629736509529),(1020,9150666047626010296409),(1021,129206509478033),(1023,3449209),(1024,10469482555),(1025,2596448045819348736855267885908000),(1027,2596448045819348736853068325781536),(1028,13872496542763753201752),(1029,227057741840446),(1030,3088695),(1031,115154907229775632706363448),(1032,38689094494810157191938074),(1033,38690090862203211029659704),(1034,38689205319407381120532512),(1035,38689205319405182097276960),(1036,316949223900487379383126261798),(1037,36574286196931022469922886),(1038,79172421296209),(1039,131951059804241),(1040,3099395317540793450536),(1041,3481959),(1042,316947410622438425180156444710),(1043,1697913690944749606),(1044,207266532540478),(1045,36574286196931022201487422),(1046,15200693644017212915768),(1047,9150666051479267770566),(1048,134704336044232),(1049,101717107966124),(1050,977397681265098894),(1053,235304079048766),(1054,38689094494807957900247062),(1055,15771983930),(1057,968386083359498375),(1059,9187573055923462799573),(1060,936862535705477259),(1061,136355885252793),(1062,1711434386102509621),(1063,16175136973),(1064,118211527385238),(1065,316946806196426614562297086022),(1066,9187564046525251649708),(1067,837771247731761298),(1068,100617394946215),(1069,136905372827879),(1071,127558852821175),(1073,837770697841647772),(1074,1085491219751624864),(1075,3121523),(1076,3514721),(1077,1085491219751575712),(1078,14630510679),(1079,12483739711),(1080,120407060603014),(1081,2892123),(1082,2842939),(1083,102814874558598),(1084,316947713149000699972029997085),(1086,1013431426891784399),(1087,1040449725382910154),(1088,15503646890),(1089,14362984543),(1090,11611144349),(1091,8966158070098450620623),(1092,11610996875),(1093,2892119),(1094,3416445),(1095,986407080079573139),(1096,213310893555784),(1097,15772115110),(1098,579422437386256546727319519370),(1100,3383631),(1102,8929075413172348158118),(1103,1508763056686546982),(1104,16644833409),(1105,12550070355),(1107,15101001881),(1108,15100993689),(1110,1117025214578606253),(1111,14631485535),(1112,127558852591799),(1114,8929260079443331440723),(1115,1085491219147366566),(1116,13208413754460270542886),(1117,128650578813027),(1118,133056611278947),(1119,13893066891),(1120,1117025214578606248),(1121,1117025211424104621),(1122,12282306702),(1123,132505715474633),(1124,16175014089),(1125,123159933321309),(1127,316949224232551299505336221752),(1128,1116994424628682904),(1129,8634058125027579117706),(1130,132506856521900),(1131,1085496165473288361),(1132,127005942538390),(1134,968391031765778567),(1135,1040455773166624934),(1136,851282596570955932),(1137,1697927436048367676),(1138,1697927436048367708),(1139,38690090862210908685041720),(1140,207996898846960310638977564681),(1141,1918659564040838266886),(1142,13872496542762679066649),(1143,16643956851),(1144,3416435),(1145,13651113095330943262802),(1146,316949224343263289145656016946),(1149,299616552599009877521898815513),(1150,1666398390298755122),(1151,13651113095329265180727),(1152,284755831186615783449415794710),(1153,102266930798748),(1154,132505379938511),(1155,5050919226832315711663304863244487),(1156,3121467),(1157,2454451367624149555046293497446417),(1158,113643491664804369251631160),(1159,75263602093174969743147056),(1160,267427390867306544109615136794),(1161,12684992654),(1162,1103514963975757970),(1163,12617965737),(1164,132506722107501),(1165,34457559077345613054541842),(1166,27204004159657838006304786),(1167,1085491220020134095),(1168,8006823787224095662220),(1169,14020102018901151023164),(1170,8302003222551797006486),(1171,8486470663288824971398),(1172,1013428127551529110),(1173,1657386792460615728),(1174,3449191),(1175,1040449725315760270),(1176,1013431426891849928),(1177,121510599164104),(1178,995413729243439254),(1179,13208386729563971436582),(1180,8671005660219488985293),(1181,123709622509772),(1182,968389382498336903),(1183,136904298930380),(1184,1121529363693240532),(1185,123709890977992),(1186,113643749955257344492765209),(1187,9187577558973267247304),(1188,1914089222441615402),(1189,15906218144),(1190,1085491219147604166),(1191,1482912),(1192,5679292589441038684265956960772106),(1193,8302007728900605739158),(1194,132506252378321),(1195,12349284497),(1196,123709555318944),(1197,9150598488137598763160),(1198,123709823721632),(1201,1058466322915647686),(1202,136905573990569),(1203,123709823754385),(1204,4464630031477811691576),(1205,38689205319407381657403424),(1206,38689094629935189986885658),(1207,9150666051477522112583),(1208,8855450584058294812829),(1209,130307833176236),(1210,1878064824006098994),(1211,1630365194696540234),(1212,136905372786896),(1213,103366442328217),(1214,16174940265),(1216,129206845071506),(1217,1040449725517127830),(1218,114363102093451),(1219,11409776786),(1220,13577312604388730871887),(1221,1085494518957400233),(1222,871548477747684348347361263641),(1223,228707009282110),(1224,38689205319405180889071645),(1225,12147990681),(1226,102816686514329),(1227,209465555796030),(1228,4722888959806357078078),(1229,123709823844433),(1230,9187577559523492823249),(1231,38689094494809606832078874),(1232,118761685926023),(1233,113813010128967),(1234,114363102478471),(1235,93695994050526330485137446),(1236,123708816728209),(1238,118211594469465),(1239,8486466158589753508040),(1240,75264635363109005894017224),(1241,1121520017039089872),(1242,123709823778905),(1243,70428415445186744212054163),(1244,130307229155533),(1245,13208413754460270772294),(1246,950360688727310483),(1247,4280153591239116816464),(1248,8560329705974331457736),(1249,13577853047339735679056),(1250,1121530463808970968),(1251,124524082223690521716064288),(1252,16711418009),(1253,616567893005251421379734683830),(1254,1080992019110232231),(1255,75264561576132708304060583),(1256,299616552193190518950048956448),(1257,75264118786712700272099528),(1258,499769),(1259,123709354016928),(1260,16443179189),(1261,1040450275608510671),(1262,136905573990583),(1263,977399330801049742),(1264,511836192119654995928174046706467483344918),(1265,1094492920239800467),(1266,9187573055923462873301),(1267,136905372786893),(1268,316946806159533126414877982790),(1269,1310781),(1270,12323321309246243070026),(1272,2170475350252355925755882562535503),(1273,113643749955257345633607705),(1274,12550643857),(1275,299615645535660739433752592428),(1276,1540153),(1277,56826413423925238221193362),(1278,12550774944),(1279,75264524642109967228846280),(1280,118761684885527),(1281,8539511002563154806072669454614550),(1282,136904768684215),(1283,118211594076231),(1284,127008760471591),(1285,16174129233),(1286,1878071421143187548),(1288,118760544583766),(1289,856719797112265680849350508615),(1290,8929206035155875692742),(1291,1085494518957662409),(1292,104575551798932480008347677),(1293,136901748514989),(1294,12349317265),(1296,1540129),(1297,534854176828931903333271257224),(1299,1040450275608019079),(1300,1089975025887764626),(1301,1085491220020101280),(1302,15101034653),(1303,11342708889),(1304,1085491220020125856),(1305,1089990971021205705),(1306,8929264583050610270409),(1307,132506654998729),(1308,1094477526137757862),(1309,15637749902),(1310,16711647415),(1311,34760011924705551143452694),(1312,8929061901822569136274),(1313,136905574121529),(1314,1121528814004502732),(1315,136903762043084),(1316,136905372811433),(1317,1121514518809747640),(1318,9187568552323835470040),(1319,1121529364297220297),(1320,136904768684185),(1321,70428452356703584194584726),(1322,1121529362619441353),(1323,38689906390261073732845630),(1324,1121529912375042229),(1325,134706416484541),(1326,1121520016703463627),(1327,1044962121573064870),(1329,8006855317920656318642),(1330,118211594469399),(1331,1121528813467631817),(1332,123709823844509),(1333,114363102445643),(1334,103366643867802),(1335,1044962122311327951),(1336,8486479672687237652682),(1337,1121515068766748853),(1338,16174940269),(1339,871548477452536443168008413201),(1340,8929206035155875651785),(1341,936862535503929483),(1342,8523364151436311453843),(1343,108207753123015370616922210),(1344,121510599155912),(1345,1049453076279804105),(1346,1094493471136735379),(1347,9187564043225576104141),(1348,8006855317922267128010),(1349,1058460275534569670),(1350,8634058129426297249993),(1351,8892384605701536342214),(1352,132505111470253),(1353,113812742193227),(1354,121510196502728),(1355,12618469214426132832278),(1356,38690090808160015501213752),(1357,544759813907237043329574289551),(1358,13355924648406880313355),(1359,1089990971155439762),(1360,1040450275608486035),(1361,1040449725315375251),(1362,9150666051479267909830),(1363,8302025744398761451680),(1364,1013428127618662560),(1365,12618090910408166268950),(1366,8966090515553747280019),(1367,2332717292293872877564855278870554),(1368,8523391177981945307337),(1369,70730204205267426326708425),(1370,101167352037427),(1371,15975159623998677270554),(1372,128107534688406),(1373,1121530462130905249),(1374,1121520016837714127),(1375,1121523865262686420),(1376,136904768684201),(1377,134706416558269),(1378,9187568541327712256160),(1379,136904835801248),(1380,32644576194296693221752861),(1381,134706416525492),(1382,9187568547375093317812),(1383,1121523863249158325),(1384,1013431426891849943),(1385,116009685147786),(1386,4464548965033506504729),(1387,14020102016151365050397),(1388,4464621032526035189812),(1389,114363102478475),(1390,13892927633),(1391,123709890822301),(1392,1013428677374443677),(1393,13208386729564038815782),(1394,1121528813870399654),(1395,113813011087499),(1396,981904030141407378),(1397,1053944578930163850),(1398,132506923434155),(1399,132506923434150),(1400,1008923974476701785),(1401,12684951709),(1402,1049465169229701254),(1403,15503540393),(1404,101716906573977),(1405,12416549017),(1406,16174096465),(1407,8302030247448095752349),(1408,118209782145162),(1409,113809252540554),(1411,85768416796689),(1412,114363102478481),(1413,1053963823470960778),(1414,1049465171377447046),(1415,14020102020550821240892),(1416,1794106),(1417,1163303),(1418,15717511525130361974661126),(1419,703177750965524787600633831443),(1420,1794162),(1421,13651113095330943262770),(1422,136903761969247),(1423,1711429987989159996),(1424,106390194929471083826642973),(1425,1053946229137129610),(1426,15101034649),(1427,102815814008966),(1428,299616552525276953219219030072),(1429,15772000398),(1431,316949224306275218258162835485),(1432,316949224306275218258498379805),(1434,12416532649),(1436,65894427117316265315844242),(1437,100616723611783),(1438,1117025214511497389),(1439,6862891440531216744481),(1440,316945295002213565533790887965),(1441,9150287705671201398812),(1442,9150566928848098377817),(1443,9150634525731381903510),(1444,132506722246868),(1445,299615645461932319828600889361),(1446,7933045822529712865423),(1447,8264979100320718872634),(1448,100949253964441708053258310),(1449,12416524430),(1450,118209782366343),(1451,16711622828),(1452,75264155684704447117074579),(1453,968389932053233811),(1454,119857237205085),(1455,1089999760805240938),(1456,1089950282781990928),(1457,299616551934913580619765579808),(1458,8302016736649549185180),(1459,56826413423925238221193367),(1460,102816686710944),(1461,842274296932139168),(1462,1532064),(1463,121510666248348),(1464,1013429776415981724),(1466,16711491744),(1467,1532010),(1468,15704399981),(1469,1085495066095878310),(1470,7969961829223346929810),(1471,15503999111),(1472,123709286916241),(1473,1237127),(1474,12013723786),(1475,101167352037514),(1476,1062978720112394410),(1477,1080992019110371495),(1478,9187577558973266985127),(1479,8265100726655300206736),(1480,943367134171857100004504862799),(1481,128655344214185),(1482,111225898316026438285582384),(1483,4746653366473757432139193024839814),(1484,945869184734249055),(1485,132506655137993),(1486,1085491220020134100),(1487,12617949363),(1488,119853948723275),(1489,104576031423286146071388186),(1491,136901480038566),(1492,1794154),(1494,9150422813659485626426),(1495,118761685573767),(1496,1117024664621293736),(1498,9150670554526656077992),(1499,1116996073896124568),(1500,995415928669397190),(1501,16711606432),(1503,1117015863091470423),(1504,113945981302062516168556573),(1505,83571004678233),(1506,12282306720),(1508,1080981022584717456),(1509,616567288431688176168523645072),(1510,1117015867252736089),(1511,9039854957905986379926),(1512,1067481767030907018),(1513,11409776779),(1514,1269899),(1515,130307832889510),(1516,968374535333167238),(1517,1990746),(1519,1670905838284144700),(1520,12617965749),(1521,100616858042525),(1522,15906726054),(1524,70428415458710739180142726),(1525,12416639148),(1526,1121530462735007927),(1527,72846082648518057325568156),(1528,40047760296415756308813478763324555420),(1530,64684320575458384507191430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456429,get4 s2456429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b40d3898713f5 0x2d5c3094637800e 0x93c0a485b90c6e 0x1ddc15d86f70e8a) (w 0x107a2dcc77f0066 0xba4167899d07de 0x14045cd839509a6 0x15ec2bf884f09d6)) (q (w 0x74c30585d90312 0x5a40d388d10c6e 0xc4c4f642e98bba 0xe5426987790846) (w 0x179c2a8857d06e6 0x1bf437f8899111a 0x1b7c24885c10ef6 0x177c3c3877d11de))) (q (q (w 0x1ddc2f985f10bb2 0x235428587890066 0x1e0c3a2824f0eea 0x2d5c0ad875d0bba) (w 0x1bdc15d85b905d2 0x150c01987770a6a 0xb144fe8bea85d3 0xc4c509835a8a6b)) (q (w 0xdcc1ca84d30ef2 0x22342f385510afa 0x1bf437f88990d42 0x1df447784910b82) (w 0x17c42ec85df0f0e 0x1e2401987770be6 0x93c5ab88d50a16 0x1e0c37b82e901b6)))) (q (q (q (w 0x16e40ad875d0bba 0xcc3bb8b6d09ca 0x2d9c04e80d68a87 0x150c0b681a70c6e) (w 0xba437b82bb09ca 0xba6019877716da 0x5bc14885b103a5 0xba415f86f1054e)) (q (w 0x912174c0330eee 0x144c46044e582f6 0xe540b2451391aa 0xa9c0b745438732) (w 0x120448f45b18552 0xfd452d45b986d6 0x14ac51e8a050b9e 0xfd42ec85b68c17))) (q (q (w 0x18de2ee84ea8c27 0x2d8a31cc0d1048d 0x27da329c441092e 0x17c42e185c10886) (w 0x1b360cc889c8d5f 0x154c26f82830bd1 0xe142ac42838be2 0x159c02d81cc8d9f)) (q (w 0x159e1548a6c80b7 0x9c2b881950dc9 0x233a013c5f103be 0x59c3218443070a) (w 0x16ac2d48553004e 0xb4c39f87e30eb2 0x23bc2f887e70fd6 0x6142ee805b0666))))) (q (q (q (q (w 0x93c17481d302e2 0x58c0ad81b50dee 0x69c2b38bd30586 0x98c2ec816f0552) (w 0x261a013c25f04ce 0x2f4c0eb8073000e 0xb0c0b181a70ace 0x124447241958552)) (q (w 0x1dc43e585c10aa6 0x1f9c3f582d30fc6 0x12443b546d18be2 0xb4410286e38f8a) (w 0x13542138467084a 0x10cc23b4205890e 0x11443ec87c71172 0x1bf43f986a10be6))) (q (q (w 0x1b8a388c6ff111a 0x2e5a102c2050a1a 0x1c42371c4d5083e 0x24dc3f04205840a) (w 0x1bf43f982050fb6 0xb443c485f10b86 0x1b8c2138467084a 0xe2409580a50da2)) (q (w 0x16c2ef82c9059a 0x5c40c2823f0bba 0x58c0ca807103a6 0x75c0888bd302b6) (w 0xaa40d385670586 0x99c37b824f05d2 0x9e5f580270bb2 0x5ba095c18509f5)))) (q (q (q (w 0xfbc2db419583de 0x159e2d187e6840b 0x1b463b984910f99 0x2c7c09d86330e35) (w 0x1e22388c2a3009e 0x1df43a287870dbe 0x6e60dc863a8dbf 0xa9631a866b0549)) (q (w 0x122c335c5df0ef9 0x1bac43484c70e73 0x17c439783870ae6 0xba43c281490be6) (w 0x2db40ad877f02ae 0x156c151875d10de 0x6f61748785037a 0x179c0ef820f0549))) (q (q (w 0xcc2f885531256 0x1acc373888d16ee 0x17cc2f884c70d6e 0x1cbc1c381bd0292) (w 0x1d740ad877f02ae 0xba43c2886f16da 0x1d740ad877f0e72 0x19aa107c86f16da)) (q (w 0x156e43782a58922 0x168c3c946eb841e 0x1ff613a82be8e7f 0x17cc23988a30ef5) (w 0x1dec0638aaa900b 0x20de3a287750f0e 0x176440286a50d32 0x20e643785df0efa)))))) (q (q (q (q (q (w 0x1e241d982590d5d 0x11cc3a287750f0e 0x1c3c38a86a10ffe 0x20e452e83cf0bce) (w 0xd0c1a284d5084e 0x6f42f985f10666 0x584375820f0542 0x177c3be85d9061a)) (q (w 0x2db42ee87830aa6 0x2106174878510de 0x210419688bf0661 0xcb643785dd0bbe) (w 0x1dea3a3c7470f19 0x177c2ec87750dbe 0xc441a046df90de 0x10ec357837f00a2))) (q (q (w 0x1dd43c482590b86 0x1e142f887450e5e 0x2db40b0816305d2 0x1c5c38a87ff10de) (w 0x6f42f883cf0bce 0x1764375820f0542 0x1e0c2a985df0efa 0xba43c2886f0bba)) (q (w 0x24bc00e800a8683 0xba42e889b116b2 0x1bc0eb46af889a 0x1b9c4e185cc8f1b) (w 0x104c31e869b0b42 0xdb4168837309a6 0x21062f985f106e2 0x2544077843511d1)))) (q (q (q (w 0x11d409b82bf049e 0x1a5c2d2862b0d46 0x18f418883190d3e 0x17cc2f88a3f0826) (w 0x10d604880c70532 0x18f65ab81a700b5 0x1bc42e885b302dd 0x134c09783890c7a)) (q (w 0x68c21a82d106d6 0x228c063884100de 0x1bac10781310292 0x154c2ef877d065a) (w 0xba43c285dd0f06 0x1d1414c83410ffa 0x2db40b1872f02c2 0x21bc2ec87870eea))) (q (q (w 0xe2431e82be886b 0x58c10781310532 0x2db42ee88bf0682 0x2ca31ec86f05d2) (w 0x21fc4d9884187ee 0x1134174832d0c7a 0xd0421a877b01ba 0x18f643785d90bbe)) (q (w 0x26c4357806f125d 0x10d43bd80dd0c7a 0x13ac2ef832d05d2 0xd0443785dd0bb2) (w 0x6c05080d681bb 0x75c0e98423083a 0x2d5c34281a705a2 0x11345e585d10a16))))) (q (q (q (q (w 0xdf40b085f30be2 0x2db40b1872f0ef2 0xcb6174878510de 0x109c37389c31795) (w 0x17c440288390d4e 0x5840b182e90f0a 0x177c3be85d916da 0x142c4df443590de)) (q (w 0x11341968bcb0b42 0x1de41be8313086a 0x154c1a0872f01ba 0x17642ef87830efa) (w 0x1bac17487850bba 0x3764378b6d02c6 0x1e14437820916d9 0xc04541432d85d2))) (q (q (w 0x134c53843418a62 0x18f628685c0886b 0x1a160b286f7057d 0x15cc0c9861f03c1) (w 0x4b41bc85f11312 0x1b9c10782a1037a 0x2db40a4806b0d6e 0xba43c286eb10de)) (q (w 0x1a120dec0dd0efe 0x21bc5b681bd00ea 0x37410781310532 0x6f62ec886e80eb) (w 0x2d5c0b281a715b9 0x21bc5b682bf0dee 0x187c0de83ce8c3f 0x4c406e80750ef2)))) (q (q (q (w 0x1d120dec299041e 0x21a43ff80fb11da 0x6f42f387190e2a 0x17cc2f8861f0f12) (w 0xba43c2886f16da 0x1bac10781310532 0x1d43bc80dd0efe 0x1e14437812d0eea)) (q (w 0x4b4437407585d2 0xd7206ec2e90f0a 0x21ba096c5f3065a 0x191433d41bd8bba) (w 0x11d40dd83e5034a 0xcc2f9813b0272 0x85c27b41a58072 0x12442f3870f0fe6))) (q (q (w 0x22f43be83cf0b6a 0x1e042ec85df139e 0xaac0b7875d15ee 0x17c415d82a9054e) (w 0xba43c2886f16da 0x74c0b881bd01ba 0x250421388368377 0x9bc0b7805b059a)) (q (w 0x13ac0368a6f0dbe 0x65c0c486f70bb2 0x1a5409881d3057e 0x1df42488b1f0e1e) (w 0x75c03881bb0bbe 0x6f43c1886f117e 0x16e174878500ea 0x10241b98a6b1009))))))) (q (q (q (q (q (q (w 0x142c2bb80230ade 0x1c5c35086e700b6 0x17c42488b1f0e1e 0x37403a82e90f0a) (w 0xafc0e981bd0f06 0x22fc0dd85df0efa 0x2074263405b90de 0x122c58f871910d2)) (q (w 0x16c3ae815b0efe 0x75c03685df0efa 0x2db40a485f30be2 0x1d4174878510de) (w 0x1e0202dc1bd0f06 0x1dec43f853f117a 0x11dc451830d034a 0x2db40a485f308ea))) (q (q (w 0x177c3be85d90f06 0x6dc32341a590de 0xd6c2a085730022 0x226436986e7025a) (w 0x1c3c38b81150226 0x17c42488b1f0e1a 0xba43c280330be6 0xc4c19680dd00ea)) (q (w 0x6f43c1805b0ef2 0x2c7c1558b908227 0x1d740ad877f0916 0x17c42ef877d0226) (w 0x1e144378b6d0be6 0x6f43c1807505d2 0x2c5202dc05b0ef2 0x4ec09c80ad015e)))) (q (q (q (w 0x474001862e815b 0x456152875c8227 0x2b2096cb6d02b6 0x5843ae87450186) (w 0x17c4263877f02b6 0x21bc5b681490be6 0x6ee39c877e836f 0x156c3ae81bd82b6)) (q (w 0x21a42b981df036e 0x1c5c38c86330dce 0x1e145b685f10e36 0x21bc06e807505d2) (w 0x6f45b641b78eea 0x1e1458f811510de 0x6bc3c1807505d2 0x69208ac86f00b6))) (q (q (w 0x1dfc0ad875d0ab6 0xe1c1c2837f0ef2 0x1a8436983730412 0x1c6c38781b70c66) (w 0xba43c28b6d022a 0x16c0d780dd00ea 0x18cc09c41a590de 0x2b2458f80e70e36)) (q (w 0x1dfc3ae8745092e 0x1cbc0b1815702ba 0x1e145b68149034a 0x1e0c06e807505d2) (w 0x696437805b035e 0x4f4263833d0061 0x1c6c38c863310d2 0x2c7c21f843901ce))))) (q (q (q (q (w 0x1d1424b8ac90186 0x55c0ae877f0eba 0x5242f985f102c6 0x1d4174878516da) (w 0x16c0d7878301ba 0x694049877510de 0x1e042ec88bc8063 0x1dec437837310fe)) (q (w 0x19ec1f38210836f 0x15bc0ef82f50c3a 0x4f402781b70ae6 0x2db40a485f101ce) (w 0x18cc174878510de 0x3dc03e892a81cf 0x20a02bc057027a 0x2c4071867b070a))) (q (q (w 0x1de40738057026a 0x1884189831100c6 0x183430186070226 0x52401980c70186) (w 0x1d4174878516da 0x1cbc049822d045e 0x18cc31586250eea 0x14fc38b86e70e36)) (q (w 0x1b4c2a08037061a 0x67c01881150e1e 0x16c0d7878301ba 0x1dfa018c1a510de) (w 0x17cc02bc16101f6 0xba43c2886f16da 0x11bc018811a81c7 0x30c00181130c5e)))) (q (q (q (w 0x150401b80e30e8a 0x1c3c38c86d310d2 0xcc0d28093022a 0x6bc3c1819f01ba) (w 0xe3ba886f00b6 0x187422681dd121d 0x94412c82550f12 0x10344a8877b049e)) (q (w 0x1d417487850be6 0x1a74314800301ba 0x3840b287750e5e 0xc64378b6d0262) (w 0x94412a80ed0119 0x2c540ee81c0811b 0x1ec2b940938c3a 0x17c4077813d00fa))) (q (q (w 0x24a03dc6310c52 0x2bc075808103be 0xc4046807b026a 0xc5b6814908e2) (w 0x1b9c38d86310c46 0xc44301872f0e2e 0x1b4c2a0831300c6 0x1e1403a8b1f0e1e)) (q (w 0x1e0c06e819f05d2 0x1884437805b035e 0x15c2018c7750c0e 0x2c40ef867b0a36) (w 0xc440188139015a 0x18c45b681490be2 0x1b4c2a087170dce 0x1e1403a8b1f0e1e)))))) (q (q (q (q (q (w 0x1e0c06e819f05d2 0x1cbc437805b035e 0xcb449540318c1a 0x2b402881df0636) (w 0x1a0401881130276 0x2db40a480330c1a 0x150438b86e70c62 0x1d458f870f0da6)) (q (w 0x3740cf82e90f0a 0x21bc02d81af0f06 0x2c5c33540318e5e 0x1d431881490062) (w 0x4ea018c86f16da 0x254201bc037009a 0xbc417a80150456 0x1dc0b3856f0c86))) (q (q (w 0x22342f881df00fe 0x14401287170dce 0xb440b9801480c7 0x1de433d836b0c1e) (w 0xdcc104838500f2 0x2c405780631256 0x4ec09c871100a2 0x1b9c44686290006)) (q (w 0xc4012830d0e2e 0x1c3c3698541006e 0x67c1748785163e 0x16c0d7878301ba) (w 0x2db40a480750c62 0x563ba872f10de 0xe140db842b0cf5 0x1822031c2e90f0a)))) (q (q (q (w 0x1dc17a806109de 0x1de403185730ade 0x183c316811d0626 0x96411582550c6a) (w 0x14403d80f104a2 0xcc2f88135009e 0x18a43c182e90f0a 0x5243188037061a)) (q (w 0x94000886f16da 0x1e04497877a809f 0x143c178805f0822 0xe142b7808305ea) (w 0xc4c18887790c86 0x18d40b3862d023a 0x17cc2f881df03ba 0x21bc5b681490066))) (q (q (w 0x1a7431182e90f0a 0xdb43bc4061861a 0x2041b9820900be 0x2c405780611256) (w 0x9400a804f027a 0x1cbc01b80310002 0xc3ba8b6d0292 0x1b9c38a86310c46)) (q (w 0x1504186853f0e2e 0x1d458f870f0da6 0x3740cf82e90f0a 0x21bc02d81af0f06) (w 0xdcc58487788003 0x58c3bf84c700d6 0x2db40a485f30be2 0xe174878510de))))) (q (q (q (q (w 0x56c3bf8387098d 0xc39780010eba 0x1c3c3698541061a 0x5242f985f1163e) (w 0x1d4174878516da 0x6bc3c1819f01ba 0xafa000c86f00b6 0x11043c4800396ae)) (q (w 0x56c397877f095e 0x5242f982ab02ae 0x69c174878516da 0x200ac86f00b6) (w 0x543ae886f054a 0x1c641528b1e8003 0x1e1400a875d0002 0x6bc3c1807505d2))) (q (q (w 0x2c7a000c86f00b6 0x4359888d025a 0x21bc02d81af0f06 0x6ec174878500ea) (w 0x4359888d163e 0x1e0c03a82e90f0a 0x6437805b035e 0x1d7435984970649)) (q (w 0x5840a980e30efe 0x6bc3c180010e8a 0xba43c2807500b6 0xae2000c86f16da) (w 0x15bc2b981930c6a 0x5601985f1070e 0x54397815d0581 0x2c7c14c82a10546)))) (q (q (q (w 0x1adc35986e7111a 0x154c37b8001044a 0x17cc2f88a76802b 0x1dec068810c804b) (w 0x1e240b7842f0056 0xaf44e482a9054e 0x42f980fb084e 0x131437b80330eee)) (q (w 0x54012872f0d26 0x2ddc37b85f30be2 0x1d143bf80330eee 0x541748784802b) (w 0xcc4ca8776802b 0x543ae87450dee 0xaac08f8296802b 0xc62138a048057))) (q (q (w 0x7e451c801f048d 0x5fc0ca8246806f 0x17743bb404f803e 0x654130824480b7) (w 0x17643bb406182de 0x1d62f888f480c7 0x122c3ae8a2d0efd 0x1bfc44684510922)) (q (w 0x153a03bc2e90f0a 0x11fc1ed84d702c6 0x8fc14b841f014a 0x1e0453784fb0476) (w 0x142c286877b0efe 0x170421384370882 0x23bc3be80770b86 0x17742ef878309d6)))))))) (q (q (q (q (q (q (q (w 0x93c2f885d90f0e 0xba43c286f70e8a 0x5bc15482670f12 0x1de019877704be) (w 0x1e63be84910eb9 0x97c0b781a700ed 0x263203bc0330eee 0x24ca03dc5f30be2)) (q (w 0x1f620f842505f2 0x1da03fc4d50efd 0x2d545ec407784c6 0x1de03b80008103) (w 0x174a041c01b0d11 0x362046c30105fe 0x2b2a049c44d08c2 0x36412380bd03f2))) (q (q (w 0x2b622684610b9e 0x2f60fc81ef0b6d 0x30e01986130eed 0xc4c20c88350ef1) (w 0x1a4c070809901b2 0xf4245875d002a 0x1e0c3be81110246 0x88c2ee85df052e)) (q (w 0xfd405e82470186 0x1dfc00584270b9e 0x1ddc03b8001015a 0x13c12240158066) (w 0xfd456580bd02da 0x1ddc00a80370b9e 0x5600080770066 0x171c03b82e907e1)))) (q (q (q (w 0x560e98001002a 0x403b80831675 0x14c40c283c0806f 0x1ddc2ec85b70596) (w 0xba401b800b0066 0x542e9800102da 0x1dc00a85d100ee 0x26603b85d0809f)) (q (w 0xdac3bd83830ef1 0x11404682fb1496 0x22f41ed85d30efa 0x177c14b87870166) (w 0x88c2d985af0bba 0x6143c080990b42 0x5bc030819502e2 0xba401b800b009e))) (q (q (w 0x403b80330eee 0x5ec0e94015802a 0x5ba00ac0150002 0xaa415389cf0302) (w 0x1dc019877705d2 0x2742ec82970002 0x540fb8245048e 0x403b80330eee)) (q (w 0xde2868282802b 0x1e140b781810f02 0x1ddc17482a9054e 0x5c414c80010066) (w 0x168c01b40458b46 0x1e0c0228786806f 0x17742ec828f048a 0x403b80330eee))))) (q (q (q (q (w 0xafa00ac0150f12 0x5600a804580ee 0x91a027c3b713e1 0x614122406181a6) (w 0x70c1538858811b 0x40198777008a 0x403b8245002a 0x540d38194808b)) (q (w 0xcc3bb8001008a 0x5fc03b8b868133 0x1140fb800b0132 0x11601987770002) (w 0x91c12581810329 0x540d6804480ef 0x19a200ac0330eee 0x13da022c5f7132e))) (q (q (w 0x15fa04cc8bd0a1a 0x2b3450240ad872a 0x30e0938986817b 0x3206ec2d70ef1) (w 0x17543c1400d85ae 0x174a071c78701c3 0x149c073c5cf1596 0x9cc45340eb84ea)) (q (w 0x3be0f5823481db 0xdaa078cbdf0b11 0x13a07bc41d08f6 0x137c3e2404f89be) (w 0x1eac18987c2821b 0x4560cf81d28227 0x1bbc4d0411b82e2 0x49e05f841e823b)))) (q (q (q (w 0x1d642ff844112d5 0x269a096c04b0faa 0x6c30841318066 0x45c3ae4135800a) (w 0x5ce25d8778827b 0x5fe22085ff0985 0x1fb20cac3990afd 0x1c920d2c2f705fe)) (q (w 0x20420dbc0330bf2 0x8340b341bb8066 0xedc47f418d831a 0xc0c043802c837b) (w 0xb5c18987d8810f 0xee20e0c35f06ba 0x27c20f420f8952 0x85e16b835e8423))) (q (q (w 0x8ae2fc837d0d7d 0x1702116c0a5130d 0x124c321422f9052 0x7160e281b284ab) (w 0x19ea141c4950d75 0xdda150c4950926 0x125412a42a3887a 0x4e009817884ab)) (q (w 0x5e62818a3b09f5 0x94e12b82530c1d 0x95e23583e31239 0x1b12152c1b103ad) (w 0x1b6429f42b980ca 0xc4624584c685e3 0x2b2218dc32915a5 0x147c2e74325829a)))))) (q (q (q (q (q (w 0xcf623085d0865b 0x23521adc17d0d91 0x17d21aec85b038e 0x1aec27b435f956e) (w 0x220c19388ae86ef 0xe0e1cb84da864f 0xf962f6853b08ed 0x5ba1f3c9e512a9)) (q (w 0xacc57c442b8566 0x10f64c982c3058a 0xe24374446b82a6 0x11c60b881d288df) (w 0x205223dc39512f1 0x12c3db8387092e 0x16bc13785d088ff 0x17e41c383108927))) (q (q (w 0x11fe2fc847e8623 0xee2277cb8109b5 0x175c457451b8712 0x156e019880a8a77) (w 0xc2618483030afd 0x204a2f8c01b15e9 0x123450c4603979a 0x28ac22b84d68c0f)) (q (w 0x180e02586028c13 0x2e02308c0330d95 0x184e26b84d908b2 0x1876019848d1029) (w 0x232430fc34f059d 0x9bc16046218afa 0x188e49f886a8583 0x136426d84a9127d)))) (q (q (q (w 0x18861f986208c4b 0x2912315c2770679 0x18b62be857f0aca 0x236412283c11709) (w 0x8644e7462f830a 0x137c2c64631971a 0x19ae1e08aea8c8b 0x86c122468182f6)) (q (w 0x5ec1c64685842a 0x1a9e49f84d68d13 0x15ea0afc15f0c25 0x2bcc161461390aa) (w 0x1ade2d187708d5f 0x1b1616b88250fc9 0x51a364c05f1625 0x122c2f546cb8076))) (q (q (w 0x1bae0e5885a8dbf 0xafa377c07103b5 0xde439e46f78b62 0x141a386c7b10e66) (w 0xdec3d445278a4e 0x1c4626284c90916 0x1d1238bc1a703ad 0x151c1e14733818e)) (q (w 0x1b143ef43c3808e 0x122c3e446c58fd6 0x1cde24587368e73 0x1d8a3d8c3490751) (w 0xe32402c7a9022e 0xcec0df48118302 0x11da0dfc5e70bd6 0x263c40a86a3066a))))) (q (q (q (q (w 0x6641c643358912 0x6ee0f581ba8677 0x12263b183130ed9 0x20762bd81cb11a9) (w 0x173a414c48b0f8d 0xec433948358b5e 0x19ce0e5857a8763 0x1e02362c6c50f69)) (q (w 0x1e9241bc779042e 0x20e63ce87a10c7a 0xb0a41bc8370ef5 0x288c31c484582ba) (w 0x2c1c39740d181a2 0x1d140a6875c90ab 0x1d2c22087b490b3 0x1d04220872a8e97))) (q (q (w 0x1314263874b06f6 0x217624b87728e97 0x1d2a430c4970edd 0x25a43e5487b8916) (w 0x226e2a1857c912f 0x1d12452c15716e9 0x1dba455c72f02a2 0xe320a6c757029a)) (q (w 0x2abc3d948b38d0a 0x1e9e3d387630f52 0x1d9c3e482270f95 0xc3c2f542278f9a) (w 0xfd420f47a98f82 0x1f2e1bc881687eb 0x1c42466c1c9057d 0x1d2c43d8737168a)))) (q (q (q (w 0x167453189dc8e23 0x13f42cf459d8b22 0x171c280487b8b9e 0x13fc50248cf883a) (w 0x21ec2c788cf0832 0x163e2ce8247174e 0x294c12084190a11 0x166c2c989dd0b9e)) (q (w 0xafa2c7c59d0b1e 0x106c284459d8ce6 0x2a94211487b847e 0x236e1a484aa919f) (w 0x20aa472c1571109 0x2f343de87b9061e 0x25a43f348e98f82 0x1ece4b487b291eb))) (q (q (w 0x1ada467c2e3119d 0x1daa47bc813092e 0x217247cc6b71012 0x21fa47bc4c511ee) (w 0x2ec44ed8a350636 0xb8c5378aa5105e 0x192c3e6431b89f6 0x20460b5881091ff)) (q (w 0x1fa23d9c7b30f69 0x2d84404490f91ea 0x24763a0873b0e7a 0x1312305c2630c15) (w 0x1f8c3b88497077a 0x276c1f78a14877b 0xb8c211477185c6 0x24de2868a989267))))))) (q (q (q (q (q (q (w 0x1e743d08b4b0e61 0x2d3c3cc49518f4a 0x5a429188d492bf 0x15f41a3870a92c3) (w 0x302385c2e310fe 0x147c502497f82a6 0x26364e7838c9313 0x1f9c3f085671635)) (q (w 0x26762a98b5e932b 0x1f743ec85a3161d 0x5743a049a78fb6 0x26fe430896a9357) (w 0x21824e4c5531331 0x25ac40b891d070e 0x1d92430c80b0dfa 0x10bc39a87bd08fe))) (q (q (w 0x11fe2dd84c110c2 0x1cb639683870edd 0x1cb219fc33f0f75 0x1cb64b58817092e) (w 0x1d22430c5a31055 0x19cc161495192a2 0xdcc4be85c48ce7 0x25ac40b86fd10ba)) (q (w 0x168c329497d9016 0x1d243d187a50ec2 0x16143e646538066 0x27b63d287730fd6) (w 0x194e0198b3f0ca5 0xa1a00bc017010d 0xcc14440878066 0xa26019828a850f)))) (q (q (q (w 0x19d2142c0330509 0x12f410b428b8066 0x19d625d8b50842f 0x3aa303c4b30c0d) (w 0x12dc15140eb82d6 0x12de2fe8b948547 0x153a188c4b30621 0xb2c53344b387d6)) (q (w 0x163e133858e8a9f 0x201a4cfc033133d 0x12e40e048078bfe 0xd7e019835e8383) (w 0x161205ec2670179 0xcc0f645858066 0x3be01980ee83db 0x1b7a151c5ff0545))) (q (q (w 0x12ec5d146df8bf6 0xbfe17f8a548977 0x24024dbc0a7136d 0x17e435f44b98972) (w 0x3625e800c8d7f 0x1f6a25ec2cb171d 0x2472480c7e9132a 0x159c4a2491d870e)) (q (w 0x26563ab87e90f7a 0x1dba4f7c1c702dd 0x1f9c3e487bd155e 0x1a8438f81ec93e3) (w 0x257c03d86b10d2a 0x1e8c3d287490f32 0xcc3cf87970f3a 0xcea03dc4c1179a))))) (q (q (q (q (w 0x7b65a3816b04c6 0x17a219dc5530fa1 0x223424c85bf15b2 0x263c022825b0ffe) (w 0xcc14f89690e46 0x97436746958b46 0x15c42ba85ab0b52 0xd82367c5bf0b8a)) (q (w 0x44e3d587c30226 0xd8635188f10a71 0x1e0229cc8790e9d 0x121c4cd40dd81ba) (w 0x4440f182968f57 0x136c4eb846690f3 0xed45d6879692bf 0x1d0a1dac0450066))) (q (q (w 0x168c21b8bad0a72 0x266e24880448a73 0x1d824fbc0330d05 0x2862507c7990922) (w 0x1b443d283b713ee 0x283a4fbc7730f9a 0x14e41da88130066 0x10424243b58b46)) (q (w 0xae0fb802a941f 0x136a1dfc8e5077d 0x16143ae4a158772 0x287e3be877715e6) (w 0x116626b84591455 0x257e26d8ab312bd 0x2a642858a970a0d 0x288e3918699086e)))) (q (q (q (w 0x2b5a4adc95b12bd 0x1fd454c495f8936 0x24840474a2595e2 0x126c321408f89b6) (w 0x10dc3aa492182ce 0x5ec44e47558f76 0x98c15f816b145b 0x5c455a80f0946b)) (q (w 0xdc2d1855309be 0x1f4408987ce806f 0x2022089c7b70faa 0xcc3bb48e391c6) (w 0x224e0bd88929473 0x1ee019807b0f35 0x89c18788990381 0x2d8c4f883790d62))) (q (q (w 0x44c4b587a7098a 0x2c0fb82970222 0x17c036806500d2 0x93c0a481a703ae) (w 0x25a409640699196 0x524112806900f6 0x1e244658bcd049e 0x1a6132816502de)) (q (w 0x159c48585a30fb9 0xb4a03dcb6316c2 0x201c3ff85c50b46 0x1ce425783870d6a) (w 0x185203dc07b0e6e 0x168c1db811389be 0x1f4c3e887cf0f86 0x225a096c7b70faa)))))) (q (q (q (q (q (w 0x1e24096807b0c96 0x9945e6806902ae 0x5245f082bf049e 0x177c4a84069946a) (w 0x1bf448e412d8066 0x4b4405881711ea 0x4b65e6824f0292 0x99412785df0ca5)) (q (w 0x202c35888f68383 0x52409681570382 0x4b61328bcd049e 0x1f544b4803308a5) (w 0x9945e6824f025a 0x21740ab891c825b 0x156c4b588170dfa 0x1fa42ef87a50066))) (q (q (w 0x9945e6812d0fae 0x4ac0a48069057e 0x1f22034ca3509d6 0x205c37e848b123a) (w 0x2f340a4880b12d6 0x1f4c43087ce825b 0x2cc43b441c18faa 0x1edc3ea87c30f36)) (q (w 0x176c03d41f788fe 0x8962ee879a80f7 0x1ec0ab85dd0ca5 0x93c0a48033044a) (w 0x176c096407b84ca 0x8964b487d4825b 0x89e5e688cb12d5 0x89409681570bb6)))) (q (q (q (w 0x2f34127814900f6 0x1ee03482bf04ca 0x1f5c019864b058d 0x2f342ee807b0f4a) (w 0x1a40a482bf04ca 0x13ec2a581d280f7 0x1a403d812d830a 0x9c15f4069946a)) (q (w 0x1ef421b8756804f 0x2a644b482d280f7 0x1ee421b875285a7 0x152e2d1878688a7) (w 0x10dc30ac5a30eb1 0x14342e086b5861e 0x1ce64ca82d308a6 0x202c37e82bf049e))) (q (q (w 0x1e240348161004e 0x1e9e14f89a6804f 0x28e440586fd0e71 0x9c3c482bf049e) (w 0x20aa013c06902c2 0xcc3c287810a96 0x1d0c13f875880d3 0x1d9414f87a88e73)) (q (w 0x13542438739086e 0x1b84387857506e6 0x109c019850d1016 0x1ddc034845300f6) (w 0x4b4275812a80d3 0x9e51a802700f7 0x1d8421785531591 0x1e7c3cb87a10f36))))) (q (q (q (q (w 0xef43ea412d8066 0x1f4a1dec82b0b46 0x269c5e683bd137e 0xef6096880b0e1e) (w 0x1264415820b0b81 0x1fd402285a30aa6 0x1f543e987690fa2 0x269c1de815d08fe)) (q (w 0x202c37086fd0e1e 0x16c45798149025a 0x26ac5df420b8532 0x202c4348ac9004a) (w 0x1dcc2f6870f0e32 0x2bcc3eb814910ba 0x1f043f487e50aa6 0xbf2012c2990416))) (q (q (w 0x1e6c3b0842f0b46 0xcc2d887970f46 0x176c0fb420b8532 0x1f5434a875083ef) (w 0x202c37e88f91322 0x5245e687770f0a 0xbf40ae81f685fb 0x7de57981490416)) (q (w 0x1f043f585db13ed 0x942ee81f715e6 0x614342889c804b 0xaec51a802503ef) (w 0x168c4714025804e 0x1e843ce8553175a 0x82e3cf87970f46 0xbf601983cf1055)))) (q (q (q (w 0x2c3a1dec4370e89 0xbf43aa83bd061e 0x1e14019880b0e1e 0xcc405870f134e) (w 0x1e2414c85b10416 0x1f7434a8752879f 0x202c37e88f905fa 0x176c29c42fd8066)) (q (w 0x156223fc4370eb2 0x77c12d843b0886 0x1cd43a685e90b82 0x114c286847f061e) (w 0x202c37e870f05fa 0x1f220efc7770066 0x77c3c2425b8bb6 0xf3c2ee878900d2))) (q (q (w 0x5840b1862f0532 0x9c15d802502b6 0x99415f4025946a 0xcc329879a804f) (w 0x77e36287c080d3 0x15fc1b988170449 0xba43c48a990a16 0x2f340a482bf049e)) (q (w 0x16c2013c025004e 0x9c15382bb145a 0x1d841928748844b 0x1ae217ec0330f36) (w 0x17a2187c7d710ba 0x202c4c8870f0d6e 0x5242a882fd0efe 0x5244608551061e))))))))) (q (q (q (q (q (q (q (q (w 0x8944818bcd0532 0xbf601280270576 0xacc187ca2d02dd 0xaec0fb82fd0562) (w 0xc2401642fd804e 0x176c4658720805b 0x23042a881cb0a26 0xbf40a982e91206)) (q (w 0xa6415d822503ee 0x15fa013c025004e 0xcc42a1894d0c92 0x159414b803d00e6) (w 0xf340c1823b0bbe 0x69c0e981d70bba 0x245c15f8be102de 0x8960b1816102b6))) (q (q (w 0x1cc4a685430cdd 0xa341218b83033a 0x23540e983c10a5a 0x7dc449817b118a) (w 0x89415d82a90b62 0x6760b1816102b6 0x1cc45684eb0039 0xf0445b81c70356)) (q (w 0x2e72121c1d303b2 0xb2c464894d0902 0x150c2bf86710c92 0x15fc2858a98851b) (w 0x1efc00687dc85fb 0x25a43d986990d16 0x25541ef87230e4a 0x1d0a006c2fd06e6)))) (q (q (q (w 0xbf65d68437053e 0xbf43b2829f0f2d 0xbf435a85e885fb 0x77c006880b0e1e) (w 0x15842f08469051a 0xf340c285510aca 0x93c0b7824302e2 0x56c48b82bf17c2)) (q (w 0xba40ce816302c2 0x15fa006c025004e 0x1cc4a68543161a 0x7641e085470106) (w 0x23245f741df83a6 0x192429989630596 0x2fd2121c5430afe 0x15140eb80730012))) (q (q (w 0x17240ef81830486 0x23040e582b50a26 0x3415d81f71206 0x56c0b08163033a) (w 0xb12006c025004e 0x3429a402584ca 0x67642a877e804f 0x1f5c3f2885d1245)) (q (w 0x202c487870f05a6 0x70442c822683bf 0x1faa0e0c069179a 0x77c2ed81c113ee) (w 0x2f34034829911d2 0x93c13281c31102 0x253c16182c5056a 0xb14159883280d3))))) (q (q (q (q (w 0x1a40e0c94f0586 0x43a034c00d004e 0xed20efc4db063a 0x1e5c3d1820b0bb6) (w 0xb4c48741f78066 0x2eb421b87388417 0x135c24389970f52 0xa640fb820b084e)) (q (w 0x1a441982b30f12 0x93c161894f004e 0x9e00682c504ca 0x9a034c4a303a5) (w 0x34162826300f6 0x2f144a7816e804f 0x1ec46182c280f7 0x1d82006c00d004e))) (q (q (w 0x14340ab85c51782 0x1e843cd879d12a2 0x1daa013c7a50292 0x205c4c8873b02ae) (w 0x5242868a2503ef 0x25aa113cbcd1532 0x16ac2d481b50506 0x89c3ed816f0fa6)) (q (w 0x2f340a48a991026 0x21740ab8740844f 0x1f5c3f4896b095e 0xcc40586b1044e) (w 0x9e0a48bcd004e 0x89e14087ab163d 0x90e3aa842705fa 0x1e24141c9370a1a)))) (q (q (q (w 0x202c38787810f0a 0x98c013815b1472 0xafc5f0824f04ca 0x9e00685d90baa) (w 0xc263cd89910ec1 0xc763ae89910efd 0xce4192c3850c85 0xc721dac1dd02ce)) (q (w 0x12bc397431d8292 0x55c3bf880b0d62 0xc765e68149063a 0x1f4c32585d70f91) (w 0x1f3a1e7c149079b 0xf3a0fbc14903ee 0x1b3a18ecbcd063a 0x1cbc58f8281076a))) (q (q (w 0x1bf4370825d0f06 0x16a43a2880b0e1e 0x24dc415820d0a1a 0x1e143c4850d0486) (w 0xc740ad81630f02 0x175400a880b0e1e 0x9c14c800d0bb2 0xcc09687a4841b)) (q (w 0x202c3588056825b 0x1f4c217872c80af 0x5740a480570f7a 0x2c7a02bc16102a6) (w 0x1f5c3f487e510ba 0x4b4405870f00ae 0xa64106815302c2 0x342ec85d5004e)))))) (q (q (q (q (q (w 0x288c3a240278292 0x2fc00a877b0f12 0x98c095859b049a 0x614317824f04ca) (w 0x2c7a013c00d004e 0x1acc446805793d6 0x2c7c118856e825b 0xb0c44686e70532)) (q (w 0x154c2e286ff0e0a 0x9c162420d8a1a 0x5bc0da81668463 0x146428b896b04aa) (w 0x180c2e28a250b56 0xb14127825f04c6 0x90e5e6880b0dfa 0x192c12ec5d70f99))) (q (q (w 0x9c00682430fae 0x341e68bcd002a 0x2892121cbcd002a 0xc7616287d7049e) (w 0xefa1dac88502dd 0x21621dfc2c3178a 0x54013831d0382 0xefc39e431d8486)) (q (w 0x1d5c3e98151029a 0x5360138243063a 0x5bc56b81b51241 0x16a43ce876b0ca2) (w 0x24dc28c85170b56 0x97c13185c50b86 0x1c3c37e8231049e 0x5400685d91016)))) (q (q (q (w 0x2b5c2eb86d08487 0x1f943b98553063b 0xa0c22943bf8f4a 0xefc1188243049e) (w 0x54405870f0baa 0x7040a6800d0bb2 0x15544af414d804e 0x16ac2d481b50d76)) (q (w 0x98c4a2816f0b8a 0x1dbc118824f04be 0x54405870f0dfa 0x17543f087a10fb6) (w 0x1d5c21b800d0bb2 0x7040a687bd0fd2 0xf04591414d804e 0x532118c1850586))) (q (q (w 0x17540138231004a 0x144a012c00d0bb2 0x9e15f8903176a 0xc244be8ad70ed1) (w 0x202c3878bcd1196 0xdcc1ca8836829b 0x1a2c54c850b0afe 0x1e42f642318e4a)) (q (w 0x5343c4823105fa 0x524174880b0e1e 0x71c0eb894b00be 0x98c0b788c10aa2) (w 0x1e6013824f04be 0x144c0a6c1990cd5 0x205c3bf423191aa 0x2a64285857f06e6))))) (q (q (q (q (w 0x1f5a121cbcd0292 0x2f34127824311fe 0x5240ad82bf05d2 0x8c403c88850566) (w 0x942ea85d90bae 0x102c1264079801a 0x90e0c281d91706 0x1e22141c3050e0d)) (q (w 0x22dc5e682830b8a 0x524044824300e6 0xdcc12781c30586 0x15f431781b30a16) (w 0x74c1e081d90af6 0x1e42ec818517ae 0x1e600680250baa 0xafc01382b30461))) (q (q (w 0x18bc141c5d50bb2 0x34012807904ca 0x128451982ce801b 0x256426d84d7094e) (w 0x168c3fa822e804b 0x1e63ea87d30fae 0x1e02117c8bf1605 0xc3a04cc7850132)) (q (w 0xbf637882bf054e 0x8ec20f822d052d 0x109c00681d3047e 0x5bc0d382a90416) (w 0xbf4127825f04c6 0x8b62ec8789002a 0x1daa0fbc7f703ed 0x1e7217ec79d0f4e)))) (q (q (q (w 0x1e8c3d0879f006e 0x281c27c40378066 0x8040b88241014e 0x262182c215071a) (w 0x1434182824502e2 0xa6401b8723125a 0xf8c0b883768133 0x78c0f48a57048a)) (q (w 0x17a42aa855709be 0x1f8448087a1008a 0x269c04c87e70ace 0x1c8c38788f1125a) (w 0xa6401b880b131e 0x14442878820806f 0x684459817109ee 0x14fc2d385a5066e))) (q (q (w 0x208c36c85e90bda 0x6dc2a984df0e1e 0x1f7c3d287e50ab6 0xa6401b87eb0fd2) (w 0xde006822d057e 0x18ea012c15b0049 0x14fc25b818b0072 0x1b4c37384f70a7a)) (q (w 0x1bf438282070fe6 0x2ca40da883900ea 0x168c286855309be 0x1e843cf879d02de) (w 0x1ada03ac0330f46 0x136c0ad8227053e 0x15bc220837300f2 0x26743ac87e30f46))))))) (q (q (q (q (q (q (w 0x109c38786e10b46 0x202c37e85c10416 0x98c03a82650a1a 0xdc127822d04be) (w 0x1fdc01282fc8133 0x62e213880b0e1e 0x1dbc2aa849b1331 0x10ec0f480250d76)) (q (w 0x24043d087f90b82 0x1f9c2b387e10eae 0x5bc0da818b0132 0x82c37e88f1084e) (w 0x3403a880b131e 0x99412f824f045a 0x2082012c03704c6 0x17a419b83e90b4e))) (q (q (w 0x25a03ac29f15ae 0x22440b3868f0b4e 0x10e440a833704aa 0x1f5c2578311070e) (w 0xb0c3a0814902b6 0x1d43b982b311ca 0x137c2a985110a1e 0x156c38786b1036a)) (q (w 0x263c47881b70db2 0x11c427b40978066 0x1b6429f819f012e 0x6dc2a984df1046) (w 0x1d6c3d287e502de 0x943f587e90fbe 0xdc12f826504c6 0x96116800d07fe)))) (q (q (q (w 0x193c321838503c1 0x24dc0c8863502ce 0x232c0da8227084e 0x14341408339056a) (w 0x17a42d58b1f07d2 0x1cda01bc5530532 0x56c3bf8097870e 0x1434140803702ae)) (q (w 0x89a01bc299163e 0x91c2cf88cb082e 0x175c01b81f30562 0xa6458f85e90b42) (w 0x154c25b82c5057e 0x1b8438787830a1a 0x8b427380151016 0x56c3b54037804a))) (q (q (w 0x1f1424584910f9e 0xafc14c8b1f0bae 0xcc405870f058a 0x8b401b879d0fb2) (w 0x175c3e24037804a 0xf3204ccad70922 0x1e120c5c15b0ff2 0xdfc1924037806e)) (q (w 0x68611687768323 0x1caa0f0cb430ed1 0x55c3bf8441070e 0x232c56b81e083d3) (w 0x56c40041e183d2 0xa042a981e1044e 0x232a0f0c4270066 0x136c14c8b1f0856))))) (q (q (q (q (w 0xdcc2eb81e10586 0x24dc140870f084e 0x940d080331016 0x98c132825f049e) (w 0x7863c1850d006e 0xed40f4c15b03ed 0x202c38780990ed6 0x1e743ec80330aa6)) (q (w 0x97c012822d03c2 0x26601b826304ca 0x124408b83e506bd 0x1f8414f85d70f92) (w 0x263c351880b0e1e 0x5240c541e18066 0xacc16187a10066 0x1e840b781e10ede))) (q (q (w 0x97c13282630132 0xde012822d006e 0x97204cc31d0ee5 0x1f5c3a0818b8622) (w 0x1fa40a4815b02ae 0xcc162880b0d62 0x62c3eb41e18f4a 0x23943a0814902b6)) (q (w 0xb0c12f826302de 0x97c131816f0566 0x1ac4387809903c2 0x154c3d280331016) (w 0x9401b87e90fca 0x287c3c34025845a 0x176c15f88b302f6 0x202c38785f50c32)))) (q (q (q (w 0x94019898f0d46 0x96a01bc1a1045a 0xa7c3b780450922 0x942ea80368133) (w 0x1dac59787c4806f 0xeb416888b90fba 0x5c411f841f0846 0x5bc0d581d30bb6)) (q (w 0x6dc1698823084e 0x9400681a10066 0xdc131825f049e 0x1dbc0198098806f) (w 0x9401b87e70f42 0xde01285d5045a 0x1434220838713a1 0x1d243cd87310b46))) (q (q (w 0x1a2204cc7a30f3a 0xacc15f418b82d6 0x5bc15882be8343 0x18520dbc18b0342) (w 0xb4c03c85c10882 0x6dc28686fd049e 0x26401981e91016 0x5240ad815702a6)) (q (w 0x8b401b82c500f3 0xdc03c83b48133 0x264131825f045a 0xde01285d50f0a) (w 0x186401285db13d9 0x1a8c405870f0bea 0x8b43d28033131e 0xc441634079806e)))))) (q (q (q (q (q (w 0x56c0ab87d70e82 0x1ac403c81c10292 0xcc3f480251016 0x175401b822d0f4a) (w 0x66418d4025804a 0xde53788df119e 0x204203cc2630c5d 0x1a4095409984c6)) (q (w 0x166c580824c80d3 0x266c3be41998782 0x254a0dbc7870eba 0x7061ce8b811276) (w 0x940c2807900d1 0x61403c84fb0332 0x15fa012c00d004a 0x1a60b589170d9a))) (q (q (w 0x9fa0ccc3c51691 0x2e6c16741e18922 0x218a0f4c49d093e 0x20520fbc16b04c6) (w 0x1e1c47789991416 0xba42ef88cb0efe 0x1392103c149004a 0x89e15d85b1051e)) (q (w 0x8bc0398123052d 0x75c01581830476 0x81c4f7815703a6 0xafc1128be11182) (w 0x14d40128227122e 0x48e044857e8057 0x8fc0eb816503da 0x9c5eb81c704ca)))) (q (q (q (w 0x81e0fb88c10462 0x18e40b280650015 0x172412f818300c2 0x15140b781d303ae) (w 0x7dc46082070ac2 0x81e012800d0056 0xa340f68199124d 0x2f5c2b28183047e)) (q (w 0x23042f08231004e 0x1e22013c16103ee 0x5bc5f08299036e 0x81c01385db167a) (w 0x3401281f705d2 0xf145a640278056 0x15fc42882cf0752 0x2f5c0eb823f03da))) (q (q (w 0x22b40d081c70aca 0x62a0ccc5e10462 0x15845f1418b84c6 0x9c0ad81570332) (w 0x34015818b1182 0x252c03d4027804a 0xac0c588c1004e 0xfd42cf4027804a)) (q (w 0x15fc42882cf078e 0x2f5c11f823b168e 0x8c413188ad0aca 0x17542ec828309ce) (w 0x9e012800d004e 0x128c46f801d00e5 0x1cc1e98a7c8057 0x22401582430016))))) (q (q (q (q (w 0x27bc0e1857d0586 0x1e4317825f02de 0x6140e981d90782 0x360068025004e) (w 0x1d143ae814b0e5d 0xa640cf8284804b 0x1ac43984ba804f 0x1df2015c117091a)) (q (w 0x5ec1e04079827a 0x1860fd806080f7 0x223a0c5c0650549 0xde410b419981a6) (w 0x6c60d8878c836f 0x7b612680a71481 0x29ea093c427024d 0xedc3224207808e))) (q (q (w 0x1de43568782844b 0x8b605389bc844f 0x1de2117c90506d5 0xeba11dc7830976) (w 0xeec1d8423f89be 0x96e00c81d88487 0x1c2eb85df1482 0xc7c49f425d8306)) (q (w 0x5ce0b9877c84cb 0x53e2008403029d 0x277a13fc25d115d 0xb9449e842300e2) (w 0x9740b9827f01aa 0x2e9c5b789cc81ab 0xdaa12ec15b140a 0x111420c827f825e)))) (q (q (q (w 0x1041b742838096 0xf1c20d827e851b 0x4bc20d828d0096 0x24ea13fc04b078e) (w 0x5ca146c4191092 0x9040ed42a580de 0x12425883f70b3e 0x135416e8ae1054a)) (q (w 0x12c103828d083a 0x34c005827f0bb2 0x5ba024c17301aa 0x7cc22d42419112) (w 0xa964628240851b 0xa9215dc5ad1361 0x24ec20e8367051a 0x9fc0248389025e))) (q (q (w 0x5cc00585d509ce 0x22bc06a804b01a6 0xc8c56d40498bae 0x4bc1e3892484ff) (w 0x1114425428d8712 0x2a14030859f089a 0x18602581fb07a6 0x7ee1e3827f059d)) (q (w 0x2c0fd827f1249 0xa342ea84e700c2 0x12c024892901aa 0x175c0b985d7115e) (w 0x1e1c2ae87848093 0x101c30d41fb8f02 0x53c404881b0dfa 0x14343c388bd11de)))))))) (q (q (q (q (q (q (w 0x24920a7c7830f12 0x26b213fc92916b6 0x23cc2df82d1075a 0x1fcc38f87ff1376) (w 0x137c2f7870f0e2a 0xb1e22882a58a1a 0x2ca169c3ad11e5 0x168c08942e58dba)) (q (w 0x12c213844d0f12 0xb1e2d182c68227 0x17bc2f3886711e5 0xc262258a78860b) (w 0x1dea169c2d30839 0x1243c08785029e 0x5c440c414f8bb6 0x28c123824d049e))) (q (q (w 0x1054242803d0016 0xdb4141836b05a2 0x12c2f7893b063e 0x206a187c42701aa) (w 0x1434187431b8866 0x1e240258445025e 0xc3e025844b1262 0x93c0b888270b85)) (q (w 0x2c0518247049a 0xb4420a8a9b007a 0xc7c1b6836b0506 0x35402585ef1276) (w 0x137c498812f084e 0x1fa43f085670fce 0x112c22285db061e 0x1814123430f8096)))) (q (q (q (w 0x2c09080a305fa 0xa0c20a8a9b007a 0x24ec18f836d06d6 0x177c06a804b0bde) (w 0x1f742d184270bb6 0x1f7c498812f0092 0x12c222844b061e 0x75a17ec14f0092)) (q (w 0xb74167430f8086 0x127c24e847d083a 0xd9c187431d8096 0xca41e2841d090a) (w 0xc7426a800b025e 0xbf40cc80d50096 0xa7c3b142fd829e 0xc34242879510e2))) (q (q (w 0x206c2ae83ad06b2 0x168c26f84270226 0xb4438f82d28227 0xdcc2b788530dc2) (w 0x121c2f4811309aa 0x168c1638553054a 0x1e1c3c4850d09be 0xbf43c087850f06)) (q (w 0x35402585ef029e 0x44e2ed85df0092 0x53e2d982671319 0x13541c7812f128e) (w 0x124025846f127e 0x26c2152c1130bbe 0x26cc1c7812f029e 0x177c024804b054a))))) (q (q (q (q (w 0x2fa44a0414f8226 0xa96025812f127e 0xa9422689070839 0x127c24e847d0902) (w 0x12406a804b029e 0x11f42cb414f8226 0xbfc4a084d5054b 0x220c58e82e50596)) (q (w 0x1240258113029e 0x21245ec84248227 0x53e0b988af01aa 0x10544798a8b0f05) (w 0xb4e0b988af075a 0x93410985631065 0x5c43c182e58496 0x106440d88b909be))) (q (q (w 0x1c7c169814f05a2 0x168c2df86fd0fe6 0x109c222893b025e 0x22bc274804b0bde) (w 0x1e04286878702e6 0x154c05c88f2829f 0x6c43c140b98bde 0xeb41e4800b0172)) (q (w 0xdcc3c0850d115e 0x1e140a784d5025e 0x168c06a804b02e6 0x2e602481130f0e) (w 0x5cc169c1b10bc1 0x107c06a80d30016 0x1243c2814f0172 0x27a217ec113115e)))) (q (q (q (w 0xbf42ee878309be 0xdcc05c841d05a2 0x12c2f7814f09aa 0x14340248787115e) (w 0x2e608987810f0a 0x1fcc45c817105c9 0x88414186fd05a2 0x133c49d8a810b7e)) (q (w 0x143402585ef084e 0x73c5c4414f8b46 0xb3c06989b903da 0x2a541f6898106da) (w 0x2a0f6c5dd0096 0x88620f80d30362 0x1e0c0a781ed83da 0x35405c8487058e))) (q (q (w 0x1e143c3804b0612 0x44c457878102e6 0x882141c04909d2 0x53c141812f07da) (w 0x2e424382c70f06 0x1e1c3c2878109d2 0x12445781730612 0x2e606a81130096)) (q (w 0x107c06982d30015 0xc244d880b307de 0x1e24226804902e6 0x44c457804b0172) (w 0x142c05e40d381aa 0x1e0c26f855310a6 0xdcc16880d30bba 0xfbc2d989b3083a)))))) (q (q (w 0x11344d880b307ee 0x1e1c18480b90f12 0x22bc3c081730f0a 0x12402585ef0226) (w 0x2e617f83aa8093 0x24fc21a8327088d 0x22bc02583950dd2 0x13644638930817b)) (q (w 0x22bc025839510ca 0x2c3405e85b881a7 0x354457857f01a6 0x44e024804b072a) (w 0xb742be834f0ce1 0x14f951e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491007),(1,16711647404),(6,136351723815006),(9,1324114368224616471),(10,63),(11,114910240563337),(14,127008760782983),(17,128106460790951),(18,85772108693537),(19,1414234198319259698),(20,25390246351217788077613065),(21,279806791223248854758038175773),(22,1085459878837821574),(24,136904768413785),(25,516155),(27,74962330121229603585056975),(34,4464630031478080127036),(36,131956831871071),(37,1835103),(39,284758551638698843234070356047),(41,6383294111765882896523),(42,933978),(43,1711455826915188828),(45,1925178),(48,8966135551548409929823),(49,1990714),(51,113809252556943),(52,8929309613547178090665),(53,12987016787981905813536),(58,4237634337858100592877346213997377552313024541),(59,8523238036351483216022),(60,119857236893723),(61,12282306699),(62,995413729243398294),(63,120960776274016),(64,968374537145213066),(65,101167351849095),(67,1414163272303001626),(70,127005942538418),(71,68009751955550262780895372),(73,9187491977930661314694),(75,8043428996612623147089),(76,1089998115900416169),(85,8265069165717538734161),(86,132506722246863),(89,75264561576132710451806408),(92,75264561576121164908560528),(94,72846267111454094946213983),(96,101166345355421),(97,120409073991835),(98,1925210),(101,9039918025895102906524),(104,534855084556336815274632355976),(105,1085485171833307231),(106,12282028127),(109,117659959230615),(110,126457662332999),(112,1990762),(113,933994),(114,114363102445713),(115,1121529363692978356),(117,136905439895721),(118,15100879001),(119,11437499272096421175318),(120,38689906390266571559239730),(123,66801232180508277658476742),(125,12987232991551754608734),(134,8486484121854260568154),(137,1035945575932420191),(138,1359915),(141,352295),(142,8154433776310325674119),(145,1085495064350826639),(146,13651113095330338922551),(147,118211593576471),(148,102265051635847),(149,9150666051479267631272),(150,1589858636976185436),(151,123709286916303),(152,11437499272096421175334),(154,1053944578930172039),(158,85768014356507),(160,8154433759264942268552),(162,8117409665079062012051),(166,1053970418392989865),(167,5030634339535196763576511657279695),(175,123709823328401),(179,222104838832168),(185,14631419999),(188,9150666051479267491982),(191,106389936675054052161749017),(197,15771771019),(198,1819518574713471015),(199,1121529363693281496),(200,1824019977129828369),(202,132506722099345),(204,986407080079843475),(206,123155772473377),(208,12349448349),(209,13892731023),(210,1094495120404390089),(216,15772278923),(219,100949475365906288218857486),(220,2250764014361141116938),(221,38689869402176441069002778),(222,111829918476942290041921591),(223,7707632597100673135379230344486984),(224,8302003221998886633617),(226,1053944578862850186),(239,4564077006535383658608659358941318),(240,14020070494802197045277),(244,1085494518890602715),(246,2698710072666898908475300257136037753982599263),(251,102266863689884),(253,73148867559734887584563274),(254,837769598262837394),(257,13960339595),(258,134706416476340),(259,114363102224523),(260,88518270001231),(261,41210976806737212578782457340136767544),(262,4563938340324288015775659239079992),(263,1013431426757140633),(264,972895731106341011),(267,12322888959833724805134),(274,111829881547431942942285874),(275,70729761082525511001456702),(276,930969599633468175430514532391),(277,34156102430726847872761873),(278,116010826260627),(279,1085484072322023622),(280,9150670556728430903468),(285,12766200854575686836250),(287,109412029908202684592807978),(288,98967321952395),(289,34759827421229969580310534),(292,4908912642396202648349303235002568),(297,1842038771873669164),(298,222657614946376),(299,28715419697600355663151122),(301,11141308551),(302,41377089716630811248103775494135496865),(306,9187491979034602627275),(319,8302003220902327795859),(320,4169446102999400841278),(322,1414163272303001642),(323,1414163272302936090),(324,1414162721943142426),(325,1414180314733232157),(326,8966131047950527881366),(336,224306882388040),(337,12987052816778052313120),(338,70428415490241984489775310),(347,18136064257745605194104854),(348,12550545547),(349,616567590663134072626495529160),(352,136901815607456),(355,532350791142016963281033093212),(362,8523413693231168536710),(364,16309338339),(372,1974335),(376,1914089222441812010),(383,136905439715529),(386,287236849716500806077986340946),(388,8929237561452778873033),(389,8892371093803075444872),(392,12987016787981838319633),(394,1121520016703504534),(397,4219253741310097792545858974842955),(406,1121530463808970936),(410,316941969976580760890507526170),(411,1630361895557636173),(413,1053965465691201632),(414,1121530462734844057),(415,8634085150470546735193),(416,8855486620551492485288),(424,995390085313699978),(429,136904701657257),(430,9187564044875984593067),(431,4722789854223926640666),(432,8458081752435895626034420575330386),(449,1013428677307007121),(454,8929061902373466046630),(456,1085485721589465289),(457,38386042693122816755359914631568482326),(476,123709622419609),(478,83571004612695),(480,1360011),(481,130305953980587),(498,63145347830451359732031829871780257818),(499,9187573055923462873297),(504,9187577558970179969191),(514,36574249222369283047620663),(516,972895730300936330),(523,119861331779735),(532,1824024375511933004),(542,10738704537),(548,118211795427475),(552,14020070494803673833564),(556,1085491220019675289),(561,136903761952921),(565,1286297),(568,1392679),(573,1121528813870391503),(580,8634004053787322966044),(583,1094498968359288949),(585,136905506881717),(594,316946805790553202895824076832),(598,123160135155868),(599,106389641527148872540094481),(601,8855450582408893153424),(602,83022926962826),(604,34760233285634986286137366),(605,12765628834750780792858),(606,1008923428546789520),(607,15052975561944064507982),(613,255045269358192319330250965014),(631,1013428677642551441),(637,9150666051479267508390),(649,9150670556728430788776),(650,13208413748962376736809),(653,1013429227197423769),(654,102816686727318),(659,1121523314097201318),(669,16309207135),(673,8892272009660383592600),(677,16241336437),(678,15772246158),(679,136905372737737),(685,227057741840443),(689,1058470171139219629),(691,1090003059340124272),(699,131957033476281),(700,8892375600151817486536),(706,7708172398800219968447085843800093),(711,1121529913381937335),(715,8597218685024632193230),(718,132506721910957),(728,12685107368),(740,1482931),(760,1049465169229701263),(762,237503102304318),(771,12765583798204147130397),(772,1121528813467697312),(773,1121529364296949929),(774,224851335921670),(775,224853617901608),(776,11585073225236054728730),(777,1121528813937164460),(779,1085491218744606873),(780,3547451),(782,316941969976580762539573641245),(783,130306960687304),(784,132505983983824),(785,9187564039926302974112),(786,1121520016233332893),(788,3514649),(789,136905574064281),(790,1121528812595183789),(791,15503655095),(792,75264561576132708304052391),(793,3547421),(795,16242204859),(798,113643749955257346237980728),(799,3350823),(800,98416425255046),(803,2140020494574620327942),(804,136355079839911),(805,436899197540089888),(806,972895730972352647),(810,100949254004974105169363023),(811,3023159),(812,1630414672786972770),(813,3449143),(814,13023977843318680387640),(815,3547447),(816,3383611),(817,13577312603838975057999),(820,1711434386572542012),(822,2842959),(824,74962293200719307437867208),(825,132506721820832),(826,12322906976431257542726),(827,132505983910093),(828,1085491219751633101),(829,224306009833544),(830,32039633624114613744893962),(831,1040449725315334286),(832,1053944579668410537),(833,190773858123838),(834,103916131229862),(835,14630527069),(837,3481935),(838,3514703),(840,1925234),(841,1507361),(844,3449175),(846,3514711),(848,3383643),(849,3416411),(851,1121520017038999712),(852,3514715),(855,11275600029),(862,14020102020550418202669),(863,4169446097500903030832),(867,1085481872090628264),(868,319503),(869,66497856824778177679360139),(873,3383659),(874,3416427),(876,3481963),(878,69521315274641193637101768),(879,1711431636585504828),(881,318542515306959186101561716760574478696582),(883,3481969),(885,1121528813870096557),(887,113810863341703),(888,12550865069),(889,3449203),(891,12550865064),(893,15975159621799385645078),(896,2454451368833296749100607679684633),(897,70730683825120790760251596),(901,72846414748459278966325455),(902,1080977169931051089),(904,58491062391922126438627389958469173280),(905,8486475169637500305608),(907,12550774926),(910,4169401060405654708286),(911,3383667),(913,230906032537662),(914,233105055793214),(915,316947410474810426097557692478),(916,38689611147776452572176413),(921,83568722632727),(927,1116992770998689846),(931,9150548930945954291766),(933,58491062362195244701993486051009331232),(952,74055635715979087561023695),(984,8265136755452319170704),(997,316946805790553200696800821280),(1014,1094495120471548102),(1015,14832836817),(1016,3121495),(1017,3383655),(1019,9150621011629736509529),(1020,9150666047626010296409),(1021,129206509478033),(1022,16711647401),(1023,3449209),(1025,2596448045819348736855267885908000),(1026,8043708243427744768027),(1028,13872496542763753201752),(1029,227057741840446),(1030,3088695),(1031,115154907229775632706363448),(1033,38690090862203211029659704),(1034,38689205319407381120532512),(1035,38689205319405182097276960),(1038,132506856521917),(1039,131951059804241),(1041,3481959),(1042,316947410622438425180156444710),(1044,1053962166686457949),(1046,15200693644017212915768),(1047,9150666051479267770566),(1048,134704336044232),(1050,1121529913448792245),(1053,235304079048766),(1054,38689094494807957900247062),(1055,15771983930),(1056,616568195199875894981376540872),(1057,968386083359498375),(1058,12617719953),(1059,9187573055923462799573),(1061,136355885252793),(1062,1711434386102509621),(1063,16175136973),(1065,316946806196426614562297086022),(1067,837771247731761298),(1068,85772108308513),(1069,136905372827879),(1071,127558852821175),(1073,837770697841647772),(1074,1085491219751624864),(1076,3514721),(1077,1085491219751575712),(1078,14630510679),(1079,12483739711),(1082,2842939),(1083,102814874558598),(1084,846779545691775003),(1085,69823804979456082334638231),(1086,1013431426891784399),(1087,1040449725382910154),(1089,14362984543),(1090,11611144349),(1091,8966158070098450620623),(1093,2892119),(1094,3416445),(1098,579422437386256546727319519370),(1100,3383631),(1101,8892393606850322595992),(1102,8929075413172348158118),(1103,1508763056686546982),(1104,16644833409),(1105,12550070355),(1106,136900540342417),(1107,15101001881),(1108,15100993689),(1109,83572548182049),(1111,14631485535),(1112,127558852591799),(1113,8929075414271926919334),(1114,8929260079443331440723),(1115,1085491219147366566),(1116,13208413754460270542886),(1117,128650578813027),(1118,133056611278947),(1119,13893066891),(1122,12282306702),(1124,16175014089),(1125,123159933321309),(1126,12349448333),(1128,1116994424628682904),(1129,8634058125027579117706),(1130,132506856521900),(1131,1085496165473288361),(1132,127005942538390),(1133,1008927827197329617),(1134,968391031765778567),(1135,1040455773166624934),(1136,851282596570955932),(1138,11611119761),(1139,38690090862210908685041720),(1141,1918659564040838266886),(1142,13872496542762679066649),(1143,16643956851),(1144,3416435),(1149,299616552599009877521898815513),(1150,1666398390298755122),(1152,916150591401302634678472015922),(1153,102266930798748),(1154,132505379938511),(1156,3121467),(1158,113643491664804369251631160),(1160,267427390867306544109615136794),(1161,12684992654),(1162,1103514963975757970),(1164,132506722107501),(1165,34457559077345613054541842),(1167,1085491220020134095),(1170,8302003222551797006486),(1172,1013428127551529110),(1173,1657386792460615728),(1174,3449191),(1175,1040449725315760270),(1177,1040450275608486038),(1178,995413729243439254),(1179,316949224232528776009641082936),(1180,8671005660219488985293),(1181,123709622509772),(1183,136904298930380),(1184,1121529363693240532),(1185,123709890977992),(1187,9187577558973267247304),(1188,1914089222441615402),(1190,1085491219147604166),(1191,1482912),(1194,132506252378321),(1195,12349284497),(1196,123709555318944),(1197,5030617005654120920731282910216344),(1198,123709823721632),(1200,132506856513705),(1201,1058466322915647686),(1202,136905573990569),(1203,123709823754385),(1204,4464630031477811691576),(1205,38689205319407381657403424),(1206,38689094629935189986885658),(1207,9150666051477522112583),(1208,8855450584058294812829),(1209,130307833176236),(1210,1878064824006098994),(1211,1630365194696540234),(1212,136905372786896),(1213,103366442328217),(1215,101166345330841),(1217,1040449725517127830),(1218,114363102093451),(1219,11409776786),(1220,1121528813870317751),(1221,1085494518957400233),(1222,616567288431679147526644490420),(1223,228707009282110),(1225,12147990681),(1228,4722888959806357078078),(1231,4722789853673566847002),(1232,118761685926023),(1233,113813010128967),(1234,114363102478471),(1236,123708816728209),(1239,8486466158589753508040),(1240,75264635363109005894017224),(1241,1121520017039089872),(1242,123709823778905),(1243,8597218682273772396691),(1244,130307229155533),(1248,8560329705974331457736),(1249,13577853047339735679056),(1250,1121530463808970968),(1251,124524082223690521716064288),(1252,38689906381258822280511550),(1253,616567893005251421379734683830),(1255,75264561576132708304060583),(1257,75264118786712700272099528),(1258,499769),(1259,123709354016928),(1260,16443179189),(1261,1040450275608510671),(1262,136905573990583),(1264,511836192119654995928174046706467483344918),(1265,1094492920239800467),(1266,9187573055923462873301),(1267,136905372786893),(1269,1310781),(1271,130304208887976),(1273,113643749955257345633607705),(1274,12550643857),(1276,1540153),(1277,56826413423925238221193362),(1278,12550774944),(1279,75264524642109967228846280),(1280,118761684885527),(1281,8539511002563154806072669454614550),(1282,136904768684215),(1284,127008760471591),(1286,1878071421143187548),(1287,8117553796209653702795),(1288,118760544583766),(1289,856719797112265680849350508615),(1290,1013424279059169433),(1291,1085494518957662409),(1292,104575551798932480008347677),(1293,136901748514989),(1294,12349317265),(1296,1540129),(1299,1040450275608019079),(1300,1089975025887764626),(1301,1085491220020101280),(1303,11342708889),(1304,1085491220020125856),(1307,132506654998729),(1308,1523775),(1309,15637749902),(1310,16711647415),(1312,8929061901822569136274),(1313,136905574121529),(1315,136903762043084),(1316,136905372811433),(1317,1121514518809747640),(1318,9187568552323835470040),(1319,1121529364297220297),(1320,136904768684185),(1324,1121529912375042229),(1327,1044962121573064870),(1330,118211594469399),(1332,123709823844509),(1336,8486479672687237652682),(1337,1121515068766748853),(1338,16174940269),(1340,8929206035155875651785),(1343,108207753123015370616922210),(1344,121510599155912),(1347,9187564043225576104141),(1348,8006855317922267128010),(1349,1058460275534569670),(1350,8634058129426297249993),(1351,8892384605701536342214),(1352,132505111470253),(1353,113812742193227),(1354,121510196502728),(1356,38690090808160015501213752),(1358,13355924648406880313355),(1359,1089990971155439762),(1360,1040450275608486035),(1361,1040449725315375251),(1362,9150666051479267909830),(1363,8302025744398761451680),(1364,1013428127618662560),(1365,12618090910408166268950),(1366,8966090515553747280019),(1368,8523391177981945307337),(1372,128107534688406),(1373,1121530462130905249),(1374,1121520016837714127),(1375,1121523865262686420),(1376,136904768684201),(1377,134706416558269),(1378,9187568541327712256160),(1379,136904835801248),(1382,9187568547375093317812),(1383,1121523863249158325),(1384,1013431426891849943),(1386,4464548965033506504729),(1387,14020102016151365050397),(1391,123709890822301),(1392,1013428677374443677),(1393,13208386729564038815782),(1394,1121528813870399654),(1395,113813011087499),(1396,981904030141407378),(1397,1053944578930163850),(1398,132506923434155),(1399,132506923434150),(1401,12684951709),(1402,1049465169229701254),(1403,15503540393),(1405,12416549017),(1406,16174096465),(1407,8302030247448095752349),(1408,118209782145162),(1413,1053963823470960778),(1415,14020102020550821240892),(1416,1794106),(1417,1163303),(1419,703177750965524787600633831443),(1420,1794162),(1421,13651113095330943262770),(1423,1711429987989159996),(1424,106390194929471083826642973),(1426,15101034649),(1427,102815814008966),(1429,15772000398),(1434,12416532649),(1436,65894427117316265315844242),(1440,316945295002213565533790887965),(1444,132506722246868),(1449,12416524430),(1451,16711622828),(1452,75264155684704447117074579),(1454,119857237205085),(1458,8302016736649549185180),(1459,56826413423925238221193367),(1460,102816686710944),(1461,842274296932139168),(1463,121510666248348),(1464,1013429776415981724),(1466,16711491744),(1467,1532010),(1468,15704399981),(1469,1085495066095878310),(1470,7969961829223346929810),(1471,15503999111),(1472,123709286916241),(1473,1237127),(1476,1062978720112394410),(1477,1080992019110371495),(1478,9187577558973266985127),(1481,128655344214185),(1483,4746653366473757432139193024839814),(1484,945869184734249055),(1485,132506655137993),(1486,1085491220020134100),(1487,12617949363),(1488,119853948723275),(1491,136901480038566),(1492,1794154),(1495,118761685573767),(1499,1116996073896124568),(1500,995415928669397190),(1501,16711606432),(1505,83571004678233),(1508,1080981022584717456),(1510,1117015867252736089),(1511,9039854957905986379926),(1512,1067481767030907018),(1514,1269899),(1515,130307832889510),(1517,1990746),(1520,12617965749),(1522,15906726054),(1526,1121530462735007927),(1528,40047760296415756308813478763324555420),(1530,64684320575458384507191430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456429 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8862be85650461 0xe54226844b0ce2 0x177c08980490096 0xe4416742838bb6) (w 0x247c24f849d0902 0x44c024804b0506 0x18413180688507 0x1594037800b0a26)) (q (w 0xd1c1b6855f09ce 0x24ec22683950afa 0x44c06a80490096 0x12c41fb8bec80c3) (w 0x247c2bf852915c2 0x342034c04b072a 0x19e403440d184d6 0xa0c0898395029e))) (q (q (w 0x12c0248061123e 0x175418481ec80d3 0xa0c030891f00d2 0x12c1ca80d50226) (w 0x25cc2be40618092 0x44e030888280d3 0x15942ef82310091 0x135449d857d0abe)) (q (w 0x5cc02580491366 0x15fa0f6c0610226 0x127c49d847d0b2e 0x12c024817303da) (w 0x1b720f6c11300c2 0x1840b989551276 0x7b41cd83a10226 0x4aa024c04b0092)))) (q (q (q (w 0x8b2030c0490132 0xfac1ec8467020e 0xca44c284848133 0x175c27580608227) (w 0x22bc030c5df0bb6 0x7b60c2824c8257 0x175c1ec80a1014e 0x7b2116c049115e)) (q (w 0x1214005809d0146 0x115c06a822d0226 0x12c26a893f063e 0x4ac4418049115e) (w 0x127455882ce8147 0x22bc02580a3093e 0x2baa051c0491106 0x2640898185116e))) (q (q (w 0x177c2ed85d7146e 0x220c48f88af0092 0x25e402580a309b2 0x28c0f480a30092) (w 0x266024804b115e 0x278a051caa10015 0x4ae275800b1602 0x2a2c095870b105d)) (q (w 0x1134225893b063e 0xb8c1b780410146 0x12406a804b10fe 0x1fb40c740418132) (w 0x127416782e10a4a 0x18422689b3093e 0x5cc04c80490096 0x61452040618082))))) (q (q (q (q (w 0x1040b985df0012 0x2a440b7412b8092 0x15fc27f824d03e2 0x4ac00583d11732) (w 0x26406a84d51276 0x12c2ed84eb1316 0x184024804102e6 0x10640c285088257)) (q (w 0x13542ed84eb0256 0x26402581730092 0x1040b985d70082 0x104030817303d2) (w 0x122020c0490096 0x66400583c1030a 0x3541cd893b00c3 0x12c1ca81731106))) (q (q (w 0x134c03040998082 0x5cc441804b0082 0x15dc46c406181aa 0x1134552841910be) (w 0x176c275806109ae 0x220c04c80490096 0x1860b985d702e6 0xb3c17083011161)) (q (w 0x5cc030849f093a 0x104024804b1106 0x276c1e2812e80c3 0x176c2758037089a) (w 0x12404c80410096 0x21ec2e8412b80c2 0x2b9a0ccc9db006e 0x108c0cc84eb0a92)))) (q (q (q (w 0x4ac49d87710146 0x12404c80d505c6 0x12c02080610712 0x14241b381d88133) (w 0x1240308041030a 0x26445785db09d6 0x3561958ae68133 0x124097893b110d)) (q (w 0x12c02080610712 0x10604c853b0132 0x17a40f5829f0ebd 0xeb438f888d11fa) (w 0x16fc5cc86fd0dfe 0xf042a8850b0046 0x2406b857d0afe 0x109c02085ef000a))) (q (q (w 0x168c441804b089e 0x75c5e8857c8093 0x56c024816300e6 0x220c4d9878909b2) (w 0x1263bb804b09aa 0x18617381870a11 0x1dd2024c0491106 0x2c3c3c240998082)) (q (w 0x1e043ae8049053e 0x1bfc38f888d1636 0x9642e1815b0dfa 0x109c22785a30e8a) (w 0x26cc26a84d90f12 0x1e0c441804b0bde 0x1263bb809903d6 0x4ae004809d1129)))))) (q (q (q (q (q (w 0x107c095816101ad 0x134c5ce83c51342 0x12c1cd88830082 0x666441804b1462) (w 0x27409583430909 0x220c020841f16fa 0x8cc504856e83d3 0x1be437a865f0dce)) (q (w 0x17cc2f7825911fa 0x2c0d481cc83db 0xd344dc8a2716ae 0x2e405f8abb0ba2) (w 0x1c7c501858b0b42 0x142c2b786e10dca 0xf440f68789157e 0x2f243a281e9075a))) (q (q (w 0x220c2f7816302c2 0x154c1b9809903d6 0x1e0c3bb81990f0a 0x176c275804909a6) (w 0x73602587870bbe 0x15bc04a851704ad 0x223437380ef08a2 0x1c2437f87050cbe)) (q (w 0x168c12c81ed0b86 0x24ec3c487450666 0x135c213844d089e 0xffc02585ef039a) (w 0xdcc04c81eb1106 0x1240cc87850aa6 0x1e1c2ef877709d6 0x1d7204ac5db0f06)))) (q (q (q (w 0x64c0ee850f00ea 0x1b64387892b0ade 0x163437a871f0dce 0x58439781e9075a) (w 0x7ac2f7815b02c6 0x154c1b987770132 0x12c269878309be 0x1d1203ac7810f0a)) (q (w 0x113422787890e02 0x1e0403a84d7084e 0xdcc0cc8785012a 0x176c3c184eb0092) (w 0x1e1c441804b0bbe 0x5c428240498132 0x5843a240758a16 0x264025809584b2))) (q (q (w 0x73618f893a8333 0x15942ed85df0461 0x73443f857d0ce2 0x112c22685db0092) (w 0x72c5db41e98096 0x23320f6c0410ad2 0x4fc042805911a2 0xdb4242893b06aa)) (q (w 0x113426c8041039a 0x7b4089804b089e 0x176c02481e9089e 0x2a22042c04b089a) (w 0x21602480850906 0x1dd402580950809 0x279c05e40958082 0x244205ec04b127e))))) (q (q (q (q (w 0x103c2f48583022a 0x19840b8869d0e1e 0xa7c30882b70cce 0x2c08881210eba) (w 0x7ac2f78113090a 0xb444d280410eea 0x632089c55306d6 0x15c42b781dd0322)) (q (w 0x140c0b1850b0e5e 0x8e42c581710b4a 0x197c37388f101de 0x103c34f869b0d2e) (w 0xb442a98113075a 0x2f4538836b0f0a 0x1e2413284610e66 0x1dd43c381eb012a))) (q (q (w 0x2143bd87770f06 0x12c2f985ef09b2 0x13ac2ef80490082 0x12a042c4270bb6) (w 0x2f60258445025e 0x1e243a281eb11f5 0xee43ba878711de 0x2f43bd8777157a)) (q (w 0x10402580850712 0x1212042c5df0092 0xd8c5be80bd813a 0xf1420f841d02c2) (w 0x12426a8041025e 0x44e042804b09ae 0x5c437389c30a05 0x17bc04382b70cca)))) (q (q (q (w 0x15bc32b8238822b 0x1404284850b02e2 0x454088848506c6 0x4561b985f30bde) (w 0x251c45e85a101e1 0x1e142a985ef0f02 0x270a078c7870f06 0x245450185cd0dca)) (q (w 0x3c408a83ad0796 0x5843ae8733053e 0x7ac04a878902b6 0x4bc2a987750f0e) (w 0x1dec3bb87830f0a 0x247c1b9838f0226 0x13ac04284d509ae 0x12c2f785df0bb6))) (q (q (w 0x1e1a024c0490082 0x2163bd8777012a 0x17a429e80390371 0x145429f81eb03ce) (w 0x15f426f8b1b0aa2 0x1c7c446870b0f02 0x1bf437f87f30da6 0x113c3a282590b86)) (q (w 0x12c2f7891f084e 0x168c04c8173115e 0x1243c187870f12 0x5cc18d81fa812b) (w 0x1e0426f87850b46 0x25401b89b50f0e 0x1e240b988af0096 0x25627580490f06))))))) (q (q (q (q (q (q (w 0x1ffc27b82291635 0x1b8437287f30e3e 0x1e0428684df0ade 0xe543c280370aa6) (w 0x1e0c275809506e6 0x5cc457804b0bde 0x1e1c3c485a30132 0xc8449d40958092)) (q (w 0x15f42af893a81e3 0x19340514113923e 0x12c43f832b01e2 0x1645f28354822b) (w 0x12c26c804b02b6 0xdac16888b902e2 0x1fec40486fd0fe6 0x24ec1b6806f0ac6))) (q (q (w 0x22bc025842701e2 0x1e0427484d502e6 0x12c0898785022a 0x1e242d18173115e) (w 0x16602480950f0e 0x3c6457893b0095 0x141c3a2850b13e5 0x17bc00584091086)) (q (w 0x5cc55082e30132 0x1bf406a80f1115e 0x13741d685870e3e 0x22bc01b82e313b6) (w 0x3c40b987890f0e 0xd9c58941138092 0xf2405f841d046e 0x4bc1c485f304fe)))) (q (q (q (w 0x2e0c46e41218096 0x6c409781210016 0x1704384865f0096 0x22bc2f784d70332) (w 0x1e0428680f10132 0x168c04a83890226 0xe543c287890f0e 0x1240b9804b00b2)) (q (w 0x7c07e80d680b3 0x2a8446f84230ba2 0x5cc02082e30ee2 0x256457804b089a) (w 0x93c58985f30995 0xd9c429850b0ba6 0x249420e80bf05a2 0x1e044a384df07de))) (q (q (w 0x1e0c2758553012a 0xbfc04c87870bde 0x4bc3c2838906e6 0x5cc02588af089a) (w 0x642a4892e81e3 0x108c2e880fd01ae 0xb8c3b88aa1012a 0x22bc025844d0082)) (q (w 0x28ec1a0409582e6 0x2d4c0b7411382e6 0x44c2e981d70356 0xd8c457804b089a) (w 0xfbc2d9841d06ce 0x4bc0788095128e 0x26cc17f84d7123e 0x22bc0258059089a))))) (q (q (q (q (w 0x175c024c04902e6 0x256399877a80b3 0x164457870b02e5 0x22bc4d9893b0442) (w 0x16402485d90096 0x197c3ff89e081e3 0x260c36d86d7017e 0xc3426e859912ee)) (q (w 0x17bc43f82e3154a 0xd52089c4270be6 0x80c5eb81d3038a 0xdac16888b902e2) (w 0xf4c53282368243 0x74c1b4800b02e2 0x15040cf81d700e2 0x1b4c090830d0646))) (q (q (w 0x1c2437e865f0fe6 0x154c0898781121a 0x17cc2ec80f10f0a 0x109c3c1804902e6) (w 0x113c3a282591276 0x22bc02589b30f12 0x28a078c0590132 0x44e43f87030646)) (q (w 0x3c602580f109a9 0x8d42e081e3091d 0x135a090c5f30bde 0x197c3ff81210332) (w 0x14342b786ed0dca 0x139c15d85530f12 0xf1c05f89db0f02 0x4bc14687851276)))) (q (q (q (w 0xdcc1ca838f0712 0x12c2f7878301e2 0x164457809902e6 0xcac05140598092) (w 0x162051c64d10fe 0x1e02024c0490baa 0x16842928553060a 0x17442e98785075a)) (q (w 0x6643c48a4f1496 0x124243804b09b6 0x170202cc24f0f0e 0x197c3ff823700ea) (w 0x114405f871b0e2a 0x2e6c17087850846 0x121c02585f30bde 0x168c3c180990092))) (q (q (w 0x223453a85e680eb 0x15fc28585c10dfe 0x12424385ef01e3 0x1e1440784508243) (w 0x168c03a87810242 0x127416784870bde 0x12424f893b0f06 0x149415240758096)) (q (w 0x1e1c03a87891282 0xb3c3c1805909d6 0x12c24f893b093a 0x3da02cc5db0092) (w 0x12203ac2cf05ba 0x1d207bc04b15a2 0x16407b849d093e 0x1662eb804b0092)))))) (q (q (q (q (q (w 0xb3c17b84cd1771 0x12c024849d093e 0x34c3c2405980b2 0x1bfc44685e70aa6) (w 0x258c12c87830b86 0x133c1dc82f90e8a 0x26424385ef084e 0x127c167888310fa)) (q (w 0x1640258049093a 0x21942ef808480eb 0x12c2a580751106 0x66426d408580b2) (w 0x164441804910fa 0x154c50640d38096 0x176c2e087830dfe 0x121c2f787810a1a))) (q (q (w 0x3de3c280490a96 0x14042a9850b11cd 0xb7c4b184eb0f06 0x2143c280d301ee) (w 0x121c2f7854b00ea 0x127c167888310fa 0x1640258049093a 0x14bc240834080eb)) (q (w 0x24fc4a08525149e 0x127c16780750f12 0x12c4418049093a 0x1c0a02cc5d700b2) (w 0xe540a7887f068a 0x5cc45780490096 0xb1c3c0407580b2 0x13ac03a8785006e)))) (q (q (q (w 0x1e1c3c484870f06 0x16402488af02e6 0x197c077805a810b 0x15442f3871b01a7) (w 0x1f40cc857d017e 0x19dc16783ed13ae 0x22bc24385ef072a 0x12c02485a30132)) (q (w 0x3de02c81730f12 0x1c2430c80790511 0x48602c84271012 0x1c7c11a8a0111f9) (w 0x170438486fd0cbe 0x7ac09084db0332 0x17745c48777033e 0x17bc1a2834f0952))) (q (q (w 0x168c04c88af0be6 0x1e04286804b0092 0x1c22090c0590f0a 0x275c0cc85c101a6) (w 0x2fc04c804b0bde 0x48416783ed00fa 0x168c08a87810a1a 0x3dc3c287890092)) (q (w 0x22bc0b98309010a 0x1f602c87870096 0x9643a280ed03bd 0x34e04c804b049e) (w 0x34c2e0880d01dd 0x1e042ee850d0eee 0xfe449a89db017e 0xe5c097811d07da))))) (q (q (q (q (w 0x1f41c484d1099a 0x168c04280f70f0a 0x12402585ef0612 0x1e2404c8173115e) (w 0x1e0203ec0590f0e 0x1d1443f8259041a 0x109c267844f1502 0x1e2404c81730bde)) (q (w 0x1d43c28783115e 0x21602c804b0092 0x167a07bc5ef11cd 0x2c1e986e30c82) (w 0x3dc2d084e70406 0x44c3c0850d0332 0x154c457817300fa 0x12c03a87850f06))) (q (q (w 0x12424380590f12 0x22bc0b980850c9a 0x12c04284db00b2 0x1640b988af151a) (w 0x1bb406986fa80eb 0x14342cf856f03c6 0x276c2a9878109ce 0xf1c1fc83f7017e)) (q (w 0x4bc146811d0f0a 0x13341ca8397071e 0x1d41b9838909a2 0x12c2f985ef0f06) (w 0x1e2404c81730092 0x1d602c88af00fa 0x1d603a85d500f9 0x5cc02488b700d1)))) (q (q (q (w 0x1f657a80590096 0x19340898049031e 0x5cc03a804b089a 0x2160208059115e) (w 0x1240428841128d 0x12c226864d0226 0x164457817300ea 0x44c03e857e810b)) (q (w 0x1d4025844d0c9a 0x10402c88af02e6 0xf1c1fb89ca80fb 0x1d422680490082) (w 0x34e02c88af0096 0x17642e988630681 0x183c18c84be81ef 0x6d40cf854111d6))) (q (q (w 0x74c0ba817703ca 0x8dc11a818902de 0x1ddc07b824f04ea 0xf4c20f80bf0bb2) (w 0x1b4c037800b0122 0x179c38d870f0cbe 0x251c2a985a10b5e 0xd1403e836d0f0a)) (q (w 0x139c04280d3059e 0x17bc32681130f02 0x121c02084c10be6 0x5cc1ab809910da) (w 0x22bc03a844d15c2 0x1643c1804b0092 0x63c57a8aee80fb 0x193405180490082)))))))) (q (q (q (q (q (q (q (w 0x1d4226817300fa 0x175402c88af0096 0x1754059408580fa 0x28c042894707ee) (w 0x11340b9804900fa 0x12c03a8059115e 0x2160aa8b6e80fb 0x24a4042864d01ad)) (q (w 0x136c03e8a79155a 0x11340b980490082 0x164457804b00ea 0xfdc4ed89468083) (w 0xe541c7812f07da 0x5cc03a844d0082 0x12c0248059115e 0x12640282868083))) (q (q (w 0x3cc07a80af0051 0x211c1e389d28053 0xfdc2cf404b889a 0x2344470405987da) (w 0x107203ac2c50586 0xc0417b85cd0b22 0x216011840880fb 0x2661f686790961)) (q (w 0x1764051cbd70af9 0x13442ea857f010a 0x154c2fc8b40810b 0x1de43c1875d0f0a) (w 0x1754057c0410efa 0x176404280d38eee 0x58404c8b7c810b 0x1a0a04cc00909a2)))) (q (q (q (w 0x26404240f58bee 0x12ea042c5d901a6 0x1e0c3c4813d01ea 0xcc2ea877d0ef2) (w 0x16444ee40998082 0x26426889790e26 0x34e243808516de 0x3d62fb85f90fd1)) (q (w 0x97207bc041001a 0x3dc2c789dd0b26 0x17643bb808501a6 0x176404c8776810b) (w 0x19b425d40998096 0x1ddc04c80ae81a7 0x121c5b7808516ca 0x96a042c5d90baa))) (q (q (w 0x10741e980d7175e 0x15fc56f82fb1572 0x26604284d102aa 0x129c04c895509b5) (w 0x56c0424099810a 0x456113877c8227 0x1f420e80f5075a 0x176443785d505ee)) (q (w 0x121c08984db15be 0x21aa04cc099010a 0x3da07acadf02b6 0x136c5c083ab00fa) (w 0x26425484a70226 0x236a03ec08501ea 0x22140344085897a 0x1a84509867480d3))))) (q (q (q (q (w 0x26602083131132 0x21a402080331075 0x3d6020877f0e96 0x165c1f686770955) (w 0x44e2bf807d12f2 0x54c08988a101e9 0x21425684870292 0x22ac3bf40f580fa)) (q (w 0x12b407a80688227 0x3d62ea807d010a 0x2354090c19b02dd 0x239450e8157129e) (w 0x12b407a813f8baa 0x2644e340f580fa 0x12943e4414f8082 0x5d615882c082e7))) (q (q (w 0x53c0bbc3790f09 0xcc2438173090e 0x1dfc3c180410bf6 0x15a0b9c5d50ef2) (w 0xde404c818d8e1e 0x6320c8c1490f0a 0xcc0c887c91016 0x1e0c02085fb0292)) (q (w 0x121c0b987790efe 0x3d603e80f50baa 0xdec0a7814900d1 0x121c09f8731010a) (w 0x1e7c3ca8799095a 0x1f43cd85fb0baa 0x632034c5d901ea 0xde40a780990292)))) (q (q (q (w 0x1e7c2fd80690f42 0x3d43cd87990f2a 0x17642ea848700fa 0x1a4266862080d3) (w 0x2b7c057407d8efe 0x175403e877f0896 0xd24310407d80d2 0xcc4b540858956)) (q (w 0x17ec4b54099884e 0x130404240af8082 0x21603483f300fa 0x26602084870131) (w 0x1e141bc812d0985 0x1f8207ac0410292 0x121c04c80f50e3a 0x17ec3bc8033084e))) (q (q (w 0x1a42ea807d010a 0x5ba034c5d90eee 0x15fc2be852b0ac2 0x2161a4867680fb) (w 0x156a04cc3a309b5 0x2de43c240f58082 0x4fe0ad8624825b 0x1f4a0a7c0411029)) (q (w 0xc4c4bb41738676 0x2d406681088323 0x4260bb8778816b 0x2df204cc1630131) (w 0x5f429341778422 0xfb41f987128333 0x6e6020880a8363 0x1e0a0e2c04112d9)))))) (q (q (q (q (q (w 0x105c12341cd9742 0x1c4c0d8824883bf 0x242414541b180d2 0x10440141e183c2) (w 0x79e02084c883cb 0x11da0f4c0410989 0x10423a41ed8082 0x7ee020847283e3)) (q (w 0x1042101c041098d 0x104209420d8082 0x886020840c8423 0x12ba113c04108f1) (w 0x1044b442298082 0x8c6020883c845b 0x17d2126c0411025 0x10439142578082))) (q (q (w 0x976020898e84b7 0x1c92135c0411075 0x1044cf427f8082 0xa2602085848507) (w 0x205a145c0410e51 0x10450c42a58082 0xa060208280856f 0x3ea15dc0411049)) (q (w 0x1044cc40fb8082 0x11602080448583 0x8aa0bfc04102fd 0x1041f2422b8082) (w 0xb4e02086be858f 0xcd216ec0410c39 0x1041af42df8082 0x6ee02081ba85c3)))) (q (q (q (w 0x24da105c0410415 0x1044e442e58082 0xbe60208b2085cf 0x2a6217ec0410e21) (w 0x1041b043058082 0x36020800c8613 0x6c2020c0410f95 0x188426c41b19286)) (q (w 0x5ba18cc4db061f 0x5d65ba888502ea 0x29ca18dc52b1581 0x2b3418d431d84de) (w 0xc7e0b5852b04ea 0x9dc2308ac509ad 0x1a74106432182c2 0x25604a87748647))) (q (q (w 0x11341ca826514e1 0x134c0e5857c84cb 0xc9613382c5147a 0x28a0efc1df0b3d) (w 0x26dc4aa85d90baa 0x139c2cf8ae90b9e 0xc9e22685d70baa 0x28ac194c4d30afd)) (q (w 0xc9e193832b8b96 0x134c2e486c7057d 0xcac2e7852b058a 0x19cc0b74327864e) (w 0xcb44b0832904de 0xc9e2ea83270a3e 0x2e7419385c71691 0xc9c22b84d4864f))))) (q (q (q (q (w 0x4f424880d28657 0x1df43bb875d0cea 0x1dec3c1877901ba 0x17542eb85d901a7) (w 0x12c4f284d702b6 0xcac1b982cb123e 0x12e3c3832708ae 0x208c10b86c909f1)) (q (w 0x37616b83730d16 0x2e5c4d780051615 0x62403981d4864f 0xc9c42b80070012) (w 0x12c451e82bf00b2 0x15f404289ef0396 0x25e427385d902da 0x271406941d58baa))) (q (q (w 0x1e1c2ec85d50196 0xb140ad84b08197 0x12c2e885ad010a 0x5dc2cf40d38f0e) (w 0x25e42d683ed09ce 0x13440b181d50962 0x17542a7831b02b6 0x214069826704ee)) (q (w 0x32a069c04b0f0e 0x136c442806906e6 0x1e1c02580d310ca 0x1e1c249831b02de) (w 0x32e2a7804b1286 0x13342678ac70afd 0x842025c04b0196 0x32e06e82d70d36)))) (q (q (q (w 0x75c069c01b0311 0x9944a1891e81bb 0x283a0bbc54f08f6 0xfbc0c18073007a) (w 0x28f44ee838d1226 0x1cc0ec41d584ce 0x1e02195c1890782 0x2543bd87790196)) (q (w 0xfbc2e6850b078a 0x4a41978485075a 0x5bc0ea832b000a 0x56c0b182cd063a) (w 0x250c26b8b9d09aa 0xc8418f85db0bbe 0x5dc2a7804b0b02 0xd1c4db80bc8197))) (q (q (w 0x15f4123856b01b2 0x4d426984cf042a 0xb14459816f11aa 0x177c1338a3d064a) (w 0x1134190831f0bb6 0x15ec2698ac6817b 0x18b2094cbd70146 0x4a40c4813512aa)) (q (w 0x177c0658457017a 0x12c2c0831f0bb6 0x107c0958b7c817b 0x250c5a4893f078a) (w 0x140c0c2884f1382 0x153c0bb80bd0a3e 0x16042ed832109d6 0x245be40bd8096))))))) (q (q (q (q (q (q (w 0x13ac0c380731382 0xfbc2b081d303ae 0x2714528816f13de 0x2d241d2893f063a) (w 0x216c23d857f0696 0x32e2a7851f01d6 0x1bda075c1a70bc1 0x75c075813516ae)) (q (w 0x292406581890036 0x6cc13786f68253 0xf040e980eb02de 0x1742075ca490252) (w 0xad41118aed09a6 0x6bc15f82c502b6 0x12c2c080bd01d6 0x6c18f81888253))) (q (q (w 0x2d5c09481d303ae 0x4a602585810196 0x4ae0e985f103ad 0x4a42b081ab0af6) (w 0x12c2c080cb01d6 0x8045fa40cb817a 0x244c04180730012 0x5bc15f86f10196)) (q (w 0x160418f816302c2 0x15f42af85e081d7 0x277422b84d3059e 0xafc2a780cb0446) (w 0xb6c3064129817a 0xbbc4c4867b0f02 0x2fc1108211084e 0x78c3ba8267048e)))) (q (q (q (w 0x184402680510162 0x4ec58b8139010e 0x1a9431986190d32 0x124414f82b70d56) (w 0x1d143bb83b7027a 0x5243be872f0eba 0x12c0b1816102b6 0x1463bd804d817a)) (q (w 0x21e1338bcf13b9 0x2165ce80850961 0x113420f80870195 0x2774065405180a2) (w 0x105c05083db07de 0x1440258581017a 0x160409480ea810f 0x2c606582670096))) (q (q (w 0xbac058844d0839 0x99c51e88b3030a 0x16045c1854f0196 0x14604380510096) (w 0x32c04283f713b9 0x1440ad80bd123e 0x144226877a80a3 0x99c37b404d809a)) (q (w 0x160418f80cb00a3 0x19ea026c04d0096 0x2922042c439087e 0x14a441840878bba) (w 0x362058c5d30ba2 0x26205ec0050012 0x223412e40cb88be 0xbe183802e81d7))))) (q (q (q (q (w 0x712094c1cf11a5 0x9c40b74135876e 0x3740e9413984f2 0x4ee35484ba81bb) (w 0xf520c4c5970b99 0x3ac2f441c58492 0x9264ba825c83ab 0x23140bd83c100e5)) (q (w 0x9e60a4894e84e3 0x116216dc94904fd 0x7a2175c61715be 0x148c2bf42ef8916) (w 0x1df40158782860f 0x1de43bb877f0f0a 0x86c567402b8eba 0xc7e1378834863b))) (q (q (w 0x7562a985f903a9 0x80a190c0a703fd 0x12340f64325870e 0xcae0c386ee83db) (w 0x20b2175c15505d5 0x1a34135432d8372 0xb6e18982da865f 0x1e2219ac48b029d)) (q (w 0x9b415f43398bee 0xedc189822684db 0x1de43be87830f0e 0xc4e07585ec844f) (w 0x2aaa19dc32f0ca9 0xd0621881e71116 0xd0e2fd8497029d 0x9aa0f6c11703d9)))) (q (q (q (w 0xb02191c2d70646 0x11340d843458b46 0xa9c5f043559366 0xd7e248876c86b3) (w 0x9aa141c1eb0505 0x25c41d343618bf2 0x113419e80d886c7 0x8f414782be86d3)) (q (w 0xb4e1bc82d2847b 0x1e0c3bc86630f09 0x26a40ac86a686d7 0x22d4110437795be) (w 0xda42e8437f8646 0xe16343877e86d3 0x2ae38680ab0fa5 0x39a176c41905d9))) (q (q (w 0x18c2073c2690a56 0x9a4073824b00ee 0x8f40f781f902de 0x39e3ff825a80ef) (w 0x25e20f2c5ff03c9 0x77c52c41ef87ce 0x7e613081f30b5e 0xb120efc5c703bd)) (q (w 0x31c106426182c6 0xe0d3800284d3 0x5ba1c6c1d70b62 0x2c3c3c143918d02) (w 0x1dea1cec1b90e1e 0xe743c240818102 0x70c0e983f10b42 0x175c27381f90722)))))) (q (q (q (q (q (w 0xafc14c862f0baa 0x26320fcc00d04ce 0x7e445983f10446 0x34133862f057e) (w 0x2e2c5d341f9802a 0x7ce0f98493063e 0x7e418fc5f90f09 0xe76450800c83f3)) (q (w 0xe9e00685f70f69 0x2a3c24088c9123d 0x6142b0894d0a66 0x2b445b857d0c92) (w 0x98c0b78267072a 0x99c00688a104be 0x150c072816484bf 0x14a44ee80ff05da))) (q (q (w 0x88c1588183048e 0xafc34285c9063a 0xe7412f862f058a 0x17842d6890481cb) (w 0x261c04e810a84c7 0x16dc561848507f6 0x277413185d7040a 0xe2c1b28b8908c6)) (q (w 0x1c42be889b005a 0x70c48981cb00da 0xe74072816f0342 0x97c162862f057e) (w 0xe442ea889c805b 0xb40b5816902f6 0x2fc2016c25f057e 0x14cc16588c905f6)))) (q (q (q (w 0x15f4056855f17da 0x77c2f04071872a 0x139c289817713ba 0x5bc2e4822300e2) (w 0x56c2be81cb03ee 0x18bc0168395015a 0x1de412f82bf058a 0xd640b7402d83f2)) (q (w 0x8f4122817b00e3 0x99c056c6f10a3a 0x3de01680f701cb 0x42e5d3823d0495) (w 0x1c20b5c5d90059 0xb450d816b0c16 0x2b4016407181ee 0x3dc12f83a6805b))) (q (q (w 0x7a2016c02d00e2 0x17ec17c4071885e 0x3de3008324815b 0x3420b5c5fb05dd) (w 0x17e417340d188aa 0x45600a811482ef 0x82a0efc2cb06c5 0x52c01441f78bee)) (q (w 0x52e2fe82e48053 0x1020fcc5f70689 0xb340ef40418c02 0x7de2dd81f683bf) (w 0x792105c51f0c25 0x165420e41e5885e 0x97e14e86bc847b 0xb0a006c3390019))))) (q (q (q (q (w 0x2eec00642639226 0x1dec19187808597 0x1134213802d063e 0x164c5c642e5801a) (w 0x2fc123824b0c62 0xb96006826705ca 0x7cc0b482b51479 0x2f2418080b30a62)) (q (w 0x99c2e9802d06ae 0x3ac2f540b3801a 0x168418f82bf0532 0x121c006826713ba) (w 0x58c0ad80b309aa 0x2ce00a82e50596 0x3ae00682670c5d 0x14400640b38166))) (q (q (w 0x2cc085818100a3 0x320c0c00d04ce 0x17644e741f3947a 0x42c0c081f3054e) (w 0x2ce00682670166 0x19040c0c08303b1 0x99c0c2808d11b2 0x99c0c0408d801a)) (q (w 0x92c04f800b001a 0x27e0068267174e 0x273c0d085d70055 0x14411181490722) (w 0xb41ab8a3d058a 0x99c04f8b8d02f6 0xae00680b3011a 0x26320c0c687029d)))) (q (q (q (w 0xac2ea85dd13b2 0x99c046809f171a 0x2cc3bf402b801a 0xa942858030811b) (w 0x602018c00d0502 0xc45d4409f863e 0xc7c0198785013e 0xb41ab808d0e1a)) (q (w 0x5ec02840318eee 0x3413380310216 0xce072800c8063 0x2e340bd82230481) (w 0x99c51e802b00ca 0xad2046c031001a 0x23434281d10352 0x19451e82c502ae))) (q (q (w 0xc4015800d04ce 0x3413386930066 0x1bac105402b81d6 0xb5c44f82168063) (w 0x59406887810ef6 0xdcc0448017097a 0x74c2be850b02e2 0x70c0e5859d00be)) (q (w 0xd5c0b481a11226 0x18bc16282bf005a 0x5e015800d04ce 0x341338081048d) (w 0xdfc3f885ec80bf 0x17542ed88cb0bf6 0xffc23282cd0ad6 0x2242be855100be))))))))) (q (q (q (q (q (q (q (q (w 0x109c07f816500ca 0x91c29489dd017e 0xad42e4831d0446 0xafc14c862f005a) (w 0x341338033058a 0x5c01582e90efe 0xac4138816e80bf 0xd5c041805f143a)) (q (w 0x3413382bf005a 0xe7c045405f802e 0xee05e803b148e 0x7a435880f50eed) (w 0xec0d985db1196 0x109c07f802f02ca 0xac4111824713ba 0x60c0b785fb0b92))) (q (q (w 0x17c0ec81d7118a 0xb140a482bf002e 0x34133802b0066 0x16b44ee40178efe) (w 0x72c2be84d312aa 0x5c2e4820102de 0xac1628033057e 0x2c2017c00d04ce)) (q (w 0x3641aa89d30736 0x2401782470126 0x153c317827100e6 0xac016835704c2) (w 0x99c04180171152 0x70c0eb802d801a 0x1da017c00d147a 0xad2019c00d1436)))) (q (q (q (w 0x8540ad8033005e 0x3400b82cb147a 0xac1948a048067 0xee00680170596) (w 0x134c0048aed0365 0x88c0eb89dd06d2 0x14ac028816f005a 0x5c165802b0076)) (q (w 0x91c122801f147a 0xbc00682670066 0x5e56a8788801b 0x1dfa00fc65d02d5) (w 0x5e3a2877d002e 0x932015c1531109 0x6ac06e402d84b2 0x1c0048072805f))) (q (q (w 0x41c2814e800f 0xce2fd877e8003 0xee3c0863d0f11 0xea028c13d05c1) (w 0xbdc1d4405f81ce 0x6000877e80cb 0x15e203bc46314a1 0x2162040c3f30fde)) (q (w 0x2f6a041c77f0556 0x22343c38b1f0922 0x1e0c0ea825d11de 0x22e3c28339002a) (w 0x2dec045883f1669 0x5bc13a81970336 0xaac15482610eba 0x22e14c827d054e))))) (q (q (q (q (w 0x1dec04a84370645 0x20e0458082811b 0x22e31283a306ed 0xb0a041c0831441) (w 0xc4a049ca2f0b62 0x24c041409f8aa2 0x5404640b18292 0xe940ef408d8e8a)) (q (w 0x2aa449d83971702 0x1344ac40b39352 0x34602684d8817b 0x177c05e844d064e) (w 0x2f63ba81eb0eee 0x24e43be88bd0971 0x113413280950ef6 0x16043c0842708c2))) (q (q (w 0x36449c80bc81b3 0x12c1648679089a 0x24fc0268864817b 0x2f64bc800d017a) (w 0x142c3be804f0095 0x1134040849f0ef6 0x1de43c1893f08ba 0x136a027c4870f02)) (q (w 0x25e4068804f009a 0x1a42f0404f817a 0x12e0258338817b 0x20628f80811499) (w 0xb1a068c0150089 0x974028870f0d46 0xa7c028c13d0372 0x5402585d90eee)))) (q (q (q (w 0x1d744a1877d090e 0x366070858115be 0x6e43878ad700c5 0x3643c2812d0bf2) (w 0x1d7424380150baa 0x160c0c840d995be 0x17e43be8779022a 0x2d645be40e58f06)) (q (w 0xeb41db877b089a 0xa044d1821081cf 0x276c285877b012a 0x3ca075c015031e) (w 0x3ce213844d012a 0xfb41ed8aa107a9 0x4dc18680f301d6 0x39c0f881fb0266))) (q (q (w 0xafc3a2824f01ca 0x1a7458f82990c56 0x189c38786a30daa 0x97413585a111de) (w 0x1e0c27581770372 0x250c3be8487002a 0x3643c38adf0eba 0x3963c285f9001a)) (q (w 0x4f415b88750c21 0x7ac0f040e7853e 0x1a8c144805a81d7 0x6e4387878704ba) (w 0x95c30c89430efa 0x16e3c285f9002a 0x39456f875d01b2 0x121c068878681cb)))))) (q (q (q (q (q (w 0x39406c80810f12 0x964453874481a3 0x3ce3c48775049e 0xb0c07fc4d101e1) (w 0x23bc07980d10532 0x39404087890672 0x121c00680d90f0e 0x1e2424380fe81a3)) (q (w 0x3963c388ef0672 0x5416182990089 0x96424380e50f12 0x1dd43c387890e8a) (w 0x39402f878481cb 0x34400a874504b2 0x1e1c47783390f12 0x3b40b7405f8eea))) (q (q (w 0x5844fe8b25054e 0x1dd4075877700be 0x2b7c3ae89430efa 0x17e00687870f12) (w 0x6e43878b1f16ed 0x39600a87850bf2 0x16e56f805b0eb9 0x1dec09a88790449)) (q (w 0x14fc2d0819f1362 0x1e0c09688bd02ee 0x1ddc072829900b6 0x186436a88f10512) (w 0x95c12e86a90e1e 0x1e142fc83610372 0x250c3be8487002a 0x1e043c38adf0eba)))) (q (q (q (w 0x6c202dc05f01a2 0x2daa072c44d10ca 0x1ddc5ba89fd16ae 0x3943bd83b701ce) (w 0x250c3be8487009a 0x1e1c0688adf0eba 0x16c006877500be 0x13c02fc5d500b7)) (q (w 0x382073c4d1009f 0xdcc1ca87790676 0x39c072877b009e 0x1e044a1877d002a) (w 0x16c2c0804b01a2 0x8ec09e8062809f 0x5412e86a300be 0x2b7c4a1877d090e))) (q (q (w 0x12e02d85810096 0xe544eb861f0af9 0x1754338404b8096 0x16c068857d069e) (w 0x12e02584d1009e 0x1e22027c0d900b5 0x36c054405f877a 0x2a61378b6880c7)) (q (w 0xa92068c5fb0581 0x32c4a140d9885e 0xdec0a882a481b7 0xee477803a81c3) (w 0x13ea072c5d90c6d 0x135a073c5030336 0x1e12076c4d90a36 0x8f450b40f38502))))) (q (q (q (q (w 0x27142bf82cf05ee 0x147c4f38a47108e 0x70c375812a81ff 0x14041b380648217) (w 0x37404485d909d6 0x5a40d389fd03ae 0x15ec2bf88d50696 0xf44fd4065801a)) (q (w 0x75c00d8073000e 0x5b40d382a903a6 0x9b40b7401b801a 0xa4415f403d8b62) (w 0xf44b0819b0256 0x6c032800d0267 0x9dc378803c8037 0x7943c4403d9492))) (q (q (w 0x232c3c388ef0efe 0x23bc184413788d2 0x17643c188a30f0e 0x176409b877a82a3) (w 0x93c07e81071266 0x340d386f10256 0x24c0a9814900ca 0x3400d8133007a)) (q (w 0x110400f401b80ca 0x237c1718128803f 0x1e2400f8744807b 0xaac15f824f0efe) (w 0x6c032850b02ca 0x37200dc8a10292 0x292428f85b10006 0xe032800d0036)))) (q (q (q (w 0xb144a789fd0241 0x1d642d1832c8037 0x1dfc3c48015003e 0x142c5ab88a10bb2) (w 0x93c001815d0292 0x4aa00fc0650036 0x7c0d388d10a3e 0x6c001815d001a)) (q (w 0x27c2be401f80ca 0x14ac51d88a10112 0x7c15f82990b62 0x6c00189f51196) (w 0xe00a846900ca 0x2ca00fc5fb0669 0x10bc056406582b2 0x135c4b3893e8113))) (q (q (w 0x185c4a18458813f 0x127c3118942815b 0xc3c43240b38c12 0x48612c823681fb) (w 0x9a2094c3790685 0x5840764133886e 0x5360b4814c826f 0x11e1b8804711a5)) (q (w 0x28ba0acc51f06b9 0x8c1b7416b82a6 0x14020bbc57f03b2 0x5ee4bc851f06ce) (w 0x28520c0c3891515 0xa7c022418382c2 0x66e2d181d4831f 0x23520d0c5d90f0d))))))) (q (q (q (q (q (q (w 0x6a6006881d176e 0x19d202cc2d900b1 0x6944a141ab865e 0xd2405c41a580d2) (w 0x6ec23682488173 0x1162d181eb008a 0x72e098811b0509 0x7460f5865f0c32)) (q (w 0xb144a78b9302dd 0x1d3c21b87cc83bf 0x7861068211076e 0x79625389550c49) (w 0x2060d881a50101 0x13bc5c08461011d 0x3f61ca80fc811f 0x7c63be813d0475))) (q (q (w 0x1dea0f9c16108b1 0x806213844d1556 0x6e161801b1039 0x2dd45ab86eb01b9) (w 0xce400682c50586 0x134019420b863e 0xce418f820b0067 0xc601882be809b)) (q (w 0xb1416181c316ad 0xc7c019804d0672 0xd440a240338672 0x47c15680b70286) (w 0x24c012404d82da 0x44a026c149009a 0xcc13540838106 0x5165e187888287)))) (q (q (q (w 0x13aa105c59f0f0d 0x16040ff420d8b02 0x8462c083da83ff 0x7a20f3c03303cd) (w 0xcc2e241e98066 0x85e01985be842b 0xf52112c0330b81 0x16041ee423d8b02)) (q (w 0x91e1e98786848b 0x179a125c0330ae5 0xcc2f6424d8066 0x99e01985e884cb) (w 0x1782101c0330405 0x16042da42698b02 0x8c6019823084d7 0x95a0dcc0330371))) (q (q (w 0xcc12d42578066 0x976019825c84b7 0xa22138c03304fd 0xcc14542758066) (w 0xa062c082fe84ff 0x3d2144c0330e4d 0xcc15240f58066 0xa9601983928517)) (q (w 0x53a156c0330575 0x16042b3414f8066 0xb0601982c68577 0x6fa163c03305b9) (w 0xcc16f41bf8066 0xb5e01982e08597 0x7da0ddc0330375 0x160401b41f78b02))))) (q (q (q (q (w 0xb6601982fc806f 0xc1216ec5811201 0xcc56b42df8066 0xa36146878685c3) (w 0x28a2034c0690f0d 0xcc08a42e58b02 0x4d60198134822b 0x8120e2c5810389)) (q (w 0xcc14142058b02 0xb9e01983408507 0x89a16dc03305b5 0xcc03842278b02) (w 0x7be0f7878680e3 0x922174c581153d 0xcc12f42498066 0x236019808c84bf))) (q (q (w 0x142078c03301e1 0xcc01640518066 0x16e2c0805a805b 0xea000c0330001) (w 0xcc0a8403b8066 0xbb62c0832082a3 0x38207fc0ff0f0d 0xcc06c40e18066)) (q (w 0x16602c878681b3 0x1e1a0d5c0330355 0x160405c41a5834a 0xce01980448173) (w 0x842022c0db02bd 0x5a446b40db8966 0x8460dc870e82bf 0x54248813b0285)))) (q (q (q (w 0xbbe2d182248277 0x124414f82c1050d 0x10c3654117822e 0xb0616d878a850f) (w 0xbc613884df05e1 0xbe600a87ad0f5e 0x1b6416d810d0a7d 0x67c2a8801504e2)) (q (w 0xf0457a88d4821b 0x15a417dc005001a 0x4342ef82fd8366 0x151417c81c70a8a) (w 0x1c4a086c551033e 0x109c01641c5838a 0x1f44175874509aa 0x168c0fc848b06be))) (q (q (w 0xbfe2ef87c7002a 0x7142138a210c95 0xbfc3f283550fa2 0xa442a8800d0f22) (w 0x1f1c00a856912e6 0xb34164810d0bbe 0x15140e3856b0696 0x168409c85d0838b)) (q (w 0x20a421780d10fca 0x109c4dc833f0fa2 0x1f1c0e287bb0512 0x71c2ef856b002a) (w 0x1f642a8819f05f2 0xbf2086c545021a 0x4362a2810d038e 0xfe01f818503b1)))))) (q (q (q (q (q (w 0x4e62a281ad04d1 0x51a0c2c9670005 0x61403940b7816e 0x1f1c1068b7f03b2) (w 0x6cc2b5856912e6 0x15140868139038e 0x1ffc4fc822480e7 0x2dc1af824d0e2a)) (q (w 0x27bc3f2850b0b46 0x61c005815911aa 0x15a41a9807302fa 0xa5414889730ad6) (w 0x15443e381390366 0x1ce2a2810d038e 0x4e609889d50509 0x23f437c865f0c32))) (q (q (w 0xf040ac81710fca 0xeb43c881eb033e 0x15a40218485007e 0x177c0d9879f12e6) (w 0xf0c0e3854500e6 0x7ac09c4043821a 0x8944ea826680e7 0x1cc39f87930273)) (q (w 0x197c30c87ff0e1e 0x1ce12b825b0372 0x168c3ff870f0271 0x1cc3d2825b0372) (w 0x142c1e081711472 0x15a401f815911aa 0x71c086819f0aa2 0x2ec0a3403f8a8a)))) (q (q (q (w 0x1e5416d879880e7 0xfe0d6803e8177 0x1ed409cc2db0f99 0x93c12d87ff05de) (w 0x10c0cf8551057e 0x235428581590bbe 0x6cc1488569021a 0x540e38545007e)) (q (w 0x10e05d879e807f 0xd7c086c2db0ec5 0x12240fd41858922 0x4343b641c5856e) (w 0x714350870f05c2 0xf0427e820b075a 0xbec13681a9030a 0x15a40cf85510086))) (q (q (w 0xb344258b19002a 0x87414382130ad6 0x27bc10d81b312e6 0x6842a281c71726) (w 0x1e416b4043807e 0x1e643b3829f021b 0x86c10e82870086 0x25cc0cf8b9313de)) (q (w 0x2c640e385450366 0x144a021c03f0342 0x6840d9807b0c5e 0x1ee0e385450ad2) (w 0x10a421380bf1421 0x8c3608215046e 0x2f5c271850b02e2 0x14fc17d84ed11aa))))) (q (q (q (q (w 0x9c437e865f0db2 0x1f1c3c781b904ae 0x15a40d9819f0aa2 0x15140e3856b0666) (w 0x1ec0d08b19002a 0x1e420c2c03f0086 0x2ce410541a98582 0x8cc11b81e3017e)) (q (w 0x197c2d084270352 0x5412b8225042a 0x8c27e80091632 0x154428583c102e2) (w 0xb340d081b3033e 0x1ec2a281c70ad6 0x1bf40c2803f0086 0x71c2a2856911aa))) (q (q (w 0x6cc17d80150372 0x6840e385450ad2 0xb6c0244023807e 0xd7c0e240438176) (w 0x82c1d680430f3e 0x13f42e482230562 0x23540a68af513de 0x15a40cf85510782)) (q (w 0x71c2a281b3000a 0x1aa412b86190532 0x68458c80150286 0x93c03d82bf007e) (w 0x432021c03f0046 0xc1c15f897f0532 0x1e3c12c874f05f6 0x93c03d80430f32)))) (q (q (q (w 0x6cc58c819f0046 0x15ac1a585690342 0x8e2a281c7007e 0x8c3da81390fc9) (w 0x542a2819f0aa2 0x15a40ac803f1632 0x6cc17d8545038e 0xfc0e385690342)) (q (w 0x22ec27a40238a8a 0x5413888230f02 0x68446a850b05a2 0x8bc1c582070366) (w 0x71c2b582cd068e 0x1fa01fc5450046 0x1acc10b8089084e 0x1dec24881510dfe))) (q (q (w 0x1df40d088ef0eba 0x1e244f780b7009a 0xfc01e815912c2 0xa4446a820d0a16) (w 0x2c14a85df0342 0xdb44d281b300da 0xe2c1a38353040e 0x71c2a289730ad6)) (q (w 0x15140e385690046 0x1dfc40f824a8047 0x1434571403d8f0a 0x10e0f58230807f) (w 0x252024c497031d 0x25bc0c8404d82c2 0x2a9c534407b8356 0xe3c554407f82b6)))))))) (q (q (q (q (q (q (w 0x56c03f8adf0952 0x22657f84d680ff 0x2de0ad813f157a 0x22205dc4a100d1) (w 0x3b60aa80ed041e 0x4360b481a701b9 0x4e11a80130465 0x1dfa09cca2f02dd)) (q (w 0x7ac0e5413f90b2 0x5561f6823c82a3 0x2c7a0c2c3b70491 0x154c17841918422) (w 0x6ae04a82008353 0xdc20c1c1830049 0x37c00c80210906 0xa120e2c00d0142))) (q (q (w 0xe1c3bf41c78bca 0x1e0c397878501e6 0xdc434883308397 0x37c00c8021000a) (w 0xf5c1668245001a 0x1532010c0a1038a 0xdc405080d70032 0x28400680d70032)) (q (w 0x2a06fc0210836 0x28406f80cf01aa 0x2a06ac0210836 0x28425a40df819e) (w 0x2b9c010841b06e2 0x71624180210836 0x284005801911a5 0x35401081c50836)))) (q (q (q (w 0x1a1c54981fa8033 0x1df43bf841b075a 0x540e281430d52 0x35600c806f0042) (w 0xdbc1c78a95026d 0x1406b806f15ce 0x8420d80d50032 0xb1200cc0a1001a)) (q (w 0x35c081802182a6 0x82037c00d000a 0x3400280d70202 0x43c0298afa8043) (w 0x1406b81530042 0x25ea010c06f001a 0x1406b802101f2 0x5ac06b4021801a))) (q (q (w 0x84579800d000a 0xac0b7400597aa 0xae06381208043 0x14e0eb82630365) (w 0x1e02037c15f0a25 0xb44279850b0a0e 0xac09982df02e2 0x95c32f874504b2)) (q (w 0xae00a81430d3a 0x1d143bd809505cd 0x1dec02f802a8143 0x207c1a1402b8b76) (w 0x1d740b285dd0036 0x28202fc0830efe 0x1df45ac817b103e 0x8340d385df01ba))))) (q (q (q (q (w 0x1ff415f85dd16ae 0x20c02f82ab0342 0x68c3bf800d002a 0x207c00f405f80da) (w 0x255c3be819d0006 0x11ac3bf85dd0bbe 0x17c1c640a184ee 0x1684213810912ca)) (q (w 0x4b4068864b003e 0x177c3be83850006 0x20c3bf80150bba 0x17e3bb80150142) (w 0x24ca041c88503bd 0x291c00cc9db0032 0x8c06e40a1950e 0x113400c40c78afa))) (q (q (w 0x3560c0893a81a3 0x3e600c87ef10fd 0x50a017c169005d 0x5412b4101802a) (w 0x43e21881e68207 0xda090c0150515 0x972099c01908aa 0x9c15e4137802a)) (q (w 0x5411b402783a6 0x60600a82328287 0x2ba0d1c0150471 0x5411640af802a) (w 0x71600a864a8367 0x6e20efc0150461 0x5438e41b9802a 0x7ee00a825a83cf)))) (q (q (q (w 0xa22100c01504e1 0x541524207802a 0x83e00a82ac8417 0x8aa0a7c015029d) (w 0x541654211802a 0x7de00a81f6842b 0xb7a0a5c0150295 0x540204217802a)) (q (w 0x4d600a81348083 0x7520fcc01503f1 0x5416d41d5802a 0x8ae00a83428447) (w 0xb2028c01500a1 0x5400b402d802a 0x3ce00a80f2802f 0x4a2070c01501c1))) (q (q (w 0x541694129802a 0xce00a8032845b 0x66a06cc01501b1 0x540e5419b802a) (w 0x12600a80488397 0x1ea0d4c0150351 0x540c7407b802a 0x10e00a8042831f)) (q (w 0x64200fc015003d 0x541784191802a 0x4e00a8012845f 0x1200ac0150309) (w 0x3402640058012 0x13600681fc8013 0x820c2c1e50c11 0x3403a416b82d6)))))) (q (q (q (q (q (w 0x64174898280eb 0x21f424f818283cb 0x57c48141838942 0x1dfc115875c82bf) (w 0x135c43e84da83fb 0x8c618b8a9c8457 0x8ce1b9891904c9 0x6ca11ac65f0205)) (q (w 0x13c42c4423784b2 0x279c52389c48473 0x93c0b88180847b 0x7e624581f88303) (w 0x91600682370ee9 0x1de40f38b190d0d 0x5fa0f3c785028a 0x142c58c83850466))) (q (q (w 0x85c0f386b10e1e 0x91451082990372 0x13043c4814504b2 0x91a0bfc00d0eea) (w 0x52c3c089830366 0x85c28581950f0a 0x9640a284c10226 0x343ba817f0f12)) (q (w 0x142c0ca878483cf 0x1e040cac2170296 0x44c0f380670cfe 0x1e2412c81450982) (w 0x19e006877502fe 0x1e040a1817114bd 0x85c0ca865f0a16 0x44c03380bf0206)))) (q (q (q (w 0x1e2412c81450982 0x19e006877502fe 0x2fe08988e516ad 0xb12060c8a50181) (w 0x30205fc859017e 0x19a060c8e516ae 0x1d142608149017e 0x2fe12c814a80cf)) (q (w 0x20614080810171 0x74a05cc0eb0eb9 0xfb42e6841d09fe 0xe0c04c81b107ee) (w 0x724226808f013e 0xad403a81690386 0x19413082c30436 0x10a03ac1490162))) (q (q (w 0x38a021c1b301d2 0x2c643c0877d00f6 0x109c1b987850296 0x257426b84d91462) (w 0x80402186d90176 0x2dd41628789049e 0xb0c1558af30eee 0x1d4012807f0ef2)) (q (w 0x1d1400687750292 0x259a012c0670efe 0x10e225893b009e 0x10c26b8099009d) (w 0x33c002800a8087 0xc0c05a80db0842 0xbac56f80bb05ee 0x135c25084db00fe))))) (w 0x2dbc0274005889e 0x94002844f09ae 0x678292 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008926175512887328),(1,1085496168090656859),(2,8302003195060650451088),(3,113259563843727),(4,123709420740631),(6,183),(9,93702598165047054264844328),(10,522480784801194034),(11,1117015867521171488),(12,127008090284239),(13,132506856153248),(14,127008760782983),(15,53332421509152),(16,98967322075289),(17,1941675),(18,14429650977),(19,11585384031891237593138),(20,46524764912514075155380629188968103953),(21,117657945710647),(22,544999332492271641),(23,129208052793517),(24,136905372786872),(25,4464630029826665177143),(27,74962256293718162583183475),(29,13873068562588726337592),(30,13577884625315765780528),(31,108203325485551235583762470),(32,508960090113040416),(33,123709487841425),(34,123709756219537),(35,8634058125027579355278),(36,544998783340470301),(37,132506252452040),(38,102266595180690),(39,15101305032),(40,5755866086741151023163),(41,1053944578124660874),(42,933978),(43,1711455826915188828),(44,1035949424625729650),(45,123709890822259),(47,16711942202),(48,127008761372807),(49,529901812135089093925043077267),(50,123709487816849),(51,1013429777355374625),(52,995415378846400626),(53,12987016787981905813536),(55,9150670556728430895276),(56,12987052816778924843040),(57,66498779238556251163148428),(59,136904768585881),(60,119857236893723),(62,1121528814138687668),(63,123709488226461),(64,5050877131128065852223507280298099),(65,128655344009373),(66,1837521980254421017),(67,136905372426409),(68,1013428677307007133),(69,1121520013012082833),(70,7896026202250874249295),(73,12550668441),(74,117659959230487),(75,8043428996612623147089),(76,123709555286161),(79,1121520017038639249),(80,1121528813870309583),(81,1085496167016906918),(84,136901748498592),(85,1080987069696835665),(86,1085491219952566425),(87,53332488683552),(89,1121528813467689120),(91,136904298848413),(92,5755929149780317921335),(94,8634071641874916556986),(95,4464621029226359218201),(96,136899936362641),(97,120409073991835),(98,1925210),(99,1085493967993618600),(101,123708548259985),(104,1121523315909517519),(105,1035927981128999055),(106,8670983143871089336518),(108,544988887064903712),(110,126456052400296),(111,968358042658816138),(112,436897547668365329),(113,933994),(114,1859771),(115,9150666051479267647654),(117,4464630029826598035485),(118,123708950945945),(119,11437499272096421175318),(120,8892267458778735804472),(121,131948576833616),(122,3383355),(123,12987016787981905428497),(124,1040453024387555530),(125,1585355589789032545),(126,132506252337312),(127,1121528813870309490),(128,428),(129,432),(132,131955220553809),(133,9187564044323342696621),(134,126456388042925),(135,12986944724889504055321),(138,1053962173397303378),(139,114860719424477891580616733),(141,352295),(142,8154433776310325674119),(144,53332220182560),(145,1085495064350826639),(146,13651113095330338922551),(147,118211593576471),(148,508960089508675613),(149,128108541165738),(150,16108044397),(151,123709286916303),(152,11437499272096421175334),(153,72544072590571531473723507),(154,517964540790104090),(155,416),(156,98967590535321),(157,481935193209544730),(158,85768014356507),(159,123155772538913),(160,8154433759264942268552),(161,1396146674501730326),(162,136349643186265),(166,128658498338985),(167,53332488618016),(168,94912114339021036592758839),(170,995415378779332723),(172,1121528814071767211),(175,1085496165540372636),(179,222104838832168),(181,12080881817),(185,1080992568462647392),(186,16711418013),(187,1085481873298604174),(188,9150666051479267491982),(189,9187564043226314301583),(192,1396217600518053938),(193,8302030249097363062817),(194,1121528813467205789),(196,75264635318065312367788238),(197,15771771019),(198,1855571014991044700),(199,544998783004925981),(200,62129588371516),(204,136904701427881),(205,544998784414605372),(206,123155772473377),(208,1532018),(209,1396146124410372118),(210,8302030246898474532978),(212,517976086736068650),(213,6937200646598519608488126743208027),(217,66528171720760),(219,100949475365906288218857486),(220,413),(221,517946946456313882),(222,111829918476942290041921591),(223,940869492838205937824014409800),(224,8302003221998886633617),(226,53332421574688),(227,11585082259373344309290),(229,1080992568462934120),(230,128657490829387),(232,15975398314778928021559),(234,63779258589244),(239,30790016974870),(240,846825948315481241548315213846),(242,69823509831548701609443443),(244,1585320401323098144),(246,12765583798203610259485),(247,1121528813870391410),(248,104580717454789898616406075),(249,132506252443801),(251,8855473049823051710520),(252,544998784078979163),(253,420),(254,123155771949088),(255,819754100241612915),(256,424),(257,1585320401323032608),(258,134704335847539),(259,4243215057748501389391),(260,88518270001231),(261,571996609764109550677930729494),(262,15705333875),(263,517972787932479526),(264,508965587066945553),(266,436899196801646618),(267,66527433523256),(272,1540279456911474710),(273,486447589735653418),(274,1693419988130267192),(275,104580717454789895864901658),(276,12987016787981636993041),(277,1013430327178813600),(278,508965588275159088),(279,517973337956999210),(280,13355924648407215857675),(282,311),(283,544998782736457753),(284,111829918476949987696984103),(285,12766200854575686836250),(286,1121530463808970967),(287,109412029908202684592807978),(288,98967321952395),(289,34759827421229969580310534),(297,1842038771873669164),(298,222657614946376),(303,1711431637256331309),(309,136355884990579),(310,12617949337),(314,114860719424482289627127837),(316,1482785),(319,486438792501616669),(320,136903225057395),(321,517946396431958042),(322,1414163272303001642),(326,8302003222002040750194),(336,224306882388040),(337,12987052816778052313120),(348,12550545547),(349,1080930438875078768),(355,3579078221850168524829),(362,8523413693231168536710),(364,871584749101432061770966245408),(366,916150591327488634579128811570),(368,1711427238203187229),(370,851280397144834163),(373,132506251927705),(374,950359589014364275),(389,8892371093803075444872),(392,12987016787981838319633),(394,1121520016703504534),(396,132506252345504),(397,136905372663977),(405,127007485935751),(411,1630361895557636173),(414,1121530462734844057),(429,136904701657257),(437,13577884630817484636257),(449,1013428677307007121),(450,15034171485),(516,972895730300936330),(542,10738704537),(548,118211795427475),(565,1286297),(568,1392679),(598,123160135155868),(637,9150666051479267508390),(728,12685107368),(740,1482931),(771,12765583798204147130397),(772,1121528813467697312),(775,224853617901608),(780,3547451),(786,1121520016233332893),(788,3514649),(799,3350823),(803,2140020494574620327942),(812,1630414672786972770),(813,3449143),(815,3547447),(820,1711434386572542012),(830,32039633624114613744893962),(835,14630527069),(838,3514703),(840,1925234),(841,1507361),(846,3514711),(849,3416411),(852,3514715),(855,11275600029),(874,3416427),(876,3481963),(879,1711431636585504828),(885,1121528813870096557),(888,12550865069),(889,3449203),(907,12550774926),(921,83568722632727),(931,9150548930945954291766),(984,8265136755452319170704),(1019,9150621011629736509529),(1020,9150666047626010296409),(1022,16711647401),(1038,132506856521917),(1039,131951059804241),(1041,3481959),(1058,12617719953),(1062,1711434386102509621),(1076,3514721),(1083,102814874558598),(1101,8892393606850322595992),(1117,128650578813027),(1119,13893066891),(1125,123159933321309),(1128,1116994424628682904),(1130,132506856521900),(1142,13872496542762679066649),(1143,16643956851),(1150,1666398390298755122),(1154,132505379938511),(1165,34457559077345613054541842),(1167,1085491220020134095),(1174,3449191),(1185,123709890977992),(1191,1482912),(1194,132506252378321),(1196,123709555318944),(1197,5030617005654120920731282910216344),(1198,123709823721632),(1200,132506856513705),(1211,1630365194696540234),(1212,136905372786896),(1217,1040449725517127830),(1219,11409776786),(1225,12147990681),(1267,136905372786893),(1269,1310781),(1274,12550643857),(1278,12550774944),(1279,75264524642109967228846280),(1296,1540129),(1303,11342708889),(1304,1085491220020125856),(1313,136905574121529),(1315,136903762043084),(1316,136905372811433),(1343,108207753123015370616922210),(1352,132505111470253),(1361,1040449725315375251),(1374,1121520016837714127),(1394,1121528813870399654),(1401,12684951709),(1403,15503540393),(1405,12416549017),(1406,16174096465),(1416,1794106),(1420,1794162),(1427,102815814008966),(1429,15772000398),(1451,16711622828),(1452,75264155684704447117074579),(1454,119857237205085),(1459,56826413423925238221193367),(1464,1013429776415981724),(1466,16711491744),(1471,15503999111),(1472,123709286916241),(1481,128655344214185),(1485,132506655137993),(1487,12617949363),(1510,1117015867252736089),(1514,1269899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456429 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d743c4818f1621 0x136c03381830102 0x1422784d7090e 0x132033c149004a) (w 0x6406680590342 0x135c0d2828d025e 0x94033844f09b6 0xae4005404d8292)) (q (w 0x7040c580de80b3 0x16405e844f09b6 0x256408e8383008a 0x136c26b8b810892) (w 0x9402680cb089e 0x28bc01240458292 0x2114012404d8292 0x164158816a80b3))) (q (q (w 0x49c0774059804a 0x1443be40678366 0x1ddc3488b190f06 0x1c6a028c75d092e) (w 0x125c028866903a2 0x5bc3c489fd0eee 0x524127827304ee 0xa64012800d0eea)) (q (w 0x1d74022877f1442 0x68a028c69300b2 0x9e4028405982e2 0x6744c9802480a3) (w 0xaf203ac04500a2 0x1d40a4816f0566 0x1340228051033a 0x1341398020809b)))) (q (q (q (w 0x14403a819d004a 0xec3c24021808a 0xee14c819a804b 0x6ea022c4270031) (w 0x5ec0eb404d80f2 0x2bf410b405182b2 0x83a03ac2590242 0x1df2007c00f0022)) (q (w 0x1dec3c08779040e 0xbe006802e8023 0x1dea03cc46b0eb9 0xb8c06a4045808a) (w 0x1254101407b8032 0xbcc0df408186ea 0x15f2047c20303d2 0x81420f40b18046))) (q (q (w 0x2d64f3823d148e 0x58c26b80991285 0x2b60b080ac8133 0x256a05dc15b1461) (w 0x2f61ca82eb02b6 0x1362028c20d00a1 0x32e1158943157a 0x26404f845d1285)) (q (w 0x13644ae83aa8133 0x93c0b88026819b 0x7ec32d81df0346 0x5da013c1030c32) (w 0x2f2067c39900da 0x2f60ad818500fe 0x5ba029c06d00a5 0x2cac162894f032e))))) (q (q (q (q (w 0x90206ac06d03b2 0x14c1618b930436 0x14e06a82c500da 0x2dd453f80d30145) (w 0x340a78373103e 0x28e3c081fb125a 0x121c2f186590909 0x163447783ad0146)) (q (w 0x1bcc3c084df0b12 0x28e09b86d503f6 0x23b43ae846b0e89 0x34e3c488ef0092) (w 0x207c06ac08303f9 0x1bf405180d300a2 0x7ac3c1877f0372 0x112051c1110eee))) (q (q (w 0x40443480af00e2 0x176c0518b18808b 0x27ac0dd40a380a6 0x28e3bb80a31632) (w 0x1e141b9894f00f9 0x21a40698311003e 0x1ddc0dc86fd0202 0x28c3bf872f0efa)) (q (w 0x1d72029c69100a6 0x40435481170106 0x6e438781030c32 0x14c3c1877d0eee) (w 0xc443c240538146 0x43a041c77d0e5e 0x1dd2051c77b06e6 0x1d12029c00d00a6)))) (q (q (q (w 0x124476875d087a 0x3d437e878911de 0x1dfc08480008093 0x3043ae40db801a) (w 0x1864387872f04ea 0x6e4024837b0d52 0x1de400081010206 0x1dfc00687770efa)) (q (w 0x53a06fc0530bb6 0x19a074c109070a 0x1dec27086c304a6 0x542c4829d075a) (w 0x13b42d1803311fa 0x1bcc081865f03d6 0x3c121401583f6 0x6243bd81b7085a))) (q (q (w 0x16242c685a1075a 0x22ec2138231066e 0x1e140f5804100d6 0x1a343bb87790f02) (w 0x7ec379810110d2 0x13ea007c1370daa 0x352019c503029a 0x1dfc06f80530212)) (q (w 0x1ddc024877e80cf 0x20740858b568093 0x12400682c50586 0x4e2024c06701be) (w 0x1243484067805e 0x213412f816681ab 0x154c28c85bd04aa 0xdac02082a300d6)))))) (q (q (q (q (q (w 0x1ddc3bc87850f12 0x1c3c370810110d2 0x1c43c4406b8372 0x464397891b0182) (w 0x8ec179837b07c2 0x7c0e281f1022a 0x20458c877d0d0e 0x1de408086a910d2)) (q (w 0x14c06a877f0eee 0x7e00687750092 0xe0401c83b30cf9 0x7b43038283042a) (w 0x1aa43ae813d058e 0x55c04140398202 0x7c08088690072 0x1dfc3bb853706ae))) (q (q (w 0xe62ed877d0f0a 0x6621380190fed 0x542024c49705c1 0xa84307829b04a2) (w 0x8a417a819303ba 0x1cbc0e5803d01ee 0x1d14024875d02ae 0x1b84387812d01f6)) (q (w 0x6e4434865f0c32 0x1dfc3c281010206 0xe601c801f0eee 0x3a201ec5530091) (w 0x12601c877f0bb6 0x13b431f824f0025 0x3c3a280850ba6 0x3ec24a850b0326)))) (q (q (q (w 0x1e0c1b5806b045a 0x21a432f86e10092 0x40c0dc814f084e 0x4240f580410202) (w 0x1ddc3bf87790f0a 0x1a44007c039003e 0x55c58c80828027 0x1ddc3c2803d0eba)) (q (w 0x4040dc88690e1e 0x4c3c1800f003e 0x51411b400f8efe 0x1f2009c7450f12) (w 0xdcc2d085d104de 0x176c3438001011e 0x14dc2b684270872 0x6e4387810110d2))) (q (q (w 0x7140624039801a 0x3c3a280130072 0xa7c2ed804c8073 0x1ddc01c81530eba) (w 0x8ba01cc691003e 0x292406e819f038e 0x22ec0f5858901a6 0x40c30c8781001a)) (q (w 0x7ec37981b90dfa 0x1d7408b8054807b 0x1e0c00f81530083 0x186408086a90eee) (w 0xe40dc870f0206 0x109c18d80c68093 0x5c00081c506e6 0x1240068b190efa))))) (q (q (q (q (w 0x3c3c18777007a 0xdec0fe40018072 0x5e0ae81530e5e 0x67c006815f01b9) (w 0x1d140a28074807b 0x645e6404982ba 0x54c0098b188033 0x1141c284970eba)) (q (w 0x4e000801f0f12 0xdcc03b810f0e89 0x2843bd897913ce 0x40443480130a3e) (w 0x1cba009c00f0002 0x1e24024814501c2 0x60401840458e8a 0xc610681eb15ca))) (q (q (w 0xc44bc80ff0145 0x21a432f8745008a 0x1de40808103002e 0x400f87770026) (w 0x892000c00f0072 0x7ac2d181310472 0x6000877e801f 0x1dec3a280650009)) (q (w 0x940ad81bd04b2 0x1e243bb80b911de 0x7ec37981b90dfa 0x162ed877d0d22) (w 0x23bc09240138002 0x5e3bb87811176 0x7e58c81fb0de6 0x2243a28427017d)))) (q (q (q (w 0x45c3ae815b01da 0x1e043c487830efa 0x40435487770f0a 0x6e438781030c32) (w 0x117c046401f803e 0x136c397804f0086 0xdcc104837d09b2 0x1e0c3bc850d01e6)) (q (w 0x343c287810f12 0x4009801f803e 0x13c18181408027 0x118413b84db09ae) (w 0xe60268690804b 0x10e3ae829f0bb6 0xbe0178b570589 0xe63ae829f0071))) (q (q (w 0xbc021c15b0085 0x2574065402f8eee 0x45c170877d090e 0xa2022c0b70eba) (w 0x109c22683e9012a 0x135c0ea875d0666 0x93c14c8af3019a 0xb141618b75090e)) (q (w 0x1cbc10881dd00ae 0x1de43a28785001a 0x26424381f08053 0x114014808b013e) (w 0xa60968783004a 0x44418683ad0909 0x7ac0dd89770b1a 0x1b540fd86f31176))))))) (q (q (q (q (q (q (w 0x121c58c8783026e 0x45c14f82e10efa 0x4b4014815b0eba 0x1ddc3c287810f06) (w 0x186408086a90c52 0xbc0dc870f0206 0x8ac22e80ca8053 0x40148012805f)) (q (w 0x1d7407586908027 0x176c3be80fd02b6 0x1e243bb80130002 0x13c518808c808b) (w 0xc644a783a100ce 0x1263bc8781001a 0x1d1412c800f0d21 0x1bf4379804902c2))) (q (q (w 0x40c0dc81fb0cbe 0x1ddc3c08789008a 0x102007c0130002 0x1aa43bb80fd02b6) (w 0x40c30c87830202 0x1bcc00b81b90e1e 0x1a405d404183f6 0x45c3ae82eb011a)) (q (w 0x1043bc8b190efa 0x186438786f3002e 0x40c0dc81fb0d52 0x1e043c487830202) (w 0x3c00bc00d0eee 0x13a007c0130002 0x61430480b316e2 0x1163bb80430083)))) (q (q (q (w 0x18640f5803d0509 0x1ddc3ae829f0206 0x1d7408b877d1632 0x56c35486190e1e) (w 0x10408081030372 0xf602287770f06 0x3e0008013001e 0x1ddc2ed80150ef9)) (q (w 0x4e34885370f12 0x6cc58c4015801e 0x2c6401d82c28083 0xee3c187890f0a) (w 0x1d74076807f0055 0x2bdc3574045822e 0x45c111875d033e 0x1df40228779025a))) (q (q (w 0x1e0c3c487770076 0x40c30c81010d52 0xca01dc1b90e1e 0x2c64106813102e2) (w 0x964081865f0eee 0x1e2401d81610e8a 0xcc08b877c8067 0x1c3c01d815b0eba)) (q (w 0x40c0dc86a90c32 0x1ddc00a87830202 0x1dea00ac00f0002 0x23bc0de404d8042) (w 0x13421781b280a7 0x4fc1598a2080ab 0x15e3c4827716ae 0x1dfc349824f00aa))))) (q (q (q (q (w 0x1e202ac6910002 0x2c643be802b022e 0x6e4387842f0366 0x4dc35181030c32) (w 0x1ddc349824f00ae 0x1e0c000804d0042 0x343ba80550efe 0xa1408d81a28003)) (q (w 0x40c30c865f03d6 0x584399829f1632 0x2dc017877b0eba 0x1ddc000803301a2) (w 0xb43c4402f8bb6 0x109c58c805111de 0x2e6c3a28943123e 0x42ed802f015a))) (q (q (w 0xe2017c00f005b 0x1ec3bd8053016e 0x7ec37987770efa 0xbc00780010d22) (w 0x124438782e08067 0x4b405b875d0372 0x1ddc017877d002a 0x45a028c0010066)) (q (w 0x1d7438786a90c32 0x2f40dc81010206 0x1ddc3c1877d00a2 0xbe0008033005e) (w 0x9d402980b70eb9 0x1bcc2ed80e30efa 0x7ec38786a90c32 0x1ddc0dc81010206)))) (q (q (q (w 0x14dc017804d0002 0x3f4014801e8067 0x2dc3c440298002 0x1df408b80450eba) (w 0x1ddc3c18029005a 0x1aa40dc870f0292 0xcc08186190202 0x122014c02f0002)) (q (w 0x400780050292 0x1601480130f12 0x16c26b844d0355 0x1df401c86250502) (w 0x1ddc00680250bb6 0x434881010d3a 0x1ddc0008043000a 0x1400b801e800b))) (q (q (w 0x52401d400f8002 0x140078001002a 0x2e6c02781f28027 0x5600780010026) (w 0x5e26b84270081 0x1d7414f81d11631 0x1d1412c801702b6 0x2e6c4a181030f12)) (q (w 0x1ddc00780010026 0x2ec3ae4017802a 0x12c3be81170056 0x6e438787830f12) (w 0x40c30c81010d52 0x2e6c3bb8015002e 0x3c00080050026 0x135c2268094801f)))))) (q (q (q (q (q (w 0x7ac0c68487004e 0x4e0068b1901ea 0x73413f81750eb9 0x1e0c01280130efa) (w 0x542009c12d0f0a 0x186428585a11486 0x40c07981d50cbe 0x73413f40158f0a)) (q (w 0xa7c00a8b190efa 0x4c0ad82090eba 0x1e0c3bc8785025a 0x400280290eee) (w 0xc43bb4013801e 0xf40f781030cbe 0x3c00080050026 0x9f4000c00d0eea))) (q (q (w 0x3e2ee8000800b 0x1eb2009c1a90fbd 0x563c281a90252 0x8ba009c0130fd1) (w 0xfa00bc7cf02e6 0x177c000401f88e2 0x5e00b87d0804b 0x2013c1f50001)) (q (w 0x6bc0004029854e 0xb614980008057 0x2017c2950001 0x47c00040318556) (w 0xe614b80008067 0x201dc1a10001 0x69c000403d8522 0x10e0d680008083)))) (q (q (q (w 0x2022c2a90001 0xabc0004049851e 0x13e45f80008097 0x2028c0050c8d) (w 0x1bc4000405396ce 0x15e2d8800080ab 0x202dc0e50001 0x1c5c00040658186)) (q (w 0x1a64fe800080cf 0x2035c8770001 0x27d40004071810e 0x1de049800080eb) (w 0x2001c0030001 0x2c9c00040798152 0x1f6086800080f7 0x17a000c01b0001))) (q (q (w 0x6a400c4005800a 0x93c0fb8afb0ff2 0x1e0c15f819f0026 0x7e200cc00f0082) (w 0x6200dc7c50aa6 0x55c16c4019807a 0x1d416c405f82a6 0x1ac400a875d08d6)) (q (w 0x10bc00840158372 0x4c00a8021009a 0x6400780170f06 0x6a008c025033e) (w 0xa6401c4013803e 0xaec16e86df03c6 0x1e0c3bf80130f92 0x6e43878789001e))))) (q (q (q (q (w 0x7ec37982011046 0xbc01d80250022 0x1e0c00987848023 0x3c10088230f12) (w 0x1dfc01d80250022 0x2d743344011800a 0xafc14c80310f12 0x1f40dc870f00de)) (q (w 0x1f409588d48027 0x3c0098010802b 0xafa009c03b004a 0x5e5248b5700ae) (w 0x4403e800f0026 0x52400040118efe 0x4600680108027 0x1da00cc06d00cd))) (q (q (w 0x6a43c1401b82c2 0x67c00fc7850f02 0x2540f04021801e 0xe54058404d8ef6) (w 0x7fa010c0110042 0x1df2033c2e5173e 0x1e043c18779047e 0x67c01082010db2)) (q (w 0x1e0a010c025001e 0x5c43c28781007e 0x1e24100882303a6 0x8400a800f0042) (w 0x4b41114021801e 0xfe3c187790efa 0x7a010c0210075 0x840cf8041002e)))) (q (q (q (w 0x1b65ba80dc803f 0x3740c882990ff9 0x1df43c2875d0922 0x1b40ad80150f06) (w 0x840078025003e 0x46006803b0022 0x5f40b7826d0099 0x104023817905a2)) (q (w 0xafa00ac20d006e 0xf400a81cf01ce 0x404007820d0d3a 0x5601d8011004a) (w 0x540cf8025007d 0x2bdc02b4015801e 0x54010c039003f 0x25c3e440478022))) (q (q (w 0x10bc06c80af038a 0x1b60338046809b 0x13416181610efd 0x5bc00c805511a2) (w 0xdc3bd806d004e 0x2bdc007820d0f12 0x5402480250022 0x17c465404d808e)) (q (w 0x21143bf80ab0406 0x15446882c302c2 0x21a4033802702de 0x124012804d0202) (w 0x540088af7008e 0x5602380491442 0xea023c2350345 0x5540314015802a)))))))) (q (q (q (q (q (w 0xcc402e807301f2 0x33c44d838b120a 0x10c020802b0022 0x53a024c023004a) (w 0xe9403a877f1196 0xd340a3404d86e6 0x1760b283a90f62 0x197c11081430e8d)) (q (w 0x1dec08081030d3a 0xff420483ad0012 0x1744aa84d109a6 0x1c0ec817109fe) (w 0x2dfc03d8049009a 0x87401280230afa 0x1724290824f043e 0x15c46a82bf04da))) (q (q (w 0x444b0800102de 0x8340218041002a 0x5401580130056 0x2401080108013) (w 0x241454882ce8027 0x12b400383fd0616 0x5840b58845020e 0x5bc135827b020a)) (q (w 0xafc01280a70136 0x19c02b85c903ae 0x4400a8af70002 0xec009800f0012) (w 0x1df424881348013 0x5601780088027 0x8604e80a50849 0xcc5ea832b0015)))) (q (q (q (w 0x8c009875c8047 0x44400880370ef6 0x3c10680150012 0x1ac3ae4023804a) (w 0x89c3bd813b00c2 0x1aa43c1877d0ef2 0x83401280230202 0x240888011001e)) (q (w 0x12441ca80f08047 0x1df4477875d0006 0x1ac01682bf049e 0x194008832b001e) (w 0x2400a80230f12 0xb609180008007 0x75c0e9802109fe 0x82a010c011130e))) (q (q (w 0x93c27f8095179a 0xafc016815d02c6 0x74c57b800100ae 0x1dd401081d70f12) (w 0x440eb8987000e 0x83401180150012 0x3401d8003001e 0xf413782be8003)) (q (w 0xac106835b02de 0xe00080410022 0x35a003c0130ef5 0x2a004c1e50266) (w 0xbb44c1400b809e 0x5bc025803900a6 0x11a009c2e30332 0x1dd404a81d302e2))))) (q (q (q (q (w 0xe40f1800501da 0x4400080130062 0x2d6402a40058006 0x4e10680110002) (w 0x154161827702c9 0x2bdc0b7801900ae 0x5600880010006 0x93c04a81df0ee9)) (q (w 0xe40f180550036 0x5bc009801500ae 0x44002800f15ee 0xe2002c00b0006) (w 0x2c00280270052 0x9406d80058006 0x4e00f80108017 0xe402982ed0629))) (q (q (w 0xc000800b0026 0x5bc02280388017 0x4e001801115ee 0xfc113803500a1) (w 0x7fc0d180910192 0x5bc0da801303c6 0x197c3bd82d502e2 0x404081800b0d52)) (q (w 0x3c1068af70eea 0x1401280030022 0xb5404a80588017 0x174406d844d067a) (w 0xe40f182190426 0x1dd4081865f0052 0x94002800b00b6 0x1600180110002)))) (q (q (q (w 0x2a8c004400b80d6 0x24003875c8013 0x3c10680250016 0x1e00281110022) (w 0x1df43ae84910475 0x3c03581010d52 0x1401280070222 0x76c02d801c800b)) (q (w 0x5240344007830e 0x1c0028af702de 0x52403c80110006 0x40018007000a) (w 0x261a001c03b0022 0x27fc05a8053013a 0x1bac0eb828102f6 0x564038816f12f2))) (q (w 0x44007803b041a 0x140b68016800b 0x340008003001e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h23 h55 h59 h61 h62 h79 h88 h95 h96 h97 h119 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2456429 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1286 u81 81),Z2171,(R u63 Z3272 63)⟩,⟨Z374,Z1452,(R u125 Z2310 125),Z3670⟩,⟨Z599,(R u98 Z1837 98),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z952,Z2028,Z2912,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1331 82),(R Z2220 u123 123),Z3384⟩,⟨(R u65 Z447 65),(R u62 Z1519 62),Z2359,Z3733⟩,⟨Z651,Z1881,Z2679,Z3882⟩,⟨Z1032,Z2054,Z2965,Z4061⟩⟩,⟨⟨(R u65 Z233 65),Z1381,Z2242,Z3510⟩,⟨Z516,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2435,Z3773⟩,⟨Z716,Z1929,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z1100,(R Z2088 u33 33),(R Z3093 u59 59),Z4122⟩⟩,⟨⟨Z307,Z1424,Z2268,Z3589⟩,⟨Z565,Z1780,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826⟩,⟨(R u96 Z822 96),(R Z1984 u55 55),Z2783,Z3945⟩,⟨(R (R Z1203 u23 23) u32 32),(R u34 Z2119 34),(R (R u125 Z3175 125) u126 126),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),Z2183,Z3323⟩,⟨Z388,(R Z1471 u61 61),Z2331,Z3683⟩,⟨Z613,(R u98 Z1841 98),(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨(R Z967 u81 81),Z2039,(R (R Z2934 u59 59) u61 61),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z159,Z1343,Z2226,Z3437⟩,⟨Z455,(R u96 Z1528 96),Z2370,Z3739⟩,⟨(R Z665 u79 79),Z1893,Z2690,Z3886⟩,⟨(R u87 Z1052 87),Z2059,(R u62 Z2977 62),Z4104⟩⟩,⟨⟨Z244,(R Z1391 u123 123),Z2253,Z3525⟩,⟨Z532,(R u98 Z1735 98),Z2460,Z3787⟩,⟨Z777,(R u98 Z1942 98),(R u125 Z2743 125),Z3924⟩,⟨(R u82 Z1119 82),Z2094,Z3112,Z4129⟩⟩,⟨⟨(R u87 Z332 87),Z1429,Z2276,Z3596⟩,⟨Z572,(R Z1794 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3830⟩,⟨(R u82 Z906 82),Z1997,(R (R Z2801 u114 114) u126 126),Z3952⟩,⟨Z1242,(R u34 Z2134 34),(R u62 (R Z3199 u61 61) 62),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1311,(R Z2195 u59 59),Z3331⟩,⟨Z406,(R u125 Z1482 125),(R u62 Z2339 62),Z3703⟩,⟨Z618,Z1860,Z2654,Z3874⟩,⟨(R u18 Z981 18),Z2043,(R u125 Z2944 125),Z4045⟩⟩,⟨⟨(R u1 Z199 1),Z1355,Z2230,Z3456⟩,⟨Z472,(R u96 Z1538 96),(R Z2380 u126 126),Z3758⟩,⟨Z671,(R Z1903 u97 97),(R Z2696 u114 114),Z3902⟩,⟨(R u87 Z1065 87),Z2067,Z3001,Z4110⟩⟩,⟨⟨Z262,Z1397,Z2257,Z3553⟩,⟨Z548,Z1746,Z2476,Z3800⟩,⟨Z795,(R u98 Z1949 98),Z2753,Z3931⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z2103,(R (R Z3120 u123 123) u128 128),Z4136⟩⟩,⟨⟨(R u87 Z345 87),Z1436,Z2294,Z3620⟩,⟨Z587,(R u34 Z1802 34),Z2598,Z3835⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R Z2881 u55 55),Z3958⟩,⟨Z1264,(R u98 Z2152 98),(R u63 Z3236 63),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1323 82),Z2205,Z3339⟩,⟨(R u65 Z434 65),Z1500,(R u62 Z2348 62),Z3719⟩,⟨Z637,Z1872,Z2665,Z3878⟩,⟨(R u82 Z1000 82),Z2047,(R u125 Z2955 125),Z4055⟩⟩,⟨⟨(R u1 Z213 1),(R Z1367 u59 59),Z2236,Z3491⟩,⟨Z492,(R (R (R Z1574 u15 15) u23 23) u32 32),(R u63 Z2394 63),Z3762⟩,⟨Z694,(R u34 Z1916 34),Z2706,Z3909⟩,⟨(R u18 Z1081 18),Z2077,(R (R Z3017 u114 114) u126 126),Z4118⟩⟩,⟨⟨(R Z294 u66 66),Z1404,Z2262,Z3574⟩,⟨(R Z560 u79 79),Z1765,(R (R Z2485 u111 111) u128 128),Z3806⟩,⟨Z818,Z1969,(R u62 Z2767 62),Z3937⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R Z2114 u97 97),(R u127 (R u125 Z3163 125) 127),Z4153⟩⟩,⟨⟨Z357,Z1440,(R Z2302 u61 61),Z3639⟩,⟨Z594,(R u98 Z1827 98),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R (R Z940 u17 17) u23 23),Z2019,(R (R Z2906 u119 119) u128 128),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1274,(R u98 Z2161 98),(R u63 (R u62 Z3266 62) 63),Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,Z2175,Z3317⟩,⟨Z375,Z1458,(R u125 Z2319 125),Z3675⟩,⟨Z601,(R u98 Z1838 98),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u87 Z960 87),Z2029,Z2920,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3397⟩,⟨(R u65 Z449 65),(R u62 Z1520 62),Z2362,Z3735⟩,⟨Z652,Z1882,Z2680,Z3883⟩,⟨Z1043,Z2055,(R u62 Z2966 62),Z4062⟩⟩,⟨⟨(R u65 Z237 65),(R Z1388 u95 95),Z2243,Z3512⟩,⟨Z520,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z2456,Z3774⟩,⟨Z718,(R u98 Z1932 98),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u82 Z1107 82),(R Z2089 u33 33),(R Z3094 u59 59),Z4124⟩⟩,⟨⟨(R (R Z326 u15 15) u23 23),(R u96 Z1425 96),Z2269,Z3591⟩,⟨Z567,Z1789,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3827⟩,⟨(R u96 Z823 96),Z1985,Z2789,Z3949⟩,⟨Z1235,(R u34 Z2122 34),(R u62 Z3194 62),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1299 18),(R Z2191 u59 59),Z3325⟩,⟨(R Z402 u88 88),(R Z1473 u61 61),(R u62 Z2332 62),Z3684⟩,⟨Z615,Z1850,Z2647,Z3866⟩,⟨(R u18 Z971 18),Z2040,(R (R Z2935 u59 59) u61 61),Z4038⟩⟩,⟨⟨Z184,Z1346,Z2227,Z3439⟩,⟨Z459,(R u96 Z1529 96),(R Z2376 u126 126),Z3741⟩,⟨(R Z666 u79 79),Z1894,Z2691,Z3895⟩,⟨(R u87 Z1053 87),Z2060,(R u62 Z2978 62),Z4105⟩⟩,⟨⟨Z247,(R (R Z1392 u95 95) u123 123),Z2254,Z3534⟩,⟨Z541,(R u98 Z1736 98),Z2461,Z3789⟩,⟨Z788,(R u98 Z1943 98),(R u125 Z2744 125),Z3928⟩,⟨(R u82 Z1120 82),Z2097,Z3117,Z4130⟩⟩,⟨⟨Z333,Z1430,Z2277,Z3601⟩,⟨Z580,(R Z1795 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3831⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),(R (R Z2804 u114 114) u126 126),Z3955⟩,⟨Z1248,(R u98 Z2145 98),(R u62 (R Z3200 u61 61) 62),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1316 82),(R Z2196 u59 59),Z3333⟩,⟨(R u1 Z417 1),(R u125 Z1483 125),(R u62 Z2341 62),Z3706⟩,⟨Z625,Z1866,Z2655,Z3875⟩,⟨(R u18 Z983 18),Z2044,(R u125 Z2945 125),Z4048⟩⟩,⟨⟨(R u1 Z207 1),(R Z1363 u59 59),Z2231,Z3458⟩,⟨Z478,(R u96 Z1540 96),(R u63 Z2385 63),Z3759⟩,⟨Z674,Z1905,(R Z2697 u114 114),Z3906⟩,⟨(R Z1074 u81 81),Z2070,Z3007,Z4111⟩⟩,⟨⟨Z281,Z1398,Z2258,Z3560⟩,⟨Z554,Z1752,Z2479,Z3801⟩,⟨(R u96 Z815 96),(R u98 Z1950 98),(R u62 Z2755 62),Z3934⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2106,(R (R Z3122 u123 123) u128 128),Z4137⟩⟩,⟨⟨(R Z348 u79 79),(R u96 Z1437 96),(R Z2297 u61 61),Z3632⟩,⟨Z588,(R u34 Z1810 34),Z2604,Z3837⟩,⟨Z925,Z2011,(R Z2883 u55 55),Z3959⟩,⟨Z1265,(R u98 Z2154 98),(R u63 Z3246 63),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1325 82),Z2211,Z3341⟩,⟨(R u65 Z440 65),(R u62 Z1507 62),(R u62 Z2349 62),Z3721⟩,⟨(R Z639 u15 15),(R Z1874 u33 33),Z2666,Z3879⟩,⟨(R u82 Z1011 82),Z2051,(R u125 Z2956 125),Z4056⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2239,Z3495⟩,⟨Z504,(R u96 Z1644 96),(R u63 Z2396 63),Z3763⟩,⟨Z695,(R u34 Z1917 34),Z2710,Z3912⟩,⟨(R u18 Z1082 18),Z2080,Z3071,Z4119⟩⟩,⟨⟨(R Z295 u66 66),Z1410,Z2265,Z3575⟩,⟨(R Z561 u79 79),Z1766,(R (R Z2486 u111 111) u128 128),Z3809⟩,⟨(R u96 Z819 96),(R Z1979 u55 55),(R u62 Z2768 62),Z3938⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2115 u97 97),(R u127 (R u125 Z3164 125) 127),Z4154⟩⟩,⟨⟨Z365,Z1444,Z2307,Z3641⟩,⟨Z596,(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u87 Z948 87),Z2020,(R (R (R Z2907 u88 88) u119 119) u128 128),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1277,(R u98 Z2163 98),(R u63 (R u62 Z3267 62) 63),Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2177,Z3318⟩,⟨Z381,(R Z1469 u61 61),(R Z2324 u111 111),Z3680⟩,⟨Z608,(R u98 Z1839 98),(R Z2644 u123 123),Z3862⟩,⟨(R u87 Z961 87),Z2030,Z2922,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z146,Z1341,(R (R Z2222 u111 111) u123 123),Z3399⟩,⟨(R u65 Z450 65),(R Z1521 u32 32),Z2364,Z3737⟩,⟨Z653,Z1887,Z2681,Z3884⟩,⟨(R (R Z1044 u17 17) u23 23),Z2057,(R u62 Z2971 62),Z4063⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),Z2250,Z3517⟩,⟨Z521,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z2458,Z3784⟩,⟨Z720,(R u98 Z1936 98),(R u125 Z2735 125),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2091,(R Z3096 u59 59),Z4127⟩⟩,⟨⟨(R u87 Z329 87),(R u96 Z1426 96),Z2271,Z3594⟩,⟨Z568,Z1790,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3828⟩,⟨(R Z825 u79 79),Z1988,Z2795,Z3950⟩,⟨Z1236,(R u34 Z2126 34),(R u62 Z3195 62),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1303 18),(R Z2193 u59 59),Z3327⟩,⟨(R Z403 u88 88),Z1478,Z2333,Z3686⟩,⟨Z616,Z1852,Z2652,Z3868⟩,⟨(R u18 Z972 18),Z2041,(R (R Z2938 u59 59) u61 61),Z4039⟩⟩,⟨⟨(R Z190 u66 66),Z1347,Z2228,Z3445⟩,⟨Z460,Z1532,(R Z2378 u126 126),Z3756⟩,⟨(R Z667 u79 79),(R Z1899 u97 97),Z2692,Z3896⟩,⟨(R u87 Z1063 87),Z2064,Z2994,Z4108⟩⟩,⟨⟨Z249,(R (R Z1393 u95 95) u123 123),Z2255,Z3546⟩,⟨Z542,(R u98 Z1739 98),Z2472,Z3791⟩,⟨Z790,(R u98 Z1944 98),(R u125 Z2746 125),Z3929⟩,⟨(R Z1126 u88 88),Z2100,(R (R Z3118 u123 123) u128 128),Z4131⟩⟩,⟨⟨(R u87 Z336 87),(R u96 Z1432 96),Z2283,Z3609⟩,⟨Z581,(R Z1796 u97 97),Z2594,Z3832⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z2859,Z3956⟩,⟨(R Z1256 u17 17),(R u98 Z2148 98),(R u62 (R Z3201 u61 61) 62),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1319 82),Z2198,Z3335⟩,⟨(R u1 Z421 1),(R u125 Z1493 125),(R u62 Z2343 62),Z3716⟩,⟨Z627,Z1867,Z2656,Z3876⟩,⟨Z995,Z2045,Z2946,Z4053⟩⟩,⟨⟨(R u1 Z211 1),(R Z1364 u59 59),Z2232,Z3488⟩,⟨Z486,(R Z1551 u126 126),(R u63 Z2388 63),Z3760⟩,⟨Z676,(R u34 Z1906 34),(R Z2699 u114 114),Z3907⟩,⟨Z1076,Z2074,(R (R Z3013 u114 114) u126 126),Z4112⟩⟩,⟨⟨Z283,Z1402,Z2259,Z3570⟩,⟨Z558,Z1754,(R (R Z2482 u111 111) u128 128),Z3803⟩,⟨Z816,Z1955,(R u62 Z2761 62),Z3935⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),(R Z2111 u97 97),(R u127 (R u125 Z3161 125) 127),Z4138⟩⟩,⟨⟨Z353,(R u96 Z1438 96),(R Z2299 u61 61),Z3635⟩,⟨Z590,(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨Z926,Z2013,(R Z2884 u55 55),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1267,(R u98 Z2157 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3342⟩,⟨(R u65 Z443 65),(R u62 Z1509 62),Z2356,Z3722⟩,⟨(R Z644 u15 15),(R Z1875 u33 33),(R Z2671 u50 50),Z3880⟩,⟨(R Z1021 u88 88),Z2052,(R u125 Z2957 125),Z4059⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2240,Z3496⟩,⟨(R Z510 u66 66),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u63 Z2399 63),Z3764⟩,⟨Z697,(R u34 Z1918 34),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u18 Z1087 18),Z2083,Z3085,Z4120⟩⟩,⟨⟨(R Z296 u66 66),Z1414,Z2266,Z3577⟩,⟨(R Z563 u79 79),Z1777,Z2488,Z3816⟩,⟨(R u96 Z820 96),(R Z1982 u55 55),(R Z2776 u50 50),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1198,(R Z2116 u97 97),(R u127 (R u125 Z3165 125) 127),Z4155⟩⟩,⟨⟨Z366,Z1447,(R u125 Z2308 125),Z3661⟩,⟨Z597,(R u98 Z1829 98),Z2624,Z3858⟩,⟨(R u87 Z950 87),Z2021,(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1282 u81 81),Z2166,(R u63 Z3269 63),(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),Z2181,Z3319⟩,⟨Z386,(R Z1470 u61 61),Z2329,Z3682⟩,⟨Z610,(R u98 Z1840 98),(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨(R u87 Z962 87),Z2031,(R (R Z2933 u59 59) u61 61),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z158,Z1342,Z2223,Z3432⟩,⟨(R u65 Z452 65),(R u96 Z1527 96),Z2368,Z3738⟩,⟨Z663,Z1892,Z2682,Z3885⟩,⟨(R u87 Z1051 87),Z2058,(R u62 Z2972 62),Z4103⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),Z2252,Z3524⟩,⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2459,Z3786⟩,⟨Z722,(R u98 Z1937 98),Z2736,Z3923⟩,⟨(R u82 Z1109 82),Z2093,Z3111,Z4128⟩⟩,⟨⟨Z330,(R u96 Z1427 96),Z2273,Z3595⟩,⟨Z569,Z1792,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3829⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1991,(R (R Z2800 u114 114) u126 126),Z3951⟩,⟨Z1239,(R u34 Z2131 34),(R u62 (R Z3198 u61 61) 62),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),(R Z2194 u59 59),Z3328⟩,⟨(R Z405 u88 88),(R u125 Z1480 125),Z2336,Z3697⟩,⟨Z617,Z1854,Z2653,Z3873⟩,⟨(R u18 Z974 18),Z2042,(R u125 Z2943 125),Z4040⟩⟩,⟨⟨(R Z191 u66 66),Z1353,Z2229,Z3446⟩,⟨Z471,Z1534,(R Z2379 u126 126),Z3757⟩,⟨(R Z668 u79 79),(R Z1901 u97 97),Z2693,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u87 Z1064 87),Z2065,Z2995,Z4109⟩⟩,⟨⟨Z261,Z1394,Z2256,Z3547⟩,⟨Z547,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2474,Z3792⟩,⟨Z792,(R u98 Z1948 98),(R Z2749 u119 119),Z3930⟩,⟨(R u87 Z1167 87),Z2102,(R (R Z3119 u123 123) u128 128),Z4135⟩⟩,⟨⟨(R u87 Z342 87),(R u96 Z1433 96),Z2285,Z3613⟩,⟨Z586,(R u34 Z1801 34),Z2597,Z3833⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2009 u111 111) u119 119),(R Z2880 u55 55),Z3957⟩,⟨Z1262,(R u98 Z2151 98),(R u63 Z3235 63),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1322 82),Z2200,Z3337⟩,⟨(R u1 Z426 1),(R Z1494 u95 95),(R u62 Z2345 62),Z3718⟩,⟨Z628,Z1868,Z2664,Z3877⟩,⟨(R u82 Z998 82),Z2046,Z2948,Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R Z1366 u59 59),Z2233,Z3489⟩,⟨Z491,(R u63 Z1566 63),(R u63 Z2390 63),Z3761⟩,⟨Z677,(R u34 Z1910 34),Z2700,Z3908⟩,⟨(R u18 Z1077 18),Z2076,(R (R Z3016 u114 114) u126 126),Z4115⟩⟩,⟨⟨Z287,Z1403,Z2261,Z3572⟩,⟨(R Z559 u79 79),Z1763,(R (R Z2484 u111 111) u128 128),Z3805⟩,⟨(R u96 Z817 96),Z1958,(R u62 Z2762 62),Z3936⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R Z2112 u97 97),(R u127 (R u125 Z3162 125) 127),Z4139⟩⟩,⟨⟨Z356,(R u96 Z1439 96),(R Z2300 u61 61),Z3637⟩,⟨Z591,(R u98 Z1826 98),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨Z937,Z2016,Z2897,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1273,(R u98 Z2160 98),(R u63 (R u62 Z3265 62) 63),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3343⟩,⟨(R u65 Z446 65),(R u62 Z1510 62),Z2357,Z3724⟩,⟨Z650,Z1880,Z2678,Z3881⟩,⟨Z1023,Z2053,(R Z2962 u123 123),Z4060⟩⟩,⟨⟨(R u65 Z232 65),Z1375,Z2241,Z3506⟩,⟨Z512,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z2404 u15 15),Z3765⟩,⟨Z699,(R u34 Z1922 34),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u18 Z1094 18),(R Z2086 u33 33),(R Z3092 u59 59),Z4121⟩⟩,⟨⟨Z300,(R u96 Z1421 96),Z2267,Z3579⟩,⟨(R Z564 u79 79),Z1778,Z2499,Z3823⟩,⟨Z821,(R Z1983 u55 55),Z2782,Z3944⟩,⟨Z1201,Z2117,(R u127 (R u125 Z3166 125) 127),Z4156⟩⟩,⟨⟨Z369,Z1448,Z2309,Z3665⟩,⟨Z598,(R u98 Z1836 98),Z2630,Z3859⟩,⟨Z951,Z2027,(R (R (R Z2910 u88 88) u119 119) u128 128),(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z1285 u81 81),Z2170,(R u63 Z3270 63),(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
