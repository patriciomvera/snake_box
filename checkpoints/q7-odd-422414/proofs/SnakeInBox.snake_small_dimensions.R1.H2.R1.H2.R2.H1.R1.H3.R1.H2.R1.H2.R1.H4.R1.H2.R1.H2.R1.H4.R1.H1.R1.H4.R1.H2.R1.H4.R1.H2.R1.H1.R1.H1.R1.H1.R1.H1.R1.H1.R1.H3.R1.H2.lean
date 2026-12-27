import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2546432 : Store4 := (node (node (node (node (node (lf 90119) (lf 1071953480082866342) (lf 1522263958689046546) (lf 134706483716275)) (node (lf 96216999387271) (lf 7852171315) (lf 1117015867454570696) (lf 1949918)) (node (lf 51129505521691) (lf 102816283967642) (lf 1013431976714698912) (lf 3244397)) (node (lf 7046766631) (lf 14564335817) (lf 131407411962027) (lf 123157785346106))) (node (node (lf 10134610055) (lf 62126769446929) (lf 7852466261) (lf 13724936101522781667380)) (node (lf 5570224147) (lf 30790016974886) (lf 122059885199514) (lf 3260709)) (node (lf 2147663886) (lf 35738222010417) (lf 57181517430822) (lf 105562780467216)) (node (lf 58827831877675) (lf 5436448843) (lf 13429788191944845393964) (lf 128657222615126))) (node (node (lf 2885804043) (lf 132504104607913) (lf 47834326425623) (lf 66528306077753)) (node (lf 1237015) (lf 66524816023607) (lf 16980353229) (lf 3326259)) (node (lf 123156108116112) (lf 696397) (lf 66527500755017) (lf 1917034)) (node (lf 837765199746654346) (lf 5436399631) (lf 16175194343) (lf 133056611369066))) (node (node (lf 95118293082253) (lf 11289920815357093109778) (lf 53332287348809) (lf 1121530463204868280)) (node (lf 1946378259) (lf 1116998273120764072) (lf 53332555800609) (lf 3162451)) (node (lf 10847144907794660253702) (lf 127008023044231) (lf 1080992019110232232) (lf 105564793733166)) (node (lf 1062946280693907596) (lf 62128917192721) (lf 132507192074449) (lf 1062946280693907596)))) (node (node (node (lf 1204359) (lf 1071952929991475342) (lf 16309199059) (lf 134156727894194)) (node (lf 44533509398543) (lf 7852236853) (lf 14967087259) (lf 3227907)) (node (lf 121506840682651) (lf 68723839311931) (lf 63229100089443) (lf 3178869)) (node (lf 3837174995301750325256) (lf 14564270217) (lf 1071986469458690218) (lf 133053390143546))) (node (node (lf 13355901063) (lf 97318524526737) (lf 14564368595) (lf 136905641320629)) (node (lf 10134659219) (lf 101717107957927) (lf 68725987057741) (lf 3211559)) (node (lf 4362346525) (lf 35738154893360) (lf 131407143526599) (lf 131951059927056)) (node (lf 58827831861259) (lf 7315529805) (lf 132507057873069) (lf 126458870415456))) (node (node (lf 9597722763) (lf 1466419) (lf 47834259308566) (lf 66528238960696)) (node (lf 3691175943) (lf 11511056563710617616424) (lf 123709890928797) (lf 3350935)) (node (lf 1482921) (lf 1745101) (lf 13282160193960348811304) (lf 2064508)) (node (lf 1417261) (lf 5369282574) (lf 16040911023) (lf 136355548954736))) (node (node (lf 1140973575) (lf 133603213615283) (lf 66526963769417) (lf 68727262249052)) (node (lf 3959644171) (lf 33539064422427) (lf 53332488683552) (lf 3211609)) (node (lf 100616656707719) (lf 126458200121478) (lf 58830516477995) (lf 138550143057966)) (node (lf 26941189316623) (lf 132506252353737) (lf 1085498367919587536) (lf 26941189316623)))) (node (node (node (lf 1006706695) (lf 62125695688749) (lf 133605092909203) (lf 68727597867123)) (node (lf 7674566190327676371080) (lf 16443187381) (lf 14967005387) (lf 3326211)) (node (lf 990878240020267148) (lf 68723570860061) (lf 133606435250403) (lf 3252619)) (node (lf 12416589993) (lf 7181262859) (lf 1941613) (lf 123158187999296))) (node (node (lf 92918464454791) (lf 132503030849705) (lf 14832836821) (lf 139104933028021)) (node (lf 14161207443) (lf 101167352135846) (lf 12839366271999003951132) (lf 3244331)) (node (lf 6510092321) (lf 106115288670369) (lf 1071984270166999206) (lf 1277980)) (node (lf 102816082665643) (lf 14832738507) (lf 139104396091597) (lf 136354475212896))) (node (node (lf 13624270987) (lf 63225878454323) (lf 999917878962176198) (lf 136905641238713)) (node (lf 10256777044238822162438) (lf 136901614297269) (lf 139103053717661) (lf 3260741)) (node (lf 30239724216359) (lf 6912811079) (lf 132506789404873) (lf 117658213859356)) (node (lf 3288702989) (lf 7583965261) (lf 62129722499121) (lf 138555109113976))) (node (node (lf 3154239499) (lf 133603213598867) (lf 123709622509769) (lf 139104664527069)) (node (lf 102814874558603) (lf 32989308600346) (lf 123710025212113) (lf 3162467)) (node (lf 127005338427527) (lf 7047028807) (lf 58830449360938) (lf 123157516910646)) (node (lf 26391433494542) (lf 1080987069898653896) (lf 1085497268139327664) (lf 26391433494542)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 5973385299) (lf 68727597867093)) (node (lf 7674638256168252833928) (lf 31339772796967) (lf 999920077649821850) (lf 3244315)) (node (lf 2214780943) (lf 68723839311917) (lf 1892455) (lf 85771570872336)) (node (lf 8560118009301034123400) (lf 129206375243915) (lf 68726792478765) (lf 136352327729216))) (node (node (lf 92368641532038) (lf 106114751766673) (lf 14832803989) (lf 1135041812513849524)) (node (lf 46732801122323) (lf 1515577) (lf 16980386013) (lf 3244337)) (node (lf 123705863938193) (lf 12953452704) (lf 1908841) (lf 1572928)) (node (lf 102816082649227) (lf 14027432077) (lf 1080994218401956012) (lf 133056342933606))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 999917328870719638) (lf 136905574121656)) (node (lf 117657878806662) (lf 136902151184565) (lf 15101321431) (lf 3162443)) (node (lf 56628540203047) (lf 56630687883271) (lf 136905372803273) (lf 131951865233436)) (node (lf 11611234445) (lf 6510223377) (lf 62129655382064) (lf 11611234445))) (node (node (lf 122887) (lf 1089973376620322962) (lf 136904298930377) (lf 16980476124)) (node (lf 12550627467) (lf 12550815914) (lf 123709890961569) (lf 3211625)) (node (lf 1035927981128999046) (lf 14027399367) (lf 130307900334283) (lf 136351656640566)) (node (lf 131403519221927) (lf 1728595) (lf 63779392733266) (lf 131403519221927))))) (node (node (node (node (lf 155655) (lf 8781442908838841073806) (lf 1522279351851835410) (lf 134706483585203)) (node (lf 79174434898054) (lf 4094107701) (lf 1117015867454554312) (lf 3162371)) (node (lf 51131384569883) (lf 35738222026805) (lf 1013431976446263456) (lf 3309933)) (node (lf 3825606697) (lf 15638077641) (lf 131407411765419) (lf 126456320278586))) (node (node (lf 11208351879) (lf 91882494582086001678942224) (lf 5973385237) (lf 13724936103172250435636)) (node (lf 3422773267) (lf 30790016974870) (lf 1810525) (lf 3309861)) (node (lf 1745010702) (lf 35738222010401) (lf 56631426072614) (lf 123154966773776)) (node (lf 32438747488267) (lf 6241755211) (lf 13429788193594314162220) (lf 131955757547606))) (node (node (lf 5033287691) (lf 132503030800529) (lf 48384350765126) (lf 66528305946681)) (node (lf 3691175955) (lf 66524279136297) (lf 14832738461) (lf 3211577)) (node (lf 123158188531868) (lf 178126521466952) (lf 66527500754985) (lf 1966192)) (node (lf 1053944579064430763) (lf 5033746447) (lf 16175194287) (lf 136355146301546))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 66526963769431) (lf 2072701)) (node (lf 1946378251) (lf 1531963) (lf 53332555735073) (lf 3277139)) (node (lf 10847144912192706764806) (lf 126458200129735) (lf 1117020816129196200) (lf 123156980039726)) (node (lf 1433647) (lf 132506252353741) (lf 132507191877809) (lf 1433647)))) (node (node (node (lf 1204363) (lf 1450033) (lf 14295916691) (lf 134156727763122)) (node (lf 114909770817679) (lf 4279914871868140961812) (lf 14832787659) (lf 3260675)) (node (lf 121506840682645) (lf 33539064504349) (lf 194620672491619) (lf 3277173)) (node (lf 11879653543) (lf 8560262142083443769480) (lf 1071986469458493610) (lf 136351925076026))) (node (node (lf 13356032135) (lf 132503030849709) (lf 14832804051) (lf 139104664576213)) (node (lf 10403094675) (lf 101717107957911) (lf 53332555702301) (lf 3309863)) (node (lf 6509830173) (lf 35738154893344) (lf 131407143526567) (lf 133050571571216)) (node (lf 10994520702001000833034) (lf 5436448781) (lf 139104127639757) (lf 128657893703776))) (node (node (lf 13624254603) (lf 32439284441139) (lf 119311441748119) (lf 66528238829624)) (node (lf 5838659591) (lf 11511308765289750364200) (lf 139103322218701) (lf 3178821)) (node (lf 1482925) (lf 14228750536) (lf 13282196222757367775272) (lf 100066027552796)) (node (lf 3288703019) (lf 4966629390) (lf 1080995317913796782) (lf 138554572243056))) (node (node (lf 3154255887) (lf 102816619585683) (lf 12691900403601495457864) (lf 68727262249020)) (node (lf 10404224881745549475850) (lf 32439015923739) (lf 53332488618016) (lf 3244381)) (node (lf 127005875314855) (lf 1646665) (lf 59380809351242) (lf 102266795671606)) (node (lf 25841409253391) (lf 123709085524113) (lf 1085498367919587504) (lf 25841409253391)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 16309182611) (lf 66528306159701)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 14967005339) (lf 3350935)) (node (lf 990879889489035404) (lf 35738221977629) (lf 15705358563) (lf 3187075)) (node (lf 15637815465) (lf 1486246156249423882) (lf 68727060930667) (lf 126456722931776))) (node (node (lf 110510650499207) (lf 106114751783057) (lf 16443449557) (lf 139104664330421)) (node (lf 12013756563) (lf 101167352135830) (lf 12839492372788570325020) (lf 3309867)) (node (lf 35736342732817) (lf 106115221553312) (lf 1044962122311188646) (lf 1425454)) (node (lf 129204361732267) (lf 15906480331) (lf 139104396091565) (lf 138553498501216))) (node (node (lf 11476885643) (lf 63225475784723) (lf 999917878962176150) (lf 136905641107641)) (node (lf 118209782145171) (lf 106115288719529) (lf 139103053652125) (lf 3293509)) (node (lf 56628003282983) (lf 6912925767) (lf 132506789404841) (lf 123155772080156)) (node (lf 7315267629) (lf 6510223433) (lf 62129454063665) (lf 7315267629))) (node (node (lf 122891) (lf 837769598330101906) (lf 136904298930391) (lf 139104597410012)) (node (lf 10537361547) (lf 32438948806682) (lf 123710025212065) (lf 3309923)) (node (lf 127005875298439) (lf 5973352521) (lf 131407546245347) (lf 126456051843126)) (node (lf 25841342136334) (lf 1080978823225868432) (lf 1990771) (lf 25841342136334)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 6241820755) (lf 68727597867061)) (node (lf 1204243) (lf 31339772796951) (lf 122060556353690) (lf 3178789)) (node (lf 1812127759) (lf 68723839311901) (lf 57731273482279) (lf 95667175669776)) (node (lf 1400875) (lf 15772246155) (lf 68727060930637) (lf 138551351017536))) (node (node (lf 109960827576454) (lf 132504104607917) (lf 1761367) (lf 1135043461982617780)) (node (lf 99516339626131) (lf 35737953558581) (lf 15101304989) (lf 3162419)) (node (lf 123708011454621) (lf 106115221553312) (lf 66528037642343) (lf 1753174)) (node (lf 129205167055019) (lf 15906611405) (lf 1135037413930401964) (lf 136354877866086))) (node (node (lf 95117487743115) (lf 63225878437907) (lf 1777753) (lf 136905573990584)) (node (lf 117659959222418) (lf 136902151184553) (lf 1827031) (lf 3195211)) (node (lf 56628003266567) (lf 12027736550504451858438) (lf 136905372803241) (lf 133051376877596)) (node (lf 15906218155) (lf 7583965201) (lf 62129386946608) (lf 15906218155))) (node (node (lf 3154239495) (lf 1482805) (lf 1008925627905638600) (lf 139104597410012)) (node (lf 837755303000948874) (lf 12550815898) (lf 123709890896033) (lf 3309929)) (node (lf 1384489) (lf 14564270279) (lf 130307900334251) (lf 138550679928886)) (node (lf 131403384971431) (lf 63227757764691) (lf 63779392733234) (lf 131403384971431))))) (node (node (node (node (lf 141838208024582) (lf 1071953480082866318) (lf 14430150867) (lf 133605898215603)) (node (lf 95667109314694) (lf 3825639445) (lf 14967087315) (lf 3187075)) (node (lf 3394471143134332141588) (lf 35738222026797) (lf 1013430876934635680) (lf 3342701)) (node (lf 7046832169) (lf 14027399305) (lf 129207851638955) (lf 128655343566906))) (node (node (lf 13355835527) (lf 91882494649641645356941328) (lf 7852499029) (lf 139104933028083)) (node (lf 5570256915) (lf 30790016876566) (lf 68725987057749) (lf 3326245)) (node (lf 1318945) (lf 35738221944865) (lf 128108608643271) (lf 126453501706256)) (node (lf 58827831894059) (lf 7315497035) (lf 139104396091627) (lf 136353804124246))) (node (node (lf 2885902347) (lf 132504104607889) (lf 48384350765078) (lf 66527500640313)) (node (lf 5838659603) (lf 66524816023605) (lf 16980353181) (lf 3309881)) (node (lf 160532187676712) (lf 1679561) (lf 66528037642313) (lf 1982578)) (node (lf 1053937981860438154) (lf 5369315398) (lf 16040943847) (lf 138554169589866))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 66526426882121) (lf 68727329366109)) (node (lf 3959660571) (lf 33539064487979) (lf 53332287299617) (lf 3293523)) (node (lf 100617059377319) (lf 117661167575174) (lf 1117024664621220008) (lf 131953073193006)) (node (lf 26941189349415) (lf 123709085556881) (lf 132507057856689) (lf 26941189349415)))) (node (node (node (lf 9799024774) (lf 35737416622125) (lf 16309215443) (lf 133605831098546)) (node (lf 114910844690577) (lf 12416622771) (lf 14832787611) (lf 3285391)) (node (lf 720662262378037388) (lf 68723570860085) (lf 194621209362531) (lf 3309941)) (node (lf 12416524455) (lf 1663051) (lf 1062978719843958954) (lf 138550948364346))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 16443416787) (lf 139104664576181)) (node (lf 10403111059) (lf 100617327796375) (lf 68725987057693) (lf 3326247)) (node (lf 4362346513) (lf 35738154827808) (lf 127008828350631) (lf 136349106503696)) (node (lf 10994736874783114616842) (lf 7315628109) (lf 139104127639725) (lf 131956428636256))) (node (node (lf 10403045515) (lf 63225610018867) (lf 119311441649815) (lf 66527433523256)) (node (lf 5838921751) (lf 11511308769138242388008) (lf 123709890863261) (lf 3195205)) (node (lf 12081004712) (lf 1630279) (lf 13282196226605859799080) (lf 102265050841116)) (node (lf 4094009387) (lf 1712209) (lf 1974385) (lf 136355683172466))) (node (node (lf 139279) (lf 133603213631667) (lf 123709622509781) (lf 68727262117948)) (node (lf 102814874558611) (lf 32989308665898) (lf 53332220182560) (lf 3342685)) (node (lf 100617059360903) (lf 5436416071) (lf 59380809351210) (lf 105565330604086)) (node (lf 26391433527334) (lf 132505178546321) (lf 1085498367919390896) (lf 26391433527334)))) (node (node (node (lf 2617368583) (lf 62125695688745) (lf 1089988771796639890) (lf 66528306159669)) (node (lf 7674638256168252850316) (lf 1098979476296319124) (lf 14161633435) (lf 3211529)) (node (lf 2214813719) (lf 68723839311925) (lf 16242229475) (lf 3219847)) (node (lf 12416524425) (lf 15772262603) (lf 62129722712141) (lf 128655746220096))) (node (node (lf 110512261111943) (lf 132504104607919) (lf 14564368533) (lf 1135043461982863540)) (node (lf 14161240211) (lf 101167352037526) (lf 15101305045) (lf 3178801)) (node (lf 53330676293661) (lf 12953518256) (lf 1071984270166769830) (lf 1490998)) (node (lf 102815948431499) (lf 14832771277) (lf 132507057627309) (lf 128658296356966))) (node (node (lf 13624369291) (lf 32439284424723) (lf 972895731106496662) (lf 136904835801273)) (node (lf 118209782145159) (lf 136902151184567) (lf 9298167940976408625308) (lf 3342661)) (node (lf 56628540153895) (lf 5839052807) (lf 136904835915977) (lf 126454307012636)) (node (lf 7315365933) (lf 7583965257) (lf 62129655578704) (lf 7315365933))) (node (node (lf 3154239499) (lf 1089971177462849682) (lf 136903762043081) (lf 16980541676)) (node (lf 12550643867) (lf 102816351084699) (lf 123710025179345) (lf 3342691)) (node (lf 819750800968704134) (lf 7047094345) (lf 131407546245323) (lf 128655075131446)) (node (lf 97318524510375) (lf 1080987069898653840) (lf 64329148555315) (lf 97318524510375)))) (node (node (node (lf 4765048839) (lf 62126769446957) (lf 7852433491) (lf 66528305913909)) (node (lf 1812127763) (lf 31339772698647) (lf 122060556288154) (lf 3195173)) (node (lf 2147696662) (lf 95509714816837451367415836) (lf 57181517660230) (lf 100065222246416)) (node (lf 32438747504683) (lf 128656552321162) (lf 68727060930605) (lf 123159664394326))) (node (node (lf 109962438189190) (lf 132503030833297) (lf 48934106587159) (lf 2039929)) (node (lf 116558702747794) (lf 66524279136309) (lf 16980353237) (lf 3277107)) (node (lf 123708011454609) (lf 106115221553312) (lf 62129454243913) (lf 1835104)) (node (lf 129204361715851) (lf 15906480269) (lf 1135039063399170220) (lf 138553901154406))) (node (node (lf 95118293049483) (lf 11289668611578937106450) (lf 53332287348821) (lf 1121530463204868280)) (node (lf 117659959222406) (lf 864792845495992488) (lf 1843297) (lf 3293515)) (node (lf 56628540137479) (lf 127008023060679) (lf 136904835670185) (lf 136349911810076)) (node (lf 11879686285) (lf 62128917192781) (lf 132507192107241) (lf 11879686285))) (node (node (lf 385039) (lf 3825639475) (lf 1117015867454570708) (lf 139104597410012)) (node (lf 1286173) (lf 12550750362) (lf 1013431976714764496) (lf 3342697)) (node (lf 3288670247) (lf 15638012103) (lf 130307900137643) (lf 105565599039546)) (node (lf 131403384971407) (lf 63227623530515) (lf 63779392602162) (lf 131403384971407))))) (node (node (node (node (lf 1138823) (lf 1071953480082833550) (lf 133605092925651) (lf 134156727894226)) (node (lf 1187857) (lf 7852204085) (lf 14967087307) (lf 3195139)) (node (lf 3394471143134332141580) (lf 35738222026781) (lf 1859683) (lf 3285391)) (node (lf 7046897705) (lf 15638143177) (lf 1071986469458690250) (lf 131953878499386))) (node (node (lf 11208417415) (lf 106114751783085) (lf 7852433429) (lf 136905641320661)) (node (lf 5570453523) (lf 30239925518358) (lf 53332555767837) (lf 3162407)) (node (lf 2214830097) (lf 35737953509409) (lf 131407277777063) (lf 128652524994576)) (node (lf 58827026554891) (lf 6241787981) (lf 132507057873101) (lf 138552827412566))) (node (node (lf 5033385995) (lf 8855234388183685070992) (lf 48384350666774) (lf 66528238960728)) (node (lf 47832446984211) (lf 66524816023593) (lf 139103322218709) (lf 3277117)) (node (lf 1417385) (lf 1745097) (lf 66528037642281) (lf 2031736)) (node (lf 1053944578930204810) (lf 5369315342) (lf 16040943791) (lf 133057014022256))) (node (node (lf 1171471) (lf 133602945179827) (lf 66526963769429) (lf 68727329235005)) (node (lf 3959644179) (lf 33539064487963) (lf 53332488683600) (lf 3342675)) (node (lf 127005338443943) (lf 126457260597382) (lf 1925227) (lf 136351119769646)) (node (lf 26941189349391) (lf 132505178579089) (lf 132507057660081) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 26941189365777) (lf 14430134419) (lf 2007157)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 14832722075) (lf 3293443)) (node (lf 990879889489084556) (lf 68723570860077) (lf 194621209395299) (lf 3342709)) (node (lf 15637749927) (lf 7181279307) (lf 1071985919098699946) (lf 117660629778496))) (node (node (lf 1188989885118226438) (lf 97318524493969) (lf 14295916693) (lf 139104933028053)) (node (lf 12013723795) (lf 828762948696850582) (lf 68725718556701) (lf 3162411)) (node (lf 6509830161) (lf 35737886392352) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 10994736881380184383498) (lf 14027432139) (lf 130307900154029) (lf 133055940280416))) (node (node (lf 11476787339) (lf 32439150206995) (lf 118211661586583) (lf 136905641238745)) (node (lf 47832446984199) (lf 106115288719541) (lf 139103322218653) (lf 3227973)) (node (lf 1368103) (lf 5839069255) (lf 136905372803303) (lf 105563585773596)) (node (lf 4094042157) (lf 6510223437) (lf 62129722695729) (lf 138554706460786))) (node (node (lf 3154255887) (lf 133602945163411) (lf 136903762043093) (lf 68726725247036)) (node (lf 10537361555) (lf 32989308665882) (lf 123710025212121) (lf 3318163)) (node (lf 127005875364007) (lf 5973286983) (lf 59380809154602) (lf 117659958689846)) (node (lf 26391433527310) (lf 132506252353681) (lf 1085498367650955440) (lf 26391433527310)))) (node (node (node (lf 4764852231) (lf 35737416622097) (lf 1744981) (lf 68727329415221)) (node (lf 7674638256168252850312) (lf 1499191) (lf 122060556353738) (lf 3277079)) (node (lf 2214813711) (lf 35738221912093) (lf 16242262243) (lf 1179664)) (node (lf 15637881001) (lf 13758980235) (lf 62129722712109) (lf 131954281152576))) (node (node (lf 110512261177481) (lf 132503030849681) (lf 16443482325) (lf 1117027414004367540)) (node (lf 14161436819) (lf 100617260679318) (lf 15101305037) (lf 3211569)) (node (lf 106113677893777) (lf 12953518240) (lf 1071983720075411622) (lf 1523770)) (node (lf 129205167038635) (lf 15906513101) (lf 139104127393965) (lf 131956831289446))) (node (node (lf 13624500363) (lf 63225878470707) (lf 999917878962077846) (lf 136905574121688)) (node (lf 100065692762246) (lf 136901614297257) (lf 1843423) (lf 3211591)) (node (lf 30239724199943) (lf 6912794631) (lf 136904835915945) (lf 128653330300956)) (node (lf 11879686315) (lf 7584096337) (lf 62129655578672) (lf 11879686315))) (node (node (lf 3154239495) (lf 1089973376486105234) (lf 136904298930389) (lf 16980541660)) (node (lf 12550627475) (lf 102816283967642) (lf 123710025179297) (lf 3178857)) (node (lf 1035923583082487942) (lf 7047159881) (lf 131407546245291) (lf 131953610063926)) (node (lf 131403519221931) (lf 1080987069898621072) (lf 63228563054643) (lf 131403519221931)))) (node (node (node (lf 10134560903) (lf 62126769446953) (lf 6241853525) (lf 13724918087124272185396)) (node (lf 3422740499) (lf 30239992635415) (lf 120960373571738) (lf 3227941)) (node (lf 2147696654) (lf 1581121) (lf 57181517660198) (lf 102264245534736)) (node (lf 58827026571307) (lf 1679437) (lf 13429734148749316948012) (lf 126458199326806))) (node (node (lf 1812062219) (lf 106114751733905) (lf 48934106488855) (lf 66528306077785)) (node (lf 116560313360530) (lf 35737953558569) (lf 14832803997) (lf 3309875)) (node (lf 105563922071696) (lf 630857) (lf 62129454243881) (lf 1884262)) (node (lf 129205167022219) (lf 5436432399) (lf 16175194347) (lf 131957099724906))) (node (node (lf 112710479093899) (lf 11289920813158069854226) (lf 66526426882133) (lf 136904768684216)) (node (lf 1269787) (lf 1116994424628740264) (lf 53332555800657) (lf 3342667)) (node (lf 10846928735012546469894) (lf 118210990497927) (lf 1117024664621465768) (lf 138548935098396)) (node (lf 15906250925) (lf 62128917192777) (lf 132507192107185) (lf 15906250925))) (node (node (lf 96216999387275) (lf 4094074931) (lf 1117012018962530504) (lf 1958111)) (node (lf 33537319477275) (lf 102816283967642) (lf 1013431976714764448) (lf 3178861)) (node (lf 3825541159) (lf 13490512009) (lf 131407411962059) (lf 117660227125306)) (node (lf 792729753094504590) (lf 63227757748243) (lf 63228495937586) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e391821b0ec5 0x1d8610d82210ec1 0x1d8438d82190e41 0x1d861eb83c48e37) (w 0x7ba3eac3810695 0x14ec3d847d780d6 0x14ec39f47d98f52 0x1f761c084828fb7)) (q (w 0x191a3efc13109d9 0xf8439247e18a76 0x63415947e38f6e 0x63c2b247e5856e) (w 0x1fa61d787d48fcf 0x1a7c3f5c7110e01 0x1b3a3f6c1450b42 0x1fae1a185a10fd6))) (q (q (w 0x7b23f7c1bb0411 0x66c17e47f182b2 0x1fd606f82fc8fe7 0x1d623fbc219065d) (w 0x30415947f9860e 0x1ff60d281ee8ff7 0x1ffe098812d0e45 0xcbc27686450bb5)) (q (w 0x200e138800c9003 0x1a6c35dc7130d75 0xa82402c14504be 0xc2419448078582) (w 0x202e148863a9013 0x203630d830d0cd5 0x203e10a85470bad 0x20461bc838108ad)))) (q (q (q (w 0x204e10280510b15 0x19d240ac28d04e5 0xc24195481783b6 0x1a3435081449033) (w 0x20762d285e89037 0x13fc28084290fd1 0x207e26b849d0936 0x161a410c16f0a61)) (q (w 0x1b441a148238b4a 0x6e400646d18d1a 0xbec17e826b104b 0x20a6120833a904f) (w 0x1b52415c3e90a05 0x1a941a1882d8d26 0x20c6207800c905f 0x20ce26584c70695))) (q (q (w 0x20d633c81df0671 0xbba41bc40d08a1 0x1fa424b48398492 0x20ee26b84b90a02) (w 0xada41ec2270671 0x13041a5483f82de 0x1dbc23187789083 0x63c0a6476f8ee2)) (q (w 0x1e4416087b09087 0x1c5434e48458ee2 0x532423c1450d86 0x1a3435e4849844e) (w 0xd0a346c6a104c2 0x1a4c35246a18d96 0xa1436a8693828a 0x189432d42858686))))) (q (q (q (q (w 0x212611688488d4b 0x212e19a81d705f1 0x196c32f86291085 0x1a7634e81449087) (w 0x802426c40f08a5 0x8d419a484f8376 0x214e136874490a3 0x182242ac5090e7d)) (q (w 0x9ac00648578c4a 0xd2c1f184fc90b3 0x197c31785591066 0x211c166485b8cb6) (w 0x217e312865690bb 0x534430c23b0671 0xcdc1698863859e 0x5bc2e4853490cb))) (q (q (w 0x21a60b7820890cf 0x21ae18483070ebd 0x1d52436c31b0659 0x1482437c783060e) (w 0x211c16548718a76 0x211e28487aa8597 0x17b42f583830ac5 0x1e0c072875490e7)) (q (w 0x21de13182f890eb 0x21e61c083870bdd 0xc4443dc1a505e1 0x51c0a582de90fb) (w 0x220610b832e90ff 0xbe417e80b304e9 0x17ac1db85ba9107 0xec41ce48858bde)))) (q (q (q (w 0xbea443c49b0942 0x10141a5488984d6 0x223614682fa9117 0x1a0a447c1d70299) (w 0x1434d88918e26 0x67c0d38893828a 0x225e0d281f2912b 0x1244cc249055d)) (q (w 0x17f2341c6850d06 0x75c0e346858c22 0x135244dc209040e 0xb043a3489d8856) (w 0x22861208334913f 0x1d9e3c581a50ecd 0x19b2451c0ad0019 0x56429148a58c22))) (q (q (w 0x22a62568668914f 0x22ae02980550b1d 0x22b61f0821b0bb5 0x1622457c53b0c99) (w 0x183c33948b18b4a 0x22d630786769167 0x5da45bc5a50ce5 0x12f442048b98316)) (q (w 0x128245dc4971083 0x18da45ec0f7081e 0x164445948bf8866 0x123417e48b38bf2) (w 0x230e25188b49183 0xbba462c0f70935 0x10b420a48c784ae 0x232e16983349193)))))) (q (q (q (q (q (w 0x16e2466c28f04e9 0x164433c48cf8bce 0x234e2a885e891a3 0x1b8246ac4370cf1) (w 0x235e36586e18e26 0x176236cc7130db1 0x85c39448d98416 0x236e0f182190eca)) (q (w 0x182246ec5930cdd 0xdec1b348df8c76 0x238e22c845311c3 0x1762472c40d0941) (w 0x13e422948e78b26 0x23ae13b82b291d3 0x1d3a476c4b70695 0xac22c48ef8622))) (q (q (w 0x10c41a548f1804e 0x23a6474849a91e7 0x17a42f681930ac5 0x23de219834a91eb) (w 0x23e621983890695 0x23ee23684710695 0xada47ec4790695 0x51c17048ff8492)) (q (w 0xd661ac88949203 0x195c32f82910c71 0x241625a88ec9207 0x241e3c985090f29) (w 0x197a459c8b30ad5 0x65c2b049098a72 0x197a485c6570cb6 0x146c2eb490d8326)))) (q (q (q (w 0xacc0c68176921f 0x1b2a489c2b71223 0x1b2e1a180051122 0x144a448c815066d) (w 0x224a48ac5c90b8e 0x182248bc24b04aa 0x64416f4919922a 0xd2a48dc339066e)) (q (w 0x141c304491d87d2 0x248613682b6923f 0x248e28183b509fd 0x24961a2834908fe) (w 0x1962493c5b90ce5 0xa9428f82b90a72 0x24ae1f5834a9253 0x24b628087e909fd))) (q (q (w 0xcda497c26d0601 0x20bc0a2493185a6 0x16fc2e08512905f 0x14041c084fe9267) (w 0x24de2198672926b 0x1cfa49cc6250ce5 0xdc1a5493b82b2 0x24f61bd8364806f)) (q (w 0x53249fc3e109d9 0x10342294941831a 0x251621b86069287 0x324a3c4090936) (w 0x19da4a4c04d0046 0x65c32d494b8972 0xdec229494d8cae 0x1a340a2494f88b2))))) (q (q (q (q (w 0x34c06a800c8d1b 0x12841d8849a92a3 0x2556136860c92a7 0x2122296c52d0a29) (w 0xf942804957859e 0x18443254959827a 0x125c02a839c92b7 0xc6c195495d8936)) (q (w 0xa3c301863692bf 0x13fc09c83f292c3 0x258e1a4834709fa 0x25962b882eb0bfd) (w 0x17ba4b3c5930ad5 0x19fc49649698a9e 0x23f623b88fc925b 0xbe248ec3e31239))) (q (q (w 0x1b408f496b851e 0x25be072811c92db 0x25c638b81270e61 0x11aa4b9c5ab0b0d) (w 0xd0c36687150dd2 0x14f41ef85d488d7 0x1ba616d814c8a7b 0x24ba4bac3d70ba9)) (q (w 0x154c298492f837e 0xf4c276497782d6 0x25ee0ed81c092f3 0xd0a4bec4ad09d1) (w 0xb4c0a646d58daa 0x26060ca833a92ff 0x114a4c1c0cd088d 0x24a4c2c4510052)))) (q (q (q (w 0xd9c22849878062 0x11cc4854989930a 0x263623984fc9317 0xac4159802702ed) (w 0x26461438620931f 0x13f24c9c0cd0239 0x14724cac3bb076e 0xb4c15849978a76)) (q (w 0x266e05882b29333 0x155c298818d0cbd 0x267e0b58530933b 0xd92367c6cf0685) (w 0x268629785310056 0x1f9e29787e70a6d 0x125a22ac34d08a9 0x15824d1c395096e))) (q (q (w 0x183c33649a5831e 0x26a60218392934f 0x18ea369c6d30685 0x26ae303860d051e) (w 0x20b61a1882d0d59 0x187a3f5c1d30fd5 0x6042a649ad8e1a 0xd0a4d7c51d0a46)) (q (w 0x3e425048d791ae 0x26ce29c851c9363 0x23d24dac0cd0545 0x12f433949b78b7e) (w 0x26ee11d814c9373 0x26f6121823d0299 0x26fe28084310a05 0x1d824e0c8330ce5))))))) (q (q (q (q (q (q (w 0x2bc00649c386a6 0x271e2a785e8938b 0x272615980270561 0x23924e5c2d50cb5) (w 0x13644c648e589b6 0x258e2648962931b 0x12474c4db11d1 0x1a44002468f8d1e)) (q (w 0x1a1e34380048d23 0x12344c6890009 0x1a6c0a240058d16 0x1a6e34f81448d17) (w 0xd0a0a2c6a30289 0x1c4c37843438d9a 0x1a8e38986a68d3f 0x1b6a353c7130d5d))) (q (q (w 0x1c5434346af8e2a 0x1a7638a869c8d0f 0x1a221a1c7150685 0x1c4434d46898e22) (w 0x1b3638886ce8d37 0x1b72002c7070009 0x1bbc37246cf8dde 0x1a3e377868e8db7)) (q (w 0x1ab2369c6ef0da5 0x1b2436046ad8d92 0x1a4636486908d83 0x233a364c42d12c1) (w 0x117c36946dd876e 0xaac40a46e588ca 0x19ac19086488ddf 0xc1c19546f18bae)))) (q (q (q (w 0x1c461b9882e8e0f 0x1c4e2a08543105d 0x244a38ac0530389 0xbea467c0090162) (w 0x9040a64961816a 0x273e34786be939b 0x18324a2c42b1289 0x1a024e8c609085a)) (q (w 0x77c2dd49d38b82 0x1a422ddc5e90bde 0x275609080cb018a 0x1b2a4ebc3190d25) (w 0x1bd24ecc355069e 0x277628689db8d22 0xf944efc1390a01 0x82c19749e1899a))) (q (q (w 0x1b9a4f2c5ed13c7 0x68441749e78d22 0x247e124891e93d3 0x27ae2f7820b0659) (w 0x126a4f6c18b0561 0xbea4f7c0df07f2 0xebc24b49f184da 0x135c4c6840d13e7)) (q (w 0xd8422c49f5896e 0x27e6105833893ef 0x1ba24fdc2b9066d 0x8e40a646e985b2) (w 0xce4167819113fb 0x164446c49ff866e 0x2806216867691b3 0x115a501c1db0b79))))) (q (q (q (q (w 0x9243fd4a058182 0x167c36987028ff7 0x1a7437c85488e07 0x16742cd882e940f) (w 0x28262cc882e8b3b 0x1752505c3530791 0x18bc33b4a0d8b26 0x284606f849c941f)) (q (w 0x233a509c62f0ce5 0x92417d48cf816e 0x285e0128458942b 0xf2a1adc6d706b5) (w 0xf5c27346d780ce 0x1344269834a9433 0x28761a484829437 0x24da50fc6930e09))) (q (q (w 0x164c33449378862 0x167e380859e9443 0xd742e085510a5d 0x289614782fa9447) (w 0x17ea513c2450671 0xd742974a298a16 0x17b41c185ea9457 0x26464c8864c945b)) (q (w 0x28be31584070c0d 0x18224c8c9910c8d 0xe8c1e24a318c5a 0x4c3484a33874e) (w 0x28d61e483c50086 0x110c22380a10805 0x28e61d9839c946f 0x19aa51dc29b04b9)))) (q (q (q (w 0x12ca51ec5d9039e 0x161a375c6cd0dd6 0xf1251fc5a7072a 0x20724d4c3c91352) (w 0x3544fb481d8b7e 0x29061bd848293ef 0x34c30584590866 0x2916511834a9487)) (q (w 0x17542ed83ad0fd5 0xd3422b47eb8a76 0xeb41d1856a948f 0xcf6122833c9493) (w 0x2882525c6930df9 0x3cc4724a4d8c22 0x2946147814c949f 0x582529c38d078d))) (q (q (w 0x183c3044a558d56 0x14dc1be853094af 0x29563478a5494b3 0x115a52dc0f505f5) (w 0xd1450e4a5d86c2 0xe041c3881c943b 0x297e12482a2903b 0x6fc530c0f105f9)) (q (w 0x127405a841494c7 0x12dc1ca89a314cb 0x1402533c4d70692 0x37c41c4a69923a) (w 0xcb241cc49b0c16 0xd4c2214a6b8612 0x29be1fc844294db 0x2582538c6430cd9)))))) (q (q (q (q (q (w 0x87c1944961816e 0x186c30c859d058e 0xbf2539c66f0cda 0x166c2ea4a75836e) (w 0x13fa53bc3d10b37 0x29e626c8a6908da 0xd142e085510b75 0x29ee1fc85fc8b77)) (q (w 0xe3424e4a7d8492 0x2a061ce849c94ff 0x257420a800b016a 0x2a1613682b09507) (w 0x192a52bc50714ad 0x12fc1a54a87916a 0xeec5014a898986 0x6b2501c5870b1e))) (q (q (w 0x72c0d6c69b0d62 0x26a436c86a08d63 0x2a2e12d85fc8db3 0xcd2546c3d709d5) (w 0xac0ba4a8f85aa 0x2a462d8867282eb 0x12741fc838d1165 0x5d429748b38936)) (q (w 0xa3413b41758a62 0x196a549c2b7056a 0x17143404a9588b6 0xffc0628448952f) (w 0x2a6e2ac834a9533 0x2a7623a846f0695 0x2972515c5551455 0xdec4d04a9f81aa)))) (q (q (q (w 0x16fc3404aa18a5e 0x2a9621b89029547 0x1f5621883b50fa9 0x2a9e1a385591205) (w 0x125a554c6390cb5 0x16b433c4a6594ca 0x2ab6077849a9557 0x2abe31882d10cb1)) (q (w 0x19da4b9c39512e5 0x16ac33c4ab18c62 0x2ad62bb88829567 0x240a55bc5c50a29) (w 0x1b7a55cc3470706 0x1cc03c8abb8d22 0xd4c54c83c91352 0x1a2c35381aa957b))) (q (q (w 0x2b0629c852e957f 0xbea561c8890019 0xb5c32f4ac584c6 0x1434b80d0958f) (w 0x17ac0c8865e81a3 0x1a5e2d285bf0ab6 0x18e2564c6310299 0x532565c5610292)) (q (w 0xb440a64acd84c6 0x2b46014893c959f 0x24e2569c4130c19 0x8f42f84ad59082) (w 0xeec1d9849695af 0x24e6260893895b3 0x103426d8ad91539 0x28462518a1095b7))))) (q (q (q (q (w 0x182a537ca6f0c0d 0x24e256ec62904d2 0xe4a49cca9d15b6 0x189433a4abb9576) (w 0x2b7e2d9867495b7 0x35a570c26d131d 0x64c2b04ae3800e 0x88c34e86b695cb)) (q (w 0xd1c317890a8d6f 0x17fc140862295cf 0x16b433a4ae98bf2 0x16a411e85ec95d7) (w 0x283e507834a95db 0xd2a577c3830cad 0x1972509c8411426 0x2bc6307865d8572))) (q (q (w 0x2bce08f80e313a9 0xd2a57aca890939 0x1b2433d4af79566 0x2bee0a0833a95f3) (w 0x2bf610e821f0d25 0x2bfe2a181550a3d 0x2012580c0cd0241 0x3e4006480584fa)) (q (w 0xcda582c0f71607 0xb5419b4b07826e 0x26b636989ac9613 0x114a1d8c3b111e5) (w 0x181a585c41101a6 0x2c3e2038b0d8c4e 0x169440e89370695 0x24de35e825c903b)))) (q (q (q (w 0x13b2386c6d30e19 0x6a42b84b1188c6 0x2ab62098aac9627 0x1f9e29783870fcd) (w 0x16e258ac5b10cf1 0x174c1974b178692 0x11fa58cc4ed0c9a 0x12dc5324b1b868a)) (q (w 0x2bda58ec8fd08e6 0x18c432d4af79066 0x140423c8832963f 0x8ec4e64b218a06) (w 0xd2c1dd85e89647 0x2c9e2d986e8964b 0x16c4339864f0bd1 0x2cae0ef86749653))) (q (q (w 0x1964596c4330c71 0x186c30c859c965f 0x2cce29c85da9663 0x6ba59ac8450c91) (w 0x1dea59bc68b0d4e 0xa1259cc74b095a 0x60c0e883ab0846 0xc02083c107020a)) (q (w 0x151c2ce41d18376 0x3a434842858a8a 0xc5419543ab81ce 0xa1c3364423858a) (w 0x1a2a59dc3150656 0xd2a59ec20d0426 0x51259fc4cd0992 0xbf25a0c20d0426)))))))) (q (q (q (q (q (q (q (w 0x10a43034b4381ea 0x2041034b458866 0x2d260dd82fc968f 0x14b25a5c5111689) (w 0x10c4476452d8be6 0x127405a849691db 0x2d3e13482f8969b 0x11f623e83470901)) (q (w 0xce2240c70d1321 0x9c417d470d8472 0x2a841c3834a9323 0x2a8628885c51696) (w 0x2d2e13486290c11 0x115a31fc63f0cd1 0x2cc17c4b51804a 0x228c2504b5385fa))) (q (q (w 0x2d5e0a781f096ab 0x242a552caa50cad 0x1762565c9031596 0x8ac4394b598b22) (w 0x259c3d94b5b828e 0x181c147827296bb 0x76c0a64b5f8c1a 0x2d8e2cc866a96c3)) (q (w 0x18325b2c40f11c5 0xa3c3064b67881a 0x224a5b4c40d0c0e 0x9cc3064b6b839a) (w 0xbf25b6c40d16d2 0x8845354b6f8372 0x2dce0b782b496e3 0x161a287c9db0a1d)))) (q (q (q (w 0xd2a4bdc58f12f6 0x63447549db86ba 0x23ae54981770292 0x2dd60ad81531125) (w 0xa825bbc21b0e3d 0xa3c33a4b7984ae 0x2df611d833496f7 0x2dfe1c3837d08ad)) (q (w 0x23825c0c06f03e1 0x238622c8453004a 0x291a5c1c3bb0b19 0x2dfc32f4b8588b6) (w 0x184c30a882e970f 0x2e2e1ae84569713 0x12725c6c21903dd 0x2e3e4d884150856))) (q (q (w 0x14da5c8c42b0829 0x5643d44b938a2e 0x2e5e2a78530972b 0x2e66125830d05d9) (w 0x23fa5cdc5b70cf1 0x164c33548ff829e 0x1a1c3548162973b 0x2e8628485fa973f)) (q (w 0x19da5d1c5ab0ce9 0x121433b48c19182 0x19d446085770d02 0xd2c1c38659102a) (w 0x182430380b71746 0x532242cb450c4a 0x2534146881595d6 0x189430484850cb6))))) (q (q (q (q (w 0x16241d9858e890b 0x25365c687389183 0x25325c6c4e90e79 0xf5c2ed494d80fa) (w 0x2e961ed85da9747 0x4825d3c15903e5 0x5640f84ba980fa 0x2e565ca87709757)) (q (w 0x1cf45d6c3d709d9 0x2ec610c832c975f 0x3342224bb38636 0x2ede033811e976b) (w 0x1d625dcc7ff0e71 0x1d4a5ddc78701ca 0x16a42c44bbd81ca 0xf8438b4bbf8b7e))) (q (q (w 0x2f0e1eb83c69783 0x1edc5e2c3530795 0x2f2618482ec978f 0x6ac359c68f0d65) (w 0x8144a482008357 0xbf45e5cb531293 0x2f3e1ed88e6979b 0x2f4633a84370c6d)) (q (w 0x202a5e9c1b10299 0x802304c60913a2 0x29641b24bd58b86 0x1e4c1a9878e97af) (w 0x16b45e88aaa8f1f 0x235646a863697a3 0x2f66364848d0ced 0x16cc5adc5c316b5)))) (q (q (q (w 0x2f760d882fc97b7 0x18d25efc28d05f1 0xb3c0a6463591aa 0x158e5bf856291ab) (w 0x1a025f0c91d0bdd 0x194c3034be38b92 0x6340bc4be588a6 0x1a4c37a850c82f3)) (q (w 0x14041dc811297cf 0x10444714be9899a 0x2fb60b682b697d7 0x14d25f7c3b311f5) (w 0xb4c46a4bf18b8a 0x1cbc308872a97e7 0x2fde5a289aa97eb 0x1dca5fcc191111d))) (q (q (w 0xee40324bfb8a12 0x16e21dcc08f012e 0x19d40dd8bfd8776 0xa445ef8bff8cee) (w 0x250644689409803 0xcea3f7c5c70fdd 0x2ff433b4c0385b6 0x116c27f4bfd8cea)) (q (w 0x300419b4c058946 0x114c4c280d69803 0x302604081fe980f 0x81a605c3e51255) (w 0x19fc606c021004e 0x271615a82b1138a 0x2efa607c22b0299 0xe1c4d24bbf8366)))))) (q (q (q (q (q (w 0x304e32c865b1823 0x10cc1a389a50cbd 0x1c424d2cc130c72 0x73c0c18283074e) (w 0x175c33586690baa 0xe6c079849c8e23 0xfd41a283f6982b 0x25ac02982fa87eb)) (q (w 0x77c10043f7851e 0x71a60bc67f03b6 0x175a60cc207009e 0x307610c8c1b8a76) (w 0x28ea60fc6010a29 0x16ea51dc27d013e 0x19e2610c347123a 0x17044694c238b4a))) (q (q (w 0x3096420867891a7 0x17ae2a785c10bd5 0x3ea613c4d712b9 0x18c433a4c2980aa) (w 0x30b616d83349857 0x2f82617c91d09f9 0x19da618cc2f0cfe 0x6942b64c339066)) (q (w 0x30de1f6834a986b 0x159261cc0f50935 0x195632a8197070e 0x3261dc5570a61) (w 0x14242914c3d8736 0x31062e18680987f 0x1cf2621c2d50cbd 0x311e3a38c4588c6)))) (q (q (q (w 0x312611682d30675 0x180c625c0b704ed 0xd241f94c4d851e 0x311c39d4c4f868e) (w 0x314e14782b098a3 0x2622434c5c910d1 0xcd262ac45106fa 0x31660a68c57844e)) (q (w 0x9da027c04f0401 0x316e15a82b1015e 0x13f262ec1650299 0x131c4934c5f879a) (w 0x171c34049278692 0x204e0de881298c3 0x18a027c04f040d 0x63c1034063877a))) (q (q (w 0x156c4424c638326 0x11441be865e98cb 0x116c32f8c5098cf 0x128c46885d898d3) (w 0x31b61eb8a1918d7 0x207a637c0e50e95 0x23ec2814c718976 0x18ce319834a98e7)) (q (w 0x1b72476c47111d9 0x136c41b46dd83be 0x28fe2df8a3e906f 0x1cea4e3c5c1138d) (w 0x18ac4dc4c45988a 0x2fb606a8bec9373 0x204a5e8c14b17a1 0x11d463348138b8e))))) (q (q (q (q (w 0x30060a58c0098cf 0x2c72632c14718c9 0x2406e4b1d88ee 0x135c4d140db81b6) (w 0x268e26b8b1c81bb 0x16e258ec3070659 0x21fc19a4c7583b6 0x1ecc095875e98ef)) (q (w 0x237e4e888de98f3 0x2a4a4e8c021142d 0x2407d4a1782da 0x8dc5f04c7b800e) (w 0x31fe251849a98fb 0x147a640c1d5105d 0xb3c19a4c838a12 0x321e1ec872e990b))) (q (q (w 0x532644c3d90e31 0xd4c2904c8b990a 0x19c0a78206991b 0x9dc0048176991f) (w 0x9de1a987bc82ef 0x170c0b7816510e5 0x324e01082b49923 0x15924a4c0531291)) (q (w 0xb222b2c53114b2 0x1f42164c69d0d86 0x140a361c7bd0a76 0x3256492850111e6) (w 0x70264bc0430d1d 0x7062c4858700ae 0x152a64cc6a902bd 0x2fcc19b4a4b9496)))) (q (q (q (w 0x32761ed87229937 0x327e32c828f0565 0x16f2650c3111149 0x1f322dec5891182) (w 0x14da460c7b90a76 0x10b42294bd797ae 0x329626b849c9947 0x2a3a653c2a905f1)) (q (w 0x2b417d4ca98476 0x32b638a82fa9957 0x19e2657c14b10ee 0x9044654cb18972) (w 0x32d626c86809967 0x19e265bc26d0c11 0x5ac2894cb98b66 0x9b45428cbb91be))) (q (q (w 0x16cc31a8ade997b 0x32fe0ed82f895bf 0x2a12660c53b1749 0x7fa661cae10316) (w 0x21dc0a64ca7994e 0x331e2168638998b 0x33263e586110f8d 0x332e43b81f50669)) (q (w 0x1b1a666c1cd157d 0x18443bc46c79036 0x33461168334999f 0x14ec3244cd385b6) (w 0x6ec2e38bcc99ab 0x3366206860699af 0x1a4266dc40d1309 0x1272071c0e301c2))))))) (q (q (q (q (q (q (w 0xe6c4d84cdd81ea 0x269e4d3865a9363 0x337e2e182370409 0x1632670c26305ed) (w 0x2b322c5c58b156e 0xbe22c6c239047e 0x3b417b4ab784da 0xbde22d8c4281db)) (q (w 0xaca671c0290569 0x33961368a85004e 0x9c0b48acd0565 0x33a657e86d499cf) (w 0x32675c84b0299 0x19d2676c0af181a 0xdec47946358c6a 0x18da1bdc45308b2))) (q (q (w 0x23ce5fe8635162e 0x10c432d4b178522 0x8c6494cef8c5e 0xe0c1c0865e9927) (w 0x9b4131863899e3 0x33ce0b682088c73 0x163a67ac0f119c1 0x77c31a4cf78b8e)) (q (w 0x77c2c44cf991e6 0xe3425045bd8b7a 0x33f606982b299f7 0x255263fc3f918fd) (w 0x2cbc621444b8896 0x1a0267fc55b165f 0x2cb432f4d0189b6 0xb6c2ab8d038cb2)))) (q (q (q (w 0x341e12b82a29a0b 0x3426029805711c9 0x1cca685c5930e81 0x6c45a94d0d922a) (w 0x344606687349a1f 0xcd433a85e50cb1 0x344e2a781748bcb 0x8ec4508ac90bc9)) (q (w 0x3943ab45e5866a 0x345631286589593 0x30ca593cb270bc9 0x1a02619c6510ab2) (w 0x140a278c5e909e2 0x178e33f83310bc6 0x178c19c84fb0be1 0x19d4329867909e2))) (q (q (w 0x1412278c5e51866 0x19c448e8c310662 0x16c447e86570c5e 0x179461985e509e2) (w 0x13ee2df88b089e3 0x1cca2f1c6e90bc9 0x26d439a48b18b86 0x1cea619c73b1863)) (q (w 0x13140a04d17819a 0x34641f688409a33 0x19d432885f10672 0x178c11d84f10bca) (w 0x6943ba44f1964e 0x13c433c45e38ed6 0x71c10244f1964e 0x1cd2011c0070046))))) (q (q (q (q (w 0x1ac38b41c79a2e 0x16441c6856e8bcb 0x2c9e03587268ca3 0x126a68bc5c10a61) (w 0x136c206895306f6 0xdf41c388369a33 0xde41c0883686fb 0x20dc2928c549a37)) (q (w 0xdf41a583b1128a 0x136c24d895311ca 0x1f41e543b1881a 0xa9268fc3531a3b) (w 0x1045b54d21819a 0xcca691c1f103da 0x183c48f4d258572 0x247e32488070a3e))) (q (q (w 0x2ada693c2691461 0x9541534d29836e 0x5fc14381449a57 0x34be16a82b09a5b) (w 0x9c1fb8cab0019 0xa3c14882b10566 0x34c603e81f087ef 0x1e5a54ac60f1529)) (q (w 0x30d238dc8db0e36 0xb0419748db8b26 0x2b3466582b09a67 0xcd462b822d029a) (w 0x34de11983389a6b 0xaa41004d39827a 0x6d455b4d3b85f2 0x34fe05784529a7b)))) (q (q (q (w 0x47a480c14b1201 0x12943694d4180d6 0x275e18a89d69a87 0x1c3a2cdc3dd0b35) (w 0x8bc0a64d4595fa 0x129436a4d478452 0x351430f4d498952 0xe6c2c74d4b850e)) (q (w 0x25e623489789a9b 0x14326a1c4a91a85 0x61c5254d4f8de6 0x7bc00a81629aa3) (w 0x7240a64d5383da 0x355e00c81609aab 0x1a4a31fc63f09cd 0x19a26acc2c3057a))) (q (q (w 0x31443254d5b9a86 0x1a2c3518d529abb 0x3586204834a9abf 0x16726b1c1590a3d) (w 0x1a8c0b04d65858e 0x266c3064d678d16 0x11a42ce499b84de 0x74c3814d6988ce)) (q (w 0x35ae07486828e07 0x30ea6b6c54f0cb1 0x1a6c2cf4c3b82ce 0x35be06081208b3f) (w 0x15b23a8c0e50ea1 0x4c41954d718b26 0x13fc2648c0a9ae7 0x8845d24d758a06)))))) (q (q (q (q (q (w 0x35e61ec84ea9aef 0x35ee060814f054d 0x207e25d813b103d 0x196a6bec13b066d) (w 0x13aa6bfc62905b2 0x3243414d81895a 0x361607282ee9b07 0x10743114d878622)) (q (w 0x3626351868a8c47 0x126a6c5c60f14f5 0x11dc27f4d8d89ae 0x10d40894d8f94d2) (w 0x10d631286768227 0x15326c8c6710cad 0x364e28f852306e2 0x17b443c83bb0695))) (q (q (w 0x39c12a82f29b2b 0x7cc08d82a69b2f 0x366e0a888929b33 0xc3c6cc8d9d82ae) (w 0x365c17982ed01d2 0x295c3354d979732 0x39c6b54a57986a 0x28a26cfc68b1ad7)) (q (w 0x30c6c14a299a5a 0x26fc6ca85009b07 0x12dc47e49bf848a 0x368616c83369b2b) (w 0x6941764da3829a 0x30415c82a29b4b 0x36a610a8b309b4f 0x23f26d5c8fd0a05)))) (q (q (q (w 0x13362808503099a 0x188e2fd86230bfd 0x1a4c34f870f0a16 0x14442424dad8d16) (w 0x142c30a85fa9b5f 0x1a3a285c6f3028a 0x7b26d8c07700e2 0x2dc1394db3833a)) (q (w 0x16942df85ec84e7 0x277e1f789de9b6b 0x14ca6dbcdb10289 0xeaa5f8cbf10a2e) (w 0x6946af4db980f2 0x36ee6a18b409abf 0x2a6a6dec01901a1 0x16d62f685ef0b6a))) (q (q (w 0x16d454dc3e7186d 0x534133898e8b6b 0xbb40518804986f 0xf4c1e24dbf85e2) (w 0x1b7c36a839306a2 0xac40278cec9b83 0x2692676c16f16e6 0x19d26e1cc13051e)) (q (w 0x13c4e24dc58522 0x371e5168c24938b 0x1a9468a838715c9 0x10d41c38a1a95cb) (w 0x196a6e4c6a51a2a 0x2abc3188561070e 0x267e0cb899e9b97 0x18826e6c2671461))))) (q (q (q (q (w 0x1086324864d0842 0x168a310ca1f0b45 0xfb42f74a1f874a 0x1c142d14dcf8aa2) (w 0x14242b84dd1874a 0x375637e8d929ba7 0x24242ed4dd78d26 0x24261eb8c6d08b6)) (q (w 0xeb4636c1d30b3d 0x376e10c8a6a9bb3 0x316a6eecdb11681 0x23f427f4ddf82ca) (w 0x378e06082b49bc3 0x37960f98121029e 0x22d26f3c07d03dd 0x15d45324de9899e))) (q (q (w 0x1c340a64deb8c5e 0x1d6c308875e9bdb 0x37c6160874a9bdf 0x4424e7c9cf04c1) (w 0x5b44e2406380c6 0x1a2434c80ea9be7 0x1a260ed82fc81d7 0x53c0f482070e65)) (q (w 0x273a34cc20b00ce 0x1b1c18e49cf8146 0x1b1e1a988a6863b 0x3aa6fac2bb0d15) (w 0x111a6fbc07300f2 0x1cca6fcc34f08c2 0xf5c3944dfb9752 0x75c17e4dfd87b2)))) (q (q (q (w 0x10fc1e44dff866a 0x380e27681211c03 0x482702c4370c71 0xf642764e0780da) (w 0x10c41c3847a9c13 0x1cd2705c65b0cb2 0x227c39c4e0d913e 0x8bc0b28206913f)) (q (w 0x5d60c58174845f 0xbe2707c06b0e59 0x122417d4cad995a 0xb0438e4e118cf2) (w 0x230c2744e138e5a 0x15f451c48c38c96 0x1a2431a457d80ae 0x28e617d814d04da))) (q (q (w 0x38563e484631185 0x385e3ac831b0f95 0x2d0270cc6830dfd 0x129c36a4e1b8da6) (w 0x2d5c15a44a78956 0x387e15c865e9c3b 0x388609080c11c39 0x316a711c6b3035d)) (q (w 0xae415a4e2582d6 0x389e0f8832f029e 0x532714c54f0cbd 0x289432d4cbf997e) (w 0x38ae672800c944b 0xbea716cacd131d 0x275c6a44e2f959a 0x38ce317865a9c63))))))))) (q (q (q (q (q (q (q (q (w 0x316a269c4d31735 0x38d632f86a5031e 0x19da71bc4a31845 0x1d9c3e14a5194a2) (w 0x26b61ba89ac8ecf 0x2bb271cc2191a65 0xa142ed4aed8cfe 0x18e631c865a9c77)) (q (w 0x19fc0cb818d0a61 0x38f60cd87f0832f 0x197a71fc26905f5 0x10434749b39366) (w 0x37c66f8875c9c83 0x2c72721c4c50cf1 0x2b044ba4b1d826a 0x18a432c4ac1869a))) (q (q (w 0x391e1fd86ca9c8b 0x1d3a243c4870cf1 0x16c44e34e498256 0x39360ac8c829c97) (w 0x47a727c9cd11e5 0x33543c54e5181ca 0x1c62729c7830f0e 0x2ff272ac12b025e)) (q (w 0x32fc7084e578296 0x19dc2448688997f 0x39443e46898cea 0x1e2c3e8875d1c23) (w 0x1e1c0d287be9cb3 0x1cbc47387289cb7 0x32744734e5d8e4e 0x5240a582469cbf)))) (q (q (q (w 0x2dde5bb87869cc3 0x25ba731c0e512d9 0x31bc3b54e658256 0x399e2568a8c98df) (w 0x1c62734c1270ea5 0x86c735c71f01ca 0x1d443bf4e6d9776 0x272458282fa8ea3)) (q (w 0x1ea464e8a0a9393 0x1ce2737c7ad0f3a 0x32e45284e718262 0x39d60358e209ce7) (w 0x39de10581370e2e 0x39e609789fd0e2d 0xce419b8191059e 0x4ac3984e7b824a))) (q (q (w 0xcd412281409cfb 0x1f47284245866e 0x272273fc7310e6e 0x50473f83350b1a) (w 0x1eda740c4dd066e 0x1f6c3a34e8386a6 0x164470a856512ea 0x19e47398aab0a2e)) (q (w 0x12241548acd04da 0x19fc73f8a39197e 0xb3c16a82d30572 0x183c3254a399d02) (w 0x5343d28689197f 0x1a243a8811e8d13 0xb4c6288a3900fa 0x3a0415c82cf05aa))))) (q (q (q (q (w 0x1a2673e84db09ba 0x13746288a870e8d 0x1f408f4751898a 0x1c3270ac0df1473) (w 0x151c5cf4e73826e 0x39fe10d85db03e2 0xae416a84db0ea1 0x1f471046898d12)) (q (w 0xcd4740c20b0ea3 0x1a2639c8e7b0d12 0x532742cdfd09d9 0x39cc38b4e879ce6) (w 0xb3c27683d9029a 0x137426d8c509d13 0x3a3625687309d17 0x12b43ae4e8f8e92))) (q (q (w 0x3a2474784e89d23 0xce2744c2d51d16 0x3a240928e8f9cf2 0x4947404e89859e) (w 0x3a4e19a83371d03 0x12b43ac4e899d12 0x3a0419a4e958f96 0x116c6218e8a9d03)) (q (w 0x8fc12081931d0a 0xb4c19b8335024a 0x3a443e84e899d12 0x17962f2811e9d23) (w 0x13b274bc0df023d 0x399c3a14e999d16 0x39439b4e9b8e62 0x4dc6014e9d8e62)))) (q (q (q (w 0x4dc19d4e9f847e 0x64c5428b2e9d43 0x3a8e16981490316 0x1d0a752ce8b09d1) (w 0x3aa62758ea787ae 0x20a2755c12f0e2d 0x28643a1482985a6 0x43c21c80be9d5b)) (q (w 0x3a2439c410d821a 0x4dc19e46898d12 0x2d142ae847a9d13 0x27c2757cd150d4a) (w 0x339415980d9015a 0x10942404eb184da 0x2b7e0a58ade8903 0x7062df85a50381))) (q (q (w 0x3ace4e98adf0a2a 0x308c19b81090489 0xbec0a682cf195e 0x308e2788adf159a) (w 0xad422c802b11c5 0xd1c21989889d6b 0x202c21b84969d6f 0x3ae6304860b0afe)) (q (w 0x2a245a2857f092d 0x238c63d835f0906 0xaac68c845908a6 0x10343408a971d72) (w 0x202c219883686bf 0x1034304860b0a52 0x2d1675b880a8aff 0x202c1a4843712b9)))))) (q (q (q (q (q (w 0x13a43338da4886f 0x1e9462887a10c96 0x3ade26e87a70efe 0x3adc2068b4519b1) (w 0x2a8c28988df0492 0xae418f868913a6 0xd7a5a2c2d5059e 0x239a1afc2d509ba)) (q (w 0x50275bc3e10436 0x3a8419b8335047e 0x39943984ea1847e 0x1740884eb98e6e) (w 0x52465d899880bb 0x2a5c66183349977 0x47275dcd2917e6 0x30417d8ebd81be))) (q (q (w 0x14ac2894ebf84da 0xacc49082d5196e 0x1a0475f8ec184da 0x39643e14ebf9d76) (w 0x2dc4e988e29cb3 0x3b0e54982b70012 0x3b163e5895b0f8d 0x19346f784ad0d85)) (q (w 0x6943e24def8c96 0x37bc7624ec78f1a 0x23aa6f7c4e91d22 0x115c4678a930056) (w 0x5247124ec988a6 0xb546548e2c9c4b 0x263c5be8acc9c5b 0x32be1318cae9d97)))) (q (q (q (w 0x297432ac6550a65 0xaa40da800d06c2 0x297617d82fd04d6 0x1f22766ca750299) (w 0xe1c5544ecf9d8a 0x98c5978561068e 0x1f82554c2d5131e 0x1cb43f1872917ea)) (q (w 0xb4c0a48cfe9da3 0x17c44088c2499ff 0x37340a685b30476 0x170427885631266) (w 0x2b7c0a64ed38d02 0x308e6598c229dab 0x19e2595cb2b17f9 0x290422c4ed78ae6))) (q (q (w 0x62c19a4a4188a6 0x257276cc2b1131e 0x19e431b85b7085a 0x328c31b442d8cee) (w 0xb4c7154ca3917e 0x37344aa814d119e 0x14c2e58d290b02 0x160655b826d05f6)) (q (w 0x19da467c48d0cf1 0x2b32651cca306f6 0xcd415982b50316 0x9042a988849a53) (w 0x8440a24553828e 0xf741ef84809c57 0x14ec27684e90fc2 0x3b6e67f8e2c8903))))) (q (q (q (q (w 0x255417d81db119d 0x24f2467c26d156e 0x91a49ec029089a 0x92452b4edd83be) (w 0x1a2454b4a579b4a 0x1a244e94edf863e 0x2c1c3984ee1863e 0x1d0475b8e110e2e)) (q (w 0x3b8e39b87490e86 0x142a71dce3b0bb1 0x82c19a4ee584a2 0x4bc0358de49dcf) (w 0x39fe00c8e7e9bcb 0x4840f881a3013a 0xf8410d8de5023e 0x146414b812f00d6))) (q (q (w 0x1d0475b87169dd3 0x3b8a75bc7490e86 0x13b276fcee11dbe 0x310a771c3e1025e) (w 0x86c771845b1666 0x1c5c551874307c2 0x316a771c31f0d12 0x4dc5844eeb934a)) (q (w 0x263c1248d870e62 0x137439b87491d42 0x3a8676f81e31dc6 0x1d0a456c53b1159) (w 0x1c5c39f88ad1546 0x3b8e18f86890e8e 0x3b8a776c06b1ca1 0x3992750cea11dbe)))) (q (q (q (w 0x3bbe3988d870ff6 0x3a8439b8749160e 0x3bc629d85da9d43 0x5de4c7817718b5) (w 0x3b7c0f18b7d186d 0x3adc6598ea11d6e 0x1c5a61bcb071d42 0x35c43a18de51d12)) (q (w 0x3bbc61b87450a12 0x1d243a0873f034a 0x30de76f8ea10e6e 0x1ca46f2c5931835) (w 0x2e82750c72f0e4e 0x3b7e3e387bf1992 0x1ed4777c6111739 0x1ee63db87bd0f72))) (q (q (w 0x1ac1ec8e031689 0x39cc19c8717024a 0xb4c167814d0476 0x39cc75b4b45986e) (w 0x53418f8689152e 0x30dc5a282d3059e 0x7c4008802e9c07 0x5140a982150312)) (q (w 0xd0c369861b0d2a 0x11a4456859b0c92 0x1cfc29d864d08ce 0xae45a287431c06) (w 0x5340e482d50e8e 0x30dc3a482d3059e 0x7cc0a78ec28023 0x357409081a50182))))))) (q (q (q (q (q (q (w 0x1ac7708ee30e82 0x39cc19c8717024a 0xc7c34484dd0476 0xb3c0a687370572) (w 0x443a2861105a6 0x30dc16a87470e92 0x3a40738e7e805f 0xf84090811f03e2)) (q (w 0x54e097806b0436 0x19ac6a18ee50b39 0x356a0c4c611114a 0x62230dc1450b3a) (w 0x186c186880d0b26 0x11a4324853b0a8e 0xbc3a1895b08ce 0xae400887450c22))) (q (q (w 0x5340e482d50e8e 0x1cdc3a482d3059e 0xd7c6284011986e 0x1d04452874509d2) (w 0x12b418880e510fa 0x1d1c0088e7d0e62 0x30dc16a87370e92 0x4618f868909ba)) (q (w 0xb4c0a685b31c85 0x1f40f7820b066a 0x24cc3a08dcd034a 0xbe39b86811546) (w 0x2c1c10587d70e2d 0xb4c76a4189866a 0x1d040d28189059e 0x78c39b802f1d66)))) (q (q (q (w 0x44278831f0d12 0x3ba4456873e805f 0x1d0c39b8dc90e8e 0x445838717005e) (w 0x1ac5ab8c5a8023 0x82c38b8e610022 0xbc0f18335160e 0x1c5c45681528023)) (q (w 0xb4c3a3814d1ce6 0x1d0c00882cf05aa 0x4614b8737005e 0x1cc40728e7d1471) (w 0x22ca008c7370022 0xf84473402f8a12 0xcd409b820b0e2e 0x274c3a182d5066e))) (q (q (w 0xc7c3448a970e82 0x2a5433441538e92 0x54c39884ad09d2 0x1d044e987430b26) (w 0x1d2418f8689152e 0x112c421415385aa 0x212c1598eb10a26 0xb541368a851d76)) (q (w 0x2aa47518a8e8313 0x1d1c0a981891db6 0x4418f868903c6 0x62669e814c82a7) (w 0x54c0928b090e8d 0xcdc73b833482a7 0x212c65d814c86bf 0x1d0a225c26d195e))))) (q (q (q (q (w 0x1d143088a21048a 0xd7c39884ad0896 0x13740f18a970e82 0x18f4008831f0d12) (w 0x3afa1afc74902a6 0x4418f868903c6 0x904670814c8897 0x1d0c06f819b16fa)) (q (w 0x1ac456811f03de 0xcd409b820b0e2e 0x186e39f8011066e 0x1cc425682451d51) (w 0xd7c3a484dd0c36 0xf641e4424582a6 0x116c0608457069a 0x18444ad8d5d0242))) (q (q (w 0x1c5c0358ebf0e8a 0x54c31e84dd03c6 0x1a2400882450572 0x1d0a1afc749063e) (w 0x1d143088a2113a6 0x39cc39884ad0896 0x1a2454b874106be 0x5343a48153063e)) (q (w 0xd7e12282cf05a6 0x112e65b8ebb0a25 0x17e430dc5090e81 0x114c06f83f914ea) (w 0x1f409080c1023e 0x18444ad8d5d08b6 0xd7c39f844b0e8a 0xc7c34484dd03c6)))) (q (q (q (w 0x1d240a9863d0022 0xb3c169814d0572 0xb4c7434153848a 0x54a122c337059e) (w 0x62400641539cf6 0x5ac0c985308313 0x112e2568a4c86bf 0x330c2958a3119d5)) (q (w 0xcd4340826d150a 0x19e408482fc8d2b 0x308c1238edd03ae 0xcdc0a083350d2a) (w 0x2a5c48488f28d2b 0xcd4105831f0d12 0x13b2459c74302a6 0xcdc0928c4308b6))) (q (q (w 0x242445687469213 0x1d0c1f088b30e7e 0x62c0c98241150a 0x1c5c34a8149028e) (w 0xc7c34484dd03c6 0x9060088153066a 0x163417c819b1bcd 0x4419a820b0482)) (q (w 0x1d0c10d81ee8483 0x2adc46789330336 0x176234ac06b0d02 0x1d0c2c8821b07c2) (w 0x78c34a8c230c6a 0xb5418f868909ba 0x4416982cf029a 0x2a3234ac24102a6)))))) (q (q (q (q (q (w 0x22ce33c88ad8946 0x233c49981db0e86 0xbf2484c681156e 0x242431a81db1c2a) (w 0x1a5438b8e731cfa 0xb3c16a82d3029a 0xc7c34481530482 0x12b464440118022)) (q (w 0x54e27484ed190e 0x1822120c6110fc1 0x14ac30446898a26 0x172c3404695856e) (w 0x274620689d09213 0x23c04a83850079 0x25626d8cda811f 0x25da1c2c1e30e35))) (q (q (w 0x1724410471b8b82 0x25de2e08dce9043 0x2b7a53ac67f1be5 0xb4464f4a9589e2) (w 0x2d160578caa9553 0x33b2611c1491a09 0x19fc4e24c378b92 0x321e73c8e70938b)) (q (w 0x19da644c4f119fd 0xb5c71a4c9f898e 0x2cbe16a8b2e9957 0x181a65ec1491979) (w 0x18ac64f4cdb8a22 0xe061c08ab8993f 0x32aa55cc5c11a25 0xb3c6654cab8292)))) (q (q (q (w 0x16d611e85b49997 0xcd2670c3d9078d 0x3b7c3db49cd939a 0xf847684ceb8f92) (w 0x10ac1a48a8099db 0x1c9a540c887082a 0x176c2eb83e10b26 0x34167308c8499ff)) (q (w 0xcda689c1d70389 0x20a40a64d3d859e 0x25fc694482990c2 0x51c7698ade90c3) (w 0x21865518caf10c2 0x312e1598c4b1d69 0x177c5bd4d2992fe 0x34a41678c850566))) (q (q (w 0x177e4308681152a 0x1eaa430cd3d0299 0x164c52b4b7b8b26 0x14e42f84a578622) (w 0x356e008873c9a53 0x30435f8db10241 0x92413e82b304ba 0xa5c2fc85fb07fe)) (q (w 0x18443a44dc98572 0x2934081866a9b9f 0x1d043a481038b26 0x373c3a185e50e62) (w 0x380e54b873e9be7 0x37cc6e787430fc2 0x1cda6f9c7470e8a 0x37c07282490602))))) (q (q (q (q (w 0x7bc2f285fd0336 0x1ac10d8121087a 0x1d243a187170c22 0x37cc39d87310e8a) (w 0x274c39f4df38e8e 0x372455187410a12 0x192c39885e501ca 0x37263a28df31b9e)) (q (w 0x37c07282fb0e6d 0x10f42fe85e50492 0x1c5c03586110242 0x372439887450e92) (w 0x4ec09e87470e76 0x1e026e4c1251ab6 0xacc08f826d01ca 0x1cda6e7c1210182))) (q (q (w 0x179406f80e513e2 0x356c09d813d0e62 0x232a6e4c1251b92 0xbf45b081db1c9e) (w 0x37c2f248cb8c6a 0x4940f18caf1196 0x38d66e48d5b027a 0x38d4727ce9d0bc9)) (q (w 0x4946ad813b027a 0x7bc60d8e0e9c6b 0x2d8416983350416 0x179406f82fd0336) (w 0x78c682873f0e86 0x78c68286350b22 0x38d40928a971546 0x393c6ad813d1b92)))) (q (q (q (w 0x4946ad813b027a 0x7140ed8cb08bcb 0x9b455b82fb00a6 0x125c1378c289c6b) (w 0x393a73bc60d0936 0x1cda727c1e31c6a 0x1cc438b8e799cc6 0x2a8c54b85811cf7)) (q (w 0x356c09d813d1c9e 0x4940f185e50d02 0x1bc73745819b92 0x17963918aa3152e) (w 0x3a026e4c0c11751 0x1cc22c0c58105aa 0x30144ad4e4f81ca 0x218c19b4c05914a))) (q (q (w 0x3b613580ec90c7 0x39be326895b0d85 0x44e264811309fd 0xc3428183cd1c75) (w 0x301422d873708be 0x25c46f94c0592b6 0x91c0eb82fd01ea 0x78c19b833905a6)) (q (w 0x37ce2c089ff0b02 0x38ee28087e914c9 0x1d0c3a48c050e75 0xcdc19c82b90416) (w 0x16046f98d5b0e8e 0x16044324c058e8a 0x64c5974c05980a 0x2c246024b2f8292)))))))) (q (q (q (q (q (q (q (w 0x160419b4c058b02 0x16b45b08cc49be7 0x357a2d6c63519f2 0x1eac30a85470a76) (w 0x7245e88d5d0c9a 0x1eb43c0814d18a2 0x19da6aec7b10f5e 0x2caa45fc4ff117e)) (q (w 0x131c31b814d17a2 0x82c2d68d5d117e 0x37cc15c82d30672 0x301469e82970022) (w 0x160469e88290b02 0x24c22d6c5811612 0x75c5f946378b02 0x397c3d548bf956e))) (q (q (w 0x53411c85e51263 0x179610587b30f5a 0x15bc6a983a11059 0x18642c981a511ce) (w 0x1b0c2a3853b0a8a 0x239a416c64d0c96 0x116c2818749079a 0x243c46d482d905a)) (q (w 0x20b43e887bb0b26 0x20b63a081a503da 0x236c407880d17cd 0x383c28c87490b26) (w 0xa5c41687410ffa 0x1cfa406c7370e86 0x282a407c7171982 0x1eec707882d87b6)))) (q (q (q (w 0x203c3d2890f8e5a 0x8e44068a970e86 0x82c2f988d50392 0xae416788bf0bca) (w 0x18dc2c08339066e 0x18dc43180110b5a 0x1f41e445e58b02 0x218e0f185ca901b)) (q (w 0x34f455b888f0671 0x16b431b8737117f 0x1f43fe45ad8b02 0xce410585ad0e82) (w 0x203c3a145ad8b02 0x203c48787c8901f 0x1e8c66a879e91ab 0x2bac30788d50f4a))) (q (q (w 0x235610581e3048e 0x2352487c4b90a01 0xcdc19c82b913fa 0x16b454b85811a7a) (w 0x34f441486370bca 0x8b439945818b02 0x16b61698581066a 0x213a2f2c5c90e65)) (q (w 0x1ea231bc1650b8e 0x1ecc3d687ab1bca 0x1d147378ec49053 0x13b46768742909f) (w 0x82c0928c511052 0x160439983350466 0x1cb4623893e9053 0x20a43d887a50f92))))) (q (q (q (q (w 0x1ccc09283350466 0x33b476248298b02 0x314415c812509da 0x235409b8dee91ab) (w 0x235662882b9024a 0x23543d9895b0f5d 0x50246acc510572 0x3e407a800d0102)) (q (w 0x6c46878ca705fa 0x3a4409b8cec93fb 0x1ec43e484e909da 0x4944148c5111aa) (w 0x5bc2e485649053 0x16b428b88290acb 0x3312414c5810e66 0x118c3c048d58376))) (q (q (w 0x3184414477f8efe 0x24da414c5810e66 0x39bc4604937800a 0x18443a24be78c9a) (w 0x1924602c74917e7 0x1d0c39f8cc18a76 0x306c2c9874899db 0x1ef418887b89a1f)) (q (w 0x1d04687873e8f73 0xae46764d0f8e86 0x343c6a9c20b066a 0x89c66b4d0f8e8e) (w 0x1f826aec73311aa 0x30163a1873f180a 0x1cc43a28ca10e91 0xf3427e8d5f8946)))) (q (q (q (w 0x1d0c22d853b0bb6 0x354c39b8c050e7e 0x16046878d5d0e8e 0x20a6414813b0b5a) (w 0x2a5c28b85650e65 0x16b62d685811052 0x2a32414c97d0e79 0x265a687c7c91d22)) (q (w 0x1d144b78509087e 0x398c3984d538e62 0x30dc3994d5d8e2e 0x37ce62087329bdf) (w 0x16b62d68e5f8b02 0x39be113822d10c1 0x39a672a8e690e45 0x1cca2c4c5c70b11))) (q (q (w 0x39bc3994e7f8b02 0x16b419c85ad0b02 0x39be11a83388b5b 0x32dc46f8ccb1509) (w 0x1a041368733122a 0x3a8e0fc86809d3b 0x25f43f181370ea9 0x4dc3964eb189da)) (q (w 0x3a46274893f1d22 0x1d32759c6190da9 0x3ade3c6878112fa 0x1eca414c8290e61) (w 0x4944144ebb8902 0x1cf449f87169053 0x3aec4148137127f 0x1ea2414cc51024a)))))) (q (q (q (q (q (w 0x3ac609287bd1d62 0x3ac44148e910f61 0x4942f98c510e86 0x47c0448c1a9053) (w 0x1d040728593141a 0x14ec39b87170e62 0x1cfc3a187490e8e 0x3184414813b027a)) (q (w 0x4942c08e9d0e66 0x118c3d340898b5a 0x2f8c04445ad8f66 0x1ec2044c5810e66) (w 0x255c19c47a7975a 0x20f40a64829866e 0x1ccc044882892af 0x32ec4c740898b02))) (q (q (w 0x1a041368cb70b86 0x222748caa30a26 0x37943d540899cbe 0x1eb43d487b10f66) (w 0x2c9e5938e209bcb 0x1c9272fce750e59 0x39d47504e9d9cea 0x379409e8e5f1d3a)) (q (w 0xcc439981250022 0x12ec27f4de58416 0x1ecc77787aa9cbf 0x1922750c7af0f5a) (w 0x3ac63d986110fb2 0x203a75dc21b179d 0x1ec2407c7470416 0x3ac63d787ad1d62)))) (q (q (q (w 0x3a4c19889ff101d 0x47c06f8ecc901f 0x203c19c812500fa 0x242474982cf05a6) (w 0x98c62e480f8e66 0x3a4e62b82b3056a 0x1a0411681f71989 0x331619a880f18ae)) (q (w 0x6c419c8b430281 0x3afc09b8e9a9d7f 0x53419c81251d62 0xb3c42482b905a6) (w 0x20a74dc80f198a 0xbe402682ab16a2 0x3a6c09e81b105fa 0x2244248339194e))) (q (q (w 0x5340d8884f08b6 0x331415c82cf05a6 0xd345024b51901e 0x142428e8121140b) (w 0x1ef4361812500ce 0x329c3e787cb0f8a 0x6c45a882270672 0x224427845b029a)) (q (w 0xb4c16782b9101e 0x237a5a8c747198a 0x9b454281fb10ee 0x144c5a88cb70d02) (w 0x5da43bc80f18c2 0xcda5a8cc5b0316 0x2dea653c3351bca 0x1cfc29d8c1b19fe))))) (q (q (q (q (w 0x1e0c3dc8754998b 0x1e144b787568f73 0x4ec3dc8c1b0b26 0x1cba3dcc125198a) (w 0x3043dc86c3174a 0x1b0c6414cc599d6 0x1b0e3e787c50f7a 0x9946628ea31525)) (q (w 0x2124119820b0492 0x381c39447cf90ee 0x33143dc86c2998b 0xacc15880c1029e) (w 0x329c11981250f9e 0x1b0e19b88770416 0x1f243e18bcf0e59 0x82c11986c30fa2))) (q (q (w 0x1922361c335194e 0xae466047b997e6 0x1d1c39f87430d86 0x164c7738c1a8d87) (w 0x1d0c39f87490e82 0x329e3078cd88f9f 0x1b0c28980890c92 0x1cfc29d87cf0572)) (q (w 0x1cca361c7470e86 0x1b0c63087cf9ab6 0xcd47308b509983 0x1b0c660813d18c2) (w 0x25b43944b5190ee 0x1eb4660c13d1776 0x1d6409288a5095a 0xcda662c7590622)))) (q (q (q (w 0x39b408f4b5196a2 0x373a67fc07d1c42 0x33fc09e875300fa 0x1ccc19b81250022) (w 0x1b0c43b8b5118c2 0x21d46a0872496a3 0x4f45f986490a76 0x2fce09280111d62)) (q (w 0x1b0c5f98c610e65 0x2fce5a888770572 0x2fcc3e38cc50f0d 0x18447294bf390ee) (w 0x1752662c2b90f12 0x14ec32485db1b52 0x3ac46af84fe9ab7 0xae4427845b0022))) (q (q (w 0x21dc5a88bf3198a 0x331441e8732998b 0xb4c1678bf3029a 0x398c3974bf396a2) (w 0x357e092813d198b 0x23a25f9cbf30e91 0x47c060840d01be 0x49439e807d0242)) (q (w 0x2624203834a9b53 0x248c1e68d5b06d6 0x1cfc457845b0a06 0x101e20389889ab7) (w 0x373e2388d1b0a05 0x103406e88fb1311 0x36a46ad873c9bcb 0x440448b510572))))))) (q (q (q (q (q (q (w 0x1b0c5f98c610e66 0x33060928cc096a3 0x33046d4cdcf1bc9 0x440448b510f5a) (w 0x1b0c5f98c610e66 0x357c6d44b5190ee 0x2d443c6875f0f66 0x2fcc63087330022)) (q (w 0x21de36188770112 0x176a5a8c1491bbd 0x14ec19a820b1782 0x16762ce87109783) (w 0x4dc39f8bc10e79 0xae43dc4bc18276 0x1ee639f8bc10a76 0x1cca5e0c877066e))) (q (q (w 0x397a4abc01112ae 0x255c5f38eb108b6 0xb3c15c88770f72 0x1d243a18bc105a6) (w 0x1f4c73a87228f73 0x49409d81370f5a 0x255e39983370022 0x318415c8d5b0e65)) (q (w 0x1cf43a1813b0112 0x1ccc008887712ae 0x1d2436187b918c2 0x3a0439946c38e8e) (w 0x2fd408187188f73 0x7ba081c72b0e4e 0x37c081821b0fe6 0x4f443bc07d023e)))) (q (q (q (w 0x1d2409280110e7a 0x255e3618a970e66 0x28561fc8a150bf9 0x3044b680df11d2) (w 0x1eb409e87291752 0x1f1c66487650022 0x1d96044812512ae 0x1724169835f186d)) (q (w 0x2a5c28b87650aca 0xc44750435f8d86 0x2a5c3d987530f02 0x40c5e787408ecb) (w 0x40e03e811f1cda 0x40c3c68cc50ebd 0x1d9409e8a970207 0x49436187330022))) (q (q (w 0xb4c712476586be 0x1b0c5f187648f8f 0x2eec6a087288ecb 0x1ccc00887ad027a) (w 0xd7c3b28be3024a 0x34c0c4435f8d86 0x3b0465d8caf01aa 0x2a5c340826d0b92)) (q (w 0x1e0452b87aa8313 0x33fc39947658ea6 0x2a5c0928765027a 0x125a3b2c7330022) (w 0x6243b24957881a 0x1d9604486c306be 0x1d643df8bbb10f9 0x62439987650f0e))))) (q (q (q (q (w 0x224361835f152e 0x1cbc10d87d68ecb 0x1f2c76387b3027a 0x1ccc0088a970eca) (w 0x224361835f0312 0x181c29484588313 0x10342bf84370556 0x62421bca970d02)) (q (w 0x2f8c04486c306be 0xd7e19b81898d86 0xfca2bfc97110ed 0x30449185031022) (w 0x1eb47678ba908b6 0x30406f8a5c8ecb 0x5343978e0712da 0xae44b887650afe))) (q (q (w 0x1ccc00882d3059e 0x62454b851706be 0x6246f680890d86 0x15fe1af82d3059e) (w 0x37b44b881030ec9 0xb4c16782b90312 0x1ccc008808906be 0x40e3618a970afe)) (q (w 0xd7e3c28bcf0e3d 0x2240818437066d 0x1b0c5f181890d86 0x1c8c3e98bce8207) (w 0x443d987ab0f5a 0x62609d81370e66 0x75c07680f50219 0xb4c167824703ba)))) (q (q (q (w 0x2a5c0c483370672 0xcdc16782d31d0e 0x40c3618a970312 0x40c09d873c81db) (w 0x1d020c4c7330022 0x1f41af84378ffa 0x1ff21afc73313f2 0x1f143c6872f0436)) (q (w 0x1ccc03e874306be 0x1b0c54b80ed0312 0x6243e3886086bf 0xd7c73980ed0d86) (w 0x2e2c1a540ed8206 0xaac05f8be911f6 0x202c30386090822 0x15fe06f812286bf))) (q (q (w 0x43606080d3021a 0x43422c86050d29 0x774089835f0a52 0xb4c03e82cf048e) (w 0xcdc49883390d02 0x1b0c54b80890022 0x1d0c3a489f90e66 0x40c0c480ed048a)) (q (w 0x3b63a386c317c6 0x40e3b480110f65 0x3041598a7d1d69 0x1d14308807d0242) (w 0x4360448733024a 0x256c22d8a1508a5 0x24742f841898c22 0x23a417e840516c2)))))) (q (q (q (q (q (w 0x47c06080df0ac6 0xb4c198807d0242 0x1ccc092810d059e 0x1d2407680890282) (w 0x3b2c15c8188821b 0x48408f80c101be 0x4439187af00d6 0x4ec0818cb30e66)) (q (w 0x4940768089021a 0x6266e482b2821b 0x256c22d8dc908a5 0xfe412481890572) (w 0x184428485f90bf6 0x443d487af0f56 0x43409e81030e66 0x3b40448aa3024a))) (q (q (w 0x2c9a081c0ed10ca 0x43630885fb0a12 0x4343ad8d870f11 0x92419a820b1d3a) (w 0x43639988a1131e 0x116c5d480c11d91 0x1f020c4c73312b6 0x6243ad87891c22)) (q (w 0x4ec399810d0572 0x43609287cf027a 0x1e343af8eed0e5d 0x1f3c09d813d021a) (w 0x22455181250e66 0x3b2081c10301da 0x40e3a3810310ca 0x4363c68e510ebd)))) (q (q (q (w 0x40e07689d30205 0xd2a0c4c9bf0a05 0x91625a84b71842 0x103473b89451355) (w 0x224551851306bf 0x158e08180ed1d22 0x30408f80df1a31 0x4dc391806b0242)) (q (w 0x1ccc00885630276 0x219409280890206 0x310407689d301da 0xb4c5a8408981da) (w 0xaac5ec8ca281db 0xcd42db8b6105f2 0x23cc31a8cf9028e 0x2ea2081ccaf1196))) (q (q (w 0x18263998563824a 0x1a5619a8c8512fd 0x3b2a361c8cf0389 0x32cc56f814d059e) (w 0xbec02986c28eb7 0x2a8c1368ab70a26 0x1b0e044880f0eb6 0x30406f81250239)) (q (w 0xbec1988ccb055e 0x8b41138acd19f2 0x10b23adc0890d86 0x5344fe842d8972) (w 0x1d6c19a8c8505a6 0x18da3adc6c30112 0x18de5e888d5045a 0x1d6c19c8d3d19f1))))) (q (q (q (q (w 0x18de04486c30c6e 0x32cc11a8bdb1915 0x6c44cc814c8eb7 0x2adc2898a3103f6) (w 0x18dc630868104da 0x18de04486c30eb6 0x1d42361c1a505e5 0x494399820b0662)) (q (w 0x2244848bd10d2a 0x2244848bd11936 0x1a5625c8e768663 0x1a523a8c9ed131d) (w 0x183c3244695881a 0x1ec40a687d915d6 0x3b5c34a475b8f5a 0x1d6c09d87658972))) (q (q (w 0x1ee415c82cf05a6 0x1ccc2c080111212 0x22419886810c6e 0x16023b4c3370eb7) (w 0x3b723b2c7330eca 0x133c33c85011816 0x2054315873d0eca 0x34f434080110672)) (q (w 0x1d6c3b482d31212 0x22431b87330662 0x1d6e60c82008663 0x1d960fc8c5317f9) (w 0x4943a18c51127d 0x1da411983348ed3 0x183c4a547698662 0x1cfc3a187898fc2)))) (q (q (q (w 0x1d046a9873a8f73 0x1cfc3dc87c18e6e 0x1da409d87430e8e 0x1da631b81250112) (w 0x1d0c3a388af0e7d 0x1ee23ebcc510f73 0x1d0c3a3873f0f82 0x1da415c87d70276)) (q (w 0xcc463081250c6e 0x1e8c23187ac8ed3 0x183c53747a38f92 0x1d1c39f87e106a6) (w 0x12043ce47b98a26 0x198c3dc87a50f3e 0x1e963a185f3024a 0x1e923bfc77f0f15))) (q (q (w 0x4f473d47a598a2 0x1da463087a50276 0xcc431b8089024a 0x20f4624814c8ed3) (w 0x1da63b48d3d0662 0x53445782b918ad 0x2e2446047a58f52 0xae4326864b0a8e)) (q (w 0xf7c0a681c918ae 0x1e9427484ed074e 0x151e09287a68393 0x52c64287650d01) (w 0x3b42a381c9059e 0x22419881250c6e 0x7261988c610e86 0x39da2a3c125175d)))))))))) (q (q (q (q (q (w 0x128c6fe8137081a 0x151c3d684e909da 0x144c31b81250392 0x20a4198876918c2) (w 0x291c28e41c98662 0x1d044b785090182 0x151e22d87310e8a 0x1d961a6814f10e1)) (q (w 0x115c3d2c0c11c0d 0x4dc28e8717069a 0x1d143a085470a12 0x1cfc092845b0a76) (w 0x1da463081c90e6e 0x148a2a3c6370662 0xfe41a685ff11fe 0x1d1a3d3c45308ae))) (q (q (w 0x6640a645478a8e 0x315c1be837f1092 0x114c15582ad06ce 0x10345b38095106e) (w 0x1b439643679b9a 0x144c1b3854686ff 0x224198876918c2 0x1d0c41481c908b6)) (q (w 0x1e2404441c98662 0x1cb21b3c1c90e7e 0xd9c3c5875d1cc6 0x4f409d81250c6e) (w 0x23442ea43678392 0x14ec25c84fd079a 0x2241b3845b0392 0x21d44b687248a8f)))) (q (q (q (w 0x47406087a68f13 0x1e2c3ae850901ca 0x1e242a387cd0f86 0xcc43b48c610c6e) (w 0x72409e813b024a 0x4ec34a836708b6 0x1da463085130c6e 0x20a40e480890662)) (q (w 0x4ec66043678662 0xcc40e483671052 0x32cc76941c98c6e 0x16040928dc90bbe) (w 0x219439981c90112 0x7260e48c410392 0xcdc67c82d3117d 0x39fa198cd3d0672))) (q (q (w 0x72454b8e350206 0x532081c7cf0112 0x72454b87c7085a 0x1f3c044813d1a0a) (w 0x254422c43678206 0x126c24b852900aa 0x1a0420684b90d2a 0x40c399858106ce)) (q (w 0x1f3c04481c90276 0x6944fc81ee8207 0x1ccc39b874100fa 0x72454b81030662) (w 0x1b7433c40898112 0x40e26785010672 0x274c0e48be30111 0x9bc52140898392))))) (q (q (q (q (w 0x21320e4c4111616 0x376c39c433181a6 0x25aa1b3c7430e92 0x32dc46f8a8503f6) (w 0x10b613689151232 0x24bc2898ac511bd 0x2444490452984da 0x31445d6454784da)) (q (w 0x39c43a184dd0b03 0x34c48945df8112 0xa0c6b2463784d6 0x18445d88ced0de2) (w 0x1d0c3ed87450e72 0x301423384690e92 0x1c4234ac0890e66 0x1d243a187410b26))) (q (q (w 0x3014322864308ce 0x39c434a46dd99da 0x1a5604486dd18c2 0x3040068ebd0a51) (w 0x39c421681c91226 0x137434a868104da 0x1d0a0e4c5df0112 0x224738842d975a)) (q (w 0x29ac2118afc8bbf 0x166c53986d509c2 0x1d0c3ed87390612 0x119c23487370e92) (w 0x72604481c90bbe 0x350c4eb8b410659 0x2a4a2efc4e91a92 0x1ce234ac2b7016e)))) (q (q (q (w 0x6d471746dd8112 0x128c27446f185fa 0x23aa3b4c49d0e23 0xb1464047898be6) (w 0x1fdc60e83dd058e 0x1e9e10c8bb11002 0x119c24086130fc1 0x86477883df0f4e)) (q (w 0x72439f87330cc6 0x1b760448e710dba 0x116c23184530e75 0x1b7636e87428f4f) (w 0x1ee622b87651525 0x1a4c19681d51835 0xb1421286d515fa 0x1f0645787e1058e))) (q (q (w 0x10823e6c0c11d71 0xcac19782891a8a 0xad42f982b90c92 0x14ec438814f1526) (w 0x1d1428489648faf 0xe6c1fc840d0e82 0x47424e849b071a 0x3043e68737098a)) (q (w 0x115c1a687d68fb7 0x2c33187db0faf 0x1cfc231873b08b6 0x2dbc0448739175a) (w 0x101f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(8,106115153797167),(17,589330187723269991831885373575),(23,76472749435870610476327015),(27,954875282531164297),(39,1071953480082833547),(46,8117346601489736564875),(49,586850075887736166076705276042),(68,136354341593271),(71,53198934889708114599313542),(74,133605160050823),(104,3173083187703512645638),(109,14362787991),(110,129207717478605),(113,224852074258438),(117,2139948428184489377798),(118,8929093428670369226921),(129,76473192180283766272688285),(131,15287927286549306779912201321480167450),(134,9297996768450533654542),(137,8302034749395301539980),(162,222104838832168),(169,9297861653862831292448),(186,589329584920792334981152489639),(187,599232499111769452597506064552),(188,1035929631335964806),(196,596759038323855109586009981073),(203,1040455773703315625),(213,17531121683048928624328710),(214,32038452888361113923944458),(224,76473450479738993033724076),(227,14362787863),(228,5111781310923742174502445749575777),(232,1058448728716075162),(279,8781474434036165386382),(288,4612231017211802476632),(290,9298244509318174744797),(313,950361788171845811),(315,1135033558256771143),(322,37783396483989687744757812),(356,2361439976303886696488),(357,4427475312559356477480),(379,1121523863517585497),(398,37478951172067865624117276),(408,999917878961954963),(414,1085473625417711761),(417,216059672625224),(428,2170472869535577772188658445910034),(429,14462706768234112671750),(431,5111781311830288965278423630405788),(435,9298239982617259008032),(445,8191349782456284315798),(446,133606300901577),(447,136349106503695),(448,1135044011537080521),(450,1080969473349263407),(469,224854087524358),(472,133606300901530),(476,435806883542358030672054009992),(506,131956429430928),(507,134702725259445),(515,73450730043780507719344328),(528,112434676561689027270869044),(529,563016478237302816),(534,131947905613856),(538,139104933011676),(539,1053874751619325966),(549,37783396492999086157078557),(554,972895731106103367),(565,4427619445341766123592),(574,136354476007638),(576,307045703955184262902547415072),(578,9335174031210683580598),(579,139104060432587),(595,1837521980522823709),(614,9187491980683265704093),(617,139101979648157),(632,139104932995265),(637,1139543212648317098),(645,1000292125991859179243174199336),(647,4206335084793312657414),(660,623996742166801316111747072139),(662,124807925784691),(670,508966138433773641),(675,73450729886136376067539078),(681,76171219038350535688724649),(689,10804912150),(690,74962256293718160435437736),(702,15906463915),(703,10402054158),(704,9150593984531796860960),(708,1062978719843737770),(709,1090000867967975594),(710,7121285486199533084817),(717,563012082808397901),(718,20771540473459218341595872759017537576),(719,33853944816841031007174696),(726,9298167937122211668057),(730,9187564047073665196177),(733,9298244509318174605513),(734,76171182144862937689759914),(751,2535541387423104822197759095668768),(753,8633913996085943459883),(754,16040910894),(757,1121528814205984944),(772,11678261270),(781,128650578813027),(784,37480832969660159670714408),(785,112434676557185976996626482),(793,1139545409590984885),(794,1139547061408858292),(795,69521167570066619963170950),(796,623997043402050974995499638963),(799,37783396461469490047844432),(808,130305751867434),(810,72544072590572630381633702),(814,1121530463204868153),(833,213856219643910),(834,563016481592983602),(835,216055242899462),(836,76171477315285565692125362),(837,213308745809960),(838,34456525915544702910005266),(839,222652312666118),(840,224851335921670),(841,224853617901608),(842,8929174493463661822102),(843,9335174030111171870889),(844,130845172359183),(845,218256548134952),(846,216057524879400),(847,3187043),(848,213310893555784),(849,3186983),(850,1139547611231617208),(851,3186987),(854,3350823),(855,3219787),(856,32038452901873012317683722),(857,164378196393990),(859,33851841631294956146851856),(861,3186995),(864,3350835),(865,481917599077490714),(867,463924643527843887),(868,136355885244595),(869,3099395317538511470598),(870,218258695880776),(871,3318091),(872,220457719136328),(873,222656742391880),(874,224306009833544),(875,9597173830),(876,3911088089980690038854),(877,3318099),(878,5030631862445897054135172799078497),(880,3187027),(882,1824024375511933004),(884,136902151184556),(885,4575211411229903487004),(887,837771247530205330),(888,842273746907775115),(897,33853944816845430664527921),(899,292766415130460189),(902,106114483224721),(904,121502545149984),(905,36573880323514957748928556),(906,1053937981860438171),(909,1085494518957400233),(936,8486331036855090684078),(941,71939720181063231424790694),(944,62128917135430),(946,896308143188746343),(947,9150639005139001606187),(948,8191264180520675377184),(951,9150593984536427307062),(959,9150593984536695742522),(964,569508639874179046496250413171),(967,1035945574924869696),(977,9150666047630171045977),(978,10133700625),(979,8191300207120281772121),(988,329430221637884308875476021762138204676199),(992,2454451367624001963072709315797024),(995,8929264569304701395113),(998,102265051603041),(999,123158255820974),(1001,8264925050529462878257),(1002,14832836817),(1003,20280743991121463112336874394468103952986689511456),(1004,9150621011627119288416),(1005,42041338594000412777019907703644626976),(1006,1117015867454554321),(1007,53332220182593),(1008,544999334170386520),(1009,8855473062466563088465),(1010,100617260703894),(1011,74962256325246109492125894),(1012,119311240405195),(1013,2515318406498379772374779905572936),(1014,37480722275684918531293224),(1015,1058448728514674830),(1016,463901001410535466),(1017,12550619179),(1018,12550750235),(1019,508942495779250208),(1020,8855139778499468304443),(1021,101167351095319),(1022,481917598943272974),(1023,123154966519841),(1024,36574175444396339576045600),(1025,1094477525801844870),(1026,34456489031063754745643026),(1027,544971292731129894),(1028,562985691509096496),(1029,1135043461982617785),(1030,5369282607),(1031,2821381865941917425247316611199721535674523680),(1032,999917328803635350),(1033,1062978716488294539),(1035,139104596893867),(1036,562985691509096480),(1037,220455571390504),(1038,1139543212648243404),(1039,123708011421850),(1040,1044962122311065775),(1041,9335137999664885547210),(1042,842269349062525062),(1043,842273747377537158),(1045,8892344075504450085024),(1046,508963388580306958),(1047,3099395317540793450536),(1048,118211661086854),(1049,139103322218696),(1050,1139531664957218976),(1051,133605160050886),(1052,73753441114032280147820603),(1053,9335065930524431892640),(1054,106114617548960),(1055,1040432131183337622),(1056,16980353224),(1057,9187573042176412975271),(1058,9150593972441799458873),(1059,8634085096041432768608),(1060,106114953126063),(1061,869297544769192109),(1063,623996742129952887595940380728),(1064,132504104665263),(1065,102816619585650),(1066,126451555590243),(1067,1139547611231699122),(1068,842273747645841542),(1069,76473745654665222811222200),(1070,4427506839406015512616),(1071,1139547611231748312),(1073,1080995317913796655),(1075,1044962120432017583),(1076,1040432130981970062),(1077,1134992872366907451),(1078,562985690770702365),(1079,8486340029205837258813),(1080,544997684231585830),(1081,74962293218737005958398120),(1082,1035930179346415643),(1084,1085498366644265136),(1085,481918149437284378),(1087,136351858475181),(1088,292764765259038737),(1089,1089973926376145066),(1090,76171219038350535755694252),(1091,1053964372689502346),(1092,102816619380883),(1093,118211661627592),(1094,102816753819802),(1095,98967926169768),(1096,7121280982050149761170),(1097,1918659564040838266886),(1098,32340684347767820887670790),(1099,481917598876090382),(1100,828762947891413043),(1101,71939720181062681064751242),(1102,9298167940976341516444),(1103,136352327213111),(1105,85222285721734),(1106,563016481593065532),(1107,463924642386993199),(1108,563013732344274973),(1109,1071985919098314891),(1110,121503618965536),(1111,544997684231733304),(1112,16175194158),(1113,1139540455680909344),(1114,16980344949),(1115,1139544862318485724),(1116,1035925232752582790),(1117,1139532765609935048),(1118,999917328333758611),(1121,9334597490184164933664),(1122,999920077649698963),(1123,517946946456313882),(1124,1103514963975757970),(1126,1103514961828012178),(1128,16980344941),(1129,1085497268072218825),(1131,186372858675272),(1132,130304007086160),(1133,4612194984015730008111),(1134,563012083009683516),(1135,9298276039463032750258),(1136,8486502191235264069775),(1137,8486502191235264069766),(1138,133605092835482),(1139,563012083009585200),(1141,599232499111764944048062873734),(1142,123709890961623),(1143,7084252354570109820987),(1144,999917328870465671),(1145,76473708765688922161709228),(1146,74962293218737005958660296),(1147,134704738697416),(1148,134704738697353),(1149,123709622509772),(1150,136904298930380),(1152,136352328261805),(1153,9298280542513307254996),(1154,15101305032),(1155,8634112159971199967296),(1157,9187577558973267247304),(1158,1121515066820534441),(1159,1139534415682732192),(1161,8486326530506415587462),(1162,16040878255),(1163,17833685210871661313736710),(1165,1116998822675251360),(1166,132506252378321),(1167,601675432936124829964601581606),(1168,1094477526070509718),(1169,1013431976446238880),(1170,9150598492536249622688),(1171,76473561182725834091962540),(1172,75264634746043277766869014),(1173,1013426478418329745),(1174,8818557098109831831712),(1177,16175194339),(1178,1013431976714641568),(1179,17531416866987303042629638),(1180,1139547611231625431),(1181,126447528566823),(1182,14564253847),(1184,842274846687944858),(1185,1094496769738989718),(1186,133605831188693),(1187,1094498969164882074),(1188,8781442908837834277003),(1189,16980541665),(1190,105560699953194),(1191,999917328870744214),(1193,122059885224090),(1194,1094498968359362743),(1195,1094496770007425226),(1196,8302034753246612430993),(1197,563016481593032760),(1198,1053964373361049804),(1199,562985691307573277),(1200,14161502355),(1201,8855450587357031080093),(1202,34760565358550211042435099),(1203,563012083009732682),(1204,9187564047074940551344),(1205,134702725243050),(1206,2147696657),(1207,32437740740630),(1208,10470162465),(1209,1139541563380875469),(1210,62129655578721),(1211,1085494517279621265),(1212,66526963638304),(1213,71939757254709658328088714),(1214,563003285641101341),(1215,869296445190471852),(1216,869291496448458889),(1217,48384350666807),(1218,999917878962176135),(1219,62870636635062723996123271),(1220,8486502191785355919560),(1221,75264635363109005894017224),(1222,1121520017039089872),(1224,133603213394067),(1225,47832447057946),(1226,1067476821644869837),(1227,544997684231815238),(1229,1094498966614499475),(1230,9187550532427432263849),(1231,8781690634856899731625),(1232,8781695141208057888968),(1233,1121529363223486666),(1234,623997044361407791257462669479),(1235,9187451427390327849020),(1236,1486246156517867590),(1237,9298276039463033012434),(1238,297140974715045566830726447156),(1239,108807751488354105707528262),(1240,1058467972317143179),(1241,9187451427388851503174),(1242,47832514355250),(1243,74962293209729256948105416),(1244,139104530301141),(1245,1085473625149415592),(1246,132503232192657),(1248,1139544861982859464),(1249,508963389251969098),(1250,8228076619823022727334),(1251,1121528814205984976),(1252,102816686727346),(1253,1121530462130938039),(1254,1085473625417875628),(1255,34456525915544701768908806),(1256,1094496769671291015),(1257,16175128798),(1258,1842020078497939466),(1259,1842040971433844776),(1260,3210111812980367835146),(1261,1040449725651321031),(1262,4206317070394803175430),(1263,8892344075504718160017),(1264,1013431975707648145),(1265,97311141593120),(1266,72846562344924359153877024),(1267,186368428949510),(1268,264944558653512676857186967592),(1269,72846562326909960644427808),(1271,122060555313179),(1272,133603213631642),(1273,999920077649879245),(1274,1121529912979284173),(1275,8523395679382683443335),(1276,12953321521),(1277,12953321529),(1279,106115154313361),(1280,139102986608851),(1281,76171182144862937690120394),(1282,999917878961037335),(1283,33853797224871843798024232),(1284,309517956997911143298609086504),(1285,56630687957006),(1286,563012083009781840),(1287,1139547609688015048),(1288,122059347435547),(1289,1139547610761756872),(1291,73146875099735434166681735),(1292,62128917282904),(1293,139103053611165),(1294,136354476007629),(1295,13429788193594314154028),(1296,563013732679901276),(1297,1085494518957662409),(1298,9187451429043555442842),(1299,132504104468625),(1300,8194969976183617383572034726232103),(1301,9187550532427432255689),(1302,1085498367919333552),(1303,1139544311555875029),(1305,6241755206),(1306,1842016232757452818),(1307,12470512452569527910470),(1308,3154378778),(1309,1378133375638200343),(1310,4612208498113818263597),(1311,132506923581645),(1312,74961665957369359715942550),(1314,8892371099301170544844),(1315,999917878961684551),(1316,58830449516621),(1317,36271648864101102147436584),(1318,4612231017211802509404),(1319,1094492920508293259),(1320,1139531664017686696),(1321,13623754766),(1322,30829305680793252013359110),(1324,1071983720075436198),(1325,12550815901),(1327,98410049232918),(1328,102815746990219),(1329,129205166907531),(1330,8929224051753341321418),(1331,1090000317541171405),(1332,8892344075504718610592),(1333,562985691509030944),(1334,56630755123282),(1336,4612231004565807792185),(1337,37783396483980339681173564),(1338,8228076619823022727303),(1339,68727060889677),(1340,1085491220020125856),(1341,116006262300722),(1343,122060555894859),(1344,73148646162828336496263306),(1345,73148646162831639058219212),(1347,1139531660124684344),(1348,14832697501),(1349,522480784196984851),(1350,62128917282848),(1351,136902151168176),(1352,1139544862318362829),(1353,8929061901822569136274),(1354,1139543762806513837),(1355,15772475614),(1356,63227757641747),(1357,132505379938449),(1358,136903762043084),(1359,8523395679932774801543),(1360,8966176092743431536844),(1361,16175161566),(1362,9298280542513307295960),(1363,9298280542513911234761),(1364,1121523862846480534),(1365,139103993299117),(1366,1094496770006950035),(1367,1139547610493149365),(1368,139104932823221),(1369,139103993299149),(1370,73148830697834615089316020),(1371,133603213631658),(1372,75264524642109965081100456),(1373,3911052058430999183366),(1374,4243228575144386101324),(1375,17531343052985563827470346),(1376,71939609680708135149117511),(1377,842273745968119942),(1379,1121523865061089449),(1380,1053928081825685531),(1381,623997044361407791259610415304),(1382,842273747646120104),(1383,1121498024323154088),(1384,119311374540951),(1385,133605830836371),(1386,1139547611231781064),(1387,8892393620597372199057),(1388,130307027779789),(1389,139104933011692),(1390,1121529911972421813),(1391,1139547061408899245),(1392,73450729886136926427529384),(1393,100065692762251),(1394,76473745663680668939780273),(1395,9335174029561080512725),(1396,112434676557185976996888658),(1398,8892389112049942503569),(1399,1121530462131069129),(1400,1121523865060548665),(1401,1842020078498062350),(1402,999910181373714586),(1403,1139539913442230472),(1404,9335169523761758757043),(1405,8265010640916843823248),(1406,1842034374364004401),(1407,544992186337779753),(1408,47832447057934),(1409,102814740267142),(1410,12550627462),(1411,106115221397649),(1412,136902151168160),(1413,8966117537701804040339),(1414,1121529913046376658),(1415,1121529913046393045),(1416,544988887064903712),(1417,481939041164943371),(1418,139104395952333),(1419,626472622319213125292392915116),(1420,36574175444400737622622240),(1421,1117012018962530509),(1422,436884901942657053),(1423,1139547609419415733),(1424,9335174021314206367904),(1425,132504104632497),(1426,72846562326917117336223944),(1428,626472924403076050965243756749),(1429,1139544862251368625),(1430,1135041812513890484),(1431,76171514204247570341306537),(1432,37783396502006285545832488),(1433,128100688592944),(1434,614085966415816481548637372512),(1435,32038674276311596202786826),(1436,9297978754050212732982),(1437,563000535318700064),(1438,1747432393037717551),(1439,123709890822301),(1440,1819489987075645487),(1441,12550750365),(1442,12550594707),(1443,8781442908838572466311),(1444,129205167055002),(1445,1121529913046163637),(1446,122060556288147),(1447,133603213615274),(1448,8929061902373466005673),(1449,12550750355),(1450,8191300235709597696134),(1451,91812442529806),(1452,130299711848496),(1453,9150670557827942441133),(1454,76170591286032248228020298),(1455,8966135548799832473746),(1456,130304208887976),(1457,563013732276863021),(1458,8486502191231237513350),(1459,133605831139506),(1460,133605831139509),(1461,18438037404183536125165574),(1462,8966135551548611543186),(1463,102816082509963),(1464,4612194960923368357905),(1465,1040432681274695830),(1466,31131758528153741401669642),(1467,8855274904080005603375),(1468,517946396499173414),(1469,8634085101539662078048),(1470,132504104665261),(1471,1049460773398061206),(1472,26391433494545),(1473,8670987649669068832938),(1474,999917324843294791),(1475,75263823598275123668779158),(1478,123151477047328),(1479,599230082293228958457462407307),(1480,1089992620221554834),(1481,8929296117045101379750),(1482,8486511180284925698087),(1483,9187564047074940698790),(1484,562982392705753130),(1485,139102986543277),(1486,563013732679901244),(1487,30829600828698431366184966),(1488,522480785875066930),(1489,62129387085872),(1490,62129386684433),(1491,463901001343385614),(1492,3154378774),(1493,463901001410535438),(1494,62128917250080),(1496,508942496047685664),(1497,4612194960922563051549),(1498,48384350765111),(1499,9596829722),(1500,123158188392481),(1501,1080966175620202523),(1502,1008892084880891931),(1503,1085496717980590253),(1505,62128917135374),(1506,56630687907854),(1507,8855473044873370222606),(1508,562985691509047338),(1509,8781492448984833540251),(1510,1071959527463968938),(1511,563012083009323025),(1513,842272098110234792),(1514,1085464278964977830),(1515,8781690634858845749382),(1516,1139547059328016539),(1517,9335169526511208620205),(1518,102816082665626),(1519,102816753819818),(1520,8892402627797768110256),(1521,15503966383),(1522,616567590146589204267715207318),(1525,73450730043779953600913542),(1526,968374537145409671),(1527,1067476821309317323),(1528,1089998668676251814),(1531,9298276039463033053394),(1532,101716906614955),(1533,8486321992267675230262),(1534,1139544862251368620),(1535,76473561182699992212930731),(1536,76473413397078220452782240),(1537,1121502421899878560),(1539,8191327264458147283090),(1540,6494042137350181625991),(1541,123709286916241),(1542,1071953480082710663),(1543,1085466478122492072),(1544,1080992019110371495),(1545,9187577558973266985127),(1546,1058467972987986059),(1547,1067475718978773158),(1549,544997684567400496),(1551,134705611301043),(1553,9298280542513239957673),(1554,16980476104),(1555,1053966022628491468),(1556,914332989407846546),(1557,139104932954293),(1558,136902151110825),(1559,8892344075504718643412),(1560,100061397057586),(1561,117659958444082),(1562,486447590205251631),(1563,1040432681274704047),(1564,999920077649698973),(1565,9187550532427431927977),(1566,129206240559238),(1567,517972787932479526),(1568,16175055023),(1569,1121523865061171383),(1570,123159664599129),(1571,136354474958935),(1573,4908912643605091443856000754811030),(1574,134704335896755),(1575,131955691233424),(1576,136354475982937),(1577,1103483076057931942),(1578,8597218688323234226386),(1579,106115221545133),(1580,869295895233290408),(1581,8929061902373466046630),(1582,824257699600760999),(1583,1013431976714764369),(1584,15772401839),(1585,1071984816164249742),(1586,76171514199768713148104873),(1587,9187478466036227449016),(1588,1044958273215070297),(1589,1139472834373484592),(1590,33853944816841031007215656),(1591,837769596718465051),(1592,123705796829338),(1593,8302034750498034778272),(1594,1080994218401956011),(1595,1116998822675218605),(1596,1135030261869674529),(1597,102265051635847),(1598,72846562326919316359209105),(1599,122056126210131),(1601,517972787999858726),(1602,106115154485424),(1603,810745250980831265),(1604,9187568552321285021865),(1606,57181517570086),(1607,1071953480081793039),(1608,74962293209700666021634215),(1609,101167351849095),(1610,74961702850856957110714528),(1611,1823999081979174918),(1612,14462490573459618586630),(1614,1008885488952279121),(1615,139104530211029),(1616,4612231017210392829981),(1618,123709823729818),(1619,133605831139445),(1620,1121528811319910573),(1621,9335174016363987919017),(1622,1053945129088696492),(1623,1053945129424298158),(1624,16980476129),(1626,15973753047),(1627,76171477315281164759933111),(1628,139104395952301),(1630,623996742166819330510323900585),(1631,134698295296056),(1633,73450729886136926427553966),(1635,1135041812513841332),(1636,9298249016208954138736),(1638,18438258805648117498970122),(1639,9150404784419448447030),(1640,106115221545129),(1641,136902151102633),(1642,544999334170386488),(1643,129205167063215),(1644,134156727894231),(1645,1099011915513651410),(1646,999920077112828061),(1647,1085463728873414798),(1648,53331280142350),(1649,896317493198766215),(1650,1094477526137757831),(1651,6899911046515666509959),(1652,34155253799430815851380785),(1653,623996742129952889802278699058),(1655,1139547609755197624),(1656,136903225057464),(1657,8781474434036232470663),(1658,6899906541816393212043),(1659,1058470170803429546),(1660,76473708765688922161709233),(1661,122059884806219),(1662,968375087236792467),(1664,1949911),(1665,9298280542513306992820),(1667,517946396499173398),(1668,133605092581515),(1669,128651249983597),(1670,16040878126),(1671,76171477301731878473834528),(1672,12214525975),(1673,1053939631262097546),(1674,1139547611231748280),(1675,1085495069049110694),(1676,133605092442262),(1677,133605092892873),(1678,4966629423),(1679,56630687907887),(1680,47832514355238),(1681,151044402599570505968350543878),(1682,106114684551225),(1683,1139544311555645621),(1684,1085497266528452713),(1685,265742617134940179),(1686,1819518574713471015),(1687,1121502422369714342),(1688,3221610534),(1689,544971292731113504),(1690,869297544769233071),(1691,106114617442449),(1692,123708011569297),(1693,71937986182620551457398954),(1694,106115154485408),(1695,8191327264458147258515),(1696,25840670949393),(1697,1824026575072108616),(1699,98967926202513),(1700,1837537373954220104),(1701,297140974715081595626671513649),(1702,1071985919098437771),(1703,222109000056931),(1704,36271648864101102483046444),(1706,12080971821),(1707,10847144907794660253719),(1708,1842038771873669164),(1710,85771571126304),(1712,133604824416456),(1713,468430992672481327),(1715,30829527068746484547903494),(1716,309521583996843517607345029160),(1717,213858971246598),(1718,1121530463808970936),(1719,10133700622),(1720,563012083009732650),(1721,53330676514872),(1722,8302034751044568981649),(1723,62129386823697),(1724,53332488224785),(1725,91819354808370),(1726,123708011643037),(1727,1121529912375124149),(1728,563003285104230429),(1729,213858702778378),(1730,32989308665885),(1731,68723436568605),(1732,162181455118376),(1733,134704335314994),(1734,123709823795354),(1735,9187564039927511089312),(1736,9335174027911947329752),(1737,108807751488354105707266086),(1738,136904298963161),(1739,4611951761045328355370),(1740,2029367053930761338907),(1741,136189122091238943172161781766),(1742,16624648692778191305195530),(1743,2176950012070290743302),(1744,136902151151776),(1745,1121502421631434912),(1746,481918149437308975),(1747,101714959458354),(1749,9187491980683266064544),(1750,2515315931222764106895402796941352),(1751,9335174031210683621558),(1752,222654258888719),(1753,265738769448411174),(1754,1139543212648169648),(1755,1918673077040220094479),(1756,224854087524367),(1757,309514329703889416103032922159),(1758,3173083196499941277706),(1759,282268465021333457680875208744),(1760,123314344774359895815847946),(1761,623997044361407791257462661287),(1762,139104060121269),(1763,1139543212849725616),(1764,10133823520),(1765,626472924366146514227314466984),(1768,15053101672080754696236),(1769,517972787932512298),(1770,123314861323729655803740198),(1771,297139463151911136130586968102),(1772,33853944816850376856051752),(1773,4612194960923368480800),(1774,2398310943704054120463),(1776,9187491980684071370912),(1777,101167352037399),(1778,73450914547254990105927880),(1779,3221610538),(1780,139103321694325),(1781,42041886293353041827052630464945422550),(1782,869293695404605585),(1783,1040432681274703918),(1784,9150404801458388541468),(1785,16175054894),(1786,14314966166514163875880),(1787,261224173362364431),(1788,53332153016342),(1789,11677204502),(1790,131951059804241),(1791,869297544769151130),(1792,400868200960679950),(1793,15772401766),(1794,9298262516566905512115),(1795,2147663889),(1796,53332219789329),(1797,9187577550176570228920),(1798,136351656190009),(1799,1116971880478531599),(1801,9150404794861318774800),(1802,10402258976),(1803,9298239962829606625341),(1804,200662080110598),(1805,25390246441301327309316143),(1806,6789226060323517489166),(1807,136904768684089),(1809,32038674240282247750041606),(1810,8929264565456276480169),(1811,55313890563351764820819982),(1812,1121528813870317752),(1813,14905478146905801613352),(1814,616566985831122729758635704488),(1816,37782510950181813489213480),(1817,1139547609419653304),(1819,139104396075101),(1820,4464621008333423632416),(1821,599230989282822655898690420896),(1822,770172164820566063),(1823,133603213615258),(1824,1823981489793130502),(1825,16980476061),(1826,1121529913448792245),(1827,284752506234715910802440798214),(1828,864776896872185889),(1829,9335174030110903369933),(1830,4243233079294842822703),(1831,10469466139),(1832,32437740740622),(1834,85771571437601),(1835,1139544862251368629),(1836,76171477274726775800135727),(1837,8855491099955487432747),(1838,76171182126798501602263056),(1841,32437740740625),(1842,53330273607702),(1843,563012082338103325),(1844,123155772473377),(1845,837755302261776400),(1847,132504104591520),(1848,12885696545),(1849,106114483200145),(1852,102256729104401),(1854,10469777441),(1857,1080990361923018823),(1858,1080943081916399648),(1860,1085473625417687185),(1861,136354407915609),(1862,85770296369245),(1863,7121253952754528559137),(1865,7121285486749557317782),(1866,9298239962829606887517),(1867,10402136078),(1868,1117015309644595232),(1871,1121502421430018193),(1874,1117015309644693536),(1875,16106922065),(1876,131947905646624),(1877,9664471073),(1878,131947905646680),(1879,626472924476808986263375249577),(1881,15053106180628721270856),(1882,69521425950599285541626006),(1883,76170591614821958389547040),(1885,563012083009314833),(1886,10402136086),(1891,9298212957725321977899),(1900,8486371569801828384942),(1902,8855504605810728960144),(1907,12953518129),(1909,5111783787408652625982233968566452),(1911,4612231017211802509372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546432,get4 s2546432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72240ac1bd1a99 0x1f0236ec6dd101e 0x13b427483dd07be 0x203e060811c8f83) (w 0x1e9c39d840d0f71 0x3045d6845b08c6 0x1ee60058793023a 0x118c39d880f0fad)) (q (w 0x1ee439f87c108b6 0x724331808901f2 0x72636e80df0016 0x1e9c22b87650d29) (w 0x118c39d80d31616 0x1cfc0068bad08b6 0x2eb236ec1c91586 0x3405a80ad0f4e))) (q (q (w 0x39220e4c1c90dba 0x131424d46dd8262 0x1ee609887928ecb 0x7243e0c0891ce1) (w 0x4c72041c98e86 0x7243a347d7828a 0x20a6262875c8393 0x337a426c26f15a5)) (q (w 0x18dc006486180fe 0xb1c2a085de8c6f 0x18444ad84230c8e 0x219655181c88bbf) (w 0x80243bcadf0381 0x21f62e1823102ca 0x36ea2d4c5a916b5 0x29ac21188a508d2)))) (q (q (q (w 0x2e3a2efc3090bbe 0xbf2450c0570016 0x228417e48bf80ae 0x1a143a448a19586) (w 0x92430d85fe9183 0xfe43a2873f05f6 0x18dc45f8aa30942 0x72462081c91142)) (q (w 0x1cfc2ef87448c6f 0x1ccc39c87370e92 0x36ea2efc0890c6e 0x1e0c3de8a6b0846) (w 0xcc461e84a09143 0x22fe22d84630e76 0x29ac38f806d19c1 0x15c66f82050416))) (q (q (w 0x232e2e1838d00a2 0x177e0e48c410bbd 0x1cfc3a2802f0e81 0x233e1478676805f) (w 0x21dc27484a3005d 0x18dc0e485df0a2a 0x23ac3ed873e805f 0xcc622d8331001a)) (q (w 0x126c3d384c50f99 0x118c198873a8f4f 0x31042ef8637005e 0x14a4006402f8392) (w 0xd4c450878e8663 0x13b4221836d0e76 0x1ccc39d846309d2 0x9dc465878e8a53))))) (q (q (q (q (w 0x1cec221800d0e76 0x14a404481c90662 0x1034198873b08c6 0x126c24e83f90826) (w 0x26aa198c02f0112 0x22fc3e68513097e 0x118c39d840d08a6 0xbc4f884e908b6)) (q (w 0x19da198c3310946 0x126c15985298d92 0x11140608a870572 0x126c1fc840d0e76) (w 0x126c206873b08c6 0x1e9a2efc02f0662 0x13a4231873b081a 0xcc44f885df0946))) (q (q (w 0x12b43a7402f805e 0x25f43ab43318f36 0x21ac17881a51d8e 0x137475b84e90662) (w 0x1ccc43081528bbf 0x37c02980f30bbe 0x177e582802e82a7 0x23aa31bc5c31225)) (q (w 0x1e9e62080df101e 0x1e9c05980ad1225 0x72462085df005e 0x2cc05a860c8bbf) (w 0x1e9e581802e816b 0x54e23181530019 0x111406085290c6d 0x3402a849707f2)))) (q (q (q (w 0x54c23184e90946 0x54e04481c9005e 0x1a02294c4a3092d 0x54e3d3873b02a6) (w 0x1cdc3988b1d0e71 0xdf468d85f10416 0x125c1af88410ce2 0x2554006805501e6)) (q (w 0x2240a9840d19b2 0x177c28980b50392 0xbe3e08865005e 0x346202ac3ff1c8d) (w 0x4ec081415381a6 0xd7e65b8ce48207 0x177e1a285ab1381 0x262a31bc1b90601))) (q (q (w 0x3e45c747a78c4e 0xe5c24b47c18016 0x1f6e10287328f9b 0x21861a483b314c9) (w 0x2d92432c38107e5 0x3e424e48a181a6 0x103c46248bf872e 0x1f363e6895c918b)) (q (w 0x232e47d83b70cf1 0x1a1246ac99f1c49 0x6ec39948e987f2 0x4ce099871691d7) (w 0x23fe1a4840912b9 0x192099c1330e61 0x246048809703ba 0x20da484c31b11b9)))))) (q (q (q (q (q (w 0x35dc3bb483793b6 0x62c63249118e3a 0x244e55c854f1a2e 0x1142435c86b0e6d) (w 0xebc1ce491986f2 0x24c648288fe925f 0x24fe0d1819d122d 0x1db24a8c89f0ed9)) (q (w 0x262e03e87931756 0x263e012802108ad 0x1cba4ccc2190e85 0x3aac39e499f80da) (w 0x270603e8baa937f 0x13aa4edce710e79 0x136455149ed9bfa 0x13a45388d7293fb))) (q (q (w 0x28c6098873c942b 0x26fa4d3c2b9134d 0xeec4db4a43944e 0x49452143bb876a) (w 0x290e4288732936f 0x1c5a52bc55b158d 0xfac2814a5d825a 0x29c626c8a9694df)) (q (w 0x29f616181550549 0x181a377c0af0ddd 0x1cca542c6570a4a 0x4ec2664ac380fa) (w 0xb6c4868c02958b 0x2b4e2e38732921b 0x1cc2575cbed0e65 0x2dec3d64b038252)))) (q (q (q (w 0x2c9e1168c02960b 0x1cca5b2ccd30299 0x3ab439e4b7b96e6 0x2e2e2e18c7c9713) (w 0x1b743c881290ea5 0x2e3e11b82068dbb 0x2ebe2d285bf1459 0xca25e0c2c50d15)) (q (w 0x2bc06b4bd18432 0x1f40914be78c16 0x2fce11d85f097d3 0x1cf2537c13d14dd) (w 0x4dc69b4bf59d52 0x30662388832980b 0xcba3fcc7f90f2d 0x16cc5f94c1d9c1a))) (q (q (w 0x300e11f8c0297e7 0xcaa581cb030e71 0x86c2ec4c219c1a 0x1f45d34c3d87b6) (w 0x1c940ac871c9893 0x1e4c5d3876c98cb 0x9a45e94c7d80fa 0x320669f8c0697a7)) (q (w 0x2f4e17e8bd305f5 0x11525a3c171168d 0x354490445587f2 0x170c65a492182e6) (w 0x326e0978d789917 0x14da651c4d917c5 0x5c62e4836102e2 0x1eca61dc5c91875))))) (q (q (q (q (w 0xe146f34cb3960a 0x2e2622d8b88996b 0x3072488c53b1221 0xb0448f4cb78432) (w 0x10ac2188988923f 0x1edc0ac87768857 0x1edc62487769977 0x33161058e3c9983)) (q (w 0x1cca665c0c30d21 0x2a343e44cd397c6 0x33b609887b099bf 0x33fe5fe8b2b18ed) (w 0x2b92682c96d0e39 0x24046724d178322 0x27c40298ab69203 0x860108cf29a7f))) (q (q (w 0x1cca594cb2911f9 0xac6714cf3846a 0x1e7c4da87728057 0x13de27b865a8f3f) (w 0x34bc6738b4501b1 0x32a46448acd0566 0xb644414ca985aa 0x1ba419a4ce3866a)) (q (w 0x35360a588829a8b 0x338e67181b11a89 0x4826a2c06d1059 0x28141e44d5380d6) (w 0x356e14882dc940b 0x18bc16e819117c1 0x392a6afc29109e2 0x82c6f743e387c6)))) (q (q (q (w 0xcb45d8832b0572 0xb44629865a9acb 0x2f5c0d9851698a7 0x17241148b470402) (w 0x13ac1d685d897af 0x2dfc2b04d7787ba 0x228626d88a09af3 0x1b2e20d80a50d95)) (q (w 0x2daa6d4c17f03d9 0x274022801902fe 0x48408f81f103de 0x17044b44b6b8506) (w 0x36ee4e381df12d3 0x2dae1978b6b0659 0x51415d83030651 0x55c0ce81a30d1e))) (q (q (w 0x37360f881ef02a2 0x162a273c46309cd 0x2c4a44dcf876e 0x377e37684b09293) (w 0x379e07b80b1110d 0xad4159816d10b1 0x14de0b785369bdf 0x197a708c9390d49)) (q (w 0x156c56386571abe 0x13bc27a8b289abf 0xf12277c67f1abe 0x14243e144f5879a) (w 0x357e70c85a29653 0x1e1a70ccbdf1105 0x15c3e04e2184ae 0x210433b4e25838a))))))) (q (q (q (q (q (q (w 0x254670689509c5f 0x2c5271ac4b91505 0x186c39f4e3d8996 0x390660585008c37) (w 0x391e267813909fd 0x17a2724cc550cad 0x294c24b4e4b923a 0x36466c885f09ca7)) (q (w 0x145a0e1ce250385 0x217c2e0899d0d2e 0xf341e346978ab6 0x1e043838752933b) (w 0x16946124e258f22 0x39543ff8790984b 0x26841bc852e8fff 0x395611085d88a5f))) (q (q (w 0x397e33f8849040d 0x33424ffc13d13fd 0x2fa43994cd185a6 0x2dee0608b7a9cc3) (w 0x2b4615a8ad10cbd 0x2f32736c5250cad 0x391273ac1b1044e 0x356c32f4e4585b2)) (q (w 0xb6419a4d5b8cae 0x39ee3078bfc9cef 0x13aa73fc0b704e9 0x2b6c70c4e8187c2) (w 0x1a32743c1d703be 0xa84152827f013e 0xcbc10f821d0656 0x1a3613f868c9d23)))) (q (q (q (w 0xf861f08c6b1d01 0x256447f89350695 0x18c45fe4c6b827a 0x25ac33a4e818296) (w 0x3a766e286349d37 0x20cc263855117c1 0x281e0c28a0697c3 0x38a2750c2991b25)) (q (w 0x1c52596cd6d165a 0x37145ef888d0b4a 0x3a8e43f8b7c8e2b 0x47c09080c901c5) (w 0xbec246860c9d5b 0x52c2df8cac9d63 0x398c3a54eb784d2 0x49409e813b0e3a))) (q (q (w 0x4c0d088929cc7 0x47408f82f10082 0x117423086d49d73 0x306660c86789d7f) (w 0x3b063bc88af0ee5 0x3b0e1ea83d10da9 0x3b1619c8bf9066d 0x19ba764c353088d)) (q (w 0x18443344ecb8612 0x126c36482fa8cd3 0x126a766c4b90cee 0x26ba614c4971852) (w 0x4a438349af8a12 0x13602681fe8e0f 0x1424764845b1365 0x4a43ca49b386a6))))) (q (q (q (q (w 0xb043be4ecf8eae 0x39c43c84ed18f16 0x3b561d6859e9da7 0x7b2179c25705e5) (w 0xb3c69a4ed78432 0x89c0d88d3a9db7 0x158269dc67f18ae 0x10642014edf870e)) (q (w 0x187a770c4470892 0xc24765866b084a 0xc146cf811e8c3f 0xcb406482bb057e) (w 0x1a2a771c121065e 0x46c6c182ef0606 0xa8c6b58df49dcb 0x37d648b8ee5023a))) (q (q (w 0xafc772c07300f2 0xcb41978ee3060a 0x26402480649dc7 0x1cc6c14049812e) (w 0x3dc4b08886812f 0x26f46da40998016 0x36d64b183f092c3 0x3ba619b828d1d89)) (q (w 0x1282508c38d1421 0x18e244ec49d113a 0x340c2b08347070e 0x2f522b0c26304da) (w 0x18e6131887d181e 0x2d625eacc891c59 0x11ec419867907b6 0x11e44df8e0696b3)))) (q (q (q (w 0x340c3a1843316b2 0x8c438b865f0cb2 0x82c447822f0326 0x98c1368a750042) (w 0x216406a8c930182 0x158a010c2ab0cfe 0x163419d422f8182 0x29d609289bf13b6)) (q (w 0x135c39982ab1b92 0x211c3d440218042 0x2d667028e0a908f 0x331c20a84290cb5) (w 0x37c53a880e981f 0x9ac1318c0f0936 0x216406a8b5904da 0x2a025acc0210556))) (q (q (w 0x38165518c899d7a 0x127446485750ce5 0x160c25046738936 0x19cc677841505fa) (w 0x33be247858a8ce7 0x19da716ce0b0ce2 0xbd471686791bd6 0x218433c46738ce6)) (q (w 0x14cc2aa8841141e 0x381433988630a2e 0x9b43408a7516b2 0xaac15680c104d6) (w 0x2164010802901aa 0x13a463f84448ce7 0x9b453a8c8890c3 0x8406a80c104d6)))))) (q (q (q (q (q (w 0xab433987330fde 0x19ce15588591926 0x1ebc3ce89b30f55 0x77c2ba85b88f5f) (w 0x15d633c84970766 0x37fa4d9c2ab0669 0x304597814d1d7a 0x494155826d04c6)) (q (w 0x15d25acc9b31612 0x2d644a584b91192 0x32a4010826b0d02 0x216406a826d0ce6) (w 0x4e46f045759366 0x472464cb3f13c2 0x37c443494b9606 0x133458149b3823a))) (q (q (w 0xf344d98b59824a 0x7124d9cd0b0baa 0x1d220ecc09303b2 0x8406087431366) (w 0x216406a8c0f0aea 0x9b4681853904d6 0x26ce13182ab0ce6 0x5344198b9b141d)) (q (w 0x303e5f885570aaa 0x1fd25cdc4cb1735 0x4940cc811d03ee 0xedc4ca8b210c9e) (w 0x2e6c2658bfd0cf2 0x38d21dbcb9b029a 0x172c1db88fd15ce 0x9b44d98681181e)))) (q (q (q (w 0x35415680c104c6 0x19cc0108029003e 0x13f200fc8590556 0x2b9c1a58cf10972) (w 0x2c0c6fd402991fa 0xa42658ab2876f 0x132e2b185008053 0x2c0a2b1c3af1b9d)) (q (w 0x158c2658ba9167e 0x158e03e8b6a8997 0x66c65a88c9076d 0x15842ae87330996) (w 0x1fbc54b80291a06 0x842ba801f055a 0x9b406088591926 0x132e13182ab0ce6))) (q (q (w 0xd2c47e8963076d 0x340c2b0855d0996 0xab43f78a970052 0xaac13680c11926) (w 0x19cc010801f04c6 0x2ea200fc8590aea 0x170c2f0873316b2 0x98c1368d030d02)) (q (w 0x7c2ba82ab0182 0x2c52014c6730042 0x11e447e83b79066 0x19cc00f802910b6) (w 0x252a00fc2ab0042 0x1bc406f80f109e2 0x13bc5904021828e 0x13c40928bb9123a))))) (q (q (q (q (w 0x1cac5d087248053 0xa4090806b0e4e 0xf9c2f840298486 0xe2447c803b0b62) (w 0xa4399403b8332 0x10cc307803b0462 0x5342ad8a570cb2 0x98c13682490042)) (q (w 0x7c00382ad0182 0x6e431c40218556 0xee2e08b968053 0xab413685170042) (w 0xe6440e8e288043 0x13ec2d2858b0a2a 0x7c1368021037e 0x2a7406c40218556))) (q (q (w 0x3045818ba88333 0x6d45308bd50e66 0x2cb4681855b029a 0xa413682630042) (w 0x86156801f0556 0x7c00380f9104d 0xef463a40298e66 0x3c433c810f05fa)) (q (w 0x7c5818a63099e 0xaac09283370042 0x66443285048487 0x2cfc087805f00b2) (w 0x17e581800701e2 0x17a078c1250aba 0x340c07885610aaa 0x98c135826d0486)))) (q (q (q (w 0x49419b8021003e 0x7e1558a750556 0x7e00f8dc90051 0x863cb8e170659) (w 0x1eb2014c4771c65 0x23a02fcdfd193a 0x1cca02dc00700b6 0x1f3a047c20b1a62)) (q (w 0x1ac6b740f19a76 0x16340c58723056a 0x3c41318011029a 0x43e19b8125066a) (w 0x43e0878d350e65 0x43a0ccc1bb0b11 0x3c6078826312fe 0x32087cedb18b9))) (q (q (w 0x3c44e44243968a 0xb3c69d814c81e3 0x3c607887cf05a6 0x494428823313d9) (w 0x128c69e8dc5190a 0x19fc680426b8cf2 0x316415c8cbe8713 0x19d4135838918a2)) (q (w 0xb4c4e2426b99a2 0x534169c22d02ca 0x8cc09289ec8713 0x128c4288d3d190a) (w 0xe6616782b1119e 0x2a414a867100c5 0x9941598141015a 0x37f42ec4063801a)))))))) (q (q (q (q (q (q (q (w 0x214464282330416 0x1644668814d059e 0x4440a040a984d6 0x145467b88ab0096) (w 0x19fc33b862d0526 0xa5408581408097 0x27b2025c04b0ce2 0x49402588cf0946)) (q (w 0xa3c3d282b28097 0x2a4394804b1cae 0x5b40b781f500c6 0x49442882330732) (w 0x53469e82cf190a 0x3a62025c26b19a2 0x20f42d981251d4e 0x12e3a3826b0096))) (q (q (w 0x5bc15481b30d11 0x52c33f8e5f040a 0x49441e4063844e 0xe72085cea50153) (w 0x2b4405849f0692 0x104c13782b70c16 0x219c29c864c83eb 0x5bc4e282b9004a)) (q (w 0x136c0fa8bd6804b 0x128c012800d0106 0x8040d989c5009e 0x5bc72f82270cfe) (w 0x127a012ce8b0296 0x1441c585af1ac2 0xfd401c89491026 0x192a01cc67f0106)))) (q (q (q (w 0x183c19a81f58572 0x3413784130c16 0x3a2c23e803900fe 0x16a42af85150946) (w 0x8040b6836905a6 0x89c33f85130366 0x1d1c085802509b6 0x21cc74240398096)) (q (w 0x17421784148367 0xce4154814111be 0x2524028849f066a 0x52c33f800b009e) (w 0x12c26d84a3044e 0x5b460b81b2809f 0xb4c33f804f0106 0xe474580a9044e))) (q (q (w 0x12c3a3810b004a 0x13e1138a8e8073 0x397c10281db1921 0x52c33f80391bfa) (w 0x2a474584ed044e 0x3a340864039809e 0x42c05480391ce6 0xe602780f10096)) (q (w 0x18c0ed8c91109d 0xe40338e5f040a 0x9462b82b91d16 0x13c02587470216) (w 0x1cf4113814b0cfe 0xe609287a4804b 0x13b43a18b3318d1 0xb3c39e84db1bfa))))) (q (q (q (q (w 0x49411a82330416 0xb3c19b82cf066a 0x12c01283888097 0x62c68b8c5a804b) (w 0x13e01287ce8097 0x132409c8c0b0999 0x140423b892a80a3 0x1464f0805109fe)) (q (w 0x259a02ec3751aa1 0x8cc19d4063871a 0x247423d4083827a 0x38a44b4843310f2) (w 0x1d6a054c5c11ada 0x7b2085c14d02ca 0x1f4c0f841b3834a 0x8e454742018f5a))) (q (q (w 0x39146088d2e8473 0x1cc2132c2671afe 0x9be39b826b9ca2 0xa4e08e87fb05dd) (w 0x3c46578a970ea1 0xb3e6428263059e 0x3b646618b2f0ac1 0xac2169c2d5151e)) (q (w 0x315c749801f021e 0x7c15a410f85aa 0xe2616a8d2f06d3 0x2d448a852b0a8d) (w 0x245a282b713e2 0xcc049438b84da 0xd2c43c8c2e8067 0x12e447d8c2e8733)))) (q (q (q (w 0x31d46a685b8877b 0xd8432a82b487cf 0x1a042e58a9f02e6 0x1b24180436181aa) (w 0x363465280570cee 0x3afa180c0f90972 0x170c2f743f5946a 0xd1c3178e2e882b)) (q (w 0x11de23184e8885f 0x10521b4c3690561 0xb5c1b444158ab6 0x232c71d416982d2) (w 0x11ee27f890f0866 0x1cea23ec405184d 0x1554420449f888a 0x13be10c8e5a8997))) (q (q (w 0x4cc3a781270e41 0x14ae2e388148267 0x181a2a3c4db12ad 0x170c75b455b8c4a) (w 0x157e26d88c48abb 0x2c522a9c5c10aa5 0x2445045618982 0x16262e48b468aeb)) (q (w 0x379a121cd3f0485 0x135c766458b8016 0x16e0a3805a8b1b 0x10aa2d4c3470f4d) (w 0xd141dd442b868e 0x16be26c8c728777 0x1c522f0c5c117c1 0xd1c6da46398296)))))) (q (q (q (q (q (w 0xef626c83bc8c9f 0x394a32ac4d91bc9 0x171c10246719082 0x18f401742058376) (w 0x19ce1688dca805f 0x193a344c5c11225 0x135c71a43498692 0x1bc626b8c6a8c9f)) (q (w 0x182a38ac4d717c5 0x1cae17d8677091a 0x18da3a8c4630c95 0x1f34006463781f2) (w 0x1fd643f884a8f4f 0x3292405c30f16c5 0x204e25c8c1917de 0xef240ac13b09fd))) (q (q (w 0xe3427a43bd880a 0x2076027808889eb 0x1a6e34d86b90449 0x22640e84d70111) (w 0xac235cc13b0e61 0xb54025481d96ae 0x1cca025c1490112 0x34543e3482782ca)) (q (w 0x1f1e04482d50aae 0x34f40a6804b8096 0x2a3c044484b8676 0x216e0ff85ca909f) (w 0x212a433cb090111 0x3aba425c08905aa 0x15cc56a48739c22 0x1a041c385cb10e6)))) (q (q (q (w 0xb5462d86a51a2a 0x2b6a3e3c7c70112 0x8e462d83351dba 0xb540a5814718ae) (w 0x53211cc0890712 0x2241c482390f8e 0x24f42e48b928f8f 0x52458f867304ce)) (q (w 0x22416a82b51a5e 0x21e6764873e90e7 0xa4a135c07d04d5 0x228639780e50622) (w 0x1b409d812504dd 0x228438f426f90ce 0x22416a826f0e32 0x219c09d813d024a))) (q (q (w 0x1ccc03e8b5684df 0x9bc1b488a182de 0x213c105808905aa 0x22408782d29157) (w 0x5da087c8ab04de 0x12c339814d18ae 0x5de04482d515ca 0x18c40a681df1961)) (q (w 0x5dc1b48c130316 0x22408782d5109e 0x1a04293865e84df 0x3b7433c84f309f2) (w 0x2c240c5816f027a 0x43c04482d506d2 0x53c04744f384de 0x8e44ff8246811f))))) (q (q (q (q (w 0x43c279804b011e 0x21cc27b8a96811f 0x5bc425814d0c62 0x13cc025808f18ae) (w 0x9bc087808905aa 0x532047c089151e 0x5bc0128c6110e6 0x23c04482d518ae)) (q (w 0x12e42781770096 0x18c455785551c5d 0x43e42781770112 0x1f1c3d5814f0365) (w 0x1e04087804f152e 0x5dc02587330022 0x12e427820b011e 0xb3c44780f905f9))) (q (q (w 0x23c078868103f2 0x213c16a83690316 0x5cc006804b0112 0x7e4167888f16a6) (w 0x62c04780f10d02 0x213c04482d506d2 0x33bc2e5410f8096 0x2adc0ef8679021e)) (q (w 0xb3c447814d05fa 0x3c40c5868103f2 0xb54427804b06d2 0x1f3a025c08f0112) (w 0x3b7c32c40f1811e 0x3bac076828f18a6 0x945f1804b05aa 0xe2469780f1011e)))) (q (q (q (w 0x212454740ed8112 0x945f180ed04ca 0x3b604480f1011e 0x3404482d51335) (w 0x2f8c28980ed02da 0x43e078808f004a 0x1d044738e070e5d 0x1ebc3d441779bfa)) (q (w 0x3467e874302ee 0x304092820b0466 0x370c1598b09066a 0x2f8c16a804b021e) (w 0x5b4044808f004a 0x9463080f101da 0x2e0a012c0f1011e 0x20746848a9d183e))) (q (q (w 0x1964621839b0a8e 0x1ccc3e98ba50a72 0x9404482d518c2 0x23c391806d0f5a) (w 0x3046bc8aa881e3 0xb5477581490242 0xec2087c04b0112 0x20b43ce896d01be)) (q (w 0x5de04787ad00da 0x254c15688490099 0x10346848b6711c6 0x1d8c0bb8c43153a) (w 0x3c428987ab1d76 0x20b43ce810f04ca 0x1ecc39187a900da 0x12c04780890f5a))))))) (q (q (q (q (q (q (w 0x2bea026c025000e 0x1f34424834b0986 0x9942068b0f18ce 0x94047808905aa) (w 0x44399810f0a26 0x2692078c06d009a 0xacc15a828f1086 0x315c22d80d91396)) (q (w 0x22416a80f109da 0x37f4012800b000e 0x12c02680110e66 0x134008873318c2) (w 0x13b429c82f681b3 0x37f43938089141a 0x12c3978729009a 0x134008873318c2))) (q (q (w 0x136047804f01b2 0x1ccc008807d0401 0x1341b4814f011e 0x502027c08905aa) (w 0x315c0b2814d19ea 0x2c24012804f0372 0xb540268369011e 0x12c169404d8112)) (q (w 0x8cc427404b8112 0x12e026804b009f 0x1d4a027c04f0099 0x2c24060813712de) (w 0x1e0404482d5056a 0x36445c8a8e81b3 0x12c02787330022 0x1c0478089009a)))) (q (q (q (w 0x4945844011804a 0x2282008c0890022 0x44076884f0416 0x9609e833c8023) (w 0x219c11a822f0e65 0x1ccc03e8e1d0022 0x22416a820b046a 0x460448a8f0022)) (q (w 0x1ce2025c2170e2d 0x189c542404d8022 0x22600c8b9e809f 0x1cf2047ce7d0e79) (w 0x5a40a640d9885a 0x1044138860c81db 0x43e13e89ce81e3 0x2cd20b4c2a7054a))) (q (q (w 0x5de3d687b10fb2 0x1daa0d9cced0f31 0xb043e441f99da2 0xcd2100c7770f2e) (w 0x1f22117c67911b2 0xf342764239975a 0x99651c8732848f 0x2062137c2bb15f9)) (q (w 0x50c1dc42718582 0xb3e753873c855b 0x3092169c21916d5 0xefc08f42d5975e) (w 0x12745c884a085ef 0x161c5b0858e867b 0x23d423884fc8713 0x104606687728763))))) (q (q (q (q (w 0x10c621887d51649 0x293a279c3d70f2d 0x23f432f44f78736 0x15561eb87868a4f) (w 0x126a118c2310829 0x26141cd84531146 0x105626d8547081a 0x25ba2c3c3a30db1)) (q (w 0xd4c208458f819a 0x352232cc4450886 0x1b6627484ed07a6 0x19bc59d81d30d15) (w 0x1d8e196832b0306 0xbbc17680450d61 0x41e1b981068d63 0x116c23180950e75))) (q (q (w 0x1ebe07a8c7086e7 0xd2660583ef0691 0x133c723893511ed 0x16bc47d83488f8f) (w 0x2bc13c434993c2 0x1f3e00887348b5f 0x265a3e9cadb0e89 0x1d5a40ec3530a12)) (q (w 0x1cca416c727024e 0xdc02448439a6e 0xae41494037847e 0x19c03e87da8093) (w 0x33468247db8cfe 0x4448d4849823a 0x19c63187329097 0x213e33f81211752)))) (q (q (q (w 0x802433c1c71751 0x3b82439c32b1762 0x4a43ac48a186aa 0x22ae1ed8e549147) (w 0xaa4299806710b5 0x33c41bc8383023e 0x23f449a84fd024a 0x145c26b8681141e)) (q (w 0x16cc0ef8aab1736 0x76c17c82fd01be 0x2e6c61342a98cf2 0x76c17c86c91556) (w 0xaa633b82a90cf2 0xaa2364c8ab0e2d 0x2b6c48042a98972 0x34fc1c581db001a))) (q (q (w 0x135c1548681156e 0x37c54042a98022 0x24003807d0246 0xd840b982b50182) (w 0x1ccc2e0867f0a2e 0x19da0b9c5c50b92 0x8e43d843618522 0x1f7c23084a68473)) (q (w 0x136c5f5438b89d6 0x17cc553485b8012 0xbf41348ec49157 0x36cc34548b985f6) (w 0x231615d82bf167a 0x68e0d18075174d 0x15aa464c0c71a55 0x147a465c3a10752)))))) (q (q (q (q (q (w 0x2d246cc18702fe 0x154c4dd48df8a22 0x1e1428487828aa7 0x23de5fd877491eb) (w 0x1532480c1a50fe1 0x15a4363454d8dfa 0x243e1a983cb174e 0x742489c4db13a1)) (q (w 0xe8455d492b9006 0x62c55c43a1808e 0x30b201dc03b0bd6 0x62e5a7814d1a2e) (w 0x189435288fd1c15 0x1e5c0968728927b 0x255e52e87389293 0x1ae10b806b16d5))) (q (q (w 0x1eb43d5884716b9 0x76668981d892ff 0x1c5a048c1430121 0x376c3d9499b9aa6) (w 0x1d224d9c7810f5a 0x2450b49bb9bb6 0xcbc10581e0938b 0xb866e282e083c3)) (q (w 0x36da4e4c2490d09 0xc6418a8b6b057e 0x272e10c8bb1065e 0x2ea24e7c2191001) (w 0x119c50c49d19b06 0x2fdc4c249ed894a 0x285e06e88fa93ff 0xb1416386450b39)))) (q (q (q (w 0xa1451e8d588b3b 0xf5c50c89ed1a92 0x15163238545057a 0x1ff43f88db11a9d) (w 0x2e9c28649ed834a 0x1a2c0a2869f1b62 0x236c4f68211042a 0x11bc203469f834a)) (q (w 0x2622203c4db068e 0x2dc438b48db9232 0x27b673684509233 0x2a741a5804f08a1) (w 0x172429b404f89b6 0x187e387861e8a6f 0x15b45e48afd0bea 0xc245ce85931732))) (q (q (w 0x187e57e861e947b 0x206417781150545 0x293e18482bb0496 0x95c1ef8d870961) (w 0x2bf430f86ed0daa 0x29765278ecb074e 0x28f42fa89ad0bad 0x10945cc856d1792)) (q (w 0x3b2c1d38309173a 0xdd44f449ad8b26 0x175c15f83a7135a 0x2e74212880911ce) (w 0xdd62c98ecb0612 0x111a4d6c5690789 0x100434783c90026 0xddc4d685ff014a))))) (q (q (q (q (w 0x2e7421286d506e2 0x6a42c98ecb0612 0x292a4d6c6e70f16 0x26b419f8a490a12) (w 0x187c57e8ecb0ba6 0x8740a2878b0b26 0x2974506433f843e 0x187c12b88c7067e)) (q (w 0x2e742128375147a 0x1f0c2c98ecb0612 0xcfe3c58a4f0f16 0x48408e80691ad5) (w 0xd2609c834880d3 0xdd62e88d6909d9 0x1f1c0898061124d 0x135c28089e11816))) (q (q (w 0x16f466b4061899e 0x3502089c1bb0b8e 0x256447e4127824e 0x368476245bd89fe) (w 0x174e2628cdc8ba3 0x187e74b8a530941 0x25f46c081070655 0xea43f64107895a)) (q (w 0x1f1e2be86788753 0x1aca3f6c5c3171d 0x6ec4b546b3813e 0x6c41548d4c8377) (w 0x249e5198ebe8553 0x38024b5c43f146a 0x20fa4d6cbad07ae 0xa1c195483f851a)))) (q (q (q (w 0x27a657e89d7173a 0x275c51ec2c10655 0x5b40b7802e93af 0x293e4158b3e9497) (w 0x47419582e70545 0x29761c786d494a7 0xfe424e838d12c9 0x15b24b2c765098a)) (q (w 0x17fa3f9c5930fe6 0x1a0c366825307fa 0x168c31086ff0e02 0x5c0e981850b9e) (w 0x7cc0f683710086 0x14242b883a51906 0x40407f88a484a7 0x4060088cfe81ff))) (q (q (w 0xff60ac821b1701 0x1d22366c4710ca9 0x1d1c3a28af70482 0x11b4238845b0d9a) (w 0xec2120c4730e7e 0x16fc48e83bb0b4e 0x11cc26c82410e86 0x906538846d11f6)) (q (w 0x24144ac8ebb0e2d 0x164461e87168777 0x1d24419867912b2 0x1d0c39987410776) (w 0x86458185628777 0xc040e28b430e72 0xeec3a187331736 0x9045f186810b82))))))))) (q (q (q (q (q (q (q (q (w 0x1364239847111f6 0x1cd40928e388603 0x11b42a38921125a 0x17043a184730e8e) (w 0x38322d3c471120a 0x1d144ad82b902e6 0x26445f800d0b4e 0x11c422d84d9120a)) (q (w 0x1ccc239874711f6 0x1ce418087490482 0x1a045f185c10776 0x90447d847109b2) (w 0xc06206883882e7 0x1d0c2c885c11c95 0x191c5ce866b0a72 0x184418087448777))) (q (q (w 0x116c26c83bb0c1e 0x1cdc239874708da 0x1d040b98471120a 0x27e45e743018482) (w 0x4ec38b8a690e86 0xc2439887390692 0x11b426c83010622 0x5cc39b82410e82)) (q (w 0x334a180c471120a 0x1b243a143bb90f6 0x1cc42c885b10692 0x13641dd83070cf2) (w 0x5cc39b874111f6 0x37c23889050482 0xeee18087491026 0x1d1433c83b30a8d)))) (q (q (q (w 0x1cd439981a505e6 0xeec39c801117c6 0xc043a4881301be 0x1cdc3a088fb09b2) (w 0x11c4482824102e6 0xc061a4871682e7 0x144c22d8ca70fc1 0x1cfc23987470482)) (q (w 0x183c3f043bb82e6 0xeee1dd87428b4f 0x18443a48b9b17f9 0x23ec22d87e10c1e) (w 0x1d1423987470e86 0x9040b9873f0776 0xc2420d866c8777 0x95c12882c90e26))) (q (q (w 0x191c40588d90bf6 0x1d244ad86110bf2 0xe7c3a28509076e 0xec2164c7470e7e) (w 0x164425181a51162 0xc24335866d1b7e 0xec640584d90582 0x128c25786b914f1)) (q (w 0xc446be8730895f 0xaf438946b98cda 0x4435c8735095e 0xae40c383b10e72) (w 0xe7c32586471016 0x11b448e82c90be6 0x116c23888fb0776 0x1cfc12087410e6e))))) (q (q (q (q (w 0x329c239874702e6 0x1cdc16485130e92 0x9043a081730776 0x116c239847111f6) (w 0xeec47d8471076e 0x23ec23883b6830f 0x32f457042c98776 0x53c19381f08763)) (q (w 0xac40608ba900fa 0x17ec1fc82491d6a 0xec43a285090bf2 0x1cfc399864b0572) (w 0x310439c87470e82 0xac44a8864a8563 0x1bc5d542b18e8e 0x8d41dbc7330763))) (q (q (w 0x11b600887350416 0xae40128717066a 0x116c26c82b10c96 0x61c1dd81730e7e) (w 0x11cc3a382c90482 0xac666c8744830f 0x61c1ddc60f0c22 0x5cc28982c90e92)) (q (w 0x5ce23987470482 0x61e28983bb0e8d 0x83c0d389d10d15 0xcec5d58ba7024a) (w 0x4439a846d00de 0x1d0439980250e2e 0x1d1c15e82c30e7e 0x214415c80110e6a)))) (q (q (q (w 0x31dc44240258572 0x83e00885c3046a 0xa8412487f51959 0x14e4107873302b2) (w 0x4439a80250c92 0x1d240c3873f0e8e 0xfbc025832c804b 0x128c27f84fd024a)) (q (w 0x83e0b984d90cda 0x29e2120c12500d5 0xd2438b8241149e 0x1ccc107831b0e62) (w 0x322c39c817309b2 0x27f43a48187004a 0x4942518a78804b 0x254418488190cda))) (q (q (w 0x4ec52741878e72 0x128c33683110e62 0x3572107c17309b2 0xb260928241827a) (w 0x83c188c4ff102a 0x1d240b984d9030e 0x2f9a0c3c0250e6e 0x13642068943012a)) (q (w 0x183c308874502e6 0x61e3a38749030e 0xcb4105837d0be1 0x229409285910e8a) (w 0x241441583e91d96 0x1d1c0b984d90946 0x61c00887390612 0x9601287370e92)))))) (q (q (q (q (q (w 0x61e617840511b5 0x5cc26c802509fa 0x13640c3898c804b 0x250a0c3c02502e6) (w 0xe626c81730072 0xe438b8b8b1bf5 0x5cc4a180c1024a 0x1564553882b09b2)) (q (w 0x13640c389050856 0x13644e9802502e6 0x136425c8c2e804b 0x19c201cc02502e6) (w 0xd1c0368187880a 0x13f41f78717079a 0x13640128039098e 0x346c482402582e6))) (q (q (w 0x33546f487308073 0x1ce401287430e0e 0xeee1a48e4e841f 0xcb411087170526) (w 0x1ce4012874309b2 0x176c2678c5e8527 0xfa618383210e62 0x83c15c89510526)) (q (w 0x5cc26c87470a76 0x83e39c80250e86 0x1d0c0b984d907d1 0x231a1f4c739004a) (w 0x88439a87170776 0x14e41f4832d0526 0x5cc26c82b90cbe 0xeee39c80250e86)))) (q (q (q (w 0xcbc39882210601 0x943a184d90e0e 0x1ac5bd446d8e72 0x1cfc1a4871700d2) (w 0xc1429d87310d16 0xb1c14983e9060e 0xeec3a38951058a 0x1d0c26c846d0572)) (q (w 0x13fa1ddc739004a 0x49458183e9899e 0x1d140b984d90776 0x8840968a6a8777) (w 0x231c149873488db 0x2c0c38380e50572 0x11b438b83490e62 0x13641dd87490612))) (q (q (w 0x1d1439c80250e86 0x4b418042938e6e 0xc0639c84d91606 0x13f4605806b0e2d) (w 0xa4c1808c9f0972 0x328c39984d902e6 0x29ac3a443bb8e72 0x328c39982190776)) (q (w 0x1d0c18087370e72 0x83c39b43bb804a 0x83e1dd873f0602 0x11b618489a71031) (w 0x26343a48c0b1231 0x943a185a9086a 0xc0414987370e72 0x2bf475944718776))))) (q (q (q (q (w 0xc2421183d5173a 0x1d245358a0d14ee 0x11c43a3820f0a76 0x1d0c18087370e72) (w 0x83e1dd873f004a 0x5cc10784150e81 0x109c6a5420f8526 0x19b4072810514e6)) (q (w 0x1cc44358a6b1032 0xdac25c84bb0e92 0xc0410784a3120a 0x1d0c39b82930be6) (w 0x252a082c739004a 0x13644a184bb0182 0xae45c3420f82e6 0x47419587470182))) (q (q (w 0x1ce40b984d9114a 0x12ec4828b030e8a 0x83e3a484a3041e 0x1ccc3f7851702e1) (w 0x35c4e5898f004e 0x11440588d650e6a 0x1d243a1835d08ae 0x23740898740804f)) (q (w 0x9c28a8bb10e66 0x24143988b0301c2 0x1d0c0b984d90976 0x128c0828739004a) (w 0x32013c20f0e92 0x254585826d0c6e 0x32040e8858a8163 0x2ea439980b1180e)))) (q (q (q (w 0x2c0c20689430182 0x13640b980df020a 0x9e10780270976 0x9c18d84bb0e61) (w 0x9e25c87390e92 0x1ccc5f18a0111b5 0x302c1f5818700fa 0x136401384fd079a)) (q (w 0x234472a40b182e6 0x2c427e8717079a 0x943a180270e72 0x1d02058c4d902e6) (w 0x1ac473873318c2 0x81423e40e18442 0x22c3988bb30e66 0x2341a48c0b07ca))) (q (q (w 0x41439c80e10e2e 0x2c43a480250e86 0x13fc09284fd079a 0x9e26c802702e6) (w 0x176c3a0853b1c05 0xff4399408b91ce 0x136454b8c610e7e 0x1d0c01380110e6a)) (q (w 0x37c2c6408d804a 0x1d240818731024e 0x1d0401384d911ce 0xf6c01287430436) (w 0x2c604680250e86 0x16e46038bd90fe9 0x163425c855f132a 0xf6c50687491962))))))) (q (q (q (q (q (q (w 0x1ccc5f1873f0a76 0x1d0c0b984d90162 0x1d040138011004a 0x22a046c747011a) (w 0x20cc1e6874913f2 0x4f453784ff0a06 0x943a1817309b2 0x23438b408b804e)) (q (w 0xf9a045c7470116 0x10d45588995156a 0x1a0425c80110cf2 0x9c012817309b2) (w 0x1e945bf408d8116 0x5cc0458aa5120a 0x1c5c092808d09b2 0x301a058c027027a))) (q (q (w 0x13642068943168a 0x2c4013801102e6 0x219416c8dec8163 0x248c4868039066e) (w 0x5cc26c80b10a06 0x2340458027004a 0x1b45028e068117 0xf34058c125011b)) (q (w 0x13fc09e871709fa 0x9c26c81730116 0x136401c83108117 0x22c39b802702e6) (w 0x5cc26c831081c3 0x40e0458737004e 0x4161da84b910c9 0x414093ca6f1209)))) (q (q (q (w 0x5cc26c80e10206 0xb22081c025004e 0x13640818503158a 0x22c39b802702e6) (w 0x4f448284fe8207 0x5cc26c8347189e 0x2fc2082c027004a 0xde41c188111af6)) (q (w 0xfcc0588922830f 0x4146058717030e 0x5cc26c874504ae 0x4439a808b0e6e) (w 0x9601283cd004e 0x49409e808d0e2d 0x1364012803909fe 0x961e6802702e6))) (q (q (w 0x236c1fc84b91181 0x38439b874504ae 0x1d1c00887350116 0x5cc27f80250206) (w 0x902012c4d9004e 0x9401cc1250276 0x96013808b0e6e 0x1cdc01280390a05)) (q (w 0x13640b980270116 0xe62428744804b 0x95c5bc81e505d9 0x3860d28d968163) (w 0x95c12582550d3d 0x2d9c3a2410381c2 0xbcc4f785fc820b 0x8fc643417384ae))))) (q (q (q (q (w 0xce433b81878522 0x81609284c5160e 0x49419b81870671 0x61e39e8a310e72) (w 0x182c05782691121 0x136c008840d06f6 0x9e42078a40841f 0xa52120c4db0b5e)) (q (w 0x103c05d837b1b4e 0x286205dc4c309b6 0x29ec603426d88b6 0x1cdc12b82410176) (w 0x9b43a284bf09b6 0x2ee39e87350946 0xbec1248a7b1901 0x184413680bb01ea))) (q (q (w 0x1d2426d820f0e8a 0x1d1c51387430e7a 0x2ee26184a30022 0x138423382850c7d) (w 0x18444ad864909ca 0x289c3a1874913f6 0x1ce41028745024a 0x2242107c73d1462)) (q (w 0x1034556860b1872 0x443a380bb041e 0x61c39e84db040a 0x9ec5188739024a) (w 0x28c439c81251b42 0x49474f8e8e8177 0x49400880bb1236 0x26fc39e8a310e72)))) (q (q (q (w 0x1a2a05dc73d1cfa 0x39cc6d141878506 0x82c1f042059d3e 0xb7c0cb8be2841f) (w 0xefc27541978a2e 0x47c25185e10e7a 0xa4406f8cff0cee 0x142439f8197111a)) (q (w 0x16440cd856d0ade 0x338c74e8e190e82 0x1d14008833519ae 0x1cf41078742832f) (w 0x49411987170116 0x89c116814d1802 0x13740a0408b846a 0x1cf426b8680841f))) (q (q (w 0x6ec33b8109041e 0x300411985c71692 0x8d4113822d029a 0x8cc00888488377) (w 0x22c39d8c01024a 0x2cac14782fb01be 0x8b40a682350376 0x2c5c5fe408b844e)) (q (w 0xce409281968377 0x71c2bf408b8116 0x65e0338d010022 0xbec107c2491861) (w 0xcd439d82b9032e 0x1caa0cbcd010022 0x63417a814d0c5a 0x65c10342419282)))))) (q (q (q (q (q (w 0xcd473a8bcd0482 0x7f410782f8832f 0xd141b1420f8e76 0x3433c802d0b72) (w 0x90617a80b51d62 0x30ca136c06d0e39 0x90417d82490022 0x63400882b901b6)) (q (w 0xcd4693814d032a 0x63410781ff0372 0x335c19a82b9029a 0x172448a8d270b86) (w 0x12342ad420f8022 0x6c417e887f086a 0xcd40088915041e 0x18b45ff4197832e))) (q (q (w 0x8b4113814d169e 0x22e0458197046a 0x49454a84a317e9 0x52c0ed86791d8a) (w 0x19e425c80111a9a 0x65e0088d4d03b6 0x205c0eb862518ed 0x71c08e41db8022)) (q (w 0xbf406f8011041f 0x246a0cbc19703b6 0x4419b83391d0e 0x4940cb41db8296) (w 0x15ec0c5419783b6 0x2b6c5fe8daf090a 0x13c40cb80110c4a 0x116c27c8b8c8317)))) (q (q (q (w 0x64c0c884a30cbe 0x4940cb814d185a 0x62c00888831d8a 0x382a113c63103b7) (w 0xcd419b8edd027a 0x22c0ed8149051a 0x76e27882270cea 0x2ae21c80ab0179)) (q (w 0x50205ec2d90529 0x64c11f866109f2 0x2f40a68c2d0322 0xbe42e881090156) (w 0x65c11381db05f6 0x3b14092899a8157 0x443998ab11106 0x62c008808b038e))) (q (q (w 0x2ac40a68c2d047e 0x1a02055c1970156 0x19dc5fe85770912 0xa446e28bdf111a) (w 0x4419b891b0c72 0x2ae05581970116 0x2aa05ec011038d 0x22e05e808b0c12)) (q (w 0x2ae264891d0999 0x2f67078a0b0f75 0x42612c824d1129 0x1a0c0c5c6f71b25) (w 0x64e012873a8323 0x36320cbc025038d 0x391428b41db8972 0x89e008854f0d12))))) (q (q (q (q (w 0x1d12116c1e31959 0x24c43a242418c1a 0xa1648b82ec84f3 0xfe428385f70481) (w 0x319410d8cba8523 0x14c210dc1f303de 0x3340c9417582ea 0xc2c12882ee8327)) (q (w 0xa561fc84448527 0x2c7a164cb650e65 0x8cc3964301953a 0xc4642d87448617) (w 0x1e6c3ca8eef0f2d 0x1fe4451832c86c7 0x129a1bcc7870f2e 0x1e408d80e31bf2))) (q (q (w 0xeee00188a0876b 0xcaa0e8c1d10e65 0x20f476940498092 0x8144df43d5824a) (w 0x81626e81251cfa 0x60c12b82bb0d61 0x95c0f582a687b7 0x16ac18043e185e6)) (q (w 0xb647408c2b0116 0xf9620687448603 0x1d12133c2670e89 0x18a43a2426984d2) (w 0x1036303874487fb 0x1d12213c60b0e89 0x200c3a244398a22 0x11f62f9851688e3)))) (q (q (q (w 0x1d12242c6010e89 0x17cc13a44898c0a 0x12be312874484eb 0x1d12261c62b0e89) (w 0x104c3a244098812 0x131e30187448827 0x1d12264c6270e89 0x17cc28a44e591ca)) (q (w 0x14462f9890289f3 0x1d1228ac9550e89 0x26ac3a24517928e 0x15ee64f87448aef) (w 0x1d122bfc9f50e89 0x25143a2458d945e 0x16be4dc87448b53 0x1d122f0c5f31505))) (q (q (w 0x17cc53245f79272 0xe062f983808c03 0x268a301c5f314cd 0x2db43a246058be6) (w 0x18265b487448c0f 0x2b2a305c5f31525 0x2d2c3a2460d8be6 0x189e55087448c4b)) (q (w 0x2692314cbe50e89 0x26443a2462b8be6 0x18e642b87448c5b 0x2b7a04ac0950e89) (w 0x17cc664463f8be6 0x19c667287448cc3 0x23ca31ac5f30c69 0x17cc67c46898be6)))))))) (q (q (q (q (q (q (q (w 0x1ae62f98c228d3f 0x1d12364cd150e89 0x2d7c3a246cd95ba 0x1cae68d87448e03) (w 0x1d123d2cd190e89 0x10d43a2437d86fa 0x1a963528744886b 0x312a3f7cdaf0e89)) (q (w 0x336c3a247f58be6 0x195632a87449007 0x33aa408c5f31529 0x17cc5a848138be6) (w 0x205e4268744902b 0x1a52415c5f310ed 0xd7c3a246958be6 0x54e0a9874486bf))) (q (q (w 0x1f02419c5f311a9 0x2d43a247c18be6 0x20e647f8744816b 0x1d122a3c5470e89) (w 0x20dc3a2484d97a6 0x214648f8744906f 0x2a020e1c5f30385 0x17cc32748578be6)) (q (w 0x216e2f988828c9f 0x1d122adc55b0e89 0x17cc466485f90be 0x21de2f98cc690cb) (w 0x1d12378c6f10e89 0x15743a2488393e2 0xf9e2f983e68abb 0x11ea121c2430e89)))) (q (q (q (w 0x17cc6a6447b8be6 0x22465868744910b 0x1d1219ec5f30679 0x22e43a24415882a) (w 0xdce1b987449143 0x1d1227bc4f70e89 0x24f43a240f181e2 0x22fe71f87449173)) (q (w 0x1d12460cb4f0e89 0x13c3a248cd91be 0x23462f989c4809f 0x1d1246ac92b0e89) (w 0x17cc73f48df9286 0x239e4ff874491cb 0x1d12203c4070e89 0x17cc15447459226))) (q (q (w 0x6ee2f981ba8553 0x1e1a2f9ce130e41 0x209417e47f98ff2 0xf94443462d8c5a) (w 0x19dc2d8863291e7 0x14242b646338cf2 0x1e1461f878291f7 0x369414485fc91ff)) (q (w 0x14ec641490384a2 0x176402e85d6921b 0x5260a4867280bb 0x1e143c18e4d0ed5) (w 0x244e726876c8ce7 0x1e5248ac70b0c45 0x1e02489c7931226 0x1b0a48cc787175a))))) (q (q (q (q (w 0x12b465046c384ae 0x125c21486009237 0x109e1248426923b 0x35d2206c3f90819) (w 0x4c64b491f8272 0x248e76185d49243 0x17a2495c1371141 0x17ca2f4c37d0e56)) (q (w 0x118c3a884ed07b2 0x1e4442289e4925b 0xf6405e492d925a 0x234c49687b10e5a) (w 0x13ac3d840bd9266 0x1d4644f875091a7 0x1d443c8884503c1 0x1cec05e83cd11a6))) (q (q (w 0x1ccc33a860f0bd2 0x8ac44781dd0ffe 0x24cc516823d0476 0x16cc0a3814b052e) (w 0x210425c84c50946 0x11dc6998790817b 0x1cb403587988ea3 0x8ac3ff87330ea2)) (q (w 0x128c105823d0476 0x3a8a11dc4b9098a 0xfb42f84751852e 0x214403785390e46) (w 0x1eac5ca87a9121e 0x1482037c2970f22 0xd4c27383cd1a52 0x170c39981590946)))) (q (q (q (w 0x148642085b3145a 0x1d543c9813509d1 0x1ccc03784630a42 0x170c2e087470ea2) (w 0x1cec11d8a2d175e 0x12e426284a30b66 0x30744c5406f9082 0x1ccc105823d0ffe)) (q (w 0x288c5f985f10b86 0x1bc1be872b0bd2 0x16cc14b8841017a 0x16cc33c84b9098a) (w 0x782037c5b30fa6 0x77432f87210572 0xf642f8823d111e 0x51c0a584eb079a))) (q (q (w 0x387c4f140bd8ab2 0x4d62ac85b30be2 0x776105822b076d 0x197c39982b91101) (w 0x1c8c0ee8dc70b86 0x1e443d481351536 0x21042ac84bd017a 0x20442d984a30972)) (q (w 0x116c5c640bd80de 0x2f625184b9017a 0x2f209ac3ed15ad 0x21042ac81350ffe) (w 0x204426284b90b66 0x1f546ad40bd80de 0x51c14b80bd138e 0x20442d988410ab2)))))) (q (q (q (q (q (w 0x37c46340bd80de 0x16cc05e8678826b 0x1e4a037c06f0c7e 0x3a8431140bd9ac6) (w 0x206c349870b0dfa 0x375a0eec2bb057e 0x211471241e18426 0x8ee16086488457)) (q (w 0xb5211ec9e30e71 0x355c150437d846a 0x118c45743b78546 0xf861f0812287db) (w 0x12f626284b9011d 0x41405a80af0f49 0x109a290c607016b 0x10942fc44278c1e))) (q (q (w 0x30471343fb87f6 0x17c634b8d5a8bd3 0x3a9c6dd8acf1c51 0xcd2303c45b079a) (w 0xd8c3cc463f851a 0x21ac477879a86c7 0x1c861c683c48e17 0x1922395c59311f5)) (q (w 0xf342ea45438a86 0xb042318b188ea3 0x1ffe06a88d08fab 0x21463c387f70ef9) (w 0x1df22d6c5ad0fa1 0x242a385c70b10d6 0x18442d6486b895e 0x100a447c6490c9a)))) (q (q (q (w 0x112420c80a513ce 0xfc03c83531d92 0x352a201c121023a 0x2374195832d084a) (w 0x339c1b4489f973a 0xcba468c14b05a2 0x89c2a948d3853a 0x82c16a42278bd6)) (q (w 0x2cda2a9c2c1065e 0xc1c6c245eb839a 0xe54445849a91df 0x3b646880ec921f) (w 0x19ea468ca9b0bd9 0x3022219c43309a2 0x4b419742298452 0x11542ff44d18442))) (q (q (w 0x12ec28244558a3a 0x24b61e784ea8a0b 0x10ae202842b0935 0x3ee24e8b4d01f5) (w 0x9d2245c48b06f5 0x302c27e4931919e 0x348401f810e9267 0x43e4c98b01054e)) (q (w 0x24e606082b5038d 0xb5c0b58ad10a69 0x188229ac5570cfe 0x155e0e982190426) (w 0x24f61f28a170829 0x1ddc3e482710f0d 0x2a5a4a0c7cb0f2e 0x1d4341494389b6))))) (q (q (q (q (w 0x1146c1407580f6 0xbe43c3407b9472 0x1d40f9819b05ca 0x92404f827f167a) (w 0x80415282a11a66 0x32dc3bb8cbb0f92 0x43a439c31f10e6 0x484197807703d2)) (q (w 0x574494410f819a 0xdbc32349298192 0x1cc22a0c5410a3a 0x1c5c26b8e691cf2) (w 0x2b1c0c78368928b 0xf4c1ad494785ae 0x3241e383cb0d0e 0x1fe4195435b8242))) (q (q (w 0x79c728494b8f2e 0x1d643c3837905e2 0x25563cb88a30ff2 0x72c0c187d71ca1) (w 0xbc44a5837904a2 0x1d643c3811d05de 0xde63cb88a30ff2 0x13b23ebc0ad0621)) (q (w 0x1a3a451c4470782 0x26d41538d2d02ba 0x2eec1bc498b819a 0x225c6ee81ec86f3) (w 0x264628487be931f 0xf3c1a98a3309d5 0x1a443558ebf02c2 0x3a403c88a30d1e)))) (q (q (q (w 0x1aae5d4811d0242 0x1ddc3998cbb0549 0x192c21382a29147 0x266e26b8934884f) (w 0x2c8246fc4db11bd 0x13641a449a389ae 0x13660978e068693 0x398a45ec4db1179)) (q (w 0x2ac6c749a58022 0x18a626d86288157 0x9e2011c0230eb5 0x136c479427989ae) (w 0x10ae26d842a91e7 0x7ba01bc147006d 0x26ae19689a785d2 0x39417849b9823e))) (q (q (w 0x1e1413887c2938b 0x271e3e287750f2a 0x128c4e5c4eb0e79 0x278e25d897093a3) (w 0x28cc230845d0dd5 0x111a3efc4eb0fbe 0x8144ed49e78782 0xa240e78a0693df)) (q (w 0x19346b9832f07a6 0xa260988b110c96 0x14824f8c3e50935 0x2e141e440f181e2) (w 0x144c24489f693eb 0x90c159448989b6 0x25aa121c8530ce2 0xe9c3654671818e))))))) (q (q (q (q (q (q (w 0x72c402496b86da 0xc64163868a900b 0x27de211832d065e 0x1cba3f6c0810fd9) (w 0xae444c49f99032 0x37da44cc32b05de 0x25524fec3531532 0x183c20649559776)) (q (w 0x2c4a206c7e114da 0x93c14549ff8722 0xc0c162861d0172 0x1aa434383430d3a) (w 0x146c21040b982be 0x155c38788fb0ada 0xc2418183210d26 0x30d433685a2849f))) (q (q (w 0x1924325851b083e 0x1bfc35082c50c3a 0x21ec051868316ea 0x114177428b9b4a) (w 0xa6c08e442185da 0xc140ee455785de 0x29ac196832f0a12 0x6b22d1c7bf1a66)) (q (w 0x135c28041ad8082 0x1cf41198eaa8c3b 0x285e21c8700940b 0x1e6a50cc1310ef9) (w 0xc8c1764a2d8262 0x187a517c2571a0e 0x94c47d4a4f87ae 0x20c0bc820694c3)))) (q (q (q (w 0xcb20bcc0110466 0x30fa083c31b020e 0x38843bb4a63829e 0xa0c1bb8d5094cb) (w 0x299e196832f175a 0x192241fc83f16e5 0x286c3194a07940e 0xf1c1d184ea94df)) (q (w 0x75453343c7879e 0xb4a538c5db0bb2 0x251c6554a7380fa 0xc140be86b6928f) (w 0x28f469988070606 0x24ae07a892a94eb 0x29de12b89fb0545 0x1cf205dc4dd0175))) (q (q (w 0x24fc1784a7b804a 0x2ec53d493f85de 0x1eb409587588177 0xe5e1cb8af49503) (w 0x1ea2541c5130aed 0x28643c047b98f72 0x81c5fc82089433 0x28b651687b2950b)) (q (w 0x2a3e26d894f0695 0x1f42549c3091149 0xc8c683433f867e 0x7fc3994a95918e) (w 0x2a8611b8732953f 0x36227bc4f70019 0xae405d865f08b6 0x138c0e7866e81b3))))) (q (q (q (q (w 0x1b4c2ea85d7028a 0x138e30c859b1662 0xf7c27386650ba9 0xb0c15e864709c6) (w 0xbb2271c4630c9a 0x1a2c462819d0532 0xaec1918dcd00ea 0x30fa03ac327057e)) (q (w 0x15c2273c015002e 0xa9a2cdc045008e 0x60c6d445d584ae 0x49419b89da8c33) (w 0xb3e2e682ce8c9b 0xb3c25184bd1395 0x49441a89da8ccb 0x82c63a87da8cdf))) (q (q (w 0x134c6bb83c70cf2 0x134e2e687310dd6 0x1f6e062843f1469 0x1f6c57983b50239) (w 0x13ac55584d3094e 0x117416786650cde 0x1cec39e874908c2 0x276c4e842cf89b6)) (q (w 0x1c5c1ec84af1022 0x314433f862f0b6a 0x16cc33c873d09b6 0xb3e3a482cf0e86) (w 0x1cc43558e9f13b5 0x17f41ff8e65054e 0x1cdc12b817b0e7a 0xf341188ea6876b)))) (q (q (q (w 0x31445d484eb0e66 0x1c5c1da808b13b6 0x1cd439d873d09b2 0x116c26d8c51128e) (w 0x31a40c68a84876b 0x484427873300ce 0x134e26d867f1752 0x251c0e383b509c2)) (q (w 0x12bc31882cf029a 0x1d24628845b0c1e 0x3aa2167c73d09b6 0x195c25e88410ab2) (w 0x1d2416786770946 0x116c26d8c510e7a 0xed64468a24859f 0x35240748db913a9))) (q (q (w 0x1ce4184846d0092 0x12f626d873b0022 0xa9c073817f0d55 0x95c270c9931a0e) (w 0x1cec25e8735038e 0xfdc32d44bd89b6 0x18ac1b442d185a2 0x136c29a8a5705ae)) (q (w 0x1bec1a989ae87ef 0x2bb4369873f0e82 0xf3475383cf0c0e 0x326c2758a8d0e2e) (w 0xfdc0a6845d188a 0x12f439b82d10cc6 0x1cf439d8461059e 0x181e22d84db18a2)))))) (q (w 0x2ea40d8c1b10e65 0x137c39887db1686 0x53430384ad1a92 0x1cdc33182d107ee) (w 0x1cec23082cf097a 0x136c39e845b18a2 0x5a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289410566),(8,1581239),(15,1121499123834839191),(16,76171181937653916469952544),(17,71939720181063231424790663),(18,1843415),(19,15101255872),(20,1139547610023633080),(21,109413756493959),(23,8486502173637977514081),(25,62871559003791606865297543),(27,524949448326762066995364200593),(28,9335174026812032729202),(29,75264524664630714949877934),(36,6751801097942783492122),(37,79169199677487),(38,1499200),(39,75264155635162102235725938),(40,9187491980680044454033),(42,34759827421229969580310534),(45,6494033124651959435403),(46,297139765567851497672801648684),(47,131956428898385),(48,76473413581746694486466705),(49,914299451417124962),(52,1751932692787806225),(53,35737282281489),(55,139104395567159),(58,19647221541273840300335122),(61,14351814613166945730583),(65,1013416031379906705),(68,30829600828698431701794826),(69,139102583791803),(70,8191327264449421901841),(71,15033663521),(72,4543774795936617945870200694980744),(74,118761685311602),(75,213858702778383),(76,128657760149651),(84,9187564043225508806832),(85,9187564039927510597789),(88,34758831188952601950822447),(90,124259243548786),(92,1349298542315017130137530867626010332192915462),(93,1761313),(94,69520318645993723625136175),(104,3173083187703512645638),(108,9187559540176308592697),(109,14362787991),(110,129207717478605),(112,4612167936026800963631),(113,224852074258438),(117,2139948428184489377798),(118,1121499123834781831),(120,1017931725500735602),(125,8191345271708220358794),(127,4612231017206433161243),(128,9335169528161147633857),(129,4612194984013112729647),(130,124259243802738),(131,4612122903327518466074),(132,284758549830683712087677796358),(133,589330187723301519778324537516),(134,9297996768450533654542),(135,282276625491981290012196331552),(137,9298240006267967332527),(147,8302034753797106442385),(153,105563586428961),(154,698121168188039223),(162,222104838832168),(164,9335174029561080242357),(169,968374535534567538),(180,282267860410764114538807771142),(184,1040455773166362759),(185,67103500078485134052352042),(186,71939646596776408078753966),(187,614090803521236679888703750240),(188,589328980236372976143908847750),(195,1747430194349965352),(196,596759038323855109586009981073),(197,117270232225656509930209318),(200,2434166482140455973135272902737926),(201,15099944983),(203,15100985367),(204,1062978719843836079),(209,463903200903553035),(213,17531121683048928624328710),(214,32038452888361113923944463),(216,102815948431406),(217,1117015865776078881),(221,76473708756678421083684979),(224,76473450479738993033724076),(225,70730351765690523074257011),(227,14362787863),(228,74962256289212361784475745),(232,1058448728715903022),(236,579418808948415062281202778248),(237,139103322128538),(238,20605468108578696989517223633793507372),(240,19940691821694616254324426744403427366),(250,101712946692184),(252,9150449853955188408377),(256,9150666030035837517881),(258,136902150463521),(263,117659958247450),(269,72544035498885957049204750),(275,623997044324496290913711562926),(276,6457139642003507781767),(277,614085966415834529484935790624),(278,1053945129088679983),(279,9335043399330275663952),(280,1121528812326477993),(284,9150666047623862616096),(285,544999333566095415),(286,105564994994208),(288,124258908258418),(289,102816686727282),(290,9298244509318174744797),(291,114905475383328),(295,11053799362392038863147713111662627330937177047079),(297,2515303550009019421672902249234470),(306,11677204506),(307,100617462112370),(308,102816485367922),(309,85765866774560),(310,100065222246415),(311,15089945594790259646513),(312,4612230989720387510304),(313,950361788171845811),(314,819754100241612915),(315,1135033558256771143),(316,1053966022158647410),(322,148570638399424978352305422342),(324,299615343193583924727433928760),(325,90553181140615490994668327667880901717651674852573190),(328,97863179329587),(329,517946396297633818),(330,116004383023126),(340,9335065914029274144883),(342,4543735173392142206636051317997704),(344,134155586953330),(356,1121502422168338478),(357,4427475312559356477480),(359,123160268603481),(360,8265145748351814934560),(361,508942495175147534),(362,139104396075184),(368,9335169523759879495848),(377,517946396431958042),(379,44535254351898),(384,9335174029558597247157),(389,9150454352606544199696),(392,1035946121862733938),(398,37478951172067865624117276),(408,9298023790046486437952),(414,8191318250108308570227),(415,623996741834561727563032961079),(417,216059672625224),(420,123709487816849),(428,2170472869535577772188658445910034),(429,2069045965934727234568959230590986),(431,76171477238698530349047922),(432,139102986379445),(433,623996742056138868812214173756),(435,9298239982617259008032),(436,1121499123901980838),(441,608052477799702617),(442,2535600816102142096219029312438304),(444,72542633564357355266506770),(445,8191349782456284315798),(446,1139543212648046767),(447,136349106503695),(448,1135044009322422387),(450,1080969473349263407),(452,8781708649256550039720),(453,123314012660899627881725981),(459,8191277716612352000139),(460,596759038323855116184355176624),(464,3911074576429740081158),(468,37480722275687667310362664),(469,224854087524358),(472,463901001410535441),(474,1121515067021893786),(475,88859811129698100147765288),(476,435806883542358030672054009992),(477,1522279352052662279),(478,9335137992516717666508),(483,53331481591822),(490,1008902535408779297),(493,2332739567355529043142499535036462),(496,4243016879570935824406),(497,9335174030110903509197),(498,14430134386),(499,72544293987523164351414387),(500,9335065933273478987933),(502,4464621029226963460152),(506,240187269430943997411358597138),(509,517967839459205205),(510,136905640812658),(513,513466988207800342),(515,1121522765482598514),(516,14295916658),(518,68308773433764872922529879),(520,1035927976699158551),(521,14161174642),(522,1058466873208397938),(528,32989308665867),(529,563016478237302816),(531,63473070155292609173970966),(533,126458267345050),(534,131947905613856),(535,16980582613),(536,8892402627797499715784),(537,1139540462661181597),(538,139104932823154),(539,1053874751619325966),(540,129208120270962),(549,37783396492999086157078557),(554,534855082268629758326092873778),(565,4427619445341766123592),(566,75263601827451043970506784),(568,842271545871089778),(571,544988887400505376),(573,76473598008653389694763123),(574,15705333875),(576,307045703955184262902547415072),(578,134705409581170),(579,139104060432587),(580,70730536237639808068935794),(581,8191349782455881654422),(591,117653650423830),(595,1837521980522823709),(599,139104933027954),(606,5050872177853393678341161695535136),(609,139104664330354),(611,134704335839346),(612,136905641074802),(613,1139547610560651485),(614,9187491980683265704093),(616,62126769504273),(617,67708073957016955875754006),(620,6509740049),(624,284755528696762329427687505942),(625,309521583996820999609073983521),(626,118211057238130),(627,517972787932028935),(631,72544183090809514660061227),(632,139104932995265),(633,1080969470195408960),(634,14027415622),(635,8670938074884835688562),(636,15436898419),(637,1139543212648317098),(642,1013428677374115997),(645,1000292125991859179243174199336),(647,4206335084793312657414),(648,9298280537014675341427),(650,1017928977057505394),(651,1017935575871864946),(656,1017931725769457778),(659,1121523865665241272),(660,122059885199453),(661,129207784300683),(662,124807925784691),(663,8781695141208057888977),(666,9187519002831188582569),(667,1040455772025577647),(670,508966138433773641),(672,544999333499256905),(673,544999333498912809),(674,309521584107541996448044752951),(675,120960709116018),(678,15053083657681976754216),(681,76473450479681260552118304),(682,1080966171660525626),(683,2213875032562933694490),(685,1139547610090717298),(686,1085498914386649202),(687,120960708993171),(688,16980517069),(689,35737349513248),(690,74962256293718160435437736),(698,126458267099283),(699,9298276030116244635762),(701,139103322153074),(702,15906463915),(703,1121520016703463538),(704,9150593984531796860960),(707,32039965692531737304301638),(708,1040428282691068039),(709,1053964371145973907),(710,1139534964968824946),(711,391845606865502237),(717,58830448975883),(718,2535600817008983998871387580670009),(719,33853944816841031007174696),(721,39881586242154793436902133908132724768),(723,1103448436743397464),(724,124259646742642),(726,9298276029016866521177),(727,139104060350578),(730,9187564047073665196177),(733,9298244509318174605513),(734,75263934305763911932313745),(744,136902151069856),(745,1139532765072941213),(746,517946396431925270),(751,1139544861915750605),(752,70730351792734113755660403),(753,8633913996085943459883),(754,16040910894),(756,55310754540297489769226254),(757,32038784983802034270830602),(760,626472924403049035414726246582),(761,9150449851753615007760),(763,1139547609486778482),(768,8191345278307035332723),(769,1058469621853167731),(770,1121520016837656691),(772,124259243827314),(773,6863013045421294633075),(774,623997044287575771271648575603),(780,31339235852329),(781,128658296430691),(782,123709823778976),(783,999914571366137870),(784,37480832969660159670714408),(785,112434676557185976996626482),(786,1121520564580032626),(787,8671010165468786425970),(788,75263971167721363864731762),(790,842269347921576050),(793,1139543211641471157),(794,1139547061005746291),(795,102816284008587),(796,1139547610090455154),(799,106115020251312),(806,15033892897),(807,76473192180279369501606003),(808,130305751867434),(810,8671005666267272642674),(812,1035927975759634514),(814,1121530463204868153),(816,9298239943588489093232),(820,563016481593196636),(824,29319882620920668424167447),(825,579425458483194323611368767535),(833,213856219643910),(834,563016481592983602),(835,216055242899462),(836,76473708756678420748140659),(837,213308745809960),(838,34456636623030742931537938),(839,222652312666118),(840,224851335921670),(841,224853617901608),(842,7785363769252576936051),(843,9335174030110903435433),(844,130845172359183),(845,33852284366665173325643792),(846,216057524879400),(847,76473708756678420748181619),(848,213310893555784),(849,3186983),(850,1139547609419415666),(851,3186987),(854,3350823),(855,3219787),(856,262461424392744853085664690216),(857,1346604327673872390),(859,33851841631294956146851856),(860,9298280536463375671411),(861,3186995),(864,3350835),(865,4243233054552609906714),(867,463924643527843887),(868,1139547610493157490),(869,28110587807869520008265734),(870,1121511768487010418),(871,3318091),(872,220457719136328),(873,222656742391880),(874,224306009833544),(875,9597173830),(876,1837537373954179104),(877,3318099),(878,123158188490785),(880,3187027),(882,1824024375511933004),(884,136902151184556),(885,4575211411229903487004),(887,102266997989527),(888,8634089657371460771954),(896,8338874179505261527154),(897,33853944816845430664527921),(899,35738087784477),(901,1135012671697158205),(902,106114483224721),(904,121502545149984),(905,36573880323514957748928556),(906,15503990959),(909,1085494518957400233),(912,13623754822),(917,4612203994514123972650),(930,118207097659506),(936,114906549289064),(941,71939720181063231424790694),(944,62128917135430),(945,14315236401733930811424),(946,1139532765609566362),(947,9150639005139001606187),(948,8191264180520675377184),(951,9150593984536427307062),(959,9150593984536695742522),(964,569508639874179046496250413171),(967,1035945574924869696),(975,8486466144289054720050),(977,9150666047630171045977),(978,118207835979890),(979,8634076146573719519366),(983,123707608793245),(988,1035951072483262497),(992,8191318250110523105395),(995,139102986526891),(998,1053964373361049739),(999,1581110),(1001,139104932954226),(1002,36574175444400187866800160),(1003,1035946122198278258),(1004,9150621011627119288416),(1005,1842021181701095447),(1006,1117015867454554321),(1007,307038449403993758215390363676),(1008,544999334170386520),(1009,8855473062466563088465),(1010,100617260703894),(1011,74962256325246109492125894),(1012,119311240405195),(1013,2515318406498379772374779905572936),(1014,1085463728604979335),(1015,9335174026812368273522),(1016,463901001410535466),(1017,6899775906637048275042),(1018,4665503919203952728194609931534451),(1019,508942495779250208),(1020,8855301948774091194429),(1021,101167351095319),(1022,481917598943272974),(1023,7932937721842857205875),(1024,36574175444396339576045600),(1025,1099007517198532722),(1026,282267558142474281625288245266),(1027,544971292731129894),(1028,562985691509096496),(1029,563013732276854829),(1030,5369282607),(1031,10133700634),(1032,1139543209829310579),(1033,623996742056138889702935494706),(1034,6863017558368448749683),(1035,124257096065138),(1036,562985691509096480),(1037,220455571390504),(1038,4464630041924447559767),(1039,123708011421850),(1040,1044962122311065775),(1041,9335137999664885547210),(1042,842269349062525062),(1043,100616656707630),(1044,1139547059998621724),(1045,626472622171607639805522198643),(1046,1053928084376207393),(1047,3099395317540793450536),(1048,118211661086854),(1049,71939609680748272357286003),(1051,8523368657785053610098),(1052,1053964373361074290),(1053,9335065930524431892640),(1054,106114617548960),(1055,1040432131384664214),(1056,16980353224),(1057,106113610686510),(1058,9150593972441799458873),(1059,8634112177563386011744),(1060,819734302857363482),(1061,136352395329696),(1062,842269348861263986),(1064,72542633564303475236790304),(1065,102816619585650),(1066,126451555590243),(1067,70730351765679526212878451),(1068,842273747645841542),(1069,842273197957398643),(1070,4427506839406015512616),(1071,1139547610493419634),(1072,67101065022684169943384086),(1073,1080995317913796655),(1074,1103481976277581939),(1075,117659958370336),(1076,1040432130981970062),(1077,76473745650164371560136818),(1078,562985690770702365),(1079,8486340029205837258813),(1080,544997684231585830),(1081,74962256289190363632361504),(1082,1035930179346415643),(1083,1135041810433212531),(1084,126449743486998),(1085,481918149437284378),(1086,1085468127255675049),(1087,136351858475181),(1088,292764765259038737),(1089,102816619380850),(1090,842273197487636595),(1091,1053964372689502346),(1092,102816619380883),(1093,118211661627592),(1094,102816753819802),(1095,623996741465752947428298653752),(1096,1121520566325100658),(1097,1918659564040838266886),(1098,32340684347767820887670790),(1099,481917598876090382),(1100,453136230334279176801782857754),(1101,71939720181062681064751242),(1102,76170591776977940905164954),(1103,309521281802300121991927529504),(1104,869297543158382706),(1105,72544035498902454085812246),(1106,563016481593065532),(1107,463924642386993199),(1108,563013732344274973),(1109,9298280541962477576307),(1110,121503618965536),(1111,544997684231733304),(1112,16175194158),(1113,1139540455680909344),(1114,16980344949),(1115,1139544862318485724),(1116,76473745564587181741637746),(1117,1139532765609935048),(1118,118211057508499),(1119,102816485163122),(1120,102816485294194),(1121,9334597490184164933664),(1122,117268202845092329975832614),(1123,517946946456313882),(1124,391845606865551379),(1125,58830449418317),(1126,1058472916428152946),(1127,139102986346675),(1128,8892402629995918655633),(1129,2398324453952643661847),(1130,71031291772857637833588850),(1131,186372858675272),(1132,56631425966121),(1133,8486502191785355919569),(1134,563012083009683516),(1135,118761685434482),(1136,8486502191235264069775),(1137,8486502191235264069766),(1138,950359589014364275),(1139,623996741539576004203577925746),(1140,950328248973025330),(1141,129205167022126),(1142,123709890961623),(1143,35738087735325),(1144,999917328870465671),(1145,1053960520640577650),(1146,8634112156672665083962),(1147,8634112154473641828406),(1148,134704738697353),(1149,517973337956999210),(1150,136904298930380),(1151,70730646787462470421659686),(1152,3948067134974747607087),(1153,4243233067197262110767),(1154,15101305032),(1155,8634112159971199967296),(1156,4612194984015327404061),(1157,9187577558973267247304),(1158,4464630041924447559718),(1159,71032583247638320201138330),(1160,594266230294982288491611168822),(1161,579425458704555252495883436079),(1162,120897157294488381219569714),(1163,17833685210871661313736710),(1164,8855446063957603205152),(1165,4612231017210728374301),(1166,8191345279956436992115),(1167,1013431976445845649),(1168,1823999082314743823),(1169,1837530777622741076),(1170,9150598492536249622688),(1171,15052980064444113150022),(1172,9187577483647861055495),(1173,869297542956982386),(1174,53332488593440),(1175,128656887865482),(1176,9335043393282626437235),(1177,8302034753247350784145),(1178,1013431976714641568),(1179,17531416866987303042629638),(1180,117660093562903),(1181,126447528566823),(1182,1058469622255902834),(1183,18136064257743956060880902),(1184,623996742055949714333826416672),(1185,15772475607),(1186,122608030023824),(1188,1080969473349779489),(1189,72542633564357355064721440),(1190,105560699953194),(1191,999917328870744214),(1192,136352328237113),(1193,122059885224090),(1194,8855301948774091194415),(1195,12886081569),(1196,8302034753246612430993),(1197,563016481593032760),(1198,1053964373361049804),(1199,562985691307573277),(1200,9335137998013805789329),(1201,8855450587357031080093),(1202,5131999322557335861122395032477723),(1203,563012083009732682),(1204,1121528813870252208),(1205,28110587830386968389304326),(1206,2147696657),(1207,32437740740630),(1208,10470162465),(1209,1139541563380875469),(1210,62129655578721),(1211,1085494517279621265),(1212,66526963638304),(1213,71939757254709658328088714),(1214,563003285641101341),(1215,623994323983120713863026966602),(1216,869291496448458889),(1217,48384350666807),(1218,999917878962176135),(1219,62870636635062723996123271),(1220,8486502191785355919560),(1221,289709102242615255323354742794),(1222,1121520017039089872),(1223,264938815628590130272194052114),(1224,8855491060922825105507),(1225,47832447057946),(1226,1067476821644869837),(1227,544997684231815238),(1228,131945757810735),(1229,123709823721632),(1230,14026358798),(1231,138548129792015),(1232,8781695141208057888968),(1233,1139547610023592096),(1234,1013416029835452470),(1235,2250768515762013560846),(1236,1486246156517867590),(1237,19647221500737044600807438),(1238,4169401057653117083662),(1240,1058467972317143179),(1241,623994323613987603633131610144),(1242,47832514355250),(1243,132506185113633),(1244,2398342468351690014734),(1245,9297667955645594591264),(1246,132503232192657),(1247,15033565217),(1248,56628540211247),(1249,508963389251969098),(1250,32989308600349),(1251,623996741834588785449311748128),(1252,806213060897169490),(1254,1085473625417875628),(1255,36574175444396339576037408),(1257,16175128798),(1258,1842020078497939466),(1259,123617277286585553232658464),(1260,3210111812980367835146),(1261,15033958433),(1262,4206317070394803175430),(1263,8892344075504718160017),(1264,1013431975707648145),(1265,123709890363425),(1266,72846562344924359153877024),(1267,396364601400410127),(1268,1012672735236750103585097056288),(1269,72846562326909960644427808),(1270,616567892562534070508934848722),(1271,136904230838305),(1272,999920077984972914),(1273,999920077649879245),(1274,8191322725116271001614),(1275,14315236417676849315872),(1276,76167639590781281487814672),(1277,12953321529),(1278,34760417735044828238143503),(1279,58830449238027),(1280,139102986608851),(1281,76171182144862937690120394),(1282,1008912431282774049),(1283,2454458797984652738812010629046316),(1284,309517956997911143298609086504),(1285,56630687957006),(1286,563012083009781840),(1287,1139547609688015048),(1288,122052032421915),(1289,1139547610761756872),(1290,37783396411922745173442592),(1291,71032915243979706371031154),(1292,1008911882129981473),(1293,139103053611165),(1294,136354476007629),(1295,13429788193594314154028),(1296,563013732679901276),(1297,1085494518957662409),(1299,132504104468625),(1300,8194969976183617383572034726232103),(1301,9187550532427432255689),(1302,1135030264285593633),(1303,34759015656392788417978390),(1304,15032918049),(1305,6241755206),(1307,12470512452569527910470),(1308,3154378778),(1309,1378133375638200343),(1310,544971293066715168),(1311,132506923581645),(1312,74961665957369359715942550),(1313,132504104665134),(1314,8892371099301170544844),(1315,999917878961684551),(1316,58830449516621),(1317,8191178623677325320289),(1318,4612231017211802509404),(1319,8191300186777705512974),(1320,1139531664017686696),(1321,2398342472750273396758),(1322,30829305680793252013359110),(1324,1071983720075436198),(1325,12550815901),(1326,1837527477477007432),(1327,98410049232918),(1328,307043890308155370335036063782),(1329,752164366870962246),(1330,8855274924974552252467),(1331,2434168958625145284375751145390112),(1332,8892344075504718610592),(1333,562985691509030944),(1334,56630755123282),(1335,1139543210299138205),(1336,2434168957718266375662849375993888),(1337,62126769430560),(1338,2454448880257873578743087008841744),(1339,7121163851618144673814),(1340,1085491220020125856),(1341,1761376),(1342,544992183451983894),(1343,122060555894859),(1344,1080987066341130273),(1345,76171477274750968814780530),(1346,8781483443984602022030),(1347,1139531660124684344),(1348,14832697501),(1349,522480784196984851),(1350,62128917282848),(1351,968390482211733654),(1352,1139544862318362829),(1353,4612231017210392879163),(1354,34759015656392787813941270),(1355,15772475614),(1356,63227757641747),(1357,132505379938449),(1358,136903762043084),(1359,792727004046802990),(1360,132503030603822),(1361,16175161566),(1364,1121523862846480534),(1368,139104932823221),(1372,75264524642109965081100456),(1374,4243228575144386101324),(1375,17531343052985563827470346),(1376,71939609680708135149117511),(1377,1425423),(1380,1053928081825685531),(1382,842273747646120104),(1385,16040943662),(1388,130307027779789),(1393,100065692762251),(1395,9335174029561080512725),(1396,112434676557185976996888658),(1397,968374537145081902),(1398,8892389112049942503569),(1399,1121530462131069129),(1400,1121523865060548665),(1402,999910181373714586),(1404,9335169523761758757043),(1406,1842034374364004401),(1407,544992186337779753),(1408,47832447057934),(1409,12886179873),(1410,8855491120847081283680),(1411,106115221397649),(1416,544988887064903712),(1418,139104395952333),(1420,36574175444400737622622240),(1421,1117012018962530509),(1422,436884901942657053),(1425,132504104632497),(1427,1121502421832769696),(1428,9150638968851158327395),(1436,9297978754050212732982),(1437,563000535318700064),(1438,1747432393037717551),(1440,1819489987075645487),(1441,12550750365),(1449,12550750355),(1450,8191300235709597696134),(1453,9150670557827942441133),(1461,292760367212527630),(1463,102816082509963),(1465,1040432681274695830),(1466,31131758528153741401669642),(1467,8855274904080005603375),(1468,517946396499173414),(1470,132504104665261),(1476,131956429496412),(1482,8486511180284925698087),(1484,562982392705753130),(1486,563013732679901244),(1489,62129387085872),(1491,463901001343385614),(1492,3154378774),(1493,463901001410535438),(1494,62128917250080),(1495,1139543212648112304),(1496,508942496047685664),(1498,48384350765111),(1499,9596829722),(1501,1080966175620202523),(1502,1008892084880891931),(1503,1085496717980590253),(1504,14315218372491477352488),(1505,62128917135374),(1506,56630687907854),(1507,8855473044873370222606),(1508,562985691509047338),(1509,8781492448984833540251),(1512,508942496047759407),(1517,9335169526511208620205),(1518,102816082665626),(1521,15503966383),(1524,3154329622),(1526,968374537145409671),(1534,1139544862251368620),(1537,1121502421430042769),(1538,106114617417873),(1539,8191327264458147283090),(1541,123709286916241),(1542,1071953480082710663),(1546,1058467972987986059),(1549,544997684567400496),(1552,1116992767508578336),(1555,1053966022628491468),(1556,8191345276106266869906),(1557,139104932954293),(1562,486447590205251631),(1563,1040432681274704047),(1565,1121523315976298665),(1567,517972787932479526),(1568,16175055023),(1571,136354474958935),(1572,56628540203050),(1574,134704335896755),(1575,131955691233424),(1576,136354475982937),(1578,8597218688323234226386),(1579,106115221545133),(1584,15772401839),(1586,8486322008206566809616),(1587,9187478466036227449016),(1590,33853944816841031007215656),(1591,837769596718465051),(1592,123705796829338),(1596,1135030261869674529),(1597,102265051635847),(1598,8486367065094702358570),(1599,122056126210131),(1601,517972787999858726),(1606,57181517570086),(1607,1071953480081793039),(1608,74962293209700666021634215),(1609,101167351849095),(1610,74961702850856957110714528),(1612,14462490573459618586630),(1613,6510313489),(1618,123709823729818),(1624,16980476129),(1625,9298240005718076661856),(1628,139104395952301),(1629,8855473083357954695207),(1632,8855473083357954695210),(1634,797231149201416239),(1637,1842002485707882502),(1638,18438258805648117498970122),(1639,9150404784419448447030),(1641,15503966254),(1642,544999334170386488),(1646,999920077112828061),(1647,9150665990447714500640),(1648,53331280142350),(1652,34155253799430815851380785),(1657,132504104607790),(1659,1058470170803429546),(1661,122059884806219),(1664,1949911),(1667,517946396499173398),(1670,16040878126),(1671,76171477301731878473834528),(1672,12214525975),(1678,4966629423),(1679,56630687907887),(1680,47832514355238),(1681,151044402599570505968350543878),(1682,106114684551225),(1686,1819518574713471015),(1689,544971292731113504),(1691,106114617442449),(1692,123708011569297),(1697,1824026575072108616),(1698,62129319895057),(1699,98967926202513),(1700,1837537373954220104),(1706,12080971821),(1708,1842038771873669164),(1711,307042983687456023622700843014),(1715,30829527068746484547903494),(1717,213858971246598),(1718,1121530463808970936),(1720,563012083009732650),(1728,563003285104230429),(1729,213858702778378),(1732,162181455118376),(1733,134704335314994),(1734,123709823795354),(1736,626472924403049029917168238768),(1737,108807751488354105707266086),(1738,136904298963161),(1740,2029367053930761338907),(1741,136189122091238943172161781766),(1742,16624648692778191305195530),(1743,2176950012070290743302),(1744,136902151151776),(1746,481918149437308975),(1749,9187491980683266064544),(1750,2515315931222764106895402796941352),(1752,222654258888719),(1756,224854087524367),(1757,1121528813870252205),(1758,3173083196499941277706),(1760,123314344774359895815847946),(1764,10133823520),(1768,15053101672080754696236),(1769,517972787932512298),(1770,123314861323729655803740198),(1772,33853944816850376856051752),(1773,4612194960923368480800),(1775,15052975560844150145052),(1777,101167352037399),(1782,869293695404605585),(1783,6899911046515867697290),(1784,9150404801458388541468),(1785,16175054894),(1786,1318502717786347765770225310580742),(1787,261224173362364431),(1789,11677204502),(1795,2147663889),(1796,53332219789329),(1798,136351656190009),(1802,10402258976),(1805,25390246441301327309316143),(1809,32038674240282247750041606),(1810,67706930285898837292154912),(1813,14905478146905801613352),(1816,37782510950181813489213480),(1819,139104396075101),(1820,4464621008333423632416),(1822,139104395993293),(1824,8302034753247081922705),(1825,16980476061),(1828,75264635318068610969821394),(1831,10469466139),(1832,32437740740622),(1835,1139544862251368629),(1836,76171477274726775800135727),(1837,8855491099955487432747),(1838,76171182126798501602263056),(1840,11677155350),(1842,53330273607702),(1843,563012082338103325),(1844,123155772473377),(1845,837755302261776400),(1847,132504104591520),(1848,12885696545),(1850,1071962826737049773),(1851,136902151151792),(1853,1139542662824951925),(1856,1139547611030438069),(1857,1080990361923018823),(1860,1085473625417687185),(1864,282284483509808785101831847968),(1866,9298239962829606887517),(1867,10402136078),(1869,1139540460647653546),(1871,1121502421430018193),(1875,16106922065),(1876,131947905646624),(1878,1842002486312017934),(1882,69521425950599285541626006),(1884,264937304471315608136763785234),(1887,1837521980254511180),(1888,74961887138098175719964726),(1889,224307956056145),(1890,106114953076896),(1891,9298212957725321977899),(1892,56630755123222),(1893,563009333223759931),(1895,1053947876390813729),(1898,33853944816850376856010792),(1899,508942495175229478),(1904,12470512452018630737938),(1905,292766415063482400),(1906,19647221532260593261871119),(1907,12953518129),(1908,106114885968032),(1911,4612231017211802509372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546432 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f741da84d30299 0x264c5d480df0e66 0x1cdc1688735038e 0x1184628845b097a) (w 0xb3c26d873b0e7a 0xed64f7873c85a3 0xb4626d8c5105a2 0x27643ed86e11dc1)) (q (w 0x12a46a484df0d42 0x12407480e708da 0x116c00887390612 0x1cec39e846108ba) (w 0x314416883b5059e 0x1b521fbc73709b6 0x1e41d58d49125a 0xfdc0e3811d0242))) (q (q (w 0x1cf4230845d0e6e 0x31441da82cf0e76 0x41c39843f789b6 0x214c17d80df01ea) (w 0xb3c39e80110e72 0xb4426d8c51076a 0x223432d446d87ee 0xff636683fd0926)) (q (w 0x136438b85b51d51 0x31441da873d0cfe 0x124e26d846d038e 0x12f607a884d1bf5) (w 0xb7432d84c90925 0x53425e8731095a 0x11b40e3845b07fa 0x31441da82d107ee)))) (q (q (q (w 0xb3e39e82cf09b6 0x5341678e751bf5 0x11b40e383b50cfe 0x314416883f707fa) (w 0xff4269845b09b6 0x116c1fb846d038e 0xb4426d8c51076a 0x10d4265885e859f)) (q (w 0xa9c124829085a3 0xb3a148c1590d8e 0xc1419642cf89ae 0x183c26288b685bb) (w 0x279454d864b128a 0xed633f85a50b5e 0x13a432586670655 0xff6262875287ef))) (q (q (w 0x48214ac295084d 0x256a213c4ed13ce 0xb3c213446d8572 0x28c439e84db0e76) (w 0x2942249c73909ae 0x1c5c25183cd15da 0x1ccc03584e909da 0x2eb43a18b7302d6)) (q (w 0x208a035c2b3059e 0x24e403584f9090e 0x16940e380c10cfe 0x28c41678bad0e86) (w 0x1ae26d84d70e7a 0xb3c03582b91185 0x135c518873d0e8e 0x1d0a035c4930e72))))) (q (q (q (q (w 0xf641eb871712c2 0xacc13384ed079a 0x28c439e82cf0572 0x71c060873909ae) (w 0x121e03584db0926 0x214c12187e505c1 0x1d1c16785a5076a 0x30439c84d71462)) (q (w 0x1ac26d8493038e 0x1cf4167842d090e 0x1ae39c84d71462 0x191c718853913d5) (w 0x13a427683cd07a6 0x256c121c67f058e 0xb3c3088bad0e86 0xb86518873d0e8e))) (q (q (w 0x5ac40184910711 0x1cfa0b5c67f0872 0x183c320816b191a 0x99c5d687430486) (w 0xae449c82b3029e 0x1cf439d8747059e 0x71c3a482e11462 0xfdc26b80c109b6)) (q (w 0x28c4249806b0e92 0x1d1c16784d70e7a 0xdf4399406b8e72 0x71c5d68ba90e86) (w 0x135c39e8011059e 0x2c1a0b5c4db00d6 0x26fc262884b06c2 0x90e09284d7011e)))) (q (q (q (w 0x3a220b5c06b02d6 0x23c4df874708da 0x1cf400881c7084e 0x1cec0b5874909ae) (w 0xd8603582cf09b6 0xd843a1854512b5 0x1cd43a382cf0c22 0x5ac3a4806b0022)) (q (w 0x15121b0c4d70e7a 0x1d0c27182950c82 0x71c1b08427136e 0x1d1c16784d70e7a) (w 0x4439a84db0e76 0x1ae0b5874900d6 0x17bc2d9818f14a1 0x1c5c46789bd0bda))) (q (q (w 0xf6425182b50566 0x3040e382b9079a 0x230c27684e90e86 0xb3c33f8bad084e) (w 0x1cf426d873b0e8e 0x5ae39c84d71462 0x5ac3a484d705c1 0x166c08f418f8e72)) (q (w 0xd4c1e089d90a1a 0x1b8c2138a37018a 0x12946a186d10de6 0x13b427483cf07a6) (w 0x1d0426d873b059e 0x1ac0b58749031e 0x1ac26b873c80d7 0x1ac26b89da80d7)))))) (q (q (q (q (q (w 0x135c213873c80d7 0x136c0e3873b059e 0x19320b5c06b0022 0x135c121874908da) (w 0x1ac3a382cf02d6 0x1d0c6a2873e831f 0x27ec14a42438e2e 0x1cd439d8747059e)) (q (w 0x71c0b58125031e 0x1ae26d806b0022 0x5c274896b09d9 0x111408e8121007e) (w 0x5ae2048890802f 0x63e76484270f51 0xa561e6820b12d1 0x12941e988d7146d))) (q (q (w 0xb8627484ed1466 0x136c0608aa9038d 0x1d0c2a7842700d6 0x1cec03582cf175a) (w 0x91c6dd436189b6 0x1ac1678535029a 0x71c213424789b6 0x136c39d82cf048e)) (q (w 0x1cf41678361085a 0x11c5e2424793b6 0x29b402a8073023e 0x13b40658a3307a6) (w 0xd861a98ec909d2 0x1cec16782470e7e 0xdf64ed873d09b6 0xb8425184350e91)))) (q (q (q (w 0xd4c03582cf09d2 0x91c26d873b0e7e 0x91e39e89db06fa 0x440e384270e75) (w 0x1cf4123806b040a 0x1ae26b84db059e 0x48a102c32107b5 0x1aa4343807301d2)) (q (w 0x341c15382c302c2 0x382438e424784ae 0xb864198564859f 0x2af21bec0cd0ba9) (w 0x2a341eb83531466 0x118c3d187bb0713 0x1eda1e9cbad076b 0xed61e983b506c2))) (q (q (w 0xf5c22e84610b0d 0xf4e4e18353151a 0xf6e39d877f06c1 0x1e42248a3300a9) (w 0x11843d18a8d06a6 0xfde090811d007e 0x2a32236cbad0f6d 0x10fc243c7db124e)) (q (w 0xfde3d183f707ae 0x1ce221fc3df09d9 0x20621c2c38516d6 0x376c248ca6b040a) (w 0x12f65428b728927 0x12063b984810ef1 0x138a264c309113d 0x1dbc16744cb8a76))))) (q (q (q (q (w 0x118c00b8982859f 0xb3c0668b0106fe 0xdfc58040178e76 0x100c3dd42cf8ef2) (w 0x134e0c7846306ff 0x7c226bcd89076d 0x12f226cc1f309de 0x274a25ec16f107e)) (q (w 0x19c25e44db80d6 0x12f608e811f0182 0x281a26fc25714e9 0x9c43d944e38632) (w 0x116c04642718ee2 0x184c11d8162811b 0x1bf436a86a90a92 0x84c00c86910d0e))) (q (q (w 0xe4c00d8d1c8477 0xbac28586cf0d1e 0x1ac63044ef83e6 0x14d60358c408a17) (w 0x231a2a2ca6f0299 0x1e643bc87d10612 0x3344a1873a8acb 0x16be0358a968b0f)) (q (w 0x1e2c0fc895b0f19 0x17560358aa28b67 0x1ccc25ec5c90979 0x299c2ed45ed9472) (w 0x2844670460787ae 0x1c7c2f6806d1936 0x13ba315c06b0f02 0x48407480e70476)))) (q (q (q (w 0xf1c51c820d0426 0x12a427544ef92f2 0x944165462f879e 0x1c2c25688a48c83) (w 0x26aa256c78d0e9a 0x3b5433544ef89de 0xc243088423114a 0x13bc109820d0f66)) (q (w 0x326a277c07d1356 0xcbc42285f31c6e 0x29ac699877a8be7 0x1a66c180688c9b) (w 0x236035808d09d9 0x28e200bc3d9002e 0xc5427144ef89de 0x7e42d9832b08d2))) (q (q (w 0x138e3c5878d0c22 0x1996035890f15e9 0x2a2a333c50b0e65 0x1b5408e80a10c26) (w 0x1a2c3498d6b0d06 0xf7c03b8071060a 0x2ec416282c707ba 0xf763fb89cf05a6)) (q (w 0x1a02337c3d7139d 0x16743bd467f80d6 0x135a321c2c10c86 0x135e1828303043e) (w 0x1a060b1804503e5 0x8341448d6b1781 0x28e44dc80cb0426 0xa26231807d084e))))))) (q (q (q (q (q (q (w 0x1e41d5862f1d7d 0x1aae0908427023a 0xa262318bad0511 0x48410e821f1dc9) (w 0xb7430346cd9dc6 0x35ac1628b3c85bb 0x28e44dc832b0196 0x26e2303c07d1752)) (q (w 0xc1c61046cf9332 0x9646fb46d18e96 0x10244668a168de7 0x1bee03584390a2e) (w 0x1bf60738079048d 0x4944ab83ef0c39 0x2104511877e8e3b 0x1e2c3c084ad09d2))) (q (q (w 0x26e23edc4a308fa 0x17bc10587e580fa 0x1ccc51185510a5e 0x170423e8c411082) (w 0x1f4086480380d6 0x30dc3998e59114a 0xcb4195820b0572 0x16bc3ed88030e16)) (q (w 0x2a343c3410d8946 0x2a343a948038f02 0x200c2f680e51776 0x1d72086c4a3021a) (w 0x13a423b876f0b1e 0x1dea2c7c73b0456 0x3944638565114a 0x1c2c3b7c32b1be2)))) (q (q (q (w 0x163c51188239082 0x128c2d7847d0fb6 0x1bf43a547db821a 0x4740908ba90eba) (w 0x1ac22b80c11cca 0x1bf41ae88228dfb 0x163c11584e908b6 0x146408687db1006)) (q (w 0x11dc3c0410d8946 0x1f444b458f8f16 0x1eaa411c7c30fb7 0x163c41184770fb6) (w 0x1cec410814f0e66 0x11f4511855114b2 0x1dfc2d9458f8b82 0x1f6e06686aa8eff))) (q (q (w 0x20863bc87b10fa2 0x1dfc410847704e1 0x11f4511858f0e76 0x3aa44d9458f8b5e) (w 0x20861ae85370e66 0x1eb2411c47719bd 0x1eac3d887b3149a 0x11f4410873b1046)) (q (w 0x1ec452687b29043 0x20844a089c7151a 0x4342628a890b1e 0x1eca086c4a30b5e) (w 0x1b7409884c51526 0x128c0868a190366 0xd2c20b86d4821b 0x82c00d897701c6))))) (q (q (q (q (w 0xe341e38b6b1a3a 0x25e424e8ba900fa 0x310406f862b0e66 0x1d3425685ed0ac2) (w 0x1ac086878b0f02 0x280452285e08367 0x16bc23e856112ba 0x8ea2c7c06b082f)) (q (w 0x3a40738897078e 0x13bc2f6807d12f2 0x39443d462b8a32 0x2ea431587ab0ea6) (w 0xae461b87331cb2 0x1c2c196832b0416 0x4342d781b30b1e 0x288c2f041b38b9a))) (q (q (w 0x158465c8545068e 0x222a2a2c06b08fa 0x1ac079849b072e 0x113e2278694872f) (w 0x1f45d48dbd112d 0x3a407385350e66 0x10ec14b87c30bda 0x21a402b889a8b1f)) (q (w 0x1ff40be808880af 0x2ea444b80e901ce 0x146427785ed00fa 0x1b5c02b4089852e) (w 0xd342278499071a 0x12f429b816f01be 0x17342c780890e66 0x1c6c0d985450b82)))) (q (q (q (w 0x1ac2d7810d08fa 0x5be75f86d880af 0x18bc074811b13aa 0x1f442f6844f8d56) (w 0xac1b244bd8f62 0x223c39982b90a6e 0x268429c84bd0112 0x17042e680570e76)) (q (w 0x1cdc23e871b0a8a 0xae2d7810d0366 0x288c2a8852f0b75 0x1c6c0d985450056) (w 0x170408685af08fa 0x1d7412b88ee8057 0x257202bc78b0ef2 0x22603585611116))) (q (q (w 0x12b43b78a3d1671 0x2220d9c0570e16 0x5a044c47d1446 0xaec0d086b7010e) (w 0x20646d28bc90306 0x1f4412b8ee30612 0x17343c587790f62 0x5e01585af138e)) (q (w 0x1e043b584e31a65 0x2361ec808c86cb 0x1ada256c4df0ef5 0x108c40584bd858e) (w 0x12b625686111032 0xf1c07480e70475 0x1f45d488971472 0x19344bc808d095a)))))) (q (q (q (q (q (w 0x271c00b836504e2 0x173408685190112 0x17821b2c5af0056 0x1ac2b0895d1402) (w 0x2c441ec84ac89bf 0x1dfc138864d0512 0x1cec26f89c7002e 0x14642e6802b06ca)) (q (w 0xb8200bc10d0b5e 0x86416e402b8b92 0x1ccc3c587b10f92 0x1e04337878684e3) (w 0x1efc11d889685bb 0xf1c07480e70432 0x17b45d489791372 0x1eb211dc51900fa))) (q (q (w 0x9c416e823b14e6 0x11f428c802b0e66 0x32015c0170b5e 0x115c207835d072e) (w 0x33439d817108a6 0x15c366845b0182 0x1de43e482710472 0x1ac23e85190f16)) (q (w 0x129c1898afc8477 0x35ac51c83b684e3 0x3240be868b0d46 0x294c5bc83050606) (w 0x8045328d33147a 0x9ec67442e18eee 0x19e40b385b7029a 0x14c20282030696)))) (q (q (q (w 0x19c07d849d092e 0x1d841e48a33071a 0x146437e834d06ba 0x82c546841f07ae) (w 0x1ac2e48bad08b6 0xeb45608a3280a7 0x14c07e86ea81f7 0x2eb4546841f0cc6)) (q (w 0x3f440c86ea80a7 0x3ec02981b30c86 0x200439d87330b92 0xf5c20f8463139e) (w 0x11f44bc8a8d175a 0x14e28c85af05c2 0x95c0b3c4d71479 0x1dc44228e391a66))) (q (q (w 0x8ec39b82e100a6 0x16bc28c80170056 0x12943814017821a 0x5e4ed80168057) (w 0x21043a7891b0f35 0x11dc39d8a231512 0x2ed2029c77d0946 0x257439d83f908c6)) (q (w 0x22603585610112 0x25e436a84670db1 0x6041db410d8c5e 0x1ab46ac864916f2) (w 0x184440580e1021a 0x14c044418184ae 0x1db40c0879b08fa 0x1df43cc8795009a))))) (q (q (q (q (w 0x25ba029c5190b5e 0x1bac3508e51012e 0x3ec03e85e48113 0x2a342338089078e) (w 0x6040298797175a 0x14644bc804d0eda 0x1e543cc877d08fa 0x276c2d780170f22)) (q (w 0xc1c2ab8706802f 0x1ac5f1405381ca 0x1f4753861e812f 0x1cea07dc3e500d6) (w 0x25c39980fb0512 0x1cdc3a380170a32 0x25c39940fb89b6 0x3ec3d68a730303))) (q (q (w 0x48207dc9db09b6 0x1e9439d41b38192 0x43c06080df0407 0x1dac0fc8ba91472) (w 0xeec5e88160821f 0x2bf434586e70d46 0x8ee194821d043e 0x472144c0fb0099)) (q (w 0x332a170c1211b72 0x222194c2e10192 0x2eb454684671492 0xca408684db0f2e) (w 0x1df4290850713fe 0x2264bc876d0f2a 0x1cec23180cd084d 0xa9a044c76d0112)))) (q (q (q (w 0x39c4044435d85d6 0x1e442d780170512 0x1f2200bc0fb0f32 0x29cc3c3408994e6) (w 0x26ac6b58b3c81f7 0x26643994289823e 0x136c39980fb0fca 0x19da1b2c04d012e)) (q (w 0xe5e03584b908f6 0x24ba1ddc2450e39 0x13fc638891d01e6 0xf6603584bb0a02) (w 0x49400b85af1606 0xfa223dc3650176 0x2ec092899b08fe 0x11fe0358b030976))) (q (q (w 0x8641e68c0b1cb9 0x1ac09287430a02 0x1c7409680970e66 0x2c0c25d883908fe) (w 0x16bc00b836508f6 0x9121b2c04d00d6 0x105c2d780170972 0xd94610424580d6)) (q (w 0x916122870b082f 0xa8c09086f30239 0x25440c980fd1a0e 0x5c122847b8e6a) (w 0x64c366424586ca 0x105c3fc87370da2 0x11ec00b8365048a 0x24ca122c365002e)))))))) (q (q (q (q (q (q (q (w 0x1344543871f08b6 0x12e43c581f90f0e 0x105e035801706ca 0x383423dc19314a5) (w 0x5c2bd84170e6a 0x105e26d824506ca 0xedc0b0800304c1 0x87c34586a30d76)) (q (w 0x28f474884230632 0x7e4087878d1a66 0x91428c878b0ed6 0x105c1b284db1282) (w 0xcfc160847a8007 0x105c4a080030e6a 0xd9400b85af09b6 0x27c439d40038e72))) (q (q (w 0x32942868062821f 0x47417080df0dea 0x804160833e848b 0x984683873684c3) (w 0x1cd405d873b019a 0x4941cb83bb06ca 0xcfe2d780170006 0x15bc00a82e90245)) (q (w 0x12c435183a302c2 0x106c376837d0d16 0x28842fe8d590586 0x164c186830f0546) (w 0x95c07e86110206 0x2c0c3cd879706c6 0xcfc3be87990f2a 0x16bc28c83970776)))) (q (q (q (w 0x334092801709ba 0xc39a80bb0e76 0xfe45da416186ca 0xfa42bd845b1076) (w 0xc2411d42e980d6 0x2ec39d89490e5e 0x348439b824b1c82 0x33428c88390546)) (q (w 0x1c741748261025a 0x1cd40b08b030976 0xc09280bb0e76 0x1ac2d78365002e) (w 0x125c28380628477 0x2ed41a683f90fce 0x13fc035845b1306 0x1e5c08187330b92))) (q (q (w 0x8ec3be87950f36 0x2c0c25d871d05d2 0x2ec39d873502c2 0x5c1b28003024a) (w 0xba001c06b0b5e 0x318441540178ffe 0x18e035800309f2 0x3420b0c3071389)) (q (w 0x28e411dc59b013a 0x10ec62087331752 0x23d401783db001e 0x1e043c2876b0f06) (w 0xa2a130c06b0f16 0x225c4bc824f02b6 0x1d741068213034a 0x3a41e389b90eae))))) (q (q (q (q (w 0x28e403e887501ca 0x93e51c8bbd0006 0x18c13085cd1be6 0x2cf2145c06b0006) (w 0xbc34187c31206 0xe7468e80070036 0x39c4dc849d071a 0x28e403e80df01d2)) (q (w 0x25741fc806b1752 0x56c14442e980d6 0x1ea403e8903112e 0x14d439982e90f56) (w 0xa2c262895d07f2 0xc2b0806304c2 0x25b425e428b80d6 0x1c1c14981610396))) (q (q (w 0x1d2c1278b1d01ca 0x17e2127c7790ee2 0x13144ae83f9116a 0x98414588f7049e) (w 0x1734001856100c6 0x8dc2f9424f80d6 0x93c14b82d50416 0x98600184f91056)) (q (w 0x1a4c36984a71259 0x17ea145c313028a 0xa2c18e861504fe 0x230c57f81cf08ce) (w 0x23d46998a3d12f2 0x1e2c3c081f90f06 0x224a149c2970cc6 0x5540ae89ff0186)))) (q (q (q (w 0x14245298303060a 0x1d5c6f88a3d100e 0x95c14b80570eaa 0x22d42fe405780a6) (w 0xba6035895d07f2 0x95c17484c500ad 0x93c13085610526 0x66c0ff40578006)) (q (w 0x394414849c83ff 0x342127c06b01be 0x25943a94261801e 0xa4e03580df01ca) (w 0x72200bc06b002d 0x47a174c06b0ffe 0x360c6b5830d80e6 0x32419583030d16))) (q (q (w 0x1b34102821d043e 0x1cec17487791dc6 0x1eec04483890e66 0x1ec4102c7c90f16) (w 0xed439d430f8ace 0x3a407380d0863b 0x5c3998ba91472 0x10ec14b802f001e)) (q (w 0x5c18e433f80d6 0x3241818d66863b 0x28f4403821d043e 0x1dcc12b8d330d9a) (w 0x25e423387ea86c7 0xd961eb8bad151a 0xf74399831d06c6 0xc3c2b386630e86)))))) (q (q (q (q (q (w 0xe5e001873700ae 0xe8e2ba87ff0019 0xe34224811b1789 0x13143b2849d07f2) (w 0xd4c06f80e50ea6 0xf442d043b580d6 0x176c60d83050dfe 0x1cc34c88990d06)) (q (w 0x47408f80c10196 0x2a64438814f076a 0x14ac1d1873b06a6 0x159c33184f90b8e) (w 0xe8e3c087a90a76 0x19ec57e85911245 0x131430786150c26 0x1dc411581771a66))) (q (q (w 0x14ec53987330746 0x15c3d6830f0f52 0x1cca115c003072e 0x1e0c16e83db002e) (w 0xfdc39d42dd8f16 0x8e4044873305d2 0xd8439d40898f76 0xb743db833f0f46)) (q (w 0x184c37542e98112 0xf7c23687e101fa 0x2c442318c7b074e 0x5c39d88571046) (w 0x22417483dd0e66 0x724003800905ba 0x15c001822b0cc6 0xa2c375408980d6)))) (q (q (q (w 0x28f457f8467043a 0x24644bc8a491a66 0x1e0c47a88030ed6 0xb763c587850f0e) (w 0x292425983290dd9 0x2a3420f805313fe 0x1f2411c87790a12 0x2e211cc7bb0f86)) (q (w 0x292410e821f003a 0x2a342ed899713fe 0x23dc486897907ae 0x115205cc53b0eea) (w 0x30422d87410a12 0x1f541518b190e76 0x14ec05c82570582 0xb7411c874306c6))) (q (q (w 0x8ac331808910e6 0x59a044c00300ae 0x95c69982c11c72 0x7fa05cc7b70ee6) (w 0x1ccc2ed85710416 0x19c53983c10786 0x1f6408f814f02cf 0x1eb41498997121a)) (q (w 0x1eac3c087b10f52 0x15c1158089108e 0x97447440578006 0x28e406f809d0936) (w 0x1ccc4bd848b1752 0xbc00b800701aa 0x5e03584f9052e 0x1dac0fc854313ad))))) (q (q (q (q (w 0x43421186c1002e 0x1e343c183db0c22 0x5e00180570f16 0x1aac00685750e75) (w 0x1ac2044c0c1181a 0xacc12485fb0c2e 0x17d4636866a83f3 0x66c43e41ff8d62)) (q (w 0x9ec128814d1792 0x2efc04481f903fe 0x159c27c81e30a56 0xc2431785bf0b9a) (w 0x82c40c81830572 0x31fc2fe408994d6 0xb2c30b82511676 0x1ccc51c820d01be))) (q (q (w 0x206453581830112 0x22603582970fa2 0x29ac336802b0cd5 0x1d24308862f0612) (w 0x2242e6856712f2 0x2ea403d8b3c8057 0x95c24882bb1792 0x1f443bc881914d6)) (q (w 0x1a2c6b5896c8113 0x5740be81590d6e 0x28f44038303060a 0x5763de877b04ae) (w 0x7e633582c718d9 0x18bc18488190846 0x224326815d0c22 0x15c2e680170056)))) (q (q (q (w 0x13e42b385bf147e 0xb1c6ec40178006 0x29ac211866d0cd6 0x1ecc30883091032) (w 0x15c00b87810f62 0x1d2200bc5cd0ace 0x1674324402b80ae 0x18443f0846708d2)) (q (w 0x1e1c3c687830a76 0xd943e540898f16 0x5762b387bd0fa2 0x1d0c6ed831d0e65) (w 0xc044815d040a 0x7fe02b8567002e 0x8043f084690b39 0x285419580b9094a))) (q (q (w 0x8140ff86110612 0x15c001808902ba 0x5e39e80170ace 0x13aa044c6c10219) (w 0x38c423387131196 0x2bfc2d986490632 0x97414b82c1147a 0x15042fd80a70112)) (q (w 0x23d430885f90846 0x1e2c3c2878d0f06 0x57632085fa8113 0x7fe0d085990ad9) (w 0x572102c6170595 0xa5c0c18205052e 0x9445ba898e82bb 0x21ec6d280e901ce))))))) (q (q (q (q (q (q (w 0x8163e187330ece 0x29ac184815d0655 0x1a2c03486b682bb 0x1de42b282bb01d2) (w 0x7fc10281e302ba 0x1424535832b0306 0xc242e687bb0f86 0x15c00b80890056)) (q (w 0xb140fc40698006 0x29ac50a832b0952 0x2d6c3ad415d8612 0x7e603585c31496) (w 0x21ea102c0e71125 0x5740fc87331b3e 0xb1c335859103a6 0x29ac195820b058a))) (q (q (w 0xc242e6802f001e 0x150441741f980d6 0xb1c40588f70ee6 0x12a425282c1058a) (w 0xc2450a832b02ba 0x1a430881f90c22 0x5c04485cd0056 0x3522015c00300ae)) (q (w 0x27a42c980698a7a 0x1eec3e187c911ba 0x7e61ba87be82bb 0x1edc41785090a81) (w 0x12940e981f91dde 0x108c50a866b0952 0x20640c1815d0c22 0xac3a4830914d6)))) (q (q (q (w 0x5c02b80030112 0x292420d882e8057 0x108c2a0880b0306 0x29ac2fc832b114a) (w 0x1ea43d986110612 0x211c3d587810f62 0xc02b80170056 0x15b450f8570802f)) (q (w 0x1c14387862305ca 0xae18183050d26 0x15e0d081d30ad9 0xac0c2817d1905) (w 0xae284832b065e 0x47408f89210ae1 0x188c12d82e705ca 0xc1434981450e1e))) (q (q (w 0x64c68340898606 0x18e031874882bb 0x57c32280191d91 0x14241a98c3f0a3a) (w 0x9c34e873b0d52 0xc0f1873f0e82 0x7e43f2873283f3 0x5c16082c70642)) (q (w 0x18ca0fcc3050606 0x133c2e18399068e 0x1d6c648806b0b62 0x1cc439a810b8216) (w 0x170c197820b02ba 0x37442b8422b97b6 0x14240d28693186a 0x9463ab87550473))))) (q (q (q (q (w 0x1c92149c06b13bd 0x133c14987270472 0x1ccc10b821304a2 0xc140fc832f0456) (w 0x1d1c00b83070606 0x1cdc00180630b9a 0x23bc12d8eb883f3 0xb14398874101ca)) (q (w 0x42a10bc32b058e 0x82c00185c317b6 0x1cca085c0170e6a 0x133c149810b0096) (w 0x7e41968a3d042e 0x18c3a380170e6e 0x7541d440638e92 0xc8460d85db0217))) (q (q (w 0x1cfc29d82c5058e 0x1d0a0eac5670e86 0x133c33b860f19aa 0x754183873f0e62) (w 0x5840d68e5083ab 0x7e62c88750835b 0x133c09c86790a02 0x87438b81ad0e62)) (q (w 0x1cfc29d82210432 0x1ac16382c50e86 0x159c0ea832b065a 0x5c00180630e8e) (w 0x1b942d341d58e6e 0x133c2c885950cfa 0x1cc460d873b028a 0x1d043a180270e7e)))) (q (q (q (w 0xc0c18382c70642 0x7464c4217860a 0x142434e851d0457 0x14ec3fb821f121a) (w 0x8e63fc886f0eae 0x186392813900c1 0x183c27e81f90cf9 0x14ec4578cd508b6)) (q (w 0x133c3a184d100c2 0xc0c183815d0472 0x1ac10b832f060a 0x1a74115899680c3) (w 0x142448680570432 0xb1c3a087430e7e 0xcac1968a3d058a 0x5c39b81d500c2))) (q (q (w 0x1d2400180630e8e 0x19ac0c18dd880c3 0xc245358819114a 0x1d1c30884230e6e) (w 0x18e2b385cd00c2 0x1cec2a083fb0da9 0x1cfc01385090d26 0x19ac1d681d30e82)) (q (w 0xcac4528183058a 0x1cdc184861114d6 0xc00b80630e8e 0x1b9439d406380c2) (w 0x1cfc01387e1028a 0x19ac1d681d30e86 0xcac4528183058a 0x1cdc184861114d6)))))) (q (q (q (q (q (w 0xc03180170e8e 0x1d3a00bc73900c2 0x1df406f80e512ca 0x266c64a406180d6) (w 0x133c1a481391816 0x347c3dd406380d6 0x74e29a873282bb 0xe344e1415d82ba)) (q (w 0x18c6a2872c83ab 0x5743e481d50f62 0x1d944f884090e76 0x93c3ae838d098a) (w 0x39406f87bb0fa2 0xfe424f415d80d6 0xa2424d89f10236 0x230c27482c50946))) (q (q (w 0xbc399800f06e6 0x3e03580df0a6a 0x131417389f10f3d 0x1dcc43a82c1147a) (w 0x144a0eac06b01be 0x7e639a85210aa6 0x126c10bc3f914d9 0x1cec23184770946)) (q (w 0x37c00781d503f2 0x1d943a9400f80d6 0xff20eac06b03b6 0x347c39f41f98972) (w 0x7e424e838d03a6 0x3c0ea83e50e76 0x39406f80170006 0x1cdc0ae874900d6)))) (q (q (q (w 0x1d62007c003002e 0x27c43b284a3151a 0xad2115c06b07ca 0x80211cc06b1496) (w 0xa2439982390902 0x109432582b9058a 0xfe4221836d0dd6 0x46c06680cb0936)) (q (w 0x218425183a70182 0x1cec2318b1108ee 0x1cdc0ae80e50456 0x3c001801701be) (w 0xed43d4415d80d6 0x8ac03182428457 0x1cec20480031c9e 0x3940ea801707ca))) (q (q (w 0x3c39b815d01be 0x2f1408d8402801f 0x3e007874880c7 0x1e9403580d5005d) (w 0x304066820282bb 0xad41338a8483ab 0x3542e3816d17da 0x87c10e8df48407)) (q (w 0x99210ecee300e6 0x199a115c06b1882 0x2a1a121c11f00fa 0x208c11c84a30572) (w 0x64c3d6423988c6 0x12e449e424f8eee 0x19c1018ac284b7 0x3041f288e3023e))))) (q (q (q (q (w 0x3ad2144c06b023a 0xac4307874703ea 0x237c22d82890a26 0x1ac08e80c107ca) (w 0xa2603587a683eb 0x302c1e28a5d0e4d 0x119422f84fd079a 0x1a441a98a6d08b6)) (q (w 0x47c4b680730e7e 0x8e4561429380d6 0x3b0c10f85da8473 0x21c422f86a902be) (w 0xd4c20686910d0e 0x1f43d487d900e6 0x1ca20afc2970f5a 0x309c614840d13c2))) (q (q (w 0xa4c39f83f9087a 0x31408f801312da 0x1ac2bd84b90a26 0x205c3a3823902be) (w 0x4c06082430a26 0x7d439d80c5023e 0xc3a4811d0456 0x2a3a0afc00f002e)) (q (w 0x30a41ca85790866 0x1f5c28988411176 0x14843d288df129e 0x5c0e3806b07ca) (w 0xc0af811d0182 0x293a007c749001e 0xe5445d415f80d6 0x8ae295800c83eb)))) (q (q (q (w 0x2a3422d84a30829 0x3144024239975a 0xbc4177832b0306 0x1cca121ca6b023a) (w 0x254440c40818102 0xc6c3b142938e6e 0x127434180eb0946 0xe34023809d0196)) (q (w 0x1ac06f80630806 0x1a0c5a089f6858f 0xb2e21180711b62 0xb7650583a10795) (w 0x3425f839b1505 0x57453d42e58eba 0x13944f880d505ca 0x37c1f281530f4a))) (q (q (w 0x32c16e415380d6 0x134c1a9811b02bb 0x39c2b387b10f76 0x46c4ea8ebe85cb) (w 0x1eec269862f14da 0x145c2bb83f90f62 0x3a406f82e50a26 0x198c07281530e76)) (q (w 0xe3403142e580d6 0xb9425d8ca500c7 0x1cec06f87bb0eba 0xb9633180e502a6) (w 0xba620184d30f51 0x97c5e481cb0289 0x32c002868f0d7a 0xb14535818305d2))))))))) (q (q (q (q (q (q (q (q (w 0x3a414b83090656 0x54c172873b01ce 0x1cfa12fc66301ca 0x1fec35842e98806) (w 0xcac15c818305d2 0x1edc25d824485e3 0x1a2a122c40310ea 0x35ac0b282671aaa)) (q (w 0x30406582b50566 0x1ccc62082f1048a 0xae453581830c0e 0x1ac184832b058a) (w 0x54c39d82e504be 0x5c331800301ca 0x1cca0a9c00f0e6e 0x151c101838d1a3a))) (q (q (w 0x31ec544834d0a26 0x253c470845911ce 0x47406087a511c6 0x59603583e50cc6) (w 0x1cea122c06b1d69 0xc240a981650486 0x5c00182970e6e 0x28c6fb4017801e)) (q (w 0x1a320a9c2a30242 0xa8c18c80a314fa 0x5c14941658656 0x1cea007c739001e) (w 0x12ec49e849d00c6 0x1df406f80e50e9e 0x253c32a401780d6 0x3a031c06b07ca)))) (q (q (q (w 0xc39f424393b6 0x302c22d850484bf 0x126c1fc8409088a 0x1cec09280df022a) (w 0x45603584bb0176 0xfe428284f5092d 0x12ec223844908b6 0x116c10b426780d6)) (q (w 0xf341c68505092e 0x99c08c8a0b178a 0x2ec39d812506a6 0x2c0c12f806b0976) (w 0x11aa007c00f0486 0xf1c2594119883e 0x87c19742178dda 0xddc50689a88487))) (q (q (w 0x97e357834306de 0x6ca121c2bf0485 0x34c18841b380f2 0x206429c8af081a7) (w 0x99e1848a0d173a 0xa4e2628e510eb1 0xf22159ca030939 0x113c3e542e587ae)) (q (w 0xb462fb82d085e3 0xd141a38475106d 0x1f41698742861f 0xc4626d80970e66) (w 0x210423a85591b21 0x7040eb82d48633 0x39443aa41c189f6 0x834181825083af))))) (q (q (q (q (w 0x26e419587070426 0x11d42ac865f0572 0x198c2e684c51082 0x310427c81c10e66) (w 0x342128c06b001e 0x12741c68d1d0036 0x2ea406f80e901ce 0xa5c21d82511472)) (q (w 0x3104399807d0e6e 0x3afc274425180d6 0x225a18ec4a30637 0xe345e287b502c6) (w 0x1a1c354831d093a 0x39c065821313aa 0x26e41e380df01d2 0x94439d8a391752))) (q (q (w 0x3104399807d0382 0x1ac39b84f9052e 0x1014237898884a3 0x11d4455433f80d6) (w 0x30413087888687 0x28e45d480e901ce 0x10ec2ba85350e66 0x9861888737052e)) (q (w 0x12620b7c16f0f79 0x30fc1c6814f0d2a 0x5bc1a98bc505ba 0x37c1d5831b0946) (w 0x47c06080c50196 0xb7603583c70242 0xf0418d8a990d21 0x1cc03c84eb079e)))) (q (q (q (w 0x1aac08d8048868f 0xd821a4c7bd0612 0x2a6434883639d7e 0xd1c1a483531466) (w 0xb7616e807900e6 0x128c1a3ca7f1789 0x1cea0b7c31b02de 0x1cdc128826105ba)) (q (w 0x13140eb42518622 0x3cc02c811083af 0x3ce16b881480b3 0x1d5a02cc0590285) (w 0x183c2848677098a 0xcac17385fd0bfe 0x238c3fa83f90572 0x48408f8e510182))) (q (q (w 0x446035850b0ffe 0x16a0a1c4a31d51 0x14243938d4700b2 0x19dc1fc860f0bf2) (w 0x1ac285814d0f9a 0x116c57380bf001a 0x19c0a18743175a 0x2342ba81490222)) (q (w 0xc4412887370e7e 0x16600780f30ffe 0x1efc22d8a47187d 0x16e0358a8d09d2) (w 0xd440c28287105d 0x206425281ff0bf2 0x142461f8c8314d6 0x2eb205fc7bf0f96)))))) (q (q (q (q (q (w 0x16c05f83d713ea 0x182c29583f9029e 0x484060800d11c6 0x1ffc2ba84f9078e) (w 0x35ac35a405b80d6 0x7fc02481830446 0x14241848a6b1032 0x1d2205fc7bf0f96)) (q (w 0x2eb422d874104ce 0x8ac04680bf07ae 0x1ffc02c805b00f2 0x1cfc2ba84f903c6) (w 0x3c18882510e6e 0x1ccc03e86ce80b3 0x166128873700b2 0xd8a02dc9ad0241))) (q (q (w 0x48408f80cb0756 0xf3c3ef40bf878e 0x2a641bc836301fa 0xe2c3ef40f386a6) (w 0x3ce1a980f307ae 0x1a44079862f06c5 0x2a6405f807900e6 0x16439d873f06a6)) (q (w 0x16618882510e6e 0x2fe2ad850b0a25 0x128c22d80950511 0x4143778c6681e7) (w 0x2a2406a84f70a26 0x126c3d2895309aa 0xf9405f840701a6 0x8e4079411180d6)))) (q (q (q (w 0x3ce1f28bad151a 0xc2408880df0091 0x2fc07987870f96 0x14d418883e501a6) (w 0xfd205fc00f00b2 0x2eb2062ca33018a 0x15541a98403090e 0x1272069c7830f0e)) (q (w 0x37c178838d0526 0x1ac02d811f178e 0xd4c06284028223 0x2a3425184350692) (w 0x4443a183d7175a 0xc4405f873b01a6 0x2fe00780590a6a 0x1f474b8dc90f49))) (q (q (w 0x12bc0eb8676818b 0x44418e83468223 0xeac0b7806b078e 0x2ea41e380df0196) (w 0x1cdc062873b1472 0x2fc399806b00fa 0x16602c8311001e 0xf9425785f71c91)) (q (w 0x16439e40bf80d6 0x4460a9811c80b3 0x1424015805703b9 0x319444b872680af) (w 0x115c58a8a9c8287 0x12741c68d1d069a 0x10ac0a18a9b0632 0x1f410580df0182))))) (q (q (q (q (w 0x2342b18a391752 0x14d439981c100d6 0xe2a0a1c4f90e6e 0x27f43488055079e) (w 0x118454c844900e6 0x33458089930366 0x1e0c3b5836106a6 0x95c06684e080ab)) (q (w 0x1cec02a87350293 0x3c02c84db0286 0x2afc0e5832c8287 0x320c1c88155199a) (w 0x14e413d88fb0ad6 0x16d42f7814d0b22 0x170c11b823111a2 0x62a0a9ca9b03c6))) (q (q (w 0x158c5d4821300f6 0x1ccc03e8159174e 0x1c7c3c288f502a6 0x1dac1a5808d147e) (w 0x13e42e6863d0f06 0xaec35b407b867e 0x14240ff818302a7 0x1c943938a6b1032)) (q (w 0x12443e241558e5e 0xac0d081dc82df 0xae3de88fb0a12 0x2f240c181cb02a5) (w 0x5bc0158a6b1032 0x55411b88d10b22 0xd2c51f873504ae 0x78c27c85cd0c7a)))) (q (q (q (w 0x12943b1402b8b86 0x1ed43e28dc10612 0x5565e487bc82a7 0x360c0a981a5174e) (w 0x3a439a82570652 0x1ccc51c8ba900fa 0xe7c03d808d0056 0xd0c19f834b147e)) (q (w 0xc34348402b89f2 0x3afc54c80cb0756 0xd841a9862f0d56 0x1540a487730ef6) (w 0x50c01580558e76 0xae02c800f09b6 0x60203dca710659 0xd2a065c02b01f6))) (q (q (w 0x1ac4f64143885e 0x11d40fa8a9c82a7 0x17fc30783f902a6 0x1ac283847d0bf6) (w 0x8741d5811e82a7 0x12cc376818b8366 0x1d0c5d68a8d083e 0x28ac4208a0f073e)) (q (w 0x54c02986630b92 0x29fc1ad415384ae 0x37c07480e70526 0x158c51c807d0432) (w 0x10ec28c81530e66 0xc146fa415380d6 0xb4c5d880e900ee 0x1cd20e0c2430d86))))))) (q (q (q (q (q (q (w 0xac02c80cb02a6 0x52439b40cb801e 0x164065873b0e6a 0x107c1e386ea8197) (w 0x1d0c5d68a8d043a 0x50c1b581b300a6 0x3c33185c712e6 0x32ec4628b788287)) (q (w 0x158c51c82191ad6 0x107c10b41538366 0x2a3410e818b03af 0x7d60d98053175a) (w 0x1edc3df80570b45 0x54c399814303ea 0x3c27c86630c7a 0x50e45a85fa80af))) (q (q (w 0xac39a80570e6d 0x2d5202bc0cb00b2 0x14b410481bd0b0a 0x114c4c2845100ce) (w 0x32e035847d02be 0xf454483f10121 0x19c056849b12a6 0x34207815f08a6)) (q (w 0x1cd201ec06b0a56 0x1624418409180b2 0x305423e85c50196 0x1ccc3a684a30416) (w 0x399c22d8a8d00f6 0x1e1c2aa80fb0e3e 0x146431e878d1232 0x2b6035808d08fa)))) (q (q (q (w 0x304292865d14a5 0x32e035845308a2 0x2a7427483950a51 0x183c1fc80cb08b6) (w 0x141c12b85fb0bfe 0x2b6056806b08fa 0x1e1450683770a95 0x97c51586f9007a)) (q (w 0x12942e48c3b02e2 0x116c1218a8d0e66 0x155407d871f0c5e 0x18f43c689190f0e) (w 0xac02b80ad0a32 0xf6048800f011a 0x2a2433283090269 0x7d2065c7590f96))) (q (q (w 0x171451580cb0926 0x812065c0530ace 0x108415f82bb0396 0xc2440c8bc9118e) (w 0x95c0d987cb1dc6 0x7d4133816e81f7 0x2eb422d83d714e6 0x2b401e80cb01f6)) (q (w 0x3c01580570122 0x4441378ebe807b 0x1554733862f00f6 0x524066878d0f0e) (w 0x1cec39a80cd084e 0x3c31e8519007a 0xf602b802b00b2 0x4641b5833f0c19))))) (q (q (q (q (w 0x1e1c317845b151a 0x10ec31e878d1232 0x7d413384928123 0x3ec1eb8bad08b6) (w 0x154048c7350122 0x3c0158057007a 0x233424d402b80b2 0x334a01ec06b0e02)) (q (w 0x5fc52a40559752 0x2b6035805480af 0x49c27f40cb8326 0x44065873481f7) (w 0x44606f881e8197 0x3ee035813d01f5 0x12ca093c0cb0e79 0x40c5d68a8d083e))) (q (q (w 0x1ff40a881cf044a 0xd6c1c98da5112e 0x3a436f86ed0d6a 0xf1c72883ab1ad6) (w 0x2340c0807d1472 0x33428c831f04ae 0x1cec39b80c90186 0xc2a093c127019a)) (q (w 0x17240a78207048e 0x1e40738733054e 0x4745d4806700da 0x1cdc28c82570242) (w 0x25c1324079824e 0x1cec03c87a501be 0x1e605680c1019a 0xa9a056c463084d)))) (q (q (q (w 0x95c68380e700ae 0x1ac093805480af 0x1cf4172874280ab 0x116456c834d044e) (w 0xf94168830f009e 0x3042c380cd0e76 0x2f8c399807d0196 0x13e035805500f2)) (q (w 0x1e043d98b051869 0x1f4027812080ab 0x1f3c0358be30e66 0x1e636282cc809f) (w 0x32e0d289dd0ae1 0xcea093c96f0e61 0x53209ac125140a 0x52616d82d907aa))) (q (q (w 0x16f20a9c20b0665 0x5c603580fb1b2a 0x1cec066812514ed 0x6f600887350176) (w 0x1ac280893507e5 0x13a102c9e303eb 0x28a20dec737037a 0xeac0ce868f0dea)) (q (w 0x369421082ed01ce 0x81e0ab8257118e 0xf84104c117134d 0xae40928153040e) (w 0xdf412b80cd0546 0x4439a80bb0e76 0x35ac0c389b482a7 0x8440ab8917050a)))))) (q (q (q (q (q (w 0x3a40f7889702fa 0x69405d873b022e 0xe3c22e86a082fb 0xfe402a834f176a) (w 0x1b9c250850d1dc2 0x35ac1d5838d0dea 0x39c44b81570196 0x33406f811701d2)) (q (w 0x1ac05d873b0e82 0x2ec39d80cd17d2 0x13140be8a8080ab 0x55c065838d093a) (w 0x45c07480e7112e 0x2fa4065c06b01be 0x6f4066851900aa 0x2ec39d87410e66))) (q (q (w 0x156008804f0e6a 0x7ca0c3c06b0565 0x29640a782a705d6 0x45c0c383950696) (w 0x1cec2e280cd01be 0x1ccc0668be90176 0x61e05d873b0872 0x9041fc8c511769)) (q (w 0x29640a782a70492 0x61c3f789730696 0x2ec39d8735019a 0x13c37d85c50872) (w 0x15600881bd00aa 0x1520c3cd250545 0x15639b84db012e 0x31c43a1817d1059)))) (q (q (q (w 0x3340928e6101be 0x25e39980bb0e76 0x1d245f481031591 0x1bc425c84bb0e86) (w 0x1ccc0de80cd012e 0x1cd405d873b00aa 0x15204bc011009e 0x34dc4b8417d8e2a)) (q (w 0x25e0be8096840f 0x305401e849512f5 0x171421c84bb18e2 0x2494313403d80d6) (w 0xf44b8817101f6 0x494008809718c2 0x1540de804f0176 0x1cdc03589d300d6))) (q (q (w 0x178c6b8877a807b 0x13e47b87750eee 0x36640ac80e10f79 0x69402782570d86) (w 0x1644721874a809f 0x1dcc03e88fb1ca2 0x75a02ac1a50022 0xca42368a8d00fa)) (q (w 0x3a45ca8cbb02b2 0x95c3618d9901ca 0x13c33181a500aa 0x13e008803d0e82) (w 0x1cd40a9815906f9 0x15600880bb0e76 0x37c107404f809e 0x54e08187bc812f))))) (q (q (q (q (w 0x8541088917054d 0x3a40a9890102b2 0x18645cc807882fb 0x228c3e58db1015a) (w 0x4418f817d0f5a 0x39c0668741034a 0x1ccc58080771326 0x390c328849c80f3)) (q (w 0x245a0bec06b098a 0xa9c5dd82150422 0x5f43aa890102b2 0x37c074807700f2) (w 0x3344c98b0112de 0x1cec3a081a50f9e 0x144c399804f0a42 0x1eda03cc03d0022))) (q (q (w 0x3494152415382a6 0x54c48081590416 0x54e0088735024a 0x69408b8ba70195) (w 0x1cd4066815317d2 0x44290873b00f2 0x13c3a0803d0a26 0xf439f404f8e66)) (q (w 0x17ec20e840080f3 0x1e428480cb8bfe 0x33406483ab0dce 0x23ea0a9c25701ce) (w 0x17ec69685970342 0x5434780570a12 0x54c0908d07054e 0x95c07380e903c6)))) (q (q (q (w 0x1b8c494800480af 0x262c307841d0802 0x14240ff85ff0bf6 0x15c3db87cb1026) (w 0x39c074803d04ae 0x54e066840280af 0x15c290873b00f2 0x13c3a085130022)) (q (w 0x2a3202bc03d0f9e 0x215406541a19a92 0xbcc0d480050dc6 0x1cec008852104ae) (w 0x68634881a0837b 0x47406180c90379 0x144c02b81bd9326 0x15e01e87cf0e82))) (q (q (w 0x8bc2fe863910fd 0x1f8c3078c4d0b72 0x301424e86770766 0x131472182eb07f2) (w 0x1edc43a817d0eca 0x37c01e85130022 0x22b424d41d780d6 0x95c28485ff07f2)) (q (w 0x54c39d421180d6 0x37c00882110a42 0x17f431c82de82a7 0x31340a5814718ae) (w 0x12741d985b90c1e 0x390c17583f90cee 0x2eec0be8765098a 0x144c00881d702a6)))))))) (q (q (q (q (q (w 0x51e03580df007a 0x6a400286e30195 0x264c12b82f30a12 0x1608e80c90186) (w 0x1f3c02b81470379 0x1cf43a0803d0a26 0xc7c0a44057809e 0xfb43a38147826a)) (q (w 0x2ec39d81350572 0x15c39e873f0e86 0x142c027c03d009e 0xe4c5e1874280af) (w 0x3241e383ab0dbe 0x2ea42b380e90236 0x28e402b8733009e 0x2ea2027c0570e66))) (q (q (w 0x28e409ac0df03aa 0x13e027873c8293 0x1f3a0a9c469087d 0x154399404f809e) (w 0x5641ae8ba680ab 0x33408b80790353 0x15c39987350e76 0x1e6008804f0176)) (q (w 0x1e40dec0cd17d1 0x2ec39d80570e66 0x13e008804f0e6a 0x1cec06681170351) (w 0x132c39d40578176 0x73c69140798176 0x143c46c893f122e 0xa9c15288c90496)))) (q (q (q (w 0x1dc038873f02b2 0x1ac620804e8353 0x3840be87bc839f 0x37c6cc815910ea) (w 0xf40d286c304ae 0x1f3c3998a39026a 0xa9a09ac741039e 0x4d20e7c121191e)) (q (w 0x61a09ac04f0baa 0x1cec0668125046a 0x15400887350176 0x4d4008873504ae) (w 0x4947374055809e 0x89428681fe830f 0xeac3de86b50dea 0x5440ab817d1ad6))) (q (q (w 0x15c0f7889710ea 0x1cd418f80df022e 0x2fa401e8011034a 0x17343a081870e66) (w 0x2ec39d80cd009e 0x4d409780110e6a 0x3144764404f80aa 0x1cec06681470e7e)) (q (w 0x4be00887350176 0x4439a80570e7d 0x4d401e812f0e66 0x3340d4812282fb) (w 0x4439a80bb0e76 0x159c097873302fa 0x4d401e8055009e 0x43a027c7370e7a))))) (w 0x1e1c54684a301a6 0x2ac06b01be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136354945564858),(2,34760565381055563520278554),(7,16644571322),(8,1581239),(11,4766923387911123014515915661508635),(15,1121499123834839191),(16,76171181937653916469952544),(17,71939720181063231424790663),(18,1843415),(19,15101255872),(20,1139547610023633080),(21,67706930285876297370968096),(23,8486502173637977514081),(25,62871559003791606865297543),(27,524949448326762066995364200593),(28,9335174026812032729202),(29,75264524664630714949877934),(30,15503728826),(36,6751801097942783492122),(37,79169199677487),(38,1499200),(39,15033966778),(40,9187491980680044454033),(41,292766415063351325),(42,594280738954312632236805193755),(43,3800295021801906642971),(44,8265006138417197096992),(45,508960090045546510),(46,297139765567851497672801648684),(47,131956428898385),(48,626455695180450689506892840987),(49,8671005666267272233074),(52,123315045795676741641707613),(53,223),(55,139104395567159),(58,19647221541273840300335122),(60,37783396483986388672765985),(61,297139765346468063435406311456),(64,79724190687278),(65,1013416031379906705),(68,20605468108577185647626643623637221408),(69,139102583791803),(70,118204009807889),(71,15033663521),(72,2810232856133817152961550320437578520609693728),(74,118761685311602),(75,117659959255072),(76,128657760149651),(84,9187564043225508806832),(85,9187564039927510597789),(86,544988887064510486),(88,34758831188952601950822447),(90,124259243548786),(92,4868347812305061599175295669592096),(93,1761313),(94,69520318645993723625136175),(95,1139547610359193714),(98,118205150781472),(101,12470516961666646032402),(104,3173083187703512645638),(108,9187559540176308592697),(109,14362787991),(110,129207717478605),(112,4612167936026800963631),(113,224852074258438),(117,2139948428184489377798),(118,1121499123834781831),(120,1017931725500735602),(121,7932757539920450166816),(125,123709555220625),(127,4612231017206433161243),(128,9335169528161147633857),(129,4612194984013112729647),(130,124259243802738),(131,4612122903327518466074),(132,284758549830683712087677796358),(133,37480722275687667914407976),(134,1837537375564865568),(136,123708011421723),(137,9298240006267967332527),(138,8301741978033039089691),(140,4427637461389677264968),(147,85765866651670),(153,105563586428961),(161,1139531659722113074),(162,222104838832168),(163,1121519465471008801),(164,62675854155808),(169,544997683828957216),(170,76170812597398444479758378),(174,262474421378404430624191561742),(175,945818050664595470),(176,35738087669789),(178,170161290346355208695832833746378959314966),(179,3367159800997658825167833433112591),(180,282267860410764114538807771142),(181,136904366006386),(183,5111746610819134821233990375424032),(184,1121520015226699921),(185,67103500078485134052352042),(186,71939646596776408078753966),(187,614090803521236679888703750240),(188,589328980236372976143908847750),(192,1892398),(195,132504104591393),(196,596759038323855109586009981073),(197,15089945594790393864224),(199,8486511128607275089942),(200,2434166482140455973135272902737926),(201,15099944983),(203,15100985367),(204,1062978719843836079),(208,309519165554741809065184280582),(209,463903200903553035),(213,17531121683048928624328710),(214,2150096368025758672263366442221597),(216,102815948431406),(217,3691249671),(221,76473708756678421083684979),(222,47832447180826),(224,284760365137937574689891541024),(225,70730351765690523074257011),(227,14362787863),(228,74962256289212361784475745),(231,71937580309144556372492310),(232,1058448728715903022),(233,1974318),(236,579418808948415062281202778248),(237,139103322128538),(238,20605468108578696989517223633793507372),(240,19940691821694616254324426744403427366),(250,8855450586256713711760),(252,139103052759068),(255,563008783870550061),(256,9150666030035837517881),(257,71032324826566107727978610),(258,8855450577457667768353),(259,869290946088632353),(260,2250768515762013610011),(263,117659958247450),(269,72544035498885957049204750),(276,6457139642003507781767),(278,1053945129088679983),(284,8670938051243120795680),(285,32342381623869034075447302),(286,105564994994208),(288,124258908258418),(289,508942495712092192),(290,8486470663287348846742),(295,1080963973644025879),(297,2515303550009019421672902249234470),(301,1139539913442254962),(308,102816485367922),(309,85765866774560),(310,100065222246415),(312,279803768761040289506057920541),(313,950361788171845811),(314,819754100241612915),(315,1135033558256771143),(316,1053966022158647410),(325,1967601727243875079545743024062493),(328,3800421137985172791318),(330,1121528813869211697),(340,9335065914029274144883),(342,4543735173392142206636051317997704),(344,134155586953330),(355,309519468007625213746029527067),(356,1121502422168338478),(357,309521582225676827615438168070),(359,9150404794865010008096),(360,1139547610426302578),(362,139104396075184),(368,224854087565334),(372,1035890592296730646),(379,44535254351898),(384,9335174029558597247157),(404,1842004686878801930),(408,9298023790046486437952),(414,8191318250108308570227),(428,2170472869535577772188658445910034),(431,76171477238698530349047922),(434,37481165029084381049528352),(435,9298239982617259008032),(436,1121499123901980838),(445,8191349782456284315798),(446,517961789863288870),(447,74961886858875548511502358),(448,1135044009322422387),(450,8855301925677031489550),(452,34760786755519438991843360),(472,463901001410535441),(476,435806883542358030672054009992),(478,9335137992516717666508),(483,53331481591822),(489,34156065577780994516901920),(492,8634089654070711394419),(497,9335174030110903509197),(498,14430134386),(499,72544293987523164351414387),(516,14295916658),(520,1035927976699158551),(521,14161174642),(528,32989308665867),(529,563016478237302816),(531,436897548205293590),(534,131947905613856),(535,16980582613),(536,8892402627797499715784),(538,139104932823154),(539,1053874751619325966),(549,37783396492999086157078557),(568,842271545871089778),(574,15705333875),(578,134705409581170),(580,70730536237639808068935794),(584,309519770349661499355042267168),(595,1837521980522823709),(599,139104933027954),(609,139104664330354),(611,134704335839346),(612,309521281802300121991927521312),(614,9187491980683265704093),(620,72544183090809514525769742),(621,1974503),(627,517972787932028935),(632,139104932995265),(633,1080969470195408960),(636,15436898419),(637,1139543212648317098),(647,4206335084793312657414),(648,9298280537014675341427),(650,1017928977057505394),(656,1017931725769457778),(659,1121523865665241272),(670,508966138433773641),(672,544999333499256905),(678,15053083657681976754216),(683,2213875032562933694490),(685,1139547610090717298),(686,1085498914386649202),(687,120960708993171),(688,16980517069),(689,35737349513248),(699,9298276030116244635762),(702,15906463915),(703,1121520016703463538),(704,9150593984531796860960),(709,1053964371145973907),(710,1139534964968824946),(717,58830448975883),(719,33853944816841031007174696),(724,124259646742642),(726,9298276029016866521177),(727,1925351),(744,136902151069856),(745,1139532765072941213),(746,1974507),(751,1139544861915750605),(756,55310754540297489769226254),(757,32038784983802034270830602),(760,626472924403049035414726246582),(768,8191345278307035332723),(769,1058469621853167731),(770,1121520016837656691),(772,124259243827314),(773,6863013045421294633075),(774,623997044287575771271648575603),(780,31339235852329),(781,128658296430691),(782,123709823778976),(784,37480832969660159670714408),(786,1121520564580032626),(788,75263971167721363864731762),(790,842269347921576050),(791,68725986926624),(794,1139547061005746291),(795,102816284008587),(796,1139547610090455154),(799,106115020251312),(807,76473192180279369501606003),(812,1035927975759634514),(816,9298239943588489093232),(819,1925166),(820,563016481593196636),(824,29319882620920668424167447),(825,579425458483194323611368767535),(831,238),(832,5963280979563838061115823297224710),(833,213856219643910),(834,563016481592983602),(836,76473708756678420748140659),(837,213308745809960),(839,222652312666118),(840,224851335921670),(841,224853617901608),(842,7785363769252576936051),(843,9335174030110903435433),(845,33852284366665173325643792),(847,76473708756678420748181619),(849,3186983),(850,1139547609419415666),(851,3186987),(856,262461424392744853085664690216),(857,1346604327673872390),(859,33851841631294956146851856),(860,9298280536463375671411),(861,3186995),(865,4243233054552609906714),(867,463924643527843887),(868,1139547610493157490),(869,28110587807869520008265734),(870,4169256927073422016534),(874,224306009833544),(877,3318099),(878,123158188490785),(880,3187027),(884,136902151184556),(888,8634089657371460771954),(896,8338874179505261527154),(901,1135012671697158205),(902,106114483224721),(904,121502545149984),(912,13623754822),(917,4612203994514123972650),(930,118207097659506),(946,1139532765609566362),(948,8191264180520675377184),(967,1035945574924869696),(978,118207835979890),(983,123707608793245),(988,1035951072483262497),(992,8191318250110523105395),(995,139102986526891),(998,1053964373361049739),(1001,139104932954226),(1004,9150621011627119288416),(1005,4612122915423958523936),(1006,1117015867454554321),(1012,119311240405195),(1014,1085463728604979335),(1016,463901001410535466),(1017,6899775906637048275042),(1019,508942495779250208),(1027,544971292731129894),(1028,562985691509096496),(1030,5369282607),(1031,10133700634),(1032,1139543209829310579),(1033,623996742056138889702935494706),(1036,562985691509096480),(1037,220455571390504),(1038,4464630041924447559767),(1039,123708011421850),(1042,842269349062525062),(1043,100616656707630),(1054,106114617548960),(1057,106113610686510),(1059,8634112177563386011744),(1060,819734302857363482),(1061,136352395329696),(1062,842269348861263986),(1064,72542633564303475236790304),(1065,102816619585650),(1066,126451555590243),(1067,70730351765679526212878451),(1068,842273747645841542),(1069,842273197957398643),(1070,4427506839406015512616),(1071,1139547610493419634),(1073,1080995317913796655),(1074,1103481976277581939),(1075,117659958370336),(1077,76473745650164371560136818),(1078,562985690770702365),(1079,8486340029205837258813),(1081,74962256289190363632361504),(1083,1135041810433212531),(1084,126449743486998),(1088,292764765259038737),(1089,102816619380850),(1090,842273197487636595),(1091,1053964372689502346),(1092,102816619380883),(1094,102816753819802),(1097,1918659564040838266886),(1098,32340684347767820887670790),(1102,76170591776977940905164954),(1104,869297543158382706),(1106,563016481593065532),(1107,463924642386993199),(1108,563013732344274973),(1110,121503618965536),(1112,16175194158),(1113,1139540455680909344),(1116,76473745564587181741637746),(1118,118211057508499),(1119,102816485163122),(1120,102816485294194),(1121,9334597490184164933664),(1122,117268202845092329975832614),(1124,391845606865551379),(1127,139102986346675),(1129,2398324453952643661847),(1130,71031291772857637833588850),(1133,8486502191785355919569),(1136,8486502191235264069775),(1137,8486502191235264069766),(1138,950359589014364275),(1139,623996741539576004203577925746),(1141,129205167022126),(1142,123709890961623),(1144,999917328870465671),(1145,1053960520640577650),(1146,8634112156672665083962),(1147,8634112154473641828406),(1148,134704738697353),(1149,517973337956999210),(1150,136904298930380),(1151,70730646787462470421659686),(1152,3948067134974747607087),(1154,15101305032),(1155,8634112159971199967296),(1156,4612194984015327404061),(1157,9187577558973267247304),(1158,4464630041924447559718),(1160,594266230294982288491611168822),(1161,579425458704555252495883436079),(1162,120897157294488381219569714),(1167,1013431976445845649),(1170,9150598492536249622688),(1173,869297542956982386),(1175,128656887865482),(1176,9335043393282626437235),(1178,1013431976714641568),(1179,17531416866987303042629638),(1181,126447528566823),(1189,72542633564357355064721440),(1190,105560699953194),(1193,122059885224090),(1194,8855301948774091194415),(1195,12886081569),(1196,8302034753246612430993),(1197,563016481593032760),(1198,1053964373361049804),(1199,562985691307573277),(1201,8855450587357031080093),(1203,563012083009732682),(1206,2147696657),(1208,10470162465),(1210,62129655578721),(1211,1085494517279621265),(1212,66526963638304),(1214,563003285641101341),(1215,623994323983120713863026966602),(1216,869291496448458889),(1218,999917878962176135),(1219,62870636635062723996123271),(1221,289709102242615255323354742794),(1222,1121520017039089872),(1223,264938815628590130272194052114),(1224,8855491060922825105507),(1225,47832447057946),(1226,1067476821644869837),(1227,544997684231815238),(1228,131945757810735),(1230,14026358798),(1231,138548129792015),(1233,1139547610023592096),(1234,1013416029835452470),(1236,1486246156517867590),(1240,1058467972317143179),(1242,47832514355250),(1244,2398342468351690014734),(1245,9297667955645594591264),(1246,132503232192657),(1247,15033565217),(1248,56628540211247),(1252,806213060897169490),(1254,1085473625417875628),(1261,15033958433),(1265,123709890363425),(1272,999920077984972914),(1273,999920077649879245),(1276,76167639590781281487814672),(1284,309517956997911143298609086504),(1289,1139547610761756872),(1292,1008911882129981473),(1293,139103053611165),(1294,136354476007629),(1299,132504104468625),(1302,1135030264285593633),(1303,34759015656392788417978390),(1308,3154378778),(1309,1378133375638200343),(1310,544971293066715168),(1311,132506923581645),(1312,74961665957369359715942550),(1313,132504104665134),(1318,4612231017211802509404),(1325,12550815901),(1327,98410049232918),(1328,307043890308155370335036063782),(1329,752164366870962246),(1332,8892344075504718610592),(1333,562985691509030944),(1334,56630755123282),(1337,62126769430560),(1340,1085491220020125856),(1344,1080987066341130273),(1350,62128917282848),(1352,1139544862318362829),(1354,34759015656392787813941270),(1357,132505379938449),(1358,136903762043084),(1359,792727004046802990),(1360,132503030603822),(1368,139104932823221),(1372,75264524642109965081100456),(1382,842273747646120104),(1385,16040943662),(1393,100065692762251),(1396,112434676557185976996888658),(1397,968374537145081902),(1399,1121530462131069129),(1404,9335169523761758757043),(1407,544992186337779753),(1408,47832447057934),(1409,12886179873),(1421,1117012018962530509),(1425,132504104632497),(1427,1121502421832769696),(1428,9150638968851158327395),(1437,563000535318700064),(1438,1747432393037717551),(1440,1819489987075645487),(1441,12550750365),(1449,12550750355),(1461,292760367212527630),(1463,102816082509963),(1466,31131758528153741401669642),(1467,8855274904080005603375),(1468,517946396499173414),(1470,132504104665261),(1476,131956429496412),(1482,8486511180284925698087),(1489,62129387085872),(1491,463901001343385614),(1492,3154378774),(1493,463901001410535438),(1494,62128917250080),(1495,1139543212648112304),(1496,508942496047685664),(1498,48384350765111),(1499,9596829722),(1505,62128917135374),(1509,8781492448984833540251),(1512,508942496047759407),(1524,3154329622),(1534,1139544862251368620),(1537,1121502421430042769),(1539,8191327264458147283090),(1541,123709286916241),(1557,139104932954293),(1562,486447590205251631),(1565,1121523315976298665),(1567,517972787932479526),(1571,136354474958935),(1572,56628540203050),(1575,131955691233424),(1576,136354475982937),(1578,8597218688323234226386),(1586,8486322008206566809616),(1591,837769596718465051),(1596,1135030261869674529),(1598,8486367065094702358570),(1601,517972787999858726),(1609,101167351849095),(1613,6510313489),(1618,123709823729818),(1624,16980476129),(1625,9298240005718076661856),(1629,8855473083357954695207),(1632,8855473083357954695210),(1634,797231149201416239),(1639,9150404784419448447030),(1646,999920077112828061),(1657,132504104607790),(1659,1058470170803429546),(1661,122059884806219),(1664,1949911),(1667,517946396499173398),(1670,16040878126),(1671,76171477301731878473834528),(1672,12214525975),(1678,4966629423),(1680,47832514355238),(1681,151044402599570505968350543878),(1689,544971292731113504),(1691,106114617442449),(1692,123708011569297),(1698,62129319895057),(1711,307042983687456023622700843014),(1718,1121530463808970936),(1728,563003285104230429),(1729,213858702778378),(1733,134704335314994),(1734,123709823795354),(1737,108807751488354105707266086),(1740,2029367053930761338907),(1741,136189122091238943172161781766),(1742,16624648692778191305195530),(1743,2176950012070290743302),(1744,136902151151776),(1746,481918149437308975),(1749,9187491980683266064544),(1750,2515315931222764106895402796941352),(1752,222654258888719),(1769,517972787932512298),(1770,123314861323729655803740198),(1773,4612194960923368480800),(1775,15052975560844150145052),(1777,101167352037399),(1782,869293695404605585),(1783,6899911046515867697290),(1786,1318502717786347765770225310580742),(1787,261224173362364431),(1795,2147663889),(1802,10402258976),(1805,25390246441301327309316143),(1809,32038674240282247750041606),(1810,67706930285898837292154912),(1813,14905478146905801613352),(1822,139104395993293),(1825,16980476061),(1832,32437740740622),(1835,1139544862251368629),(1837,8855491099955487432747),(1843,563012082338103325),(1844,123155772473377),(1845,837755302261776400),(1847,132504104591520),(1851,136902151151792),(1853,1139542662824951925),(1856,1139547611030438069),(1857,1080990361923018823),(1866,9298239962829606887517),(1869,1139540460647653546),(1871,1121502421430018193),(1878,1842002486312017934),(1887,1837521980254511180),(1888,74961887138098175719964726),(1890,106114953076896),(1891,9298212957725321977899),(1892,56630755123222),(1893,563009333223759931),(1895,1053947876390813729),(1899,508942495175229478),(1907,12953518129),(1908,106114885968032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546432 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x422069c72b14c1 0x42609082a700ee 0x964126835901a5 0x19cc15388ff0a7e) (w 0x1e143b5878302b2 0x56403b816881a7 0x72c711410f807e 0x46c5d38bab008a)) (q (w 0x2f0a097c0c30192 0x1ce039811f008e 0x43e08e810f0241 0x1cd409ac193009d) (w 0x18c39d41698022 0x1c62031c0c11a22 0xae419b813b1c0e 0x95c0e78d070466))) (q (q (w 0x171c39a811d01ca 0x13c0088ba90e66 0x6a6174873a82fb 0x2ea439985c71a02) (w 0x1cdc0b4817d007a 0x5f60c9811c82d3 0x1c7a0c4c3ef0311 0x3b246a2845b01f6)) (q (w 0x33402787830f0e 0x4405d87350e76 0x116c43c41cf807a 0x33402780fb03ab) (w 0x4405d87350e76 0x278c27f41d7807a 0x812108c06b024a 0x116c22283f901ba)))) (q (q (q (w 0x49402781d70422 0x2ec39a873b019a 0x1d5206ec01102d2 0x37c0728057103e) (w 0x334027807d0246 0x2ec0e787350e76 0x5a202bc03d0022 0x1ac0c44187830e)) (q (w 0x25c408881228313 0x61c399818900fa 0x49402780dd0b7e 0x1cd405d873b019a) (w 0x8a06ec01102d2 0x4f41198179107a 0x381c090871f00ce 0x37401e876b026a))) (q (q (w 0x472011c04f0022 0x13c39a81350222 0x4d409341118022 0x44401180110e6a) (w 0x34dc4f981f48047 0x140422d8bb507f2 0x81a093c06b09fe 0x1cec39a81270976)) (q (w 0x13c01181250176 0x4d45d440238022 0x4439a80230e66 0x8e011873300ae) (w 0x4840368d391cd5 0x8c2e5804f023a 0x15e088803d01ba 0x20c22d82b91d81))))) (q (q (q (q (w 0x394413680fb02e2 0x1dac3bb874b134a 0x13c0888057026a 0x37401185cb0022) (w 0xfe432c4057807a 0x13fc077845b0e02 0x144c25d881f07b2 0x13c00880dd007a)) (q (w 0x15c05d873b024a 0x34dc2e5406d80d6 0x49401e80dd0046 0x15c036897100ae) (w 0x29a41ec82788047 0x4ec25d8a79126a 0x1ac06e804f0046 0x64c637811e807b))) (q (q (w 0x39bc3998ba900fa 0xf402780110046 0x4747038e6a80af 0x64c4d2876a80db) (w 0x4402b813d00da 0x25c2027c03d009e 0xf40278125144e 0x94c45340238046)) (q (w 0xf4c39d403d986a 0xa44224404f8472 0x68c464850f019e 0x159c0ac83530d8e) (w 0x20e628842c80af 0x37631c82730ab5 0x17fc1fc8cfb0ae1 0x44642a80fb80d6)))) (q (q (q (w 0x13f2093c06b0a05 0x1ac27f413580d6 0x5a6035849c8277 0x125a0bcc06b0941) (w 0x1ac229418780d6 0x68e03588f08313 0x254a0e7c06b1249 0x1ac4ac41d780d6)) (q (w 0x816035896283eb 0x2612103c06b12b9 0x1ac300421180d6 0x85e0358994842b) (w 0x301a10ec06b11c1 0x1ac471422380d6 0x89e0358c54844b 0x26c2115c06b110d))) (q (q (w 0x1ac1bd422f80d6 0x8ce03584cc8463 0xba11ac06b1481 0x1ac0e4402f80d6) (w 0x8de03587688393 0x1f32123c06b0ec9 0x1ac3e0424b80d6 0x94e0358cdc84a3)) (q (w 0x215a0e1c06b0385 0x1ac2c5425f80d6 0x266035809884c3 0xcf2132c06b1139) (w 0x1ac028426780d6 0x9be03588da80a3 0x36aa139c06b11cd 0x1ac055427980d6)))))) (q (q (q (q (q (w 0x5ce03581728157 0x174a142c06b123d 0x1ac4f8428780d6 0xa2674188a680d7) (w 0x1cca01bc0370299 0x2ddc1d8429199ee 0x5b439942938e3e 0x7160f181c482db)) (q (w 0x1cca0dcc1b90e65 0x78c04241fd83fa 0x1fe03f8732810b 0x1cca0fdc1fb0e65) (w 0x2dbc39941f783ee 0xace0f18ab88547 0x1cca166cbcb0e65 0x30ec39942d3909a))) (q (q (w 0x70e0f181c285b3 0x1cca16dcdef0e65 0x18dc39941998332 0xee0f1803a85bb) (w 0x76216fc8d50e65 0x44c39941d983c6 0xaa615487328227 0x1cca0bac1e302e9)) (q (w 0x18b439941e3904a 0x8a6114873285cb 0x1cca173c7ed0e65 0x80c3994147828e) (w 0xba659387328407 0xda175c0bb0e75 0x3a01bcc0b039e 0x8c39c400f8046)))) (q (q (q (w 0xbc601189da839f 0x89a03ac8c900e9 0xbce32f865b1b16 0xa9c46480cf1a45) (w 0x1042f5430b82b2 0xc363c18bab0fe2 0x95c182830b1b59 0x90c3fb8283061a)) (q (w 0x10d2185c2191762 0xc3e3fb82b91172 0x19c415c82f30e75 0x2a3415082a708b6) (w 0x13cc12b8159175a 0x1df43c987910f2e 0x42c2eb43118046 0x198c06c85390bb6))) (q (q (w 0x1cea06cc2830432 0x90c3fb80d90616 0xc44331863d1762 0x15c3c940d98e86) (w 0x1f4a085c0230efa 0x1eda141c30f0b56 0x1cec08582830512 0x36401c8507017e)) (q (w 0x3c3338567052e 0x73435981ae81b3 0xa8415280410026 0x5645d587f116f2) (w 0xc0c0a88dac8217 0x1e0c12b830516f2 0xa0e10c8bd10216 0x2f4206cc2f101b1))))) (q (q (q (q (w 0x2de2085c2190216 0x367a03accbb00ea 0x2c041be8993002a 0x5640c982a68513) (w 0x11cc179430f8f26 0x1fdc18582b90e76 0x3c331863d0ace 0x32ec12782a685e7)) (q (w 0x1cdc12b830f05e6 0x36426e82970046 0xaec186424f8cce 0x214410c8bb10486) (w 0xbce011877d0f0e 0xa4c60582b90051 0x1df43c389a30216 0x3642b380230f06))) (q (q (w 0x93c092800f0cce 0xa9c00986828053 0x1a2c0ac8bab1192 0x1084176819d1b5a) (w 0xa0c19182bf0576 0x67612b82eb0432 0xbac014873900ea 0x159c14b8023049e)) (q (w 0x3c33386630c7a 0x252c3fb80bc8053 0x14e41c189a3024a 0x21ac42f82b9099e) (w 0x141c47e86a5086a 0xa425780390bbe 0xa5c01180d90cce 0x12443a44029801e)))) (q (q (q (w 0x1cdc0148567039e 0x1c403b8df48073 0xa4011836680e3 0xe601c856705e6) (w 0x4e4028407585e2 0x3660288956817b 0x4ca09cc023004d 0x12ec25a81339816)) (q (w 0x180c47e82790276 0x1d405d81250046 0x10843414075801e 0x231415388c9019e) (w 0xe603a8038849f 0x1544c982390e75 0x15601c87810f0e 0x1ef43e5804f1759))) (q (q (w 0x3752027c5670f66 0x1edc0d982e10a1e 0xa642ab80e90d9a 0xaec35882550536) (w 0xc2440c8a6b0306 0x18f42b3804f00eb 0x73c01c800f0052 0x13e01c814900aa)) (q (w 0x5e01180170f25 0x5c03a86cd0f95 0x159c14b8063023a 0xe4014800f0c7a) (w 0x2ea200bc737009e 0x5e02780170326 0x1cfa014c0511605 0xbac333873700ae))))))) (q (q (q (q (q (q (w 0x16bc2ea8039002e 0xc240588808802f 0x33c0ab82a68073 0x1df40158780809f) (w 0x1560118a190046 0x26a202bc34d0891 0x18e36f86d506de 0x181203ac0730651)) (q (w 0x8cc09d8c4f0fd2 0x12058c4bb00a2 0x1e4c3ca890700c2 0x50a002c0170046) (w 0xac02981f9108e 0x15412b8023000a 0x1a45464005802e 0x1e5c3ca859300ea))) (q (q (w 0x1863c987910f36 0x17fc1c7841b1bbd 0x211c4bf8ecb0316 0x14c65987b30f5a) (w 0x5c12b82970122 0x1540028061001e 0x1eb2029c023002e 0x8c01580cd0d9a)) (q (w 0x1840b780530e76 0x5c0118055000a 0x21740748a94800b 0xdf44da817f1316) (w 0x185c12b82eb019a 0xffc2fd861103fe 0xbac12b85090bfe 0x8c4ed80048057)))) (q (q (q (w 0x1f0c1b287b4800b 0x1eda029c7ab0f7e 0x186c0a140559322 0x95c00280170972) (w 0xa2439d40618e6e 0x1d240ff8617004e 0x8c12182570bf6 0x1439f87430a12)) (q (w 0x5c03081cf02de 0x5c3a040698e6e 0x4b4028872680eb 0x1d22028c1251d9e) (w 0x1ce4028873f0056 0x18439b8005001e 0x16011801700d2 0x225440d82591229))) (q (q (w 0x136476b81cd09ce 0x14ec29f8bb10576 0x1df43c3885102b2 0x1e0c47a86730f0a) (w 0x1400b82970046 0x24042e78c348057 0x1e5c3ca89071226 0x2de2028c2970f26)) (q (w 0x36940ac89010642 0x1644721406184ae 0x21bc10c87f700ba 0xc1403087b70172) (w 0x14403a8da50606 0xa5c011802b04ae 0xae3318005002e 0x5c01180510ef9))))) (q (q (q (q (w 0xa042fc4051800a 0x3b5c22088950bfe 0x229c29f80cf018e 0x1e143c380d302b2) (w 0xa5c3c188f50ce6 0x1760288005002e 0x1ed40ce82c10215 0x14400280170f7e)) (q (w 0xac175805d0cc6 0x1842088a2e80d3 0xbac02e8069034a 0x14400282970056) (w 0x259c1e184d88057 0x1e1c3c68159114e 0x5c3c188f50f0a 0x1760158051000a))) (q (q (w 0x1400b89bb0f7d 0x1a602e802b00a2 0x95c0d2806102a9 0x56412782ea80eb) (w 0x1ed403480390612 0x17412b80750f8a 0x5c00280510056 0x5ca015c181000b)) (q (w 0x1d3c26286770c1e 0x69436180e50f36 0x1df43cb87950206 0xe600b802b0046) (w 0x1f12001c0230005 0x1efa028cddb0382 0x95c02887cb01c2 0xc140e08dac80a3)))) (q (q (q (w 0x90c3fb8bb10576 0x17612b86630c7a 0x39c18183051b39 0x1b0c6d28d9901d2) (w 0x95c02e87bf1cb6 0x1400185190e6e 0xe01580170072 0xe400180510e6d)) (q (w 0x366a001c0170056 0x3b5c1818305018e 0x1b0c6d2803f145e 0x13c3a08437034a) (w 0x864175801704ae 0x36941928208800b 0x95c00287bf0d86 0x5c01581cf0e6e))) (q (q (w 0x3a0406e40038006 0x160018017052e 0x5c00281810a25 0x16443e9402b801e) (w 0x141c0158741186a 0xc00b800f000a 0x1d02002c7490e6e 0xc3a1863d0992)) (q (w 0x1cdc002800f002e 0x161788003839e 0x1d5c3ac84c90ebd 0x3c09280d88057) (w 0xc00280231606 0x15841de82068007 0x74c00140058972 0x67c10687f08073)))))) (q (q (q (q (q (w 0x63454e80a8807f 0xacc0ba85b10d2e 0x153c2e085310076 0x13b414a832e8077) (w 0x2de415c8d6c809f 0x14c40a6814f0c62 0x22c4037847d05b2 0x56401e40518a9e)) (q (w 0x1e543c98907034a 0x1760308740807b 0x5c011803d0e7e 0xf601c87370cc6) (w 0x19fc3e985dd0d91 0xf431c80dd051a 0xc00b82970a26 0x1c4433b403d801e))) (q (q (w 0x25dc50d40618f22 0x3894391820b0cee 0x184440804f065e 0x217c364845b0572) (w 0x153c01d847d095e 0xa5c0118039007a 0x13e0078003002e 0x11f401d80510e6d)) (q (w 0xc0078017052e 0xf8c47e85f08077 0x8c027803d0a9e 0x13e0078003052e) (w 0x2a4201dc03b0079 0x276a028c3450862 0x12bc42f805111fa 0xf42e0854f0076)))) (q (q (q (w 0xc011800f009e 0xcbc18a81e08077 0x1743da403d8656 0x8c39b873900ea) (w 0x13e01c80170076 0xa5c0c985210351 0x14600b804f0a26 0x2e9c01f821300e1)) (q (w 0x1f1476387bd0fe2 0xe439b80170076 0x1f6c3d5403b839e 0x95414c898e807f) (w 0x1cec01f81a51b4a 0xa5c01c85130a42 0x206415d8309009e 0x73c39b80170076))) (q (q (w 0xe6178801780a2 0x8c58180ab001d 0xc01c8017024a 0x5c26d8002802f) (w 0x9f40d640038e6a 0xbbc19581cb043e 0x3941838161065a 0xe60728048802f)) (q (w 0x73a01dc3e502bd 0xfe011800300b2 0x2baa024c38d0429 0x87431482030912) (w 0x13e1f28245044a 0x1d5a028c139007d 0x76c3854017802e 0xadc15c80b30656))))) (q (q (q (q (w 0x8c30582b50d2a 0xcac40c808880b3 0x3b2422d865f0572 0x14e429f80590182) (w 0xd4c61f851d029e 0x18f405e80170a12 0x27e200bc0030cce 0x1a5407782b9048e)) (q (w 0x30fc0a7860b056a 0x1761a98d450e4e 0x37c10281db0a21 0x112408e845b07f2) (w 0xfc02e80c11d92 0x1c9c284851d0a72 0x1b202ec3531a8a 0x53c02e80590182))) (q (q (w 0xd4c6a28727187e 0x1cec0e78737002e 0x3c001866700a2 0x5e3a1873f007e) (w 0x41411382ab0a4d 0x11cc02783e50afe 0x10d2027c67f1a1a 0xe401540518972)) (q (w 0x2f439b80510e16 0x73c31e80030046 0x351438b402b807e 0x199c027873b0056) (w 0xfc00b8003001e 0xe12001c7430e7e 0x2f4011800300fa 0x1d3a00bc00f007e)))) (q (q (q (w 0x8c3be807d1ca2 0x5c4aa8a730057 0x2632001c0030046 0x5e23983e504de) (w 0xe12001c1810005 0xfc03e802b017a 0x29cc001800f0046 0x276c001c7430006)) (q (w 0x49401180290046 0x255a014c003001e 0xe01480030046 0x2f4025402983a6) (w 0x1cdc03e826b1372 0xa401f800f039e 0x2c0c05589da8053 0x8c0078029024a))) (q (q (w 0x9dc61f40038006 0xa007c7bd0f8a 0x123c498402385c6 0xc5a9800305fa) (w 0xcd40fb867e8053 0xae00181b10376 0x2d4c01cc86517f9 0xc015888505f2)) (q (w 0x131446786888057 0x188201fc00314b6 0xc5c2b883a50626 0x15457f88fb147a) (w 0x1edc3e487590f7e 0x3ab4253404b8eee 0x22ca027ca8d0786 0x2a32028c8fb0b22)))))))) (q (q (q (q (q (q (q (w 0x28f44bc805984e2 0x1dcc3dd87551a66 0x66c01f804b00a2 0x39ec0bb403f8cc6) (w 0x14c39c803f0097 0x15f457c403f8cc6 0xa1c52d84c5048e 0x34ca028c00301ea)) (q (w 0xac01f405980b2 0xfe00181b10cce 0xac01f80510db9 0x3a6c42d403f8cce) (w 0x14ec4ba80030b22 0x1d5402c8a3c80bb 0x1d1c0a9805d0ee6 0xa2a02cc0031686))) (q (q (w 0x25e4461831708ce 0x80402a8a3d15fe 0x1ddc3db87c90eb2 0x1ce4442804b00b2) (w 0xfc0018b430dba 0x94a015c6670056 0x19a42b784a3071a 0x14243dd87bd0b26)) (q (w 0x296c124881301f6 0x1f4201fc00301ea 0x1dea025c7bb0e56 0x1cac2b88997009e) (w 0x1ef2027c1530a12 0x13e02780599cce 0x36042b883bf1d59 0x1ddc3e58055021a)))) (q (q (q (w 0x12c3e4404f809e 0x174095804e80bb 0x1d0439e803f0e62 0x32cc47d403f8336) (w 0x2d0c001405d8f52 0x2742cd81aa80c3 0x2a7c033811f0242 0x53c00e820b0396)) (q (w 0x14ec48689971746 0x13c02c80230a12 0x22a42338a08809f 0x25e44be8aff049a) (w 0x15440986610c5e 0x13c3bb87b70f96 0x184398812b1a1e 0xac01f87410e7a))) (q (q (w 0x924088402b8cce 0xfe00180f514b6 0x13e00183010591 0xfe0cd803f0e81) (w 0x1663958e670ea9 0xfc3a1819b0e92 0x51c3a081b1009e 0xc01586670e7a)) (q (w 0xc442804e807f 0x2ba46c1870880d3 0x61c06f83f9023a 0x107c2b8838d02d2) (w 0x2a3403985090946 0x1b63bd87bd175a 0xbf4001405980b2 0x1d2c06181a080e3))))) (q (q (q (q (w 0x1d5203ace670026 0x1d429e83df1b02 0x1d0c02c80410b26 0x37c08f811d0e92) (w 0xfc030806900e2 0x199c3a0873d028e 0x348201fc02b0c7a 0x38c34980150576)) (q (w 0x264c58084271d7e 0x1d5420885950b2e 0x1ce46e9856f0ee6 0x1743d540158e76) (w 0x1a6131800280bb 0xa03ac2690005 0x6fc0014089836e 0x2a647580028123))) (q (q (w 0xa055c4710005 0x3dc00140b381f2 0x31e07a80028173 0xa067c2f50005) (w 0xbfc00140d385f2 0x37617d800281b3 0x972070c023035d 0x214c00140e38046)) (q (w 0x39e0d8800281cb 0xa074c1b90005 0x145400140ef836a 0x3de5a9800281eb) (w 0xa07cc6250005 0x8c0d541038546 0x4360118a3a8217 0xa088c88d0005)))) (q (q (q (w 0x8bc0014139959a 0x54e16680028293 0x37da075c02301d5 0xd7c00141558046) (w 0x586128800282af 0xa0b7c2d30005 0xb6c001417384a6 0x5de42d800282eb)) (q (w 0xa0bfc1d10005 0x2224001418784c2 0x63611680028317 0xa0ccc1990005) (w 0x264001419d9106 0x6862ae80028133 0xa0d2c3e70005 0xb7400141a98abe))) (q (q (w 0x6b652d80028357 0xa0d7c3690005 0x2284001401f803e 0x6d63d780028363) (w 0xa0dbc8bf0005 0xb7c00141b99182 0x7060118936837f 0xa089c1130005)) (q (w 0xaa4001408b8116 0x7463f98002839f 0xa0f0c1e30005 0x216400141e385ca) (w 0x3b6076800283f3 0xa0ffc8bd0005 0x24ac0014203850e 0x81601182c68007)))))) (q (q (q (q (q (w 0x4ba0b2c02302c9 0x8c087412f8046 0x7dc01882ac8047 0x24c433f814d035a) (w 0x3404080e71562 0x1c82018c0e90352 0x1d5c08c817306a2 0xc43e28d810c5e)) (q (w 0x1e84251808d0e4e 0xe245d68a8d07ae 0x199c3d587bf0f6a 0x23601f802b0c7a) (w 0x43e10184c50f8d 0x304260848d0461 0x37406f811d0cf2 0x46661581ff04ea))) (q (q (w 0xe3408c88ad0429 0x142447d85710b22 0x12400a41a98336 0x1ec11087250062) (w 0x90c54683d70946 0x18f40d487730f26 0x10bc046819b007e 0x8aa00ac02b021e)) (q (w 0xd4c06f844907f2 0x46439d8993019a 0x23ec2b88591071a 0x543b887a9108e) (w 0x66c01586670e86 0x5ca00ac08d01d2 0x15bc546838d0946 0xc602c806d0b26)))) (q (q (q (w 0x96427580eb05ed 0x31c0b980fb0946 0xe441c681b301fa 0xafc35b40498ae2) (w 0x844af8b3b1936 0x166402487591d2a 0x1edc3e5805511f6 0x17401887770f2e)) (q (w 0x18f4333808d002a 0x560cd803f0056 0x1cac1c682031459 0x1d0436e87b91ba6) (w 0x199c0cd80150e86 0x1a440314015807e 0x47420f84ab0186 0x2a341eb81b300e6))) (q (q (w 0x1d5c03880df175a 0x1843ba87ab0f7e 0x30fc14f81428043 0x15c454683c30946) (w 0x37c08e811f0a12 0x12639a873f00e2 0x7342ec832d09e5 0x17fa02cc5970396)) (q (w 0x30c04f80a111ee 0x10402c810a80bb 0x4c01080490083 0x37c08e805d023e) (w 0x1d0c03086dd00e2 0x399c3ab40218e7a 0x10401840498f8a 0x8431e873d0092))))) (q (q (q (q (w 0x17408f8013018e 0x4e03880df023a 0x1eb43e581070eb1 0x37c06380130f2e) (w 0xfc00a802100e2 0x742009c6670056 0x1ee451680c70a12 0x4c3a187410dba)) (q (w 0x199c01f80150042 0x2ac20982408027 0x3340b2401583c2 0x1f243e582011326) (w 0x863bb87970f6e 0xae08280cf11e5 0xc606680ad06fd 0x1e443d982051325))) (q (q (w 0xc439e403f8f52 0x3a4015873b0e6a 0xc633380130a26 0xb22020c4af17f9) (w 0x16628980e701f2 0x15ba031c3d30f69 0x9dc03185930786 0x8ac1fc84491d06)) (q (w 0x264c580818f01be 0x1dc2031c735019a 0x66c02c8063007e 0x104074802b0e76) (w 0x199c018851301ce 0x9cc00640318026 0x1cf201fc3e501e2 0x144c3a180f101e6)))) (q (q (q (w 0x18ec2d4824a8083 0x182415883e5007e 0x4c3338040807f 0x4c04b80708027) (w 0x311c32c40138062 0xc6074822b07f2 0xbac01880c70e61 0x4c333873d0256)) (q (w 0x1d7403c87548063 0x1840958a8118f2 0x276c05d873d0116 0xc600987350062) (w 0x4c018814713b5 0x92442a85fe8027 0x97c1158aeb07f2 0xc60e4800901d2))) (q (q (w 0x33c40781bb055d 0x198c029803101be 0x1060e4816d01ce 0xfe402989c90f85) (w 0x97c115803115d6 0xc60e4800901d2 0x1242d6844b0095 0x31c5758731175a)) (q (w 0x1d0c0208031019e 0x1602018c1c90336 0x1d0c28980310056 0x4c333873d01d2) (w 0xc634f8a9e8057 0x1065db823d153d 0x1ce406a886d0b59 0xad41058731175a))))))) (q (q (q (q (q (q (w 0xae46498a9f0062 0x1c406f80c70082 0x7240b680d300d2 0x482018c7430022) (w 0x740b3811f0476 0x243440e8997029e 0x1eac3ec8791108e 0xa5c01887b10f52)) (q (w 0x29b200ec7430022 0x20c3d4879d188e 0x39407a810507f2 0x4c289802b003a) (w 0x209c0d7401d8cce 0x2e406e402b85ae 0x3a407681e103f2 0x4c00e803181ce))) (q (q (w 0xcc2025c0d30093 0x82c0ef832f0cf2 0x2edc2758a9f0946 0x5b411482b900be) (w 0x37c05981f902ea 0x124030801100e2 0xac0258139003e 0x8a200fc013003a)) (q (w 0x1c8c076804b82da 0x37c05c896d001a 0x1c8a029c0d90356 0x2cc4b681f90096) (w 0x14c09c807101be 0x74024802b003e 0x4c00889db0026 0x1dec66785f88027)))) (q (q (q (w 0x2ca43dd401d91ee 0x4e0e98012803f 0x341a98a6305cd 0x4744c984110eea) (w 0x1cac3bd400d9092 0xe4069402b8ee6 0x1ba4521403981ee 0x12e174814c8093)) (q (w 0x2a40f0840f0455 0x8ac05b80dc80a7 0x1c408180a903c2 0x17e012801280b3) (w 0x40c03880a904be 0x363202cc0590012 0x6fa031c4b50812 0x8442bb85130292))) (q (q (w 0xf9403581db11da 0x52034c01300c6 0x144c038801581d2 0x1962035c0590cce) (w 0xe741d7813508b6 0x8ac1fc84b9194a 0x3294497813480db 0x1044488876c80e7)) (q (w 0x8601081211602 0x71c0ca80570059 0xb639d833501b6 0x26d422482c10f1d) (w 0x2124010826d0236 0x8639d82cf0e76 0xd40108c0b0125 0x12ec25b890500ca))))) (q (q (q (q (w 0x18c32c845b00e6 0x1c11583f90e76 0x5bc06e8249005a 0x22c40fe81f703f6) (w 0x4c073806d0cfe 0x8ac1fc80690e76 0x164333806b000e 0x65c08e402180e2)) (q (w 0xd631f8274805b 0x1dda02bc27501b9 0x5f4015c7750056 0x1c9c395872480b3) (w 0x4a031c99f0e52 0x8601080df005a 0x123c2f3813f0c39 0x33cc06382910332))) (q (q (w 0x2b4c05481531542 0x19fc0fb833880d3 0x1b6010812500e2 0x4941ec8133024d) (w 0x102c32c845b0176 0x40c12f822b07f2 0x8417580bb0026 0x25c2036c06d0cce)) (q (w 0x8409280c71086 0x2c0a03dc06d00f3 0x1b403d8083818e 0x4940d8406d8042) (w 0xbac0ea828480f7 0x1cd417580cd12ae 0x4c03d808d9606 0x23403c806d0042)))) (q (q (q (w 0x13a010c0130042 0x3684025404f89e2 0x381c031404b81ce 0x12c09e81930242) (w 0x39c02780490056 0x199c01080130336 0x39c164404980e2 0x840248071036e)) (q (w 0x12e23980948093 0x4c02480df0059 0xa440148112805b 0x1cea014c0a902fe) (w 0x12622d84730cb2 0x340402981f70065 0x55448487b48067 0x1d0c3c7827706a6))) (q (q (w 0x1cec12f84490136 0x19c0318c0b0066 0x64c08e81211c0e 0x12d448284a3005a) (w 0x1940cd84b90056 0x12dc03880e70976 0x8ac1fc804900e6 0x8427c80290206)) (q (w 0x85a014c1d30026 0xce0d2857d0c0a 0x66c0198cb100b1 0x84014866701be) (w 0x73c01c40338026 0xce01980130cce 0x10144c683810c19 0x11cc0608189091a)))))) (q (q (q (q (q (w 0xcc06f820f023a 0xce01480210026 0x1a4680800d0e75 0x2e405980331162) (w 0x13e4009802901be 0xa60cd8070801b 0x6ac1f984c715dd 0x36346528073075e)) (q (w 0xce33f8ad303a6 0x131c115800703c5 0x241406e83830cae 0x5ac5698c0b0066) (w 0x261a019c67f1a1a 0x540fb814d00ca 0x1c468680e701d2 0x1fc04080aa802b))) (q (q (w 0x12dc09f80dd002a 0xcc09a81270976 0x19fc68680f9005a 0x560098021001a) (w 0x23f40eb83f90091 0x560098021002a 0x4d439d8c0b1091 0x12c1074017802e)) (q (w 0x5c24682410156 0x19fc686816b01be 0x8400680150166 0x11cc107400d8026) (w 0x4c00a80df001a 0xfac4b8400d8042 0x6d4093813b120a 0x7d44b84015824a)))) (q (q (q (w 0x11e447e89051606 0x3409281b5002a 0x25c2006c0130042 0x10a458d401582e2) (w 0x12e46528073073a 0x3a4115805f0026 0x5e0da8b028027 0x1ac004825f02ad)) (q (w 0x144c00680e90026 0x4e038866700be 0x4c03880310019 0x47406082b68027) (w 0x2e40f0816d0106 0x4c06780df0022 0xb60698021801a 0x10415c8de30239))) (q (q (w 0x7e2018c01102da 0x8406f80310166 0x20c006802d0026 0x604009800d0022) (w 0x4e03e821a801b 0x239405780090449 0x8606e808b04ea 0x66c00981371d89)) (q (w 0x4f44c083b8805b 0x314411b873c8063 0x214018808f03fe 0x8fc02b8009005a) (w 0x2242c1814d0026 0x19fc0cd800d0122 0x26006867f10c6 0xd142518b891215))))) (q (q (q (q (w 0x5e4132816910ee 0x300c09e867f0b06 0x2240a680131d3e 0x24010819b001a) (w 0x4e15c8a5e8013 0x340404c816104bd 0x1ef42c9856f071a 0x330403e8ba70f6a)) (q (w 0x84004802b10c6 0x260bb800d0336 0x3482010cc7d0019 0x31f2015ccbb0402) (w 0x45c5f4402d90e6 0x8640f787f10822 0x3439c873505d6 0xb417587350056))) (q (q (w 0xae0cd8009001a 0x1ce2016c12f023d 0xb4090403190e6 0x1ce2019c07d005b) (w 0xac03840398012 0x3453980388057 0x1b9c06540398e86 0x33444a8691049a)) (q (w 0x69c084805d0192 0x241c0ac872b0a7e 0x1e4c3cd87951226 0x93415d82a08083) (w 0x12e2b380328093 0x7b430c8db11c55 0x362027c159174e 0x93402780538336)))) (q (q (q (w 0x3484153824904b2 0x13e066879302b2 0x31945ca80bd0ea9 0x14a02bc00d02b2) (w 0x15c1538ed70492 0x13c0988129025a 0x3439a82eb019a 0xac00480390e86)) (q (w 0xb5400581c48013 0x3744088b2304ea 0x169431a400b80e2 0x24ec006402b8012) (w 0x201c12c8db08073 0x30fa027c7c31682 0x2e9c3f8804f14c2 0x84c44a404f8092))) (q (q (w 0x2eac016805d0192 0x772029c0490242 0xcb469981cd003e 0x13c02981e7065e) (w 0x36c40f9404f8b9a 0x9645a080c9112a 0x201c699817b054a 0x1eec3da814d0582)) (q (w 0x1bc01c8049009e 0x18d201cc00d0cc6 0x2daa024c8fb0b22 0x34202bc1eb03ca) (w 0x48402e801b06a6 0x148c3ba81a703ce 0x158c3b988f700ae 0xe43b987750092))))))))) (q (q (q (q (q (q (q (w 0x2c0158739001a 0x2eba015c00d0012 0x284c01085630416 0x13ec51f85a50336) (w 0x360c37b4021801a 0x5ec08481a71b26 0x1bc453814d14c2 0x1db43ca890702b2)) (q (w 0xe633185cd0f26 0x564624807d00a5 0xe946af40498e7e 0x7cc47d857102b6) (w 0xe4024873480a7 0x2c015863d0042 0x2e00484f9001a 0xa82010c5d50011))) (q (q (w 0x512015c24d057a 0x67c284868f15fe 0xb402e80c9034e 0x5640158121174e) (w 0x126006807d0073 0x3240c281a70321 0x4845d58ba700ba 0x1f402bc1590a3e)) (q (w 0x1734024801f0f86 0x1b842004049801a 0x10641bb85490dee 0xa7c4ad86490bfa) (w 0x1663088151053a 0x225416181850c91 0x16401581f103e6 0x484580805d0192)))) (q (q (q (w 0x1ef403e86110f6a 0x173400680490f76 0x166402188928057 0x2e9c47d857109ce) (w 0x19ac1d686ca8087 0x29c0e0827f114a 0x56c00d8c3e8093 0x48408f859b0092)) (q (w 0x1f4024c5410bf6 0x23dc3bc8ccf0eea 0xac3b9801d0ef6 0x2c004800d0042) (w 0xb428480568017 0x10e44a8042805b 0x18f42e6807d0059 0x1cfc02bc00d005b))) (q (q (w 0x2e004800b0042 0xdc40c286910a99 0x30fc64181f10036 0x2e00587348043) (w 0xc9c0c181cb0d35 0x255c0438bab174e 0x17345d5820b0676 0x93403e82b9024a)) (q (w 0x3340ac82a5054e 0x1cfc00682eb0e6a 0x1fc2004c00b0012 0x4440cd873f1dce) (w 0x2e006800900e2 0x66c4a6804b0f6d 0x1cd4005800d00e2 0x6341478e568017))))) (q (q (q (q (w 0x24343a340598296 0x10a02fc1590e82 0xe457f825900ee 0x1f2c02a87bf1026) (w 0x16413d805f0f92 0x15bc1c681688073 0x1ed452684a30b26 0x1eec01487b70f7a)) (q (w 0x1fc201cc0590072 0x39dc10580438052 0xc201cc0390e7e 0x29cc02040319d02) (w 0x1cd401c80310e86 0x2e004800d0016 0x1cd439f804b0019 0xe608883348063))) (q (q (w 0xc4005802d0055 0x1ce2015c00d0e7e 0x82c01c8057009e 0x56401586631382) (w 0xc400580090e7e 0x1745ba402b801a 0x7c409081a7033e 0x8345ba402d83de)) (q (w 0x18f473b80210eda 0x10610585cd04f6 0x1de400e8ccf0091 0xb402e859b0082) (w 0x1dec03e8121023e 0x1dd447b877304f6 0x9ec03e802c803b 0x148a016c7750ee6)))) (q (q (q (w 0x166c3478b750036 0x106090811f00ba 0x7a40f38a610a45 0x1db41068b410082) (w 0x198c016820b0072 0x1dcc47b8775003a 0x3400580310056 0xcda005c00904f6)) (q (w 0x1cfa00ec1250222 0xae39a800d0086 0x56469083270e71 0x7400682eb0e7e) (w 0x2c39a80090056 0x2e0068e150013 0x764cc88d303e1 0x372015c5af0015))) (q (q (w 0x66c0f7820b006a 0x7439c809900e2 0xac090811f01be 0x76006807d001a) (w 0x72015c89503e5 0x2e39a800b09b6 0x2ea200ec05100c1 0x2a016c07d0bd2)) (q (w 0xc4c1954031809a 0x29cc0264035858a 0x17e201cc00d0016 0xe43a140418092) (w 0x82021c4db0073 0x14242cd805303ca 0x166c5ba4049813a 0x1242848315007a)))))) (q (q (q (q (q (w 0xcac106809d0e82 0x6bc0a78020807b 0xf428482b90b36 0x2ea404e863d0e82) (w 0x1cfc03e802d1472 0xaa01ec5d50b9a 0x84c59e86a302c6 0x10c01e804c8057)) (q (w 0xf601c800b001a 0x2cf434786a30d01 0x17ea025c2131682 0x38c68e81f30ad2) (w 0xac35d801b0032 0x3840f9401b967a 0x1a9c00080190057 0x83404e8b3d0096))) (q (q (w 0x6603e801a8003 0xb2c05280a30d09 0x6e08e812100ee 0x12e04f80a10bf9) (w 0xb540cd820b03dd 0x386a026c00d09f6 0x1d22027c6150c26 0x13e4006807d009a)) (q (w 0x122026c0430072 0x1f0c3dd8b6b041a 0x12603e8a391752 0xfe42fe804f0059) (w 0x1c06e822b0492 0x1f401783c712f2 0x30fa003ca3901be 0x14c5ba889506ae)))) (q (q (q (w 0x166c01a820d0426 0x1ea4423875316d6 0x1f400e80070f56 0x1245d48a39013a) (w 0xe344ce8134800f 0x12e432782670852 0x1c71e800503b6 0x28e406f807d0316)) (q (w 0x342002c00d0b9a 0x79461f800f06ae 0x1424106859b00a6 0x143de87c516d6) (w 0x1f45d48a39013a 0x13400685cd052e 0xf402180390016 0x108c00040058062))) (q (q (w 0x572000c7bb16d6 0x19a2003c09d06a6 0x10041a0841b0b3e 0x1b6c35d80e30d0a) (w 0x8341098b41167a 0x1c007c42316d6 0x28e404e807d052e 0x1a9c01540079752)) (q (w 0x2dac1068b3d16ea 0x400387468057 0xa5c03e8ba91472 0x62b3800d0b9a) (w 0x17ec21e851b0c8d 0x3c0f980e30d0a 0xac59e80450d76 0x12c211811f16d6))))) (q (q (q (q (w 0x43419540078036 0x185c18a86bf0bf6 0x840ad8b750d1e 0x7c5b5859b041a) (w 0x27403e87c30f76 0x2daa007cba91472 0x27403e87b50032 0x10200ccba91472)) (q (w 0x6430880070a12 0x1f400786110846 0x10c01880050002 0x2c14b800d007a) (w 0x3aa000c0390b9a 0x11c1aa82670136 0xf5c5e1880d071a 0x2ec36e879101fa))) (q (q (w 0x2c0a002c0df05d6 0x145f440078162 0x182002c07d0f2e 0x2fa2005c1ad1dd2) (w 0x1cc43a4874701fe 0x4940038004801f 0x39a2002c00d0002 0x6b400a81251bda)) (q (w 0x368435c809904ea 0x2ec09280050116 0x41758735019a 0x3bc0e140058b5e) (w 0x264063806104be 0x1439c808b001e 0x16bc39a80cd0176 0x16006800105d6)))) (q (q (q (w 0x1f4063802903dd 0x1d0c10c80170dba 0x4002831f024a 0x1cd2002c4db001a) (w 0x37c00682eb037a 0x1600080050012 0x4092801713b5 0x32000c0050022)) (q (w 0x1e0e380059752 0x32004c00105a1 0x2b8a007c001018a 0x563d288f3030e) (w 0x276c00389db001d 0x1e0038027001f 0x71c03e81150245 0x1c05d8b0312ae))) (q (q (w 0x1e007800d0002 0x32007c0010339 0x3c06f80831472 0x1f40af4007800e) (w 0xac2007c00d0f52 0x22c33f86750ae6 0x1c12d808a802f 0x30401140198002)) (q (w 0x5c00784c3046a 0x1d0c00683e50e6a 0x22c05f80190baa 0x433f80110b8a) (w 0x1214069400f800e 0x1d140d181d90a66 0x113447c838701ae 0x8d450e84830fba))))))) (q (q (q (q (w 0xf9405982230282 0x4400a8099003a 0x130c00680591096 0x170404580090202) (w 0x3c00080070cfe 0x1943a280928013 0x2ac54d8a1d11f2 0x504111806f137a)) (q (w 0x1cd415881050166 0x4400a801d07ca 0x212c045858d016a 0x1c33f81a109e2) (w 0x2443185130002 0x26007867f001a 0x2400380250115 0x159c019873e8013))) (q (q (w 0x4439a800d0b5e 0x401d400f800e 0x1cea00ac00d00fa 0x3403e801500b6) (w 0x1cf40cb8ba8802b 0x340088743002a 0x56003867f0b82 0x88c3298b7d1399)) (q (w 0x68400883e50562 0x19fc43180b50cfe 0x3400a85130002 0x444338007001e) (w 0x71a00bc00d000e 0x144c0008005007e 0x3c00480070022 0x34a002c017002a)))) (q (q (w 0xa004c3370026 0x1404789bf0002 0x17440044003800e 0x2ec0e38735024a) (w 0x260038011000a 0x25c438680bb006e 0xc00281250016 0x33140dc400f800e)) (q (w 0x1cd409280010672 0x340038011000a 0x4942d7884b0e7e 0x260048007000a) (w 0x12d400780750319 0x2c4b8870d0de2 0x140928001001a 0x480070006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h109 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2546432 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1177 u95 95),(R (R Z2086 u33 33) u45 45),Z2947⟩,⟨Z332,(R u18 Z1297 18),(R Z2274 u76 76),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z675,(R (R Z1499 u95 95) u125 125),(R Z2485 u128 128),Z3813⟩,⟨(R u18 Z974 18),(R u98 Z1836 98),Z2739,Z4056⟩⟩,⟨⟨(R u65 Z125 65),Z1202,(R u34 Z2131 34),(R Z2990 u50 50)⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R u109 Z2328 109) u125 125),Z3493⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1617,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3903⟩,⟨Z1032,(R u34 Z1906 34),(R Z2778 u50 50),Z4119⟩⟩,⟨⟨(R u1 Z206 1),Z1226,Z2185,Z3086⟩,⟨Z512,Z1401,(R u109 Z2363 109),Z3561⟩,⟨(R (R Z825 u76 76) u79 79),(R u34 Z1723 34),Z2655,(R (R Z3935 u12 12) u76 76)⟩,⟨(R Z1070 u81 81),(R u39 Z1965 39),(R u127 Z2837 127),Z4159⟩⟩,⟨⟨Z287,(R Z1260 u17 17),Z2228,(R Z3123 u128 128)⟩,⟨(R u15 Z619 15),(R Z1446 u76 76),Z2448,Z3697⟩,⟨(R Z940 u17 17),Z1792,(R Z2696 u114 114),Z4019⟩,⟨(R Z1126 u94 94),Z2031,Z2891,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1181 u95 95),(R u109 Z2096 109),(R (R Z2960 u123 123) u125 125)⟩,⟨Z363,(R u18 Z1306 18),(R u109 Z2306 109),Z3321⟩,⟨Z701,Z1504,Z2499,Z3842⟩,⟨(R Z995 u148 148),(R u98 Z1840 98),(R Z2748 u125 125),Z4062⟩⟩,⟨⟨(R u65 Z129 65),Z1211,(R u98 Z2145 98),Z2995⟩,⟨(R u65 Z434 65),Z1369,Z2343,Z3500⟩,⟨(R u15 Z780 15),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2632,Z3914⟩,⟨Z1043,(R u34 Z1917 34),Z2783,Z4135⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z529 15),(R Z1415 u12 12),Z2368,Z3613⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R Z2670 u50 50),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1076,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u127 Z2850 127),Z4163⟩⟩,⟨⟨(R u15 Z305 15),Z1268,Z2240,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z632 15),Z1455,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3726⟩,⟨Z951,(R (R Z1798 u97 97) u103 103),Z2719,Z4033⟩,⟨Z1135,Z2054,(R Z2906 u128 128),Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1186,Z2106,Z2966⟩,⟨Z401,(R u82 Z1329 82),(R u109 Z2313 109),Z3327⟩,⟨(R Z722 u94 94),Z1510,Z2525,Z3854⟩,⟨(R u82 Z1007 82),(R u39 Z1868 39),Z2753,Z4070⟩⟩,⟨⟨Z173,Z1215,(R u98 Z2154 98),Z3004⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),(R Z2351 u45 45),Z3521⟩,⟨(R u15 Z787 15),Z1649,(R Z2642 u123 123),(R (R Z3918 u12 12) u76 76)⟩,⟨Z1051,(R u98 Z1936 98),Z2793,Z4139⟩⟩,⟨⟨(R u65 Z233 65),Z1242,(R Z2217 u123 123),Z3112⟩,⟨(R Z536 u12 12),Z1424,Z2374,Z3637⟩,⟨Z922,(R u39 Z1752 39),Z2679,Z3950⟩,⟨(R u18 Z1088 18),(R u39 Z2014 39),Z2875,Z4167⟩⟩,⟨⟨(R u15 Z314 15),Z1280,Z2254,Z3220⟩,⟨Z652,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2463,Z3765⟩,⟨Z962,(R u34 Z1802 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4041⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2058 u103 103),(R Z2911 u128 128),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,(R u34 Z2119 34),Z2977⟩,⟨Z405,Z1343,(R u109 Z2324 109),Z3445⟩,⟨(R u15 Z729 15),Z1515,Z2594,Z3896⟩,⟨Z1021,Z1888,Z2762,Z4077⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1222,(R u98 Z2161 98),(R Z3016 u114 114)⟩,⟨Z469,Z1394,(R u109 Z2358 109),Z3547⟩,⟨Z818,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2647,(R (R Z3925 u12 12) u76 76)⟩,⟨Z1063,(R u98 Z1944 98),(R Z2802 u114 114),Z4155⟩⟩,⟨⟨Z275,Z1251,(R Z2222 u123 123),(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z560 u76 76) u79 79),Z1433,(R u127 Z2414 127),Z3661⟩,⟨Z935,Z1766,Z2690,Z3957⟩,⟨(R u82 Z1108 82),(R u39 Z2020 39),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z1108 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z1287 u81 81),Z2266,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u109 Z664 109),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2474,Z3794⟩,⟨(R Z967 u81 81),(R u98 Z1826 98),Z2732,Z4048⟩,⟨Z1162,Z2064,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1162⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1178,(R (R Z2089 u33 33) u45 45),Z2948⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1299 18),(R Z2275 u76 76),Z3317⟩,⟨Z681,Z1501,(R Z2486 u128 128),Z3816⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2742,Z4059⟩⟩,⟨⟨(R u65 Z126 65),Z1205,(R u34 Z2132 34),(R Z2991 u50 50)⟩,⟨(R u1 Z423 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2329,Z3495⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1618,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3909⟩,⟨Z1037,(R u34 Z1910 34),(R Z2779 u50 50),Z4120⟩⟩,⟨⟨(R u1 Z207 1),Z1227,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3087⟩,⟨(R u15 Z524 15),Z1403,(R u109 Z2364 109),Z3582⟩,⟨(R (R Z826 u76 76) u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2656,(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z1071 u81 81),(R u39 Z1971 39),(R u127 Z2841 127),Z4160⟩⟩,⟨⟨(R Z296 u66 66),Z1262,Z2229,Z3177⟩,⟨(R u15 Z620 15),Z1447,Z2450,Z3703⟩,⟨(R Z941 u17 17),(R (R Z1793 u97 97) u103 103),(R Z2697 u114 114),Z4025⟩,⟨Z1129,Z2051,Z2895,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R u109 Z2097 109),(R (R Z2961 u123 123) u125 125)⟩,⟨Z388,(R Z1311 u154 154),(R u109 Z2307 109),Z3323⟩,⟨Z710,Z1506,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3847⟩,⟨(R u82 Z997 82),Z1850,(R Z2750 u125 125),Z4063⟩⟩,⟨⟨(R u65 Z130 65),Z1212,(R u98 Z2148 98),Z2997⟩,⟨(R u65 Z437 65),Z1370,Z2344,Z3505⟩,⟨(R u15 Z781 15),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2633,Z3915⟩,⟨(R Z1044 u17 17),(R u34 Z1918 34),Z2787,Z4136⟩⟩,⟨⟨(R u65 Z227 65),Z1236,Z2200,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z530 15),(R Z1418 u12 12),Z2369,Z3632⟩,⟨(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50),Z3944⟩,⟨(R u18 Z1077 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R Z2855 u103 103),Z4164⟩⟩,⟨⟨(R u15 Z308 15),Z1273,(R Z2247 u12 12),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z643 u45 45),Z1464,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3745⟩,⟨Z952,Z1799,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4034⟩,⟨Z1141,Z2055,(R Z2907 u128 128),Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,(R u109 Z2109 109),Z2968⟩,⟨Z402,(R u82 Z1334 82),(R u109 Z2315 109),Z3328⟩,⟨(R Z723 u94 94),Z1512,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3866⟩,⟨(R u82 Z1009 82),(R (R Z1877 u33 33) u45 45),Z2755,Z4073⟩⟩,⟨⟨Z174,Z1216,(R u98 Z2157 98),Z3010⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),(R Z2354 u45 45),Z3524⟩,⟨Z791,(R (R Z1653 u94 94) u95 95),(R Z2644 u123 123),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1053,(R u98 Z1937 98),Z2794,Z4140⟩⟩,⟨⟨(R u65 Z237 65),Z1245,(R Z2219 u123 123),Z3113⟩,⟨Z554,Z1425,Z2375,Z3639⟩,⟨Z924,(R u39 Z1763 39),Z2680,Z3952⟩,⟨(R u18 Z1089 18),(R u39 Z2016 39),Z2878,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1282 u81 81),Z2255,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u109 Z653 109),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2465,Z3773⟩,⟨Z963,(R u34 Z1810 34),Z2727,Z4044⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2060 u103 103),Z2912,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,(R u34 Z2122 34),Z2978⟩,⟨Z406,Z1344,(R (R u109 Z2325 109) u125 125),Z3488⟩,⟨(R u15 Z735 15),Z1516,Z2598,Z3900⟩,⟨Z1023,(R u109 Z1898 109),Z2767,Z4078⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1223,Z2170,(R Z3017 u114 114)⟩,⟨Z491,Z1395,(R u109 Z2359 109),Z3553⟩,⟨Z819,(R (R Z1657 u95 95) u128 128),Z2652,(R (R Z3929 u12 12) u76 76)⟩,⟨Z1064,(R u98 Z1948 98),(R Z2804 u114 114),Z4156⟩⟩,⟨⟨Z276,Z1254,Z2223,(R (R Z3120 u123 123) u128 128)⟩,⟨(R (R Z561 u76 76) u79 79),Z1438,(R u127 (R u109 Z2420 109) 127),Z3663⟩,⟨Z936,(R Z1770 u33 33),Z2691,Z3958⟩,⟨(R u82 Z1109 82),(R u39 Z2021 39),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1288,(R Z2271 u76 76),(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z665 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2476,Z3799⟩,⟨Z970,(R u98 Z1827 98),Z2733,Z4049⟩,⟨Z1168,Z2067,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1179 u95 95),(R u109 Z2091 109),Z2958⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1302 18),(R u109 Z2303 109),Z3318⟩,⟨(R Z694 u142 142),Z1502,(R Z2487 u128 128),Z3817⟩,⟨(R u18 Z983 18),(R u98 Z1838 98),Z2745,Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1208,(R u34 Z2134 34),Z2992⟩,⟨(R u1 Z424 1),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2341,Z3496⟩,⟨Z777,Z1620,Z2623,Z3912⟩,⟨Z1038,(R u34 Z1911 34),Z2781,Z4122⟩⟩,⟨⟨(R u1 Z211 1),Z1228,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3091⟩,⟨(R u15 Z525 15),Z1407,(R u109 Z2365 109),Z3586⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),Z2664,(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z1072 u81 81),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u127 Z2843 127),Z4161⟩⟩,⟨⟨(R Z298 u66 66),Z1264,Z2231,Z3194⟩,⟨(R u15 Z621 15),Z1452,Z2453,Z3704⟩,⟨Z948,(R (R Z1794 u97 97) u103 103),(R Z2699 u114 114),Z4030⟩,⟨Z1130,Z2052,Z2898,Z1130⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1184,(R u109 Z2102 109),(R (R Z2964 u123 123) u125 125)⟩,⟨Z399,(R u82 Z1316 82),(R u109 Z2309 109),Z3324⟩,⟨(R Z718 u94 94),Z1507,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3848⟩,⟨(R u82 Z998 82),Z1852,(R Z2751 u125 125),Z4064⟩⟩,⟨⟨Z139,Z1213,(R u98 Z2151 98),Z2998⟩,⟨(R u65 Z443 65),Z1381,Z2345,Z3506⟩,⟨(R u15 Z785 15),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2636,Z3916⟩,⟨(R Z1046 u17 17),(R u34 Z1922 34),Z2788,Z4137⟩⟩,⟨⟨(R u65 Z231 65),Z1239,Z2205,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z531 15),(R Z1420 u12 12),Z2370,Z3633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,(R Z2673 u50 50),Z3945⟩,⟨(R u18 Z1081 18),Z2011,Z2859,Z4165⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1274,Z2250,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z650,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3749⟩,⟨Z960,(R u34 Z1800 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4035⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2056,(R Z2909 u128 128),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1189,(R Z2114 u97 97),Z2969⟩,⟨Z403,(R Z1337 u94 94),(R u109 Z2320 109),Z3352⟩,⟨(R u15 Z725 15),Z1513,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3868⟩,⟨(R u82 Z1010 82),(R u109 Z1886 109),Z2756,Z4074⟩⟩,⟨⟨Z177,Z1217,(R u98 Z2158 98),(R Z3013 u114 114)⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),(R u109 Z2356 109),Z3545⟩,⟨Z793,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2645 u123 123),(R (R Z3923 u12 12) u76 76)⟩,⟨Z1057,(R u98 Z1942 98),Z2795,Z4153⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R Z2220 u123 123),Z3117⟩,⟨Z558,Z1427,Z2381,Z3641⟩,⟨Z926,(R u39 Z1764 39),Z2681,Z3955⟩,⟨(R u18 Z1094 18),(R u39 Z2017 39),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z316 39),(R Z1285 u81 81),Z2257,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u109 Z654 109),Z1490,Z2466,Z3774⟩,⟨(R Z964 u81 81),(R u34 Z1811 34),Z2729,Z4045⟩,⟨Z1156,(R Z2061 u103 103),Z2921,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1197,(R u34 Z2125 34),Z2981⟩,⟨(R u1 Z417 1),Z1349,(R (R u109 Z2326 109) u125 125),Z3489⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1525,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3901⟩,⟨Z1025,(R (R Z1901 u97 97) u103 103),Z2768,Z4115⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1224,Z2174,Z3071⟩,⟨(R (R Z507 u66 66) u76 76),Z1398,(R u109 Z2361 109),Z3559⟩,⟨Z823,(R (R Z1658 u94 94) u128 128),Z2653,(R (R Z3931 u12 12) u76 76)⟩,⟨Z1065,(R u98 Z1950 98),(R Z2805 u114 114),Z4157⟩⟩,⟨⟨Z281,(R Z1256 u17 17),Z2224,(R Z3121 u123 123)⟩,⟨(R (R Z563 u76 76) u79 79),(R Z1441 u76 76),Z2435,Z3668⟩,⟨Z937,Z1780,Z2693,Z3959⟩,⟨(R u82 Z1114 82),Z2025,Z2886,(R u82 Z1114 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1290 18),(R Z2272 u76 76),(R (R Z3229 u94 94) u128 128)⟩,⟨Z671,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2482 u128 128),Z3800⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2736,Z4050⟩,⟨Z1171,Z2074,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1180 u95 95),Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨Z353,(R u18 Z1303 18),(R u109 Z2304 109),Z3319⟩,⟨(R Z695 u142 142),Z1503,Z2488,Z3823⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),(R Z2747 u125 125),Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1210,(R u34 Z2137 34),Z2994⟩,⟨(R u1 Z426 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2342,Z3498⟩,⟨(R u15 Z779 15),Z1623,Z2627,Z3913⟩,⟨Z1039,(R u34 Z1916 34),Z2782,Z4123⟩⟩,⟨⟨(R u1 Z212 1),Z1231,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z528,Z1412,Z2367,Z3602⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),Z2665,(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1074 u81 81),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R u127 Z2847 127),Z4162⟩⟩,⟨⟨Z300,Z1265,Z2235,Z3196⟩,⟨(R u15 Z630 15),Z1453,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3706⟩,⟨Z950,(R (R Z1795 u97 97) u103 103),Z2700,Z4032⟩,⟨Z1132,Z2053,Z2901,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1185,(R u109 Z2103 109),Z2965⟩,⟨Z400,(R u82 Z1323 82),(R u109 Z2311 109),Z3325⟩,⟨(R Z721 u94 94),Z1509,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849⟩,⟨(R u82 Z1000 82),(R u39 Z1855 39),(R Z2752 u125 125),Z4068⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),Z1214,(R u98 Z2152 98),Z3003⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2348,Z3517⟩,⟨(R u15 Z786 15),(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z2641 u123 123),Z3917⟩,⟨(R Z1048 u17 17),(R u98 Z1932 98),Z2789,Z4138⟩⟩,⟨⟨(R u65 Z232 65),Z1241,Z2211,Z3111⟩,⟨Z532,Z1421,Z2371,Z3635⟩,⟨Z917,(R u39 Z1751 39),Z2678,Z3946⟩,⟨(R u18 Z1087 18),(R u39 Z2013 39),Z2872,Z4166⟩⟩,⟨⟨(R u39 Z310 39),Z1277,Z2252,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u109 Z651 109),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2462,Z3756⟩,⟨Z961,(R u34 Z1801 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4039⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2057,(R Z2910 u128 128),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1190,Z2117,Z2972⟩,⟨Z404,Z1341,(R (R u109 Z2323 109) u125 125),Z3427⟩,⟨(R u15 Z726 15),Z1514,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u82 Z1011 82),(R u109 Z1887 109),Z2757,Z4075⟩⟩,⟨⟨Z186,Z1218,(R u98 Z2160 98),(R Z3015 u114 114)⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),(R u109 Z2357 109),Z3546⟩,⟨Z817,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2646 u123 123),(R (R Z3924 u12 12) u76 76)⟩,⟨Z1058,(R u98 Z1943 98),Z2799,Z4154⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R Z2221 u123 123),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z559 u76 76) u79 79),Z1429,(R u127 (R u109 Z2411 109) 127),Z3644⟩,⟨Z934,(R u39 Z1765 39),Z2682,Z3956⟩,⟨(R u82 Z1103 82),(R u39 Z2019 39),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1286 u81 81),Z2261,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u109 Z663 109),(R (R Z1494 u94 94) u95 95),Z2468,Z3793⟩,⟨(R Z966 u81 81),(R u34 Z1813 34),Z2730,Z4046⟩,⟨Z1159,(R Z2062 u103 103),Z2932,Z1159⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1200,(R u34 Z2128 34),(R Z2989 u50 50)⟩,⟨(R u1 Z420 1),Z1355,(R (R u109 Z2327 109) u125 125),Z3491⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1606,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3902⟩,⟨Z1027,Z1905,(R Z2776 u50 50),Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1225,Z2179,Z3085⟩,⟨(R (R Z509 u66 66) u76 76),Z1399,(R u109 Z2362 109),Z3560⟩,⟨(R (R Z824 u76 76) u79 79),(R u34 Z1719 34),Z2654,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1069,(R u39 Z1962 39),(R u127 Z2834 127),Z4158⟩⟩,⟨⟨Z282,(R Z1259 u17 17),Z2226,(R (R Z3122 u123 123) u128 128)⟩,⟨Z618,(R Z1444 u76 76),Z2446,Z3670⟩,⟨(R Z938 u17 17),Z1781,(R Z2695 u114 114),Z3960⟩,⟨(R u82 Z1115 82),Z2028,Z2889,(R u82 Z1115 82)⟩⟩,⟨⟨Z329,(R u18 Z1293 18),(R Z2273 u76 76),(R u127 Z3260 127)⟩,⟨Z674,(R (R Z1498 u94 94) u125 125),(R Z2484 u128 128),Z3810⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2738,Z4054⟩,⟨(R Z1176 u95 95),Z2080,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
