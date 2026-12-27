import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 66524279136281) (lf 121510733439131) (lf 3547567)) (node (lf 14429905049) (lf 96718788228421268019740704) (lf 15101296856) (lf 3424599)) (node (lf 127005875314855) (lf 7315529805) (lf 68726792478797) (lf 3408255)) (node (lf 62125695688749) (lf 5704933397) (lf 139104933028083) (lf 105565330604086))) (node (node (lf 40134926082057) (lf 136901614280857) (lf 68725718605901) (lf 3359023)) (node (lf 1269787) (lf 56630151012359) (lf 1612345848116297798) (lf 3490145)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 1974479) (lf 1917034)) (node (lf 63225610018867) (lf 1540282755513507910) (lf 13872528070710125199416) (lf 128655343566906))) (node (node (lf 112161729912970) (lf 12550758555) (lf 139103053766861) (lf 3440955)) (node (lf 12550627467) (lf 99135754527527676485877768) (lf 66527500754985) (lf 3506539)) (node (lf 102816082649227) (lf 132506252353743) (lf 13577380161132188794928) (lf 131951596797976)) (node (lf 1089973376620331187) (lf 53332287234073) (lf 1711438235534524524) (lf 119860592590926))) (node (node (lf 1269907) (lf 16980123805) (lf 6510338139) (lf 3293509)) (node (lf 53330676293657) (lf 12175328519691929477130) (lf 59930564976683) (lf 3309941)) (node (lf 1433647) (lf 120410953392339) (lf 134706483585203) (lf 136349911810076)) (node (lf 11437260579666835947558) (lf 123709622395033) (lf 8658034801) (lf 123159932829786)))) (node (node (node (node (lf 9799024774) (lf 136355146301546) (lf 9799024774) (lf 9799024774)) (lf 35737953443865) (lf 990912328639266970) (lf 3490073)) (node (lf 1499271) (lf 178126521466952) (lf 63229100089443) (lf 3211609)) (node (lf 1035923583082487942) (lf 15906480331) (lf 13429734148749316948012) (lf 3539327)) (node (lf 62126769446957) (lf 14564368595) (lf 139104664576181) (lf 123157516910646))) (node (node (lf 2885804043) (lf 136901614182553) (lf 53332555767837) (lf 3506479)) (node (lf 50031738707987) (lf 127008023109831) (lf 15638257891) (lf 3260771)) (node (lf 32438747504683) (lf 13893197967) (lf 1925295) (lf 2064508)) (node (lf 63225878470707) (lf 14430134471) (lf 136905641238713) (lf 138550948364346))) (node (node (lf 1216014781350232070) (lf 12953542829) (lf 123709890928797) (lf 3350935)) (node (lf 120409073868939) (lf 14564335817) (lf 13282196222757367775272) (lf 3342701)) (node (lf 1053944579064430763) (lf 1080987069898670284) (lf 132507057660081) (lf 95667980976156)) (node (lf 7852171315) (lf 136903762043093) (lf 139104664527069) (lf 131955220676686))) (node (node (lf 14161240211) (lf 1135012671294636188) (lf 6376087631) (lf 3162443)) (node (lf 1482925) (lf 129206375243915) (lf 1630362445917274154) (lf 3408249)) (node (lf 11142112670088899674150) (lf 133605361377491) (lf 134156727763122) (lf 105564793733166)) (node (lf 101717107957927) (lf 8265118743802991411352) (lf 8657969217) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (lf 136901614297269) (lf 120410617757850) (lf 3178789)) (node (lf 963870386017157254) (lf 14228750536) (lf 133606435250403) (lf 3473755)) (node (lf 3825606697) (lf 14027432077) (lf 130307900154029) (lf 1490998)) (node (lf 106114751783081) (lf 16443449557) (lf 1135041812513849524) (lf 136351656640566))) (node (node (lf 9597722763) (lf 1531963) (lf 68725718556701) (lf 3359031)) (node (lf 12550643867) (lf 1035945575865442438) (lf 15504007367) (lf 3424615)) (node (lf 58827831894059) (lf 53331750412361) (lf 1080992568866095278) (lf 102264782405656)) (node (lf 102816619602099) (lf 53332287348809) (lf 136905574121656) (lf 123158187999296))) (node (node (lf 13892706439) (lf 16980074677) (lf 139103053717661) (lf 3473729)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 136904835915945) (lf 3457393)) (node (lf 3288703019) (lf 50033618231379) (lf 64329148424243) (lf 113260167282716)) (node (lf 16443154611) (lf 123709622509721) (lf 1056863) (lf 119861129461846))) (node (node (lf 954862087250813074) (lf 4228341815) (lf 53332555735073) (lf 3440975)) (node (lf 56628540153895) (lf 129207314768011) (lf 130307900334283) (lf 3187075)) (node (lf 11879702699) (lf 981902380739747986) (lf 68727597867123) (lf 123156980039726)) (node (lf 101167352135846) (lf 9150593986187708924056) (lf 3195139) (lf 128657893703776)))) (node (node (node (lf 1171591) (lf 136901614297257) (lf 68725987057755) (lf 3309861)) (node (lf 10330573028833030774804) (lf 56630687899719) (lf 1892455) (lf 3375457)) (node (lf 12416524455) (lf 43435743043599) (lf 1135037413930401964) (lf 1753174)) (node (lf 864788446912544936) (lf 1761367) (lf 66528306077753) (lf 117660227125306))) (node (node (lf 11476885643) (lf 1414164371814563866) (lf 139103322218715) (lf 3506487)) (node (lf 102814874558603) (lf 7047028807) (lf 66528037642343) (lf 3342697)) (node (lf 102816082665643) (lf 62128917192777) (lf 62129722499121) (lf 119856968712216)) (node (lf 133603213631667) (lf 66526426882073) (lf 1121530463204868280) (lf 133053792796736))) (node (node (lf 5570256915) (lf 12953493661) (lf 9298167940976811344028) (lf 3178821)) (node (lf 1261710) (lf 58829979639883) (lf 136904835670185) (lf 3391859)) (node (lf 1450157) (lf 50033618214931) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 2007221) (lf 136904298930389) (lf 8658067577) (lf 131955757547606))) (node (node (lf 1253511) (lf 35737953509409) (lf 106390194929471084095471648) (lf 3211601)) (node (lf 10847144912192706764806) (lf 5436448843) (lf 1062978719843958954) (lf 3416479)) (node (lf 11745452175) (lf 1744981) (lf 68727597867061) (lf 133052584837166)) (node (lf 35737953558569) (lf 12765570287955625000986) (lf 3350935) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 35737953542169) (lf 121510733373595) (lf 3383707)) (node (lf 1499283) (lf 12953526449) (lf 15101296848) (lf 3473751)) (node (lf 100617059360903) (lf 7315628109) (lf 68726792478765) (lf 3441023)) (node (lf 35737416622121) (lf 6241853525) (lf 136905641320661) (lf 113261912113206))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 51133398229021) (lf 3408175)) (node (lf 32437539397651) (lf 56630687883271) (lf 1612345848116297766) (lf 3514795)) (node (lf 15637881001) (lf 14027448523) (lf 1974447) (lf 1966192)) (node (lf 63225878454323) (lf 1540282755446358086) (lf 13872528070710125068344) (lf 131953878499386))) (node (node (lf 1171471) (lf 102816351084699) (lf 121510733389981) (lf 3473723)) (node (lf 14698111115) (lf 14027399367) (lf 66528037642313) (lf 3178861)) (node (lf 129205167055019) (lf 132506252353741) (lf 13577380161131920359472) (lf 133051108442136)) (node (lf 1089971177462849682) (lf 66526963769369) (lf 1711438235534524508) (lf 123159127523406))) (node (node (lf 1466515) (lf 16979959965) (lf 6510338135) (lf 3342661)) (node (lf 160532187676712) (lf 120410416455883) (lf 58830516477995) (lf 3342709)) (node (lf 26941189349415) (lf 133605092925651) (lf 133605898215603) (lf 138548935098396)) (node (lf 1396149973103861810) (lf 136904298930329) (lf 8658034785) (lf 126458467762266)))) (node (node (node (node (lf 1105927) (lf 138554169589866) (lf 1105927) (lf 1105927)) (lf 66524816023593) (lf 120960977617050) (lf 3244315)) (node (lf 1761415) (lf 1679561) (lf 194620672491619) (lf 3359067)) (node (lf 1035927981128999046) (lf 13758980237) (lf 13429788191944845393964) (lf 1245208)) (node (lf 62126769446953) (lf 14832804051) (lf 139104933028053) (lf 126456051843126))) (node (node (lf 5033287691) (lf 7084382990303170461848) (lf 68725987057741) (lf 3522863)) (node (lf 50031738707979) (lf 963883583378350214) (lf 128108608643271) (lf 3309923)) (node (lf 58827026571307) (lf 936862535504150670) (lf 1892559) (lf 85772107743256)) (node (lf 63225610002451) (lf 118761685926086) (lf 136905641107641) (lf 113262583201856))) (node (node (lf 11745222795) (lf 12953542813) (lf 139103322218701) (lf 3375425)) (node (lf 8043618171440365453450) (lf 15638077641) (lf 13282196226605859799080) (lf 3285391)) (node (lf 1053937981860438154) (lf 1080987069898670280) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 7852204085) (lf 119311441764505) (lf 16980549853) (lf 133054732320846))) (node (node (lf 14161436819) (lf 4362592315) (lf 6376054863) (lf 3244363)) (node (lf 12081004712) (lf 129207314800843) (lf 1630361895557480490) (lf 3424633)) (node (lf 11142112670088899674126) (lf 120410953375891) (lf 1099011914909499570) (lf 113261375242286)) (node (lf 12416639155) (lf 9150593986187843240088) (lf 8657838145) (lf 136354072559706)))) (node (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 106115288719529) (lf 1810525) (lf 3195173)) (node (lf 1253401) (lf 1630279) (lf 15705358563) (lf 3490139)) (node (lf 7046832169) (lf 15906611405) (lf 139104396091597) (lf 1523770)) (node (lf 132504104607919) (lf 14564368533) (lf 1135043461982617780) (lf 138550679928886))) (node (node (lf 10403045515) (lf 32439015923739) (lf 68725718491165) (lf 3408183)) (node (lf 14698127515) (lf 1646665) (lf 15504007335) (lf 3457383)) (node (lf 58827026554891) (lf 62127843434569) (lf 1974385) (lf 105563317338136)) (node (lf 133602945179827) (lf 66526963769431) (lf 136905573990584) (lf 126456722931776))) (node (node (lf 13892968591) (lf 12550774941) (lf 139103053652125) (lf 3506497)) (node (lf 14832345237) (lf 1663051) (lf 136905372803273) (lf 3482023)) (node (lf 7315234859) (lf 63227757764691) (lf 63228563054643) (lf 117658213859356)) (node (lf 1515701) (lf 136903762043081) (lf 1056831) (lf 123159664394326))) (node (node (lf 954862087519248530) (lf 4228341807) (lf 106390194929471084095537232) (lf 3457359)) (node (lf 30239724199943) (lf 1053955576194228362) (lf 15772442827) (lf 3219847)) (node (lf 97318524477583) (lf 1089988771796639890) (lf 66528306159669) (lf 126455514972206)) (node (lf 1515577) (lf 1794139) (lf 3227907) (lf 131956428636256)))) (node (node (node (lf 11208351879) (lf 136901614297241) (lf 53332555816989) (lf 3326245)) (node (lf 10330573028833030774792) (lf 56629748359175) (lf 57731273482311) (lf 3408225)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 1135039063399170220) (lf 1785946)) (node (lf 1080961229026328744) (lf 52232775721043) (lf 66528305946681) (lf 119859250413626))) (node (node (lf 13624369291) (lf 11584834533905444192282) (lf 123709890977949) (lf 3522871)) (node (lf 120407060603019) (lf 5973352521) (lf 62129454243913) (lf 3359083)) (node (lf 96218878664843) (lf 12396716465226540220488) (lf 62129454063665) (lf 123155503644696)) (node (lf 133602945163411) (lf 66526963769429) (lf 2072701) (lf 136352327729216))) (node (node (lf 5570453523) (lf 16980123829) (lf 9298167940976811278492) (lf 3195205)) (node (lf 35736342732825) (lf 50033081278475) (lf 1080992019110232232) (lf 3424627)) (node (lf 15906250925) (lf 63227757748243) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 16443154581) (lf 123709622493337) (lf 8658067569) (lf 133055269191766))) (node (node (lf 1499289) (lf 11806492703664705568816) (lf 106390194929471083827036192) (lf 3162451)) (node (lf 100617059377319) (lf 6241755211) (lf 1941613) (lf 3441021)) (node (lf 792729753094504590) (lf 5973385299) (lf 13724918087124272185396) (lf 136351119769646)) (node (lf 35737953558553) (lf 12765570287955624935450) (lf 3449251) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 66524816023605) (lf 120410684874907) (lf 3490055)) (node (lf 1761427) (lf 12953518256) (lf 15101264080) (lf 3490135)) (node (lf 127005875364007) (lf 14027432139) (lf 68727060930637) (lf 3473791)) (node (lf 62125695688745) (lf 7852466261) (lf 136905641320629) (lf 117659958689846))) (node (node (lf 109962438189190) (lf 136902151184553) (lf 68725718605853) (lf 3440943)) (node (lf 32437539397643) (lf 12027664488512367419398) (lf 1612345848116068390) (lf 3539297)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 1925351) (lf 1982578)) (node (lf 63225475784723) (lf 14564384979) (lf 13872528070709319761976) (lf 133053390143546))) (node (node (lf 43433863536651) (lf 102816283967642) (lf 139103053766813) (lf 3506491)) (node (lf 14698373275) (lf 14564270279) (lf 66528037642281) (lf 3244397)) (node (lf 129205167022219) (lf 132506252353737) (lf 16175177937) (lf 136349643374616)) (node (lf 1089973376486105234) (lf 103972048106303450790821912) (lf 1711438235534458972) (lf 126457662455886))) (node (node (lf 1728659) (lf 864793395117523100) (lf 6510338127) (lf 3211591)) (node (lf 1417385) (lf 129207314784459) (lf 1630362445917470794) (lf 3252619)) (node (lf 26941189349391) (lf 133605361361107) (lf 134156727894226) (lf 100067235512366)) (node (lf 1396149973103861798) (lf 136903761928345) (lf 8658034753) (lf 128657491050586)))) (node (node (node (node (lf 2617319431) (lf 133057014022256) (lf 2617319431) (lf 2617319431)) (lf 66524816023577) (lf 120960977551514) (lf 3375389)) (node (lf 1761463) (lf 1745097) (lf 194621209362531) (lf 3391835)) (node (lf 1035927981531652230) (lf 14832771277) (lf 13429788193594314162220) (lf 1277980)) (node (lf 11216124826914795126824) (lf 16443416787) (lf 139104933028021) (lf 128655075131446))) (node (node (lf 2885902347) (lf 9150449853405433594024) (lf 53332555702301) (lf 3211569)) (node (lf 10404224881745549475850) (lf 1035941177416278150) (lf 15638257863) (lf 3342691)) (node (lf 58827831877675) (lf 1712209) (lf 1892527) (lf 95667712540696)) (node (lf 63225878437907) (lf 1777753) (lf 136904835801273) (lf 117660629778496))) (node (node (lf 13892706443) (lf 16980123835) (lf 123709890863261) (lf 3408193)) (node (lf 1286173) (lf 14027399305) (lf 136905372803303) (lf 3375473)) (node (lf 1053944578930204810) (lf 1080987069898653896) (lf 1990771) (lf 102265050841116)) (node (lf 12416622771) (lf 123709622509769) (lf 16980484317) (lf 136353267253326))) (node (node (lf 29139004497941) (lf 4362592311) (lf 1843297) (lf 3342667)) (node (lf 1368103) (lf 120410416439435) (lf 15906726115) (lf 3449251)) (node (lf 11142112670088899641358) (lf 133605092909203) (lf 133605831098546) (lf 117659421818926)) (node (lf 12416639143) (lf 9150562459341049888920) (lf 3162371) (lf 138553095848026)))) (node (node (node (node (lf 9666409167489381498887) (lf 138554706460786) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 106115288719513) (lf 53332555817045) (lf 3227941)) (node (lf 31337759285257) (lf 47834058006599) (lf 16242229475) (lf 3539291)) (node (lf 7046897705) (lf 15906480269) (lf 139104396091565) (lf 1572928)) (node (lf 132504104607917) (lf 16443482325) (lf 2039929) (lf 105565599039546))) (node (node (lf 11476787339) (lf 1414164371814629418) (lf 123709890978005) (lf 3424567)) (node (lf 102814874558611) (lf 5436416071) (lf 1044962122311188646) (lf 3211625)) (node (lf 58827831861259) (lf 62128917192783) (lf 70926084186217) (lf 113259898847256)) (node (lf 133603213615283) (lf 53332287348761) (lf 1121530463204868280) (lf 128655746220096))) (node (node (lf 927837190347636870) (lf 16980074669) (lf 9298167940976811344076) (lf 3522881)) (node (lf 990878240020267148) (lf 50033081294923) (lf 136905372803241) (lf 3506545)) (node (lf 7315267629) (lf 63227623530515) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 16443187381) (lf 119311441666201) (lf 778303) (lf 126458199326806))) (node (node (lf 1253523) (lf 4228309039) (lf 106389051217826615441096736) (lf 3490127)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 15772442795) (lf 3375485)) (node (lf 11879702695) (lf 1089990970819895442) (lf 68727329415221) (lf 128654538260526)) (node (lf 35737953558581) (lf 51133398278171) (lf 3293443) (lf 133055940280416)))) (node (node (node (lf 1368199) (lf 106115288703129) (lf 68725718605909) (lf 3326247)) (node (lf 14563877001) (lf 56630687948871) (lf 57731273482279) (lf 3440993)) (node (lf 12416589993) (lf 12322848423588720623630) (lf 1974507) (lf 1835104)) (node (lf 1466419) (lf 12617996333166656897094) (lf 66527500640313) (lf 123157785346106))) (node (node (lf 13624500363) (lf 12550824107) (lf 139103053766869) (lf 3359035)) (node (lf 12550627475) (lf 7047094345) (lf 62129454243881) (lf 3391851)) (node (lf 102815948431499) (lf 123709085573325) (lf 13577380161132188991568) (lf 126454038577176)) (node (lf 133603213598867) (lf 53332287332377) (lf 68727329366109) (lf 138551351017536))) (node (node (lf 1220755) (lf 12953428125) (lf 9298154428528259072156) (lf 3227973)) (node (lf 53328528777241) (lf 58829174300683) (lf 1117020816129196200) (lf 3506547)) (node (lf 1417357) (lf 12470404365078758055954) (lf 134706483716307) (lf 131951865233436)) (node (lf 1499191) (lf 136903762026649) (lf 8658067553) (lf 136353804124246))) (node (node (lf 1761433) (lf 11806492703664705568800) (lf 123709890961617) (lf 3359063)) (node (lf 96218610196615) (lf 7315497035) (lf 68727060930667) (lf 3359103)) (node (lf 1450033) (lf 6241820755) (lf 13724936101522781667380) (lf 138550143057966)) (node (lf 66524816023607) (lf 12765570287405265141786) (lf 3482023) (lf 131956831289446))))) (node (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 66524279119897) (lf 120960977617098) (lf 3211535)) (node (lf 14429905043) (lf 630857) (lf 1859683) (lf 3539287)) (node (lf 819750800968704134) (lf 14832738507) (lf 68727060930605) (lf 3506559)) (node (lf 62126769446959) (lf 7852499029) (lf 139104664576213) (lf 119858981978166))) (node (node (lf 1138699) (lf 136902151184537) (lf 68725987057749) (lf 3457327)) (node (lf 50031738724379) (lf 127008023060679) (lf 1612345298024710182) (lf 3162467)) (node (lf 1400875) (lf 14027448463) (lf 1925327) (lf 2031736)) (node (lf 32439284424723) (lf 14564384967) (lf 136905641238745) (lf 136351925076026))) (node (node (lf 43433863536647) (lf 12953542837) (lf 139103322218709) (lf 3522875)) (node (lf 120409073868947) (lf 15638012103) (lf 13282160193960348811304) (lf 3309933)) (node (lf 837765199746654346) (lf 1080978823360118984) (lf 16175145169) (lf 138548666662936)) (node (lf 3825639475) (lf 123709622509781) (lf 14020102025498824900700) (lf 128656685744206))) (node (node (lf 12013756563) (lf 1135009372759752860) (lf 6376087639) (lf 3375433)) (node (lf 1482921) (lf 120410282221707) (lf 1630362445917470762) (lf 3375481)) (node (lf 25841409253391) (lf 120410819158163) (lf 134156727894194) (lf 102266258800686)) (node (lf 1396149973036711974) (lf 9150593986187843240136) (lf 8657969249) (lf 131956025983066)))) (node (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (lf 106115288719541) (lf 990912328639266970) (lf 3522845)) (node (lf 14429905031) (lf 1745101) (lf 194621209395299) (lf 3440987)) (node (lf 1384489) (lf 15906513101) (lf 139104127639757) (lf 1425454)) (node (lf 106114751783085) (lf 14832836821) (lf 1117027414004367540) (lf 131953610063926))) (node (node (lf 5033385995) (lf 9150418326558640242840) (lf 68725987057693) (lf 3162419)) (node (lf 10537361547) (lf 1035945575462789254) (lf 15638257831) (lf 3359079)) (node (lf 32438747488267) (lf 53331750412365) (lf 1695919) (lf 100065759117336)) (node (lf 11289920813158069854226) (lf 53332287348821) (lf 136905574121688) (lf 119859653066816))) (node (node (lf 11745222791) (lf 12550840477) (lf 139103322218653) (lf 3440961)) (node (lf 10478164982626875818004) (lf 15638143177) (lf 136904835915977) (lf 3408241)) (node (lf 1417261) (lf 1728595) (lf 64329148555315) (lf 105563585773596)) (node (lf 1482931) (lf 136904298930391) (lf 139104597410012) (lf 138552290541646))) (node (node (lf 46731190542357) (lf 4362592303) (lf 53332555800657) (lf 3359055)) (node (lf 30239724216359) (lf 129206509461643) (lf 15906726091) (lf 3473785)) (node (lf 11142112669538808283150) (lf 133605361344659) (lf 2007157) (lf 119858445107246)) (node (lf 12282388647) (lf 9150593986187843141784) (lf 3187075) (lf 126458870415456)))) (node (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 136902151184567) (lf 53332555817037) (lf 3260709)) (node (lf 48932092911641) (lf 56630151028807) (lf 16242262243) (lf 3318163)) (node (lf 11879653543) (lf 1695823) (lf 1080994218401956012) (lf 1687630)) (node (lf 132504104607913) (lf 14832803989) (lf 66528306077785) (lf 113262180548666))) (node (node (lf 13624270987) (lf 1414164371814629402) (lf 123709890977997) (lf 3473719)) (node (lf 120407060603027) (lf 5973286983) (lf 1908841) (lf 3309929)) (node (lf 10994736874783114616842) (lf 62128917192781) (lf 62129722695729) (lf 117657945423896)) (node (lf 102816619585683) (lf 66526426882121) (lf 136904768684216) (lf 131954281152576))) (node (node (lf 3422773267) (lf 16980074653) (lf 8265136760400524181660) (lf 3547567)) (node (lf 1269903) (lf 58829174317131) (lf 132506789159081) (lf 3359091)) (node (lf 1417387) (lf 63228026216531) (lf 1666395641519816754) (lf 123155772080156)) (node (lf 1482901) (lf 136903762043033) (lf 210015311609918) (lf 128657222615126))) (node (node (lf 12282175635) (lf 1581121) (lf 106390194929471084095537184) (lf 3539279)) (node (lf 56628540137479) (lf 1679437) (lf 15772246187) (lf 3391869)) (node (lf 11879702671) (lf 1089990970954113170) (lf 68727597867093) (lf 131953073193006)) (node (lf 66524279136309) (lf 12765570287955625001034) (lf 3326211) (lf 136354475212896)))) (node (node (node (lf 1630343) (lf 136902151184565) (lf 51133398294557) (lf 3244331)) (node (lf 972878684850651272) (lf 47834057990151) (lf 56631493189671) (lf 3473761)) (node (lf 11879653513) (lf 12322848423588720590862) (lf 1974503) (lf 1884262)) (node (lf 32439284441139) (lf 1540282755513507922) (lf 13872528070710125199448) (lf 126456320278586))) (node (node (lf 112710479093899) (lf 12550824091) (lf 121510733455517) (lf 3391803)) (node (lf 14698111123) (lf 7047159881) (lf 66527500755017) (lf 3457387)) (node (lf 129205167038635) (lf 123709085573321) (lf 13577380161132188991536) (lf 128653061865496)) (node (lf 837769598330101906) (lf 66526963769417) (lf 14020102025498824900700) (lf 117661569302606))) (node (node (lf 12013707411) (lf 16980123821) (lf 9298167940976408625308) (lf 3260741)) (node (lf 53330676293661) (lf 12175328513094859710474) (lf 1925227) (lf 3277173)) (node (lf 1941677) (lf 12470512451469814947858) (lf 134706483716275) (lf 133051376877596)) (node (lf 31339772796967) (lf 136904298930377) (lf 8658067521) (lf 138552827412566))) (node (node (lf 12282175623) (lf 11806492703664705503264) (lf 123709823844560) (lf 3408215)) (node (lf 100616656707719) (lf 6241787981) (lf 62129722712141) (lf 3383707)) (node (lf 35737416622125) (lf 7852433491) (lf 13724936103172250435636) (lf 102266795671606)) (node (lf 66524279136297) (lf 121510733439179) (lf 3514795) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x206638781870e29 0x206e19a84650635 0xeaa40ec2c90521 0x1bfc357481f8526) (w 0x208637686248d5f 0x12e43fb48238d62 0xf0c39e48258fde 0x20a637f864a904f)) (q (w 0x203c3f983c30e81 0x20b60a280089057 0x1c2a32ac6010ca9 0x209c3f7482f8786) (w 0x1bb437548279002 0x1c9a419c64f1063 0xf54148482f905e 0x188637f8620906b))) (q (q (w 0x20de137826d0ec9 0x1bac41cc6ed0d39 0x167a41ec47b1077 0x64004483f8972) (w 0x180c37e85d69083 0x1b9a422c6e71087 0x1bac2d148478dfe 0x1bfc34c46eb8bf6)) (q (w 0x1a6437f86fc9093 0x213623d884b8bae 0x1aca31ec6ff0c79 0x2146253884f8bfa) (w 0x18c2429c845107d 0xbac2034847908e 0x215e01b800890ab 0x1b3242cc3051039)))) (q (q (q (w 0x1b1242dc6fd0dfe 0xa24285865d0dca 0x217e07a816890bb 0xa02430c6210d99) (w 0x106c3ae4863830e 0x21142d148658fce 0x219e38385d6908b 0x5aa434c2730ed1)) (q (w 0x9ac3b3486b8262 0x6f4004486d84de 0x1844378862e90df 0x7820d7c0e3035e) (w 0x7542c9462f83fa 0x17642bc85c090e3 0x614262853e90e7 0x21de0e681be90eb))) (q (q (w 0x216243cc63d0c95 0x102c24084830712 0x874075487b881a 0x21fe1f0848490fb) (w 0x362440c3410909 0x12c004488380a6 0x9ac13f47658eca 0x221e35186a0910b)) (q (w 0x1b4c33948898ca6 0x222e1f185b88ce7 0x1212446c1970509 0x1a8c33a488f868a) (w 0x3aa314c6290ceb 0x5640cb889184b6 0x17ec31a4893850a 0x1bdc37c864c8bf7))))) (q (q (q (q (w 0x2d405c8008912b 0x225e37f868a816b 0x17fc32248998d32 0x227637c863e9137) (w 0x1fe244dc89b0d25 0x17ac3d7489f8bbe 0x225c37a48a18fc2 0x229605780089147)) (q (w 0x229e142815904cd 0xa24454c5f90cc5 0xcfc14848ab8c36 0x12142258447115b) (w 0x10dc45648af8902 0x22ce1b580089163 0x120a381c7030bad 0xf6c148844b067a))) (q (q (w 0xa4245ac8af07c2 0x21f245bc44b088e 0xf2c41a487d8446 0x20d61b483aa8797) (w 0x22e6234846b0fa1 0x5b445dc5fd0c4d 0x13400448bd8ca2 0x23060f981e4917f)) (q (w 0x230e3d5852f0ed1 0x22462c33d0521 0x232605f88c78186 0x168a318c6ff0c61) (w 0x18c432548cb9066 0x23360ce82368c63 0x101a467c5ff0c71 0x234621c848310b2)))) (q (q (q (w 0x19f2469c6ed0d01 0x1b4c382467d8dfe 0x5b4313c5d70c4e 0x18ae300862a91ab) (w 0x19c61d088d30ce1 0x1e4246bc4410521 0x23663c487850766 0x1bda46dc67d0d31)) (q (w 0x7f43fb48dd8df2 0x11e246fc7890f62 0x3aa2ffc5ff0d42 0x13406c48e18322) (w 0x23960c780ea91c7 0x3aa473c6590511 0x17e430d48e98446 0xbb420645f981c6))) (q (q (w 0x23ae02580d88c37 0x2392476c5810b65 0x222413f48e58322 0x23c60a0800891df) (w 0x23ce06080bd0011 0x2247ac2750ed1 0x16042b348f785da 0x22f645e827e91f3)) (q (w 0x22da337c6ff0cdd 0x1be434648fb868a 0x1eea47fc67f11fb 0x11fa480c5df0bb2) (w 0x134c45b82910686 0x240e2d985b70b16 0x2042482c5e50fb9 0x16ba483c7cf0682)))))) (q (q (q (q (q (w 0x17a43dd49098b02 0x17643fb490b8bc2 0x179c3fb490d8bba 0x178c3dd490f8bc2) (w 0x17943fb49118f62 0x3aa488c9110bd6 0x208431a491384be 0x20860f985b28c6b)) (q (w 0x75c1cb80d300e5 0x24560e781f081a7 0x34a48bc8e502ea 0x245447240d380ba) (w 0xbb42034915820a 0x246e1ab87e29233 0x20a437e491d8ffe 0x1ee2414c5d704fe))) (q (q (w 0x129248fc7af06ae 0x12243f849218972 0x1c1e35187069247 0x243c3f985e3101d) (w 0x24962fe86d0921f 0x249e3b683b30ef5 0x1d5c3fc84250fc1 0xa34147834c9253)) (q (w 0x1aee37f86ba869b 0x24ae03c8075118d 0x8e2496c4630e39 0x3a4117492f8262) (w 0x1bb436d422f81ca 0x1b5e37f86d68db7 0x102c208830705e5 0x66608e81988dff)))) (q (q (q (w 0x1c62498c4610e35 0x225413e492d925a 0x3d43f149338b86 0x1aec37a49358f0e) (w 0x18ce37c8632926f 0x14445f49398db2 0x24f60e982669277 0x2249fc6e70b49)) (q (w 0x250e0458941810a 0x1844a2c08b118d 0x252646e86e8928f 0x252e06c808b11e5) (w 0x8da4a6c0c501b1 0x52a4a7c27d10f2 0x254e122895182ae 0x18444aac6f10bd9))) (q (q (w 0x4cc4abc0e30002 0x1be436c412b8256 0x175449c81e28267 0x78c42385a28db3) (w 0x174436c85590736 0x4c40b7439b8baa 0x20240fe87b48db3 0x17bc2f6800092b3)) (q (w 0x17be04180088bdb 0x1bac37d495b8112 0x1b3e46e86ce8dd7 0x15620a6c1570299) (w 0x211c2d246fb8ae2 0x1be4311484783ca 0xe2c22f463f8c7e 0x7ec0fe874492bb))))) (q (q (q (q (w 0x9f443c823892bf 0x99a43cc5d50ba2 0x258e072896181ce 0x25963d381310ef5) (w 0x70a4b3c0c50815 0x1840044969839e 0x1806300864692d7 0x129a323c5710b85)) (q (w 0x18f437a496d81ea 0x25c62fe863692df 0x16924b9c5710735 0x17f432849758972) (w 0x24c6498871c8bfb 0x253a4bbc56f0b9d 0x1b424a7c5d50ba2 0x6a44a745fd8bfa))) (q (q (w 0x253e08b81088da3 0x3624bcc04f0011 0x25f601c897b806a 0x235a4bfc039028d) (w 0x260620388d7887a 0x78a4c1c3910b1d 0x261e13e89858c62 0x26262aa84fb12ed)) (q (w 0x1aca4c5c6d30d7d 0x7642c746b392e2 0x4c4274458f8b9e 0x1af637c86bc92e3) (w 0xdca4c6c1cf037d 0x152428b498f871a 0x264603a80088a93 0x1224275499380f2)))) (q (q (q (w 0x265e3008234932b 0x782430c86102d5 0x1bc433d499981ea 0x19a24cdc6590cf7) (w 0x10d445846698de2 0x267624084851163 0x1c8a4cfc4670e35 0x206439149a1830e)) (q (w 0x269627e85c49347 0x1eea4d3c5930acd 0xf1c14849a98402 0x26b61b484109357) (w 0x1ac24d7c4fd0a81 0x10dc14846b18dda 0x26c61c782908ddb 0x26ce1e383cd0521))) (q (q (w 0xa424dac2c30521 0x18cc34649b787be 0x13e429284948c67 0x26e61c582908d1b) (w 0x16424ddc2a30255 0x26f62d785b703aa 0x168a4dfc4350dd9 0x67412249c18772)) (q (w 0x1ecc24487b49387 0x26264c484e4938b 0x1ace25286b303c9 0x16bc2d9812309b5) (w 0x272609085b6938f 0x145a4e5c98b09d1 0x273e2e789cd82be 0xcaa4e8c49d0a7d))))))) (q (q (q (q (q (q (w 0x22b446480d7003e 0x274e20384370822 0x101a462c33f1189 0xa124e9c9d3086a) (w 0xcf44dc49d582fa 0xcac24089b9867e 0xeaa4ebc3a9074a 0xcaa192c485064a)) (q (w 0xc941d383c7118a 0x13406c803b13ae 0x2766234871a93af 0x66c4edc1d30509) (w 0x1c5a4eec0e701d2 0x1bd42e249d993b2 0x275c4ec46038c06 0x255432c49d79282))) (q (q (w 0x124a32cc2890002 0x277e29689558a52 0x27860cf81a712ad 0x278e2e581d90b25) (w 0x73c4f2c9df0acd 0xe2c24049e793ba 0x27ae0ac828493d3 0xa424f6c267045e)) (q (w 0x27c64ee89ef868a 0x27c40e1824513d9 0x364004804b006a 0x26f4165829093e3) (w 0x10ec21c843713e2 0x1f41d284850902 0xd841b588c9011a 0xeaa1b5c9d706d2)))) (q (q (q (w 0x10dc21a8485136a 0x275c1b584371366 0xc1416489aa936b 0x26d420384830902) (w 0x159a1b5c9d706d6 0x22c1b549ab890e 0x1214186848086d7 0xa2c14783ed136b)) (q (w 0x1f0423387be93af 0xdac38c48b99172 0x18406c49f1933e 0xbcc294805493e7) (w 0x104420583070652 0x1c05f80d900ca 0x12024fac9f1000a 0x9124fbc48310b2))) (q (q (w 0x11ac38b49f98372 0x22ae45580e293f7 0xdac4fdc9fb0e31 0x120c164848093fb) (w 0x28061c885ce93ff 0x280e1a185450522 0x27d64fa893b13f9 0x27f6201840113a5)) (q (w 0xc8c4e983891189 0x3644fe84830902 0xdac4fd89f113ea 0x1f44053875286d7) (w 0x27c6290871693a7 0x76413449f59346 0x19404849fd8b96 0x1ef2502c411135a))))) (q (q (q (q (w 0xaaa503c5dd0bd6 0x23bc23b4a09858a 0x1164147845a91df 0x116e35186d488b3) (w 0x110436ac2e50819 0x28361ca85649417 0x16ca507c3650816 0xa02091c5af0246)) (q (w 0x164a318c1e30c62 0xc1c2054a118722 0x6e42b64a138822 0x1fcc1e7880e942b) (w 0x211250bc5eb0bca 0x212c23b4a198ae2 0x286e47e87009097 0x106450ec5d707ee))) (q (q (w 0x78a50fc4610bba 0xd5c0d483f90c66 0xb6c32c463384e2 0x57c2e74a2185aa) (w 0x101c01d82f29447 0x57c0754a258816 0x28a62ef827c944f 0x232e2f288cb04f9)) (q (w 0x1a2a28cc3130a31 0x1392301c3f70c06 0x236c23d468b89fa 0xd4432c4a2b8742) (w 0xf6c1484a2d86b2 0xf644db4a2f87c2 0x27be1a189ee936f 0xfdc35f86d30d21)))) (q (q (q (w 0x169235fc2d909d6 0x1b4e25c83c3107a 0x19b241ec41907f5 0x416f85f70c92) (w 0x116e22d86a08cdb 0x14f2350c1b90acd 0x362518c4bb0672 0x6742b44a338166)) (q (w 0x233e4678684946b 0x15bc51a4a3783c6 0x28e611280ea946b 0x1a06340883908ed) (w 0x27e241cc3350a79 0xcc423d4a3b828a 0x28fe1e18476947b 0x1c1e2eb87070d09))) (q (q (w 0x212a520c7010bad 0x10644254a43885e 0x1bdc37c8700948b 0x16fc37cc5d70def) (w 0x198e33182888e03 0x1702523c21301d5 0x22542e24a498dea 0x1bf442484729497)) (q (w 0x1a1635186848dfb 0x1bde2eb86f70b89 0x1c22424c14510dd 0x175c11d8a4d8c02) (w 0x18ee32b863a8477 0x293e2eb81e30e12 0x7c1d54a518402 0x2956070884a94a7)))))) (q (q (q (q (q (w 0xeaa52bc1f30509 0xeb452cca53055a 0x297619a854094b7 0x11fa52fc3cf138d) (w 0x740844a61879e 0x298a532c1f114c7 0x21c42c981f101ce 0xc4c187847e94c7)) (q (w 0x29a61c689c694cf 0x3aa42dc85b0bad 0x12e42504a6b8432 0x1a74469839e94db) (w 0x29c610981f094df 0x29ce2c281b30acd 0x6fa32ec65d0511 0x13342d74a75847a))) (q (q (w 0x29e61c685ae94ef 0x136a53dc5810b9d 0x10dc2034a7d8242 0x46c26d4a7f85ca) (w 0x2a062b785c28237 0xac1704a83938e 0x2a1646d847285c3 0x19841444a878742)) (q (w 0x2a2624385648cc3 0x15942b681d10b25 0xa24454861c9517 0x21760aa885c8c3b) (w 0x2962454c6e10af5 0x1bf42eb4a8d879e 0xd641a88a208dfb 0x266e4cd828886b3)))) (q (q (q (w 0x1a4a510c3dd0b65 0x32420846938d46 0x293652685d6951f 0x1d9a548c28f068d) (w 0x10f42e7476784e2 0x2a561e38a589527 0x173a526ca4d046d 0x2a662c38a97888e)) (q (w 0xfe254dc19501d5 0x121250dc5d71436 0x173a54ec483071e 0xa7418d4a9f916e) (w 0x2a8e14e881a9543 0xeaa552c0630011 0x83446542a98552 0x2aa60fd8280954f))) (q (q (w 0x268a555c2170b65 0xe544f149a384ee 0x285e2f48a1693c7 0x27d241fc5e1107d) (w 0x118441e49f584ee 0x21d62f08874907b 0x18ba556c26b04f5 0xa0c48a462f84da)) (q (w 0x28ae2318a2a922b 0x23ba501c47d1405 0x118452248ef8bd6 0x2a1e2318a86948b) (w 0x2369c5e30da5 0x17dc00045f58bea 0x17c62f880008bef 0x52000c5f30001))))) (q (q (q (q (w 0x184407140158c0a 0x181630980e28be7 0x38a308c61501c5 0x186407146138c2e) (w 0x185632d828881c7 0xb02144c65f0511 0x1c242eb42c18cce 0x175e38285d68c2f)) (q (w 0x52304c6a30c11 0x195c30740158d46 0x186637886a68c1f 0x18122f8c6f30be1) (w 0x1bcc30a46058de6 0x637280008c2b 0x1972308c6e50c21 0x1b2c35446578dca))) (q (q (w 0x184e36586128cb7 0x17d2144c6cb0511 0x1a5c33045f58d2e 0x17de32485f68cbb) (w 0x2ab22a4c30f0a91 0xa0c48b46498bbe 0x1986139892e8cbf 0x2912333c3451405)) (q (w 0x119c31946978bba 0x1a8e0ec89e68c67 0x3aa353c30708fd 0xb6455046a98b0a) (w 0x1b9605382368d97 0x1702378c1eb10ed 0x130445546f392de 0x640484705897e)))) (q (q (q (w 0x1c03489528e13 0x24be421864a922f 0x15024f3c85b0a81 0x65c07545fd8bfa) (w 0x2832522c1951407 0xe342b64a0d8716 0x273454b4aa18ace 0x2ab60608008952f)) (q (w 0x29c2e288a307f5 0x160c53b4aaf884a 0xa7c14a86589563 0x36401880d49567) (w 0x23f45204ab5815e 0x2a261a78a88956f 0xdc255cc06506e1 0x121c2b64abb80d6))) (q (q (w 0x1740eb8070957b 0x17dc3564abf81aa 0x2b0601a814a8bef 0xa022fec5fd04fd) (w 0x20cc2d24ac3925e 0xd3c2b448338502 0x32a563c19d158b 0xd3c55e4ac9800a)) (q (w 0x4b44554abd833a 0x26ae0ce89aa9597 0x66a566c4fd0ded 0x13f44f3496192c2) (w 0x2b3e1a7839e93cf 0x27e2568c34f0815 0xc14203495192a2 0x10dc530836915a7)))))))) (q (q (q (q (q (q (q (w 0x228e45183f895ab 0x180a56bc6f50b85 0x28e2301c4fd05b2 0x24bc13e4ad9843e) (w 0x2b760be8a5695b7 0x228e05388a30b85 0x170c372855107f1 0x2b86041893a95bf)) (q (w 0x1ada571c56f0aa9 0x197436346b78cba 0x1ad426345098a12 0x262c34144c78c0a) (w 0xa74244839d09ca 0x120a35ac35705b2 0x18b40c646c7865a 0x1094451418d8c0a))) (q (q (w 0x18b612c80ea8c0b 0x228e28385051155 0x1664142817d0a85 0x5640cd4ae583e6) (w 0x2b942d24ae7850a 0x1b9c2cf86cd0dce 0x2ba642d853c95cb 0x29e2575c4fd0a79)) (q (w 0x162c4e74a798a8e 0x2bbe2c585ce95db 0x2b7e21280a715bd 0x23ba578c29f0cb1) (w 0x266c1af4af381be 0x266e16c8a1c86bf 0xa4250ec3350df9 0xa1257ac45108a6)))) (q (q (q (w 0x17e436448e991d2 0x28061c78a008d93 0x38413e4af78b1e 0xa4c1a783aa95f3) (w 0x206c57ec3f715f7 0xeac032837495ff 0xa7e14f83a09603 0x2c0e2d281cb0af9)) (q (w 0x2c162c383630ac9 0x159a581cb030b3d 0xbec18d45898b12 0x1940044b0785fe) (w 0x155402d835c9613 0xb8418d405b8aae 0xc0c42e42e1863e 0xd7625c853d0a86))) (q (q (w 0x2c2e18182fb09c9 0xeaa586c5f90d71 0x222423b4b0f854e 0x2c4e5068a8a9623) (w 0x52a58ac2f10819 0x15a258bc24504aa 0x29bc23b4b198b96 0x2c6e4b4824494df)) (q (w 0xdca58ec64b0501 0x29fc58fc40d00d2 0x2c86147843705ca 0x2332591c9ef0905) (w 0x233620585690142 0x2c960c5820b0c91 0xe72593c92f1109 0x1ac48b4b29853a))))) (q (q (q (q (w 0x2cae14e83a0922f 0x228c105818b04f5 0x17142e185790aee 0x34e069809e965b) (w 0x1202597c5050a79 0x2c02598cb23078e 0x1562599c28d0586 0xbcc2064b35869e)) (q (w 0xdcc003806905e7 0x6e40f84b37944a 0x27c02e80729673 0x2cee12a80ea80bb) (w 0x2cea59ec08b0011 0xd3c1d14b3f84a2 0x10fc1484b418816 0x187c09b443f8886))) (q (q (w 0x239a09bc1510c22 0x219a0a8c2e10cd2 0x1adc26444438bfe 0x187e02180d88bff) (w 0x26225a1c5130b9d 0x102c206834f05a6 0x2d161d685b29313 0xf241484b4783e6)) (q (w 0xebc2394b4987a6 0xf741484b4b884e 0x89c1424b4d87ca 0xe3c186881c969f) (w 0xa3426989bc903b 0x2c7e58f840696a3 0x102a5a9c2270b6d 0x7b408340b7816e)))) (q (q (q (w 0x2d5625a801d0232 0x2d5e2c682110b61 0x282c287824109f1 0xb2c4de4a0b85ca) (w 0x14e42e24b59851a 0x1c0c36d855496b7 0x2d7e25b84a496bb 0x13445b0c2190b6d)) (q (w 0x136c073859096c7 0x2d9e16984f896cb 0x3aa5b4c1b70011 0x7c5044b6b8362) (w 0x2ca61ab8b2896db 0x48c0754b6f8e0e 0x19bc44b8afe96e3 0xc4c184840695ff))) (q (q (w 0x2dce2208a7a8613 0x2d225bac25d0c59 0x2baa5bbc3690612 0x6d42b44aeb866a) (w 0x2ddc5b94b798b0a 0xcd45434b739692 0xa442898a7a96ef 0x159a5bdc36511ae)) (q (w 0x299255dc5651576 0xe2458f4b7d8372 0xb8c58f485590aa 0xa342c589c696ff) (w 0x2e0e1c682909703 0x2e16473866905bd 0x2e1e26a84cd0211 0x15542ad81c90afd)))))) (q (q (q (q (q (w 0x2e2e1da839e9713 0x16ba576caed0521 0x2bbc1484b8d8596 0x7cc2da4aef91ae) (w 0x10325c8c56f171f 0x47c02e443f887e 0xa44287858e9727 0x20ee41d8476972b)) (q (w 0x185400986650549 0x97c44840138946 0x19961468456854b 0x2e5e0c4818b0bf1) (w 0x2e6626080f10945 0x22a25cdc1c7035d 0xc1c4d848a98cba 0x219c34983fa973b))) (q (q (w 0x2e862c18564973f 0xdec1af4ba386c6 0xa2c14783e686bf 0x2e9601d80d887cf) (w 0x1b825d3c1bd0489 0xd9c2054ba98cba 0x2eae09a84ea86cf 0x1b7205bc36f016d)) (q (w 0x144c2c74bad8d0a 0x8a42db4baf851e 0x45c0834bb189a2 0x173c18789cc9767) (w 0x169429d8280976b 0x221c418864b08f6 0x14ee43387031086 0x1025dbc45b0a85)))) (q (q (q (w 0xe7a020c0d502ba 0x12e42a1415d86ae 0x232e2b888ca9773 0x2e5244dc89b0471) (w 0x6740f84b95916e 0x2ef62c685b29777 0x16ba5dfc3950521 0x22da5e0c5cf103a)) (q (w 0x2f0e242848307be 0x7925e2c6010471 0x26da5e3c6950c76 0x8942db4bc9867a) (w 0xa140908ae69797 0x2f3e12380ea979b 0x16c45e8c3910b21 0x39c074819a97a7))) (q (q (w 0x15c437585c28337 0x15dc45146eb8ba6 0x174c3234bd58af2 0xfe25ebc69b11ba) (w 0xed43b64bd9814e 0x2f761248ad897b7 0x5aa5efc8df0b41 0x8343c84be1824e)) (q (w 0x2f9603e872e97c7 0x2f920a1c1430489 0x11b43c888d90786 0x2f9e497864897cb) (w 0x2fa626184c51145 0x6ba5f5c1450489 0x81413e4bed80ae 0x9f40e585c297df))))) (q (q (q (q (w 0x5fc0c185f297e3 0x1134224829097e7 0x2bce20d8af297eb 0x2fde0bf818301c5) (w 0x9125fcc0c50821 0x5cc5d94bfb839e 0xe242b241738036 0xe241b84bb38722)) (q (w 0x2156175885497fb 0x101a376c38f0dd9 0x3625ffc40d00d2 0xe2455c4c018162) (w 0xfac14683ee9573 0xfbe5d48b0287d7 0x20ca581c2230509 0x159a419c1870972))) (q (q (w 0x16fa601c1b50b0a 0x2a2434545bf8b2e 0x2f3e1248bce9513 0x1cea330c0a70cc1) (w 0x30160fd88df07ae 0x102a603c27f0e29 0x1ac42514c0991ae 0x26f45b289c69817)) (q (w 0x19ae308866a937b 0x7cc2aa893903c9 0x24e62d785b70ade 0x21864d7813110c1) (w 0x261a5b2c68b0ff1 0x261e2ea85d103f6 0x30360ac81cf04d1 0x261a607c1ef0489)))) (q (q (q (w 0x7ec3184c11833a 0x15940e881be8c63 0x140c2e04c138ada 0x25164a280d8982b) (w 0x15b260bc3690ad9 0x30661b4856503a2 0xda460c81bf0ad9 0x30760a08b1a9837)) (q (w 0x18c62ea85d10c61 0x1ce22fbc5f7091d 0x149c3f84c1f81c2 0x301660287889843) (w 0x13aa611c8250fe5 0x91c0e14c25890e 0xc4c28d4c27848a 0x18fe31f82349853))) (q (q (w 0xa42615c0c301b1 0x21449d4c2d854e 0x1c742328717125a 0x24c44968085128a) (w 0x24c60d48558925b 0x5a24a2c1330ab1 0x6a40f04c2f8c56 0x17c430380489863)) (q (w 0x17c60c38aa88093 0xb94206831309f1 0x18fe31f816e8c0f 0x1c3a554c5710b41) (w 0xdcc2084c3382da 0x2cc222840c986b 0x18845f08244986f 0x17c4318864b033a))))))) (q (q (q (q (q (q (w 0x18860c385d50ba2 0x2a3c1b9838b0819 0xc00380908c63 0x25ce0d4897297c3) (w 0x5a411a80ed1775 0x2a925ddc62b0c02 0x170261cc1f10112 0xe2c1b949499292)) (q (w 0x30f607a87ee9877 0x42261fc0790011 0x258e0f8808912c6 0x3106138819f0469) (w 0x120424284491189 0x31165e484829887 0x261a623c92d0902 0xb1415749878352))) (q (q (w 0x31262448556858b 0x13e2625c5810d41 0x173c18381cf14ea 0x8f427c4a758a1e) (w 0x1032626c5cf07fe 0x313427785cd047e 0xb3c55d85b110ee 0x1ac53a82911692)) (q (w 0x2ecc2c085670aca 0x21dc0e68b3a94eb 0x1ac53a85b30246 0x29d62c085670aca) (w 0x5ba626c29d063d 0x10dc1f446278c4e 0x22c55c8079081a 0x15945d982cf0522)))) (q (q (q (w 0x20dc47a8780989f 0x212427b8c4e906f 0x136c07381bf0486 0x159c2b2806b059e) (w 0x35414282688487 0xc56189831501ab 0x1e2247ac6970f5d 0x9d43884c3d987a)) (q (w 0xc1c18580d4989f 0xf5c038831509f2 0x16b453a86071576 0x136c073812101ca) (w 0xb3c148856700d6 0x2aea06ac5651766 0x15945d9830b874a 0x6fc06a80c5062b))) (q (q (w 0x136c2b3806b01ce 0x3562b282cf0486 0x31437686d5136d 0x24b41ef83cf1576) (w 0x10dc20642439766 0x21dc4db80c505ca 0x159c03580d50b62 0x4fc27c45ad8aca)) (q (w 0xfa411480eb0a22 0xa440e6828b05ca 0xc82288c06b10ee 0xe7434186730c3e) (w 0xc7236ac3ad053a 0x78431b86730c3e 0x1f4c13a80f5066a 0x1b543c2876d0fb2))))) (q (q (q (q (w 0x28dc5c5463783e6 0x1e2c39e86d584ea 0x28de3ea87ef0ee6 0x3d40f088cf1715) (w 0x1e0c3df873504ea 0x28dc31b87c30ed6 0xb4c20282eb0a52 0x18de0f9834f033a)) (q (w 0x1f0c39a86d50ed5 0x1e0c3df85270a52 0x233e4cc870e8dab 0x233c4ccc2750e1d) (w 0x2d2c215815098a3 0x1e4c2f3833516ee 0x1a64628878f0f12 0x1a0c33e863b0ce6))) (q (q (w 0xeb414e839d0d0e 0x314e062840c96ef 0x18e444384730826 0x1f4c62885db066a) (w 0x2ddc3c287df0fb2 0x14a42938a370daa 0x144415983e50c6e 0x137c1f983690b5a)) (q (w 0xeb41a7819d14ea 0x21dc12181f31766 0x159403580d50b62 0x92451c40d58ace) (w 0x3541854243839a 0x11da06acbb30aca 0x149406a430b885e 0x17a440840d58a3a)))) (q (q (q (w 0x16b603e822a8a23 0x73407588770492 0x159403581230b66 0xc7231bc0d50ace) (w 0x1e41154639866a 0x73417882430012 0x20e2121c06b10ee 0x57c27c46d58bce)) (q (w 0xa3431b8abb0486 0x4fc28e8525138e 0x48c43b81cd01d6 0x159403580d50b66) (w 0x265c30b40d58ace 0x7360628244827f 0x42a121c2750ecd 0x1c42085c17b0a5a))) (q (q (w 0x9c43894637842a 0x14bc51246378c6e 0x20e612480ea8ecf 0x25e24cbc223043a) (w 0x265c31b49798096 0x265e627870e8c6f 0x1c5251bc619091d 0x2a8443846378c6e)) (q (w 0x20ec2d148718ace 0x21a643487949077 0x28e63d9829d0f59 0xdc2302c3570c09) (w 0x9ac3894b778716 0x3146137870e989f 0x36262ac26d0e21 0x1ec03c80750eca)))))) (q (q (q (q (q (w 0x1d9631b826d04de 0x315e08e811902f5 0x316620c841b0ec5 0x1c4a62dc0c10e25) (w 0x316c0048c5d817a 0x317e479879c98b7 0x313a62ec26b18b9 0x18dc03c8c5d155a)) (q (w 0x4e438746378eca 0x1d9610780ea8273 0x313e39880dd0e99 0x31763b083c30e55) (w 0x31863f583c30e71 0x21a2631c2730e1d 0x974075486990da 0x9c6138871090db))) (q (q (w 0x1d32632c08d0e26 0x1232633c79d0836 0xc6a634c5f90d5a 0x315c0854c6b85b2) (w 0x25e44a58c648217 0x315438a4c57810a 0x1ed4136878c98ab 0x2144bc894a98cb)) (q (w 0x31b662887149297 0x1562637c26f0e29 0x87c07546d78dae 0x31ce109876498e3) (w 0x31643aa842f0fd9 0x31d62b8880698b3 0x31de39485710e49 0x20ee2ea85d31075)))) (q (q (q (w 0x31e628e851f0925 0x120463dc9b508b9 0x31fe046899698fb 0x31fa640cbb31515) (w 0x1a040ae4c5798ae 0x31fe244878a8d03 0x146a641c29d0f15 0xd430384f90a3a)) (q (w 0x9040bd4607806e 0x321e47980d8990b 0x362644c979132d 0x322e4cb80b112f2) (w 0x1e2a644cc8901b1 0x1d3a646c7b304da 0x1212647c74b04da 0x19c43654c91875a))) (q (q (w 0x120424183ad065a 0x1754209841b0f62 0x32443d84671853a 0xc6c40d83a1065a) (w 0x1a44347867311a6 0xb6414e867107f6 0x14b446187b7191a 0x1ebc0b085d50a46)) (q (w 0x9b44a587ad018a 0x19c64cb80a10e22 0x323c338852918c9 0x19c66448c8b132e) (w 0x5ec347c24711c9 0x5c46424691809e 0x2b162b78ac482e3 0x13c00e81710d21))))) (q (q (q (q (w 0x243388c89132e 0x1eba0b8cc890182 0x362338c78704da 0x1c52348c171017a) (w 0x19437f4c6584da 0xa3422e4c85800e 0x31644944c898516 0x322e64489fe9253)) (q (w 0x1a464cb81790d21 0x2f434880630489 0x894142417182e2 0x32361d684808d23) (w 0xb3c08d4c8f8826 0x32562d885b31927 0xe44146811b0b6d 0xd2a08dcc950b22))) (q (q (w 0x11e21a4c3490516 0x12e429f434b866a 0x32662af8494992f 0xb6443386750639) (w 0x147c26e4c9b88d2 0x9b452a44dd8a96 0x3276236892d0bd6 0x11fa64fc11d0a95)) (q (w 0xb641fd4ca193de 0x2c0400282ac9947 0x13f457442ad86ea 0x4c42734ae98bb6) (w 0x329617880089603 0xa42314c62902d9 0x178c40b4ca7899e 0x1ec2486c90d0ff2)))) (q (q (q (w 0x2b0a44fca07113e 0x281e07085eb03f6 0x214624488510bad 0x2e7e13980a7173d) (w 0x1cc2493c9270ee1 0x1cba654c7a70772 0x22655c7910772 0x85c2db4cad8112)) (q (w 0xecc1dc873a995f 0x1d141da87f69963 0xf0c39b4cb39962 0x84c1424cb58fa6) (w 0xb2c5df4cb78322 0x2efe24289b50902 0x32ee2d98cb98b6e 0x2a4265ec26b0e29))) (q (q (w 0x32d43ee4a91851a 0xed43df4cb39966 0x7440f84cbf8e6a 0x330e366853c9983) (w 0x331621b82e70811 0x331e1d582c714b1 0x33263f883b50e7d 0x71216fc66b05bd)) (q (w 0x11fa335c1f100c6 0xb340124ccb865a 0xa2c517888e999b 0x5745d6855a999f) (w 0x102c4944cd186ae 0xa542ff4cd38826 0x1e3c19a878299ab 0x336621d887a99af))))))))) (q (q (q (q (q (q (q (q (w 0x336e24183c71189 0x1bb266ec9b30909 0xa3c1f44cdf879a 0x56c2a44ce18516) (w 0xdae1b5892c82b7 0x32d22a4c3a51571 0x161c5494ab99962 0x32c62ef88849527)) (q (w 0x191a4d7c5db135d 0x176c4d246478bb2 0x338e233815c996b 0x2d2a365c4690d95) (w 0xb245994b4b88c6 0x2ca62348b289667 0x30125f7c5d917dd 0x179c1a54c0584ee))) (q (q (w 0x2be62f58af88697 0x2dba575c5e715d5 0x9ac5794b6f88d2 0x17c613685f095e7) (w 0x32124c3c0db130d 0x14a43b34c85817e 0x335614e8cd48ecf 0x2862429c5e110a5)) (q (w 0x11a435f4a198bb2 0xa7e235829e8d7f 0x24ca50ec5e71439 0x177c5f849338bbe) (w 0x2c9e1358b2697e3 0x181a135c26b027d 0x9b450340338066 0x20ce13788328c0f)))) (q (q (q (w 0x2b92503c5eb14a9 0x9cc5dd4a558bc2 0x28c62f38a3095cb 0x2e2a5a5c5dd1695) (w 0x119431c4b8b88c6 0xd2e232834a8c73 0x3072579c46115e5 0x17a42f84bbb800e)) (q (w 0x28762328a1c8be3 0x2c9a4cdc4691335 0x177c1354c1d8bbe 0x1ad623586b484d7) (w 0x2182419c5e91065 0x17841ae48618bb6 0x934123859286bb 0xec20182f499cb))) (q (q (w 0x269e55089a699cf 0x102a0a6c14d02f5 0x12242514ce98826 0x2b260018ac899d7) (w 0x2aba676c5230e1d 0xa742524aaf85b2 0x33c612e8c7299df 0x140844cf3850a)) (q (w 0xa7440141c5838a 0x8445354cf58f9e 0x4160828c9494d7 0x5ea67bc5c30e51) (w 0x33e602580d90072 0x33e667c895b04e1 0x205a363c4130d8d 0x36267dc8030972))))) (q (q (q (q (w 0xa1465e4cfd815e 0x7b61388cf903da 0x275c24189b10909 0x33e620d871a9363) (w 0x1c3a67fc4b90e3d 0x13220f6c27303da 0x45c3354273961a 0x30e408180088993)) (q (w 0x34062978716961b 0x318c65e865f04e1 0x12e440941ed83da 0x12e440442718ffe) (w 0x12c6154c638ff6 0x340e0ec85b0997b 0x34163f08ce30fa5 0xb641fe4d078fea))) (q (q (w 0x342e2b587249a13 0x170c686cbd50b89 0x1f6c2b887de9a1f 0x344e16c84ea9a23) (w 0x1c4a18dcafd0635 0x6e44384afd83da 0x269c08084929a2b 0xf0c217883a9a2f)) (q (w 0x346622689b29077 0x2ce2363c6c70a85 0x31ca68dcb7d022e 0x347e1428d1d8492) (w 0x2032690c38d0b21 0x1faa691c8110ae2 0x1e12692c761084a 0x12e42d04cab9956)))) (q (q (q (w 0x34a61b485649a4f 0x2a3a695c36914a5 0x2a042d94a8f85e2 0x32d436789ae9a5b) (w 0x9141298b6a8d9f 0x34c65cb86629a5f 0x16da699c3b919c5 0x156269ac2cb0592)) (q (w 0x6c42c84bad975a 0xd3c67445918372 0x34de33e8d3299d3 0x34e62ec86f90c8d) (w 0x2b161fc8ac50b85 0x219c42186930dea 0x2f4e5e98cae9a77 0x210c56b4d3d89aa))) (q (q (w 0x16c45e885b695af 0x350611284d11a7f 0xa14240811f01a5 0x8041dc88469a87) (w 0x351611285b0908f 0x31c26a3c1a903c5 0x1a82638c5b11a8a 0xf44d64d4583b2)) (q (w 0x8ac2d940398072 0x352e48b85689a93 0x35363e280f50f05 0x1c7a6a7c1310e25) (w 0x354e3888d5181ea 0x1c826aac5810b61 0x1adc2654d578262 0x1f0c16c87e08d6f)))))) (q (q (q (q (q (w 0x356e0cb86909ab3 0x3d43594d5d854a 0x1dfc098878c8d67 0x35862f184429abf) (w 0x21326b1c0dd0e15 0x7b46184d658bc6 0xf0c2f184729863 0x30be61786169acf)) (q (w 0x35a63c880f51001 0xb1e16382cf1069 0x35ae16182c91069 0x18c00482ed198d) (w 0x34ac41a85690956 0xa445ce8395141a 0x102c50989ad058e 0x176c2eb42c786d2))) (q (q (w 0x7b45264d6d83da 0x35be07a870e949b 0x18bc251856f1355 0x20c42fd86b10b42) (w 0x26ae0c3827e8c5f 0x7c26b8c1a703cd 0x13445e54d73842e 0x24c61ab89309aeb)) (q (w 0x2d1265dc3e31975 0xb643fd4b458ade 0x35de18f831d053a 0x35e64d088190f6d) (w 0x1e346bdc0f50ff5 0x1ed26bec16d10d6 0x9ea6bfc80b0c92 0x292a288c6490a22)))) (q (q (q (w 0x203a525c6490bbe 0x2c026c0c5e90bca 0x7f45614d8389fa 0x282c294897e9587) (w 0x6e42b4497f89f2 0x7ec4c285f09417 0x36161c883ec930b 0x361e4ef84f50295)) (q (w 0x197244dc89b07f5 0x83457c4d89884e 0x2cbe19b8b2e9b17 0x110a6c6cb970dc5) (w 0x109c3314b5b96b6 0x36342bd44278856 0xefc51e4d8d8396 0x36262158d88947b))) (q (q (w 0x31a26c7c54d0cd5 0x9ca6c8c5710af2 0x3c07c4273822a 0x11ca07cc16902d6) (w 0x7dc2fc45bf8b7e 0x16642e041f783fe 0x3d425145998a7e 0x1942b64d938972)) (q (w 0x262c2734d958376 0x36661b785689b2f 0x16ca6cdc4cd0b61 0x365c6b64d9d87c6) (w 0x2f1430b4d9f89fa 0x15b45508370978b 0x171427083fa9b43 0x237447e8ac489c3))))) (q (q (q (q (w 0x368e6c480e2958b 0x2dfe147843716fd 0x36962c2821f0b65 0x2426d3c33d145d) (w 0x7b44214da9809e 0x36b61f28af49b57 0x26da6d7c30f145d 0x106c5ec45138a26)) (q (w 0x15fe1bf857e9b63 0x120259ac56f1669 0x21126d9cb2307b2 0x16ba6dac92d1966) (w 0x106c22145c98b92 0xae42654db783da 0x255a265c4a3094e 0x32e46ce4db9808e))) (q (q (w 0x367621b89b69973 0x4bc07980ef13c1 0xefc2394dbb8252 0x7b4098813e9b7b) (w 0x36fe4db888e827f 0x26da6e0c9b70909 0x370e2418485089a 0x156a6e2c01900a9)) (q (w 0x122c2bfc5570afe 0x17cc2fc86190dc6 0x37262488a749b8f 0x6fa6e5c12902d1) (w 0x36bc57b4dcd80d6 0x36be21c84830902 0x12d26e7c8b70901 0x2fda6e8c525092e)))) (q (q (q (w 0x1a241e24dd39b12 0x4c411a43c58c2a 0x8d402b8b9a8d13 0x367a5cdc1ed0472) (w 0x12242ad4d9f8912 0x375e1df835c9bab 0x29f26ecc0770011 0x29f64768d55059e)) (q (w 0x163426d82cf0b65 0x6cc2c44ddb96ae 0x1b26364850c8b13 0x13aa6eec6e30afd) (w 0x377e2448a410d7a 0x37860e781d303e1 0x25c26f1c2970941 0x3ec335497185b2))) (q (q (w 0x120c6ce84849bcb 0x13340c98a649b3b 0x23d43de4de7842e 0x37a61ab86fa91eb) (w 0x37ae40b84190fd5 0x9a6122815704d1 0xcaa6b7cd6f0e3d 0x106438d4ded8526)) (q (w 0xec41d788aa9bdf 0x37ce14e896c9be3 0x37d62b0856301a9 0x37de23b83b30e4d) (w 0x37e6386842f0e51 0xcd43914dfb9bee 0x10bc3864dfd8e2e 0x3806472870e9bff))))))) (q (q (q (q (q (q (w 0x1642701c8f10489 0x23c43874591872a 0x38162ed87f291e3 0x16c41c782cf07d1) (w 0x7ec3854e078b66 0x2b5a705c7111c13 0x2f8c3974e0d8832 0x26a43994be392be)) (q (w 0xed438549a992be 0x1ccc137872c9c1f 0x384e0c388289c23 0x2dc270ac5811575) (w 0x216c2a14b718b02 0x1c742f5871490b7 0x235607a88d49c2f 0x214270cc1fd0e4d))) (q (q (w 0x1c3270dc0f5053a 0x1c426fbcdf70836 0x387e3938e1d83fa 0x301a52ec18714b9) (w 0x1dc2603c6a50caa 0x1dca710c7b104de 0x1dbc3b587791652 0x297422d834a9c47)) (q (w 0xcd45db834a88b7 0x37be6f78728976f 0x22261a5888910c5 0x10a621684290cc5) (w 0x10b607a86291899 0x2932314cdef08ed 0x29c3a84e25833a 0x4043354e278f82)))) (q (q (q (w 0x38ae15a83a09c53 0xfea716c4cd0b6d 0x290422188fd05f2 0x2dac5324e2f882e) (w 0x162e2c585b29c63 0x38ce14884d30b6d 0x22a24b2c9651011 0x61c5614e35857a)) (q (w 0x17a47094e378bca 0x38e60d48a4c9c27 0x6000860b0159 0x1d6a056c19d149d) (w 0x37c386460b85b2 0x36f61988dbc9c77 0x38f611085850b65 0x1692677c0f519dd))) (q (q (w 0x38fe2f581fd0766 0x1f22720c29d094d 0x22f2721c7c709fa 0x37c3a848bd84de) (w 0x6a41ab855a9c8b 0x17ac06f88289c8f 0x392e6aa87249c93 0x15942b3806b10ed)) (q (w 0x2a405585f49c9b 0x39462c285b09c9f 0x1962207c34f081d 0x157c2d84e5386a6) (w 0x395e20d874e9cab 0x202272cc0f519d5 0x396e40588051aba 0x1e7c3d18d270f4d))))) (q (q (q (q (w 0x397625c8cee9a4f 0x1c4a72fc4d10549 0x7642b34e619aae 0x1d8433087ea9cc7) (w 0x1c32330c7a71012 0x399e3948e659486 0x39a62f385dd1021 0x39ae12c8b0310d9)) (q (w 0x39b63d181311009 0x1c8439488610e45 0x280c47448618e26 0x33de46e8cf691d3) (w 0x1c8a31fc1310c7d 0x12245804e6f8bce 0xa1412e8a029ce3 0x1d0407087b69ce7))) (q (q (w 0x13446aa866a9ceb 0xa743fe4e778202 0x1cd41e187cc9cf3 0x39f61e187a69cf7) (w 0x1c3273fc82f08ed 0x9343894cf999f2 0x358e6b1870c9d03 0x205a741c3f30c51)) (q (w 0x1cc2742c7470786 0x10bc3b04e7d9cfa 0x1d4421787ce9d0f 0x2044217875c9d13) (w 0x1d1c1da87de9d17 0x3a1e74388169d1b 0x45c0908b3917a5 0x20aa747c21301ce)))) (q (q (q (w 0x11dc23c8e7b066a 0x84c4464e9188da 0x3a4e1da873c911b 0x1d4274ace8f0d21) (w 0x1bf274bc73501ba 0x11b46598dfd1bde 0x1d0406e875c9d33 0x3a7674b8a1d1d37)) (q (w 0x2daa74fcde10cd5 0x2f5c3f44b6b8492 0x17125ebc7eb0fda 0x170a750c7cf1c86) (w 0x34463ef87dd1a22 0x3a8e2c08a231121 0x23b45d984d907d1 0x13d44a844d99aaa))) (q (q (w 0x16047038ea292a3 0x20c41c383ee9d4b 0x12e4429833905fe 0x3a9e6b2884b0e06) (w 0x147c5be8c791a29 0x35cc259856c96fb 0x39562548e549a2b 0x12b665784ad1069)) (q (w 0x169c0f783a70969 0x345472a8d29095a 0xcd442644ad86d2 0x39566f78e7e9a2b) (w 0x29c2754c3c30e4d 0x203268bc0e71a2e 0x202a755c8111432 0x203a756c7a90262)))))) (q (q (q (q (q (w 0x200440489651b3e 0x367e3d388171026 0x39c2714c0e71c51 0x1c94394871309fa) (w 0x38c2738c7210e46 0x203a718c2170492 0x31dc41f4eab9d56 0x1b9c393871f0e46)) (q (w 0x39c69e4eaf9086 0x210c49f4d3d8426 0x15942568548927f 0x23b426884a91d4a) (w 0x23b2256c5811aaa 0x24fa18ac581062a 0x319c3cd4ea58972 0x210c2de8cc298cf))) (q (q (w 0xcd425c8853143a 0x7c1d38a089987 0x157c29584b51d63 0x35d42688d730b62) (w 0x67409f4eb38202 0x7c475ac7210e26 0x3ae61d987189d6f 0x1c6275dc11b0cd5)) (q (w 0x13241424ebd873e 0x1c62760cae71d7f 0x3b0e42186991bf6 0x19aa42dc4b910b5) (w 0x1c820e2ca65038a 0x3ada762c713027e 0x31d275bc285022e 0x29f45a74c7589fa)))) (q (q (q (w 0x235c7514ec7842a 0x12a41ee83d71576 0x160476384d1099e 0xf7610a8d5511da) (w 0x2f3a4c4c4891311 0x1c02751cb390202 0x3a3c075470189fa 0x269a747c2470492)) (q (w 0x6e459c82470966 0x165475c8eae8967 0x39ce12c8e729673 0x14747398eb512c5) (w 0x3b0a739c51f02c2 0x10bc62e4ec79ac6 0x399c73f8ec99d0a 0x3b2e42186991ac6))) (q (q (w 0x37f40be852510c1 0x2bc06c80430a56 0x2b9c08082851872 0x218657e81611ce6) (w 0x1c8a766c13115c9 0x1c843948dff196a 0x37f423d869b11ba 0x1d041da87d89bff)) (q (w 0x39cc7598ae69d9f 0x32d43f34eb382c2 0x332666487d69da3 0x37fc769c08d1965) (w 0x39cc2368eb30a56 0x21864308d630a4a 0x2ad406c803308a9 0x1c41458c39015e))))) (q (q (q (q (w 0x32bc2c18c9907d2 0x97412c80830b62 0x2bf474c4071811a 0x2bc06c8037087e) (w 0x1c41f582d11872 0x218429383490562 0x2340448a71023e 0xa14090846d022e)) (q (w 0x1c60b08e7315ce 0x3b12158c0af11c5 0x45c538819d00e2 0x584739828515ce) (w 0x1cc41da879880e3 0xd2657e8eca85a3 0x2b5a1f5c1610a61 0xed43a9486188de))) (q (q (w 0x110c2178ad78e56 0x3a342d9856f10c2 0x2346b18e67075a 0x234763486180e2) (w 0x1c657e807110c2 0x2b9a0a3c97d028d 0x96476048618992 0x25f60388e7302c2)) (q (w 0x258e75d81cf12c5 0x14944b1882f1d5d 0x25f40388e7302c2 0x30e66818bd2905f) (w 0x16cc0ec84af0cd5 0x358c61c8e67075a 0x12be038897d15fa 0x3b4c3948d631cc9)))) (q (q (q (w 0x25f457e846d095e 0x209c4c58e70895f 0x12bc4b18eaf0bae 0x1c44be8afd105e) (w 0x1c623681611ce6 0x212a257c57110a5 0x1ec038482f9d3a 0x210a4b1ccf100e3)) (q (w 0x1d424bec69915fa 0x32663aa875b12e2 0x8544b182170691 0x7b449f407180e2) (w 0x1d342b8883a8693 0x1cc43d487a50f4e 0xdc02a483b83da 0x7b4627883a92c7))) (q (q (w 0x313e1838ce69077 0x8da657c1611af1 0x7b411c423783da 0x8d60f682348473) (w 0x21aa372c1ed0dc9 0x11ac626486b83da 0x31ae2348c6a989b 0x3502673c4611b61)) (q (w 0x88c6a14d4181ce 0x218e2f488629a87 0x28f2597c5db165d 0x13546f34a3d88ca) (w 0x325e2f08c969af3 0x34f26d8c5e31b79 0x7b444d4d3d9aba 0x14460f685109137)))))))) (q (q (q (q (q (q (q (w 0x23526a5c1bd1a95 0x9d471b48d584ea 0x379e10c8e769b7b 0x35f211dc1ed0475) (w 0x9d43594d7d83da 0x261613a89848d67 0x2b0a6bbc4671aed 0x17747064ac384da)) (q (w 0x22262f588889bff 0x1a025e2c1ed1789 0x11ac70d468188c2 0x2f4e10b8bd29c1b) (w 0x316a56fc1ed15bd 0x118c6fd4c5b83da 0x23360f688cc88c7 0x2cb22dfc5e30b7d))) (q (q (w 0x7b46a34b2d8bd2 0x218e13788629a8f 0x36c251ec5e31479 0x11a4651446588ca) (w 0x1a260f6868888d3 0x2d622c3c587152d 0x179c5db42c98592 0x29762f48a5c952f)) (q (w 0x33425acc0e71bcd 0x1794561446788ce 0x279e2ed89e69587 0x116a230c4611bfd) (w 0x9bc444445b8bd2 0x2ede13a8e0c9113 0x10b24bfc50f12fd 0xdc318442d84ea)))) (q (q (q (w 0xa141238a029947 0x280e1248c730492 0x31d46914cd180e2 0x31d639385c30b8a) (w 0xdcc1c5828f05e5 0x348c4e042f38dfe 0x348e3a0880f0fb2 0x31d4688815d1029)) (q (w 0x1a6c5eb867d11ba 0x32cc73386290d32 0x3344236892900f6 0x18a6651800882bb) (w 0x31406c80830032 0x36c603d8d6298eb 0x1c41258c7502ba 0x2f365e68c3882bb))) (q (q (w 0x576668816102ba 0x13ec34085c51029 0x3b0c3468d1117ae 0x1a6c0a2803711ba) (w 0x1ec65984770bde 0x11b449480d90032 0x2f5e04488f28d03 0x2f34038815d0d02)) (q (w 0x334412581611b62 0xa120aec07118ea 0x5840ae8ea31a36 0x2340388d1d00e2) (w 0x57667c884a80e3 0x32ca340c24d00e1 0x9846d84bcd80f6 0x33461308d629873))))) (q (q (q (q (w 0x36c6109820f1225 0x584142868110c1 0x97c639807104b6 0x187c435468180e2) (w 0x36c444948618142 0x11ea340c0710d02 0x124a449cdfd12fa 0x84c75b497d89da)) (q (w 0x1c4126825b1226 0x1bf66fe86fc98e7 0x97c6f3c88d01d5 0x93461c88929bf7) (w 0x31cc28e8bcd0a4e 0x29f2449c46d00e2 0x357414283dd095a 0x11b43408893042e))) (q (q (w 0x29c3ad407180e2 0x1c6c09f8a4d07bb 0x1c60468070895b 0x1702340c4fd0fe1) (w 0x2374218859f17d2 0x290469c82071062 0x15c40f68a190e06 0x10c60038ca2840f)) (q (w 0x1c72449c4b70a95 0x181439c4bcd80e2 0x30e61dc87468c0b 0x332a639c43908fd) (w 0x67411b4ccb8826 0x119e24484669bff 0x1a32706c8bf0a61 0x364706852712c6)))) (q (q (q (w 0x7c411e823f0112 0x275c28d81610106 0xa145738249022e 0x258e68e8bcd02c2) (w 0x322c4d8852b068d 0x275c63a89630496 0x26c24b1cbcd00f6 0x1e6a706c9d7068e)) (q (w 0x7b437a87311a6e 0x1c1a69bcd390c8e 0x1ea43f68d3303da 0x66c26447078e8e) (w 0x5844b1828515ce 0x34e46478a188993 0x1b9a647c71303da 0x348e3d18d231b56))) (q (q (w 0x323a70dc0af1959 0x367c5e684c903e6 0xd2271bc96302c2 0x1d1c3d48cfb0772) (w 0x348c6cf8e370fbe 0x1ec4b184c903e6 0x149c1a3434982c2 0x1ec4eb8c8b1362)) (q (w 0x84c5e6834916ea 0x323c39443498992 0x2102647c1611b3e 0x100c17880d90106) (w 0x210665487988807 0x1bae69c81ed0dd6 0x55c0af840309f1 0x38344ff843b127a)))))) (q (q (q (q (q (w 0x1ec1a48c8f0a4e 0x7cc24a8963179a 0x9c449f43498992 0x1e9440683b903da) (w 0xd243a187db1026 0x258c03d84c903e6 0x100e7148ae68693 0x15414680371869)) (q (w 0x1ec06c852b1c1a 0x5840448083118e 0x38344368c8a8993 0x84c03d84c90a56) (w 0x100e0b08403041e 0xee465486050e55 0x109469c44c98ae2 0x21b60f68ab68c0b))) (q (q (w 0x18163a981ed0c09 0x2f344b184030691 0x1e6c212874c8693 0xd5c4368bd88807) (w 0x21b63f58d250f4e 0x258e14281591bcd 0xc0c3e0835b15e1 0xe7c1d080270572)) (q (w 0x242cf85c119c6 0xde437386f511a6 0x7b41f688430e06 0x34dc20984030902) (w 0x1c1c26485710106 0x21b440b43039916 0xc0e18183798ec2 0x1f743cc86050fa1)))) (q (q (q (w 0x26c41a083030fbe 0x1ec4b182591916 0x2f341a48a030112 0x7b420143038e4a) (w 0x15c426486eb108a 0x2dbc28f88028993 0x1fb448383b903da 0x26c426487470f52)) (q (w 0x3ac12e8c8b06f2 0x109437544c98a66 0x1f743e88b750ea6 0x201a264c4c90fbe) (w 0x2e7c09882d30d1a 0x1d7c0538425178a 0x1fa412e815702be 0x13243d2881501d6))) (q (q (w 0x1ec44681f3041e 0xc0c5e683491406 0x36401b84108607 0x2a741b980090186) (w 0x18161c484088993 0x10d406c8481006e 0x1bae00489ef0186 0x30c06c80370811)) (q (w 0x12041f683890012 0x22437584c88813 0xb3c4d844c98106 0xc0a375c4850a96) (w 0xc0e5e683490992 0xd2649f8a1919f5 0x2c7a264c4250e19 0x1212383c48310b2))))) (q (q (q (q (w 0xf6c5914807945e 0x2f4a4b1c48110db 0x2b9a4d8c0e70242 0xa144d88a1982c2) (w 0x16c2578c303042e 0x85c0e781d91af2 0x2f4c26681c4979b 0x3a3c4d88af1179a)) (q (w 0x5841818217050a 0x338c14e87e28607 0xcb462644cd8742 0x93412d8ebe95e3) (w 0x36c418182a50606 0xbe430e43038606 0x4c44d784e901f2 0x130c2bb81ed09fa))) (q (q (w 0x211467d84c50972 0x1af442186cd127e 0x3e62eb88bb1482 0x12143a3832d13cd) (w 0x187607c83ad0772 0x200427e89d11b05 0x4c4617861d102e 0x290435e88430d9a)) (q (w 0x27461dc8ea48c3b 0x1874404873f0ff6 0x1f5c27e8c968c3b 0x18743ef87dd0faa) (w 0x31a230ec8430d9a 0x13f46c1887510e6 0x1bd4366872910e7 0x126452086bd1086)))) (q (q (q (w 0x1874390872710eb 0x1876389872303ba 0x1c625e9ccff127d 0x1c9c3858bd30772) (w 0x2b3e567856a97a7 0x1e72259c4b31a35 0x201261ac7f1027e 0x29c2634c7a3027e)) (q (w 0xa0c25981171d6a 0xa0c57381610606 0x104c6874c8f82c2 0x1c9c64bc2b313fe) (w 0x210c37a807b1c1a 0x1ca40f6810f0a4e 0x323c38980710e3a 0x58418182830966))) (q (q (w 0x5841418ae70e46 0xa1468e87128967 0x21d407c4c8f8966 0x18743fb87f11572) (w 0x153403881ed03ba 0x84c3b2814f03e6 0x8541818d1d191e 0x8e207cc4b3050a)) (q (w 0x3e44028e6d10c2 0x175c45d8a41113a 0xa1468e8c8f03da 0x274443940f98966) (w 0x1b3438c870b0e42 0x290435e88430dea 0x10cc2e2461d83da 0x8e40e48bec90c3))))))) (q (q (q (q (q (q (w 0x3ab43a389c1027e 0x1c9c30e87df1016 0x15340ee81850302 0x210c373821503e6) (w 0x34740f68a41113a 0x6ba0e4c303050a 0x15e402b893f0226 0x270411c814f0772)) (q (w 0x39b463480eb0e82 0x72440788110fb2 0x2904373889d01f2 0x77464781ed1086) (w 0x84c0f989db0a9a 0x12cc1428d1d042a 0x2ecc24240f98606 0xd3c243832d1516))) (q (q (w 0x24941ce8a6d0a86 0x1b9c377867d0d5e 0x1e5c25c829d0b4a 0x1e743d38ca90f3e) (w 0x209449f41c98f32 0x7b45e9461d9572 0x8540f980710392 0x149c25982851a3a)) (q (w 0x72618180f90a4a 0x1972357cc971c19 0x1aba43ac0e30866 0x7cc421861d0dea) (w 0x1ca40f68285042a 0x7240c287130e4e 0x12cc1428d1d00e2 0x72607c85250a4e)))) (q (q (q (w 0xa7438188d30741 0x1ff43e481ed0772 0x203c3ec87a30e82 0x3e429285270392) (w 0x12cc14282151a3a 0x22345be871281f3 0x7260b0830301f2 0x124c5d98a0d0901)) (q (w 0x185c6ab8ae48967 0x1474142817d03da 0x2b3a357c1c901f2 0x30d46da819d0ade) (w 0x234c3fb87d31572 0x27ba4e8c1ed0e06 0x1d940af86eb0966 0x3e444683030a3a))) (q (q (w 0x27443578283042a 0x22345be80710926 0xc0c07c851d02c2 0x1abc10a81f30392) (w 0x1f5c1dc873e8393 0x3e428f81c88967 0x10e44f18aba81f3 0x275c5d9829113fe)) (q (w 0x124c29888b5115e 0x3a0407c41c982c2 0x2a7c2b088d08d5f 0x12044ff815b1522) (w 0x1abc25684390906 0x30d413081c90a56 0xa1408b8a71033a 0x3e4109824d0606))))) (q (q (q (q (w 0x3e412d891300e2 0x1d6405387e282b7 0x59c57884848393 0xa741d084a7075a) (w 0x2b944e98e270392 0x293446986b10ce6 0x7b438185d70c2e 0x10e44f18abb090e)) (q (w 0x1c4c706828d13fe 0x389c59581c8894f 0x1c0c52688d313a6 0x158c4bf44ad83da) (w 0x10342418981068e 0xf842568439194a 0x129c6a1807f075a 0x29c40ce81bb0e3a))) (q (q (w 0x9840be81170e26 0x1c40728213050a 0x56c2928527049a 0x120a0adc0f90606) (w 0x56c48943038872 0x96c6fd80f904b6 0x14b438740f981f2 0x129e4a4883e82b7)) (q (w 0x12b63cc83b30f39 0x9c649f834904e1 0xd263ea83b90e79 0x214a357cc390fbd) (w 0x191c3a346eb98ee 0xee468847658e86 0x11fc20987658eca 0x1b3437a8543065a)))) (q (q (q (w 0xeb40f684b91086 0x1d5c103879c91a3 0x1fe43fa87f30e76 0x32cc5e78afd1672) (w 0x32a42b884a69303 0x1e943d1879f09fa 0x129e3d087990f52 0x20ee0f6883b0f39)) (q (w 0x3e4387868f1a3d 0x6444c087268d1f 0x26924c0c91500f6 0x1fdc40b88091d0e) (w 0x210c75586f504e2 0x14b4659883b0a52 0x260414281f3042a 0x63c0c8862d1077))) (q (q (w 0x1c3c347883b19e6 0x104c323483b81f2 0x2344240880d1022 0x1b1c32348d1875a) (w 0x1ba437788dd124a 0x32a42b884b9107e 0x1ea43d287a30f3e 0x1022363c1ed0f32)) (q (w 0x104c3f389ff0106 0x1d743d1864715be 0x23f4375880d1022 0x210c52086f5113a) (w 0x2454044817d0d8e 0x1a3c41d80f90e1e 0x1d64103879e8813 0x200c3ff87fd0e7a)))))) (q (q (q (q (q (w 0x3e438789150812 0x32a468842078d1e 0xeb4240841311a2 0x1b1c10383490df2) (w 0x1c3c48a817d1076 0x2dd439380f90d1e 0x81e07c870f0322 0xa8c14c84330cb1)) (q (w 0xe84323835306b6 0x1ba433e88dd073e 0x15c4013883f0dce 0x1e943d1874d0012) (w 0x1c8a14cc7990f52 0xa6614c81ed0dd6 0xd4e2428ccd013d 0xd4c1d682990e3d))) (q (q (w 0x99c0eb807700fe 0x2dd410a818f0322 0x1c3c48a81911076 0x1c9c10380f90d1e) (w 0x7b429484a680ef 0x81e1388eaa80ff 0x120420986f90ec9 0x1fe03f8207075a)) (q (w 0x27fc1f683890ecd 0x32d420989d70902 0x210c37a85291012 0x203c3d381ed06f2) (w 0x1fc40987dd102e 0x1c3c41d8a4704ba 0x7cc4ed80f90d1e 0x14b403b8285042a)))) (q (q (q (w 0x3e467680f90e1e 0x277c12389a680ef 0x1c7203fc1b90e1e 0x5d40f842719096) (w 0x1dc3878e010366 0x332c65a429981f2 0x12cc35783ad15d2 0x2bf21bccea50972)) (q (w 0x102603b80f900fe 0x129e3fc83b30fbd 0x1d6214cc2990509 0x7cc752861d1486) (w 0xa6665984090532 0xa643fb8e871095 0x18b214cccb30812 0x12ce1428191031e))) (q (q (w 0x3624075814f01c5 0x15e426284c31096 0x84c6da85a50c3a 0x1b9c25981f3041e) (w 0x1f32316ccb31086 0x1fdc42683350a5e 0x3e438782990c5a 0x200a14cccb30812)) (q (w 0xa6440b87f91d4e 0x32cc20480770a9a 0x21342978dfc8533 0x3e438782990fe6) (w 0x187214cccb30812 0x5f414287f703e6 0x1fc441284fd0a7e 0x12ca30ec8430d9a))))) (q (q (q (q (w 0x18746b184b399e2 0x14a439480f90e1e 0xa6420480f90e1e 0x1a8c13342998e46) (w 0x1fc3878285031e 0x21d230ec07701f2 0x2f5407585c5029e 0x130c2bc85770eb2)) (q (w 0x16942d18ea5098a 0x18740f9820f0426 0x102442186f50dce 0x23341c483ec8c5b) (w 0x34942b7848113fe 0x13f42e285c10826 0xd22347c7a71012 0x187431681f306f2))) (q (q (w 0x210c37a85290d1e 0x1c3c2048a41113a 0xa6403b80f900fe 0x18740f9837880ef) (w 0x14a403b88171006 0x3e438788430dea 0x1c3c25982990812 0x1404430407781f2)) (q (w 0x15e42bb814f0e0a 0x84c4e080eb0b4a 0x1d7430e81f3041e 0x102442186f50dce) (w 0x14a440287fd1022 0x1d041dc80f90e1e 0x12cc03b87d9101e 0xa1203bc0f90e1e)))) (q (q (q (w 0x14b403b82150cbe 0x33b203bc0f90e1e 0x1de046807701f2 0x22aa03fc9b30901) (w 0x170458583870aea 0x2774133420f8b8a 0x2b1c5ec421593d6 0xa6631e8897046e)) (q (w 0xf346458d6b0909 0x29fc4d98a5886f3 0x39c6f2440986d2 0x121468c84828967) (w 0x18761098e288a03 0x14940dc8d17179d 0x197e1b484068c5b 0xa42347c15912c1))) (q (q (w 0x122439046a3961e 0x1b1e21286468d5f 0x3e2259c2130965 0x1fca07cc70f011a) (w 0x1ba640787d90766 0xa12375c4ad0f4d 0x32dc07546ef8322 0x1faa3b2c25f04b6)) (q (w 0x226423447678836 0x1e66053841b0696 0x3e241dc0a708d1 0x2aa207cc0770eca) (w 0x20ac37387430972 0x210c1e188271d0a 0xcd46264765840e 0x21d6070871490c3)))))))))) (q (q (q (q (q (q (w 0x22662368cb31d5d 0x12be3de84af0f71 0x226607c8c6d1131 0x1eda466c0f918d9) (w 0x321a257c7b3095e 0x2264468c08312f2 0x1d0c2b8883e9133 0x1b9c3a087470e7a)) (q (w 0x226644c8afc922b 0x1d94421820d1229 0x2264257846d1966 0x12be07c846d1966) (w 0x1d963ca80e10e61 0x277c4f281d9134d 0x35144d348998372 0x24560dc8a3b0926))) (q (q (w 0x27e24b0c0090182 0x1940308a1512a2 0x226644c8961000e 0x14bc3cb4951895e) (w 0x1cc410686d3066a 0x21a43ca87a30f3e 0x1c52369c0f903da 0x1ca46578713183a)) (q (w 0xbb429849618e1e 0x3e44b0498185e2 0x362c39a496192a2 0x34540b0852f1186) (w 0x254436988430c96 0x11b465980f912c2 0x1edc6c587409187 0x210c32588c312c3)))) (q (q (q (w 0x1b4e07c89510da6 0x37b2461c04d1d31 0x11cc1d08951865a 0x36462c803b105e) (w 0x1a6434288c319fa 0x11b4659884310ce 0x37f4542839e8077 0x1034026834f0826)) (q (w 0x30c4c080d90822 0x1c642368cb30076 0x22643b281ed0bde 0x20be07c86d3095e) (w 0x17bc0258c2b0075 0x1c643b281ed105e 0x3e425786d31132 0x834752403b811a))) (q (q (w 0x12be3f187af0e72 0x20a201dc07b0075 0x1b4e4258d8917ee 0x20be1d980810f59) (w 0x103244cc59b04f9 0xf43508da10b96 0x230e51d82450926 0x23324c0c0c111d5)) (q (w 0x230a466cafd11a2 0x83438548c38372 0x230e00388c291a3 0x10341a7841314dd) (w 0x384c38a49a58822 0x2746466870f01f2 0x3844e9c07b0e15 0x3e44e889db8e2a))))) (q (q (q (q (w 0x1ec06e873293a3 0x1c8a51dc0af0e9e 0x14bc3e249d193a2 0x34543428ce31d4e) (w 0x2b441cf4a4790ce 0x291c3428413095e 0x1c642dd88671096 0x3e4046807b1966)) (q (w 0x2744466803b08da 0x198c5cb88288077 0x3a944298205070e 0x291e0468718895f) (w 0x30c0ae8a6f8766 0xce4257415d815e 0x12be6b2884b066e 0xee01d88cd02b9))) (q (q (w 0x220aecdd90e6d 0xf0c0ae8a71810e 0x1c7c38a84af0766 0xee01d88cd01f2) (w 0x220aece570f5d 0x12be4e8808311d6 0x2bc06f80e10e55 0x1eaa466c07b1476)) (q (w 0x27463da87af1a12 0xec25788cd12d5 0xee393872301f2 0xce41bd81c71a61) (w 0x9f44258e2f149a 0x39240538db719ce 0x1a4c421864b0836 0x2d6a0e3c1ed10ce)))) (q (q (q (w 0x210c37a8c1d0832 0xdbc2b6437b83da 0x230c48a44af8376 0x11dc46d8e22919b) (w 0x249e23689270eda 0x249c1378eb91095 0x14843a8492791c6 0x1d7c13783b316de)) (q (w 0x106c3a487590ea6 0x23ac46689270e36 0x1a6412b8e828e93 0x32cc2918c511086) (w 0x3e438a874900f6 0x1f2a3a4c46d0076 0x1d2438d475f853a 0x20bc3994749811a))) (q (q (w 0xd5c6ea482f8786 0x17be3a485ee919b 0x2fbc2cf84bf0da5 0x192c38188310ae2) (w 0x1d7c3ff47499086 0x14843afcce30742 0x28b414f833a924f 0xe7c15a86150cf2)) (q (w 0x105420b87190742 0x219c342884b1aca 0x9c38c83b310d2 0xec04680f90a66) (w 0x7b434b433b8bde 0xec291833a8c2b 0x19e628e803a8677 0x219c34289270e31)))))) (q (q (q (q (q (w 0x3e42f7803b10d2 0x17be537833b14e2 0x124c493cd950011 0xcee33c833b0bde) (w 0xea2f7c20d1381 0x1c6c19d86798a46 0x34e41df8dd28677 0x192c3a48c1d17de)) (q (w 0x1b4a51dc1ed1086 0xecc4268bef1c56 0x219c34288430c96 0x36242e146d383da) (w 0x2fbc13e8bf70b36 0x210c37a864b183a 0x1ed2538c3bf03da 0x1d243ef4a858a3a))) (q (q (w 0x1d261cf87d50fb6 0x1ed23efc08d18e9 0x104c36d86bd1312 0x212c3818a410a3a) (w 0xcea554c7b30f72 0x22cc38c47df8fbe 0x126c3da839d05e2 0x10341a78b5d0912)) (q (w 0x212c2cf84130816 0x1e546d586e70ae2 0x1ef441788670d0a 0x126e43487b30f72) (w 0x1c3c43386850e91 0xcec24d808d069e 0x1d2607c87df10d2 0x200c6588bef1ba5)))) (q (q (q (w 0x1d2420547b98f3e 0x1f7c434884b0826 0x170a3a4c33b01f2 0x2043a3482f9132) (w 0x192c2068413105e 0x1e82459c8430dea 0x28ee2aa84891476 0x1ee2538ca710f49)) (q (w 0x22644178a711476 0x210c37a864b077e 0x202a417c7030db6 0x200c40a8ead132a) (w 0x102c2098d389133 0x2264538882f069e 0x290435e88b305a6 0x14741d987190786))) (q (q (w 0x126c434870f0e92 0x3e401d833b0fbe 0x1cfa24dc03b0a46 0x1d2639e87431312) (w 0x8343a480811d79 0x104c2058adb069e 0x1a1419d8aa91096 0x1af438186db10ce)) (q (w 0xec24d851d1482 0x29bc07c87df10d2 0x2224dc03b0a46 0x1ee451c4749922a) (w 0x1e5a3dcc719053a 0x23dc67a87ab0da6 0x1a141ce82b50f72 0x219c425884d0c96))))) (q (q (q (w 0x1c3c38c83b31086 0x28e43d546d390d2 0x1d2433c86d28f73 0x10341a7836f06d2) (w 0xcec24d80f90816 0xdbc4f18a0a8cf3 0x29bc42546d38e92 0x21a433c87df8826)) (q (w 0x126c33c86d301f2 0x19e601d85230676 0x147458b80391185 0x3af201cc1b913f2) (w 0x21a41b488670d0a 0x102c1a780f90072 0x102c1b487190766 0xec19d849b0cf2))) (w 0xec01c88690fbe 0x3e419d849b0cf2 0x1cc03b0a46 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(9,59485062437019035034756677438475403335),(10,15827621688108371738631),(25,76170997623370205348618379),(28,41210733276673834911023809606219186208),(29,614090803521052000414520320094),(32,8117486213078185050250),(36,351290667546263558),(45,916177787583101432530488442964),(46,65289816507438526236926088),(56,7121267441558950232111),(59,9298276011972355948638),(63,123709823836364),(86,6604510890821530615863),(90,102814874558598),(91,1094495670428213395),(105,995414277253963912),(106,9187577560622870315190),(113,222104838832168),(124,1116998822741934174),(130,75264635363083714307678375),(133,55919534564749182701256838),(141,623997044361407791257462669479),(145,136905573990569),(149,32340684347767820887670790),(153,3416435),(155,32038452901873012317683722),(156,102815948431406),(159,4722848419710780194863),(161,1058448728716075162),(163,102266259734699),(166,70729023428980979499384970),(168,55497418992198156086805039802011418694),(173,1892398),(174,8043645193034236928064),(184,12550848575),(185,100067437764751),(198,4132304886632685076520),(204,864792845160399020),(205,131953543487662),(215,34456378341592113233592338),(226,599232499111769452597506064552),(227,2596428233036211833611294427316253),(228,8486484144393913065499),(230,120409074057386),(246,516155),(251,1842038771873669164),(259,343045836833112708383660386748562493915192),(263,517289347883093680945415752479289379225640),(266,76171181942174013604610204),(279,1116994424628682904),(282,172627285393450),(283,172627285393434),(284,172627285327898),(285,4722789853673566847002),(289,102266258841655),(308,76169411027718040785748122),(309,4612109392530448465962),(312,67704568688291051842551840),(313,36271648864101102483046444),(324,220457719136328),(332,8377239354493023094520142769659930),(335,1540279456911450119),(338,16980123816),(340,1040450275608510671),(342,4908912642396202648349303235002568),(344,13892821131),(352,124523196739434889154707464),(354,1035947225669755014),(355,1094502817254269082),(356,1135044011537080521),(360,7896044216647773003834),(367,262466865186226001313681178634),(368,6775141880085588885621298107613254),(377,599233709255209296722970951818),(385,139103322202320),(388,130306826453197),(389,871548477895258300936769241117),(394,9335174031210079535288),(397,57495885677360311363502085869878763594),(402,1013428677844287695),(420,8486466127797655748697),(421,12987016787981905813536),(422,131956429463761),(425,68010047175517434285293702),(428,27506272503543844001349638),(430,61147003124512628533347499552801423432),(431,34457669766817254566592530),(435,990912328840200339),(437,1581151),(444,9298253511568553222300),(445,2596457948432968655185943898578976),(461,299616552599009877521965965362),(482,36271058496239748084465688),(485,119311441690777),(494,8633778846318163615771),(499,1117015867454570701),(501,1080992568866095151),(503,62476312257366017395436919340032163912),(513,8043618171438351753274),(516,601709891971112877298493800648),(519,990912328102002771),(531,1837537373954220104),(532,1837521980522823709),(534,2089320948200596116642836349575182),(536,73148092724462484783751307),(543,986399382491603098),(545,38689205319407381120532512),(556,1135030266232520860),(557,279807093454708262015361998880),(560,563013731606028350),(561,871585959133831127644051791904),(562,12987052816778924777545),(563,34760565381073157921366066),(564,12765628834750780792858),(595,9298167937122211668057),(598,8265105217604838694970),(599,1094498968963309715),(601,8929093428670369226921),(611,33853797224871843798024232),(612,85770296336475),(613,891425031574052344718489354278),(614,846820508149126330986011484239),(620,5132066197314019215469570044534936),(622,74962293209714411527602344),(624,63145347830456800377844449370605707290),(640,123709488234653),(644,33853944816845430664527916),(648,96723363809083132247212080),(649,9335174030111306162393),(652,1135037413930541228),(669,21270102383924464616588045829473239072),(676,14631510227),(703,921139219441970303187357696050),(707,76473524289237686672859340),(708,1139544311555612853),(709,1139547609419653304),(711,9335169527061367455956),(712,9298262516566905512115),(716,7708226811946787259666526789640240),(726,7932964744540603187368),(735,63145469517485573163278127267844948048),(740,9335174027911947329752),(747,233105055793214),(758,213856219643910),(759,113643749955257344492838937),(760,96718234826095207838384153),(761,213308745809960),(762,222652312666118),(763,4206335084793312657414),(764,224853617901608),(765,3449143),(766,316946806196318507278103085088),(767,36271648864107700828045352),(768,3547451),(769,2596457948433337590067969590444111),(770,8117553800061904306330),(771,3579091724402445123609),(772,3514649),(773,8633778838071021232156),(775,3547421),(776,218256548134952),(777,220455571390504),(778,4612122917624927969312),(779,237503102304318),(780,3187043),(781,990912328437547147),(782,8929264569304701395113),(783,1261583),(784,31073828172354534151408020883270475790),(787,38689094494803009225408526),(788,599229175598796675348692066438),(789,3547439),(790,76171477315283913941672119),(791,69955552220664109067963232467118645286),(792,599229175598864247485581377675),(793,284754017687187866719888007194),(794,2548015),(795,12416393279),(796,12322934001327489499150),(797,3547447),(798,3383611),(799,32341053336696339367772174),(803,1711436585998639196),(804,11806479192865622130736),(810,3547457),(811,218258695880776),(812,3099395317538511470598),(813,3285347),(814,222656742391880),(815,1094495670428688586),(816,777501306706093033125370069039),(817,224306009833544),(818,8265136760399987286172),(819,1139543211977154769),(820,3187019),(821,8929061902373466046630),(822,32039412254177976394006534),(823,3383631),(824,981890284097585215),(825,3481935),(826,3514703),(829,3187027),(830,3383639),(832,8634085101539662078048),(834,3514711),(836,1414189110826254383),(837,13356005721448725102666),(838,1090000867967975594),(839,9298239979326644011164),(840,136902151110825),(841,3514715),(843,4612122917624927993888),(848,1099011914909311159),(849,8523368657785053659340),(851,1013428677374484683),(852,1121531013698519208),(855,128650578813027),(856,3449191),(857,3837386676579871416367),(858,284758853980834210783664201807),(859,36271907132035531643879464),(861,3383659),(862,3416427),(863,32342381650910976496230442),(867,14020088512500852285469),(868,37480832969660159670714408),(869,100949254004974105169363023),(871,4612194984015327526960),(872,284754923422195783419971239962),(874,13577312604388730871887),(875,1860050425496617010),(876,91277847263391892178780174),(877,3449203),(882,1414180314733232157),(884,9150666047630171045977),(885,9150593984536695742522),(886,1013431426891849928),(887,106115221545129),(888,102266997989522),(889,1418704259755442284),(891,4722929492203003412542),(892,209465555796030),(893,13651153631026661179442),(894,594273483259496069070798389310),(895,8634062630277010899082),(896,316950433269073898224575283262),(897,230906032537662),(898,36573880323514957748928556),(899,73148314112430563477078228),(900,963870386017157263),(932,5111781311830436381587432015020166),(943,846824135369716860208856891479),(946,7084387477404552478753),(947,9150566911255912357917),(972,279806791223248854758038175773),(988,8486466157489234174016),(1027,123709018439833),(1036,105564794134577),(1037,12322934001327489499206),(1038,14832836817),(1039,118761685925959),(1040,136905573990457),(1041,2941231),(1042,9150621011627119288416),(1043,9150621011629736509529),(1044,4722789856972907085856),(1045,9150666047626010296409),(1046,1058448728246075526),(1048,3449209),(1049,299615645461891771489036132384),(1050,1094495120471548102),(1051,105565331505215),(1052,106115422912680),(1053,104576031414278396255363101),(1054,12765709902292852490266),(1055,13872496542763753201752),(1056,9150548933144977547322),(1057,227057741840446),(1058,38690090862203211029659704),(1059,316949223900415307494430392345),(1060,8966176068551625236614),(1061,38689205319407381657403424),(1062,38689205319405182097276960),(1063,3481959),(1064,316947410622438425180156444710),(1065,36574286196931022201487422),(1066,73148683047312037668110543),(1067,111610229284998),(1068,119311240405195),(1069,316949224232528776009104212016),(1070,37480722275689318188646449),(1071,91277699689437103546294314),(1072,100949475365906288218857486),(1073,11806425149669892284448),(1074,8855419025868775497821),(1075,235304079048766),(1076,105565599940671),(1077,11142315338119512449038),(1078,1085491220020142233),(1079,1094477525801844870),(1080,9298276039463032791218),(1081,4237642543515028428393852329292736487647207468),(1082,105559626096665),(1083,837771247731761298),(1084,28714386558320192300253210),(1085,123709823869082),(1086,106115288629401),(1087,123709018415257),(1088,132506252411087),(1089,13892968602),(1090,11806492703664504176672),(1091,3514721),(1092,279803768724178326555694850080),(1093,9187577554574884929689),(1094,132504104657065),(1095,132506252411081),(1096,139101174333608),(1097,1085497266528452713),(1098,3121473),(1099,3383643),(1101,28413151371721600143802394),(1102,3416379),(1103,138553499058305),(1104,1008926176184377434),(1105,37783101318056363772248104),(1106,86322065850502),(1107,9298028310144627409052),(1108,36272091640008665385730100),(1109,3099395317540793450536),(1110,1013426478418354380),(1111,139103322177743),(1112,1013431426891784399),(1114,139103322103961),(1115,139103322218696),(1116,119861130412127),(1117,3481903),(1118,38688024520596339019743246),(1119,113809252540550),(1120,1396217593471623206),(1122,123709286916303),(1123,120406926311558),(1124,14698111110),(1125,309521584070535900716010504224),(1126,111829881547431942942285874),(1127,93698170950976262201860146),(1128,83571004416057),(1129,3449175),(1130,38689426680315922522431502),(1131,139103053766856),(1132,9150593984536427307062),(1133,2892119),(1134,3416445),(1135,9150593972441799458873),(1136,869293696008708268),(1137,13892796555),(1138,106114953126063),(1139,213310893555784),(1140,1085473625149374617),(1141,11745312907),(1142,1139547611231617208),(1143,240188780772721979184090841120),(1144,842267148361449518),(1145,12550627462),(1146,623987673340987277690309951520),(1147,986402131471908998),(1148,1139547611231699122),(1149,1139543211977187537),(1150,3416411),(1151,2842967),(1152,136352327803005),(1153,9335174030110500782264),(1154,1117010363989803073),(1155,9298172437973059895374),(1156,1139547611231748312),(1157,136352327802993),(1158,138555109933185),(1159,136355549806721),(1160,136354475802753),(1161,139101174399144),(1163,1053958323832209555),(1164,990912328639307915),(1165,8486484121853924925523),(1166,8929260079443331440723),(1167,8929206021953145167936),(1168,13208413754460270542886),(1169,8634085096041432768608),(1170,3481969),(1171,1094498966547021958),(1172,1135030266030686301),(1173,14698111129),(1174,1835103),(1175,176480206962750),(1176,111829918476942290041921591),(1177,37783211921949166332739616),(1178,8486484158686758821927),(1179,3121515),(1180,5050894460773731803735195015110694),(1181,13892731023),(1182,1135009373095297180),(1183,38690090808160015501213752),(1184,14429536390),(1185,1761418),(1186,1878064824006098994),(1187,14698602651),(1188,1697927436652413036),(1189,14429937839),(1190,14698373262),(1191,1035925232752582790),(1192,932356183070220359),(1193,8633918497494601515146),(1194,15436898479),(1195,1918659564040838266886),(1196,9150639008432972570679),(1197,1499274),(1198,9298167940976341516444),(1199,1116976274834137143),(1200,792354167776054591661720477758),(1201,132506252443801),(1202,9150639005139001606187),(1203,120960977617083),(1204,133053122240658),(1205,10403004550),(1206,13208332681418425950255),(1207,3121467),(1208,109411771653779054783848495),(1209,309521584070567438007828676663),(1210,113643749955255696299327544),(1211,139104060407925),(1212,11745247375),(1213,11476877451),(1214,15906685155),(1215,626468692609219500911581560987),(1216,12550791307),(1217,1117027414004408500),(1218,34154552728568326877610009),(1219,34760122488061008650936345),(1221,3481963),(1222,102266796662930),(1223,1103514963975757970),(1224,10268786822),(1225,1253514),(1227,12215238719),(1228,11677458487),(1229,38689574245281106435366974),(1230,123709756735695),(1231,14630510679),(1232,131945757810735),(1233,131953072807985),(1234,4442347877523953975022446956961824),(1235,9298276039463032750258),(1236,1116998270905163831),(1237,96718788444595699803611168),(1238,1094495120404332698),(1239,13577366650333239574576),(1240,76171514204247570341306537),(1241,123709622509772),(1242,15101264077),(1243,136904298930380),(1244,1013431426354913487),(1245,2170472869535577772188658445910034),(1246,623997044361407791259610415304),(1247,123709890977992),(1248,113643749955257344492765209),(1249,102815746965555),(1250,8634112159971199967296),(1251,9187577558973267247304),(1252,1121515066820534441),(1253,1914089222441615402),(1254,131957302051020),(1255,9335151511563212128460),(1256,7018293144695921616952871096942618),(1257,1499160),(1258,12953518129),(1259,1117016417008984216),(1260,14631419999),(1261,105565397983265),(1262,131954348826798),(1263,1859759),(1264,17833685210871661313736710),(1265,16645005533),(1266,134156727500975),(1267,37783101309054662612598832),(1268,123709555384531),(1269,12953518253),(1270,623996740321928747608207229080),(1271,132506252378321),(1272,1974350),(1273,1204366),(1274,95662746640433),(1275,123709823811787),(1276,1094477526070542490),(1277,14362984543),(1278,1103503417626951836),(1279,15101296841),(1280,139104060383445),(1281,132504104689847),(1282,73450324125320197769986182),(1283,29319919527920163474620441),(1284,977398780709625990),(1286,133605831188693),(1287,1094498968963555482),(1288,1135043461982658740),(1289,120410617782426),(1290,1094498968359362743),(1291,1080983222009995329),(1292,1080970025790406703),(1293,38689094629935189986885658),(1294,4169401060405654708286),(1295,4612122917624525439038),(1296,1121530461929537689),(1297,139104597278893),(1298,8634067138824709456076),(1299,15906275496),(1300,11806479192865823457312),(1301,38689205292383034577305632),(1302,27506272503542194532073478),(1303,123709622419609),(1304,13577312604388663763017),(1305,14698127502),(1306,133604756594739),(1307,213862662881379),(1310,12987052816778052313120),(1311,871548477747684348347361263641),(1312,228707009282110),(1313,316950432568012044583183843357),(1314,132504104632497),(1315,1499222),(1316,1855553423610380396),(1317,37782916774043986778587184),(1318,576512433309761562),(1319,4722789855323237048370),(1320,38690090763106424826773529),(1321,118761685926023),(1322,124526480408516941180502096),(1323,12953452601),(1324,8486475169637500305608),(1325,8486470663288825380953),(1326,111225344855148633803726895),(1327,75264635363109005894017224),(1328,1121520017039089872),(1329,623996742240588306150480822446),(1330,8486331036855090659496),(1331,130307229155533),(1332,75264487744112722557165768),(1333,136901614297260),(1334,13208413754460270772294),(1337,1121529913046130869),(1338,9335174031210683580598),(1339,1121530463808970968),(1340,9187564034979104710865),(1341,1139547611231781084),(1342,76473745663680668939780273),(1343,1058469622188753101),(1344,1711502557166149724),(1345,7707932216071234532515991394426972),(1346,132504036917312),(1347,38689205310397983312445510),(1348,896342341883292443312474710090),(1349,9298276039463033012434),(1350,75264118786712700272099528),(1351,1058466323049701515),(1352,131955691233486),(1353,1139544312226996437),(1354,69521536631065378811396296),(1355,34155991763780352463994912),(1356,1139544312227045589),(1357,1085473625149415592),(1358,15101239504),(1359,1139544861982859464),(1360,133605831123122),(1361,100949475365906288218857546),(1362,12013617286),(1363,36574286084320138648354841),(1365,1121530462130938039),(1366,102814740267142),(1367,2596457946922180315549132560752669),(1368,9187573055923462799573),(1369,26297235985448724523532298),(1370,120956816359563),(1371,190773858123838),(1372,1008923974476701785),(1373,9003105606939157643476),(1374,133597307232307),(1375,8117522241875204046988),(1376,1053937981860438159),(1377,4464535439940503601184),(1378,8458366497383761163935109322858522),(1380,981886983818403975),(1381,264944558653512676857186967592),(1382,38690238422652149052440638),(1385,990912328639324365),(1386,9187573047126564462797),(1387,7895909108658951888924),(1388,136902151184556),(1389,4722789856972907151392),(1390,12952477745),(1391,63145348290971402350547985950191345693),(1392,13893034127),(1393,1666466560019808338),(1395,1080970025790455976),(1396,37783101309060161110409278),(1397,111225787599529900205940815),(1398,76473745650166570851860680),(1399,9335174027361318961352),(1401,29319808829428677921341469),(1402,139103053611165),(1403,9335169527061367455961),(1404,11806353092076257083417),(1405,118761684885575),(1406,1523775),(1407,68625776815219043325679982822327705674),(1408,13355929156955920621615),(1409,106114684625049),(1410,1139544311555875029),(1411,12322848430735546228806),(1412,14161100934),(1413,1630361895557636173),(1414,828762948495360138),(1416,97021019827457707991564320),(1417,9298276039463033086162),(1418,1058466873409224843),(1420,1139544311220289714),(1421,8929066404872709161106),(1422,124524082079557739037982752),(1423,8929215044004330766538),(1424,8929282601297611768013),(1425,132506252443860),(1426,96718677800186443045756969),(1427,4722789856972705759264),(1428,103367400792108542938767439),(1430,7708107968796173888456230609363006),(1431,13577366650333038387277),(1432,132506252443863),(1433,1089990971021205705),(1434,1666466566462398514),(1435,599233709292125307270466224332),(1437,139100771745960),(1438,14429601930),(1439,16980074664),(1440,103371275130816213738512454),(1441,1139544862318362829),(1442,136901546647641),(1443,136905572950073),(1444,136903762043084),(1445,12987070831177098764368),(1446,136903761952921),(1447,136902151110809),(1448,9298280542513911234761),(1449,1121523865061171353),(1450,8560329705973257543854),(1451,1139547610493149365),(1452,9335174024610325127337),(1454,38689906390261073732845630),(1455,1612416766616059942),(1456,1121523865061089449),(1457,1121523315305275561),(1458,896344759033901351275193958474),(1459,1062978719843696715),(1460,842273747645841542),(1461,869297544702091432),(1462,119311374598343),(1463,316947410474810426097557692478),(1464,9335174031209408135340),(1465,9335174031209609765079),(1466,12953387165),(1467,995415378779332754),(1468,1121529911972421813),(1469,76473745663681217957617864),(1471,8929237562002467578061),(1472,9335174029561080512725),(1473,134704336044232),(1474,32039633624114613744893962),(1475,9187564044322335940742),(1476,921139219441970303187357958226),(1477,1540284404713799705),(1478,1121530462131069129),(1479,1121530463204868153),(1480,1121523865060548665),(1481,534854176828936418478844510361),(1482,76473708765686172778922184),(1483,1842034374364004401),(1484,13208413748962376736809),(1485,777460801234050365134383431720),(1486,121510599155912),(1487,316941063208429071974319644701),(1488,1121529913046376658),(1489,1121529913046393045),(1490,13624262795),(1491,1094477525197996179),(1492,205064556347464),(1493,13355924648406880313355),(1494,1544798451580682290),(1495,9335169527061703000269),(1496,1121523315305160857),(1498,9335151511563212128465),(1499,316947410622438421332469669935),(1500,111225898316026437949849648),(1501,8929066404873044705419),(1502,1139547609419415733),(1503,134705812611288),(1504,9335174031760506552529),(1505,139104932864208),(1506,576512433309696026),(1507,1562783159316570150),(1508,1121520016837714127),(1509,1121523865061171369),(1510,9187564022332707479729),(1511,12953542824),(1512,1135041812513890484),(1514,37783396502006285545832488),(1515,12550856859),(1516,104575551798932480008347677),(1517,7895990143215137570841),(1518,136902151200953),(1519,62478746394127924395127306217507848288),(1520,117659959230603),(1521,1116992773347090489),(1522,1116992769656299574),(1523,316950432457200961457880498224),(1524,37783396483989687744757812),(1525,1058448728715903115),(1527,96718677800160054565314592),(1528,940931148534558564588705980448),(1529,1747432393037717551),(1530,123709890822301),(1531,1819489987075645487),(1532,120410617757883),(1533,102816485294234),(1534,981904030141407378),(1535,120960977551507),(1536,12550643854),(1537,1121529913046163637),(1538,67707852753721205614714937),(1539,13024266077540303896608),(1540,1139531116342476954),(1541,1896072624640639014),(1542,1135012671227568284),(1543,842273747042099354),(1544,6604362256090438828057),(1545,8966135548799832473746),(1546,14020102025498824892461),(1547,1094498968963571890),(1548,1094498968963571893),(1549,73450582456316567458594962),(1550,4612109392530448449568),(1551,8043465016613079097377),(1552,123159194714208),(1553,9150666050929376960608),(1554,1630427866859126826),(1555,73147133372170714242826386),(1556,1135039063399309484),(1557,14698004619),(1558,1040449725651321031),(1559,38689094494803559316799526),(1560,11437499272096421175334),(1561,11142617080943813640206),(1563,139102919409821),(1565,1089992620221554834),(1566,8486511180284925698087),(1567,10268852362),(1568,1414162722278776874),(1569,123709555335325),(1570,1121520017039106255),(1571,136903963304031),(1572,13651113095330943262770),(1573,9335174031210079281335),(1574,12322888959833724805134),(1575,128657693171867),(1577,120960977551547),(1578,12886392895),(1579,1761343),(1580,1135026963334570077),(1581,10402971711),(1582,9150287705671201398812),(1583,1008891537675518010),(1584,9150566928848098377817),(1585,9150639029324163661929),(1586,12885418039),(1587,8265123232005697019962),(1589,12322906976431257542726),(1590,12886327359),(1591,12885418031),(1592,1121530463204679852),(1593,1139534415481471184),(1595,138554706436213),(1596,1974499),(1597,76170628665970186218274972),(1598,9298172442927037055132),(1599,8486321992267675230262),(1600,9298276039463033053394),(1601,8486321976872633163830),(1602,128657558978707),(1604,1135028616763613340),(1605,1135030815786868892),(1606,15101296729),(1608,15101198425),(1609,1080992019110371495),(1610,9187577558973266985127),(1612,7342811698354348181614135569932316),(1613,38689574240771459292577806),(1614,3579082729848245248025),(1615,8892393620597372297385),(1616,1085491220020134100),(1617,599229175598796675348692066443),(1619,1121524415823773900),(1620,9150422813659485626426),(1621,9150548930945954291766),(1622,12282118282),(1623,131954280636463),(1625,1117015867252736089),(1626,1711436585461702748),(1628,1121520016770400409),(1629,136904298659993),(1630,14698274955),(1631,7896134288640320413774),(1632,1103483076057931942),(1633,21270183533374755887196226201645080638),(1634,8302021236950171861131),(1635,8597218685024632193230),(1636,8634085150470546735193),(1639,132506252288153),(1640,1139516818798157857),(1641,9298167934925336166493),(1642,297137346941367964621597106216),(1643,8855364996965891448886),(1644,123709756252314),(1645,1013430877001801935),(1646,123709488234700),(1647,1013431426891849943),(1648,1008925627905581208),(1649,1540294300586934359),(1650,1117027411990945979),(1651,12765583798204147130397),(1652,120406858768467),(1653,13208386729564038815782),(1654,1974318),(1655,108202698242195238399959087),(1658,9298194954321929101383),(1659,1878139591669481564),(1660,119857237205085),(1661,9298276032309361516649),(1662,10537255051),(1664,1433678),(1665,136904768422069),(1666,103371422700298190545748056),(1667,103372086810108647520862296),(1669,1099002567986659442),(1670,7707632599821088320456614069469224),(1673,13355924648408021327914),(1674,316946805790553200696800821280),(1676,1013431426757615773),(1680,1135041812513841332),(1683,7626800101776549144912080545464376),(1684,1099011914909573335),(1685,1094495120471548039),(1686,114857140314817162126532700),(1687,6899906535768945041562),(1689,12618117945200271351833),(1690,136903225057464),(1692,4612231017210527318078),(1693,4929066279031579845472555744346138),(1694,9187568552321285021865),(1695,9298280542513306992820),(1696,9298280542513239957673),(1697,1013428676367556761),(1699,1396179110363332663),(1700,616567892008974100318041473176),(1701,9003105611335123452051),(1702,8486430115490425069607),(1703,102261762416683),(1704,126447528566823),(1705,126456051392551),(1706,1139547611231748280),(1707,128646820257835),(1708,8265123242997524987979),(1709,136905372475561),(1710,139104932995265),(1711,8633913996085943459883),(1712,36573585135081780064796704),(1713,85772108308513),(1715,106389936675054052161749017),(1716,9150620988537844391975),(1717,1094495120404390089),(1718,1909594969065898043),(1719,126455514587175),(1720,11437260581316103290899),(1721,1121502422369714342),(1722,1121523315305357481),(1723,827014676888993628745944915982),(1725,8634112112688173015079),(1726,747786514375139103323181146126),(1727,792357796103220073476047437872),(1728,136355549028417),(1730,9150688561780017922200),(1731,124806113878154),(1732,1824026575072108616),(1734,297140974715081595626671513649),(1735,6863017558368784269427),(1736,37783396502000237560561704),(1737,108203325476538538166509615),(1739,1914089222441812010),(1740,1099011914439475347),(1741,1121530463808970936),(1742,136904298946768),(1744,8966135553199758000274),(1745,37782510950181812616658984),(1746,1121529912375124149),(1747,1013429227197423769),(1748,7896026214897338695823),(1749,227057741840443),(1750,9335174019114847150233),(1751,9335169527060629250201),(1753,136905372737756),(1755,316941969976580762539573641245),(1756,195610243976937196917075599370),(1757,2176963526717933445159),(1758,36574175430877293685628960),(1759,1121528813467566281),(1760,136904298856652),(1761,136904298856605),(1762,113261375774858),(1763,61479310120983581885907971940762877992),(1764,9335174031210683621558),(1765,91276187042908412123127846),(1766,950361788171845811),(1767,139103322177736),(1768,1089998668676251814),(1769,309514329703889416103032922159),(1771,500916249596007452945182734355896176640080),(1773,626472924366146514227314466984),(1774,1010270902270517682980094640178),(1775,316947410622438425180424880170),(1776,12282405030),(1777,13208337187768711635017),(1780,111830250545370408986271794),(1781,9298276025712023183453),(1783,138553095626845),(1784,29319735037954830299922472),(1785,108202661326189092844003375),(1786,9187573052623585460403),(1787,7140022245897703306200036886110240),(1788,138548934877277),(1790,131955220553809),(1791,172635338530842),(1793,6899884020518647644294),(1794,1080987064529297504),(1795,75264635291046463315312792),(1796,83567246254135),(1797,100065759207481),(1798,74962256266689967145156760),(1799,83569393999959),(1800,864786796167815192),(1801,4169387534761620529184),(1802,76473745663672971553325268),(1803,15033958529),(1804,136343804387383),(1805,100615851303058),(1806,100063678832697),(1807,136351656190009),(1808,1008911881324986431),(1810,806214708352213018),(1811,8043708243427744768027),(1814,1121528813870317752),(1816,75264118642582117221253288),(1817,9187564034979037544632),(1818,297140974715045566830726447156),(1820,4722884448507799199770),(1821,85768417058849),(1822,1121529912375025817),(1823,113643491624268673533354039),(1824,13208332681419566997542),(1825,8855491110951476633678),(1826,7600761173241754034209),(1827,111829881506892948957519927),(1828,3579091724402914885661),(1829,1139547610493157490),(1830,9003105606937009922230),(1831,1824007880823758854),(1832,1121529913448792245),(1833,284752506234715910802440798214),(1834,7140032177226632102028646422396960),(1836,108203104088588605979025455),(1837,8633945489401927565418),(1838,886401642303803698614343491631),(1839,1139547610560651457),(1840,128655343083563),(1841,133605830860978),(1844,138554572284001),(1845,106114684526745),(1846,8855491099955487432747),(1847,16107184225),(1850,8855301930079440609313),(1852,8855473044873370263623),(1853,9150512885652569923662),(1854,9150422813660022513722),(1855,871584746666110533030445285408),(1856,16980123706),(1859,9298275991627162722397),(1860,9298086840441269624910),(1861,9298239962829606887517),(1862,9298122867041077305433),(1863,9298280515572252205233),(1864,58491062446391488167112047417361137696),(1865,8486186877131357364311),(1866,9298280515572252205225),(1867,7600761203479598972961),(1869,8855139800492855271457),(1871,1089973376754573478),(1872,940910601039015841513018720334),(1874,316949224232528776009641082936),(1875,174245177351909006016041866308099236151328),(1876,136345952133145),(1878,9298212957725321977899),(1880,14564311239),(1885,5111783787408652625982233968566452),(1892,76171476923427309207920729),(1894,130873009199320292917641263),(1895,8855401009271242760281),(1896,114856808282398597606768730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23438c8df70e35 0xe462d88430d32 0xe40308039114a 0xcec46380388677) (w 0xe619d8039017e 0xcee03380690ad9 0x276a24dc0e10e15 0x1c5201cc03901f2)) (q (w 0xe439346799c76 0x1f7e1ad8e528da7 0x1c62417c99d1259 0x143c54f4899933e) (w 0x232447148a58516 0x12bc04488b38012 0xb9c20644af8926 0x149c25789fa9187))) (q (q (w 0x2262257c08d13f6 0x2a2a257c4af011a 0x24561e783c70a92 0x15b24c4c58314bd) (w 0x18c20ddc1bb06da 0xdca318c0070192 0x24b4208840d086a 0xd844e6858e932b)) (q (w 0x27364968439144a 0x2bda4edc2e7080d 0x145a505c43902be 0x10e457b8a0b10aa) (w 0xd9a42ac92d16fe 0x30c30d4367817e 0x1f7423587cc8c37 0x30c17689949417)))) (q (q (q (w 0x12bc04480830012 0x12be04689fb011a 0x22624cac2c9068d 0xe344de44af895e) (w 0x12be04684ae937b 0x12ba461c0c31185 0x2892257c9fb0a56 0x61c29f49db93b6)) (q (w 0x12be04684ae9473 0xf3c4d9830f15ed 0x1b5a537c4811477 0x168c53f86e7069e) (w 0x24b42e883ad1366 0x29c65698a248daf 0x24b42c78a671399 0x25ac205458f93de))) (q (q (w 0xbb6176863092d7 0xd0419e85871189 0x299e241892c939b 0x2e544d9836914fd) (w 0x337c4964aa9878e 0x3872533ca6713b2 0x11fc4964ac7895e 0x299e49689bf14ce)) (q (w 0x24b2567c9bf08fd 0x299c4ec4ad198e6 0x28c05285ec94cf 0xa3c1b28a248147) (w 0x299e53389fa814b 0x2b4e38c846b0f9d 0x1c32572c3b90e69 0x124c48a4af181b6))))) (q (q (q (q (w 0x1214496852b161f 0x1c5258bca67125a 0x22dc58b4b2b86d6 0x2c5e4968483125a) (w 0x2bc42ea8c771265 0x20ca59cc70b0826 0x2044401877d01b6 0x12bc5f18b390ec6)) (q (w 0x2fd4595852f0e16 0xeb41e8852b0a42 0x299c49684850906 0x120a3bec727162e) (w 0x1df44968833916e 0x299e2938a668efb 0x175463b89330e51 0x1df6533877c962f))) (q (q (w 0x299e3be8acf1259 0x1df449686ed0905 0x120a3bec89914ce 0x1df63be892d137e) (w 0xd9450780c51825 0x389c11c4a0f895e 0x24b41e6848494cf 0x267c38c8acf8efa)) (q (w 0x2d6e58b87269673 0x1d4258ac0c31629 0x1525bec75308d6 0x11ac3e54b7f8286) (w 0xf344fd47db8fb6 0x2ece3be892d090a 0x21545684bd38a56 0x2b462908bb290ab)))) (q (q (q (w 0xffc06c80511409 0x124c21c8a8b0802 0x24b4293887f13fe 0x2ecc3be828d095e) (w 0x2c5a502cbd31672 0x10ec2098a0515e2 0x1dea58bcb39125a 0x36402180530c42)) (q (w 0x261c06d87a7018a 0x1e44409880f0ec2 0x2ecc2578be3162e 0x24b421d8a0515a2) (w 0x120c595870b1672 0x215459c4053925a 0x28145688acf1766 0x188443f80528c43))) (q (q (w 0x255a029c92d0efa 0x30b441a462181ee 0x1e1423587828ef7 0x11ac39b477d895e) (w 0x261c3cb47378e6a 0x1e163be871908d6 0x24b424283cf1131 0x3674029481380a6)) (q (w 0x1202029c813125a 0x2a32409c92d07a2 0x20d61e78ab106c6 0xe545788c110ad5) (w 0x1c444628bf50716 0x14c496833f095e 0x2764595852b0926 0x21565788b5a8ad7)))))) (q (q (q (q (q (w 0x24c257895797c6 0xcfc2b58bf51656 0x2764029892d0826 0x24c03e870a8127) (w 0x14c496847d115e 0x2734029409393b2 0xcf403f456b925a 0x24c49689d900a6)) (q (w 0x36203fc99f0e32 0xaa452f4093917e 0x261e1e7838b072a 0xd0419f88c50902) (w 0x1fc1e789d900a6 0x27cc048407f925a 0x1fe03f8898940b 0x35ac1b489bf14e1))) (q (q (w 0x226603f8053125a 0x24b41a289bf1661 0xd1603f872300a6 0x168a558c2c30755) (w 0x13f42e885711292 0x12bc5f187270ba3 0x1f44ab870a9293 0x12bc49684130876)) (q (w 0x17424abc89900fe 0x2b1c390892d191a 0x22644ab87250e4e 0xd163948b2b068a) (w 0x8be142822f1279 0xda41b08a3b0b1d 0x24b41a2843914e2 0x20ba1a2c07f00a6)))) (q (q (q (w 0x14c496833d1366 0xb221a2c07f068a 0x14c21c89bf1ad6 0xf3c2408361925a) (w 0xd1603f892d068a 0x10d4456858f93f6 0x14c186892d00fe 0x20be4b987968ba3)) (q (w 0x4c444cc52f0e1d 0x13ac2438a0e915b 0x22b411c86431316 0xb4c05080c50f46) (w 0x20141b284070816 0xcf419f829106ce 0x163c1a0807f0ba2 0x2caa49ec053125a))) (q (q (w 0x24b41a0878f03fa 0x1e8a4abc4af00a6 0x20344ab8973129a 0xd9c0048051127a) (w 0x174403f89070c36 0x203c1a287d9062e 0xd0414884af0f1e 0x14c2c7833d067e)) (q (w 0x3143d14907925a 0xe341cd8c090352 0x273c4ab880d0ade 0x1e3c14889070ad6) (w 0x1fc25787d9101e 0xd0419e85d1068a 0x14c496858f067e 0x25244b987a08737))))) (q (q (q (q (w 0xd1438c839b0e4a 0x22b443c456b83fa 0x2cc3858af10e26 0xa441b2840b0142) (w 0x14c496833f067a 0x1fc2c781fd0e42 0xdac38a87110ba2 0xd9c61f48ad895e)) (q (w 0x24b430d8053118a 0x174403f88ad06cf 0x1c92456c7270b1e 0x15ac5f18ca912e6) (w 0x15ae25783450e32 0x1c9465589490f19 0x12bc1b587150ad6 0xd16456839b068a))) (q (q (w 0x163c2e8836700fd 0xd163948727068a 0xd1406283230819 0x14c2c785d100fe) (w 0x23141c884808647 0xcf41a08323139e 0x14c49685d10b1e 0x1fc4588c468647)) (q (w 0x163c029892d0646 0x26fc6b589fa80ff 0x1f6a191c92d00a6 0x215219ecb7d0f0a) (w 0x12bc5f1870b0826 0x2764191892d0876 0x11ac100882e8647 0x2b4c38c8a0b0fb6)))) (q (q (q (w 0xc8c59543458efa 0x27641b089fa8647 0x34ac4a043238646 0x197c17282f11366) (w 0xd864fd807f125a 0x1e921b3c32313b2 0x175443c87a71196 0x1ea436888148737)) (q (w 0x2bc4093839b0f26 0x26cc42c830f0d1a 0x28405983ad078e 0x14c496887b0902) (w 0xd1419189d900fe 0x2cac2578be306ce 0x2f8c36b8480868b 0x1d142b8807f125a))) (q (q (w 0x2cac257872f0352 0x1cdc3a387310e86 0xc8c4ec8367068a 0x24b41e78480868b) (w 0x2c844db84808737 0x24b403f839b08d7 0xc8c4ec834506ce 0x35ac1b48a588647)) (q (w 0x21bc6cc434580a6 0x641a28be10122 0x11f406c852513c6 0x31402984af125a) (w 0xc8c4ec836100fe 0xd861c58a58868b 0x12bc4b4882d0489 0x18c5bf439b80fe))))))) (q (q (q (q (q (q (w 0x36400c839b000e 0x27641cdc07f018a 0x2a321a2c323068a 0xb2428e89c7137a) (w 0x149402988b9079e 0xd9c1cd807f125a 0x1fa191c323068a 0xc8e19183458a4e)) (q (w 0xe6e4fd836780fa 0x30fa1b3c3670e31 0xbac458861b17fe 0xc8c1cd8367133e) (w 0xc8e03f8053125a 0xc8c4968a6f00a5 0x14c6b5840886cf 0x27ec496807f13b2))) (q (q (w 0xd9a029c07f0a4a 0x24b419189d90872 0x2cc19e436780a6 0xdac38a887b018a) (w 0x24b419189d90872 0xcf602983670e6e 0xcf4409846b1b5d 0x24b44ec843900a6)) (q (w 0x14e1a2807f0646 0x210a03fcaf10e15 0x26a43c0432380a6 0x17842ec8810867b) (w 0x1f3c23487ec868b 0x192c51483679016 0x8e4322863d0d26 0xe6e76887e486d7)))) (q (q (q (w 0x2aba235c2010e7d 0x1eac3de84fd0bb6 0x1edc3a787af0f6a 0x176c40744af80a6) (w 0x257c13e456b8bb2 0x7b44cd458f8e22 0x1ec41e1893e8ba3 0x14c19e87bb0e66)) (q (w 0x1c842e8871a8bab 0x358230dc7170ba3 0x7b413e46459bfa 0x225c46e84e08da3) (w 0xdac368864b0c9a 0x1cd45fa820d1c4e 0xf441e685df0f9a 0x1f3c3e087ab079e))) (q (q (w 0x7b420987c30f8e 0x14c60e436b80a6 0x1cde49786d08daf 0x2fd439a80db0ea1) (w 0x1f0c3d583d1079a 0x1df60298ab68e87 0x14c3c2c0a71135 0x1d2c100893e8f4b)) (q (w 0x1f6e02987610e56 0x1f9a3d2c2d90f49 0x14c2b581ed159a 0x176c0f68acc9027) (w 0x307c3d7481580a6 0x1ed4070873e905b 0x215636f857a905f 0x2fd243cc1311789))))) (q (q (q (q (w 0xd8422e48ad911e 0xd8664489b50a3e 0x14c0f68e251a75 0x22e645683609163) (w 0x24cc325856f0531 0x14c2ef81ed0da2 0x241e6ff8ac49197 0x24b6145828d08a9)) (q (w 0x1742497c99b0e41 0x104c28f8a59069e 0x1c5c45c889f125a 0x13ac55e83f68ba3) (w 0x18f416c81310d12 0x24ce02986bb112e 0x1f424dc49b0e39 0x252616c889a927b))) (q (q (w 0x1cca2e8c51d0ba1 0x14c6b3894d80fa 0x186e486861a92af 0x186c12c8d5b01d5) (w 0x29641a7851d04ba 0x116420985d10a3e 0x189a2e8c8b9125a 0x241a30dc05301ea)) (q (w 0x189e325864d0c7a 0xcbc1988bf11151 0x110c32a88dd070a 0x185c52084610d2e) (w 0x7cc696438580a6 0x18f62438b1288c3 0x2dd2454c5dd0e39 0x13545b048b99ab6)))) (q (q (q (w 0x16cc0318876920f 0xe2c1ca85691556 0x1d7440a875a90ef 0x1c8c40a8720921b) (w 0x180a4afc4130ba2 0xacc596460380a6 0xa4c635497397ea 0xd3c37a83ab0cde)) (q (w 0x267e19a8603196a 0x1d424dec0a71161 0x26f432a88dd12e6 0x7b420986171482) (w 0x1f243d587cd00a6 0xc0418d49738ad6 0x19240aa850905fa 0x15dc046878f03fa))) (q (q (w 0x2fd42e285c30566 0x25cc26f87b70eba 0x195420989bd12be 0x290446e88fd0c2e) (w 0x17442b588670cea 0x1d2a18dc05303da 0xa5c04684a50c42 0x2ac05485070af2)) (q (w 0x17142e18b2d0972 0x149459287591162 0x26f44af89730e9e 0x237430b86550826) (w 0x15ac38186b11482 0x14c18d81ed0ba2 0x2fd415988a28c43 0x2e624eccb2512e7)))))) (q (q (q (q (q (w 0xacc5ea88e7146e 0x27643c087b317ea 0x14142bc85770a4a 0x153420985c50b86) (w 0x237430b865509be 0x7b438186b11482 0x17442b5895f00a6 0x1c9c04686210636)) (q (w 0x188602986268637 0x7b43f9807d12c1 0x1fbc2328bd48c4f 0x1e2407b892092c3) (w 0x38c23282971c9e 0xfdc16f896117aa 0x2ac0468a59069e 0x14c28285070af2))) (q (q (w 0x1ec419a895685bf 0x189c16f8b250f56 0x195445885c50b86 0x290446e88fd0c2e) (w 0x1c0c3588867110e 0x14162b5805303da 0xdec070807d0e89 0x1fdc40787bb00a6)) (q (w 0xc6c49685250a0a 0x137c2e8856b0826 0xe2c63d431b92be 0x257c644852514b2) (w 0x15dc087897286f7 0x17142e180eb0af2 0x104c29489dd04ba 0xdb40df45058ad6)))) (q (q (q (w 0x237428287228a0f 0x257c0f6837b1482 0x14c2e8856b0636 0x37f4239437b8e4e) (w 0x141602987f31056 0x8414d80f70029 0x2e1433687830e6a 0x209c50e40158f8a)) (q (w 0x3c40f240218fde 0x2f9466140f183fe 0x5401080f10f12 0x17142e182df0aee) (w 0x237447e86170c76 0x1ac443388871482 0x2a405581ed0e06 0x1f4282805300fa))) (q (q (w 0x221c26f80d90086 0xfe405080f910ce 0x23f452c834f07ee 0x14c0f6856b1482) (w 0x29641c5845505ee 0x1494496831b0826 0x1c9c2e8895f06f6 0x329c2d740158e36)) (q (w 0x257a010c449089a 0x2e346e140a98a4a 0x322454140ab94be 0x2a0405540f18826) (w 0x14c0f68a4111ba 0x237420980f10537 0x3c602981ed1482 0x290416fc8dd1505))))) (q (q (q (q (w 0x104c18dc05303da 0x5405480f1125a 0x39b43d240a98ba2 0x3c611888050eba) (w 0x15742db852d16a9 0x2fd435184cf054e 0x18c378437b8042 0x189e0ab81468a0b)) (q (w 0x2a42ed85df0f6d 0x12a42d740a98ba2 0x2d52336c395141a 0x133c1538d350aba) (w 0x117414886a30042 0x31f2010c52d0cda 0x14c6d542a790ee 0x8414d82a68cdb))) (q (q (w 0x8c420989b5090a 0x8600a80a90ba2 0x16bc4c684a90acd 0x24cc390429b9556) (w 0xa6c2b785c30dea 0x14b4292870f0e2e 0xc6c04282310826 0x17442098021125a)) (q (w 0x159200ac0150152 0x1a42010c5af0956 0x1c8a054c2251392 0x5600a85db0ba2) (w 0xe2c1ca80210755 0x5600a871a8537 0x202a153c5290e1d 0x2bfa18dc99b0a4a)))) (q (q (q (w 0x5439444ab80a6 0x17461a28816802b 0xf721b5c74306d5 0x1444525862109fa) (w 0x234078818717c6 0x14b4387851f095e 0xf3c48083d10826 0x54236852506d6)) (q (w 0x237428f839a86d7 0x83406d8a290c9a 0x1fac39c87af0eaa 0x7b4209852506d6) (w 0x346400a83d1079e 0x1474587436b802a 0x36c05388ca87bb 0x203c3a0875d041a))) (q (q (w 0x61c5f344af8f6e 0x14a4046870f17c6 0x1d3a288c05303da 0x2c3a310c901137a) (w 0xf4425789010a22 0xf761ee83cf0c42 0x1d5410680db0e6d 0xf743f587390f5e)) (q (w 0x24041e881ed0826 0x14c1b58015079e 0x24321b5c0151a32 0xf7628f856b137a) (w 0xf743f2851f1025 0x541e784130a4a 0x1d442ec89bc87bb 0x3262257c7c10f9a)))))))) (q (q (q (q (q (q (q (w 0x1c14387875b0a06 0x15e42bb85230a3a 0x80425c85a30eba 0x1d2c3ed86bd0dce) (w 0x210c3b087590e56 0x7b407c89bd1482 0x1e94404451180a6 0x148c28e89650ec2)) (q (w 0x8c4288856b0bb2 0x140c3f244af895e 0x12fc3f388ab0a3a 0x3a942bc85770982) (w 0x8042e285c30b4a 0x210c3c388dd0dce 0x1f8c2ec80f91482 0xbdc25787eb0e72))) (q (q (w 0xdac68c89b307ba 0x7b420983cf07a2 0xdae0298015075a 0xe3c1eec07d07e1) (w 0x541b5892d095f 0x144634087f28983 0xf5c1d6849b0c29 0xdac260871d0e2a)) (q (w 0x281c3f04615802a 0x104c30a87390f5e 0xf5c1b583ad03da 0x185602980150982) (w 0x1bf2310c1910d21 0x13f44b8464d80a6 0x104c45c864c8d03 0x11641d685dd03da)))) (q (q (q (w 0x541b584c10e3a 0xcd43f340158c2a 0x28743f3436b8f82 0x185611186ee8983) (w 0x1bbe12c825d01d6 0x1ca2378c2d90d15 0x2f643ad4015802a 0x1bf602981ed1336)) (q (w 0x1c16042808d1825 0x7b452088fd0df9 0x1cde38d86fd80a6 0x124c3828743869e) (w 0x1d143a186a28e8b 0x112c20982310e2e 0x1d0e00a844f088e 0x1d163d585e50f99))) (q (q (w 0x20244b280a71291 0x14c11885e50ec2 0x17943d747db8e2a 0x148c3ed48138fd6) (w 0x1eda3edc44f0826 0x1f6c43bc90b1b02 0x543a187451026 0x202451f873e8e87)) (q (w 0x219c4cd88870fe2 0x318442547db80a6 0x1cd2458c0530fc2 0x1f473d88cb940e) (w 0x242e20987c30f56 0x1f6a486c05303da 0x318450349498826 0x14c3d787e10e72))))) (q (q (q (q (w 0x20be41787f092af 0x104c4ab89491336 0x104c49749499222 0x243403e8948925f) (w 0x147c2498705069e 0x24363a1823103da 0x1d443e480df038d 0x24443e187c10f56)) (q (w 0x20ec3ab495f80a6 0x221c74887f11077 0x7b4520886711fa 0x257c03e891100a6) (w 0x1f9c19a8d6092c3 0x7b44b087eb0fc2 0x1d5a4b0c05312be 0x29c149875d1036))) (q (q (w 0x19d41a784690756 0x290443386fd11fa 0x1bf602982d903da 0x1bf440dc07d105d) (w 0x1d5406f87e092e7 0x25844b989bd8f5e 0x1d424afc91112be 0x25863e187c119ce)) (q (w 0x24343a1841312bd 0x242e029890a92bf 0x1fc4402881b0695 0x104c433899b110e) (w 0x1a8c1a7891100a6 0x7b4485845308a2 0x1f441688b088a3 0x7b420984510fc2)))) (q (q (q (w 0x257c48687431222 0x24bc38b4451802a 0xd3c3a1891103da 0x8c422884930e0a) (w 0x18c2b644518e36 0x7b42c747059826 0xd3c40f89208e87 0x1edc3c08bd901ea)) (q (w 0x14c3d987bb0e9e 0x195452088fd0e86 0x7b438186b10c2e 0x147403e808d00a6) (w 0x149420985290e1e 0x147443b474388a2 0x1d0e22887431037 0x1954368808d11bd))) (q (q (w 0x1ec448881ed0c2e 0x1d0c0298015089e 0x1f9c709870e8e87 0x14c0f6851d0a52) (w 0x1d0e22887430f5e 0x37f2332c28b0cc9 0x244420984430a3a 0x11440f6805308da)) (q (w 0x2adc5ec47438e86 0x207e02981ed0eae 0x104c52c834f116e 0x1a4c5ec870c905b) (w 0xd3c485c1ed10ce 0x14c24282c30756 0x104c292882d0cca 0x1c72416c451002a)))))) (q (q (q (q (q (w 0x54416890d889e 0x20b6228881b0e36 0xeec36a885d0a85 0x119419a8a1d0972) (w 0x25843b0875d0eb2 0x1a64366869317b2 0x11b40f6884310ce 0x126c38a446580a6)) (q (w 0x24be0c3827a90bb 0x1d0c416846d1279 0x12e403e85d48e87 0x1d0c3d987bb0f6e) (w 0x149440d808d08da 0x7b4228882d0a3a 0x17561658bc288a3 0x1d0e2c085af116e))) (q (q (w 0x23b404681d30b59 0x5422885810246 0x179c2f587b688a3 0x206e04681be8b5b) (w 0x15941b6856704b6 0x1144118851f0926 0x1bf43e1482d802a 0x110a37ec90f0fe2)) (q (w 0x243c37e8dfd1ac6 0x22c237ec05303da 0x1f437e87e11ac6 0x22dc48781ed0826) (w 0x1f1a37ec015105a 0x21e60298e2710f2 0x21e235fc1310d7d 0x17843e447378e6e)))) (q (q (q (w 0x178440248798f9a 0x17843f348b19012 0x21e445886bf0fd6 0x2794243870f0e6e) (w 0xeac0df834f0ace 0x21424282c3011a 0x159235fc25b0462 0x14b424989e50a0e)) (q (w 0x1bf435f86648a0f 0x114400a8413105a 0x5413084508d7f 0x1c9a35fc9e30d7e) (w 0x1cde39186fd8bc2 0x4c44b285e30fe1 0x242a416c2310e1e 0x8045e3487980a6))) (q (q (w 0x1e3c3a080f517b2 0x7b440787fd0eba 0x1c6c43c86fd00a6 0x121416183ab069e) (w 0x1494294807d0e1e 0x1afc28e88b70826 0x119440f46fd802a 0x115c17b871b121e)) (q (w 0x149452c834f0716 0x104c28e86fd0cca 0x5435f84df0b76 0x119600a845104c2) (w 0x3e437ec51d0e6d 0x14c22886bf08ca 0x160409182a488cb 0x5422884650d7f))))) (q (q (q (q (w 0x11961e688b688a3 0xf7243cce450f55 0x11941eec38f0cca 0x3092458c451002a) (w 0x15bc38785650262 0x211435e8523069e 0x1f0c0f68a411336 0x83402987f11ab2)) (q (w 0x1fdc3d883cb0e76 0x114c22883ad0826 0x54458844f1222 0x1e0c64e87349217) (w 0x2174425495f8f56 0x7b448883cb075a 0x113c22980530826 0x22c422880151216))) (q (q (w 0x242c1e589569217 0x22c422784530a3a 0x114400a81ed0826 0x1fc441d87c29163) (w 0x104c520846511fa 0x114441dc05303da 0x37c3ae490b802a 0x212c43c8a1d0f6e)) (q (w 0x61c579495780a6 0x25ce3da875b100a 0x7b420989571215 0x11444588877075a) (w 0x214c51a8a4c9217 0x207c3f780a7069e 0x7b43fb87570fe6 0x14944ab805310ee)))) (q (q (q (w 0xeb40f684131216 0x5423288b110ee 0x2043c3490b88a2 0x1a9432a827d03fa) (w 0x1f843aa80df08ee 0xfc448587eb0f5e 0x7b420984650cca 0x11441c783ad002a)) (q (w 0x20602988b110ee 0x2340ce8a4f0f11 0x21141a7856f0ad2 0x1f0c0f684131336) (w 0x202485c0530fe2 0x1eaa4e4c015121a 0xf2c73a8a1d1196 0x104c02983ad1096))) (q (q (w 0x22c443b845103da 0x272400a808108a6 0x20b46ac87848103 0x20ec23287f10eae) (w 0x5422884130a46 0x8043c443cb80a6 0x14c3fb80f91216 0x5448683ca88a7)) (q (w 0x1194487883a8797 0x1e1600a84510796 0x2bd41ea84530e75 0xf2c232890f0f0a) (w 0x540408451075a 0xfbc2438de28797 0xdfc37386b10aca 0x214c42187030ade))))))) (q (q (q (q (q (q (w 0x1fbc41282f7069e 0x104c2928457103e 0xeb42dd81ed0a9a 0x1fcc48787f7071e) (w 0xf2c23287c30a3a 0x984029801508a2 0x11421e5c0150102 0xf2e1e5846d07ba)) (q (w 0xf2a1eaca1d0eb9 0x1c6c040801504c2 0x23e429684928103 0x18043878237033a) (w 0x11a444d86950262 0x1fc43ab8d59014e 0xf2e02983cf0f86 0x15940e7836d1035))) (q (q (w 0x8c428f849311f2 0xf7604080150b02 0x1a64300893314cd 0x39d21f7c1310d4a) (w 0x11cc43c8453866a 0x1a5602985ad08ee 0x25823c2c3ef12e5 0xd3c5ec83f70c16)) (q (w 0x1c3c29684930aca 0x1a5434c88970f0a 0xf2c1eb83ad07ba 0x114404083cf0b02) (w 0xf760298413002a 0x1f1c74b83ef08ed 0x29c14c460b80a6 0x1a641f7875b0f0b)))) (q (q (q (w 0xcd474d43ef80a6 0x14c305847708e6 0x179c07887c88c17 0xc52078c3ef0c16) (w 0x141c29682170926 0x31c218ac58104b6 0xfbe075849309a2 0x357407883150e1d)) (q (w 0x8c420983cb07ba 0x542c083d7075a 0x1e1a078c4510102 0x195457c81fb011a) (w 0x37445084770d4a 0x7b420983ad0eaa 0xf5c39c83cf0fc2 0x14c3d784510102))) (q (q (w 0x13021e5c0f1062b 0x1f043f083cb1aba 0xeb40f6841301e2 0x540408451079e) (w 0x2041e9801515ea 0x12ec16040f188a2 0x2543318333052e 0x285c442827d172e)) (q (w 0x1b4037851d0fe6 0xa64325860d019e 0x1fbc3d880a701b6 0x7b43e1873b0eae) (w 0xf5c2c083cf075a 0xa643a8406f80a6 0x1e1204ac0531c4e 0x384477429980a6))))) (q (q (q (q (w 0x1cac3a7875d030e 0x1a64294870f0532 0x7b4037851d0d2a 0x14c1eb8581075a) (w 0x14c6fe847480df 0x25414c83d48583 0x358c160409583da 0x357438e80950d32)) (q (w 0x16041e783ad00de 0xbdc18a806f87ae 0x3c4292838f08ae 0x2041e78413002a) (w 0x28c067409588a2 0x1844170806d0542 0x142c36186c50cd2 0x12dc36a8a9702aa))) (q (q (w 0x3554307866f124a 0x89435286990d3e 0x3ac19a834b021e 0x357412f825b0fce) (w 0x1d543f180dd012a 0x1bc3e087e10e72 0x104c292845705ee 0x541e7838f0b76)) (q (w 0x137c228808107ae 0xf4c57a805301e2 0x5600a84510102 0x1ef2036c0531051) (w 0x1be48088170bca 0x298a040c8691335 0x116204ac6a10372 0x147c58740a386c2)))) (q (q (q (w 0x2b6a051c4590146 0x1ed2067c05317c6 0x3c63de87b7159a 0x20dc029806f019e) (w 0x28c296808d0826 0x14c03780f0819f 0x33c046883700fe 0x33e20980a30a5a)) (q (w 0x124c078c91518f9 0x1c52067c459019e 0x1be4750429980fe 0x15bc54442c180a6) (w 0x2904380899b0d7a 0x1f406742e185b2 0xeac2588a58819f 0x33c1c58a0d078e))) (q (q (w 0x1c4a067c4591912 0xe2c54a4315802a 0x1ecc19e8ea486c3 0x19542c787bb0f6e) (w 0x14c03781710c2e 0x31f41d683d1011a 0xd8418a851d08b2 0x322422c80cf0a4a)) (q (w 0xf561e882988797 0x14941b083cb18fa 0x33e22c8c89019e 0xb821e5c26f1355) (w 0xf7662b82e180a6 0x1e9c2ec80a30f46 0x1e6c3cb87a10f52 0x31f2051c0150826)))))) (q (q (q (q (q (w 0x31e41b08a8b0a92 0x114622c8c890a3e 0x11d61d584b11625 0x14c3a08a510f1d) (w 0x228c1998a548963 0x15e42bb84b117d2 0x210c37a85c50b86 0xb8440744b180a6)) (q (w 0x43c0ce84b11012 0x278c07582c10ad2 0x14b420989dd0492 0x31f41e883ad02e2) (w 0x11d2258c4590c5a 0x1ca2260c38b078e 0x152422c84c10962 0x12c622c84c118fa))) (q (q (w 0x12c4260c56b0ba1 0x124c1b080f08963 0x28c64484510962 0x28e38d8459019e) (w 0xf4475282010e61 0x14a44da8243075a 0x1e7c3d1877f00a6 0x14c26080770f4e)) (q (w 0x80407a81e481e3 0x1d043fe878f08a3 0x14c30b863b101e 0x130c2628d0c8963) (w 0x210c37a893f108a 0x364c39e44c580a6 0x121c38885078402 0x142e02987030d62)))) (q (q (q (w 0x142c27c823d0acd 0x5c420984c513c6 0x79c47989c2847b 0x1e446b484f50116) (w 0x8f425844c582e2 0x3a9211ec3ad02e2 0x200c40887930a0e 0x245424384c5047a)) (q (w 0x185c381863b0d62 0xc1c18985290e1e 0x130403b817108ba 0x14c22c83d1075a) (w 0x33c28e80f118fa 0x14941b0845d002a 0x1de64484590146 0x1dc1e7883518f9))) (q (q (w 0x1ca2051cc8908b2 0xf2a067c7150bbe 0xa6c4c440f1912a 0x176c391423d879e) (w 0x28c11e8c7c8537 0x116403b83cf1912 0x1f0c73d895e80ef 0x8f643789528147)) (q (w 0x2063cb80810f41 0x1dc1b0cd191159 0x1f44a480a288b3 0x25441b834f0826) (w 0xd3c291808108b2 0x54209806f1516 0x20628f8493141a 0x181a04ac3cf1159))))) (q (q (q (q (w 0x1eac3c1873513ea 0x1fc2258c0530f86 0xe1440544c59336 0x16542a684c51336) (w 0xeb41384385913e 0x227c1c2834f14b2 0x20dc258871500a6 0x25449685230826)) (q (w 0x20403b807d0a3e 0x25403e808d10ba 0x233a040c0770102 0x15b42fd8c05033a) (w 0x13141a7870314b2 0x124c3d887ef0f12 0x20438d409580a6 0x20412583148103))) (q (q (w 0x92c389408180ee 0x113468c86a284e3 0x16fc57543858892 0x1aec44386cd0dea) (w 0x14c19a84fd0d82 0x12c431e86f08963 0x180c1a783850f3a 0x1e843d487a30f4e)) (q (w 0x12c603784130f2e 0x210c46e864b1659 0x20243da88051482 0xacc160831b1336) (w 0xd3c037841317ea 0xe14046883700a6 0x278c35042c18a5a 0xe1656080d88637)))) (q (q (q (w 0x158c0688253048a 0x204258852d08ea 0x1eda23ac01500ee 0x1bc3de87b505c2) (w 0x24b4257847485c3 0x11d603b80810582 0x28c170849b0fb5 0x2012037c06f00fa)) (q (w 0x20dc03740a3866a 0x2834545834f0636 0x12c4160852d08ea 0x20403b80150826) (w 0x11341e7837a80df 0x24dc65a42c18892 0x1fe43f887f30de2 0x1f1c72184e685c3))) (q (q (w 0xcd4367431b8f9e 0x1e8c3ce870f030e 0x1e5c3d087a90f2a 0x38458885f086f7) (w 0x1eac3e487830e6a 0x28a23ac0530f86 0x14c190831f05b2 0x12be28887f88147)) (q (w 0x1dac0c38dfd0d9d 0x1f3c3d587c70f92 0x267c3db44b18f86 0x195413d87290f6a) (w 0xa4c0f980a30cee 0x158c2af83ab0b6a 0x10c5608245195e 0x121c170889f01b2))))))))) (q (q (q (q (q (q (q (q (w 0x12c426888370e1e 0x28e209801506f6 0x6e4535810103e1 0x541bd80a30a0f) (w 0x193417040a38826 0x28c1d683d708ea 0x20dc38780d1113e 0x94c12780eb0a0e)) (q (w 0x1dc160848706f6 0x1bc20980150102 0xf5c25540a38a5a 0x26bc22d86cd0eca) (w 0xb640c3833509fa 0x1e543d1879d0e1e 0xb863cb87a10f52 0x12c2078c0f11969))) (q (q (w 0x3c21bdc2c10826 0x1fc43d887f3127a 0x11e2078c89f0ff2 0x1ef2255c053180e) (w 0x126c73a882f133e 0x32bc0788dfd0956 0x20dc387889f00fa 0x3c45b180ea81e3)) (q (w 0xb841bd82531806 0x188a078c4130582 0x12d4076816d19ee 0x159465784d10ade) (w 0x10c1d3854901d6 0x1c3c601889f01b2 0x152450a437b906e 0x3c4068825306f6)))) (q (q (q (w 0xb0429680a305c2 0x1dc00a841300de 0x54138871b0102 0x176c1ee406f80ee) (w 0x1e5c3d087a90f46 0x21bc12240a38826 0x3004475804f02f2 0x5405185310162)) (q (w 0x28e03b808100de 0x6e404780d11c05 0x176c33886f681a3 0x342078c05309fa) (w 0x104c12580f10376 0x1f9c3f287ed00ee 0x54051879b0102 0x1bc298806f0926))) (q (q (w 0x206294806f8102 0x28e1c5838f14b1 0x9ea068c1fd0c5d 0x192c03e8be3195e) (w 0x3c602984c11086 0x79c16d80570001 0xeac1a783f707f2 0x3d449082930542)) (q (w 0x1edc3d987bb0f02 0x17ec35880f10f56 0x104c520870311fa 0x14c68c84c1019a) (w 0x149400a88370e1e 0x1dc037808108b2 0x603b83150496 0x21c04780b50e91))))) (q (q (q (q (w 0x1bc03b80010a4a 0x13d44d34001862a 0x2122043c245049e 0x21c2b184f90116) (w 0x2c403e83f114b2 0x115418983070146 0x24b418a80770146 0x6000806f0a4a)) (q (w 0xeac0a285610489 0x370c00c82c300aa 0xb040588c010156 0x20428e83cf17ea) (w 0x1dc0378001062a 0x13e40a28b3c8103 0x29644e3836d0aba 0x268c24d8828810f))) (q (q (w 0x3d43c740ab80a6 0x28743d840b58ffa 0x20dc20980ab0f6e 0xeb41eb8475075a) (w 0x1c3c44f8413010e 0xc1c18980010a3a 0x28c22a83150a52 0x1bc040892d0a4a)) (q (w 0x29041d682de810f 0x14743d18243143a 0x1ea43bf879d0bba 0x149400a84130f2e) (w 0x42948081125a 0x3aa000c05300de 0x38143fc40158152 0x92c000406f9cd2)))) (q (q (q (w 0x3522000c077010e 0xe2c1ca8b790246 0x1c6c046800080ef 0x20602987028003) (w 0x3d404085fb03c9 0x1c3c03e89a90e3e 0x21e29188370a3e 0x2ae38a85e50e4d)) (q (w 0x1c6a043c711010e 0x21dc078c7211336 0x1a8c1a7852d106e 0x111c225841308ca) (w 0x90e00080870e2e 0x3c2127c9e30ac9 0x124c43b824f069e 0x90c38b80870826))) (q (q (w 0x21e4322408798aa 0x3c602987c30f9a 0x1fcc34c807d1d21 0x14c4888dbd1086) (w 0x2c62121c41302b6 0x104c4cd834f015a 0x37c3f840ad80a6 0x7f412180ad0eb6)) (q (w 0x37c22142439222 0x203c3fb824f866a 0x1c6a138c0530ec2 0x420982710486) (w 0xf0c4a642439222 0x1eec3d887b7143a 0x104c07884130486 0x90e388851f010e)))))) (q (q (q (q (q (w 0x1c0c0be889301a1 0x1f146a688791586 0x1f0c3d587cd0f06 0x296a138c0531222) (w 0x14c4cd884b069e 0x104c160c7210543 0x2b403e89a885b7 0x1d6c06f87b4815b)) (q (w 0x25416d80ad05bf 0x9c438d89110826 0xc4c33285230e1e 0x124c5828457061a) (w 0x25612180870002 0x1e343c080df0541 0x2543c3874b0f12 0x2444291870f04e2))) (q (q (w 0xc4c18684130cca 0x90c2498b0508ae 0x3a9204ac0870002 0x1fcc262834f14b6) (w 0x24443fb87ef11be 0x2444160827180a6 0x1a9432a827c8543 0x1f9c3f081fd0696)) (q (w 0x244415087eb0f5e 0x2b416f82708543 0xa844de89110826 0x25407880010cca) (w 0x2b620980870486 0x1e243c0824f0f1d 0x25407880ad0e96 0x14c04389110826)))) (q (q (q (w 0x342043c31502e2 0x1c7c07a87270972 0x268c140864f0e46 0x1c3c43b807d1352) (w 0x21c292851d0a52 0x1fa04ac7110e2a 0x20dc04a871500fa 0x1f0a043c0870a52)) (q (w 0x95c18a409590f2 0xc52043c001010e 0x21e0008087049a 0x1d0a056c0531435) (w 0x47453e40d1879e 0x15942a489c681e3 0x1604291852d0926 0x404380d10cca))) (q (q (w 0x1de1c78076823b 0x90e3e185ad08e9 0x16b46b18dfd0955 0x93e387871d195e) (w 0x3ac26a8c9f1aa9 0x94412a830d049e 0x104c03b84570b9a 0x404380d1062a)) (q (w 0x2cec18a4077823a 0x23b409182210002 0x21c2c0807707ae 0x21a03bcc570002) (w 0x1eda068c00101a2 0x1c746b188ef152e 0x14c1d68243195e 0x22f208ec413096e))))) (q (q (q (q (w 0x1fbc07a8a170936 0x93e65787890f62 0x233a138c5490ad1 0x1a943c087b30c76) (w 0x93c6b1869511de 0x67411f80d90086 0x20dc3878caf04e2 0x35540f98053075a)) (q (w 0x1c3c209851d023a 0x48c1eb8529106e 0x1494128825501d6 0x160403b831501a2) (w 0xc5412680870002 0x418a82570002 0x28c1564001811a 0x1b9203bc00114b2))) (q (q (w 0xe72043c6c712de 0x14c23d40a380a6 0x476029847681a3 0xfe2127c05307f5) (w 0x14c1fb427180a6 0xab602984788543 0xe82160c05308e5 0x14c1d142db80a6)) (q (w 0xb86029839e85bf 0xc72183c05307f9 0x14c18f431380a6 0xc760298320862b) (w 0x293a18fc0531095 0x14c528432180a6 0xe76029884486f7 0x29021cfc0530c2d)))) (q (q (q (w 0x14c43343a180a6 0xf5e02985d68747 0x2b7a11dc0530475 0x14c58343dd80a6) (w 0xfde0298b4087e3 0x21320a8c05302a1 0x14c13543f980a6 0xfee0298b9e84d7)) (q (w 0x2ba21fec05317b1 0x14c428445580a6 0x11ce0298b5c88b3 0x181a23ac053140d) (w 0x14c593447780a6 0x110e029844288f3 0x293223dc0531a71 0x14c69d44ab80a6))) (q (q (w 0x13160298ac28963 0x35b2283c0531ac1 0x14c270450b80a6 0x4fe029813e89c3) (w 0x2b12288c05313cd 0x14c6db456b80a6 0x163e0298dde8aef 0x23522d6c053185d)) (q (w 0x14c21645b580a6 0x16fe0298bc4885b 0x3a422e8c0531cfd 0x14c72445d780a6) (w 0x181e0298dbc8c07 0x38e2305c0531c25 0x14c753460d80a6 0x1c602980708c1f))))))) (q (q (q (q (q (q (w 0x3a92103c053040d 0x14c380461180a6 0x133602984cc8c2f 0x3952185c0530615) (w 0x14c49f462d80a6 0x18f60298a428c5f 0xe207cc05301f1 0x14c4e8403980a6)) (q (w 0x1936029875e8c8b 0x345201dc0530075 0x14c29d464f80a6 0x1996029885a8a77) (w 0x71a334c0531349 0x14c56d41c780a6 0x14e02986d28cdf 0x2f2a03bc9bf00ed))) (q (q (w 0x144c2a5467189aa 0x19de34282da8a27 0x2dc234ac6a91575 0xf6423f469f83a6) (w 0x151c2d746a19646 0x2c8c1ec85830d42 0x31e455d46a18e4a 0x1a8e2c084470872)) (q (w 0xf3c2d784d3116d 0x31ea351c5810d46 0x26fc000869504ba 0x223c2908c79141a) (w 0x1a8435180cf0ce2 0x27ac07546958e4a 0x356c55d85850b56 0x1c9435180cf18f2)))) (q (q (q (w 0x1a8434a83cf07b2 0x1a8434a83df0dda 0xb646bb87d68d2b 0x1f8c62687d08d43) (w 0xa6e14d87288d4b 0x198a354c4391665 0x250a1dec3bd0782 0x261c46243c199fa)) (q (w 0x33042d946bb867e 0x93474746c18422 0x2d8c50484b48d9f 0x134c5c146d389a2) (w 0xab236ac5b70b66 0x32d2376c32f082e 0x16432c46f78826 0x7d413d46f986fa))) (q (q (w 0x4a409785f501c6 0x5b40b580ef01e6 0x38e13686550c56 0xecc1d188870581) (w 0x3045f5426d8bc6 0x1c06187868c8beb 0xc8c32a86f51659 0x1c0e2ef81ed073e)) (q (w 0x182a395c8dd0741 0x4c411d460b84de 0x1d0e67187ae8477 0x1d260db80610489) (w 0x5ea3afc0390f75 0x6dc3144765981a 0x18a60628157048a 0x1e161958527189d))))) (q (q (q (q (w 0xc1a056c3570159 0x74c2d947db86ae 0x4d4516458d8b1a 0x206e586870e826b) (w 0x1dc6508a7908fd 0x207e290851f14b2 0x1c8a414c1a90f45 0x1c54290882d8bd2)) (q (w 0x88611085b8905f 0x16e640485e50f69 0x11a241ac9050f59 0xf431848378d26) (w 0x26dc40046318296 0x20ee70b87b30bca 0x210e70b83d90155 0x210c70b847d1645))) (q (q (w 0x211670b8a9d1087 0xcf20a9c1530471 0x10e459b433d97c6 0x2bdc20982a09093) (w 0xd5c33f84fb11fa 0x204c16c8b290d6a 0x26cc41d88351092 0x1d1470b83ad019e)) (q (w 0x2eba150c5b9105e 0x147c15045b98896 0x211406785b90a3a 0x2f0a150ce170e4a) (w 0x385c15080cf1086 0x153434a80aa8543 0x1c52055ce170542 0x2ae05582a1905a)))) (q (q (q (w 0x120233fc4a90925 0x331c2d746b5889e 0x373a409ca770e8b 0xa8470b882d911e) (w 0x152a055c0cf0156 0x18c40a440cf8b92 0xa861918b1c8293 0x1dfa2e4c86b0e41)) (q (w 0x18c66be879f0b6a 0xb7a138c35704e1 0x9f43d8482f86ae 0x126c3d848358156) (w 0x24941eb483b9ac6 0x21162ed87ce9087 0xb7a2b5c4250ad5 0x61c150484b8d0a))) (q (q (w 0x1a863508312909b 0x3742428c9450741 0x2db42db48538526 0xbae175841090b7) (w 0x2afa433c9cb07ad 0x2fd44b148699522 0x106408e4877999e 0x1ce1cb807290f3)) (q (w 0xf5a1cbc21f1ca1 0xc8c524488f9316 0x43244ac4fd0bb6 0x2d34476410d8036) (w 0x226e03581c2912f 0x131a44fc33501a1 0x77c26544c78226 0x228633a83a28997)))))) (q (q (q (q (q (w 0x22b66cd8bd11c59 0xdc2433c2d910cd 0x1a61c5840100d2 0x6d60da8c791cc5) (w 0xc1a322c91f0c89 0x1e0c3c6835705b2 0x1cac2e243078f0e 0x22f6730816e9163)) (q (w 0x232e1d783b10cc5 0x1e442f089750f15 0x1b2e45086ca919f 0xed406888db19c5) (w 0x1774217844291ab 0xa7433b83a291b7 0x113c6e184c08cef 0x27ac05544c18906))) (q (q (w 0xf361e68aa891df 0x240653083cf00ed 0x1d6a482c1d90209 0x13aa485c80b084a) (w 0x7f43ca488f911e 0x25a42fa490d8f4e 0x57c2e685189223 0x17360c381688a33)) (q (w 0x245638582010e4d 0x247e10b8e8f0509 0x15ea496c2cf09b5 0x1bd445885c1070e) (w 0x245c37f457b8646 0x227a063c007018e 0x113c24149339cfa 0x4640f48106926f)))) (q (q (q (w 0xf845ca401b8036 0x12e4359410787b6 0x10344ae84108233 0x1ace605808083d3) (w 0x144249ecdfd0e39 0x34f4718493f866a 0x2526038871c928b 0x1f1c3e288cd0f7d)) (q (w 0x1fba3e5c7c10f96 0xe242d949239246 0xb821b9cd2106e6 0x204469831f19d2) (w 0x25760c389ae929b 0x1c3c38e8e6f00e1 0x2586055884292bf 0x2f0a417c29d105d))) (q (q (w 0x1eb24b4c8af1792 0xc1438047438e86 0x1c064218542860b 0x34ba4b7c08916d1) (w 0x31243f240b98172 0x94c07547e98fd2 0x7ac0dc8d3f09aa 0x358c18f49738362)) (q (w 0x25d604088d31a0e 0x25d438a826f19d9 0x25d6055840b19a6 0xdcc06083d9071e) (w 0x148c4a2807b036e 0x6c4456896f011a 0x25cc1d681b903d6 0x1dcc233876e92e7))))) (q (q (q (q (w 0x1dce3bc876d0eea 0x1dd638f86770e31 0x31bc04086db0f96 0x331429087738ee6) (w 0xeb4055829107d2 0x30403d819d12e6 0x251426981b706e6 0x25bc28e808d0a46)) (q (w 0x7ac0d888ad1a7e 0x31bc5ed43e98372 0x1fe24b9ce111c42 0xc8c37a85c31d1a) (w 0x18a4494897512e6 0x6dc1b980c101b2 0x2ac046800300f6 0x3ac4b78523128a))) (q (q (w 0x6c44568d3f09aa 0x16cc2c8856f0372 0x11fa1b9c1eb07d2 0x164412983730a8e) (w 0x135407583e90b66 0x7ac0d881b91a7e 0x259c055877286e7 0x14847588dd10a3a)) (q (w 0x3574046825713fa 0x241c2d8898f075a 0xdcc59f80e509aa 0x6e40ce8523011a) (w 0xdce0f781eb036e 0xfa60558c6f0745 0x1ec43f984af1471 0x164674685478156)))) (q (q (q (w 0x238a314cecf0fe5 0x22b64b787738182 0x238e5b5824d1d29 0x33242c88aeb0a8d) (w 0x210c2a38cbf0c52 0x164605589730e1e 0x31bc4b089570a8d 0x210e49484b70156)) (q (w 0x1dc419a80e111a9 0x1db43bb876f0ed2 0x210c3b5872d0ef2 0x4f425b80b90b22) (w 0x1b4c59f80eb1a7e 0x1ec04680030a62 0x22b447180ab092e 0x7ac0f7896f06e6))) (q (q (w 0x30447581b90362 0x1abc25040b992de 0x133414e8683109e 0x1f0423387c68b23) (w 0x119e38f87250b22 0x15662ac83570fd1 0x19342c8c4cd0f81 0x1c942ac86dd0d0a)) (q (w 0x24745d68ce28d07 0x1c6434187ff0fc6 0x216c1d6856f1ba2 0x2efa341c5b70b62) (w 0x22b405c86830b4e 0x6740f581ef011a 0xeb423340b98372 0x1a0c25b80b90b66)))))))) (q (q (q (q (q (q (q (w 0x7ac45681ef011a 0x182a05cc19d0372 0x1c8c387871500fe 0x14b4075813d1a5e) (w 0x125c00180b90da6 0x1ec45688e30182 0x7bc4b78373011a 0x23438c81b90362)) (q (w 0xcb45e18d3e8173 0x13ec29f8541096e 0x1b3406c80370d1a 0x61c30583230936) (w 0x31bc05581450182 0x119e39187150e1e 0x119c2d3c24d123d 0x6c40dc80b90a52))) (q (q (w 0x25bc03d837303d6 0x2e465180d88173 0x6dc0dc808d0182 0xe341ba40b992de) (w 0x6de1ec858a8363 0x32fa1b9c18f0509 0xdca233c629066a 0x3c43354373842e)) (q (w 0xa145ac858b822e 0x1a0e4a4870e8cd7 0x2662357c3b505b5 0x2f340cd46d39a02) (w 0x244b480af114e 0x317c14286cf0f2e 0x85c0f680830112 0x1e5a0cdc5d301f2)))) (q (q (q (w 0x22404185a70126 0x66c2e980f903da 0x1c4463785d300e2 0x1c5c29786d30e1e) (w 0x66e1d382c48127 0x3aa162c37301f1 0x85c07d810503b2 0x136a082c2c501f2)) (q (w 0x7442d882cf0a5a 0x85c0c888e50d82 0x41414280f91ae6 0xa12082c0f9042e) (w 0x3e410b852b129e 0x1a2461042c5803a 0x12bc37943738f3a 0x67403883730ff2))) (q (q (w 0x1c607c85271ae6 0x1cac2e184131889 0x1ea409f880a86e7 0x35542b7807106e6) (w 0x3a7c09085270b62 0x6741428ae70152 0x3e410b82c51ae6 0x24c08287170e1e)) (q (w 0x416090828480e3 0xb1610980e70cd5 0x13021b9c8450f91 0x229c1ec8373118a) (w 0x1c4162806f0152 0x1c439b821301ce 0x2b9c4828de08427 0x84e10982a4858b))))) (q (q (q (q (w 0x36941cb8c931ae5 0x84c39441b38366 0x1c603887230bb6 0x1c9a109c8a90e51) (w 0x1c21d3c7290bb2 0x178c38e40718a42 0x1c438b44c18e4e 0xa145e68a9a80e3)) (q (w 0x3e2335c217111a 0x2e46b946cf8e6e 0x1c42d386ce8da7 0x1b3c50180708d9f) (w 0x1b3e0ab874880e3 0x1943678d871429 0x27e2367c0070e92 0x224556800912f6))) (q (q (w 0xecc41f46cf8d9e 0x1bce1d9811c8dbb 0x8640f8c0b903e1 0x28ec38340ff81fe) (w 0xe4624083030722 0x39b2383c4cf11ad 0x16042b2472b830e 0x161e14785868e5b)) (q (w 0x230a185c5dd0615 0x177c3684749886e 0xf2e2f483ca8ed3 0x21e22f4c27510bd) (w 0x179c44f476b8bba 0x18fe0f6863e8edb 0x276a01cc5e30071 0x10943d2476f9232)))) (q (q (q (w 0x173613785cc8ee3 0x180a3bbc2e512fd 0x2ac3af460383da 0x1de60f688b08ebf) (w 0x3a82083c3e3020d 0x176c30b437386e6 0x185e2ee863c8bb7 0x244231ec5e10cc9)) (q (w 0x9bc13e4665800e 0x14ee2f5853a84df 0x71a103c345040d 0x179433741c781be) (w 0x9dc055827e868b 0x12d47588b6084ff 0x179626881010a56 0xe20cdc01f0335))) (q (q (w 0x178430840398b2a 0x9d613a861a8bc3 0x376a2efc5df0ef1 0x32421846118422) (w 0x10c62f3864e8193 0x28ea1e6c3cf0799 0x1654103461b88fa 0x71e2f581c6840f)) (q (w 0x5ea2f5c4d10925 0x1d5a07ec04f01fa 0x31443d417b814e 0xe2428e8a248c9f) (w 0x1de61818b230686 0x107e211841f0cb9 0xe9a211c6a10d49 0xe9a350c88d1122)))))) (q (q (q (q (q (w 0x3e439b86a104be 0x3e410b858a81f3 0x179c38e458b81ce 0x3ee07d870e8d43) (w 0x85c2688d550c39 0x96c075858b01f2 0x162e07c8217050a 0x162c45380e70589)) (q (w 0x169c07c821711de 0x1c32066c0cd01f2 0x33614d80cd04c2 0xa140ac82c501d5) (w 0x1c7a162c0f9042e 0x1c6403883ad0cee 0x4842d8855f0bca 0xa1408b89b11ae6))) (q (q (w 0xb1405483cf042e 0x1c4c0f680cd01f2 0x3e2038c0f90b4e 0x97c2c542c58b4e) (w 0x1c603882c5858a 0x169e294858b92be 0x744360892d0b61 0xb1410b8ebb0966)) (q (w 0x1b4c6b9858b0a5a 0x23940a644b381f2 0x6cc36980190b4e 0x3e42c5852d0966) (w 0x3e46b980630012 0x5340818926829b 0x40e2c5852d0926 0xb1408181d90235)))) (q (q (q (w 0x3e42968217192a 0x162c294858b029a 0x3a3446d8ad68207 0x5d44a7411b87f2) (w 0x2394341414d8006 0x85c142814d1bc2 0x40c03880cd01f2 0x1c4296858a80e3)) (q (w 0x1c433580f880e3 0x1fd449186b280e3 0x37e418f40cd8fde 0x4cc2ac891c81f3) (w 0x14142b4410390a2 0x3a3420c8738829b 0xe6406882ad076a 0x862c1802082eb))) (q (q (w 0x6ce398820d0f4d 0x3aa10bc2010739 0x6f42b640ff81fe 0x12bc43342c586da) (w 0x1bc3f087c30fe2 0x16602c835e8967 0x2f7a1afca2714f5 0x243c3f987f7104a)) (q (w 0x1566486877e8a0b 0x1e3c3db81fd101d 0x1fdc218880e8b17 0x57c53d45a78f9a) (w 0x1f0420c87ce8bcb 0x19ae14e80a28c3b 0x1a0e2068c3b0821 0x1f221a6c34d06e1))))) (q (q (q (q (w 0x8c02e46a59cf2 0x1ace5a68b528047 0x114e08e84530581 0x1eaa33cc6790e39) (w 0x1e8a360c7b7066a 0x29cc06a46d3866a 0xbc44b545858b0a 0x1e9632f836914a6)) (q (w 0x231a0a8c2fb02a1 0x109a3f4c0d900f2 0x1fd608e80d10662 0x8dc11a802d026d) (w 0x21e0d48086826f 0x1ffe1e7888100ed 0x88c5178023116d 0x112c223844f01ce))) (q (q (w 0x1c7c21687168047 0x32ac46748438e22 0x1ecc5dc87ba908b 0x329a42dc0ab0f6e) (w 0x1c7a42fc44b088e 0x1df423448678912 0x220616c831290f3 0x223614e848914d9)) (q (w 0x27a091c5810245 0x4c43e3409f859a 0x2ac3be8644913f 0x1df609885be8c8b) (w 0x1eba454c0710e21 0x1ce2456c73903f6 0x1f443d787eb0bde 0x23343fe45ef8156)))) (q (q (q (w 0x1f6440687e7100a 0x20360c385408fb3 0x1f943e8888d0fc5 0x4c25048b18fd6) (w 0x338c47f83fc8027 0x26b400048c386ae 0x233e05385be918f 0x198a46accf9063d)) (q (w 0x15345a848d7856e 0x2fcc6e585f291c7 0x9d2472c1f503f2 0x1392477c12f008a) (w 0x23b217cc2f90602 0x77c32443018d3e 0xc8c09f85ad0c96 0x39342d944e58262))) (q (q (w 0x179462582648d3f 0x12243cf45898b12 0x31fc3c648ff8f42 0x24361d983f8920b) (w 0xc72488c1310bd1 0x1ac46f949198cea 0xc7413a808109c6 0xc0218ec29d1142)) (q (w 0x7dc0f243018bca 0x213c251848f0d5a 0x7de1cf863b07ae 0x3962271ca330cf1) (w 0x36ec2df491d8972 0x26dc70344ab8956 0x225e2c0889711da 0x9b2476c5711261))))))) (q (q (q (q (w 0x64519491f8832 0x24b60388714924f 0x1fcc3f8892316c9 0x1c9c6f487289263) (w 0x40c1d049458e36 0x1c7c46687208207 0x1a1417049498e36 0x28540328da0929f)) (q (w 0x2ae455341b98372 0x19403082ea92af 0x178c2ee8e5a85d7 0xa7449045e38156) (w 0x110c29c85de92bf 0x320452945398dae 0x25ae53f89b292c3 0x25be13d85370b81))) (q (q (w 0x25ce2418da70901 0x31c24bac17d1221 0x229451184931cbe 0xf642c0844b1c2a) (w 0x278c694497f936e 0x15a24c3c3690816 0x24f24c4c98d13c6 0x12124ccc32d14c2)) (q (w 0x5342d9499f879e 0x2d3a0a6c3630b06 0x2ac452c4363832a 0x26a6689831a934b) (w 0x284a4d5c4191969 0xeaa4a3c369128e 0x865a482910042 0x30024d8ce930fdd)))) (q (q (w 0x315457e895b0096 0x9140f78764937b 0x256c02581410182 0x2bf462a89bd0b76) (w 0x214c18a41ef98da 0x5c60b88afc8ecb 0x7be0f7885380e2 0x1e2439d88470fed)) (q (w 0x1fc443c87c2908f 0x177420c844290f3 0x15ee371857a8bbb 0x139c1358b970a9e) (w 0x142c4c584fd1882 0x7b444a839f0c02 0xdc7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(9,7261360160768925175141195976376392),(10,1121515067424538796),(13,833264349032538255),(16,75264598429080214484648136),(17,9335065932722179743897),(25,76170997623370205348618379),(28,1035928528602734689),(29,74962256289190918019350625),(32,8117486213078185050250),(36,351290667546263558),(41,9150620989088540393569),(44,34457669766817254566592539),(45,916177787583101432530488442964),(46,65289816507438526236926088),(52,121510397894811),(54,576496490592469024),(55,138554573062273),(56,1581239),(57,995394484165582994),(59,69521536658088626178605256),(63,85772108046369),(64,28186771518),(67,37783396492986988307603485),(73,639039),(74,8265069192108703334433),(79,7969934802677914607764),(81,1540279456911474758),(82,8966171583096624423118),(84,136903694753961),(85,1572993),(86,38689869393186286123597850),(90,8855473083357954695207),(91,1094495670428213395),(92,136901748514995),(99,8634062628076712738963),(100,8929210537654111821963),(102,4908922549543589146268020377108518),(103,626472924403049029917168238768),(104,12987084341976047943712),(105,995414277253963912),(106,9187577560622870315190),(113,8782600290678451883182326737420302),(120,76473745663680668939722921),(124,76168082596386719910051872),(125,100616656707630),(126,792729753094529159),(127,9187320822455069933703),(129,40213893525859268897552254628077748274),(130,128106058154153),(131,9335142501614574313625),(133,55919534564749182701256838),(134,1035927981531652239),(140,36574175471412439178207279),(141,5111697105610750441275393653063712),(142,12987084341976316444704),(145,1139547611231617193),(149,32340684347767820887670790),(153,3416435),(154,2170443158975077753019965922172934),(155,777458383382388615679209488424),(156,102815948431406),(159,576519580135342127),(161,1058448728716075162),(163,102266259734699),(164,73148646149317538956542123),(166,9187573042178493685946),(168,55497418989722276008234279252146061382),(169,1414190210337841178),(173,1892398),(174,8043645193034236928064),(184,1491007),(185,100067437764751),(186,7140032168157253376597763792961568),(189,8264843959346414444571),(198,4132304886632685076520),(204,864792845160399020),(205,15436816583),(215,34456378341592113233592338),(216,1103514964244193426),(217,9150422813657874776121),(218,133606837543093),(219,1139547610023633080),(220,8966135553199758074039),(221,1094498968694874259),(226,599232499111769452597506064552),(227,4169401059854355226653),(228,8486484144393913065499),(230,120409074057386),(244,76170591763467142023053466),(246,516155),(247,1024063),(248,1121499123901980838),(251,21270102386403065147255373113778864166),(259,623994928667391393435467890744),(263,517289347883093680945415752479289379225640),(265,16913268865),(266,76171181942174013604610204),(267,38690090862199910749888537),(272,9187577554574280925337),(279,623996740321928747607938793624),(282,172627285393450),(283,172627285393434),(284,172627285327898),(285,4722848400468722704410),(286,73450877460084016599351430),(289,39881383643388025501506792008601681967),(295,1558296054712582170),(308,76169411027718040785748122),(309,562985691509047338),(310,4464548965584940433470),(311,11806492703664302841888),(312,12765664863547799822362),(313,36271648864101102483046444),(314,4722830383870988599310),(319,1441187619047604256),(324,220457719136328),(332,105563586494497),(333,16913399937),(335,1540279456911450119),(336,4722659250934043246624),(338,16980123816),(339,1925166),(340,1040450275608510671),(342,12987084341976316379168),(344,13892821131),(352,12987084341976316444752),(354,1094498968694907027),(355,1094502817254269082),(356,1135044011537080521),(360,7896044216647773003834),(365,188022394642502),(367,188022327492678),(368,188022394642514),(373,129207314800787),(374,8929210537655454359691),(377,599233709255209296722970951818),(380,1630361895557537869),(384,1139547611231650008),(385,139103322202320),(386,1090000316467355818),(387,7018293144695921571928420030791706),(388,130306826453197),(389,12987070831177165439005),(393,1504246261309063182),(394,1504246261309030414),(397,896344759624742151614636867626),(398,2596413379568870830008062401961998),(399,4722803382616941117472),(400,576494840922431538),(401,27717009470),(402,1013428677844287695),(413,133605830647955),(414,1116998272919207993),(418,544971293200941088),(420,8486466127797655748697),(421,12987016787981905813536),(422,72543814300125153034117266),(425,68010047175517434285293702),(428,27506272503543844001349638),(430,61147003124512628533347499552801423432),(431,9335174031209676570792),(432,1085491220087234717),(433,1121528811319828633),(435,856730678146176996341057290266),(437,8855419053355559501905),(441,114857251103395488465649742),(444,9298253511568553222300),(445,4722911452513108901913),(450,1053937981860438170),(456,9335156016261747146971),(459,1121529913448865973),(461,114856808354507320143347802),(462,4722911482202137542712),(463,28992077886),(464,27918336062),(465,28723642430),(467,16913465473),(478,1837521980254421017),(480,14429692046),(482,36271058496239748084465688),(485,1441214007527989280),(486,9335110970919221928151),(490,8302012232498823790625),(491,28455206974),(494,7708172398800220013494626989596701),(499,1117015867454570701),(500,28724166703),(501,1080992568866095151),(503,75264635336085756714582188),(504,1504253408134668358),(507,12618563858742213533766),(508,4722803380417380991008),(509,38689020838445948128845853),(510,12765561280206010277917),(513,8043618171438351753274),(516,601709891971112877298493800648),(519,990912328102002771),(527,1824008982483238941),(529,827014676889565655717609332750),(531,1837537373954220104),(532,1837521980522823709),(534,255041945181199821217651351566),(536,4169401058206027333664),(543,986399382491603098),(545,4722803382616404246560),(552,93696215596104448922214425),(553,7140002449738292699976076913999951),(554,4612194984016132833342),(556,38689869460746876463071270),(557,279807093454708262015361998880),(560,114857140314786375599358009),(561,871585959133831127644051791904),(562,1139534415615697111),(563,594278926599015239825683587153),(564,12765628834750780792858),(565,8633760840166997958711),(569,4722888963654916128830),(570,3579082729848245305369),(571,436884901674221593),(572,576496490391142432),(573,563016481593065534),(589,123155503390753),(595,9298167937122211668057),(597,4722632225487384272922),(598,8265105217604838694970),(599,9298240005718076661856),(600,601692661014597148005957615642),(601,5111761502069503500065462410526762),(608,16644833409),(610,544971292731113504),(611,33853797224871843798065196),(612,85770296336475),(613,59822521210098784730594229708680224808),(614,103371644061172647422779471),(620,5132066197314019215469570044534936),(622,74962293209714411527602344),(624,7708172342585058639872490431930394),(625,1008926725940297761),(626,2596457946618399190010501792137263),(640,123709488234653),(642,7626800101776549316084055187292256),(643,4464548965584470523936),(644,33853944816845430664527916),(645,233104854622267),(648,4612194984014522073136),(649,626472924403049032116258603184),(652,15906717917),(668,2596457948432968646164450791350304),(669,299615645240530842604924239904),(675,7464550728467797809687260811755567),(676,14631510227),(684,9150449853955188408377),(693,1032515441575166157706720682010),(699,38689205305889983759122461),(701,1010197762295324485513359376436),(703,921139219441970303187357696050),(706,1121529913650462901),(707,9335147007963584798933),(708,626472924476808984062875590812),(709,9150666030035837517881),(710,139104932790453),(711,38689869460746876731506730),(712,846820508149536170097108516951),(716,7708226811946787259666526789640240),(723,614090803299794646622169186336),(726,4722645732437975711782),(730,4722830383871055749134),(732,9335169527061703041229),(735,70372703944730),(740,11142887295272188502030),(742,11142342363015744405542),(744,106394622395765445926551584),(746,1139547610560602313),(747,7140022271288023457899419850735648),(749,4612208498113751253054),(750,4612122917624391122976),(751,563009333223759931),(752,4464621029226359275576),(753,1053913238821748833),(754,1139547611231649965),(756,11142297321521979711530),(757,1121524965713928361),(758,213856219643910),(759,931005870987166365753912754266),(760,96718234826095207838384153),(761,213308745809960),(762,129205167079563),(763,4206335084793312657414),(764,224853617901608),(765,3449143),(766,316946806196318507278103085088),(767,36271648864107700828045352),(768,3547451),(769,436884901942657053),(770,8117553800061904306330),(771,4464621008333423632416),(772,3514649),(773,62126769430560),(774,576523978181894170),(775,21270163250965454835942610632910028832),(776,76473745650164369345388712),(777,220455571390504),(778,106114617516185),(779,4612122915973915475997),(780,3187043),(781,9335142496116479287505),(782,9298140911124588765262),(783,1261583),(784,136902151102633),(787,12483674283),(788,8855446079355061403737),(789,3547439),(790,871585959134110364017168752672),(791,4722911475605067776056),(792,6125867125761287662362824324538382),(793,284754017687187866719888007194),(794,2548015),(795,12416393279),(796,12322934001327489499150),(797,3547447),(798,4464621029225822404656),(799,3947868971642804027406),(802,4908922545916147892858507464523802),(803,1711436585998639196),(804,11806479192865622130736),(806,103372086837123639960862807),(807,123709823869115),(810,3547457),(811,218258695880776),(812,3099395317538511470598),(813,3285347),(814,222656742391880),(815,1094495670428688586),(816,777501306706093033125370069039),(817,224306009833544),(818,1090000314990772363),(819,1139543211977154769),(820,542278793643060787966204633120),(821,12618036865563303231567),(822,27717009467),(823,576496490592534560),(824,1121528812863496361),(825,3481935),(826,3514703),(827,4722830402015615115326),(828,123158188490785),(829,3187027),(830,3383639),(831,15705383139),(832,896306371543924372040243961903),(833,8929210537655118545042),(834,3514711),(836,1414189110826254383),(837,13356005721448725102666),(838,1090000867967975594),(839,9298239979326644011164),(840,136902151110825),(841,3514715),(842,1121528813466951794),(843,4612122917624927993888),(847,75264635376617605148655798),(848,15033442417),(849,9335174031211086225629),(850,8855473096552094556231),(851,1013428677374484683),(852,76473487328188397346496713),(855,1540284404713701401),(856,3449191),(857,1121523864255864985),(858,139103322177693),(859,36271907132035531643879464),(861,75264487721597473333584079),(862,3416427),(863,1139547611231617217),(864,8855365002463449587776),(867,14020088512500852285469),(868,37480832969660159670714408),(869,316944992623171196288982704190),(871,16308986039),(872,11806492703664504242208),(873,8855274878243026100282),(874,9187564034978970435768),(875,562985691509030944),(876,91277847263391892178780174),(877,3449203),(878,113643491678320666228826199),(881,21270183530898875956055283809779064874),(882,1414180314733232157),(884,9150666047630171045977),(885,9150593984536695742522),(886,106390194929469433955590176),(887,106114617417881),(888,109412398870107956041179215),(889,106390195037559124419862560),(891,1711489362825191531),(892,28110587807869520008265734),(893,13651153631026661179442),(894,16644923521),(895,8634062630277010899082),(896,4722875446807511941168),(897,37783396483980339681173563),(898,1094498968359354550),(899,9335174025712856965339),(900,963870386017157263),(917,72544183090809514660061227),(918,1139547611231699154),(923,16644964481),(929,103371201321342812893675584),(930,75264635318065312367788238),(932,123709756645515),(943,74961887183172657987985472),(946,827017094815050381677673701390),(947,9150566911255912357917),(948,11806479192865622130720),(949,12987070831177367224352),(950,12987016787981637378080),(951,1053963273782313099),(952,37782879876059936313393181),(953,13893066891),(954,8486466114601301434430),(955,76473229078273864857125019),(956,76473450434699700440080590),(957,73450766923757856256327884),(958,576519580135317530),(962,8154397743114857177230),(972,279806791223248854758038175773),(978,8966176086696251818199),(988,8486466157489234174016),(997,7505090787060779112545627602010162),(1004,7505090788874315469965556129333298),(1005,12765664862997775466522),(1007,34759827421229969580310534),(1012,120406792093838),(1018,1010265462251925877840346210336),(1023,75264524637605818315497672),(1027,123709018439833),(1030,111225898279994890608189487),(1033,75264635367604908268863694),(1034,563012083009683515),(1036,105564794134577),(1037,828762946549137454),(1038,14832836817),(1039,9187564039927108395208),(1040,136905573990457),(1041,2941231),(1042,9150621011627119288416),(1043,9150621011629736509529),(1044,8855274888140710928435),(1045,9150666047626010296409),(1046,139104395993304),(1047,12618090917005437362255),(1048,3449209),(1049,139103322112200),(1050,96722330575259265030094880),(1051,15827788350986566361114),(1052,106115422912680),(1053,1008911880117485601),(1054,12765709902292852490266),(1055,13872496542763753201752),(1056,9150548933144977547322),(1057,569514684465991779837639254030),(1058,7626800098753644282063944331755574),(1059,41210611579739728238051669038187659302),(1060,5132048863433349210006662137102540),(1061,235851083300934),(1062,38689795484596856347287584),(1063,3481959),(1064,4722888963653842223154),(1065,1581119),(1066,14757935755252007075892),(1067,111610229284998),(1068,119311240405195),(1069,911198831170329078187952701488),(1070,123158188458017),(1071,9335174025712856998109),(1072,100949475365906288218857486),(1073,11806425149669892284448),(1074,8855419025868775497821),(1075,126451555590243),(1076,594277717488728187212018155660),(1077,11142315338119512449038),(1078,1085491220020142233),(1079,1094477525801844870),(1080,9298276039463032791218),(1081,4237642543515028428393852329292736487647207468),(1082,105559626096665),(1083,132506251927705),(1084,4746638506656493238599231621021722),(1085,123709823869082),(1086,106115288629401),(1087,123709018415257),(1088,12322906976431257542670),(1089,13892968602),(1090,11806492703664504176672),(1091,3514721),(1092,279803768724178326555694850080),(1093,9187577554574884929689),(1094,886401642377635721902182555727),(1095,4722848421910810181674),(1096,139101174333608),(1097,1085497266528452713),(1098,563013732679901246),(1099,76473745663670222505738424),(1100,1695790),(1101,1089987120515678387),(1102,3416379),(1103,8634004010904221769771),(1104,22482518078),(1105,37783101318056363772248104),(1106,1139544861915750605),(1107,9298028310144627409052),(1108,1581110),(1109,3099395317540793450536),(1110,8043645190834743615543),(1111,139103322177743),(1112,59487983428382150590640564383324520527),(1113,120410415972486),(1114,139103322103961),(1115,139103322218696),(1116,136905372475549),(1117,3481903),(1118,91282533294834617466273806),(1119,113809252540550),(1120,1396217593471623206),(1121,34760011924706101771591709),(1122,123709286916303),(1123,8966113033551817031834),(1124,14698111110),(1125,1837521980254511180),(1126,111829881547431942942285874),(1127,576510784042254365),(1128,83571004416057),(1129,3449175),(1130,65892213129662371925049376),(1131,1837517581872365639),(1132,9150593984536427307062),(1133,4612122911575868964893),(1134,3416445),(1135,9150593972441799458873),(1136,869293696008708268),(1137,9298280541962477576307),(1138,7870322661647908724924154431004710),(1139,213310893555784),(1140,1085473625149374617),(1141,11745312907),(1142,916113412467674390415538610231),(1143,38689426612764127604891659),(1144,842267148361449518),(1145,12550627462),(1146,623987673340987277690309951520),(1147,986402131471908998),(1148,1139547611231699122),(1149,1139543211977187537),(1150,3416411),(1151,8634112156672665083962),(1152,75264118786712700137881800),(1153,9335174030110500782264),(1154,8634112154473641828406),(1155,1121528812863414441),(1156,1139547611231748312),(1157,9298212941231439978587),(1158,38690090776630969282052128),(1159,136355549806721),(1160,91277847448039477437923375),(1161,139101174399144),(1162,136349642858551),(1163,1053958323832209555),(1164,1932087675817869326),(1165,8486484121853924925523),(1166,886401642377635721902182293551),(1167,37783396411922196894187582),(1168,13208413754460270542886),(1169,8634112177563386011744),(1170,3481969),(1171,14698127495),(1172,1135030266030686301),(1173,14698111129),(1174,1499200),(1175,96718788444595699803684911),(1176,7342856270845887814182767992504394),(1177,58491062312677642540214910700921241632),(1178,8486484158686758821927),(1179,139103322112157),(1180,5050894460773731803735195015110694),(1181,13892731023),(1182,131956429406289),(1183,37783101309056311812931632),(1184,14429536390),(1185,1761418),(1186,111834936590378910347878450),(1187,133605361377485),(1188,111834272426527463511351346),(1189,14429937839),(1190,542264285573855104046893350944),(1191,235851150450770),(1192,932356183070220359),(1193,8633918497494601515146),(1194,15436898479),(1195,4543789635498434097596882527453209),(1196,9150639008432972570679),(1197,1499274),(1198,111225787599529898595065903),(1199,108203325476538537428508710),(1200,76171477315281166639186055),(1201,132506252443801),(1202,9150639005139001606187),(1203,120960977617083),(1204,139104932864207),(1205,8670983144970735247570),(1206,13208332681418425950255),(1207,63144820487807105766540395606845145144),(1208,109411771653779054783848495),(1209,123709823770777),(1210,91280430010248384808935471),(1211,139104060407925),(1212,11745247375),(1213,11476877451),(1214,15906685155),(1215,626472924476804479365414568129),(1216,12550791307),(1217,1117027414004408500),(1218,34154552728568326877610009),(1219,9150679559528901173402),(1220,74962366929137810527404178),(1221,3481963),(1222,102266796662930),(1223,1103514963975757970),(1224,10268786822),(1225,1253514),(1226,76171514204273410609627340),(1227,12215238719),(1228,9187559533578634772561),(1229,38689574245281106435366974),(1230,123709756735695),(1231,136904298914000),(1232,131945757810735),(1233,131953072807985),(1234,8486475169637500330190),(1235,9298276039463032750258),(1236,7342856270845887706032054364495914),(1237,14020088508102268952667),(1238,1094495120404332698),(1239,13577366650333239574576),(1240,8486511163792654278743),(1241,123709622509772),(1242,15101264077),(1243,136904298930380),(1244,1013431426354913487),(1245,2170472869535577772188658445910034),(1247,123709890977992),(1248,113643749955257344492765209),(1250,8634112159971199967296),(1251,9187577558973267247304),(1254,9335147004664445804751),(1255,9335151511563212128460),(1257,1499160),(1258,12953518129),(1259,1117016417008984216),(1262,131954348826798),(1263,1859759),(1264,17833685210871661313736710),(1265,16645005533),(1268,123709555384531),(1270,623996740321928747608207229080),(1271,132506252378321),(1272,1974350),(1273,1204366),(1275,123709823811787),(1279,15101296841),(1280,139104060383445),(1282,963870386017124486),(1286,133605831188693),(1288,1135043461982658740),(1289,120410617782426),(1292,1080970025790406703),(1294,4169401060405654708286),(1295,4612122917624525439038),(1296,1121530461929537689),(1297,139104597278893),(1298,8634067138824709456076),(1300,11806479192865823457312),(1301,38689205292383034577305632),(1302,27506272503542194532073478),(1303,123709622419609),(1304,13577312604388663763017),(1305,14698127502),(1310,12987052816778052313120),(1314,132504104632497),(1315,1499222),(1322,124526480408516941180502096),(1323,12953452601),(1324,8486475169637500305608),(1326,111225344855148633803726895),(1330,8486331036855090659496),(1332,75264487744112722557165768),(1337,1121529913046130869),(1338,9335174031210683580598),(1341,1139547611231781084),(1343,1058469622188753101),(1346,132504036917312),(1347,38689205310397983312445510),(1349,9298276039463033012434),(1351,1058466323049701515),(1352,131955691233486),(1353,1139544312226996437),(1356,1139544312227045589),(1358,15101239504),(1359,1139544861982859464),(1360,133605831123122),(1361,100949475365906288218857546),(1362,12013617286),(1369,26297235985448724523532298),(1370,120956816359563),(1373,9003105606939157643476),(1375,8117522241875204046988),(1376,1053937981860438159),(1380,981886983818403975),(1381,264944558653512676857186967592),(1386,9187573047126564462797),(1388,136902151184556),(1390,12952477745),(1392,13893034127),(1393,1666466560019808338),(1394,7600743172038122463310),(1395,1080970025790455976),(1397,111225787599529900205940815),(1398,76473745650166570851860680),(1399,9335174027361318961352),(1405,118761684885575),(1406,1523775),(1408,13355929156955920621615),(1409,106114684625049),(1412,14161100934),(1413,1630361895557636173),(1418,129207382007947),(1421,8929066404872709161106),(1423,8929215044004330766538),(1424,8929282601297611768013),(1425,132506252443860),(1431,13577366650333038387277),(1432,132506252443863),(1433,1089990971021205705),(1434,1666466566462398514),(1438,14429601930),(1439,16980074664),(1441,1139544862318362829),(1442,136901546647641),(1443,136905572950073),(1444,136903762043084),(1445,12987070831177098764368),(1446,136903761952921),(1447,136902151110809),(1449,1121523865061171353),(1451,1139547610493149365),(1455,1612416766616059942),(1459,1062978719843696715),(1460,842273747645841542),(1463,316947410474810426097557692478),(1464,9335174031209408135340),(1465,9335174031209609765079),(1466,12953387165),(1467,995415378779332754),(1469,76473745663681217957617864),(1472,9335174029561080512725),(1475,9187564044322335940742),(1476,921139219441970303187357958226),(1477,1540284404713799705),(1479,1121530463204868153),(1480,1121523865060548665),(1481,534854176828936418478844510361),(1483,1842034374364004401),(1484,13208413748962376736809),(1485,777460801234050365134383431720),(1486,121510599155912),(1488,1121529913046376658),(1489,1121529913046393045),(1490,13624262795),(1491,1094477525197996179),(1492,205064556347464),(1493,13355924648406880313355),(1496,1121523315305160857),(1498,9335151511563212128465),(1499,316947410622438421332469669935),(1501,8929066404873044705419),(1502,1139547609419415733),(1504,9335174031760506552529),(1505,139104932864208),(1508,1121520016837714127),(1511,12953542824),(1512,1135041812513890484),(1514,37783396502006285545832488),(1515,12550856859),(1518,136902151200953),(1520,117659959230603),(1521,1116992773347090489),(1522,1116992769656299574),(1527,96718677800160054565314592),(1528,940931148534558564588705980448),(1529,1747432393037717551),(1530,123709890822301),(1531,1819489987075645487),(1532,120410617757883),(1533,102816485294234),(1534,981904030141407378),(1536,12550643854),(1537,1121529913046163637),(1538,67707852753721205614714937),(1543,842273747042099354),(1545,8966135548799832473746),(1546,14020102025498824892461),(1547,1094498968963571890),(1548,1094498968963571893),(1549,73450582456316567458594962),(1553,9150666050929376960608),(1555,73147133372170714242826386),(1556,1135039063399309484),(1557,14698004619),(1560,11437499272096421175334),(1561,11142617080943813640206),(1563,139102919409821),(1566,8486511180284925698087),(1567,10268852362),(1568,1414162722278776874),(1569,123709555335325),(1570,1121520017039106255),(1574,12322888959833724805134),(1577,120960977551547),(1580,1135026963334570077),(1582,9150287705671201398812),(1583,1008891537675518010),(1584,9150566928848098377817),(1585,9150639029324163661929),(1586,12885418039),(1587,8265123232005697019962),(1589,12322906976431257542726),(1590,12886327359),(1592,1121530463204679852),(1595,138554706436213),(1596,1974499),(1601,8486321976872633163830),(1602,128657558978707),(1604,1135028616763613340),(1605,1135030815786868892),(1608,15101198425),(1613,38689574240771459292577806),(1616,1085491220020134100),(1620,9150422813659485626426),(1622,12282118282),(1623,131954280636463),(1625,1117015867252736089),(1626,1711436585461702748),(1628,1121520016770400409),(1629,136904298659993),(1630,14698274955),(1631,7896134288640320413774),(1635,8597218685024632193230),(1636,8634085150470546735193),(1639,132506252288153),(1640,1139516818798157857),(1641,9298167934925336166493),(1642,297137346941367964621597106216),(1643,8855364996965891448886),(1644,123709756252314),(1645,1013430877001801935),(1646,123709488234700),(1647,1013431426891849943),(1648,1008925627905581208),(1649,1540294300586934359),(1650,1117027411990945979),(1651,12765583798204147130397),(1652,120406858768467),(1653,13208386729564038815782),(1654,1974318),(1655,108202698242195238399959087),(1658,9298194954321929101383),(1660,119857237205085),(1661,9298276032309361516649),(1662,10537255051),(1665,136904768422069),(1666,103371422700298190545748056),(1669,1099002567986659442),(1673,13355924648408021327914),(1676,1013431426757615773),(1683,7626800101776549144912080545464376),(1684,1099011914909573335),(1689,12618117945200271351833),(1690,136903225057464),(1695,9298280542513306992820),(1696,9298280542513239957673),(1697,1013428676367556761),(1699,1396179110363332663),(1701,9003105611335123452051),(1702,8486430115490425069607),(1703,102261762416683),(1704,126447528566823),(1705,126456051392551),(1706,1139547611231748280),(1707,128646820257835),(1708,8265123242997524987979),(1709,136905372475561),(1710,139104932995265),(1711,8633913996085943459883),(1713,85772108308513),(1716,9150620988537844391975),(1717,1094495120404390089),(1719,126455514587175),(1720,11437260581316103290899),(1722,1121523315305357481),(1725,8634112112688173015079),(1727,792357796103220073476047437872),(1730,9150688561780017922200),(1732,1824026575072108616),(1734,297140974715081595626671513649),(1735,6863017558368784269427),(1736,37783396502000237560561704),(1739,1914089222441812010),(1744,8966135553199758000274),(1745,37782510950181812616658984),(1746,1121529912375124149),(1748,7896026214897338695823),(1750,9335174019114847150233),(1751,9335169527060629250201),(1753,136905372737756),(1756,195610243976937196917075599370),(1759,1121528813467566281),(1760,136904298856652),(1761,136904298856605),(1762,113261375774858),(1763,61479310120983581885907971940762877992),(1764,9335174031210683621558),(1766,950361788171845811),(1768,1089998668676251814),(1769,309514329703889416103032922159),(1771,500916249596007452945182734355896176640080),(1774,1010270902270517682980094640178),(1781,9298276025712023183453),(1783,138553095626845),(1784,29319735037954830299922472),(1785,108202661326189092844003375),(1786,9187573052623585460403),(1790,131955220553809),(1795,75264635291046463315312792),(1796,83567246254135),(1797,100065759207481),(1798,74962256266689967145156760),(1799,83569393999959),(1802,76473745663672971553325268),(1804,136343804387383),(1805,100615851303058),(1807,136351656190009),(1817,9187564034979037544632),(1818,297140974715045566830726447156),(1822,1121529912375025817),(1823,113643491624268673533354039),(1824,13208332681419566997542),(1825,8855491110951476633678),(1827,111829881506892948957519927),(1829,1139547610493157490),(1831,1824007880823758854),(1836,108203104088588605979025455),(1838,886401642303803698614343491631),(1840,128655343083563),(1845,106114684526745),(1854,9150422813660022513722),(1856,16980123706),(1859,9298275991627162722397),(1860,9298086840441269624910),(1861,9298239962829606887517),(1871,1089973376754573478),(1876,136345952133145),(1878,9298212957725321977899),(1892,76171476923427309207920729),(1894,130873009199320292917641263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ee0f68b970af5 0x1b8c2a78e350a7d 0x249462084e704d6 0xe7c300850b1316) (w 0xbfc0f68895070e 0x2b2a2a7c4fd0bbe 0x7e417f854f057a 0x249432485110a7e)) (q (w 0xe1c1cf86550a16 0x13f42ef81ed112a 0x142e1f18d42857b 0xe7c31584ab02d9) (w 0x7cc25581e48a9f 0x153c0be86e3850a 0x1b8a2a7c39f0c76 0x23a2371c39f0c76))) (q (q (w 0x26fc4b148e984b2 0x36fc4df49bd999e 0xa824e1cdb3086e 0xb6a104c1830412) (w 0x1ada4e4c29d0766 0x1ade08a82bf0b3a 0x7924e5c0af11d5 0xcd446d49d18402)) (q (w 0x276e1dc82da93b3 0x2e5c44a81cb0cdd 0xd16106834493cb 0x1d3a4f3c4390819) (w 0x1bdc20649eb814e 0x156a37bc68b05a6 0x17b432b81a506aa 0x143436486c30d8a)))) (q (q (q (w 0x440aa81130a6e 0x5bc2d682b90056 0x213c1cf862b19d6 0xbf41d0813307ae) (w 0x2252015c489111e 0xe2c2b441a58ae2 0x22846354355872a 0xc0442f8908872b)) (q (w 0x195e6b589be8a1b 0x1ccc055833d0cdd 0x118623087688d87 0x2362c4890de1) (w 0x1aa41a346578cae 0x2142186c30d132a 0x6a423d860d07ea 0x29d439243f58ae2))) (q (q (w 0x217e60b87248d53 0x1e22350c6a10e45 0x1cf2450c78f0bce 0x26566b480f50402) (w 0x1fbc3f984b9108d 0x211e48787f7187a 0xd5c39c83b90fd5 0x4724fac2db05be)) (q (w 0x179c2f149f999f2 0x11244f78dc28bc7 0x20b42328b308893 0x14843bc882c88cb) (w 0x2f846e247798872 0x2424fdc07101b2 0x1c44fd8ac900c2 0x2ac1268e6093fb))))) (q (q (q (q (w 0x281e0008b309407 0x2aa504c2470155 0x28241d382251072 0xa6a41cca030156) (w 0xa145018a09148a 0x1da41cc0ab1072 0x6840954a038a3e 0x20e46a7412b8356)) (q (w 0x357410948398e42 0x178e2f187f09413 0x208e2f488231cb1 0x17663c985d90f21) (w 0xaaa505cd5d0981 0x1cb200bc125002e 0x283e39b8d550bd6 0x97c07586910e6d))) (q (q (w 0x28560e780ab0536 0x7040358a0f01d5 0x73c038824d131a 0x28540ac80ab0506) (w 0x356c5e742838536 0x1c434a854d0382 0x283e14181cf0156 0x92450ac0631319)) (q (w 0x73c055807101d6 0x28341478040942f 0x19c035805f1516 0x1c44c68267000e) (w 0x147c24980e5039e 0x1c42ec405f8156 0x261c50345d98156 0x36400c80910a42)))) (q (q (q (w 0x17c11f81bd1606 0x285c28f849300e2 0x17e50782830156 0x1c402f80630385) (w 0x2ac52281cf0156 0x102a02fc283039e 0x93450a42838872 0x17e055807100be)) (q (w 0x17c0558a0b0425 0x16041f7872c930f 0x97c4c681c100d6 0x1c4487806f049a) (w 0x17c4c381cf0156 0x17a456e8c3080bf 0x190c32088bb0bf6 0x3d405581a9046a))) (q (q (w 0x1bc438872480df 0x124c02f88390bb2 0x14843c141c18932 0x1d2c3c387710bb3) (w 0x1bc3c98b751386 0x70434a82250e42 0x2ac109883900e2 0x1be05582850e26)) (q (w 0x2ac0378bdd0509 0x147c38f406f874e 0x147c6a9406f80de 0x17620e0c0ab00e2) (w 0x270c275878705b2 0x2ac038878d120a 0x87c68145d98d2a 0x208c25b80eb0156)))))) (q (q (q (q (q (w 0x1764390871f0d2a 0x7040b486230d7a 0x6540cb85d30a3e 0x2ac037821302fa) (w 0x1c92037c3a71072 0x282c03741c18ada 0xa9403742138156 0x135c2a543a78156)) (q (w 0x111c28c88b713de 0x1bc1d381970426 0x2cc44fe44d78156 0x58405581971606) (w 0xe9c10989f1062e 0x135c0558261049a 0x1bc109877900de 0x84e0388d5280df))) (q (q (w 0xe9e3d185e70f39 0xa6a26bc06f0e6d 0x278411a451980de 0x121c2a981c08adb) (w 0x19fc6aa4553869e 0x179e39285d991f2 0x134449e87650e2d 0x3d4339871f0a56)) (q (w 0x8d431f864301da 0x8942ec87250352 0x178c45083a701d6 0x1bc02f883900e2) (w 0x146412d825f049a 0x5c6e843a78156 0x5bc0b580ed02fa 0xe443c340178ba6)))) (q (q (q (w 0x1d2c0558071014e 0x1c411c82350352 0x1c4c268c7250156 0x172c00b8623113a) (w 0x17642d883cf07be 0x17c41c82251aea 0x2ac28c8261049a 0x97c07583a70a56)) (q (w 0x5e055851904b6 0x1c42e98d5302dd 0x39622e9c8390156 0x23fc3cf84e70a6a) (w 0x13443d187a10efe 0x189444e86bd0d62 0x16c42e585d30c46 0x23e439280eb044a))) (q (q (w 0x20e403880170926 0x984126806f00be 0x2ac28c825b04be 0x8940824017874e) (w 0x146412d825f01d6 0x1bc39b80170156 0x172c1c880ca802f 0x2ac13085d9049a)) (q (w 0x27cc06c8be10536 0x2a42d883e3079e 0x1bc02f80710242 0x2ac11280170086) (w 0x2ac112828509ae 0x224414d401789ae 0x5e00b806f0156 0x1bc14d825f0155))))) (q (q (q (q (w 0x5e03786a1002e 0x1c9447c858107dd 0xf7c24884da80bf 0x39c1cb8da50b0a) (w 0x11f45b8406f8156 0x13b412f85cf1786 0x1c453a858100de 0x51c182406f8156)) (q (w 0x1bc0b089b7049a 0xa6c5e180ab002e 0x2ac0b089dd002a 0x1474055829b04be) (w 0x1bf400b4015802e 0xd3c4a74015802a 0x1be0cb8b02802f 0x5450480150d41))) (q (q (w 0x453d41058156 0x5408284c0828f 0x41610f8bbc802b 0x97c00a88e10e1d) (w 0x2aa10fc0ab04b6 0x87c3484225854a 0x1cda055c0ab044a 0x5438780ab0a46)) (q (w 0x5438785230536 0x202464d87ea802b 0x2e9c39240ab802a 0x150c13c862e843f) (w 0xc8c36684c30666 0x228c2cc4225802a 0x5413d82050416 0x1c3a105c663172e)))) (q (q (q (w 0x126c39941438286 0x1e5c49f87a28537 0x24ba199c7a90f42 0x5438043a7802a) (w 0x11f6631880487df 0x4440d481f5026d 0xc8600a8320826f 0x1fa2248cb5f0b6d)) (q (w 0xda439244c180ea 0x13462b3872486d3 0x1c9226bc5650e49 0x21bc39244db8ad2) (w 0x125e2a6849689db 0x1c9228cc55f0e49 0x157439245358ac6 0xa0600a82808abb))) (q (q (w 0x70a13dc01504f5 0x15341ba41c38a9a 0x34600a80d086eb 0x1c9208ec0150239) (w 0x542d1455f8b02 0x159600a85a48ac7 0x16822b3c0150b3d 0xd943924569802a)) (q (w 0xdde2a6837686cb 0x1c921b7c36f0e49 0x1584392436d86da 0x150600a85408ac3) (w 0x171229ec0150a79 0x5429f4581802a 0x161600a85c68a7f 0xab22cfc0150b81))))))) (q (q (q (q (q (q (w 0x5416042ad802a 0x168600a85c28583 0x1c922c1c5830e49 0x5413e41bd837a) (w 0x150e00a854284fb 0x1c922d1c0151109 0x15344c745a5935a 0x12562a684948b83)) (q (w 0x28aa2e1c54d1305 0x5418f45c5802a 0x171e5458724863f 0xdea2e9ca7b0e49) (w 0x54543437b802a 0x178e54c87248bb3 0x1c922c3c5870e49 0x54191462395aa))) (q (q (w 0xe7600a839c8647 0x2021cfc015073d 0x541d04081802a 0xe8e00a83a28743) (w 0x266a1ebc01507ad 0x28343924625802a 0x190655087248c7f 0xf72321ca930e49)) (q (w 0x2e8c39243dd802a 0x19ce5b987248cc7 0xb2233fc54d163d 0x153459942c98a9a) (w 0x1a865bd87248d2b 0x2c8237ecabb0e49 0x545b747018a9a 0x19b600a866c8e6f)))) (q (q (q (w 0x1c9205bc0b70e49 0x306439247659836 0x35606a87248ee3 0x1c921fcc01507f1) (w 0x153461348239806 0x21be2a68bba9073 0x11621fdc01507f5 0x542394459802a)) (q (w 0x21c647c872488e7 0x1c92442c54d18ed 0x5423c48a1934e 0x228e694872488f3) (w 0x2702221c0150885 0x15346a048f9802a 0x24be6098724921f 0x12c600a84b10e49))) (q (q (w 0x1c92163c2c70e49 0x15345e849839a96 0x1a362a6868c930f 0x4fa270c01509c1) (w 0x54036413f802a 0x263e539872480db 0x1c924cdcda10e49 0x542bb49a79b92)) (q (w 0x163e00a858e8aef 0x16d22d6c0150b59 0x542df45b5802a 0x118e00a84628b7f) (w 0x17424d6c015176d 0x542eb45d1802a 0x270600a8d268baf 0x183a306c0150c19))))) (q (q (q (q (w 0x1534103460f802a 0x83e00a820e840f 0x3a7a0e2c54d0389 0x102439249f18a9a) (w 0xde61bc87248813 0x1c92316c0150c59 0x5431744d989b2 0x3262a680c88c5f)) (q (w 0xea326c54d0c99 0x6ec392403b802a 0x19a600a86688377 0x14a30dc54d0c35) (w 0x15341764053802a 0xcee19d872485db 0x9d2000c0010e49 0x1c143924275802a))) (q (q (w 0x29605287248e0b 0x1c9232fc65f0e49 0x37d4392477b8ef6 0x8f611e872493fb) (w 0x16e2078c0f10e49 0x5437645b98a9a 0x2b600a80ac8ddb 0xbca0a4c54d0291)) (q (w 0x153442442f38a9a 0xa8600a82a09093 0x18c2071c01501c5 0x38543924631802a) (w 0x1cb63968724940f 0x1c92484c9090e49 0x369439246a38d46 0x1b4600a86d09413)))) (q (q (q (w 0x19da499c0151265 0xe5c3924677802a 0x223e00a888e872f 0x19920dac1b50e49) (w 0x5436546658a9a 0x1bce00a86f28d97 0x1dd24a6c0151299 0x540ba4775802a)) (q (w 0x1b3e367872482eb 0x1f2a505c54d1a7d 0x5408d47cb8a9a 0x1c9400a856a8237) (w 0xc162a683048ad7 0xe42506c54d1635 0x153406643918a9a 0x153408340cd802a))) (q (q (w 0x3e600a80f8820f 0x9ba428c01510a1 0x15340d8426f802a 0x283e00a8c148363) (w 0x1a0a50acba10e49 0x15343ec46838a9a 0x17962f287248fb3 0x235250bc54d1b5d)) (q (w 0x153432248d5802a 0x114e00a84528c8b 0x1c9250dcb710e49 0x231c39247a58f4a) (w 0xd7e1af8724918f 0x19ba467c015119d 0x542fe466f802a 0x8ee00a823a8bfb)))))) (q (q (q (q (q (w 0x1c9210bc015042d 0x543fa41238246 0xb1616287248feb 0x822477c01511dd) (w 0x225c3924209802a 0x1b8e00a86e2912f 0x12aa3bec0150ef9 0x262439244ab802a)) (q (w 0x21e600a88789313 0x14e2426c0151099 0x843924539802a 0xc7600a831c8043) (w 0x40a15ec0150579 0x25ba081c54d002a 0xc04392496f802a 0x5360a687248603))) (q (q (w 0x153a406c0151019 0x153444d454f802a 0x1a7e34f87249137 0x1c924b0c9610e49) (w 0x5427249cd939a 0x16262c4872489cb 0x1c922bdc0150af5 0x6e43924947928e)) (q (w 0x25fe4bf87248373 0x27920fbc01503ed 0x5448649e5802a 0xae00a802a921b) (w 0xe521aac3550e49 0x542cc4395802a 0x143628687248b33 0x1c92230c01508c1)))) (q (q (q (w 0x153418646578cae 0x153635f8724861b 0x27e21fac01507e9 0x51c3924015802a) (w 0x1afe71e8724828f 0x1c52392c8191865 0x17ec04049f99c3e 0x28ae0f787f8944f)) (q (w 0x344a3b3c7670fed 0x5742344a358912 0x28e66ac8930946f 0xe8a51dc3230de9) (w 0x7be0f78425106e 0x19ba41bc3690dfd 0x138411c4a3f83f6 0xa8211cc0a7084a))) (q (q (w 0x12246cb44e197c6 0xecc3f54a4187ae 0x11643cf4a438fc2 0x68c3444a458f42) (w 0x33aa524c39f0c02 0x2e5c6ee4a4b8972 0x18460738610949b 0x1e843cf8e590efd)) (q (w 0x294672c8780949f 0x294e3ce8c67063d 0x29463d98a510f69 0x1e8c3ce84310f2d) (w 0x297e0d4832094b7 0x298626d856f0739 0x35c3c2852b0335 0xf9e22583e681af))))) (q (q (q (q (w 0x19fa3c2c0a70159 0x1c3a531c4070712 0xc4455f404f809e 0x2f840204a678522) (w 0x299c14783c70726 0x2cc21d89ff0906 0x299e46980808083 0x1e40124a6b99c6)) (q (w 0x89c24280d3059a 0x136a012c50b07c6 0x74c116406780ce 0x8b61f186be83a7) (w 0x135a285c19d09b5 0x2cc66c4a6d869e 0x29c666d848094df 0x2fd4226833f19b9))) (q (q (w 0x2f24621433f94e2 0x224c252444d9b86 0x20413686b1065a 0x3d46328413053a) (w 0x224e28a85230e1e 0x2561d98095063d 0x1d643d980df063d 0x1c741d980951126)) (q (w 0x147c393825f18ca 0x104c38c81590a42 0x228a04ac439088a 0x25663c809513c6) (w 0x224e497833b0815 0xe740fe87b90145 0x319404088d30e32 0x67c0c18db88147)))) (q (q (q (w 0x9ec36c8d7111de 0x1f0c61e87ef027e 0x12b43d888df0fe2 0x77438c80a30766) (w 0xe7c31d862b0caa 0xeb46504a7198ca 0x53c39380a314e2 0xd3c1b485230e1e)) (q (w 0x148428e8c791126 0x288c2b7825f0c86 0x145404a81dd04aa 0x2f042a540958a3e) (w 0x11040ac8aef09a6 0x145404a85e50abe 0x28e050860c812b 0x190e0d4813f0e41))) (q (q (w 0x29c638788938e26 0x95428e8a738a46 0x19e204ac09514eb 0x20b453bc25f04c6) (w 0xb3c0ac854a94f3 0x20741c783e70522 0x29e42e18a230a2a 0xb3c242438f81d2)) (q (w 0xa42167c4dd0a96 0x27bc16743e78896 0x19e428a80e50bc6 0xe3c131825f02b2) (w 0x3942328a7681cb 0x98c6ae867881cb 0x23ec5e142cf81ca 0x39607282cf1b66)))))))) (q (q (q (q (q (q (q (w 0x2142167c4430e39 0x2444400438f86ae 0x12b452944dd8f4e 0x7744fc44ad8f4e) (w 0x24343b387608a2b 0x132c2bf45c38886 0x184c2fc86df0d72 0x1e52265c1f503f2)) (q (w 0x156612a85590cde 0x20d2309c1c90c19 0x27ac3d746b991be 0x5ee0bd87e091f7) (w 0x27ae3b080a70fd5 0x31e418f83ad0d3d 0x1794209855f0d3f 0x29de0fe866e9447))) (q (q (w 0x23ec0bd8a2313d6 0x98c072809503ba 0x8c453a825f18ca 0x2a144ac866e812b) (w 0x148c387851d0efa 0x25412f8c6501ca 0x1fc43be870e82f7 0x8c428e85230d3e)) (q (w 0x5ec2f284130abe 0x319407281dd012a 0x156204aca7504be 0x97c63280e503ba) (w 0x288c3ce417b812a 0x77404a817b04aa 0x29d412f8c6501ca 0x5ee35185e4812b)))) (q (q (q (w 0x97c6328a770e29 0x1454337455981ca 0x2540bd85590f76 0x39412f8c6514ea) (w 0x3962938000812b 0x1ec20bdc3b30bc1 0x126c227829b10ea 0xa6428ac44f04c2)) (q (w 0x18cc04b88c28ab3 0x1c641268713014e 0x33722f2c0710e22 0x22dc2f286338d2a) (w 0x1c6c22585590826 0x112c31945e58872 0x29aa319c8b70872 0x7b40d48321012e))) (q (q (w 0x18cc38c824d0e9a 0x156403887110bca 0x1c2c28a84390e36 0x17966b1871c812f) (w 0x30fa04bc515012e 0x1d434180d9006e 0x1e143f045159256 0x9343ce81ed0a2a)) (q (w 0x1d5c04b84130e32 0x1c4a0f6c09700fa 0xe8a28ac0a10c1a 0x13449e82c1110e) (w 0x145406c80750012 0x65c4cb80d3075a 0x3ac03c8615023e 0xa1412f824d04b6))))) (q (q (q (q (w 0x1c438880970826 0x244a069c67903da 0x19e40698223043a 0x8c04b40d3812e) (w 0x34c12d825f01d6 0x17d41c28a0c8047 0x1ec0e180c110de 0x99404b8075187e)) (q (w 0x39c0e9411f8046 0x74c0eb835283a7 0x76c1a941d381ce 0x74a0eac0e703aa) (w 0xf9c1f0807900f6 0x34c08f84470046 0x1e40ea8221012e 0xf9c1f0887f0596))) (q (q (w 0x25c069811f088e 0x1e541d387a2823f 0xe7c19086550352 0x12c09d810a83a7) (w 0x1c440ac81d30e1e 0x95403c899100f6 0xb3402e81f30c6e 0xf9c1f0887f199e)) (q (w 0x25c011811f01d2 0x1d62011c0d3088e 0x1763f787b301be 0x34e3b2806310bd) (w 0x12ca08fc56f0a15 0x1854489413b9456 0x104c2e8415984b6 0xa1412d88e083a7)))) (q (q (q (w 0x75e060886e83ab 0x1c720edccbf0f85 0xd5c5c541ed9c1e 0x8866f587f6843b) (w 0xe8a132c1fd04f9 0x195413d42cd9096 0x7644534353873e 0x9c6212827083b3)) (q (w 0x29021c2ca3b1969 0xecc29d43e789fa 0x13f422d444783fa 0x19449d445b8832) (w 0x1b3c17683768967 0x142e53382e085db 0xd3c18b80930599 0x14561d487190526))) (q (q (w 0x205a29dc9a304fd 0xecc61e44a7894e 0x2a457346339ad2 0x1c746f782ac8c6f) (w 0x236431981e68d3f 0x674342863b05c2 0x124c32083a3073e 0x14ac29389c70e1e)) (q (w 0x1c6418b80930a5e 0x37bc2214633851a 0x1a8e1008d688c83 0xbd23b2c55f138d) (w 0x1212353c32b0d4e 0x27a2425c9731372 0x2ff243ac8c50712 0x21fc2428483137e)))))) (q (q (q (q (q (w 0x1212461c0650122 0x1a9a46cc875074a 0xffe195847f07fe 0x7c1ff83ad0a15) (w 0x1c64461800300a2 0xd3c18b809311b2 0xcaa028c52710ea 0x14ac0cd88f715c2)) (q (w 0x224032848517fa 0x14643a8051011a 0x1440328c2b0699 0x66e4ad804d011a) (w 0x15241b8828d14d1 0x14ac01d8c2b00ca 0xd36046804d0112 0x127c19582d3111d))) (q (q (w 0x1fbc16685ad0526 0x1e740c381310a56 0xd343d887f30fe2 0xd3c293804d05da) (w 0x234038805100ca 0x24c297870f148e 0x14844ad819b062e 0xbb60458b088337)) (q (w 0xdc21a6c8830e1d 0xb82171c28f05c6 0xe8c34283ff83da 0xd3c18b80930e32) (w 0x23da285c051093f 0x1345d246a780ca 0xbb628582ed10eb 0xbbe17682ef1325)))) (q (q (q (w 0x1f4171887505e9 0xb8e177806505da 0xbb617680790d4e 0xea4195832d059d) (w 0xbb402883170126 0x254416742ef8826 0x1c6418b8093059a 0x104c028834f05de)) (q (w 0x19449d82ed081a 0xbd60d486fa85df 0xbbe17780c31611 0xbbc0458079093d) (w 0x33f449442ef80a2 0x13418b80930886 0x27544608788893f 0x12bc40685410f62))) (q (q (w 0x1b3424f8c3d0fe6 0x1c3c04083230bf6 0x18f224fc3170126 0x179c3fb88df13aa) (w 0x7940f381f3033a 0x1e243f78c3d0fe6 0x142e04085fb0e1e 0x5f452b8d5303c9)) (q (w 0xc5c04980810bf6 0x27040e4877c8bcf 0x15bc130863d0b3a 0x318c2e7824d09ba) (w 0x179c2a083ef09f6 0x204418832d0a4e 0xe7c31583230d9a 0x216a1f7c3170126))))) (q (q (q (q (w 0x1c3c1f788190c16 0x104c1fc83230d9a 0xc5c049832d0886 0x20ac03e86e887df) (w 0x104c1808be507de 0x24c285844307f2 0xcb424f8549062e 0x13429085270656)) (q (w 0xbb428a852f0a56 0xfbe028819b05de 0xe361b8838d0c65 0xfbc584808b0a42) (w 0x66c0288065069e 0x250a1f7c2ef0a92 0xddc2978051093e 0x149c4e7819b0a56))) (q (q (w 0xe2c14781b10a42 0x19417783ef06ea 0xcb445f832a8363 0x22c17685150362) (w 0x19417783ef06ee 0xbb620280d88363 0xdc2177c04d1855 0xea400f82af051a)) (q (w 0x12cc195401f80ca 0x7e29582e3003e 0xa4c1d482cd0e31 0xc5c04984b30656) (w 0xca417642af869e 0x22ca00fc01f055e 0xffc38c42af80ca 0xabc03c808b069e)))) (q (q (q (w 0xc5c04983a30d0a 0x25d437142af80a2 0x2843f887ef18be 0x24c6b1839f0c56) (w 0x1f4045883b062e 0x14ac0cd871100a2 0x364297870f0a4e 0x24e0d8801f064e)) (q (w 0x14841a783770719 0x24c05789428363 0x36415785490362 0x1440cd801f064e) (w 0x354c2d6401f80ca 0x24e1ba800080a3 0x7520cdc0a10ef9 0x5f42cc41b184be))) (q (q (w 0x36320eac1f3050a 0xe14337806d070e 0x740f842af912a 0x7c154401d8422) (w 0xb8e21e8aec8553 0x157c1808b431691 0xc5e1d6846085db 0x3fa193c0431465)) (q (w 0x117c512401d803a 0x29ac2b78b4681ff 0xbb2194c8510642 0x187412142ed8002) (w 0xdd632287ac86e3 0x1c3a1bbc2b11679 0x17ac725438b8c42 0x60c364438d89b2))))))) (q (q (q (q (q (q (w 0x28fa1d4c155030e 0x25ac3d243ef81c2 0x36c36843ff86d2 0x101670f884c81b7) (w 0x10f602380450bd9 0x1e3c05a858b03c9 0x9dc04085fb080a 0x10164d084c484ef)) (q (w 0x12fc25082b70acd 0x270c537822e856f 0x31b20c9c19300e2 0x252c387449f90a6) (w 0x13165eb8afc8967 0x127c26288eb12b5 0x131625c8564893f 0x289c0b8c49f02e1))) (q (q (w 0x142e4d887d4893f 0x14560b881ed01f1 0x15960b8890d0f99 0xe7a1d1c1710745) (w 0xed4068439f82e2 0xfe60b883f88b17 0x16660b8866f0f6d 0x168c13e81111735)) (q (w 0x16760b886550c02 0x114e3f9862908a5 0x11422d1c171147d 0x112c241445182e2) (w 0x5c40b645e799ba 0x5ae0b8816a82db 0x5ba0b4c17102d1 0x5c4140416f82e2)))) (q (q (q (w 0x9fe0b8827e8503 0x78a13dc17104f5 0x5c40f241e382e2 0x9f60b8827c83cb) (w 0x79a0f0c17103c1 0x5c418f41e782e2 0x17ae0b88a1e863f 0x1a5a319c1711451)) (q (w 0x5c4190463d82e2 0xdee0b8837a8643 0xe72191c1710645 0x5c450e439d82e2) (w 0x2060b880808c8b 0xf5a1d0c1710741 0x5c431243d782e2 0x1a5e0b887368c4b))) (q (q (w 0x2fba353c17117e1 0x5c449c46c982e2 0x11560b884548dc7 0x11ca22cc17108b1) (w 0x5c423a447382e2 0x110e0b8844288eb 0x12c223dc17108f5 0x5c428344b182e2)) (q (w 0x14460b885108a0f 0x163a036c17100d9 0x5c42d6458f82e2 0x183e0b8860e8b5b) (w 0x1782103c171040d 0x5c42ed45e182e2 0x18be0b8862e8bb7 0x10c230bc1710c2d))))) (q (q (q (q (w 0x5c447a443182e2 0x2b60b880ac8e6f 0xa82136c17104d9 0x5c441a42a182e2) (w 0x20660b888bc8f5b 0x225233bc1710ced 0x5c4447483582e2 0x214e0b888da90a3)) (q (w 0x2532365c1710d95 0x5c43ba485b82e2 0x46e0b8811a8eeb 0x3e2066c1710199) (w 0x5c446a40f982e2 0x169e0b885a690eb 0x17f2337c1710cdd 0x5c410b45fd82e2))) (q (q (w 0x220e0b88d70842f 0x822447c17111c9 0x5c443c420982e2 0x21360b8884c90f3) (w 0xc7229cc1710a71 0x5c4081431d82e2 0x22560b8891e8207 0x255a459c17112dd)) (q (w 0x5c42a748bd82e2 0x13960b884e48a9f 0x27620fbc17103ed 0x5c41a248bf82e2) (w 0x23060b8893e868b 0xaa1fac17107e9 0x5c4199402b82e2 0x230e0b889e48667)))) (q (q (q (w 0x2aa105c1710415 0x5c442340ab82e2 0x1b0e0b886c2908f 0x1c921cac1710729) (w 0x5c4486472582e2 0x6960b881a491ab 0x8921d3c171074d 0x5c42e1422582e2)) (q (w 0x13860b884e08b87 0x111a028c17100a1 0x5c4132444782e2 0x5ee0b8817a84cb) (w 0xb321f3c17107cd 0x5c452f42cd82e2 0x236e0b88a6a91b3 0xb3a470c17114a5))) (q (q (w 0x5c452d42cf82e2 0x17760b885dc91cb 0xe123c2c1710f09 0x5c4520438582e2) (w 0x23de0b88a6091eb 0x291236cc1710db1 0x5c4524490d82e2 0x14ee0b8853a923f)) (q (w 0x12b21a9c17106a5 0x5c44e844ad82e2 0xabe0b882ae9273 0xdd2194c1710651) (w 0x5c435c437582e2 0x19060b886408d73 0x9da1f7c17107dd 0x5c41c7427782e2)))))) (q (q (q (q (q (w 0xe3e6fe82c082e3 0x24ee1cf863b03c9 0x24fe3c7870f016a 0x47e1ce811f0641) (w 0x26324a6c3ad074a 0x24c5bb495180e2 0x20e603888388127 0x16224abc0711409)) (q (w 0xd0435d458980e2 0x11262248db28683 0x8ba35dc07113d9 0x182c391422f80e2) (w 0x205a4b5c71512b3 0x387c13e496f935e 0x18124bac39f0caa 0x104c1674605903a))) (q (q (w 0x12bc2c087f8932f 0x26e634283a29347 0x1c846a984590e3d 0x27461b4840a9383) (w 0xf5a162c2c501a5 0x13fc2ff49d5909e 0x4562a18541022a 0xc841d18551129d)) (q (w 0x78a2ffc201042e 0x15460fe85630aa2 0x20fc335856f14d9 0x276616e8baa8ac7) (w 0x279611a802d046d 0x4724f4c1530b01 0x19f444382e119d2 0x1cd24f6c64b0ca6)))) (q (q (q (w 0x264a502c7cd0402 0x23d250ec6790562 0x24641d1402b8056 0x1a944ed48f5853a) (w 0x20a43c749198e82 0x9ce15f82729053 0x155a15fc64b04fd 0xbec221449d893a)) (q (w 0xe8c33a832f0626 0x287e1dd831e8627 0x2634511cc791141 0x358c038808504b2) (w 0x245407a81e084b3 0x6d44508759033a 0x252c249870f0496 0x37428e82590a3e))) (q (q (w 0x1c4388839f0c76 0x37bc754838e81bb 0x376191869901ba 0x28cc49388570821) (w 0x96604283690166 0x37666880dd1ac6 0x1c9c44283c3042d 0x374038871104c2)) (q (w 0x2141bb40dd9ac6 0x37606e83779ac6 0x79a0a6c3c90299 0x37bc322438f8352) (w 0x2dd405483ad04c2 0xf2645c87230e2e 0x1c4c4878d53071d 0x18ec125826116ea))))) (q (q (q (q (w 0xddc1e44857873e 0x79a1bbc0dd1ac6 0x215c12c43c98c76 0xf044bc870f06ee) (w 0x1c43888d63010a 0x37638e870b01ba 0xf3c3938915023d 0x183424083ad074a)) (q (w 0x231406b848486ef 0x18341bb800106aa 0x1c4405080c30e26 0x374003895100e2) (w 0x1c6c053837681af 0x1c438885a5118e 0x36401b804d01ba 0x18da1aac71301ae))) (q (q (w 0x245438d83cf1386 0x183419080a703e6 0x1c4438983550352 0xd5606e816100e2) (w 0xf3c1bbc0a916e9 0xf1c55f43a5922a 0xe9446c88c70902 0xdc1aa87130e1a)) (q (w 0x35c06c804d0062 0x136038871101ba 0x35e1e38d19157d 0x17821aacd511031) (w 0x1a3c11743a58402 0x4a409789e08783 0xe7c30082370b7e 0x250a005c00b021e)))) (q (q (q (w 0x354c0f2404d809a 0xe143908525046f 0xe7c31d82010992 0x1c8c38d80710e22) (w 0x134125824d0e52 0x20e446344c98e16 0x2cf41778035006e 0x21406280d910f6)) (q (w 0x104c23d87288c6f 0x1dcc2328b310002 0x15406c468f8c6e 0x1a3c4a148578116) (w 0x37402686370992 0x322450183468993 0x26d4242824d0682 0x18dc39383cf0902))) (q (q (w 0x92c26480dd009a 0x272c4a1404d809a 0xb24501830c8683 0x132423d87268993) (w 0x121432b80970e52 0x14bc06e84810826 0x1c3231bc04d0e1e 0x337c000871b010e)) (q (w 0x1c4c2f384830e52 0xd041e787271296 0x18dc29780710e22 0x21e06e804d0e1e) (w 0x364050860d1299 0x1c9c100894b0e26 0x1c4388870b079e 0x37431b804d0e1e))))))))) (q (q (q (q (q (q (q (q (w 0xeb44bb82168d1f 0x22140bb822e910b 0x21c40e830f0d1e 0x18dc1e789b30e4e) (w 0x1c2c03887110682 0x134387894b01ba 0x21e1e4839e809b 0x18d40f240dd987a)) (q (w 0x195c42583248793 0xc961e884850902 0x10fa31ac0f503c9 0x1f402642e785ce) (w 0x19e1b68066809b 0x12021b6c9790e1d 0xa62020c43b0082 0x234020843f809a))) (q (q (w 0x1f442e463780fa 0x18de31b868f809a 0x1204000869517e9 0x240ec9b31886) (w 0x1ca400482b108f6 0x214209808b0e4e 0x2bc01f80d688f7 0x1341ea403f87a2)) (q (w 0x21a2026c501090a 0x11ea1eac07d1662 0x1ad41ea80010992 0x33f403e803101ae) (w 0x1344a180af0562 0x13403e843e809b 0x1392026c68f0c6e 0x22cc2b440af830e)))) (q (q (q (w 0xf5640e8cdc81af 0x174a21fc1fb03c9 0x11c42c0447b8a1e 0x14f2264cbd50a7a) (w 0x132419c826d0b7a 0x1b3437381ff0ace 0xe84191862f11ba 0x77c11a41ff8766)) (q (w 0x10f42f9888f0252 0x9e40fc81f501c6 0x15e46d140e38c56 0x96c04a80ea8993) (w 0x140603780710f1a 0x232c16d82b501a1 0x124215ac42b084e 0x7941d581f30526))) (q (q (w 0xa343bd4491803e 0x116229ecb490042 0x2142007c00f0022 0x142a016c02d005e) (w 0x1c1c484402f853a 0x6a419445678602 0x79c0ce85528b7b 0x1faa2a9c0f51be6)) (q (w 0x5c08f463799c6 0xb8200bc2010746 0x20c42fd88d30aa2 0xd961b28a14823f) (w 0x154604088d305b5 0x1642347c93d07f1 0x164604088d311b6 0x1d0c469811f0c6d))))) (q (q (q (q (w 0x2354393411f91a6 0xebc1d881508c6f 0x2a8c14e834b066a 0x1e7c3cb88e502a3) (w 0x10c43fe47078f46 0x20a43ec481d8f8a 0xfe2099c3a10266 0x1a1426647d98672)) (q (w 0x20bc38d48318746 0x1b5c09b87689097 0xe8444e83230c96 0x21a637588e4826f) (w 0x183a3efc7df0599 0x12e40ff48b38766 0x202419a86ca83ff 0x1f343f5880f1002))) (q (q (w 0x24560be806c918f 0x1e043c682af0f1d 0xd2c37987cc9297 0x25de0bf859c929b) (w 0x5b60b7872b02d9 0x1b5a06dc20d01b5 0x31aa0b7c39f12ee 0x276c399472b95f6)) (q (w 0xcbc21582ac92ef 0x17e41de87f4865f 0x22101c32f0406 0x253440740b7816e) (w 0x121c26843bd8de6 0x283c281856f09ce 0x28442d442b825a 0x8ce11981e68feb)))) (q (q (q (w 0x10d421b8cdf0ef5 0xe445da8302886b 0xc0a4a6c4390ef2 0x21e43f04303939a) (w 0x1f846ac87da90f3 0xea4c6c7f112f3 0xeec6eb408f811e 0xeec1ae4a038d9a)) (q (w 0xcd4218834b147a 0x6a40fe81e2941f 0x285604085fb0f16 0x289e096850309cd) (w 0x139a0c6c1f50319 0x1cf2096c12d02aa 0x20120aac75910ee 0x1fba273c47d0a86))) (q (q (w 0x104c3d2415582aa 0x1e963b6834b075a 0xecc4e4876d0ff9 0xd161a2870a9453) (w 0xc8c2188a030a0d 0x200441787ea8a0f 0xa1c17f835c9407 0x1c641db8224850f)) (q (w 0x15e406b4225809a 0x15743bb40d7840a 0x1a7a1aeca7f114a 0x19021dbc653110e) (w 0x62c140455d927a 0x190636987968503 0x2e42140c1f90501 0x115441a8769096e)))))) (q (q (q (q (q (w 0x11ec5a483008d3f 0x1dde33985668da7 0xa2c14683d30ef5 0x2ee05d82e687a7) (w 0x1cb2173c8cb063d 0x19cc409477b92aa 0x1d12409c3690abe 0x19ce1b4855f0ce6)) (q (w 0x1224337812d0995 0x289c088818c8997 0x202a0c6c7690912 0xd3c5714137826e) (w 0x255652c89c71197 0x173a265c4cb00d9 0x15bc1a789cf0612 0x1d42184c5570ab6))) (q (q (w 0x14f24e3c7c70472 0xdaa29ec3690c46 0x1a3a068c0d10ed6 0xf844df4623875a) (w 0x28862c18a208d1f 0x1f32235c46b1011 0x15c43f54a2b95ca 0x271a51dc5570fda)) (q (w 0x227646e88fd113a 0x271e4ce89bf1889 0x28fe24189ff068d 0x110a520c9af0e45) (w 0x1f62143c337050e 0x28a46a64337877e 0x8cc13a43bf9ad2 0x7fc38c423381ea)))) (q (q (q (w 0xf9c01541ff809a 0x12f40d581a11376 0x3d452781e7121a 0x17ec3d0877f0f3e) (w 0xa1a0d0c0810d62 0x342a0d5c3230d9a 0x28ac262427589e2 0x1f243e287cd140a)) (q (w 0x1e6c4178796850f 0x13c64dc84c58f3e 0x1cc43ecc9390f4d 0xe943d349b981ea) (w 0xe963cf87a30e62 0x22763e0889d0f9d 0x1a224ddc4130885 0x291e3898a458352))) (q (q (w 0x2926293852f14e1 0xe7c31d8213071d 0x7c49742138e26 0xd5219dc0d90676) (w 0x1c3c19d83558086 0x18ac03884930a5e 0x29265248527073e 0x21c4396806b12a1)) (q (w 0x29262958a4880d7 0x1c440c80430675 0x3aa19dc70f0926 0xeb41688a0906c6) (w 0x356c3cd87a90ed6 0x66e0cd80d886c7 0x18ac36c88198086 0xac40044a53873e))))) (q (q (q (q (w 0x2de49380b694af 0x3aa52dca491151 0x1e9c12f80a90b1a 0x23943208507075a) (w 0x16ec3cb879f0f46 0x163649e84428a0f 0x141c1c785291add 0x296c26f839f0c76)) (q (w 0x6c40f983208a0f 0x18ec1c78c3d0e1e 0x141c3ce81a9073e 0x24f44dd41b180e2) (w 0x296c4a18507962a 0x1d6449380089377 0x207428588bf00ea 0x3d46a680b51006))) (q (q (w 0x26ec38c8707071e 0x137c03885290e1e 0xe8c443867507e6 0x6c4283839f0c76) (w 0x30f415341b194b6 0xe7c31d8071071e 0x6c628e81b10f3a 0x351a383ce7d11c9)) (q (w 0x1c4383838f132a 0x319a4cac39f0c76 0x23941a583ad06ee 0x7221bbc7970f46) (w 0xe3c30680f504c2 0x1c3c03e899506ee 0x18ec1d188870a52 0x296c0d8855d073e)))) (q (q (q (w 0x13141df838e86ef 0xe8c443868500e2 0xe3a1dfc39f0c76 0x18ec038879b126a) (w 0x16f42624995873e 0x1c3c1df899506ae 0x1c641d186850a52 0x1c7452d81b106ee)) (q (w 0xdde07a81c88363 0x6c6292851d0361 0x1a0a1dfc92708c5 0x30e00380c305e2) (w 0xecc06884311021 0xbc61de861d0442 0x16f60d48e471475 0x2cf230ec07d0e0d))) (q (q (w 0x2914383c70f197a 0x1c841cf86010c3a 0xbca4ddca5b0362 0x14c465e8a3b8146) (w 0x6c464289bb10d2 0xcdc00949bb94b6 0x122425c8417082a 0x1f143e087c90f9a)) (q (w 0x23aa009c0810d62 0x291438789430146 0x1c841cf86010c3a 0xecc41887ca882f) (w 0x1c6443488c70352 0x20436d89bb082e 0xd2a20bc1b114b6 0xb437c461d9bde))))))) (q (q (q (q (q (q (w 0xc7c17b860d0672 0x1d141d68b4907f2 0x155c2ad856f069e 0x6a41c7848901ee) (w 0x18ec3cb87c50f92 0xb604086db073e 0xd3c25b84551711 0x3de2ca87450b5e)) (q (w 0x15bc239872b00b5 0xa2433d86df01ee 0x2c2c4aa82b311ce 0x19041a583ad0706) (w 0x19d43d188ff11ca 0x20436d83a3110e 0x16e1cc83a10d7a 0x22c0428cbd0011))) (q (q (w 0x37bc082891281ef 0xd2c1d680a901ee 0x1c8c1d188870862 0xb402d8a450e1e) (w 0x1c8420b839f0c02 0x28ea016ca5b0362 0x1f2c3878cbd190a 0x18043cb81a9148a)) (q (w 0x16e04086db073e 0xfc416e800f0fbd 0x2a8c430834b0762 0x1e7c3d188e5053a) (w 0x3e1d188870cea 0x5f40218c4d0229 0x7cc050828501b2 0xe0c1d88d470c1a)))) (q (q (q (w 0x19d421883350696 0xe7c31d83a3110e 0x3c39183230d9a 0x1654016871900b6) (w 0x6c452d8721082e 0x24f42b2400f8e3a 0x416522815a805b 0x1c4c1cf86010e42)) (q (w 0x29ca007c00f0362 0x1c62007c00f0362 0x239a08ac7a502a2 0xcdc30783bb0356) (w 0x362450f865c8357 0x1aac30c81ab165e 0x1c3c07a84a3091e 0x1f3419b84b90a52))) (q (q (w 0x3c52d87c50f92 0x1ac419186cd09be 0x24f446a41ab8102 0x221c3d287228363) (w 0x1f441342898746 0x137c3918431141e 0xc8c36683a3110e 0x1a1451443378b76)) (q (w 0x177219cc3a3110e 0x1f9c4088383927a 0xcdc1f8c61d0777 0x296c19c87190512) (w 0x6ac1d18887001e 0x15dc08a8766866f 0xcd43d3867509be 0x4561d188870696))))) (q (q (q (q (w 0x9841108507016d 0xd2c20981150ec2 0xcdc2d38801101e 0x221c0078a5b0356) (w 0x197a05bc71d0746 0xda404284f31312 0x1a4208ac07101a6 0x852078c2a501e2)) (q (w 0x89c03a8009124e 0x3a24059885a8357 0x1c640d58cbf063e 0x6ae29485071286) (w 0x1f3c0d583830f81 0xe5c51988a68357 0x33bc2da84b70086 0x8565a7817d044e))) (q (q (w 0x2445f89270eb1 0x1d410a87fd1006 0x1d040a88430842b 0x1a1433a829d0d5e) (w 0x2072110c3a3110e 0x1c6410a82210a16 0x137c1f985070512 0x14a438780810d62)) (q (w 0x3c05b80f10356 0x221c1f8421594b6 0x154c16642218746 0x1ac41cf863b053a) (w 0x85411042898102 0x2dc0788a5b0356 0x1474292871d001e 0x289420985d6816f)))) (q (q (q (w 0x6ae1b4894700fa 0x1c3c4b2817d00a1 0x32cc03886151606 0x96c0d885a701d6) (w 0x2e4a10ac71904be 0x3ac1308b030446 0x97c49e83f9075a 0x1e8c3fa877c8443)) (q (w 0xb41108cb30862 0x29410a852d0e1e 0x6ac38c83bd0826 0x96c39083a3110e) (w 0x29412f805e814b 0x96c52d8c8512a2 0x15da02fc00f016e 0x1f041308751127a))) (q (q (w 0x1e6462e40a58f2e 0x1f41308c611266 0x1c8439180a50862 0x170a0d5c3a3110e) (w 0x2941308865066a 0x221c0d58719077a 0x97c63840a58746 0x1ac2af80f10952)) (q (w 0x296c02f80a480d7 0x1c7400780b700d6 0x1f3c744858080bf 0x9640d88718814b) (w 0x1f343e78e43014a 0x1f40e940a594b6 0x221c1b489430ede 0x33541fb41ab8746)))))) (q (q (q (q (q (w 0x230419780b30226 0xebc2538e8715d6 0x1a141fc88d50dd2 0xc8c36683a3110e) (w 0x1c641de893d0826 0x221c37a80a50356 0x296c39083a30646 0x29600780b700be)) (q (w 0x9641b4894701fd 0x21ac38740ff829a 0x2d3c0be81770666 0x28cc49380430122) (w 0x44e1cf862b00e2 0x229c1fc83ad1411 0x1d720a6c227127a 0xcd423388110c2e))) (q (q (w 0x1c5c089814d0236 0x29407f8c850e42 0x2dc02f800f14b6 0x204411c875c814b) (w 0x110c1a5864106d6 0xe8c443869318b2 0xc8c37a839f0c02 0x46e49e817481ff)) (q (w 0x17c52d80a50ab9 0x1bc448405f8e3a 0x53607a8a52814b 0x24ba04ac0950149) (w 0x25465982e1069e 0x1c6464283a30d0a 0x124c6ae807101a6 0x39f447040a58a3e)))) (q (q (q (w 0x294c1bb877c82ef 0x148c130870f02ee 0x29428f80951aba 0x23a404840a58e42) (w 0xefc231807104ba 0x89c28a41778e32 0x356c2688b7503b2 0x217c443871902ee)) (q (w 0x147c4a884930746 0x17c38e80a5190a 0x5de52d800f016e 0x6ae12e88e90c59) (w 0x18b20d8c89d0f2d 0x74e1d1888700fa 0x1c741d188870355 0x290c11c87608357))) (q (q (w 0x180437a84a70766 0xc8c256831f0d26 0x316438c83a3073e 0x29439081d30356) (w 0x16a42a541ab8e3a 0x3ac0ca815f09a2 0x147c45389510926 0xeb41968a09010a)) (q (w 0x31646ad831f0886 0x354452941959172 0x654443870f06c6 0x6ac28f83a30a46) (w 0x17c38e80a502ee 0x3c52d80b70e42 0x209a007c0710e22 0x156a02fc3ad0552))))) (q (q (q (q (w 0x2d142d040a58916 0xc8c37a842f0c2e 0x21c46e6872c816f 0x3e476485d082ef) (w 0x1fb20cac3a3110e 0x1c6a0d5c747043a 0x74e394870d0472 0x15a210ac13119d9)) (q (w 0x6a42b88c31093a 0xe3c07a8612843b 0x18ec294870f0e26 0x88650b8261073e) (w 0x88e21c83cd0901 0x1214240869500ed 0x80439185e1075a 0x88c29382210e16))) (q (q (w 0x1e9c4f5860c80ef 0x351c3cf42598446 0x18ec12c820100ee 0x884130870b073e) (w 0x173c2778a6280ef 0x96621c84810722 0x3d41c78ca905c1 0xe8c342899506ae)) (q (w 0x17fa154c39f0c76 0x1cf440083378772 0x14a438782590552 0x1de11080770e32) (w 0x22942b782170e4d 0xeb41e8870b1366 0x1dc08a80e50902 0xe2413a840681cb)))) (q (q (q (w 0x28bc1488d851402 0x97c05f835d037e 0x96c24089ff10f6 0x79205fc0710872) (w 0x350c573811583e6 0x25b20dfc39f0c76 0x20fc24382218d4a 0x2294287856f09f2)) (q (w 0xf6c51788b713ee 0x3d40df83ad07c2 0x1c64294870f0c4e 0x20435883230dce) (w 0x6fe07285270e4e 0x9d600782598e3e 0x153a154c9211231 0x23bc44185f7008e))) (q (q (w 0x37cc15487a713d6 0xa74294870f01ea 0x18ec37386b1050e 0xe7c19180810d0a) (w 0xaa638c84df0746 0x15f4127841f0dc1 0x24e4006838106b2 0x130c04d809905c2)) (q (w 0x182434286930c76 0xe8c1cf819f0c5e 0xd241bd8201042e 0x20043f181c90f8a) (w 0x1e7c3fe87590e7a 0x2fc13082750552 0x16ec07287190a4e 0xc0a006c00f00ee)))))))) (q (q (q (q (q (q (q (w 0x35ec1c74099929a 0xe7c300863b148a 0xe941d688ae8137 0x14bc38788b50136) (w 0x179c2e586fc81cb 0x3942c389cd0906 0x1c4a04cc4930132 0x3960ac870f0136)) (q (w 0x179c4a68695116d 0x179c30d8480849f 0xc0e23487fa84eb 0x293a127c24f04e9) (w 0x1e8c3cf87a70972 0x20435880710136 0x1e14312875a84eb 0x210424086b50826))) (q (q (w 0x22c41ab82e1075a 0x93c38c8133050e 0xe8c342894d01ca 0x20435883230dce) (w 0x14c2072c09900e2 0x12044ff83ed02b2 0x1c4249843901a6 0x42c142424f8b0e)) (q (w 0x16fc0c88043024e 0x27ac40482a51102 0xc3c44287cd0fd6 0xeb44d9832d074a) (w 0x1204241870b0116 0x19d4000807d0a62 0x93c13080710746 0x1c82085c09901ca)))) (q (q (q (w 0x1c4c6a9819194a6 0xc3e03881590e1e 0x1c9a19cc8410749 0xd6614e870b13b6) (w 0xc0e3f181c90605 0xa444ff841306b2 0xc3c4eb82870672 0x93c0858719061f)) (q (w 0x264072858704c2 0xc8c34286930dce 0x36007800d0746 0x11ea04cc97f0a99) (w 0x10e41118a3f0e02 0x1204186854c8217 0x1202111c99f079e 0x189a012c3e3004a))) (q (q (w 0xc1651f83050a52 0x27ec4ca80a10159 0xc1420985290e1e 0x25a411187190216) (w 0x42c04c80251786 0x164204cc9690446 0xc16240810b875a 0x22dc28b82cb1781)) (q (w 0x15bc12f83050896 0x1c6426281a90206 0x88c035894d0d0a 0x2641d18bc312d2) (w 0x36007800d0133 0xffc204843b06f1 0x26cc4d28cdc8207 0x200c37d834f14fe))))) (q (q (q (q (w 0x3dc38780f51ad2 0x1c438981a9071e 0x20436d839f0c76 0x39743cb40f78a4e) (w 0x88e3d1879f0f4e 0x35a41bd89930e79 0x88c0d4838f01ea 0x1c6406185290e1e)) (q (w 0xe7c31d807101ee 0x30e29380810d62 0x1c3c07bccbd187d 0x32f44c9425f80ea) (w 0xc161ac82868597 0xe8c34287190596 0x30c08183230dce 0x33bc38b42cb8a4e))) (q (q (w 0x1c9c04086b10972 0xd7638783598e46 0x30c08187190596 0x3c061c71f0a4e) (w 0xe3c3894103801a 0x1b1c40142cb81ea 0xe7c31d82ca86c7 0x18bc1968c9086d7)) (q (w 0x1b3425c82010a86 0xf743f543778646 0x1f8a1bcc7a7102e 0x5f41bc837706c6) (w 0x1c2c1a0870d045e 0xe8c349872300fa 0xc8c37a839f0c02 0xdee1c787d886c7)))) (q (q (q (w 0x35a43cf83f51005 0x1f4385837b01ea 0x1c41b1870f132a 0x25121b1c39f0c76) (w 0x1b6c38c84f10352 0xbd4401437b8102 0xbd63cf88011236 0x221b1c36306f5)) (q (w 0xfc05080eb0016 0xe9455f806704ba 0xf1c1888a110d76 0x1c3c1928a3f075a) (w 0x14a4240848313ba 0x1c62005c3630002 0x14a438f800b06ba 0x3c00681030017))) (q (q (w 0x9d438740678a4e 0x1a3c4b941038a5e 0x20141bb873e84bb 0xd7607a8a531012) (w 0xd74021819b0ff5 0xce4117817d0c62 0x29bc4ce870f04ba 0x124c08180d30a5e)) (q (w 0x40e038839f0c56 0x27cc0cdc9511335 0x18ac249832506aa 0x976297870f073e) (w 0x201423e818103ed 0x3d4529835d1012 0xf0419f83390e3e 0x14bc387827504ba)))))) (q (q (q (q (q (w 0x3d40c841038206 0x3dc387822304bb 0x3de03a80810d62 0x40c03e87190e3e) (w 0x21413a87068447 0xcfe038849301a6 0x1a1419f83050e31 0x40c19186e70746)) (q (w 0xd3c17043058446 0x1c641a4895111ee 0x8040d280d3190a 0x20043fd88030e7a) (w 0x124c11183050ffa 0x1c408183a30d0a 0x202c47687e4834b 0x1e9a111c7a11012))) (q (q (w 0x16c244888d0b7a 0x1c6403881330446 0xcb464885e080b7 0x1ca427e845503aa) (w 0xc8c37a86cd0972 0x4ce39087230e4e 0x1d64111c6ef0e1d 0x1fec40182390d02)) (q (w 0x1e7c3fe87e30f8a 0x18041d186930266 0x1af419186f5073e 0xc160d281030742) (w 0xcfe4da83470909 0xde41008207075a 0x1c2c1a08c8b0e1a 0xe7c30083a30d26)))) (q (q (q (w 0xbd2103c3230dea 0x1c3c103871900b6 0x20436d86b104ea 0x16e18281a50206) (w 0x139c391837712dd 0x1b341a0822f02fa 0xcb4182870b0646 0x69402d80010906)) (q (w 0x97438742078206 0x12041d683a5040e 0x40c0d2805b0002 0x4d202dc71f060a) (w 0x1084274829f052a 0xb6427e89db05c2 0x200c39e8349102a 0x1ff440087e30ff6))) (q (q (w 0x1c6419c82870266 0x40c0d2830500b6 0xc8c37383a30d0a 0x19c02dc3a10d7a) (w 0x1c3a033c00d001e 0xe7c31d85290596 0x229c07a81148207 0x29bc29489dd0e1e)) (q (w 0x2d9a08ac39f0c76 0x45438f413389f6 0x267c1868480822b 0x42404135879e) (w 0xa2438b41a5879e 0x14a438781a50e32 0x1c7c08a85270206 0x26741ef89c68207))))) (q (q (q (q (w 0x1060388040822b 0x120c1ec885914c5 0xb246e042078902 0x4d410389bf086e) (w 0x36a406c4207822a 0x7642d5848100d2 0x32144a8892f09a2 0x124c03880d30a62)) (q (w 0x9408a8041040e 0x100c65a40698206 0xe3c3d187a90f42 0xe7c31d862b0676) (w 0x45629783230dea 0x1fec40182390eb1 0x45407a89350f3e 0x1c4226852f0e1e))) (q (q (w 0xe7c30083a30d26 0x1a408183230dea 0x7663108b74822b 0x81e3ad86e50fc9) (w 0x9d606c8ac912ad 0x1c3c0ec81d30e41 0xe8c349871304ba 0xc8c37a839f0c02)) (q (w 0x1c3a12ec0690206 0x1a043ac81d983b2 0x1f143fd88030472 0x9743cf87fd0fc6) (w 0xe8c3498069022a 0xc8c37a839f0c02 0x1a608183a10d7a 0x36007800d00ce)))) (q (q (q (w 0x1cfa033c6770f2d 0x140408ac80908a2 0xe7c31d8067029a 0x2c8a033c5230e1e) (w 0x13ec18185e30826 0x1fec04d897104c2 0x19c3cf87e30f8a 0x1a4c35e85230e1e)) (q (w 0xeb438c83a30742 0x20b423287790a42 0x976006800f0a3a 0x1cc2143c51d0019) (w 0x7942358201042a 0x144318896502ce 0x104387822f02fa 0x18ec31589bd0326))) (q (q (w 0x187a020c071073e 0x1e84234831d0142 0xd4428440518f36 0xff42c089e905aa) (w 0x1d6c3f280a707f6 0x12fc0288a531016 0x3d403e871919de 0x148c0d8870f0cc2)) (q (w 0x14cc4b188770826 0x18041d186930742 0x1ac419186f5073e 0x29e02085210102) (w 0x4520b3c3611661 0x18ec07a89b914a6 0x29e0538ced073e 0x3400782870e3e))))))) (q (q (q (q (q (q (w 0x1443cf411584ba 0x16841a8885480a3 0x123c1fe819f0cb6 0x202c3ad87e5040e) (w 0xc0c0a6809b1be6 0x1bd435881b100a2 0x1a4c38787190c02 0xe7c19180810742)) (q (w 0x32241d185230ffe 0x36cc29089c30826 0x35742ca851d0892 0x3c006811500a3) (w 0x1560b08054801b 0x1c3a08ac1610295 0x12c38741418282 0x52e0bc870e8097))) (q (q (w 0x4220bcc18f0e1d 0x5840cc410982c2 0x64e0b089dc831f 0x245a0ccc9df0e1d) (w 0x21bc38741b182c2 0x81e0b08b8683cb 0x260a10ac16114c9 0x5840e2422f82c2)) (q (w 0x9760b08ac0838b 0x254a143c8eb0e1d 0x58411e42cb82c2 0x5260b08148847b) (w 0x31a086c1610219 0x58400d40c782c2 0x3f607e870e8037 0x27ea16ac9cb0e1d)))) (q (q (q (w 0x58439242f582c2 0xc160b0853a8607 0x1c3a186c9810e1d 0x58449f41d783ae) (w 0x5860b088568677 0x1c3a1a0c77b0e1d 0x5643874351997a 0xd56026871882b3)) (q (w 0x96e12d8b031225 0xd521aec2610bc9 0xa9c293800f06b2 0x8cc2a743598e3e) (w 0x23bc6f985f7008e 0x3d444180810d62 0xd62023c39f0c76 0x11c3e142338a3a))) (q (q (w 0xd6600783550f3a 0xa9c1098d5d01e1 0x24ac39840f18466 0xa7402186af01b2) (w 0x1e743d1879710c2 0x11e02387168427 0x234c26f821306d6 0xa9c1d186750102)) (q (w 0x147400783550a4e 0xd5c19442138e3e 0x1aac727860c8653 0x391c07a80f30916) (w 0x18ec4ca84f1071e 0xd8604086db073e 0x12dc1d68b5305a1 0x190420c8cef0582))))) (q (q (q (q (w 0x1e7c3cd87a90f2e 0x20435883230d32 0x30f41c7835886c7 0x137c038879d0fde) (w 0xa9c293839f0c76 0xd8c023871e86b3 0x149c1ac83610a3a 0x8cc0788213054e)) (q (w 0x3c1aa804d09be 0x31341938d62808f 0xd541d1867501ee 0x33b438b893d0e3e) (w 0x3c02388990e3a 0x3de61f8d6281e3 0x3da109c38b0549 0x33b41098c850226))) (q (q (w 0x1c84026835101e2 0x11c00788990e3a 0x1c740ac8cd081e3 0x7fc3f34113801e) (w 0x1ca449e88950fc6 0x2264078871d118e 0x11c0898ced06aa 0x5f452040f1801e)) (q (w 0x2dd46b14213969e 0xe2c394893d0426 0x1c743908ced01e2 0x11c44c83230d9a) (w 0x1c4a078c113001e 0x1c84078871f029a 0x3c62928047808e 0x74a089c15b008d)))) (q (q (q (w 0x67409f414d83b2 0x9b439341d98856 0x44c07888928427 0x21ac02187e88467) (w 0xd7412d82a582fa 0x32141cf862b0e26 0x14ac00781130e42 0xb82193c0f1008e)) (q (w 0x130c27f8027145a 0x15041d980610196 0x1c6c39380d90a86 0x5f443580430e46) (w 0x1c741aa8d6304b6 0x294c0798261127a 0x1b3431588d31d02 0xc9c191839f0102))) (q (q (w 0x3c4390852b0a3e 0x32e023800f0226 0x130c0ea84c90739 0x295427e8181030a) (w 0x1ea4320833304da 0x1bac3ce87a70f46 0xc8c37a86cd009a 0x44c07887210196)) (q (w 0x147c295800f06aa 0x5f473541d5808e 0x249c02180910b92 0xe7c315804d1466) (w 0x3c2958c850226 0x754038804701e2 0x27640a7856c84b7 0x2284581848701d6)))))) (q (q (q (w 0x1c5c6b18193054a 0x1af41cf86010c56 0x32144a8851f0742 0x4c411980470a56) (w 0x75452980ef01e6 0x3c07887210196 0x21ca12dc25b0226 0x1fe43f981d983b2)) (q (w 0x147c0ea825b0fee 0x1b3402382330932 0xe8435e83230dea 0x44c07887210196) (w 0x13438480d883ab 0x96e65a87288467 0xc8c37a8def0e46 0x75407887210196))) (w 0x4db 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(5,343045836792535509779543297358962206654519),(6,1035934029649993760),(7,123158255845408),(9,2765619113909768324651338066499130726038487072),(10,12987489698378708353056),(11,4464625524579582271513),(13,833264348562579503),(14,1121499123834781831),(15,1728719),(16,75264155635162102235725938),(17,1139532212229529633),(18,136904298733721),(21,307043890308155370335036063782),(22,614090803299794633977718489120),(23,569520125813064405312535650375),(25,76170997623370205348618379),(28,1035928528602734689),(29,9150666050926625734753),(31,8302012232499696214155),(32,41875712501564385193251513857276854327),(35,1035951072551059511),(36,351290667546263558),(37,9597706286),(38,1761313),(39,9597673518),(40,75264524637605816436211767),(41,1117019163707097185),(42,927820147581829167),(44,34457669766817254566592539),(45,5111781310923889784506926149091383),(46,8486511185786510819361),(47,74961665925839760250421337),(51,344406966280499190102234241971774301069367),(52,623997044287575776218175717431),(53,9335174029558597238898),(54,4362469408),(55,132504104542361),(56,1581239),(57,995394484165582994),(59,42041865998561921830248618553185820727),(63,85772108046369),(64,420),(67,3691397158),(71,9150666050928773619809),(73,8154442781860782784658),(74,1139543209829146679),(75,1139532211961094177),(76,626472924366146536767973965879),(77,8634112117636243841071),(79,7969934802677914607764),(81,85219869155383),(82,111838699127129623132520498),(83,41875712501564385193251499563155251255),(84,136903694753961),(85,74962034874184199735730190),(86,517964540790104090),(87,37783101309038718284652591),(90,8855473083357954695207),(91,9187307279764779434013),(92,136901748514995),(93,986401031759044747),(95,5132063719016052089473616945037426),(97,41875712499088807346135656964772282423),(99,8634062628076712517679),(100,8080637777418975797363),(101,9335169517162876846135),(102,70730646958599258543751206),(103,626472924403049029917168238768),(104,871582331249792817666055667744),(105,8338914727845095194738),(106,9187577556224219463794),(107,940948080690412007721328451637),(109,11806461178467112427545),(110,69521499588894111855689775),(113,71950834144088291674063033848939421714),(114,42041865998561619598793714895892144183),(120,1058469070687911991),(123,702641815480442913),(124,1134992874514612256),(125,100616656707630),(126,792727004248072238),(127,41875550185333850068399038789860319264),(129,5111783786804005248755623366443063),(130,11585595673032620728375),(131,9335110970919087186035),(132,1035920284480225327),(133,8486484177935997493335),(134,1035927981061693487),(137,1008912431885770798),(138,1053936882281431087),(140,36574175471412439178207279),(141,58491143576035345375303537775019221024),(142,1585320401323098144),(143,8539508527291192037313336746631223),(145,1139547609419292786),(149,284758549830683712087677796358),(150,13355924648405873598509),(153,1058470168655405131),(154,9187559536327413842035),(155,5111746610819134821233990375424032),(156,102815948431406),(157,623994323983093688972834766890),(159,58827831918639),(160,102815813951534),(161,1058448728715903022),(163,76473745632143375913828466),(164,70730241085224981237751855),(165,11476787246),(166,63145348291008883626212494923094515758),(168,479173070185680136428511368532915827367968),(169,1414190210337841178),(170,8892366527523834789912),(172,139101174177838),(173,1892398),(174,8043645193034236928064),(176,968387179918213167),(179,132506252402845),(180,1360113478899417126),(181,1360113478899417102),(182,747788327911460495553596801038),(183,309519466605546557306485162016),(184,522480784801194034),(185,100067437764751),(186,871585958027008451779867836448),(187,76473745587089785239273586),(188,106114751766574),(189,4464621029226963460152),(198,33070042834003736808864480862122179409753986678816),(199,864792845160382511),(200,128646820257830),(201,131954348826671),(202,9298275991629310205984),(204,1859630),(205,68312352552519121348214898),(208,4746653355894327899029282692218927),(210,9187491978484712587378),(213,846827157241300861127171514455),(215,34456378341592113233592338),(216,1053958323831988271),(217,9150422813657874776121),(218,132503701987442),(219,1139547610023633080),(220,8338910223695779127410),(221,1017931725567844466),(222,102816350888050),(223,344406966260219263633396683187700793925687),(224,124258908258418),(225,819754100241612915),(226,569508639911113083534466506799),(227,4169401059854355226653),(228,8486484144393913065499),(230,120409074057386),(233,940939013525975979599879561275),(234,9150593987285945368631),(235,842273195205484590),(236,517290349550174368700421426915617247027247),(237,8265105228602035347534),(240,1396146674501828646),(241,170428060852274),(242,6899902023371278147630),(243,170427993702438),(244,76170591763467142023053466),(246,123155503587415),(247,4612167953620597448730),(248,1121499123901980838),(251,299615947804099218073278840870),(255,37783396483986388672765985),(257,58488567355921001171205125268318715929),(259,9187564044321865908271),(260,292759817054060569),(261,517290348698313165347014245000251636719668),(263,63145672341579796291261952544129515560),(265,1116946040076558416),(266,8486331036855090610223),(267,544999332492271641),(270,62481221061005004897964556338986418231),(271,842266599142613106),(272,59487821159194543596866790298415980591),(273,106113409425454),(274,4464621016031213133857),(278,1121520014421336178),(279,9003065053097269018671),(281,819739804778512417),(282,172627285393450),(283,11438017253673533890607),(284,940939013525403961419945697309),(285,481917599077490714),(286,70729060223369592003510319),(289,39881383643388025501506792008601681967),(295,344406966260216787753318229531739108622450),(300,42041865998561921830248618553186132023),(301,1711506404450066524),(302,1053936882281472047),(303,14698094638),(306,1441218405574565920),(308,76169411027718040785748122),(309,562985691509047338),(310,74962256262174821302673463),(311,1441187618644942880),(312,104576695600647841765367834),(313,36271648864110448331882540),(314,65894353244757830843695246),(315,74962256289190363632361504),(317,175926222979120),(318,175926222979104),(319,175926222913568),(320,11806425149669825126432),(321,1139534415481421978),(323,10335903790),(324,463918595677020207),(332,105563586494497),(333,1008911879848075288),(335,1540279456911450119),(336,35737886392352),(338,747781978947830120094085111855),(339,1925166),(340,185597557046939349316323453992079411988132986163617847),(342,1585320401323032608),(343,37783359595007339110342688),(344,13892821131),(346,1010265470147132341388369911840),(347,113652235457531251960594505),(350,2535598340221989594370845293576240),(351,226503757791264),(352,1585320401323098192),(354,8338914727844826472562),(355,1049459124130234482),(356,1135044009322422387),(357,8633918497493259206703),(358,5839142982),(359,123151476981792),(360,7896044216647773003834),(362,10537230382),(365,188022394642502),(367,188022327492678),(368,188022394642514),(369,626472924366164547869290889416),(371,15052980063894223028256),(373,129207314800787),(374,76473745654661374050680946),(375,14698537099),(376,58491143595847221928563082456961048608),(377,579422134970316159343226077299),(378,7896134311184134504495),(380,1630361895557537869),(384,1139547609688113266),(385,11142698173774585708558),(386,1441283826516353056),(387,7018293144695921571928420030791706),(388,7505118023555179703296150748282930),(389,12987070831177165439005),(390,12550496302),(391,1267259846675989773774867999092570241781066406172963441319785806880823),(393,436892599731879950),(394,1504246261309030414),(395,7708108006273021775885082789634080),(397,896344759624742151614636867626),(398,32342566095827116572925966),(399,53332488683552),(400,3758546994),(401,413),(402,123709487784050),(404,9186996512698122297394),(407,12987070831176561827872),(409,623994323983012606580040876080),(411,544998782669348889),(412,614090803521191640591881420855),(413,8855473083357954768943),(414,1116998272919207993),(415,1080987620124246216),(416,9335174024062179360814),(418,83571004416032),(420,8486466127797655748697),(421,12987016787981905813536),(422,13892796462),(425,4362534960),(426,704545),(431,9335174018562608398450),(434,1121520566727778418),(435,856730678146176996341057290266),(436,120410953375858),(438,9799065646),(439,120410684416114),(440,2810220603309908574118997187653465000548876335),(441,114857251103395488465649742),(442,579421832738861276574572347418),(450,68727060914268),(453,136902151053358),(454,5132066194593862289307869608345714),(455,1396179110363324454),(458,481935193277063238),(461,114856808354507320143347802),(462,66528238829624),(463,432),(464,416),(465,428),(467,1441214007528063023),(468,37480722140570882396266543),(475,11843944725587562201120),(477,623994323614131779297501519904),(478,871584749913088770774127009824),(482,36271058496239748084465688),(484,166579770155046),(485,1441214007527989280),(489,9187519000632232583282),(490,1013429777355866269),(491,424),(499,4612203994514123972650),(500,28724166703),(501,1080992568866095151),(503,53330676473881),(508,53332220182560),(514,8854982126673315880992),(519,990912328102002771),(529,827014676889565655717609332750),(531,1837537373954220104),(532,1837521980522823709),(534,255041945181199821217651351566),(536,508960090113040416),(538,8523409193480704680050),(542,1751943688910684175),(543,1396151622304055321),(545,53332488618016),(547,36574175444400187866800160),(548,136905372737693),(550,136904298848413),(552,11437526317883374034969),(553,7140002459411986941418864359735375),(556,517972787932479526),(557,2535581007247682051848164851703840),(560,7708108006276379231926934898696224),(563,594278926599015239825683587153),(564,12765628834750780792858),(569,63779392733266),(570,436899747295928345),(571,436884901674221593),(572,35738087718944),(584,7261870236195257180381788319965222),(586,15436898419),(587,15705333875),(589,123155503390753),(591,311),(597,265742617739059226),(599,9298240005718076661856),(600,6567603902872359231514),(601,14429937710),(608,14698094734),(611,33853797224871843798065196),(613,33801262285463018925141288098260945719489842307104),(614,103371644061172647422779471),(616,134155586650226),(619,134155586912370),(620,5132066192176010650078611258933362),(621,134154512908402),(622,6125901788082387373775800200724527),(624,9150404799259365212192),(625,1008926725940297761),(626,37782879758955350617096239),(630,842271545871089778),(632,69521278336101100448047162),(642,7626800101776549316084055187292256),(645,8486511197880870289497),(646,9335174024612942643314),(648,563012083009585200),(649,626472924403049032116258603184),(650,76170591479711771149393952),(652,134705409581170),(666,124808731189362),(668,37783101264017565820608544),(670,9187519003931036016754),(671,1657386792527921200),(673,1657386792259289136),(675,7464550728467797809687260811755567),(676,14631510227),(679,7120708955069625876494),(680,5906292806),(681,886458763679773548575596142639),(684,1139532214645751841),(687,139104933027954),(688,134704335839346),(689,62480652945560966867165760774480781391),(691,9335174024612539990130),(693,126037084298727963754733594),(701,2535598340524442603861469882122289),(703,921139219441970303187357696050),(704,208915598770268),(705,136905641074802),(706,1711436585663037532),(707,9335133493865563725938),(708,76473745587108477003858034),(709,12986944724889504055321),(710,8855446074953323741216),(711,517972787932512298),(712,8486484171882576412759),(716,1080969471201837088),(718,1072090530805340806644144357408),(719,208915598835820),(720,208915598835804),(721,35737819152409),(722,986406529451376754),(723,74962256262181963698995232),(726,26391433527334),(730,463901001410535438),(732,9335169526510873321587),(735,3959767066),(736,1103499570611110003),(737,614085967374930066595136536608),(738,3579064714900986708000),(739,9298276030116244635762),(740,11142887295272188502030),(742,11142342363015744405542),(745,1139547610761887858),(746,1139547610560602313),(747,871584749913088801011032358944),(748,3579082729849721847878),(749,563013732679901276),(750,563003285842821152),(751,563009333223759931),(754,123155772538913),(756,11142297321521979711530),(757,563003285842837578),(758,213856219643910),(759,931005870987166365753912754266),(760,96718234826095207838384153),(761,213308745809960),(762,129205167079563),(764,224853617901608),(765,3449143),(766,4169450593402942259232),(768,3547451),(769,436884901942657053),(770,8080651302515938771098),(771,4464621008333423632416),(773,62126769430560),(774,63225878470682),(775,307045703955184262902547415072),(776,9335174029561080242357),(779,563003285641101341),(780,3187043),(783,1261583),(785,8855446081007952601120),(786,481935743771099215),(788,8855446079355061403737),(789,3547439),(790,106394770402113081544810528),(791,66527433523256),(793,1441220604597829664),(794,1396172513092231215),(795,1116946039740956704),(796,12322934001327489499150),(797,3547447),(798,563003285842886688),(799,124259646742642),(800,8855364999164914704442),(801,1053905538683166767),(802,508960090381549647),(803,1711436585998639196),(804,11806479192865622130736),(806,103371644007129452095668311),(807,123709823869115),(810,3547457),(811,8302030246898474532978),(812,3099395317538511470598),(814,222656742391880),(817,1121520566459342962),(818,1058448728984215667),(819,1139543211977154769),(820,66196141802114400809312288),(821,12618036865563303231567),(822,3383355),(823,4362534944),(824,1121528812863496361),(825,76473745605122327905419378),(826,3514703),(827,56630755123279),(828,123158188490785),(830,3383639),(831,8117553798412569755763),(833,8080637785666051260531),(834,3514711),(836,1414189110826254383),(837,13356005721448725102666),(838,1062978718233084019),(840,136902151110825),(841,3514715),(842,981902930294153331),(843,4243215057748501389391),(847,53174170686215824254681170998230212640),(848,76473745654661923538010226),(849,614087779435048035776272326681),(851,114859759342597481028821024),(852,9335174026812032729202),(856,3449191),(857,1121523864255864985),(858,139103322177693),(859,4132543599405718667321),(860,96723216163142775775952928),(862,3416427),(863,1121515066619011186),(864,8855365002463449587776),(865,9150449851754151673880),(866,896306371617738378730550288463),(868,11806479223652350337056),(869,3948067152569081397327),(871,12550856818),(872,1441187618846343200),(873,9335174026811630346354),(874,9187564034978970435768),(875,562985691509030944),(876,11142315338119445266446),(877,3449203),(878,113643491678320666228826199),(881,616564265231168433073143865382),(884,9150666047630171045977),(886,12986944727088460570656),(888,109412398870107956041179215),(889,12987052816778924843040),(891,940943845723931660218104897634),(894,9003029041347177382002),(895,8634062630277010899082),(897,37783396483980339681173563),(898,1017928976990388338),(918,1139547610090717298),(923,76170370280882236046180384),(929,103371201321342812893675584),(930,75264635318065312367788238),(932,123709756645515),(943,74961887183172657987985472),(946,76473745650164371560136818),(948,11806479192865622130720),(949,12987070831177367224352),(950,12987016787981637378080),(951,1053963273782313099),(952,1017933926738862194),(953,13893066891),(954,126458199212111),(955,9335174024612539981938),(956,139104395993307),(958,58827831894042),(982,11806925119050203201568),(988,8486466157489234174016),(997,7505070978810781986970028349177906),(1005,12765664862997775466522),(1027,123709018439833),(1030,13577312604387119996975),(1033,76473745654661923806494834),(1036,58827831894031),(1037,828762946549137454),(1038,72544035606949261717733408),(1039,9187564039927108395208),(1040,136905573990457),(1041,1121520564580032626),(1042,9150621011627119288416),(1044,8855274924974552252467),(1045,9150666047626010296409),(1046,139104395993304),(1047,12618090917005437362255),(1049,139103322112200),(1050,68727262290027),(1051,70730241089747271422132338),(1052,7121285479051029528691),(1053,1008911880117485601),(1054,12765709902292852490266),(1057,569514684465991779837639254030),(1058,7626800098753644282063944331755574),(1059,5030631862445970836595770831593519),(1060,5132029053672416166341365542256755),(1061,12618554794364931596367),(1062,508942495779250208),(1063,3481959),(1064,58830449360938),(1065,563003285104230429),(1069,8080367511959618904096),(1070,123158188458017),(1073,11806425149669892284448),(1075,126451555590243),(1077,11142315338119512449038),(1078,1085491220020142233),(1080,1139547610090455154),(1082,981870487184015392),(1083,132506251927705),(1084,70730425570698803507068954),(1085,123709823869082),(1086,106115288629401),(1087,123709018415257),(1089,1396148323769171987),(1091,3514721),(1092,279803768724178326555694850080),(1093,9187577554574884929689),(1094,886401642377635721902182555727),(1095,960732746783178471124440047654),(1099,76473745564587181741637746),(1100,1695790),(1101,950359589014364275),(1103,8634004010904221769771),(1104,9298276030114096889970),(1105,1099002568590942322),(1106,1139544861915750605),(1108,1581110),(1109,3099395317540793450536),(1110,8043645190834743615543),(1112,59487983428382150590640564383324520527),(1113,307045703955184262902547406880),(1115,139103322218696),(1117,3481903),(1118,554661820739554943554306703385),(1120,4612194984015663063088),(1121,123617277250579846629040160),(1122,123709286916303),(1123,5030631863655118179298559530901591),(1124,14698111110),(1125,1666466566462398562),(1126,111829881547431942942285874),(1127,50031738830877),(1128,83571004416057),(1129,3449175),(1131,1837517581872365639),(1132,63225878478903),(1133,63228026224727),(1134,3416445),(1135,9150593972441799458873),(1137,9298280541962477576307),(1144,842267148361449518),(1145,12550627462),(1146,463918595677175822),(1148,13872496542762007986201),(1149,8043645193032022056987),(1150,3416411),(1151,8634112156672665083962),(1152,75264118786712700137881800),(1153,9335174030110500782264),(1154,8634112154473641828406),(1155,1121528812863414441),(1156,1139547610493419634),(1157,9298212941231439978587),(1158,70730646787462470421659686),(1159,9298280536463375671411),(1160,91277847448039477437923375),(1162,11878801440),(1165,8486484121853924925523),(1166,886401642377635721902182293551),(1167,517972784979550255),(1169,8634112177563386011744),(1170,3481969),(1171,14698127495),(1172,1135030266030686301),(1174,1499200),(1176,7342856270845887814182767992504394),(1179,139103322112157),(1181,3758546982),(1182,131956429406289),(1184,14429536390),(1185,1761418),(1188,111834272426527463511351346),(1189,4868357718849940979076955531296800),(1190,1139539363686473843),(1191,235851150450770),(1192,106115355795602),(1194,61481845719324408449308839558192717922),(1196,131945757794336),(1197,1499274),(1198,111225787599529898595065903),(1199,108203325476538537428508710),(1200,76171477238713925323776114),(1203,120960977617083),(1204,139104932864207),(1205,131954280620064),(1206,13208332681418425950255),(1208,109411771653779054783848495),(1210,136351656189984),(1211,103370241811388768558039104),(1212,7018268385895135562577349572223002),(1213,11476877451),(1214,15906685155),(1218,34154552728568326877610009),(1219,1135041810835865715),(1221,3481963),(1222,7018293146509753131294524483231770),(1223,1121520564311597170),(1224,10268786822),(1225,1253514),(1227,123160134025248),(1228,9187559533578634772561),(1229,8338910223695174844530),(1231,136904298914000),(1232,131945757810735),(1233,114857251103395489673642076),(1234,8486475169637500330190),(1235,9335174026812368273522),(1236,7342856270845887706032054364495914),(1237,14020088508102268952667),(1238,34760565381070958293868591),(1239,13577366650333239574576),(1240,8486511163792654278743),(1242,15101264077),(1243,136904298930380),(1246,132506252435609),(1247,123709890977992),(1248,8634112154473641590831),(1249,136905372737755),(1250,8634112159971199967296),(1252,12618117938603604238415),(1255,9335151511563212128460),(1256,990912328974418034),(1257,1499160),(1258,359),(1259,1117016417008984216),(1261,1540297598853234713),(1264,17833685210871661313736710),(1265,16645005533),(1266,172627285393419),(1267,1139534415481356442),(1270,97024377391585950889074720),(1271,132506252378321),(1272,837770698042949747),(1274,103372308143979643743690822),(1276,136352328237113),(1278,9187537010630480781426),(1279,15101296841),(1280,139104060383445),(1281,846825948758500339643409162319),(1282,9150512885651294593079),(1283,76473745587107379573063794),(1285,9298280537012527595635),(1286,6899902032168378056819),(1287,61151627521332319459823603763085172768),(1288,1135043461982658740),(1289,120410617782426),(1290,69519949787682791498457147),(1292,1080970025790406703),(1293,9335174016363585175666),(1294,1008920128870621217),(1296,1121513417552896114),(1297,9298276038360434098290),(1299,13356005718149585920045),(1301,9150512885652033036366),(1303,123709622419609),(1304,13577312604388663763017),(1305,14698127502),(1306,109412029908202684592807978),(1307,57493532858407334707833202927762669594),(1308,492770742851743850281249112283767907377248),(1310,12987052816778052313120),(1311,1080987620392681676),(1314,11585073251074577981487),(1315,11585393011049389023279),(1316,113812407009335),(1317,108203325485551235583762470),(1318,61479310120983582144144381721146966065),(1320,7261682063566002567025611843829807),(1321,58827831894054),(1322,124526480408516941180502096),(1323,113809990762630),(1324,8486475169637500305608),(1326,111225344855148633803726895),(1329,8117553800061971415155),(1335,15101288605),(1351,1058466323049701515),(1352,131955691233486),(1358,15101239504),(1359,1139544861982859464),(1361,100949475365906288218857546),(1362,12013617286),(1369,26297235985448724523532298),(1370,120956816359563),(1375,8117522241875204046988),(1388,136902151184556),(1397,111225787599529900205940815),(1408,13355929156955920621615),(1409,106114684625049),(1413,1630361895557636173),(1425,132506252443860),(1432,132506252443863),(1434,1666466566462398514),(1438,14429601930),(1439,16980074664),(1445,12987070831177098764368),(1446,136903761952921),(1447,136902151110809),(1451,1139547610493149365),(1460,842273747645841542),(1467,995415378779332754),(1472,9335174029561080512725),(1479,1121530463204868153),(1483,1842034374364004401),(1484,13208413748962376736809),(1485,777460801234050365134383431720),(1486,121510599155912),(1492,205064556347464),(1496,1121523315305160857),(1505,139104932864208),(1511,12953542824),(1520,117659959230603),(1529,1747432393037717551),(1530,123709890822301),(1531,1819489987075645487),(1532,120410617757883),(1533,102816485294234),(1534,981904030141407378),(1536,12550643854),(1538,67707852753721205614714937),(1543,842273747042099354),(1553,9150666050929376960608),(1556,1135039063399309484),(1560,11437499272096421175334),(1563,139102919409821),(1566,8486511180284925698087),(1567,10268852362),(1568,1414162722278776874),(1577,120960977551547),(1580,1135026963334570077),(1582,9150287705671201398812),(1583,1008891537675518010),(1584,9150566928848098377817),(1592,1121530463204679852),(1596,1974499),(1601,8486321976872633163830),(1602,128657558978707),(1605,1135030815786868892),(1616,1085491220020134100),(1622,12282118282),(1623,131954280636463),(1625,1117015867252736089),(1626,1711436585461702748),(1628,1121520016770400409),(1629,136904298659993),(1631,7896134288640320413774),(1635,8597218685024632193230),(1636,8634085150470546735193),(1639,132506252288153),(1641,9298167934925336166493),(1642,297137346941367964621597106216),(1643,8855364996965891448886),(1648,1008925627905581208),(1650,1117027411990945979),(1651,12765583798204147130397),(1652,120406858768467),(1654,1974318),(1658,9298194954321929101383),(1661,9298276032309361516649),(1666,103371422700298190545748056),(1673,13355924648408021327914),(1689,12618117945200271351833),(1690,136903225057464),(1699,1396179110363332663),(1702,8486430115490425069607),(1705,126456051392551),(1707,128646820257835),(1709,136905372475561),(1711,8633913996085943459883),(1713,85772108308513),(1722,1121523315305357481),(1727,792357796103220073476047437872),(1735,6863017558368784269427),(1736,37783396502000237560561704),(1745,37782510950181812616658984),(1750,9335174019114847150233),(1761,136904298856605),(1763,61479310120983581885907971940762877992),(1769,309514329703889416103032922159),(1783,138553095626845),(1784,29319735037954830299922472),(1785,108202661326189092844003375),(1790,131955220553809),(1795,75264635291046463315312792),(1796,83567246254135),(1797,100065759207481),(1798,74962256266689967145156760),(1804,136343804387383),(1805,100615851303058),(1817,9187564034979037544632),(1823,113643491624268673533354039),(1824,13208332681419566997542),(1831,1824007880823758854),(1861,9298239962829606887517),(1878,9298212957725321977899),(1894,130873009199320292917641263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ea0cdc0750335 0x754023826d0a56 0x1c8406587130262 0x11a065c11301e2) (w 0x147c06541d58a56 0x1bd40e940cb808e 0x1c4c1d088fd0646 0x9b6390839f0c02)) (q (w 0xc540c282fb19a9 0x2bac31c8b4b196a 0x1e8c3cb86410666 0x1654390879d0f52) (w 0x1b3434c80470a3e 0xe8c33a83230dea 0x44c07883550196 0x2d3c1194185801e))) (q (q (w 0x6142e4817d190a 0x2cc021826103aa 0xe7c31580711466 0x3c08980f10196) (w 0x1c84523806a830b 0xe7c30080470a3e 0xbee08980f10196 0x1e8c3a6842f1969)) (q (w 0x2d3a18ac79d0f52 0xe7c3158d63054a 0xbec18a8c850e3a 0x147c390818503aa) (w 0x32c19186f5008e 0x616007811301e2 0x1e6c3d489ab0f45 0x206443542a58f3a)))) (q (q (q (w 0xe7c3158b4f02fa 0x37bc0f682c085f7 0x4c409d893d05f6 0x1c8413081d5054a) (w 0x1bd434c80470a3e 0x44c07880cb0646 0x4ee0c2800f06aa 0x1ac4948d631345)) (q (w 0x1c843898a4505f6 0xc8c37a80470a3e 0x3c4065839f0c02 0x4ec0c2800f0226) (w 0xce2007c0710e22 0x134007879f037e 0xaa438f4047801a 0x2fc1308a4902b2))) (q (q (w 0x3c006804d00ee 0x3c612c800e8197 0x9d40e480430a9d 0x11c07882a90227) (w 0x1dc05f82611492 0x32c007800d009a 0x11c061800e808f 0x1dc005800e80ef)) (q (w 0x149428e8a49008e 0x14404c81028017 0x2e0058525001e 0x161c1278261061d) (w 0xc8c3738a4901ca 0x2c1d186930d0a 0x341aa804d001e 0x2541308112808f))))) (q (q (q (q (w 0xeb40338ced0f3e 0x29240238779105a 0xd54026800f0016 0x364410b4047801a) (w 0x3bc0aa85030772 0x294c11c89711a26 0x1f143f188030262 0x33b43cf88010ff6)) (q (w 0x11b402d8041014e 0x1a4c19186f51492 0x1af41cf86010746 0xd54007800b0742) (w 0x12aa006c047001a 0x21ec020c1910142 0x2c006843902b6 0x32023c713001e))) (q (q (w 0x2914390405b82b6 0x2c1cf860100b6 0x67c2fc40678e26 0x1ab4727823b02a6) (w 0x25c4689848d0d56 0x1c5c39081310e36 0x29240c880f301de 0xe8435e839f0c02)) (q (w 0x56c02387130932 0x11e005800d00ce 0x278203bc00b0e41 0xc6c09f814f05ba) (w 0x2284243826710a2 0x11c1d086bd0326 0x2924642895114de 0x294c07780f30262)))) (q (q (q (w 0x56c389800b00ee 0x256033800f001a 0x66c38d84871351 0x1af4524807d0262) (w 0x25403380470742 0x1c4c02d800b00ee 0xf5401f8480814f 0x28417a81610002)) (q (w 0x1dc05381d30efa 0x1c4c033809500b6 0x1a4c19186f51492 0x3c1cf86010746) (w 0x4598403f808e 0x3428f803e808f 0x41419487e4801b 0x1c6430087130352))) (q (q (w 0x1ac4a68135073e 0x3c0058a490132 0xbd40ad403f801a 0x9409a860d0142) (w 0x14f402082f480b7 0x2c524805b02b6 0x94389803f00d2 0x412005c00f001a)) (q (w 0x16fa020c39f0c02 0x16e09882f50142 0x1a4c19186f50299 0x16c1cf86010746) (w 0x1dc0128041034a 0xfc03487130016 0x2e006800f1492 0x3c005851f00a1)))))) (q (q (q (q (q (w 0x1c54005c8a9001a 0x4a40c08168801b 0x12e41cf81f70c56 0x7f4337400f81ea) (w 0x1edc0ff87bc807f 0x10600587b30f62 0x38a028c1dd12e9 0x123c4b6405b9106)) (q (w 0x1a607a893a80cf 0xae416d406b83fa 0x5fc0358077898e 0xe741a986850af2) (w 0x7f41d983a30c5e 0x2663dc8976812b 0x3d41cf863b071d 0x1e543d987b7001e))) (q (q (w 0x32bc1a9400f8016 0x137c00781fd0016 0x3e393851d054e 0x16dc2d98b35198d) (w 0x98c35f8a1a814f 0x1b4c3398000817f 0x32e07a81e68187 0x6a406540e39b8e)) (q (w 0x18ec00587950f66 0x3be30580e5873e 0x3bc05a882903cd 0x3be1cf863b03ba) (w 0x2c3d982890f55 0x40e11087fc81e3 0x30c38c80f10c16 0x149c07786a9090e)))) (q (q (q (w 0xa9c04086b103ba 0x4a46e34105801e 0x4cc5514113846a 0xe3c3ce879714ba) (w 0x125407a85e9024e 0x7d40894133830e 0x1e7c0d483a703f2 0x3c2ca84df0266)) (q (w 0x30c2089c3550b76 0x16e05a87c900b6 0x77407281130f46 0x18ac19186cd0c96) (w 0x19d41cf86010c76 0xa9c04086db0746 0x12205ac527020a 0x1e5c15180291106))) (q (q (w 0x37cc4b685b50bd2 0xe7c31d862b01ea 0xa61aa80810d62 0x13ec05f8dad0ba5) (w 0x1743e28a5d0936 0x2c0c380290fde 0xd5407883230d9a 0x3c0ee86a9090e)) (q (w 0x2d435484870206 0x1ac408283550a4e 0x3c0ee82a70102 0xa9c005896a8053) (w 0x2fe30587a2816b 0x38a053c3cf014d 0x7e40fa82350252 0x16c071c1a9074e))))) (q (q (q (q (w 0x2d438989690e2a 0x165426f81dd0016 0xc8c32580290b76 0x1b6c1cf86010c76) (w 0x16e00782a70102 0x26dc3b285d51211 0xa402d855f114a 0x3941534029801e)) (q (w 0x192c071881080b7 0xe7c300863b0646 0x292072c0810db6 0x17cc2f686ad06b6) (w 0x7d407a80f30bf2 0x4a419081e703f2 0x6a4072826b13ca 0x180436d805b0e26))) (q (q (w 0xa9c1cf80810c76 0x165426f80b506aa 0x1c2a007c029001e 0x17743d740298b46) (w 0x19a02dc7bd0d82 0x223c02486190022 0x9e42f485b5025e 0x18ac07a88831276)) (q (w 0x204358839f0c76 0x1c7c1aa84df0512 0x3c0068713054e 0xc5c31e400f816a) (w 0xc8c37a864b0832 0x2d345108e328023 0x3e28e800e8093 0x1ad2033c2d51325)))) (q (q (q (w 0x8c24040a5820e 0x3a011c0a5020e 0x16c3d8400f8a4a 0x29614682e280b7) (w 0xc2205aca311b45 0x1b044e284430826 0x39604086db0f62 0x20243e38a0f0ff5)) (q (w 0x1b3434c87f1100a 0x28c20540f18646 0x20436d855b069e 0x285440040f38352) (w 0x104c2c686b88207 0x3c4081848901e6 0x16ec191864b03ba 0x1c4c0d4889901ca))) (q (q (w 0x351a082c00b001e 0x1974370857f0396 0x110c18f82f90576 0x155c079837f0826) (w 0x1af41cf863b0ab6 0x20436d81a90742 0x3ce43385950b76 0x1eb423c81f51499)) (q (w 0x1c8407987f31246 0x2c07281050b2a 0x1b6c0d483230c96 0x22642dd800f0102) (w 0xa5c1ca40e58e26 0x166c0fd87eb078a 0x4c3b6833511b2 0x156c1bf83230d32))))))) (q (q (q (q (q (q (w 0x6a404086db0aae 0x12241d086bd1616 0x231a009c1dd0206 0x22aa009c013088e) (w 0x2e642b98a3d025a 0x4c407806d0f92 0xc8c34c858d1616 0xdfc1d086bd0d62)) (q (w 0x40c24485570ab6 0x6a404086db03ba 0x4c46f88d88027 0x1d6a009c1dd01e2) (w 0x168c0e3873f00ce 0x3c63f888050fca 0x1b6c3e586230e89 0xec45d440f38102))) (q (q (w 0x1d140fa87190afe 0xd2c1d68b0b11b2 0xdfc2b780f30eda 0x12242ad8557069e) (w 0xe8435e83230d32 0x165404086db0352 0xe5420a88d681e7 0xcd41a58b970dda)) (q (w 0x1f1415f87e303ea 0x1a6407988d9103a 0x1ff2079c0f10646 0xe8435e86b10996) (w 0x1d12082c0810db6 0xd3c2b788d9180a 0x23342ad85570e32 0x3cc3f787e11246)))) (q (q (q (w 0x4c2ca80f1020a 0x16ec44c80e50e2a 0x20436d81dd0016 0x4e38981a9001e) (w 0x156c1698413081d 0x2714345834b01cb 0x1ef43db87ab0f6a 0x1b6c19186990f62)) (q (w 0x3c61d086bd0102 0x1ca4081821d0e4d 0xc8c37381dd1c32 0x20436d839f0c76) (w 0xeb441088d881e7 0x15bc19186990eda 0x20436d84890aae 0x15d405a41038352))) (q (q (w 0x1f3c51384fd0a72 0x1b3424485570206 0x1b6c0d483a10d7a 0xc8c32582810102) (w 0x2bac0c48272816b 0x1f1440182bf03ea 0x1b3405a88d9103a 0x2d62ca81370646)) (q (w 0x1ff4408818d00d9 0xc8c32580f3016a 0x3c409b83a10d7a 0x2c0d480a31132) (w 0x2d6389800f0026 0x248c49880e50bbd 0x3c405a84af0ff2 0x1b6c00580a31132))))) (q (q (q (q (w 0x3c1d086bd0102 0x2d600987130352 0x3fc2d180670e8d 0x39600781370f9e) (w 0x16c0728def0a71 0x4c00580b51132 0x2d444c83bb0e26 0x16c09b8a390026)) (q (w 0x1c4c00980b51132 0x3c1d086bd0016 0x32141b684e28027 0x28e05180d880b7) (w 0x28c021893d0845 0x1b6c1d186750f96 0x16c0d4804d0102 0x2c00987131132))) (q (q (w 0x386446c4013801e 0x1c5412f802880b7 0xf3c3a240a38016 0x3960078720816b) (w 0x7cc45684b71115 0x233414e88d90942 0x15bc05a87190f96 0x12242ad8557069e)) (q (w 0x6a404086db0d62 0x246c2098624816b 0x1cf438c83e30902 0x1f8c0f981fb014e) (w 0x14405a88d90f8a 0x6a404086db01ca 0x28c38988990e2a 0x28e005800f0026)))) (q (q (q (w 0x1eac3d786c50f69 0x29e3d987bd0f6e 0x226427881a91291 0x3c04086db129a) (w 0x4e05183550026 0x2c389805b0e29 0x1c8415e872880b7 0x1c8c6a3827903ea)) (q (w 0xe7c31d805b0b2a 0x28c00987130e2a 0x2c02009c00b001e 0x271452889110a6e) (w 0x7743d987b70f6a 0x28e0d4813e80b7 0x1e5205ac0ef0025 0xe7c315800b00b6))) (q (q (w 0xe8435e80810d62 0x1e8a02dc013001e 0x4c00781dd0342 0x38c0fe863481cb) (w 0xc8c32588050ff6 0x1b6c1cf86010c76 0x16c009800f0102 0x2d41aa80e50b76)) (q (w 0x2d41aa80e50146 0xcac3cb40b58026 0xb4c18c832d0086 0x1a2c4ae816d0526) (w 0x1e8c3d480f512da 0x1b343cf88ff0f42 0x1ac41cf862b0646 0x3c1d086bd0102)))))) (q (q (q (q (q (w 0x16e05a805b0026 0x6a405180cb0ff5 0xe7c31d801300b6 0x23ec1ba4013801e) (w 0x4e0ad801280b7 0x28e1b6807510b9 0x190a05ac405101d 0x4e0098713001e)) (q (w 0x32e43881cf02ed 0x1d3a071c01303ba 0x1ebc1a7806719ce 0xf0c06987050e66) (w 0x1eec459860f0e32 0x16ec00587b30f62 0xfe01f880881cb 0xe8c349805101c9))) (q (q (w 0x4c38981dd0926 0x1372028c723001e 0x1c54303803f030e 0x144007839f0c56) (w 0x2d43db403f8016 0xfe0058051007e 0x1eec44c89c90f55 0xd5400587b30f62)) (q (w 0x17436e850480a3 0x266c2688a330ade 0x4c0fe8321033a 0x13419186e70926) (w 0xe8c342805106aa 0x28c06c8061001e 0xfc393800b03ba 0x7f41d3403f8e46)))) (q (q (q (w 0x1c540c384dd00bb 0xe7c31583230c96 0x3c390803f0016 0x1edc035880e816b) (w 0x2c01f80b50ffa 0x192c0fe86d0807f 0x1c4c00687270646 0x396305800c816b)) (q (w 0x17201fc15b007d 0x1c52077c3230c96 0x1c9c191864b00ba 0xfe391800b007e) (w 0x176071815b0925 0x3ce01f80f1801e 0xfc071852b0925 0x159c3d740ff801e))) (q (q (w 0x1eac32282d9075a 0x16b2081c7b70f62 0x40c1d4827b03be 0x104c344819f01fe) (w 0x2c0427d82fd0ba6 0x214432586010d7a 0x4c4191839f0742 0x121c24980f30e42)) (q (w 0x2c2dd803f01c6 0xfe3898013001e 0x3ce3de81d90f75 0x266c26080b31075) (w 0x36403081e3033a 0x124c0288e190146 0xe7c31d804d0026 0x2c05a83a30d0a))))) (q (q (q (q (w 0x1eea028c15b001e 0x2d401f800b0082 0x61c27288028083 0x203a030c72702f6) (w 0x1c4c0308811012a 0x20942a340619c32 0xd5402080610fe6 0xc8c36680b50e42)) (q (w 0x2c007803f00a2 0x18607987b68083 0x18404ac0ef0e4d 0xe8435e80410932) (w 0x14419186cd0dea 0x1c4c01f800f0e42 0x1da077c00b0026 0x13946208e3f02fe))) (q (q (w 0x3bc408880f0dd2 0x1a140988355009a 0x18430086e707d2 0xe8435e80410932) (w 0x1c8419186cd0dea 0xe7c0098713016a 0x144005800f007e 0x1fcc05787f880ef)) (q (w 0x10424c806100ee 0xe8436686f50d7a 0x2c39080510646 0x3c01f87130026) (w 0x14601f87288083 0x1c8c2ca82af0e41 0x3402880130082 0x26842724061801e)))) (q (q (q (w 0x2be408880500ef 0xc82077c0670ec5 0x144413c857b033e 0x1c8c27e838508e2) (w 0x38406f829b01de 0x14206fc71d0e42 0x3406f872100ee 0x4c38980410b2a)) (q (w 0x184007803f0016 0x1064a783a2807f 0x146007805d0169 0x168c39f82af0e81) (w 0x19bc0f98cb880bb 0x174394406187c6 0x144006803f00c2 0x4c05a8595001e))) (q (q (w 0x1c5a028c00d12b2 0x1761aa871f0d96 0x174196887f1065 0x56c12f871b0e42) (w 0x383422789fe80c3 0x18403bc04d00fe 0xfc44c80f1001a 0x82a030c051001e)) (q (w 0x1c5c38682250866 0xe1441a80d7070e 0x1c8444c80670e52 0x1b34325800d0e4e) (w 0x14419186f50dce 0x1c0a06bc00f00c2 0x383451f82b30826 0x35c44c872913ae)))))))) (q (q (q (q (q (q (q (w 0x1c9c389804d007e 0x1c8c0308051001a 0x1ca41c2872081af 0x37e1f184810826) (w 0xc8427e819f0af5 0xc8c32587210c92 0x7ec4d7873e81df 0x370c19680ef04f2)) (q (w 0x1c4c06f807f0e52 0x4c06b8595007e 0x14419186cd001a 0x146391800f00c2) (w 0x18602880950019 0x20341ef84fb153d 0x2f0c249832d0a1a 0x4c03080e30abe))) (q (q (w 0xfc19186cd001a 0x4e391800f00a2 0x61c39484e50e41 0x14400780130e26) (w 0x3400980af001a 0x4e007871300a2 0x10f436c403f99da 0x4fc5f981a703be)) (q (w 0x7d41cf862b00da 0x34035871e80a3 0x1c9c009851f007e 0x1ae40982ec80c3) (w 0xfc389800f0135 0x77424980cb012b 0x4c28f8061001e 0x26e1e7890280c3)))) (q (q (q (w 0xb9a057c0610e51 0x1f1c2fc832f056a 0xe8c34286990fe2 0x7d436b818302fe) (w 0x35e191864b0ed2 0x1f0c2b782b50b41 0x6742fc805109a2 0x1c6429080d7027e)) (q (w 0x1a6424981dd01a6 0x25400983a30d0a 0x1b5c0c1817f0dea 0x2bc3b481f5007e) (w 0x1c4c00783230c96 0x443f24095801a 0x443e040d38fe2 0x148406980510f86))) (q (q (w 0x2d40578769012a 0x3c191864b0026 0x146006803f0e26 0x25600989bd0e15) (w 0x254390844903a5 0x3402880b50b46 0xc8c37a80130e26 0xe8c349839f0c02)) (q (w 0x24ea028c00f00c2 0x200c48880f504f2 0x9e4034871e812b 0x1c4c01f809509ca) (w 0xe7c3158721001a 0x3e028800f00c2 0x3a01fc05d0e35 0x1c44007c0130a3e))))) (q (q (q (q (w 0x14614780a48027 0x11e202ec8d11099 0x6ca030c80f030e 0x1a63d1884d00f6) (w 0x1743a0820d0b31 0x2264006807b0016 0x4c03480610026 0xa6202ec00d1132)) (q (w 0x22404180090562 0x4c005805d00f6 0x36c386405d8a42 0x295a030c3230c96) (w 0x1a604486790106 0xc0204ac0bf1131 0x202a052cbfd16ee 0xed43a140af81a6))) (q (q (w 0x2fe0658792816b 0xc1204ac0950019 0x3444c866d0c96 0x32ea04ac521012a) (w 0x113403f80cb8436 0x3c3888069125a 0x176005805d012a 0xb2034c15b011d)) (q (w 0x4c034871900ba 0xb419a8636805b 0x1c8c00980690e32 0x1a6169867e805b) (w 0x26c2047c07b197d 0x214c0a8875900ce 0xfe404787290bba 0xe8c33a83230d32)))) (q (q (q (w 0x25602e893c80cf 0xfe2069c08d0025 0x4c49e805d011e 0x1ce2047c05d01a6) (w 0x142c3658aa300d2 0x56c5c0807b1992 0xcd438c83a30cea 0x230c2134069875a)) (q (w 0x1a403387291182 0xd2c2c583b10826 0x1a6404783350862 0x34c38c815b0646) (w 0xb4006805d054e 0xb638e87230026 0x1a602e889f0f2d 0x10c41da807b0e65))) (q (q (w 0x4c02e800b0f56 0xb430580d30e32 0xea016c71d0e46 0x23e0ad80130112) (w 0x35e1c68e0706bd 0x124c268807b03d6 0x36e153855f0c22 0xeb4394869f0e25)) (q (w 0x25432583f900ce 0x17438c800d0646 0x34c009808f01b6 0x1c8c072815b005a) (w 0x17438b402d8e3a 0x19c446872080cf 0x1c9c1eb884f054e 0x28ac326408f8e3e)))))) (q (q (q (q (q (w 0xd2426640958f82 0x27d404a829d1406 0x34c047871881b7 0x232c4e7408f8e46) (w 0xa2c23f82c9134a 0x20436d83cf12aa 0x10e4230879281bf 0x37c32586f50826)) (q (w 0x1e043bf89050cda 0x2c1e7808d054e 0xb4047805d001e 0x21243a4895a81bf) (w 0x14602e82a700a2 0x1ca425d8537041d 0x12240c581890942 0xa74028872100da))) (q (q (w 0x4c153800d00ce 0x262c4278719005a 0x37c19186f507ae 0x19a028c71f011e) (w 0x4c04687191096 0x1c7c02883a30d0a 0x10e42c440518e46 0x37e2c38a06811f)) (q (w 0x38e39082af0e51 0x1c9c2b183b913a5 0xe8c03386e70d0a 0xa9c38c84930646) (w 0x1c7c02880d30026 0x252c05f40ef8e46 0x2fe2ca800f0016 0x29bc04780e30019)))) (q (q (q (w 0x1c8c0cc82a70b2a 0x3bc1538199017e 0x32b2047c051005a 0x24a05fc08305aa) (w 0x161c2c480df0376 0x9b415384930682 0x14401682a7017e 0x3bc02e8013011e)) (q (w 0x56c00687230c16 0x2172016c72301ca 0x1c44005805180f6 0x24e007802d011f) (w 0x202439f820d1afd 0x8e011807681c7 0x34072c07b00fd 0x3c38880bf01df))) (q (q (w 0x1ec38840f1805a 0x234432440f3801e 0x1c4c39380f30e52 0x1da07fc3230c96) (w 0x1c44006805d00f6 0x32bc07f800f005a 0x24c078800d0016 0x7cc76680e28127)) (q (w 0xc8c1cf83530c96 0x3c6007808e81c7 0x2fd41888e1b157d 0x20c0658d35068e) (w 0x1c4207fcdc31522 0x32081c00f017e 0x7cc0058caf04f6 0x3c4007871101fe))))) (q (q (q (q (w 0x24c01683230c96 0x32c14c810300ba 0x1c44005809301e2 0x191a016c00f005a) (w 0x24e36b86c91ba6 0x22f2081cced0059 0x8141d441058ae2 0x1d2c3688603020f)) (q (w 0xbf41698787186e 0x357c58084eb146a 0x1e4c28e89050f1a 0x1bd44c58a3d0126) (w 0x19b41eb864b0d32 0x1e243c1878b0f22 0x3c00587810efe 0xb2049c05d005a))) (q (q (w 0x41c23c41138a3a 0x1ec43ce85bb0f5a 0xdf432e41078016 0x16842aa82b717ee) (w 0x1fe448f85710dae 0x4c427582d7020e 0x1fbc49187f11602 0x1e743d887c30fee)) (q (w 0x1bd4373864b0016 0xf5c4c5884f0646 0x41e02e80810db6 0x4a639380890071) (w 0x40c0498113020e 0x41e28f802c8127 0xdc30240938126 0x2c8c24089270012)))) (q (q (q (w 0x2cc0418a330906 0x32096c02d0876 0x24c01689bd068a 0xee434b412f8e4e) (w 0x1eac3d787b30e66 0x21dc1a2805d0016 0x4c0468719005a 0x274a099c12f0126)) (q (w 0x4cc006871300c2 0x34cc39941338026 0xe4c55a41378f5e 0x4da09dc6b51646) (w 0x21dc0b38719068a 0xe8c342802d0016 0x1c32049c093025e 0x1c8209bc71b119e))) (q (q (w 0x1c4c09b81310a4a 0x4bc08181330126 0x3c04780938e4e 0x133414e8348811f) (w 0x1cd204ac09513ea 0x6b4210841d1566 0x17bc0b885a11a66 0x27d402e800b0ae2)) (q (w 0x2c2ac813a825f 0x4ba099c02d10ee 0xc8c34286e70dea 0x4cc394800b07d2) (w 0x2240048713004e 0x21dc0418355009a 0x1c44047812d005a 0x1c9c081800f0126))))))) (q (q (q (q (q (q (w 0x2c0798298804f 0x1cf2013c0270126 0x23e39a8739105e 0x1c6403381ed0ee9) (w 0x112403d851f011a 0x19e0098027005a 0x174005805b0f29 0x8540e881c480b7)) (q (w 0x24e01689070b66 0x3ce20880650d05 0x163c17e81a30751 0x180c2448b01027e) (w 0x1f143a887c700d2 0xf5c4c587970f86 0x58c2c7406980ba 0x3cc0f982d30542))) (q (q (w 0x2245ab88c91b1e 0x243425080ed096e 0x1e7c47f87a1053a 0x3ce38c83d7109e) (w 0xd6c1be80450cb1 0x17e2022c66b11ea 0x4fc0c1817f0346 0x1d643fd842900da)) (q (w 0x298c169829f008a 0xfe420982ff0662 0x1c641d18685063e 0x248c7204045875a) (w 0x27c407680450fde 0x3cc33781f30126 0xf5c42785bb00d2 0x11638c8113001a)))) (q (q (q (w 0x1f0c3a886170f9d 0x200c10187ee80d3 0x1a403d86770e7a 0x5fc0f98093075a) (w 0x114036866f0306 0xc8c34c80d30e32 0x40c009800d00ba 0x24a022c02700ce)) (q (w 0x19ba069c05d0216 0x1c6406980f383e6 0x40c0068045011a 0xb2022c013004e) (w 0x11602280271386 0x16e016851d00b5 0x234069c10b0e31 0x42e02e80450026))) (q (q (w 0x16c08580f30125 0x40c0228013011a 0x16a022c02700ce 0x3c406589c300fe) (w 0x9c0098045009a 0xb428f8067005a 0x11642d8718804f 0x16e38e81290025)) (q (w 0x3438980610e15 0x16c4de8a6f0e4e 0x199c35a4061805a 0xd143934067926e) (w 0x16c43b800d0127 0x4c409b405b805a 0x16c08187130e42 0x41c016851d00c2))))) (q (q (q (q (w 0x23e2030c0f100b7 0x5fc0d7870b0af2 0x38c02b82790306 0x1b9c393826b0efa) (w 0x1c441aa800b0646 0x1ca43908131001e 0x2fc00680670e26 0x1c44030851d10ee)) (q (w 0xb4013800f00b6 0x3c02d871101de 0x11d4674866a8017 0x1e5c39882d10f3e) (w 0x1a1438c805d0f3a 0x86426c40578746 0x16e4c7844506be 0x3c3948d5702dd))) (q (q (w 0x15c67680f10a3a 0x2cc03d805b001a 0xb463c851f011a 0x16e013800b0026) (w 0x100444b821b00ad 0x342c4872d0882 0xb428f8c79011a 0x16c013800b0026)) (q (w 0x5fc3538df080af 0x10bc30b832f0222 0x15c3d4866f00da 0x3c43ce87970e9a) (w 0x23438c8ced001a 0x1bd434c864b00ba 0x16c01680130646 0x225c0f986d080af)))) (q (q (q (w 0x3407885890882 0xc8c3258c79011a 0x2c01680270026 0x1672030c05700b6) (w 0x9c28e800f1d5a 0x19e00680f1005a 0x4c43f880b70eb5 0x7cc0bf806702de)) (q (w 0x15c030866f00da 0x1474007839f00b6 0x9c676800d01e2 0x1ca202bc02d0016) (w 0x1ac38d871d0022 0xb402b800d01e2 0x46005802700ba 0x1ca202dc0a50e59))) (q (q (w 0x16c057813102de 0x3c24987130022 0x15c00680f10a3a 0x20c013802d0016) (w 0xb428f80130206 0x18040988b9a8023 0xe7c390811102fe 0x1c4c072866f00da)) (q (w 0x4c28e800d001e 0x4422480270206 0x8c4005c02d0016 0x79444d86fe801b) (w 0x3e0058bfb048a 0x2a008c2470015 0x514005401384a2 0xb6276800a804f)))))) (q (q (q (q (q (w 0x2a02bc0c50015 0x8fc005405d8182 0x19e058800a80c3 0x2a036c0bd0015) (w 0x95c00540a58496 0x2c6122800a815f 0x2a059c1390015 0x93400540b78282)) (q (w 0x2fe124800a817b 0x2a060c1bd0015 0x95400540c5827a 0x38e129800a8197) (w 0x2a077c2410015 0x6c400540f191e6 0x41e600800a8207 0x2a085c21f0015))) (q (q (w 0x208c0054111979e 0x4a641c800a8227 0x2a006c00d18bd 0x2a3c005412d99ca) (w 0x4c6117800a825f 0x2a099cb3f0015 0x9a400540c98192 0x4e6165800a826f)) (q (w 0x2a09dc23d0015 0x50c005413d8bea 0x5064b3800a827f 0x2a0a1cc530015) (w 0x6d400540c7818e 0x536332800a828b 0x2a0a7cbf90015 0x7c400541518d9e)))) (q (q (q (w 0x2e605c800a82a7 0x2a0aaca0d0015 0x6e400541598c9e 0x59e0e6800a82c7) (w 0x2a0b4c8f10015 0xc34005416d8966 0x5c60eb800a82df 0x2a0bbc7730015)) (q (w 0x74005417b96d2 0x2e607800a803b 0xda416289610011 0x164c31f876e8303) (w 0x1dc445183690302 0x86407d81528303 0x1c640f6831e81f7 0x1e1c2ee8792830b))) (q (q (w 0x31642c6418999ae 0x1e1c51a87828317 0x22c43f3418d8f16 0x740b441918f82) (w 0x19417940b38166 0x5c402b88990dfe 0x2b20c9c16d054e 0x2b438d419b8836)) (q (w 0x68667682f0833f 0xd3406c8c8506d9 0x5720d1c057054e 0x2bc39386f304ca) (w 0x192c05e81a30e32 0x5b438883230d32 0x69e20d846882bb 0x5a20aec15d0e39))))) (q (q (q (q (w 0x68438c41a980ea 0x5b40ae83230d32 0x57638e81a31132 0x3640d0c07901e1) (w 0x2bc051883b035b 0x26446b141af817a 0xa1c02780a3014a 0x3da0d8c15d01b2)) (q (w 0x6c4033805d00da 0xa1c004415d82ba 0x1cec03a8079001a 0xe8c14e868513b6) (w 0x1fbc3fb88990f86 0x360b6871902ba 0x224676803b0e39 0x69c3a9400d801a))) (q (q (w 0xee3eb87d10f7e 0x5763e0819b0ea1 0x66e02e806d1959 0x1a5c250859708e5) (w 0x58c244884f06ae 0x1f8424987f107ae 0x6c63e987ef053a 0x15c0078c8502d1)) (q (w 0x362007c899054e 0x5a40b341b380ae 0x12c37f802d06de 0xa9c02b800f0366) (w 0xbc65f400f9132 0xd3c38c82cd10b6 0x3c00180790dfe 0x15c0b68899054e)))) (q (q (q (w 0xed42c8400f8e3a 0x12e0d480b0805f 0x1a140b88aa5011e 0x3c44c802f0746) (w 0xb20b4c16d0e32 0x5b403a899b02de 0x30403281c082e3 0x5b40b481710122)) (q (w 0x5a600782a70926 0x46a047c02f011d 0x1e40478ced00b6 0x5a434c8685000a) (w 0xa9c24983230746 0x5b438c800d1132 0x1e4047411b801e 0xe8c078868502d3))) (q (q (w 0x1c64007811b1132 0x16c0c5417182da 0xa9c249817119da 0x19c007816d001a) (w 0x1c7444c811b00da 0x1f841ab82cc801f 0x46e3f787c3053a 0x441c5817901d5)) (q (w 0x364051808f169e 0xe8c34287190236 0x3c20b8c89902da 0xe8c342817102d2) (w 0x22640b687190236 0x44c1c580ea8237 0x36424980a3017e 0x3c0d1811b054e))))))))) (q (q (q (q (q (q (q (q (w 0x3dc00740a3801a 0x28c036805d00ce 0xa9c0f7872081ef 0x1d5c3f087f90f86) (w 0x28c050806701ee 0x3c0d781a31132 0x28e05b895a801f 0x2de05180b902cd)) (q (w 0x3400780fb0265 0x54c059800a81ef 0x29c33781f30106 0xf5c4c5807119da) (w 0x5b424981631132 0x3c00680b7054e 0x20c40d40a781ee 0x226433783748167))) (q (q (w 0x284038816d054e 0x6640b140f783e6 0x29c02e80b301ee 0x3400780b702da) (w 0x36007807100a2 0x3aa007c18d0f19 0x88c04a40a7817e 0x5b41a387271916)) (q (w 0x2ce24289b5017a 0xd5c05983ad05c1 0x1a1438c88990322 0xa9c1eb884f0746) (w 0x264404a40b382da 0xa1c06c8727009e 0x1a1444c871902da 0x2de0c9816d0746)))) (q (q (q (w 0x28405684130901 0x64438c800d016e 0xa9c1eb884f1132 0x1c4205bc16d0326) (w 0x2cc05b83ad023e 0x64c38c800d0102 0x242059cced02da 0x2de0b680d9009e)) (q (w 0x13c706802d0095 0x5bc06c80a51916 0x362016c16d017a 0x136a025c07506da) (w 0x30403289ff13c6 0x2de0b680b71c1a 0x276a07bc8450f1d 0x9f436187bb0f72))) (q (q (w 0x1a1432a804b067a 0x5b438c83a3073e 0x68c059800d005a 0x3832016cced1132) (w 0x5b405e80fb9916 0x78c0ce899a8237 0xcf407b839f0c76 0x68408d83230dce)) (q (w 0x68c059816d001a 0x19c44c82a70926 0x1eea016c02d00da 0x33b401640998132) (w 0x25467680b6805b 0x1a140258233190a 0x13c552813f0746 0xd3414380d90e4e))))) (q (q (q (q (w 0xb40b68719001a 0x26204ac1a1009f 0x19c006811b00fe 0xb444c83a30d0a) (w 0x1c6404a804f00ae 0x29a016cced02da 0x3a027c0110716 0x262c05881270052)) (q (w 0x6744a4402987ae 0x13c38a8029012b 0x68c02580810db6 0x1c6444c802d054e) (w 0x3824190402982da 0x266c0ce87110e2a 0x124c0258029009e 0x5b415381a3005a))) (q (q (w 0x4dc0a581068133 0x13c04c80c10216 0x34014811301be 0xa9c24981a302da) (w 0x1cd2014cced005a 0x13c01640998b46 0x2ce0778028809f 0x3ac004817d01f9)) (q (w 0xe7c32a801304fe 0x1b402e80cb0166 0x15c02780a106ea 0x5b401482a71132) (w 0x1f6c16c890a80bb 0x22b431940b3815a 0x26405980b78fda 0xe7c32a83a30d26)))) (q (q (q (w 0xc1c1ba81a100ba 0x13c03380a10e32 0x15c44c83a30d26 0x1760b682a70052) (w 0x1ebc3a781ef0f79 0x1cfa059c7b50f56 0x7bc38640c18b46 0x26405b80c10e52)) (q (w 0x2cc0d0839f0caa 0x3402e8ced01be 0xb4249804f1132 0xa4050805700ce) (w 0x1e4a04cc16d054e 0x1e343a5878303de 0x33b406f80990f0e 0x15c033889900ba))) (q (q (w 0x5b400680290142 0xa61538493005a 0x104c04b842306e5 0xeb42428481065a) (w 0xe8c33a87190b22 0x10c0e083230dea 0x364119806300ca 0xa4006816d0096)) (q (w 0xa9c24981a31132 0x68403f83748097 0x17603380a102da 0x68406f807f0165) (w 0x284033804f00ba 0x68c014800d0096 0xa9c44c802d0926 0x28c006cced02da)))))) (q (q (q (q (q (w 0xa1c0bd40298162 0x66c00680890052 0x1db4745400d801a 0x32014c3bd0766) (w 0x145438e400d82b6 0x317420d8c60805b 0x16c2025c44307f2 0x24743da404f930e)) (q (w 0x1763d987bb0f02 0x12f40f382a30255 0x294407a83e708b2 0x1963d987bd0f6a) (w 0x14fa015c02b08b1 0x22ec0b54097896e 0x1943db409987ae 0x28e2a982de80cb))) (q (q (w 0x1fb440b8d330e8d 0x86408081528167 0x221c101866e816f 0x80c13e40c18746) (w 0x282a06fc17f0306 0x54c103810901ce 0x3be305800c81cf 0x3de038875f0f61)) (q (w 0x3f606c801900a9 0x32080c08b01e1 0x25ac006410981fa 0x47e0a681088237) (w 0x5540e180e90229 0x5344a040e98272 0x4ae5528138822b 0x119c068413f801a)))) (q (q (q (w 0x221c34281ab02ea 0xf2c3a040d18e32 0x220a5c26f03f6 0x2bc33c415b829a) (w 0x3406480fc82c7 0x5520b4c0d9009a 0x1c540c38099024e 0x5ae39180d90086)) (q (w 0xd5402680b50f61 0x2d4070871c816b 0x1a140b580750536 0x46c00681690746) (w 0x5a64c8885c816b 0x36400c80b502ee 0x19c33c40b58236 0x5ac02880b482d7))) (q (q (w 0x14ac02e40b58236 0x14ac426833a80bb 0x1b8a0b6c07d067a 0x271452880f5096e) (w 0x220b7c7810f66 0x5e60aa817192f6 0x5ee6a6843f0e69 0x1c820c1c56f0b41)) (q (w 0x3c38b871f135a 0xe8c342808e8317 0x63628e80b4811f 0x5e60bc8007027e) (w 0xc006818d01d1 0x18b20bcc179000a 0x216c3ee419180f6 0x8343fb40398072))))) (q (q (q (q (w 0x3dc01c873b0cde 0x59c03d80b91966 0x34065808d0292 0x5e405a80890a3e) (w 0x41439d4039831a 0x1143d887f70ff2 0x59c03d80b91966 0x2341798683007a)) (q (w 0x5e40068039018e 0xac3ea4039831a 0x2c2c881270fae 0x8641d6815301da) (w 0x147c09985bb120e 0x1f0c0d887f68017 0x34046800b00a6 0x2c2005c0890a3e))) (q (q (w 0x2e44ad80eb018a 0x147c07382110432 0x63401c800b001a 0x1c72015c0b502f2) (w 0xac1d188870322 0x5e40c680390016 0x2e0bc8089016a 0x3429582931381)) (q (w 0xe629080b48057 0xbbc095400b8016 0x25409c4045801a 0x3a2029c0810db6) (w 0xa740514095800a 0x2d628f80b48147 0x1eac3d78a370f69 0x69c3c640f78f62)))) (q (q (q (w 0x1e243c1874b0f0e 0x594189865c820b 0x19bc13f81f517ee 0xec41d7839f0caa) (w 0x1af40ae818b10ea 0x1c644c681050742 0x4041d1869301ee 0x284006818d016a)) (q (w 0x3de005805700ce 0x67c01d4105811a 0x5261d1869310f2 0xec2e1846f10e9) (w 0x1f4a01dc3a30d26 0xea0aec7f112f2 0x57462c80cb003a 0xe8c34980f10292))) (q (q (w 0x28407b818d020a 0xe4005805700ce 0x31c06482f28017 0xe601a8154803b) (w 0xd5438b831d0e3d 0x14406c80430e22 0x340c68721016a 0xee005816b0016)) (q (w 0x5dc06c801902d1 0x2c01d816b00a3 0xee03881148017 0x1c6405e80a50059) (w 0x1d401d800b005b 0xee005807102b6 0x2d649e8929059d 0x32600581710251))))))) (q (q (q (q (q (q (w 0x40c66940cb810a 0x1f841ab8625014a 0x2f438c87210f86 0x3de00680c70016) (w 0x3dc068851f011d 0xe8c0648075018e 0xec06580bd0e32 0x3f201dc00b001a)) (q (w 0xee006803b0006 0x106c221408f81e2 0x24f4386871d0e36 0x23e045808e818f) (w 0x24f405684430fc1 0x32e00880ea8193 0x324068c06f0221 0x1f8401787388193))) (q (q (w 0x14940a4402f815a 0x1c6449480c9005e 0x15c033808f017a 0xbe005803b0142) (w 0x2f4005403b8a4e 0x3260458044811f 0x541d684910e3d 0xe7c31d83a3110e)) (q (w 0x1fca07bc0810d62 0x1bd407b87f9196a 0x1c446a989290646 0x1c9a07bc0710e42) (w 0x5402f882b1496 0x5461180cc802b 0xe8c4438d5301ee 0x1c439080810d62)))) (q (q (q (w 0x34295808f0192 0x22c52b803b00fa 0xba00ac00b005e 0x40404280150a42) (w 0x17e0bb8008802b 0xec022408f805e 0x29462c4045805e 0x416295802e81ef)) (q (w 0xd5c1d686e31965 0x3343f08d05096e 0x1a143c48c3d1246 0x612066c7190746) (w 0x11408280cd01ee 0x2f4038808f00ea 0x2c00a800d0076 0x3401d8177012a))) (q (q (w 0xbe017800b00e2 0xed4185403b81e2 0x1f843f687550e72 0x1e419180ad0d32) (w 0x15c03389290076 0x2f438c802f0142 0x47a00ac00b002a 0x3f2017c00b00e2)) (q (w 0x13417a403b97c2 0xe601c80e8808b 0x1c408881731605 0x1d401c408f81b2) (w 0x1c4006802f008a 0xbe00a800b01b2 0x2644022c0a50bc9 0x36400c802f02ee))))) (q (q (q (q (w 0xd52017c0150016 0x19c49480a1033e 0x5401780bd00ae 0x14744b5400b8016) (w 0x33c6504015801a 0xa3434a84d3031e 0xf3c08d881f0136 0x1c52017c00b001a)) (q (w 0x8dc007409589c2 0x1af404a8caf0a3e 0xcf41cf83a10c76 0x31401e89e7005e) (w 0x540048155024e 0x1c52007c00b001a 0xe7c38886550296 0x3cc0b7402f801a))) (q (q (w 0xd0c1a786d50d62 0x238c4808a590102 0x2c1e7802f0a3e 0x3e007800d002a) (w 0xcf4017c66f0e29 0x19ba007c00f007b 0x31638a809b9c16 0x4fa007c00f0121)) (q (w 0x3e00a800f000e 0x135408b89ef0a25 0xfac0a981b71206 0x2de00680b70432) (w 0xe2423f85450b9d 0xa0c21c88490b82 0x33406d8718819b 0x1a144b585b90a3e)))) (q (q (q (w 0x3409980b70746 0x7cc01740b78016 0x25ac28f80e7005f 0x24c38a40cd801a) (w 0x3c04680b7019a 0x3e0078083002a 0x2c1e7802b0755 0xae007801f002a)) (q (w 0x14840b6805d0675 0x204358802b067a 0x3c00a800d0a56 0x1c8a02ec0910057) (w 0x14ac029408d8a42 0x40c14180070e32 0x3c00a800b001a 0x192029c02b00ba))) (q (q (w 0x18ec006852b0a42 0x1e0404086b1073e 0x14c007809b0e32 0x3a00ac02b002a) (w 0x3e00a808300be 0x149c00780030211 0x14001800d01d2 0x32bc04a4005801e)) (q (w 0x3c0448004802b 0x1e40ad8038800b 0x3403d80d900ea 0xcdc3f54005800a) (w 0x262007c7870e72 0xae006869102fa 0x1a143858d330e4d 0xbac015800f0746)))))) (q (q (q (q (q (w 0x2c4075812705ea 0x21403180110e32 0x1c400680bf02b6 0xae06c80190086) (w 0x1c406c80850071 0x4e2029c02b001a 0x14c0488be100c6 0x64038800d0056)) (q (w 0x1c401c402b81b2 0x64015807502b6 0xae006807101b2 0x30a428d828f157d) (w 0x57c38a802300fe 0x1ec34680b90a3a 0x9c09e8031006e 0x2c0068055029a))) (q (q (w 0xac00280d90032 0x7cc07f40238a4e 0x1c8c38a807f074e 0x2f841cf86550016) (w 0x3400c8055009a 0xc6015800501b2 0xc422480e50e29 0x6402a8be10016)) (q (w 0x1402680d9001a 0x25c25a40318056 0x1dc39480ed09fa 0x32bc38a83030e42) (w 0xa4c28f80430e46 0x2c01880db13ea 0x364026801d092e 0xe7c31583e90d0a)))) (q (q (q (w 0x8c00683230d9a 0x16015800506aa 0x1c002807b0071 0x36400c800d00aa) (w 0x6409540058046 0x8c002817701b2 0x1e0788005801a 0x19c00ec2990189)) (q (w 0x66c0024023800a 0x1a011c0230057 0xe6011803180f2 0x34c19f4053817a) (w 0x29a02acc8b026a 0x243c053405d9ab6 0x14c008806700aa 0xe4005800500ae))) (q (q (w 0x14e01c801100ba 0x236a02ac2710165 0x2b42098481075a 0x2840388719001e) (w 0x15c01c80530016 0x14078808b000a 0x2c4b480318062 0x3414c80148017)) (q (w 0x2e002800b00ce 0x2a00ac5210061 0x2e05e80150056 0x484008804f0151) (w 0x2fc56c80eb050a 0x5600580230022 0x22c38c8055001d 0x1c1d186850d26))))) (q (q (q (q (w 0x5401180710e1a 0x15c03380a10016 0x1600281a1000a 0x200a003c1230265) (w 0x28c39e400b81be 0x234c2fd800d03f6 0x157c06b400f8d62 0x8e0028776802b)) (q (w 0xae1b4812f1285 0x1c54006804d0c15 0x27f40b340318e46 0x2bc22b80570822) (w 0x13d46708a010ba6 0x1aa400384f312fa 0x38414d4039934e 0x14e38a80ef009f))) (q (q (w 0x30f40fd83c90b99 0x49c029873b0f12 0x14e38a800d02ce 0xed44c28c830b89) (w 0x1c64006870b066a 0x1cec4c2878880ab 0x674031823300aa 0x15c006871500a6)) (q (w 0x27b42f840538e46 0x1e0c0ed87c901c2 0x149402987c30e6a 0x1c6438a800d00ae) (w 0x3c43140538062 0x5d41cf869d0caa 0x13c19a800d0312 0x7ec49d400f8e2a)))) (q (q (q (w 0x15639d8789187a 0x3e0068715001e 0x1e3c3f983ef0e81 0x3e38a800f00bb) (w 0x3c3e181db06e1 0x1c6401c80530a4a 0x3e00680050062 0x1c54026852504ed)) (q (w 0x32018c00f001a 0x1494423804f04ee 0x1c640078715001a 0x26642fe400f8062) (w 0x8c0a3800109f6 0x143918187009a 0x2e3c4444023801a 0xa442098b9d0b06))) (q (q (w 0xf4c4e882c71426 0x3402b83690b4a 0x218a018c04d000a 0xe619a804d076e) (w 0x13e02681fb0311 0x1d1c39f845b0e71 0x340188039009e 0x1c740118723009a)) (q (w 0x26ba018c715001e 0x17c432889251bfa 0x1cd43c187cf0f8e 0x3c01180310f86) (w 0x1c543918187009a 0xdc06c4023801a 0xc602b85a5106e 0x3c006802307d5)))))))) (q (q (q (q (q (w 0x221c42684528047 0x9f420986530486 0x48c1d68ce1139e 0x4c00a81f30456) (w 0x1438a800d0abe 0x3e007802310ba 0x11dc104817f0181 0x1e3c3f987411022)) (q (w 0x2174007860b0f92 0x172007c00d0e2a 0x3c19e885d109a 0x1c7a007c715001a) (w 0x18ec00681fb0c6a 0xcc402c4013873e 0x17743b585eb107a 0x1cfc39c832f05b2))) (q (q (w 0x1a6434980130e8e 0xe6400283230746 0x147c0188711009a 0x8e002851d00d6) (w 0x1e0a01cc0550019 0xe401187350026 0x195413e40138a3e 0x48c1d682e10d0e)) (q (w 0x1cb40f9822b069e 0x2a00ac719002a 0x11dc33b864b0d32 0x24ea005c3b50646) (w 0x129419783af0d6e 0x3d444386b10aa2 0x1cf41d18081053a 0x2e006800b0e8e)))) (q (q (q (w 0x1cbc3c583b50ced 0x31e429980150016 0x147442e8719028a 0x1428f87150026) (w 0x127c0bd400b801e 0x1c54006800b0f06 0x147c02a800f0a3e 0x2e0078715001a)) (q (w 0x2c19e885d0cdd 0x8dc006400b8e2a 0x1c54704839f0c76 0x2742007c7110a4a) (w 0xea009c005086a 0x192c0a5401580ce 0x8e00687150646 0x8c02680150531))) (q (q (w 0x7200ac711001a 0xf400580150892 0x8cc12e810a8017 0x1fc033810701c6) (w 0x14006800f0016 0x97406c400b8e2a 0x140a8400f82ae 0x3c0b3400b8016)) (q (w 0x18f43f3400f80ae 0x5631487f31022 0x7600281510189 0x20ea011c49f08a1) (w 0x1fa01cc05100ce 0x7401c8715089a 0xe9c046401d8016 0x7419e83230c96))))) (q (q (q (q (w 0x3400581510e2a 0x284c010400b800a 0x7600283d306d2 0x117c0b385610281) (w 0xb9427b836501aa 0xa744d8402189e6 0x19f433482df03b6 0x24f438e82ad0d32)) (q (w 0x50c0a78413069e 0x149c05280570042 0x1c6405e80050a3a 0x2a010c00b00e2) (w 0xac0d24039817a 0x149c17a403b8a4e 0xf6005800d00ae 0x294061802b0169))) (q (q (w 0x2c28e85270a4a 0x8405a404f800a 0x149c28e804f017a 0x8600580a50a4a) (w 0xe428e85270169 0x2c00280a50056 0x1fbc01187f6809f 0x29428a40238e76)) (q (w 0x8c0058719017a 0x8402785250047 0x15c00e4021801a 0x13e6fe8442803b) (w 0x1c8402783850ff1 0x446ba80a6809f 0x1a6c46e825a80a3 0x1c8402883ad023a)))) (q (q (q (w 0x74494851f0e46 0x14638e80bd014a 0x14e38c80bd0a29 0xd3c32e82950599) (w 0x16041c38cd30866 0x1bdc24686ab0b3e 0x1d5c3e187f3095e 0x29402b80530ff2)) (q (w 0x14295851f0932 0x1af419186f5017a 0x1c8402887190742 0x52029c00b0042) (w 0x2f40298929009e 0x29428f852b00a2 0xc200ac00b0042 0xc600280570192))) (q (q (w 0xc7c1d68671014d 0x2f401889290226 0x2c1f580a50926 0x840068015000a) (w 0x7040ce80dc809f 0x1f0c3f08625069e 0x343908071009e 0x124c05e80311252)) (w 0x2c0528021002a 0x4f800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(2,115),(3,139104932790386),(5,1573016),(6,46),(7,128657558749231),(8,1581237),(9,1040455223679312026),(10,9187519003376782598176),(11,4464625524579582271513),(13,833264348562579503),(14,136904701599959),(15,1728719),(16,1058469067935375392),(17,614087780985281656436222713888),(18,136904298733721),(19,15771984011),(20,479159448337180436596334804150485313511456),(21,129207314866290),(22,1008923977228419104),(23,12886417440),(24,15705268439),(25,76170997623370205348618379),(28,2072728),(29,1121525514932772978),(30,129207314858136),(31,8486484171882039476257),(32,5906292818),(34,123158255566881),(35,8892344073305359761522),(36,9187564028380088311922),(37,74961444299168257460011040),(38,1761313),(39,75263897380742867787898912),(43,1794203),(45,76473745587107379572523122),(48,1466523),(51,1286299),(52,76170591704893950937120800),(53,9335174030109829611634),(54,1269907),(55,132504104542361),(56,1581239),(57,995394484165582994),(64,420),(67,3691397158),(71,106114080522393),(79,7969934802677914607764),(82,1581213),(83,12953485480),(84,136903694753961),(85,74962034874184199735730190),(88,11946770586),(93,986401031759044747),(94,2072769),(95,1581229),(99,8855446081557708898336),(101,12953419944),(104,16174817433),(113,1417373),(124,1134992874514612256),(125,5111781310923557689064357406933144),(126,113260033556527),(128,1761435),(134,1035927981061693487),(137,136904365744242),(140,36574175471412439178207279),(141,16107700256),(150,136355885252801),(152,1099006961804787759),(155,9298023803246062305434),(157,8633769856713981050927),(158,15772041355),(162,16174719090),(167,14698561738),(172,15101296859),(176,968387179918213167),(177,139103254872097),(179,14698299562),(187,1695883),(192,623996741834741925980799418482),(193,208923651973212),(202,9298275991629310205984),(210,9187491978484712587378),(214,1253518),(240,1396146674501828646),(243,170427993702438),(244,76170591763467142023053466),(265,1116946040076558416),(278,1121520014421336178),(283,11438017253673533890607),(352,1585320401323098192),(365,188022394642502),(378,7896134311184134504495),(400,3758546994),(401,413),(402,123709487784050),(415,1080987620124246216),(425,4362534960),(426,704545),(435,856730678146176996341057290266),(436,120410953375858),(450,68727060914268),(461,114856808354507320143347802),(464,416),(501,1080992568866095151),(534,255041945181199821217651351566),(600,6567603902872359231514),(619,134155586912370),(621,134154512908402),(652,134705409581170),(666,124808731189362),(673,1657386792259289136),(676,14631510227),(687,139104933027954),(688,134704335839346),(693,126037084298727963754733594),(706,1711436585663037532),(723,74962256262181963698995232),(739,9298276030116244635762),(747,871584749913088801011032358944),(748,3579082729849721847878),(749,563013732679901276),(765,3449143),(783,1261583),(811,8302030246898474532978),(817,1121520566459342962),(821,12618036865563303231567),(823,4362534944),(828,123158188490785),(840,136902151110825),(848,76473745654661923538010226),(849,614087779435048035776272326681),(856,3449191),(857,1121523864255864985),(862,3416427),(888,109412398870107956041179215),(894,9003029041347177382002),(918,1139547610090717298),(923,76170370280882236046180384),(1027,123709018439833),(1046,139104395993304),(1050,68727262290027),(1057,569514684465991779837639254030),(1078,1085491220020142233),(1086,106115288629401),(1108,1581110),(1115,139103322218696),(1122,123709286916303),(1129,3449175),(1134,3416445),(1150,3416411),(1156,1139547610493419634),(1162,11878801440),(1172,1135030266030686301),(1182,131956429406289),(1198,111225787599529898595065903),(1199,108203325476538537428508710),(1225,1253514),(1227,123160134025248),(1229,8338910223695174844530),(1231,136904298914000),(1242,15101264077),(1243,136904298930380),(1246,132506252435609),(1247,123709890977992),(1258,359),(1276,136352328237113),(1282,9150512885651294593079),(1288,1135043461982658740),(1289,120410617782426),(1292,1080970025790406703),(1294,1008920128870621217),(1296,1121513417552896114),(1297,9298276038360434098290),(1303,123709622419609),(1322,124526480408516941180502096),(1352,131955691233486),(1358,15101239504),(1438,14429601930),(1447,136902151110809),(1496,1121523315305160857),(1520,117659959230603),(1534,981904030141407378),(1566,8486511180284925698087),(1567,10268852362),(1592,1121530463204679852),(1605,1135030815786868892),(1623,131954280636463),(1625,1117015867252736089),(1626,1711436585461702748),(1629,136904298659993),(1639,132506252288153),(1641,9298167934925336166493),(1642,297137346941367964621597106216),(1658,9298194954321929101383),(1661,9298276032309361516649),(1705,126456051392551),(1798,74962256266689967145156760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574520 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x135c2b785db0e51 0x24a42498721003e 0x7e0028723014a 0x2f4018804f0a42) (w 0xb401080150016 0x175c3fc40158016 0xda405e8cd3196a 0xb6391872100ae)) (q (w 0xb438e893d0095 0xc8c37a8699014a 0x14ac016c0050016 0x2f40c040318a3e) (w 0x782025c071000a 0x1cec61e87f70402 0x2f4511819d032a 0x294038802d028a))) (q (q (w 0x3400580810bf6 0x1401080150062 0xe40c0801e805b 0xc4249802d0a42) (w 0x8400a8071000a 0x5c39d401f8016 0x1a6403485a70052 0x29428f852b0646)) (q (w 0x2c38c80bd000a 0x8c00a801f1966 0x560068015003e 0x33d421280610961) (w 0x1c6c19f83ad05b6 0x28402b870d1916 0x1c6404082f511a6 0x149c28e803b017a)))) (q (q (q (w 0x2c052800d0a4a 0x740d24017800a 0xbd200ec0050a56 0x74295800d00ae) (w 0x6409d401f8016 0x1400680d917c2 0x1f3a00cc00b00e2 0x5f441a854319aa)) (q (w 0x3ac2b7810f0d22 0x1041be80bf18e2 0x1b34008859505b6 0x12a404088d30646) (w 0x104c241832d0e46 0xe6a010c52b0a3e 0x266c01083670962 0x26dc17b872100c2))) (q (q (w 0x284036833f075a 0x23f400f8c8b0032 0x1c6419183a10dea 0x147c295801d017a) (w 0x5c002800b014a 0x12044628656803b 0x141e7899f0cc6 0x86030899a803f)) (q (w 0x7c00c805700da 0x1400b801d0926 0x4e02b8012802f 0xc8450282010155) (w 0x152402184db033a 0xcb4240870b01b2 0x4b408080010906 0x4c0008481078e))))) (q (q (q (q (w 0x2c00285250a56 0x1a8c1904013802e 0x58409e819d03ce 0x7604085fb00e2) (w 0x15ac40b8cfb14a9 0xcb400e80a100c2 0x120c1d6870d0e36 0xe439180010902)) (q (w 0x34293851d0056 0xe84191870b014a 0x4c00b800b000a 0xfac02580468003) (w 0x762498005001a 0x400e81771679 0x5c00580850026 0x6402b80fa8003))) (q (q (w 0x29428f85250a56 0x3832009c00b017a 0x8da00ec0170002 0xa140f980810bf6) (w 0x2fc00880eb032e 0x4c038800d003a 0x2f4052803d1916 0x149c00580170002)) (q (w 0x4c2498020803b 0x7400c805700da 0x600b8001000a 0x11400588a9002a) (w 0x1c438880010016 0x1400340018016 0x210a003c00107c6 0x134c484400b865a)))) (q (q (q (w 0x1439686a107ca 0x1cdc3d840138002 0x5e0bb8c3e802b 0x1c8a00cc51f0235) (w 0x1c54394893d12ba 0x1c8400683230d9a 0x7e0b18018803b 0x149400f851f0039)) (q (w 0x660008019143a 0x187a00ec07d0001 0x1c5c49e842d00ce 0x287438f8caf0cf2) (w 0x3408d83550e22 0x16a00fc0190002 0x19ba009c0050026 0x7a010c71513f2))) (q (q (w 0x4c400940238a3a 0x14006806b0abe 0x3e433587ee8027 0x15842d983ad00d2) (w 0x15c09b8a13069e 0x1bf2014c08111a6 0xa451089290306 0xe840f988dd0092)) (q (w 0x44c00087150cde 0x743948719000a 0x7c01184930026 0x2454092401d8032) (w 0xeb404e80bb002a 0x135402485b70516 0x38c08680eb0452 0x7403380fd01b2)))))) (q (q (q (q (q (w 0x400281130026 0x8c249800d003e 0x7c29080210032 0x2c40ce80868027) (w 0x3d407e80d9006a 0x19e43888a1d00ce 0x3400c80130e3e 0x6b400040138002)) (q (w 0x20b445b886c802b 0xbc65d4019999e 0x7600980210002 0x32bc00fc1fd06a5) (w 0x1c44006851f0e2a 0x1c5c4af871e8043 0x462011c7231aa6 0x1c8c38b871f053a))) (q (q (w 0x8438a81fd06aa 0x1c3938711001a 0x4c00c801d0026 0x6c25a40078002) (w 0x15c00780d90a32 0x1172007c005001a 0x16bc00780eb01c6 0xd1c54884cf0586)) (q (w 0x12045d889b5090a 0x41f1822d1976 0x7c393400f800a 0x1c442928caf001e) (w 0x4c38a800d000e 0xf8c0058484801f 0x10c1aa8001001a 0x2754011400b802a)))) (q (q (q (w 0x3c00583550e4e 0x34009801d195e 0x171a007c51d0017 0x121454e83e317fa) (w 0x124c390803f065a 0x2c4de851f001e 0x4c03a8005000e 0x5c00e804d0002)) (q (w 0x403d800100ea 0x1a005c0bd000f 0x264c000400f8196 0x23c09084b48027) (w 0x560008007050a 0xdc49e89970819 0x6602b80d90026 0x6400380a5018d))) (q (q (w 0xaac00a83ea8033 0x53c29a828b0066 0xd401b816703d2 0x2fc001800f10fa) (w 0x2c02b801301b2 0x340008005014a 0xe00c8007009a 0x1c8439183850e51)) (q (w 0x1c05289290a4a 0x1612007c00b0006 0x33d434d84fb11ba 0x14642ec82c109f2) (w 0x4f41d682e90ade 0x2a435985b1004e 0x286409080790012 0x341138b4f07d6))))) (q (q (q (w 0x40038075000a 0x24f4007871d0426 0x641aa80031252 0x34400380a50016) (w 0x264a001c0070002 0xe001800102ee 0x27a004c06f014d 0x2fc43e8807145e)) (q (w 0x56421b89bf00e6 0x1d400380a50022 0x1c82005c0010006 0x1ca438b871b0de2) (w 0x14941d086bd0e46 0x4450884d7090e 0x322c19f8bfd004a 0x1d400580a5017a))) (q (q (w 0x140018007064a 0x8c393400b8002 0x3404086b10e32 0x940388005064a) (w 0x2c00380010006 0x1c00080110012 0x8075002e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h75 h79 h80 h94 h95 h111 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1404,Z2309,Z3339⟩,⟨(R u75 Z548 75),Z1631,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3719⟩,⟨Z952,(R u34 Z1917 34),Z2761,Z3882⟩,⟨Z1186,(R u34 Z2126 34),Z2992,Z4035⟩⟩,⟨⟨Z161,Z1436,Z2337,Z3536⟩,⟨Z618,Z1765,(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),(R u127 (R u119 Z2840 119) 127),(R (R Z3913 u8 8) u72 72)⟩,⟨Z1239,(R (R Z2195 u11 11) u59 59),(R Z3093 u59 59),Z4060⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u94 Z1481 94),Z2363,Z3593⟩,⟨(R u79 Z658 79),Z1824,Z2656,Z3808⟩,⟨Z1063,Z2045,(R Z2883 u55 55),Z3936⟩,⟨(R Z1283 u81 81),Z2241,(R (R Z3199 u30 30) u61 61),Z4104⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u94 Z1542 94),(R u63 Z2385 63),Z3639⟩,⟨Z796,(R Z1877 u33 33),Z2710,Z3848⟩,⟨Z1129,Z2091,Z2948,Z3959⟩,⟨(R Z1363 u59 59),Z2267,(R u63 Z3269 63),Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4160,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1411,(R Z2324 u111 111),Z3437⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3726⟩,⟨(R Z966 u81 81),(R u98 Z1937 98),(R Z2776 u50 50),Z3886⟩,⟨Z1197,(R u98 Z2145 98),Z2998,Z4041⟩⟩,⟨⟨(R u1 Z206 1),Z1440,Z2342,Z3542⟩,⟨Z637,Z1789,(R u119 Z2621 119),Z3771⟩,⟨Z1025,(R u119 Z2000 119),(R u127 (R u119 Z2847 119) 127),(R (R Z3917 u8 8) u72 72)⟩,⟨Z1248,(R u75 Z2211 75),Z3112,Z4064⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R u94 Z1528 94),Z2368,Z3613⟩,⟨Z664,(R u98 Z1836 98),(R Z2671 u50 50),Z3817⟩,⟨(R Z1071 u81 81),(R Z2061 u72 72),Z2901,Z3943⟩,⟨(R u18 Z1297 18),Z2252,Z3220,Z4110⟩⟩,⟨⟨(R u65 Z450 65),(R u94 Z1552 94),(R u63 Z2396 63),Z3661⟩,⟨(R u82 Z910 82),Z1888,(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨(R Z1151 u55 55),Z2102,(R (R Z2961 u123 123) u125 125),Z4019⟩,⟨Z1369,Z2271,(R u63 Z3273 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4164,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3488⟩,⟨(R u75 Z562 75),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3738⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),Z2789,(R (R Z3901 u8 8) u72 72)⟩,⟨Z1213,(R u98 Z2157 98),(R Z3016 u114 114),Z4048⟩⟩,⟨⟨(R u65 Z221 65),Z1447,Z2348,Z3572⟩,⟨(R u79 Z647 79),(R Z1798 u97 97),(R u119 Z2632 119),Z3787⟩,⟨Z1038,Z2016,(R u119 Z2855 119),Z3924⟩,⟨Z1262,Z2228,(R (R Z3119 u123 123) u128 128),Z4070⟩⟩,⟨⟨(R u79 Z344 79),(R u94 Z1533 94),Z2374,Z3617⟩,⟨(R u94 Z707 94),Z1850,Z2682,Z3829⟩,⟨(R u18 Z1077 18),Z2065,Z2922,Z3949⟩,⟨(R u82 Z1323 82),Z2256,(R u63 Z3235 63),Z4114⟩⟩,⟨⟨(R Z509 u66 66),(R u63 Z1566 63),Z2450,Z3683⟩,⟨Z926,Z1898,Z2732,Z3866⟩,⟨(R u119 Z1159 119),(R Z2112 u97 97),Z2966,Z4025⟩,⟨(R (R Z1389 u95 95) u123 123),Z2275,Z3319,Z4136⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1429,Z2332,Z3495⟩,⟨(R Z588 u11 11),Z1754,Z2594,Z3758⟩,⟨(R u82 Z998 82),Z1971,(R Z2804 u114 114),(R (R Z3907 u8 8) u72 72)⟩,⟨(R Z1229 u72 72),Z2170,Z3086,Z4054⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u30 30) u61 61),Z2358,Z3578⟩,⟨Z652,(R u34 Z1802 34),Z2652,Z3800⟩,⟨Z1051,Z2028,Z2875,Z3930⟩,⟨Z1274,Z2233,(R Z3123 u128 128),Z4076⟩⟩,⟨⟨(R u1 Z424 1),(R u94 Z1538 94),Z2378,Z3632⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1866,Z2693,Z3835⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2077,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2261,(R u63 Z3265 63),Z4120⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z1623,Z2459,Z3690⟩,⟨(R Z941 u17 17),(R u34 Z1906 34),(R Z2751 u125 125),Z3875⟩,⟨(R u119 Z1171 119),Z2117,Z2978,Z4031⟩,⟨Z1399,(R Z2299 u61 61),Z3328,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1406,Z2311,Z3341⟩,⟨(R u79 (R u75 Z550 75) 79),(R u94 Z1643 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3721⟩,⟨Z960,(R u34 Z1922 34),Z2762,Z3883⟩,⟨Z1187,(R u34 Z2128 34),Z2994,Z4038⟩⟩,⟨⟨Z187,Z1437,Z2338,Z3538⟩,⟨Z624,Z1766,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u82 Z1011 82),(R u119 Z1987 119),(R u127 (R u119 Z2841 119) 127),(R (R Z3914 u8 8) u72 72)⟩,⟨Z1242,(R (R Z2196 u11 11) u59 59),(R Z3094 u59 59),Z4061⟩⟩,⟨⟨Z300,Z1490,Z2364,Z3594⟩,⟨(R u79 Z659 79),(R u98 Z1826 98),Z2664,Z3810⟩,⟨Z1064,Z2051,(R Z2884 u55 55),Z3937⟩,⟨(R Z1285 u81 81),Z2242,(R (R Z3200 u30 30) u61 61),Z4105⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u94 Z1546 94),(R u63 Z2388 63),Z3641⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1880,Z2719,Z3849⟩,⟨Z1130,Z2093,Z2958,Z3960⟩,⟨(R (R Z1364 u11 11) u59 59),Z2268,(R u63 Z3270 63),Z4127⟩⟩⟩,⟨⟨⟨⟨Z88,Z4161,Z88,Z88⟩,Z1412,(R (R Z2325 u111 111) u125 125),Z3445⟩,⟨(R u79 (R u75 Z556 75) 79),(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨(R Z967 u81 81),(R u98 Z1938 98),(R Z2778 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨Z1200,(R u98 Z2148 98),Z3003,Z4044⟩⟩,⟨⟨(R u1 Z207 1),Z1441,Z2343,Z3543⟩,⟨Z638,(R Z1794 u97 97),Z2623,Z3773⟩,⟨Z1027,(R Z2006 u111 111),(R u127 (R u119 Z2849 119) 127),Z3918⟩,⟨Z1251,(R (R Z2217 u111 111) u123 123),Z3113,Z4067⟩⟩,⟨⟨(R u79 Z340 79),(R u94 Z1529 94),Z2369,Z3614⟩,⟨Z669,(R u98 Z1837 98),(R Z2673 u50 50),Z3823⟩,⟨(R Z1072 u81 81),(R Z2062 u72 72),(R Z2911 u128 128),Z3944⟩,⟨(R u18 Z1303 18),Z2253,(R u94 Z3222 94),Z4111⟩⟩,⟨⟨(R u65 Z452 65),(R u63 Z1557 63),(R u63 Z2399 63),Z3665⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1892,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R Z1153 u55 55),Z2103,(R Z2962 u123 123),Z4022⟩,⟨(R u75 Z1370 75),Z2272,(R u63 Z3274 63),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1425,Z2329,Z3489⟩,⟨Z565,Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z2793,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1217,(R u98 Z2158 98),(R Z3017 u114 114),Z4049⟩⟩,⟨⟨(R u65 Z231 65),Z1464,Z2349,Z3574⟩,⟨(R u79 Z648 79),Z1799,(R u119 Z2633 119),Z3789⟩,⟨Z1039,Z2017,Z2859,Z3925⟩,⟨Z1265,Z2229,(R (R Z3120 u123 123) u128 128),Z4073⟩⟩,⟨⟨(R u79 Z346 79),(R u94 Z1534 94),Z2375,Z3618⟩,⟨(R u94 Z716 94),Z1852,Z2690,Z3830⟩,⟨(R u18 Z1083 18),Z2067,Z2932,Z3950⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2257,(R u63 Z3236 63),Z4115⟩⟩,⟨⟨(R Z510 u66 66),(R u63 Z1568 63),Z2456,Z3684⟩,⟨Z934,(R Z1901 u97 97),(R u119 Z2738 119),Z3868⟩,⟨Z1161,(R Z2114 u97 97),Z2969,Z4028⟩,⟨Z1394,Z2276,Z3321,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1430,Z2333,Z3496⟩,⟨(R Z590 u11 11),Z1756,Z2597,Z3759⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),(R Z2805 u114 114),(R (R Z3908 u8 8) u72 72)⟩,⟨(R Z1231 u72 72),Z2171,Z3087,Z4055⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u61 61),Z2359,Z3579⟩,⟨Z653,(R u34 Z1810 34),Z2653,Z3801⟩,⟨Z1052,(R Z2034 u8 8),Z2878,Z3931⟩,⟨Z1277,Z2235,Z3177,Z4077⟩⟩,⟨⟨(R u1 Z426 1),(R u94 Z1539 94),Z2379,Z3633⟩,⟨Z789,Z1867,(R Z2696 u114 114),Z3837⟩,⟨(R u82 Z1115 82),Z2080,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u82 Z1334 82),Z2262,(R u63 Z3266 63),Z4121⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R Z1628 u30 30),Z2460,Z3697⟩,⟨Z948,(R u34 Z1910 34),Z2753,Z3876⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),(R Z2989 u50 50),Z4032⟩,⟨Z1400,(R Z2300 u61 61),Z3333,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1407,Z2320,Z3347⟩,⟨(R u79 (R u75 Z551 75) 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3722⟩,⟨Z961,(R u98 Z1932 98),Z2767,Z3884⟩,⟨Z1189,(R u34 Z2131 34),Z2995,Z4039⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1438,Z2339,Z3539⟩,⟨Z626,(R Z1768 u33 33),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨Z1021,(R u119 Z1990 119),(R u127 (R u119 Z2843 119) 127),(R (R Z3915 u8 8) u72 72)⟩,⟨Z1245,(R u75 Z2200 75),(R Z3096 u59 59),Z4062⟩⟩,⟨⟨Z316,(R (R Z1499 u95 95) u125 125),Z2365,Z3595⟩,⟨(R u79 Z660 79),(R u98 Z1827 98),Z2665,Z3813⟩,⟨Z1069,Z2054,(R u119 Z2888 119),Z3938⟩,⟨(R Z1286 u81 81),Z2247,(R (R Z3201 u30 30) u61 61),Z4108⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u94 Z1547 94),(R u63 Z2390 63),Z3644⟩,⟨(R u82 Z906 82),Z1886,(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨Z1132,Z2096,(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R (R Z1366 u11 11) u59 59),Z2269,(R u63 Z3271 63),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4162,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1413,(R (R Z2326 u111 111) u125 125),Z3451⟩,⟨(R u79 (R u75 Z557 75) 79),(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨(R Z969 u81 81),(R u98 Z1942 98),(R Z2779 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z1205 u8 8),(R u98 Z2151 98),Z3004,Z4045⟩⟩,⟨⟨(R u1 Z211 1),Z1442,Z2344,Z3546⟩,⟨(R Z639 u15 15),(R Z1795 u97 97),(R u119 Z2626 119),Z3774⟩,⟨Z1032,Z2011,(R u127 (R u119 Z2850 119) 127),Z3922⟩,⟨Z1254,Z2223,Z3117,Z4068⟩⟩,⟨⟨(R u79 Z341 79),(R u94 Z1530 94),Z2370,Z3615⟩,⟨Z671,(R u98 Z1838 98),Z2678,Z3826⟩,⟨(R Z1074 u81 81),(R Z2063 u72 72),Z2912,Z3945⟩,⟨(R u82 Z1316 82),Z2254,(R u94 Z3223 94),Z4112⟩⟩,⟨⟨Z471,(R u63 Z1560 63),Z2435,Z3670⟩,⟨Z917,Z1893,(R u119 Z2727 119),Z3861⟩,⟨(R Z1154 u55 55),Z2106,(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R u75 Z1375 75),Z2273,Z3317,Z4132⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z4166,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1426,Z2330,Z3491⟩,⟨Z579,Z1751,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3741⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z2794,(R (R Z3903 u8 8) u72 72)⟩,⟨Z1223,(R u98 Z2160 98),Z3071,Z4050⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u30 30) u61 61),Z2356,Z3575⟩,⟨Z650,(R u34 Z1800 34),(R Z2644 u123 123),Z3794⟩,⟨Z1043,Z2019,Z2870,Z3928⟩,⟨Z1268,Z2230,(R Z3121 u123 123),Z4074⟩⟩,⟨⟨(R Z349 u72 72),(R u94 Z1535 94),Z2376,Z3619⟩,⟨(R Z719 u80 80),Z1854,Z2691,Z3831⟩,⟨(R u18 Z1089 18),Z2074,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨(R u82 Z1329 82),Z2258,(R u63 Z3246 63),Z4118⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R u63 Z1571 63),Z2457,Z3686⟩,⟨Z935,(R Z1903 u97 97),(R u119 Z2739 119),Z3873⟩,⟨(R u119 Z1162 119),(R Z2115 u97 97),Z2972,Z4029⟩,⟨Z1395,Z2283,Z3325,Z4138⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1432,Z2335,Z3506⟩,⟨(R u75 Z600 75),Z1763,Z2598,Z3760⟩,⟨(R u82 Z1007 82),(R Z1982 u55 55),(R u127 (R u119 Z2834 119) 127),(R (R Z3909 u8 8) u72 72)⟩,⟨Z1235,(R Z2191 u59 59),Z3091,Z4056⟩⟩,⟨⟨(R u65 Z239 65),(R u94 Z1478 94),Z2361,Z3589⟩,⟨(R u79 Z656 79),(R u34 Z1811 34),Z2654,Z3803⟩,⟨Z1057,Z2039,(R Z2880 u55 55),Z3934⟩,⟨Z1280,Z2236,Z3194,Z4078⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u94 Z1540 94),Z2380,Z3635⟩,⟨Z790,Z1868,(R Z2697 u114 114),Z3840⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2086 u33 33),Z2946,Z3957⟩,⟨Z1341,Z2265,(R u63 Z3267 63),Z4122⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z1629 u30 30),Z2472,Z3716⟩,⟨Z949,(R u34 Z1911 34),Z2755,Z3880⟩,⟨Z1182,(R u34 Z2122 34),(R Z2990 u50 50),Z4033⟩,⟨Z1401,(R Z2302 u61 61),Z3335,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1410,(R (R Z2323 u111 111) u125 125),Z3384⟩,⟨(R u75 Z554 75),(R u34 Z1719 34),Z2488,Z3724⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),Z2768,Z3885⟩,⟨Z1191,(R u34 Z2134 34),Z2997,Z4040⟩⟩,⟨⟨Z194,Z1439,Z2341,Z3540⟩,⟨Z628,Z1780,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨Z1023,(R u119 Z1994 119),(R u127 (R u119 Z2846 119) 127),(R (R Z3916 u8 8) u72 72)⟩,⟨Z1247,(R u75 Z2205 75),Z3111,Z4063⟩⟩,⟨⟨Z319,(R u94 Z1527 94),Z2367,Z3596⟩,⟨Z663,(R u98 Z1828 98),(R Z2670 u50 50),Z3816⟩,⟨(R Z1070 u81 81),(R Z2060 u72 72),(R u119 Z2891 119),Z3939⟩,⟨(R u18 Z1290 18),Z2250,(R Z3203 u30 30),Z4109⟩⟩,⟨⟨(R u65 Z449 65),(R u94 Z1551 94),(R u63 Z2394 63),Z3652⟩,⟨(R u82 Z907 82),Z1887,(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨Z1141,Z2097,(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R (R Z1367 u11 11) u59 59),Z2270,(R u63 Z3272 63),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4163,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1421,(R Z2327 u125 125),Z3458⟩,⟨(R u75 Z558 75),(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3737⟩,⟨Z970,(R u98 Z1943 98),Z2787,(R (R Z3900 u8 8) u72 72)⟩,⟨Z1210,(R u98 Z2154 98),(R Z3015 u114 114),Z4046⟩⟩,⟨⟨(R u1 Z212 1),Z1444,Z2345,Z3553⟩,⟨(R u79 Z646 79),(R Z1796 u97 97),(R u119 Z2627 119),Z3784⟩,⟨Z1037,Z2013,(R u127 (R u119 Z2852 119) 127),Z3923⟩,⟨(R Z1259 u17 17),Z2224,(R (R Z3118 u123 123) u128 128),Z4069⟩⟩,⟨⟨(R u79 Z343 79),(R u94 Z1532 94),Z2371,Z3616⟩,⟨(R Z694 u30 30),(R u98 Z1839 98),Z2681,Z3827⟩,⟨Z1076,Z2064,Z2921,Z3946⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2255,(R (R Z3224 u125 125) u128 128),Z4113⟩⟩,⟨⟨Z472,(R u63 Z1562 63),Z2446,Z3680⟩,⟨Z922,Z1894,(R u119 Z2729 119),Z3862⟩,⟨(R Z1155 u55 55),Z2109,Z2965,Z4024⟩,⟨(R u75 Z1381 75),Z2274,Z3318,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1427,Z2331,Z3493⟩,⟨Z584,Z1752,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u82 Z997 82),Z1958,(R Z2802 u114 114),(R (R Z3906 u8 8) u72 72)⟩,⟨Z1226,(R u98 Z2161 98),Z3085,Z4053⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u30 30) u61 61),Z2357,Z3577⟩,⟨Z651,(R u34 Z1801 34),Z2647,Z3799⟩,⟨(R Z1046 u17 17),Z2025,Z2872,Z3929⟩,⟨Z1273,Z2231,(R (R Z3122 u123 123) u128 128),Z4075⟩⟩,⟨⟨(R u1 Z423 1),(R u94 Z1536 94),Z2377,Z3620⟩,⟨(R u79 (R u75 Z761 75) 79),Z1855,Z2692,Z3833⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2076,(R (R Z2934 u59 59) u61 61),Z3952⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2259,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4119⟩⟩,⟨⟨(R u75 Z541 75),Z1606,Z2458,Z3688⟩,⟨Z937,Z1905,(R u119 Z2742 119),Z3874⟩,⟨(R u119 Z1165 119),(R Z2116 u97 97),Z2977,Z4030⟩,⟨Z1398,(R Z2297 u61 61),Z3327,Z4139⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1433,Z2336,Z3521⟩,⟨(R Z617 u80 80),Z1764,Z2610,Z3761⟩,⟨(R u82 Z1008 82),(R Z1983 u55 55),(R u127 (R u119 Z2837 119) 127),(R (R Z3912 u8 8) u72 72)⟩,⟨Z1236,(R (R Z2193 u11 11) u59 59),(R Z3092 u59 59),Z4059⟩⟩,⟨⟨Z282,(R u94 Z1479 94),Z2362,Z3591⟩,⟨(R u79 Z657 79),(R u34 Z1813 34),Z2655,Z3806⟩,⟨Z1058,Z2042,(R Z2881 u55 55),Z3935⟩,⟨(R Z1282 u81 81),Z2240,(R Z3198 u61 61),Z4103⟩⟩,⟨⟨(R u65 Z440 65),(R u94 Z1541 94),Z2381,Z3637⟩,⟨Z793,(R Z1875 u33 33),Z2700,Z3847⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2088 u33 33),Z2947,Z3958⟩,⟨Z1343,Z2266,(R u63 Z3268 63),Z4123⟩⟩,⟨⟨(R u75 Z546 75),(R Z1630 u30 30),(R (R Z2482 u111 111) u128 128),Z3718⟩,⟨Z951,(R u34 Z1916 34),Z2756,Z3881⟩,⟨Z1184,(R u34 Z2125 34),(R Z2991 u50 50),Z4034⟩,⟨Z1403,Z2307,Z3337,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
