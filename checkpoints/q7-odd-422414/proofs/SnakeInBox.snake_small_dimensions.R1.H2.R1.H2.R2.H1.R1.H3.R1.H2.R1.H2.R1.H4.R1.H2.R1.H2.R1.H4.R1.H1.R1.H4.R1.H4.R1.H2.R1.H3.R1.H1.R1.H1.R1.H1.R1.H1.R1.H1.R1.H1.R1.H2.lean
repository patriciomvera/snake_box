import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2564240 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119859250413626) (lf 141838208024582) (lf 141838208024582)) (lf 58827026571307) (lf 62128917192777) (lf 139104933028083)) (node (lf 87420906365063) (lf 32439284441139) (lf 12765570287405265141786) (lf 3522841)) (node (lf 12416458905) (lf 33539064422427) (lf 15101198496) (lf 3244381)) (node (lf 10805829787) (lf 14027399305) (lf 139104396091627) (lf 102264245534736))) (node (node (node (lf 13745036271623) (lf 119860592590926) (lf 13745036271623) (lf 13745036271623)) (lf 4094009387) (lf 8855446076609906966728) (lf 13872528070709319761976)) (node (lf 82209907429036952849072136) (lf 837769598330101906) (lf 68725987057749) (lf 3244331)) (node (lf 50031738740763) (lf 1548349) (lf 1612345848116068390) (lf 3309929)) (node (lf 123705863954589) (lf 129206509461643) (lf 1974447) (lf 113259898847256))) (node (node (node (lf 10403029131) (lf 128657893703776) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 139104664395965)) (node (lf 12013756563) (lf 16443154581) (lf 139103053766813) (lf 3522871)) (node (lf 120407194820747) (lf 1135011022027194524) (lf 13282196226605859799080) (lf 3539313)) (node (lf 30239724216359) (lf 13758980237) (lf 13577380161131920359472) (lf 131951865233436))) (node (node (lf 918828892453707914) (lf 1450033) (lf 1720518) (lf 8658034785)) (node (lf 1253511) (lf 66524279136281) (lf 6510338079) (lf 3342663)) (node (lf 121508719763613) (lf 13893181639) (lf 1630361895557480490) (lf 3219847)) (node (lf 3825541159) (lf 14027448523) (lf 133605898215603) (lf 138549069316126)))) (node (node (node (node (lf 9799024774) (lf 131953878499386) (lf 9799024774) (lf 9799024774)) (lf 58827831861259) (lf 123709085573321) (lf 139104933028053)) (node (lf 113810124972175) (lf 32439284424723) (lf 120410684874907) (lf 3408159)) (node (lf 17044376608787) (lf 11584834534455803985946) (lf 194620672491619) (lf 3440993)) (node (lf 1318945) (lf 50033081294923) (lf 139104396091597) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 131955220676686) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 1728595) (lf 16712106168)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 68725987057693) (lf 3359023)) (node (lf 87421711769747) (lf 68723570860077) (lf 15638257863) (lf 3457387)) (node (lf 123705863938201) (lf 1053955576194228362) (lf 1892559) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 7852433491) (lf 139104597278908)) (node (lf 29139004497941) (lf 1396146674501828646) (lf 123709890863261) (lf 3473723)) (node (lf 6862900449933387776138) (lf 4228309039) (lf 136905372803273) (lf 3473779)) (node (lf 56628540203047) (lf 14832738445) (lf 16175145137) (lf 95668115193886))) (node (node (lf 43431850270727) (lf 62125695672337) (lf 66526963769417) (lf 3227907)) (node (lf 1499283) (lf 11511308765289616048152) (lf 1843297) (lf 3408207)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 15772442795) (lf 3473789)) (node (lf 11879653543) (lf 113813078204559) (lf 133605831098546) (lf 123156980039726)))) (node (node (node (node (lf 9597689991) (lf 1785946) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 132505178595473) (lf 1117027414004367540)) (node (lf 96217938911367) (lf 11289920815357093109778) (lf 120960977551514) (lf 3522847)) (node (lf 32437539397651) (lf 103916399583387) (lf 15705358563) (lf 3539297)) (node (lf 18144022437905) (lf 12175328513094859710474) (lf 1135039063399416012) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 123159932829786) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 1522279351851835410) (lf 2072701)) (node (lf 3422773267) (lf 12416622771) (lf 123709890978005) (lf 3506479)) (node (lf 102814874558611) (lf 139100906021045) (lf 1044962122311188646) (lf 3244397)) (node (lf 1008894837821505688) (lf 6241755211) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 11142112670088899641358) (lf 14832804051) (lf 1056863)) (node (lf 117108525703317) (lf 12416639155) (lf 9298167940976811344076) (lf 3350935)) (node (lf 8043618172539877081226) (lf 1679561) (lf 1080992019110232232) (lf 3309941)) (node (lf 100616656707719) (lf 44535523139599) (lf 64329148555315) (lf 113260301500446))) (node (node (lf 25840603750411) (lf 132503030849681) (lf 1794139) (lf 3449251)) (node (lf 1499271) (lf 136901614297241) (lf 106390194929471084095537184) (lf 3539279)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 62129722712141) (lf 3441023)) (node (lf 12416589993) (lf 62127843434573) (lf 66528306159669) (lf 119858981978166)))) (node (node (node (node (lf 11208351879) (lf 1966192) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 132506252353737) (lf 66528305946681)) (node (lf 44531361898509) (lf 102816619585683) (lf 53332555817037) (lf 3260709)) (node (lf 32437673615379) (lf 103366643826842) (lf 57731273482279) (lf 3342691)) (node (lf 53328528777241) (lf 120410282221707) (lf 1135039063399170220) (lf 86871619387416))) (node (node (node (lf 5033287691) (lf 133055537627226) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 16309248211) (lf 14020102025498824769596)) (node (lf 12013707411) (lf 12685090997) (lf 139103053766869) (lf 3408183)) (node (lf 120409073885339) (lf 139100905971869) (lf 62129454243881) (lf 3408241)) (node (lf 1482921) (lf 7315496973) (lf 70926083956785) (lf 119857237147676))) (node (node (node (lf 95118293049483) (lf 133057014022256) (lf 95118293049483) (lf 95118293049483)) (lf 11879702671) (lf 14832803989) (lf 8658067577)) (node (lf 1253523) (lf 1515577) (lf 9298154428528259072156) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 59930564976683) (lf 3449251)) (node (lf 1035923583082487942) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 128653464518686))) (node (node (lf 43433863667727) (lf 1080961229026328744) (lf 12765570287955625001034) (lf 3383707)) (node (lf 10805780629) (lf 1116994424494424216) (lf 123709890896033) (lf 3440987)) (node (lf 10551960982613844549658) (lf 14027399367) (lf 68727060930637) (lf 83572547584016)) (node (lf 15637881001) (lf 53331750412305) (lf 68727597867061) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 62128917192721) (lf 136905641320661)) (node (lf 96216999387271) (lf 63225610018867) (lf 121510733439179) (lf 3244315)) (node (lf 12416393353) (lf 32439015923739) (lf 123709823778976) (lf 3318163)) (node (lf 10805829775) (lf 15638012041) (lf 132507057873101) (lf 1179664))) (node (node (node (lf 40133852274697) (lf 123159127523406) (lf 40133852274697) (lf 40133852274697)) (lf 7315234859) (lf 8265082710607389065360) (lf 136905641238713)) (node (lf 6493974569610265067656) (lf 1089971177462849682) (lf 53332555767837) (lf 3309867)) (node (lf 50031738707987) (lf 33539064504349) (lf 1612345298024710182) (lf 3359083)) (node (lf 123705863954585) (lf 129207314768011) (lf 1925351) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 1744981) (lf 139104127525053)) (node (lf 14161240211) (lf 1499191) (lf 139103322218709) (lf 3211577)) (node (lf 120409073901723) (lf 4228341815) (lf 136905372803303) (lf 3359091)) (node (lf 56628003282983) (lf 14832771277) (lf 16175177961) (lf 133051376877596))) (node (node (lf 918828892453732493) (lf 62125695688749) (lf 66526963769429) (lf 8657969249)) (node (lf 1499289) (lf 66524279119897) (lf 6376087631) (lf 3162443)) (node (lf 121508719730837) (lf 15503794375) (lf 15906726115) (lf 3375485)) (node (lf 3825606697) (lf 14027448519) (lf 134156727894226) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 10994520702001000833034) (lf 114912858284177) (lf 139104933028021)) (node (lf 96217938911371) (lf 63225878470707) (lf 120960977617098) (lf 3440927)) (node (lf 17044376608779) (lf 11584834533905444192282) (lf 194621209362531) (lf 3473761)) (node (lf 18144022470681) (lf 58829174317131) (lf 139104396091565) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 133054732320846) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651596) (lf 63228026200147) (lf 136905574121656)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 68725718556701) (lf 3408175)) (node (lf 87421711769739) (lf 68723570860061) (lf 15504007367) (lf 3506539)) (node (lf 123705863938193) (lf 1053962173263995018) (lf 1892527) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 131956831289446) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 6241853525) (lf 139104060407996)) (node (lf 46731190542357) (lf 1396149973103861798) (lf 139103322218653) (lf 3506491)) (node (lf 8043492070650799079562) (lf 4228309023) (lf 136905372803241) (lf 3506547)) (node (lf 56628003266567) (lf 15906480269) (lf 132507057856721) (lf 100066161770526))) (node (node (lf 25840603766799) (lf 62125695639569) (lf 53332287234073) (lf 3293443)) (node (lf 12282224775) (lf 136901614297269) (lf 53332555800657) (lf 3440975)) (node (lf 8117414157133615939732) (lf 1646665) (lf 1062978719843958954) (lf 3359103)) (node (lf 12416524455) (lf 936862535504150670) (lf 2007157) (lf 102266795671606)))) (node (node (node (node (lf 1122439) (lf 1835104) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 132506252353741) (lf 1135041812513849524)) (node (lf 113810124955783) (lf 102816619602099) (lf 120410617757850) (lf 3178789)) (node (lf 50029725442067) (lf 102816351084699) (lf 16242229475) (lf 3162467)) (node (lf 53328528793625) (lf 12175328519691929477130) (lf 1135039063399415980) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 14698586323) (lf 68727329366077)) (node (lf 5570256915) (lf 12685058227) (lf 123709890977997) (lf 3522863)) (node (lf 120407060603027) (lf 103916399599773) (lf 1908841) (lf 3342701)) (node (lf 1008894837687255184) (lf 7315497035) (lf 70926084186217) (lf 102265050841116))) (node (node (node (lf 7453250302387237781643) (lf 131957099724906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11142112669538808283150) (lf 16443416787) (lf 1056831)) (node (lf 954862087250813074) (lf 12416639143) (lf 8265136760400524181660) (lf 3547567)) (node (lf 1286173) (lf 1745097) (lf 1925227) (lf 3252619)) (node (lf 127005875314855) (lf 44535523106831) (lf 64329148424243) (lf 119857371365406))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 51133398278171) (lf 3482023)) (node (lf 819742003801768070) (lf 136901614280857) (lf 106390194929471084095471648) (lf 3162451)) (node (lf 1302559) (lf 5973352521) (lf 62129722712109) (lf 3473791)) (node (lf 11879653513) (lf 53331750412361) (lf 68727329415253) (lf 123157516910646)))) (node (node (node (node (lf 1368199) (lf 1982578) (lf 1368199) (lf 1368199)) (lf 1053937981860438154) (lf 123709085524113) (lf 13872528070710125199448)) (node (lf 26939175854089) (lf 133603213631667) (lf 68725987057755) (lf 3309861)) (node (lf 50029859659795) (lf 103366643761306) (lf 56631493189671) (lf 3359079)) (node (lf 53328528777233) (lf 129206375243915) (lf 1974507) (lf 100065759117336))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 14698569875) (lf 14020102025498287898684)) (node (lf 1269907) (lf 16443187381) (lf 121510733455517) (lf 3424567)) (node (lf 102815008776339) (lf 139100905906333) (lf 66527500755017) (lf 3457393)) (node (lf 1482925) (lf 14027432139) (lf 13577380161132188991568) (lf 123155772080156))) (node (node (node (lf 112710479093899) (lf 136355548954736) (lf 112710479093899) (lf 112710479093899)) (lf 11745452199) (lf 16443416725) (lf 8658067569)) (node (lf 12282224793) (lf 31339772813337) (lf 9298167940976408625308) (lf 3293509)) (node (lf 103914654638235) (lf 56630151028807) (lf 1630362445917470794) (lf 3473785)) (node (lf 1035927981128999046) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 131951999451166))) (node (node (lf 87420906365067) (lf 1080961229026328720) (lf 104575551798932480008470554) (lf 3375377)) (node (lf 10268876937) (lf 1531963) (lf 15101296848) (lf 3473755)) (node (lf 86441664369572614550798350) (lf 15638012103) (lf 68727060930605) (lf 85771570872336)) (node (lf 15637749897) (lf 62127843434513) (lf 13724918087124272185396) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 123709085573325) (lf 136905641320629)) (node (lf 113809185431687) (lf 63225878454323) (lf 121510733439131) (lf 3391773)) (node (lf 828750302635262088) (lf 11584834534455804051498) (lf 1859683) (lf 3375457)) (node (lf 10671579279) (lf 1044949476249747592) (lf 139104127639757) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 126457662455886) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 8855378520966094717072) (lf 16712106216)) (node (lf 7674566190327676371080) (lf 1089973376486105234) (lf 68725987057741) (lf 3326251)) (node (lf 50031738707979) (lf 68723570860085) (lf 15638257891) (lf 3391851)) (node (lf 123705863954577) (lf 1053962173398221003) (lf 1925327) (lf 123155503644696))) (node (node (node (lf 13624254603) (lf 136354475212896) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 5973385299) (lf 139104597410012)) (node (lf 14161436819) (lf 11437260579666835947558) (lf 123709890928797) (lf 3359035)) (node (lf 120409073868947) (lf 4228341807) (lf 136904835915977) (lf 3391859)) (node (lf 56628540153895) (lf 15906513101) (lf 16175177937) (lf 136349911810076))) (node (node (lf 1171471) (lf 62125695688745) (lf 53332287332377) (lf 3162371)) (node (lf 12282224787) (lf 66524279021593) (lf 6376087583) (lf 3342667)) (node (lf 121508719730829) (lf 15503843527) (lf 130307900334251) (lf 3391869)) (node (lf 7046832169) (lf 14027448463) (lf 134156727894194) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 10994736874783114616842) (lf 132506252353743) (lf 1135043461982863572)) (node (lf 113810124955787) (lf 63225610002451) (lf 990912328639266970) (lf 3473695)) (node (lf 32437673631771) (lf 103916399648939) (lf 194621209395299) (lf 3490145)) (node (lf 18144022470673) (lf 58829979639883) (lf 132507057627309) (lf 128652524994576))) (node (node (node (lf 110512261177481) (lf 136353267253326) (lf 110512261177481) (lf 110512261177481)) (lf 11879686315) (lf 63227623530515) (lf 16712007864)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 105180088500219139439820828) (lf 3440943)) (node (lf 102815008792731) (lf 11658900734476825231388) (lf 15504007335) (lf 3539307)) (node (lf 123705863905425) (lf 1679437) (lf 1695919) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 133056342933606) (lf 11476885643) (lf 11476885643)) (lf 11142112670088899674150) (lf 7852466261) (lf 1139544861982818492)) (node (lf 86321931657363) (lf 1396149973036711974) (lf 139103053717661) (lf 3522875)) (node (lf 8043618172539944263826) (lf 4228243487) (lf 132506789159081) (lf 3539315)) (node (lf 56628540137479) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 102265185058846))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 66526963769369) (lf 3326211)) (node (lf 1302663) (lf 101717107875993) (lf 53332287299617) (lf 3457359)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 1941613) (lf 3383707)) (node (lf 11342766217) (lf 1712209) (lf 68727597867123) (lf 1490998)))) (node (node (node (node (lf 13355786375) (lf 1884262) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 123709085556881) (lf 1135043461982617780)) (node (lf 6420178585566483398790) (lf 133602945179827) (lf 1810525) (lf 3195173)) (node (lf 32437539397643) (lf 846779546229620890) (lf 16242262243) (lf 3228003)) (node (lf 53328528793617) (lf 120410416455883) (lf 1080994218401956012) (lf 138548129792016))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 16309199059) (lf 14020102025498824900700)) (node (lf 1220755) (lf 12148170901) (lf 139103322218715) (lf 3309875)) (node (lf 102814874558603) (lf 139100906021037) (lf 66528037642343) (lf 3285391)) (node (lf 160532187676712) (lf 7315529805) (lf 62129722695729) (lf 1277980))) (node (node (node (lf 86321394720907) (lf 136355146301546) (lf 86321394720907) (lf 86321394720907)) (lf 11879702699) (lf 14295916693) (lf 778303)) (node (lf 954862087519248530) (lf 12282388647) (lf 9298167940976811344028) (lf 3178821)) (node (lf 51131384569883) (lf 1745101) (lf 59930565173323) (lf 3375481)) (node (lf 100617059360903) (lf 43435743043599) (lf 1666395641519816786) (lf 123155906297886))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 51133398212635) (lf 3514795)) (node (lf 1253401) (lf 136901614182553) (lf 106390194929471083827036192) (lf 3359067)) (node (lf 18144022454287) (lf 7047094345) (lf 68726792478797) (lf 3506559)) (node (lf 15637815465) (lf 62127843434569) (lf 68727329415221) (lf 128655075131446)))) (node (node (node (node (lf 1630343) (lf 2031736) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 132505178546321) (lf 13872528070710125199416)) (node (lf 44533509398543) (lf 133602945163411) (lf 53332555816989) (lf 3326245)) (node (lf 32437673615371) (lf 846779546229620890) (lf 1612345848116297798) (lf 3424615)) (node (lf 53328528744465) (lf 129207314800843) (lf 1974503) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 16309182611) (lf 139104664527069)) (node (lf 1466515) (lf 12685058197) (lf 139103053766861) (lf 3473719)) (node (lf 120407194820755) (lf 851282596235411612) (lf 66527500754985) (lf 3482023)) (node (lf 12081004712) (lf 14832738507) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 138554572243056) (lf 95118293082253) (lf 95118293082253)) (lf 11745452175) (lf 1098999269653364884) (lf 8658067553)) (node (lf 1302681) (lf 66524279136309) (lf 6510338139) (lf 3342661)) (node (lf 121506840682651) (lf 56630151012359) (lf 1630362445917470762) (lf 3539321)) (node (lf 1035927981531652230) (lf 12322848423038629232654) (lf 134706483716307) (lf 133051511095326))) (node (node (lf 96216999387275) (lf 1080961229026295952) (lf 12765570287955625000986) (lf 3490065)) (node (lf 12416393365) (lf 33539064487979) (lf 15101296800) (lf 3490139)) (node (lf 10551960982613844549646) (lf 13490512009) (lf 13429788191944845393964) (lf 86871082516496)) (node (lf 1400875) (lf 62128917192781) (lf 13724936101522781667380) (lf 1523770))))) (node (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 114912858316945) (lf 139104664576213)) (node (lf 96217938927759) (lf 63225475784723) (lf 121510733373595) (lf 3359007)) (node (lf 1269787) (lf 11584834534455804051482) (lf 63229100089443) (lf 3408225)) (node (lf 87971601793166) (lf 1663051) (lf 139104127639725) (lf 119856431841296))) (node (node (node (lf 110510650499207) (lf 128656685744206) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 8855446076609772716176) (lf 136905574121656)) (node (lf 7674638247921714299016) (lf 1482805) (lf 53332555702301) (lf 3457325)) (node (lf 85231410240267290920763402) (lf 33539064438813) (lf 128108608643271) (lf 3441003)) (node (lf 88521223381137) (lf 981897982156300426) (lf 1925295) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 138553498501216) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 6241820755) (lf 139104597409980)) (node (lf 15944596496403) (lf 1396149973103861810) (lf 139103322218701) (lf 3391803)) (node (lf 120409073868939) (lf 4228341791) (lf 136904835915945) (lf 3424627)) (node (lf 30239724199943) (lf 15906611405) (lf 16175145169) (lf 138548935098396))) (node (node (lf 25839664226311) (lf 62125695688721) (lf 66526426865689) (lf 3187075)) (node (lf 1302675) (lf 11511025036863824265240) (lf 6375989279) (lf 3359055)) (node (lf 6936696433977169445004) (lf 13893165191) (lf 130307900137643) (lf 3416479)) (node (lf 7046897705) (lf 13893198023) (lf 134156727763122) (lf 1425454)))) (node (node (node (node (lf 4765048839) (lf 1687630) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 123709085573265) (lf 1135043461982863540)) (node (lf 113811198697611) (lf 63225878437907) (lf 120960977617050) (lf 3490079)) (node (lf 50029859676187) (lf 103916399648923) (lf 133606435250403) (lf 3514795)) (node (lf 53328528793629) (lf 50033081278475) (lf 139104127393965) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 138552290541646) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 63228026183699) (lf 136905574121656)) (node (lf 1204243) (lf 7852236853) (lf 105181121517887267174711324) (lf 3457327)) (node (lf 120407194837147) (lf 103916399665309) (lf 15503777959) (lf 3178861)) (node (lf 725166411895472272) (lf 5436448843) (lf 1080992568866095278) (lf 86871887822876))) (node (node (node (lf 13624369291) (lf 136354877866086) (lf 13624369291) (lf 13624369291)) (lf 11142112670088899674126) (lf 7852499029) (lf 1139544861982818492)) (node (lf 99516339658901) (lf 101717107957927) (lf 139103053652125) (lf 3309885)) (node (lf 8043618172539944263818) (lf 178126521466952) (lf 136904835670185) (lf 3277173)) (node (lf 100617059377319) (lf 1695823) (lf 1990771) (lf 1294366))) (node (node (lf 43433863553039) (lf 97318524493969) (lf 66526426767385) (lf 3350935)) (node (lf 1499295) (lf 136901614297257) (lf 106390194929471084095537232) (lf 3490127)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 68727060930667) (lf 3408255)) (node (lf 15637749927) (lf 53331750412365) (lf 66528306159701) (lf 113261912113206)))) (node (node (node (node (lf 1171591) (lf 1917034) (lf 1171591) (lf 1171591)) (lf 129205167055019) (lf 132505178579089) (lf 2039929)) (node (lf 7600842263877932630150) (lf 133603213615283) (lf 53332555817045) (lf 3227941)) (node (lf 50031738724379) (lf 103366643826858) (lf 1892455) (lf 3309923)) (node (lf 18143888220177) (lf 113813212455051) (lf 1135037413930401964) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 133605361361107) (lf 14020102025498824900668)) (node (lf 10403094675) (lf 16443154611) (lf 123709890977949) (lf 3359031)) (node (lf 120407060603019) (lf 139100906021021) (lf 62129454243913) (lf 3375473)) (node (lf 1417385) (lf 7315628109) (lf 62129454063665) (lf 113260167282716))) (node (node (node (lf 112709673787531) (lf 138554169589866) (lf 112709673787531) (lf 112709673787531)) (lf 11879702695) (lf 16443482325) (lf 210015311609918)) (node (lf 12282175635) (lf 101167352135846) (lf 9298167940976811278492) (lf 3195205)) (node (lf 51131384602653) (lf 14228750536) (lf 59930565173291) (lf 3424633)) (node (lf 819750800968704134) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 126454441230366))) (node (node (lf 43432789794823) (lf 797232803100295312) (lf 50033349713947) (lf 3547567)) (node (lf 10330428900450345582600) (lf 833265998702641304) (lf 106390194929469984315408416) (lf 3391835)) (node (lf 10551960966121102983182) (lf 7047159881) (lf 68726792478765) (lf 3539327)) (node (lf 12416524425) (lf 62128917192783) (lf 68727597867093) (lf 131953610063926)))) (node (node (node (node (lf 13356032135) (lf 2064508) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 132506252353681) (lf 13872528070710125068344)) (node (lf 82209907429036952849072140) (lf 133603213598867) (lf 68725718605853) (lf 3162411)) (node (lf 50029859659787) (lf 102816283967642) (lf 1612345848116297766) (lf 3457383)) (node (lf 88521357631633) (lf 120410416439435) (lf 1974479) (lf 1245208))) (node (node (node (lf 9597722763) (lf 126458870415456) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 133605361344659) (lf 139104664527037)) (node (lf 1728659) (lf 16443220149) (lf 121510733389981) (lf 3506487)) (node (lf 102815008776331) (lf 1135011022429913260) (lf 66528037642281) (lf 3506545)) (node (lf 1368103) (lf 15906480331) (lf 13577380161132188794928) (lf 128653330300956))) (node (node (node (lf 112710479126669) (lf 138555109113976) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 1728711) (lf 8658034801)) (node (lf 12282175623) (lf 66524279136297) (lf 6510338127) (lf 3211591)) (node (lf 121508719730843) (lf 1468216364308684806) (lf 1630362445917274154) (lf 3187075)) (node (lf 1384489) (lf 114912858300615) (lf 134706483585203) (lf 136350046027806))) (node (node (lf 113809185431691) (lf 1466419) (lf 12765570287955624935450) (lf 3522833)) (node (lf 10805780617) (lf 33539064487963) (lf 123709823778976) (lf 3539291)) (node (lf 10551960982613777399822) (lf 15638077641) (lf 13429788193594314162220) (lf 100065222246416)) (node (lf 32438747504683) (lf 62127843418129) (lf 13724936103172250435636) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fa2430c43908c1 0x1f9a3f4c78904ce 0xf5a431c78304ce 0x1182432c3f709be) (w 0x218c2e0486786b2 0x21ae3b6871a90d3 0x1ab2343c76d0d0d 0x14d4422486d8eb2)) (q (w 0x11b43d3486f907e 0x210c23687aa90e3 0x21c441f47ab90b6 0x1d643ab4871909e) (w 0x21d63b686a890e7 0x1c263ab87590e11 0x14d430d475789ea 0x21e6343870490ef))) (q (q (w 0x1dac32b487b82fa 0x1db4382487d8cf2 0x22063b6876a90ff 0x13d4441c6570e0a) (w 0x1b163b686c4910b 0x221e3ed84030ef9 0x6d436d87030d35 0x19cc38f4889869e)) (q (w 0x1d52446c5231117 0x223e32b88819102 0x1cda448c4390915 0x22563b588938eda) (w 0x225e203840b06ad 0x17a244cc3cd06ad 0x19dc348489b8182 0x1b643a987308d23)))) (q (q (q (w 0x19f244ec34f0afa 0x724126467d8e1e 0x22860fe831a913f 0x195a43ac8750e6d) (w 0x1a3c33a87758eea 0x1abc39e868c9147 0x229e1a287e6914b 0x1fb4454c34b0f9d)) (q (w 0x22b6090817a9157 0x1fc01f827d0481 0x22be0de8049011e 0x93a434c53510d1) (w 0xa7c00448b1840a 0x22d61b288329167 0x18da45bc2bb0c29 0x22e632c85f9064a))) (q (q (w 0x22ee132853f0b79 0x14842dd88930e35 0x22f632c856f0a6a 0xa8245fc8a502f5) (w 0x1ab412848c18562 0x6a440948c3869a 0x204c25a881e918b 0x1d4c36c48c79022)) (q (w 0x12b6256834f0e02 0x232640f83370ff9 0x232e3b287670e0d 0xc62466c5490c49) (w 0x22c00448cf866e 0x234e33c876291a3 0x1bb246ac70f0e19 0x106428046ed8e7a))))) (q (q (q (q (w 0x1bbe38786ee91af 0x19c435d46b18d62 0x236e43c84f291b3 0x4cc46ec1370011) (w 0x23863b686f491bf 0x19d436548e38e0a 0x1b1e3b386c68d97 0x22365c6cb0df9)) (q (w 0x1d8a472c131026a 0x4ac00448e791c2 0xd5a094c12911d3 0x140426384c30812) (w 0x1dc432b48eb89fa 0xd5a476c6710ee3 0x203a477c4c70986 0xe5424848f1873e))) (q (q (w 0x19cc35748f3897a 0x23de16c82ca91eb 0x5360a780070299 0x203c0a7c5ad0fcd) (w 0x23ee202835691f3 0x50400448fd901e 0x1ada480c13d11ff 0x19d435f49038eda)) (q (w 0x1a2a482c68f0596 0x19dc3a0490791b2 0xd1c3e747418b82 0x1abc39e87729213) (w 0x242e12886af8cae 0xd5a486c6770d65 0x1d9c3b2490f897a 0x19d633a868e9223)))) (q (q (q (w 0x6d436187610d29 0x244e36a834e8d1f 0x19be0da866f0d39 0x61a34ec39f0921) (w 0x180431449158116 0x24660468008922f 0x246e09f813b0011 0x1f9a48ec919101d)) (q (w 0x1b1c35c491f8692 0x248e30085e49243 0x23460c380e711a1 0x1c14492c76d0dcd) (w 0x24a63b386f6924f 0x13ea495c6591039 0x152447783570826 0x18a4316892d8c12))) (q (q (w 0x24c63008624925f 0x1a32499c65f1039 0x24de1ed89358dda 0x24e640986611039) (w 0x944436c86d0d75 0x58c06a493b8596 0x1f920b1c2bd08b2 0x1f3215ec7c9068e)) (q (w 0xaf615e834d068a 0x1f9a3f2c39f0915 0x148249ec7cf069a 0x141c3ec493f8a6a) (w 0x21024a1c7dd1283 0xad406a49458a0e 0x1eec0878830856b 0x944452817c928f)))))) (q (q (q (q (q (w 0x228c0be4949869a 0x1cee339873a9297 0x1eec423849f1061 0xd4c1aa8426929b) (w 0x253e3b68722884f 0x254619582050611 0x1d1a4a9c4290925 0x12405149558eb2)) (q (w 0x1db43a149578086 0x25660f882768edb 0x1d8a4adc0930011 0x1db439b494f929e) (w 0x257e219835692bb 0x25863a287670d71 0x18e4469c8d30e85 0xa2c19585d712c7))) (q (q (w 0x1c2427b49658ca2 0x259e3aa862089ef 0x3b44b4c0e70011 0xac415c831892d7) (w 0x94c43682c492db 0x21b632a828b040a 0x1a4c4b7c75f0cc9 0x81c4b8c1b50002)) (q (w 0x11b430f42018402 0x1d163b38744840f 0x19542eb8961058d 0x25d6102825292e7) (w 0x19542eb89610599 0x199c332800092ef 0x199e48887388ccb 0x136a39cc5ed0bb1)))) (q (q (q (w 0x50c24744db88a2 0x228619088a092f3 0x224bdc1c90595 0x19dc366497d8176) (w 0x13dc17082068cef 0x724291420788da 0x1b3633986bc89ef 0x9424bfc0ed0011)) (q (w 0x99c2e0498190ea 0x224c37349838806 0x224e2f586448dcf 0x243a4c2c5810c89) (w 0x261e245890f8972 0x26260a2843b0925 0x224e2ea856d1125 0x123a4c5c06b0f11))) (q (q (w 0x1cf4394498d828a 0x15844c8c6c9131f 0x192c15f86449327 0x1b36366871e932b) (w 0x192c32282bf0c21 0x2666102855e932f 0x26462af89910611 0x1ae4392c7670e49)) (q (w 0x267628385609337 0x1d1e3a387590e4d 0xc124cfc5d50ab6 0x21d412749a18cee) (w 0x256e046895a90eb 0x1bca4d1c4570c95 0x1b8a379c6d50ebe 0x103427d46e38ebe))))) (q (q (q (q (w 0x269e2b7863a934b 0x23fa4d4c1fd063d 0x122c24888ff8186 0x207429986249357) (w 0x2072434c8690b82 0x16a40ee49ad85c2 0xe7c40849af8b5a 0x3a43e7800909ca)) (q (w 0x3bc3e749b181de 0x203c4dac4e71367 0x124a4d8c01b1362 0x15bc2df49b78872) (w 0x1c763ac871c9373 0x1d66407840911f9 0xd841ab84b309f5 0xe141ab48fd8866))) (q (q (w 0x76425981ef03da 0xfac04785a90922 0x13ea47ec43311fa 0x243ac88fd090a) (w 0x23f6407843b0866 0xfac4ddc36106ad 0x124c3f280470966 0x26fe2598356937b)) (q (w 0x224e0c4b109f5 0x27044de89c381d2 0x237c0d784fc937b 0x1d6425880e3091a) (w 0x204447e89bd081e 0x1f3c27084e51026 0x6c4da880f01de 0xcac3da48fd9362)))) (q (q (q (w 0x26d62d681dc9363 0x6c47e846106ca 0x27062838522937b 0x1f3c00d89010925) (w 0x7c1f549c59022 0x138c4e240198032 0x26f64de880f09ce 0x24e40780931239)) (q (w 0x2476407801b135d 0x23f4219881109c6 0x644da49c5937a 0x23f440787590b52) (w 0x6dc0314019938a 0x96c2d5805303b6 0x2404468808b034a 0x24ea468c4b70966))) (q (q (w 0x1e0c170886300de 0x106c3cf881d1032 0xe1406e862b0832 0x7ac0f781ed0c26) (w 0x7740eb83630372 0x12d41ab88d10fce 0x19544d580090966 0x271447e87ed037e)) (q (w 0x10e421d84e70f9e 0x26f400c84e31022 0x137c48e40198036 0x6647e80191026) (w 0x17ac2f686251039 0x1e0c1fd88bc83db 0x207427d80a7118e 0x20643168813008a))))))) (q (q (q (q (q (q (w 0x137c27188170752 0x95c2d385a103d6 0xd441bc837d06f6 0xda40ee81db101e) (w 0x6fc29783e7102a 0x7c1ac801911fa 0x139c4b587ce803f 0x7c1f4804b101e)) (q (w 0x10ec230401f8032 0x26bc40741dd803e 0x77440884e304af 0x95a0eec00911fa) (w 0x21b21f3c8fd09ce 0xc7c40e87fd05c2 0x6e40f582a30c5a 0x6fc3f381d700de))) (q (q (w 0x14400388fd0fda 0x7741d18817009e 0x118421c881b0032 0xfa62718811003e) (w 0xa2c40f85ed12ed 0x18443fe833d0c9e 0xa8c316831f103a 0x6dc0dc81eb0b2a)) (q (w 0x16ac40a81db0a0e 0x106c0d0878307d2 0x13ec27e837f0832 0x118424184391036) (w 0xe8c40b80dd0f3e 0x137c27188131022 0x1c00f87ed037e 0xf9c3e78351009e)))) (q (q (q (w 0x640ee805106a6 0xf9e47e825711fa 0x137426f88f11021 0xd5c219846087d3) (w 0x7c27188110732 0x95c00c81dd07ce 0x16f200cc01b11fa 0x7e126851f0aae)) (q (w 0xbe20eec4fb1025 0xef42474257836e 0xf9e10287fc85f3 0x14be2b585a30a25) (w 0xd5a2abc75909f5 0xaec309486d88a2 0x26fa45ec6250c5a 0x6dc13d48d18962))) (q (q (w 0x1944434427b84fa 0x19e439b827d90c6 0x23c607689aa90d3 0x22f40f682071039) (w 0x6240d984c1103e 0xd5c0c3837f0816 0x11441f583ed0786 0x3bc3f6865108be)) (q (w 0x206c06e879f011a 0x23c424a8141136e 0x13843e7896b07d2 0x124c40984df101e) (w 0x1f3c4b583e90282 0x230a103c81309c2 0x14cc0e4851f0e3a 0x3fc07183850fda))))) (q (q (q (q (w 0x1f3c03f81af10c6 0x206440b85070012 0x19400b80930a02 0x16b42cf85a5102a) (w 0x16a41f5881b11f2 0x118405f84830872 0x12dc1e7840906c2 0x81c25984b106ae)) (q (w 0x1ff413f831e81ff 0x9f21f4c96512e6 0x14c440a81c91302 0x218c17083e90a0a) (w 0x7b440c881d0c1a 0xfb41bf8419117a 0x206c00c86550a02 0x141c40b427d8fce))) (q (q (w 0x9f2461c8150c1b 0x60c03d808b0092 0x258c2ec427d80ca 0x23f6328828b0656) (w 0x205448ec59d1031 0x86440b85070ade 0x18e431a83210636 0x99c48e493b8ca2)) (q (w 0x141c037824f102a 0x86410a88170fce 0x176413f831f03fa 0x1d8c33c86a90e86) (w 0x195447e87fd1276 0x1adc2d388688d53 0x141c1fd82c7102e 0x18a440a881905b2)))) (q (q (q (w 0x174440e85450a92 0x1aa42f585ed03da 0xb1a2e8c7830caa 0xa2c19583051242) (w 0xc6402987fd03fa 0x6ec15c82b100c6 0x18a42a782d905ee 0x17ac2f681ed103a)) (q (w 0x1aa63f687b50caa 0xb84434c6291039 0xa8c4b982b70562 0x18e4190831904fe) (w 0x1ff43a186790ec6 0x174435488fd0baa 0x1ed43288187034a 0x1e7c3f684e70f9e))) (q (q (w 0x120c21c827d1036 0x231c24a842908be 0x1ed425a84e908e2 0x12cc2588357096e) (w 0x3bc3f680e7040e 0x3743cf896b0282 0x3fc40784e70f9e 0xe8c30683e884fb)) (q (w 0x2074170849300a2 0x125440d81ed117a 0x12c42748471118e 0x50425b87b5096a) (w 0xd040db82f687d3 0xa8430a831b0c5a 0x14442f485e3056e 0xfa44db80510746)))))) (q (q (q (q (q (w 0x11841bd8363102a 0x1fb40a0879f04fa 0x3bc4b580e701ba 0x3fc40784e70f9e) (w 0x12c425a84b306ae 0x118207fc207096e 0x9f6004801d803a 0x123c02783e98176)) (q (w 0x174607f84390916 0x123427d83df08c1 0x1f3c273880f07d2 0xf7e07f820712d6) (w 0x122a306c0ff091d 0x3fc1ef860d009e 0x203c3ac83ea87bf 0x50402387cf09ce))) (q (q (w 0x25742df460d809e 0x19440f6856f0baa 0x182c0f882f683db 0x15b440e86450c5a) (w 0x19442e085bf0a6a 0x224c2ad46a984c2 0x19e439187431127 0x7b440f86a90e6e)) (q (w 0x642d7825f04c2 0x2054283881907da 0xdfc20c8531102e 0x3bc06e84fb0032) (w 0xd5c28a84e70f9e 0x14402583a3101e 0x12441c3839f0732 0x206c07f82070c1a)))) (q (q (q (w 0x10cc22f84290ba2 0x139c2ab401987be 0x10cc00c896b0f9e 0x6610380ff07be) (w 0x16f416589030e6d 0x7b626e81dc81ff 0x1892103c6cd0595 0x155e29983df8bd6)) (q (w 0x1cdc3b185bd0c6a 0x14cc31645d18ca2 0x1c6c165852105b2 0x19542e886790d6e) (w 0xb8429a80fe8ba3 0x218c2b785d1103a 0x16940e48819102e 0x207c47c85ad0b3e))) (q (q (w 0xd941b0881511de 0x1fb432a865106b2 0x125406e879f01de 0x203c0f68501034a) (w 0x204c27287cf09c6 0x3fe00c881109ba 0x1cdc356871f003d 0x1af433c86710ce6)) (q (w 0x14d416586b70d76 0x72432a865105c2 0x174615882f6803f 0x189431485e50a9e) (w 0x218c00f881d0c02 0x205c28888151032 0x167c22084d906ae 0xe8447c85a90b5a))))) (q (q (q (q (w 0x11841f58451077a 0x14040d081a501fe 0x1374409880f03da 0x39c271809312d6) (w 0x3743cf80ef0fda 0x6440884e50f9e 0x18a40fc855081ff 0x7c40e81ed8c4a)) (q (w 0x16941338815102e 0x118422988f90b52 0x3743cf80ef0fda 0x1d6420484e50f9e) (w 0x103440c840f0f06 0x204c271880f01fe 0xf8c00c881109ba 0x2044271880f01fe))) (q (q (w 0x263c2af40198032 0x3fe20488fa803f 0x18ea1d0c7410d65 0x1b52306c6790ec6) (w 0x19461a7800112de 0x19c62d585a70a21 0x1904339c2bf0c29 0x1aa620c83568cf3)) (q (w 0x13f2356c07b030d 0xc7a359c5010786 0xc8432546b78536 0x1b562a786248d9b) (w 0x1c6e03d81a5030d 0x207a016c02d06ad 0xd5426b471f8cba 0x100c27a44d589aa)))) (q (q (q (w 0x1c8e21c848e89af 0x178a3a0c70f0e7d 0x12d4324474388ae 0x18940fc86288eb3) (w 0x1f8c035877e91f7 0xf0c1e480a691fb 0x247607880089207 0x21e4278492181d2)) (q (w 0xbe4249487982f2 0x24ee14d85e885f3 0x187a4aec7670d11 0x13c230fc6571102) (w 0x24a43b748819106 0x259632b847912c7 0x25be26e865d0936 0x25ce1c4838f0ca1))) (q (q (w 0x123c245804f0751 0xb1c483817c92ef 0xadc2ef8610920f 0x13f40d584249303) (w 0x26ae1aa835309f6 0x176a4d7c3c70b2d 0x1bd24dac5610606 0x1172306c4790c1a)) (q (w 0x15bc2ad46f588be 0x541be8030937b 0x4841a38178802b 0x1bde4ae86f6937f) (w 0x11fa354c4130d51 0x1bea4aec38d021e 0x158423c87290e7a 0xafc18b4729871a)))))))) (q (q (q (q (q (q (q (w 0x4340bc49c5856e 0x1d5c31049c7868e 0x1e5a3abc53508da 0xc24e4c779031a) (w 0x4605680a90022 0x1d2a4e5c49b08fd 0x1d2e37e85d50e1e 0x1792386c7410e19)) (q (w 0x10042dd47418536 0x23b435d49cd8a6e 0x228c0bc46bb858e 0x273e1fb85ba91db) (w 0x14a4e8c49d1101 0x86435b49d380aa 0x275e1f984f493ab 0x195a4ecc46d09e1))) (q (q (w 0x12a444049db8ede 0x277e24d888093bb 0x1d963b287670edd 0x278631a876f8cae) (w 0x18da36ec6dd069d 0x172c31249e38ec6 0x1dac43f84ee93cb 0x195c3b2863a8ed7)) (q (w 0x21fe10c88b28ecb 0xc2c4f3c6770eed 0x1b4c36049e98cae 0x11824f5c2cd0d83) (w 0x18b24f6c01d06d2 0x223c43b49ef85de 0x223e00d81d890ef 0x4844f449f185ae)))) (q (q (q (w 0xd2c14d87e293e7 0x6e444742bd857a 0x238c27947e385ae 0xf1c1e284fa911f) (w 0x7b24fbc35713eb 0x225432b49f988a6 0x27ee29a851c912b 0xa5630282950bc9)) (q (w 0x189236cc6d9069d 0x114c31249fd8a86 0x2806300864493ff 0x292501c1210615) (w 0x7bc2a84a05804a 0x281e090847e83df 0x178a36dc6db069d 0xadc30a4a098a0a))) (q (q (w 0x2272505c5e30bd2 0x1c2430d4a0d844e 0x1dae3b586568e13 0x1bf2379c6f3069d) (w 0x51c24946fd8e1e 0x279e4f386568e1f 0x117215ec2bd0f91 0x279c183445d81a2)) (q (w 0x279e26186448f93 0x220c2794a0f8c0e 0x2846083847c9107 0x258e32b896308f9) (w 0x23bc3224a13822e 0xd961b28460942b 0x5ea50bc06d02f5 0xad249bc06d126e))))) (q (q (q (q (w 0x115c33c42b58172 0x26fe27289be8cf3 0x22ea4e5c4dd1395 0x198c26b48bb8cbe) (w 0x26ae26289aa89af 0x277a483c34b120d 0x139c49b49df89ba 0x1d5e3308756926f)) (q (w 0x2335c66b0001 0x19a4000466d8cda 0x19a634981b48003 0x6d2349c6950369) (w 0x1a640da46958d2e 0x6d634d81b48d2f 0xd3a115c6a70455 0x1ddc32b434f8dae))) (q (q (w 0x195e3b986568d33 0x8aa342c7670d09 0x1b4c33f422b8e7a 0x1a0636986808cff) (w 0x1a7a34dc75f0e25 0x1d84349469f8ebe 0xd3e3b0834e8d27 0x2353c7530e29)) (q (w 0x1d4c34a40018ea6 0x1b4e3a986d88d2b 0x19aa34bc7350d2d 0x1c0c36d466b8e06) (w 0x1a9636886a48daf 0x2602336c6d10cd9 0xd144a846d188a6 0x1b6e32e89de8db3)))) (q (q (q (w 0x1ba2381c3bd09f5 0xb4446047139252 0x1cd649489da8e2b 0x222239ec38d12c9) (w 0x86a3a9c53b0a7a 0x8bc1a0475f809a 0xc64117821a8ec3 0x1c0618767863e)) (q (w 0x1dde1ac83ea8ee7 0x1ad24a8c8950b7d 0x11443a146b58cd6 0x179422985e88e87) (w 0x260649a817a92cb 0x14ac23049df87ba 0x286e11e85949433 0x279e4f38a1d8c92))) (q (q (w 0x11fa50fc12d0631 0x45c31d8a2191ce 0x27f2511c32b093e 0x3940044a258c06) (w 0x2572514c0eb144f 0x10a45044a2b893e 0x28b60d584fe9413 0x179a517c0490435)) (q (w 0x26041ec4a318852 0x1d924c0c06d07f6 0x1cd423f47658ade 0x28d6392855a9467) (w 0x22424a8c56f12a1 0x10a42474a378776 0x13ea51dc1071473 0x18e251bc4b3146e)))))) (q (q (q (q (q (w 0x63449b4a3d9222 0x29062178972947f 0x16ec23c86fd0e7d 0x15bc1c6860c9487) (w 0x28f651e89da8c1b 0x17522e9c5d30c71 0x1b5c3904a458bd6 0x291e3a285d48e43)) (q (w 0x2222524c59d13d9 0x16ea525c57b0af2 0x15bc2dd4a4d912a 0x27fe2e389fe949f) (w 0x1912528c2b90379 0x294e3048a1d943a 0x11f252ac6090c89 0x192a52bc10f093e))) (q (q (w 0x255437c4a59857e 0x1d2e3a5847894b7 0x29761ac842908c1 0x1bcc2184a5f88f2) (w 0x1bce1c684788863 0xd5a3b5c3f70ed5 0x1172530c4cd099e 0x1cca22ec607086a)) (q (w 0x9cc0de47338cde 0x1872532c27514c7 0x78e29f85c103c6 0x110229fca5f10c9) (w 0xd8c533c461017e 0x29ae1bd8a6694d3 0x17f2536c45313d9 0x178a2fec621055a)))) (q (q (q (w 0x186a537c607086a 0xefc1d445fd8bfa 0x29ce05f800894e3 0x12be3698701095d) (w 0x22380c3c10149 0xedc5064a758876 0x29de29a85bb0b82 0xec61db83b10ab5)) (q (w 0x124253cc36308c1 0x86a53dc1470746 0x1f8a53ec31f066a 0xc623f1c615116e) (w 0xacc1514a7f8272 0x2a0e18f8a818636 0xb1a46dc8db02f1 0x22cc18f4a8584fe))) (q (q (w 0x2a26027831e950f 0x864545c1350635 0x2a3e06c8008951b 0x3143b94a9181c2) (w 0x2a4e2bc85ba8ee7 0xde45334a9587e2 0xd4c5344a9786a6 0x2a6621485d894d3)) (q (w 0xb5a54dc3870921 0x2d406a4a9d8536 0x24d41ec40b5820a 0x12fc25d8356953f) (w 0x1a54350820c9543 0x13cc465863a841b 0x191234ac4a90656 0xe1c44946a18b12))))) (q (q (q (q (w 0x224e24784910852 0x22f2465c4571179 0x75a551c3530a92 0x14c400d81eb05a6) (w 0x182c175862683af 0xd8c0eb862c954b 0x161c19a864a954f 0x182c19886489553)) (q (w 0xc6c06082a29557 0xdfc45e4aad862e 0x1a7c1054aaf86a6 0x25542ea4ab18cd2) (w 0xafc3094ab38ee2 0x2ade08388ec956b 0x189255cc33b0c95 0xbbc0de4abb8c12))) (q (q (w 0x2afe2a389ee957b 0x184a13bc22d04ed 0x6f2560c5510372 0x299a561c3390676) (w 0x10ac5204ac586b2 0x2b1e14c80089483 0x2b2627888e308fd 0x16362c682730b99)) (q (w 0x14fa565c23d0c91 0x122a29fc92511c2 0xd5a566c3c7077e 0xa6c18c4acf8786) (w 0x293e1fb8a4e95a3 0x2b4e30282970bcd 0x2804323833709a5 0x162c3234ad58c02)))) (q (q (q (w 0xd5c2c48a0095af 0x2b6e21b890f15b3 0x61a44ac8950b81 0x1472044c089033e) (w 0x7b256ec3590a0e 0x2b861ab8adf8c12 0x2256fc35315bd 0x1b8c1c84ae380fe)) (q (w 0x294c1ab43919226 0x294e1bf86248dc7 0xd5a572c28d0cd9 0xc6252ac90f14aa) (w 0xd845334ae7857e 0x1b443264ae986a6 0x2bae2f686388c9b 0xd3c00786df06bd))) (q (q (w 0xd4c269400f8a3e 0x14f40e2851e869f 0x1b5c3a885fa838b 0x18ec31a82af089a) (w 0x18d614f831e8a7b 0x176a36fc3bd10d9 0x1b5c3a8486d84fe 0x16ec38684f495db)) (q (w 0x1c2638484f495df 0x18b2578c5eb0bb1 0x286a579c54705ea 0x286e3248645078a) (w 0x135c386c70d0b81 0x14d42e04af58806 0x2be6459831895ef 0x1182365c6cb0611))))))) (q (q (q (q (q (q (w 0xd842304afb8906 0x189257fc43915fb 0x19dc1844b018c7a 0x2c1636082ca9607) (w 0x17e62fc85f71495 0x29ca583c11708f9 0xcdc3d84b098036 0x1ec624d849d0ff6)) (q (w 0x1e6a585c2150635 0x85c18f479b81ba 0x2c3e0268008961b 0x1e6e3fc846d0f35) (w 0x19b2588c219063d 0x19aa589c119023a 0xd5a58ac11b023e 0xc7a58bc4c9098a))) (q (q (w 0xc6a58cc31b0566 0xacc3244b1b8272 0x1244061848a963b 0x4b40d08186963f) (w 0x17f657685fc9643 0x52576c29f0631 0x5605280a903e6 0x2c8e0b680b702e1)) (q (w 0xa5e14b86050bc9 0x26f2592c38b0abd 0x30418b4a099412 0x45c36c40c18636) (w 0x43c272817a8db3 0x2ca60238008964f 0x2161b3808507d5 0x18921b3c90f091d)))) (q (q (q (w 0x2b040f648cb9196 0x15b42ae4ac1917a 0x2cb62f5862a9657 0xb2a597c2b70545) (w 0x17ac16c85d512c2 0x11824b0c6250c5a 0x5c0044b099612 0x22599c0bd1663)) (q (w 0x93a59ac147028a 0xe841284b37921a 0x26e410288748743 0x2ce61dd842290eb) (w 0x8d459dc2b30681 0x2cfe16a831e967b 0x224bfc13f12fd 0x11445674b41817a))) (q (q (w 0xa82567c4930922 0x2d0e2f485e3056e 0x6ca44dc43d1135 0x15dc31b4b4585e2) (w 0x1704130825e968f 0x17a25a4c3fb037e 0xadc2f44b4b8872 0x17a25a6c4390bc6)) (q (w 0x2d3e21c8b4d0542 0x148a5a8c2151505 0x5040c34b5386b2 0x2d5e1b1835696ab) (w 0x72e0e581c312e1 0x192432383c709a5 0x2d6628385d492e3 0x225adc38707d5))))) (q (q (q (q (w 0x1d142ec4b5d873e 0x2d86486824c96bf 0x264a5b1c28b0589 0x166c28849938a0e) (w 0xae417b4b658b3a 0x2ad25b3c62911f6 0x13042484ab58c82 0x29f653e831896d3)) (q (w 0x20fa5b5c4950921 0xc941824b6d8392 0x3fa5b7c3430502 0x192a5b8c501098a) (w 0x31c0ac4b738b1e 0x141c2eb40c78226 0x2dd630087408227 0x6f42c383350c8d))) (q (q (w 0x18a447d88c10562 0x18042f285e3018a 0x1bc03c877c96ef 0x1f44035878496f3) (w 0xfdc3c24b7996f2 0x2dee38f85c10806 0x94a5bec3fb0b81 0x247c3f646af8d5e)) (q (w 0x198c1fb8aee923f 0xd341a487ca95df 0x2e0603c894a96ff 0x2042485c1c91215) (w 0x2db43f94b838db6 0x1f3c0ca878296db 0x10e42f14b859026 0x1f4408687b6970f)))) (q (q (q (w 0x2b45c24b898ffe 0x218c5bd4b8b8312 0x1a3439d88191026 0x2dee00c8b8b02fa) (w 0x1f843e9896f0fa9 0xe9a5c5cb7916f6 0x2de45bd4b8d809e 0x1f9c0048047014e)) (q (w 0x2e3e48387fa96f7 0x16ea483c019120d 0x1fdc3f983f70cb6 0x1cec5c789070fde) (w 0x2de40c4817b0d1a 0x52c06980a702e2 0x2dec00180e1002e 0x6408382d90fce))) (q (q (w 0x2dfc15e4b7b89a2 0x1f8432d86ba857b 0x645bd87db0f96 0x57426c4b7b85b2) (w 0x2dea5bfc4fb0a02 0x25fc158827f057a 0x15b411e831b16fe 0x2e2c3f342bd9182)) (q (w 0x247c05384fb01ba 0xccc02584d905ee 0x15ac1208387074e 0x14cc2148b77057a) (w 0xd4c1a885a50b4e 0x7b421c837f0706 0x2304109859b0b46 0x23ec31482b1037a)))))) (q (q (q (q (q (w 0x18942f285e3018a 0x15ac5c6831a857b 0x25fe1098239046a 0x8fc2b58045074d) (w 0x169421c897f057a 0x166c2d181ed06a2 0xac40de88c10426 0x178c06288fb0c52)) (q (w 0xfdc1ec42bd8bca 0x16ec1fb880e92ff 0x273e33189ce96f7 0x1f3a4d0c9a10d31) (w 0x11fa5c5c80f00f2 0x1954329849d111e 0x82c33586a2911f 0x97c2d581da8d47))) (q (q (w 0x1c4e38983d883b7 0x11025c6c13f0635 0x1432242c48508a2 0x28844d34b8f8d36) (w 0x288632a8653071a 0x22aa5c8c5ab1029 0x168440c4b9381c6 0x17944b288b6972b)) (q (w 0x2e5e2d38816916f 0x225ccc7411035 0x1f9a5cdc08b0122 0x229c3fe41d583aa) (w 0x2e762d4880e914f 0x247a5cfc5ab0fcd 0xae418b4ba19736 0x2ab619a8aac9747)))) (q (q (q (w 0x2e4a4d1c9a30c21 0x2b2c3224b9381ba 0x2e8e1588ba29597 0x7ae0f881eb04bd) (w 0x20a2307c9a30c1d 0x1f1a4d1c3f90806 0x17925d2c49b093a 0xe345114ba78ce2)) (q (w 0x1f1423687969447 0x20ec23687a29753 0x67420187569757 0xd0e1a187ec975b) (w 0x12743d94baf8ffa 0x24941ec4bb19006 0x19bc38c850a9767 0x2ed61c683d68e33))) (q (q (w 0x246a5d7c0ef175d 0x2ee60c38bb781da 0x2eee24982f90751 0x2ebc5dec21512d5) (w 0x39c5cd8bb8977f 0x7ac5d182f69773 0x2e4c5d78bbf1736 0x225d7c0e701de)) (q (w 0x2efe03d80818102 0xc6a5e0c59b1031 0x3bc48f4bc38286 0xa8c18c4baf975e) (w 0x12a441e496d92da 0x20e25d2cba50f72 0x12418d4bc58bda 0x14425e3c13f030e))))) (q (q (q (q (w 0xa8c18f4bc98b3a 0x13f435984d89797 0x61c59983188d67 0x2f3630086469667) (w 0x2cca5e7c22d0635 0xdc42e04b33978e 0x19f4492873f07b6 0x194c01180a10cf6)) (q (w 0x1652011c3fb0caa 0x2ee448f467b878e 0x1cfe2f58a308cfb 0x1362518c0bf1775) (w 0x25325dcc35106a6 0x15bc3ec494d974a 0x191c33d8648978f 0x2f4600e80f28cf7))) (q (q (w 0x2f4e041807d0011 0x97a33ec67d1155 0x1c944de4bd58106 0x105420d835697af) (w 0x23bc48784d2882b 0x2f6622b8a610786 0x184c1a981ef0c59 0x4dc24841ef8c52)) (q (w 0x108a5eec3a317b7 0x13418c4bdf86aa 0x2f8e1fb84f297c3 0x2c6a5f2c5350b79) (w 0x29644c24b1b866e 0x15242e64a598b02 0x191c5ec864a97cf 0x526027814897b3)))) (q (q (q (w 0x2fa630583310c8d 0x13ea5f5c1f10b99 0x168449e4bed8d52 0x2fc6305862497df) (w 0x11fa5f9c9430fad 0x10741ab4bf5871a 0x2fe62f58a3c97ef 0xda25fdc139091d)) (q (w 0x2ff62208a67000a 0x293632d856f1499 0x1f4a5ffc2050ab9 0x10f42f44c018936) (w 0x30162a283569807 0x204a603c04f02a1 0x16a42a8471f8e3e 0x223432b4c098b3e))) (q (q (w 0x45c519488d8a0e 0x3bc4844345868a 0xd5421243438686 0x234c31b490986a6) (w 0x11841bd89ec91a7 0xb5c05e82a49467 0xbe1c0802e9817 0xe06230837b0c59)) (q (w 0x2d02606c24311f1 0x303e18c831b042a 0x19b2608c4b709f9 0x2ad2609c6dd00e2) (w 0x30c2424ab588ae 0x121620b858c8187 0x26e22c6c4e5140d 0x196457549b98cb6))))))))) (q (q (q (q (q (q (q (q (w 0x269e32d89a6940f 0x295a4aec4e312b9 0x139c50b4a5789ca 0x28ae2718a2a942f) (w 0x2bba456c4e51159 0x198c5f14aeb89be 0x293e3318a4e95df 0x1ca243bc65f10ed)) (q (w 0x198c3b5472989c6 0x260627389808ed7 0x2dea0f1c65f03c5 0x19843844b7b8cc6) (w 0x2e865d088aa8e13 0x11724e6c6631399 0x196c54a445d899a 0xd1e1a388ac952b))) (q (q (w 0x2bba456c4df12fd 0x1c5a8497f89be 0x1dae26f876a95df 0x1a5239ec4e30e79) (w 0x196c43a46958cba 0x29de32f8a7690eb 0xeaa5a8c2330b29 0x17925f1c04f090e)) (q (w 0x4a260ac9650c2a 0x141c28f412981da 0x30662d088a6982f 0xa96152800503b1) (w 0x306e40f856f0ab9 0xb9a60ec1990f69 0x1792173c6930d86 0x127456446938a5a)))) (q (q (q (w 0x1e241fd88228d87 0x307e07187989593 0x1202031c3c900c5 0xe342b04c21871a) (w 0x195432986c29847 0x5dc1c68a9e8cab 0xe0e1c180308d87 0x222254fc0bb0631)) (q (w 0xa6c45b42e585ca 0x30540e98510916f 0x26a2612c29b153a 0x183c56b49a9820e) (w 0x14d45be4c278b16 0x30ae14981bc9853 0x28cc616c4530c25 0xfec4154c2f8c52))) (q (q (w 0x17b442c482b8f22 0xdfc2a84c3190ba 0xc6c027814a9867 0x115c5604c358182) (w 0x30e62ef8bd0986f 0x7261dc5350c39 0x4243364c3d8872 0x4e424841098216)) (q (w 0x30fe1d1870e8217 0x199e4d386671371 0xc7c18d83331855 0xcbc14983149883) (w 0x311614d83169887 0x2ca2623c01b1539 0x191a624c0170176 0xfec4dc460f8c1e))))) (q (q (q (q (w 0x288624f8a209897 0x30d2626c3350379 0x2fcc2eb4c4f890e 0x31461bf862c97e7) (w 0x314e14d82930c25 0x18b2621c1351885 0xcc46264c2f985e 0x315e133877c98ab)) (q (w 0x281a62cc3870925 0x18e262dc6590ede 0x1d8c39fc47d0e7e 0x31763ba887d0dfa) (w 0xb1a62fc43317d9 0x234c2eb4c618516 0x2af61758abc91a7 0x1d02631c3310631))) (q (q (w 0x1bbc1ee4ae795ce 0x1444db4c658eea 0xbdc3144c67809a 0x31ae3b985e698d3) (w 0x1fba636c20f0181 0x1ee23f7c8250392 0x5ec1a38c6f821a 0x2ffc3a385d698e3)) (q (w 0x1a2a3a3c28b0a0e 0x1efa639c5d712aa 0xc141838205021a 0x31d663886890d8e) (w 0x2642313c6010c4d 0x20c24c8c343040a 0x31ba63bc823071a 0x23bc27e4c6f8242)))) (q (q (q (w 0x2ffc4cd82c498f3 0xa2c1a485070392 0xecc22487209337 0x175c1b881e50a82) (w 0x147c29185610bb6 0x141c102899b049a 0x1af44c7888b11ea 0xa2c16286b90e8a)) (q (w 0x220a126c3490392 0x6643bc45418cc2 0x1984442419b8336 0x1c861a18b628d73) (w 0x266e08b81210f5d 0x25725b1c10f0f65 0x64c3c44c7b9252 0x19842774c7d8322))) (q (q (w 0x1ac41ec4c7f88da 0x2d8434c46b1849e 0x1fe40e4884e96c3 0x32061bd88608ff3) (w 0x28ca641c37910c1 0x149c05e8009073e 0x1d0c61e88610bce 0x26dc640835708ae)) (q (w 0x320621c848f05f2 0x32164bf807910f5 0x195a4efc4e713bd 0x1f22643c3430cb6) (w 0x84c62247c98686 0x78415681b49913 0x1c7c30589389917 0x323e1a687ce991b)))))) (q (q (q (q (q (w 0x2122648c8631031 0x94445887f50392 0x324e0f8827884a3 0x9e264ac56f17fd) (w 0x7ce05480a503e6 0x86a64bc29b0bcd 0x140264cc6710ad2 0x6ec12b4c9b8346)) (q (w 0x196c1fd895084af 0x1b2e365847e993b 0x327e11f82390151 0x2a4a650c4a10dad) (w 0x128436e4a9387fa 0x11a44eb4ca3894a 0x32862528ca093af 0x19ba652c7170a15))) (q (q (w 0x2cca16ec2df05ba 0x61a16fc12d0342 0x263c2ae4087810e 0x32a609586ac994f) (w 0x321a655c11d0cc9 0x1a62656c56f194e 0x103c2804b039606 0x13f42628414995f)) (q (w 0x24a439f4cb18a02 0x1bdc4ae473f9222 0x21f265aca171967 0x12745834cb78686) (w 0x2a662f58a989973 0x19a265dc6010c91 0x197c61d4327864e 0x228e4518a169877)))) (q (q (q (w 0x32f61a1849d1105 0x70433481191955 0x2dbc1668329038e 0x19dc36089e9060a) (w 0x13ba655c3430d32 0x126c31c4cbf88d2 0xd0c10289a09983 0x330e16c82c69343)) (q (w 0x1c603a80710cd5 0x33162d185150a61 0x2fda452c8a5049d 0x8141824bf7882e) (w 0xd6c1f983d6998f 0xe4e37286dd0726 0x7ba372c05d0151 0x191a0f7c629056e))) (q (q (w 0x18a2664c2bb0572 0x1ccc2bf4ccb8c16 0xacc15c82d68e67 0x333e1ad851c999b) (w 0xd1a516c4b71459 0xe344cc4cd180f2 0x334e0d684fc9333 0x33563e185ed0f8d)) (q (w 0xa4266bcb83103d 0x126c41d42918d6a 0x21ec27a46b590be 0x2a2e10a8a8a90f7) (w 0xc7a66cc1351881 0xa423b0c3190ec2 0x178415e42918162 0x153c3164cdb8bbe))))) (q (q (q (q (w 0x1f9c5c5894a99bb 0x1ac3bd4cdf8f9e 0x1e141fb878e99c3 0x43c43c47859346) (w 0x268e22b8c5290f3 0x28f2671cab50c51 0x26b43cf4a3d8936 0x339603c817c935b)) (q (w 0x339e30582f30c51 0x11141d780751825 0x11f423f8b27085e 0x220449483730d22) (w 0x12744ed88830d32 0x127443c4373821e 0x1442b38a70888b 0x203c03787828acf))) (q (q (w 0x2dc22d80d490f3 0xfdc386897e816f 0xad622d82b481ab 0x1cba386cc010fc1) (w 0xfe42a04a718cca 0x18b2600c81d0f06 0x32cc593495992b2 0x129c25186dc9827)) (q (w 0x129e3488b268947 0x23b2674c2d90c59 0x9fc3e44ceb8242 0x33be2a1862c99db) (w 0x1b92678c11b0ca1 0x1740b646e584e6 0xc002814a99e7 0x6f46158c6299eb)))) (q (q (q (w 0xad615a810498c7 0x18a2372c4110dc9 0xcec6794cf78c12 0xf345918c0699e7) (w 0x301e06881689647 0x152c3164cf98976 0xcd46444cfb85ea 0x161c19d8bcc9913)) (q (w 0x33f609880088677 0x18a267fc0550149 0x2c8c0b64d0198a6 0x340e14587c89647) (w 0x60008683024d 0xfcc65f41278166 0x11fc520847c8d07 0xbcc30286289483))) (q (q (w 0x341624d8850997f 0x20a2683c2f30379 0x20d2684c8270ade 0x19aa685c8570936) (w 0x1ed2092c123024a 0x153c1ab4d0d9192 0xba634782e89a1f 0xa6c3fe820513e5)) (q (w 0x63c3da468f84fe 0x280e1028a0293e7 0xc7a688c49d0f69 0x8b40de4d13828e) (w 0x345e0e48c169a2b 0x2602253c4a70dfd 0x1f6a68cc38d021e 0x129c5154c5798ae))))))) (q (q (q (q (q (q (w 0x1ffc03c87cc9a37 0x347e0c789c69a3b 0x28c1dd802b0841 0xe8c00444218152) (w 0x348e0c9879e9a43 0x1e863d0846d1059 0x202a692c3f71109 0x6743bd480b88da)) (q (w 0x1e020cdc19b0f2e 0x202c3ce4d2780d6 0x202e08787b68f3b 0x1f1c4178079164d) (w 0x1e841fb87aa9a53 0x1e8627484f109e6 0x34ae0ca819d0f31 0x34ac3be81930ef1))) (q (q (w 0x208403787868327 0x34b6684882e9a57 0x34be4178d090c75 0x34c60bd86f717e9) (w 0x59c0b6845901a5 0x2e045c488ec88b3 0x113c2fe4b89991e 0x17f62948460889f)) (q (w 0x20f2699c3bd00a5 0x2ea2406c80d0242 0x1e025d4c79d1a3e 0x5e403587870242) (w 0xfdc43d4d1f82fa 0x34d63488ce490f7 0x2ece38283f91765 0x259a69bc2d11695)))) (q (q (q (w 0x34e629a896790fa 0x1f4a5d8cbb11001 0x10042274d3b8db6 0x220443b875507fa) (w 0x113e29a887d0d72 0x22524c1c5351305 0xa9460548958a6a 0x99c57a42a593e2)) (q (w 0x271c4df87b895eb 0x224e28388929817 0x27824cec2051339 0x22fc1274d3d8ade) (w 0x34fe4d38836917f 0x327a5aac07b16a9 0x327e2c98591078a 0x2f8a6a0c5ed10ed))) (q (q (w 0x7ec1c14be3877a 0x2de16080b68707 0x3242160cc0d123d 0xd0c1834c0d8486) (w 0xc261a18308860f 0xc12185c3430615 0xd0c45843058686 0x2ed62718bb49163)) (q (w 0x32a2648c4dd1971 0x2f454f4ca9833e 0x2b9e1498ae6953f 0x275a549c65b1525) (w 0x197c5f249d789be 0x1a0e330868297cb 0x279a4c1c65f1305 0x6ec61349e78986))))) (q (q (q (q (w 0x21d61a18874984f 0x1b2a638c34318e1 0xa7c63546cb8686 0x242e1a4890a98d7) (w 0x27a265cc18d1a31 0x138446d49e98686 0x9461a1825089c3 0x28f246dc4df1909)) (q (w 0x13742224a3d8cba 0x2e062738b80888b 0xc6a581c3431605 0x6e46124c4f989e) (w 0x31962718c64984b 0x31d2273c4e71145 0x13741b948a38686 0x31861a18c6086e7))) (q (q (w 0x1a0a4ebc66113ad 0x1974660468389be 0x2fd62718bf498eb 0x279a642c343198d) (w 0x198c06a49e78c0e 0x280e1a18a0281ab 0x254246dc34d11b5 0x137451e49518cb6)) (q (w 0x11160c7844489bb 0x290251ec34d1701 0x137c1c944e389c6 0x137e272868e8727) (w 0xf621b9c18f06e5 0xd4c5ef44e587f2 0x16f42b7878c8d1f 0x2e065ae84909483)))) (q (q (q (w 0x21025efc22d0435 0x32a40044cc18ade 0x14bc2d283a6998f 0x1dee0c8877a9a33) (w 0x2fea4e4c9c90f31 0x62c3bd4bfb8852 0x22e438c477b9392 0x1c662b78c951176)) (q (w 0x335243ac3fb10e9 0x2f1431d8637093e 0xbc08248bb8c6e 0x113c428402f8a02) (w 0x212c133878a978b 0x269c5b588ba99ab 0x141c46948bb8ade 0x14d42dd882b0bda))) (q (q (w 0x10a4387482b8ade 0x17b451585d91066 0x20ac42688250f7a 0x1da4470876d0e76) (w 0x1b0a3b4c8bb0ec6 0x1b841af46c3821e 0x1b86133887486bf 0xd5a415c90d1161)) (q (w 0x65c3be484d94f2 0x1dee3bd89c90f5e 0x12744bf88e317e9 0x1bc4584875822e) (w 0x234e69187ce9177 0x2ac05380550361 0x207c6a0881a91c7 0x6760ce87829393)))))) (q (q (q (q (q (w 0x272640a89c91031 0x61a18ac3330629 0x234c0c48b9b1236 0x271253cc8d301ca) (w 0x22dc60a8a9d04b6 0x96e14d8671174e 0x27542888ae71829 0x2b9e09f89c58536)) (q (w 0x1e0a5b5c3430ff9 0x2e0c5e24c158806 0x234c5738a289707 0x1dde1f687769453) (w 0x23e2573c0ef1279 0x14d42b78a7915d6 0x206440f881708da 0x90c2d3879f102a))) (q (q (w 0x11b43cf4bc595ce 0x2f144e4c9c91a47 0x5e469d87e0978b 0x2e9427887110d22) (w 0x27140838147026a 0x2adc4e247118012 0x1c4423680090f32 0x96c07480ef127a)) (q (w 0x2722388cbc51452 0x13c00449c996d6 0x10e4074848f0916 0x20644408b83092a) (w 0x1c444e48b6b0b9e 0x1c4407788d28e23 0x292a388c0e31a46 0x126c4d349c98556)))) (q (q (q (w 0x21ac66786dc9453 0x1c1415685ef0cde 0x1d5c38485710ae6 0x141c1fb8aeb09ea) (w 0x77c2d68817101e 0xc7c19a8c2b0b4e 0xab610a8535181e 0x195440b838d11f1)) (q (w 0x51c3da88110b4e 0x90c1568107026a 0xcd463142ad9386 0xab43cf46558636) (w 0xab6071881514f2 0x1c2623680e30f3d 0x2a72156c81b055a 0x11c0de81cf03d6))) (q (q (w 0x311418f8331066a 0x270c53cc29b042a 0x1ff43888ae7055a 0xfaa156c8190686) (w 0x124422f890f0816 0x2ade03f839f0926 0x1d46784aeb99be 0x23b42f784990802)) (q (w 0x21dc44086b91296 0x2bd43c18aeb1022 0xcc3e787e70a6a 0x2042575c631089e) (w 0x4d40a387b5088a 0x1e7c236800915d6 0x205407780e90f9e 0x2bae19b8b32888b))))) (q (q (q (q (w 0x66446987b51236 0x11163cf84450312 0x318a5c1cd25101d 0x111232ac6550422) (w 0x1116156871101c6 0x2e9618d81fd16c1 0x1e5c3d183730f59 0x4b459943738f32)) (q (w 0x1e8e56383188f2f 0x1a72222c4451031 0x21ea34ec80f092a 0x204455b880f1716) (w 0x11b457a878319d6 0x1ff43cf87cf0a6a 0x1f9c38880ef102a 0x208243dc445055a))) (q (q (w 0x21ea55bc7ff19d6 0x2984679487b81c6 0x7ce05281f30056 0x1a764408d250d39) (w 0x101c5308c0706ad 0x15403f81f30816 0x7cc5c5817e83e7 0x1f3c0c781210f6a)) (q (w 0x260c3c186ad11a6 0x21f43ba87370cea 0x1f9c40a87fd1022 0x6743cf4af58312) (w 0x62406d86ad033b 0xfdc13088948d5b 0x1244407804b0842 0x1ed4260805503e6)))) (q (q (q (w 0x234c5c287cf031e 0x62427488150d5a 0xab4388887b15ea 0x267440b41f3888a) (w 0x12542488387073a 0x21f438284f1089e 0x1c245c189db0e4a 0x289c3e78ceb1022)) (q (w 0x10863fe87e70c62 0x35e07280d711a5 0x1c4440a80090842 0x7ce0f98445055a) (w 0x16941f58add102d 0x113c69283ed101e 0x1dc438e85350d72 0x11c40a86310e12))) (q (q (w 0x1e7a210c97d009e 0x4ac3da80db0332 0x1ab607188d2888b 0x10862108445888a) (w 0x25f235cc9f30f9d 0x1c4415681f30842 0x28e42ed41f39032 0x125424e87451022)) (q (w 0xfdc283854113b6 0x16b42d3880f102e 0x9fc40a87b51036 0xcdc10a831f0536) (w 0x1ff2210c2150636 0x1c2434e487b99d6 0x1a763e7887b1022 0x21ee0718ba90f31)))))))) (q (q (q (q (q (q (q (w 0x1ea43d685071369 0xe1c1d184290872 0x13044768491091e 0x38c43d87990f3a) (w 0x1d1439287750cea 0x108434e479d93b6 0x7cc156871101de 0x1a764768c1e8843)) (q (w 0xab407788ed0f9d 0x179a156c421020e 0x69c0b34421886a 0xab615689c28e23) (w 0x123a3d6cd111021 0x2454356499d8982 0x7cc06b80090312 0x308440740d7855a))) (q (q (w 0x25f20f9c8171022 0x35e15680d7088a 0x2062156c02b0149 0x10fc2f440d781ae) (w 0x35c40e4445853a 0x116e22d816e81af 0x6e430781fd1655 0x27ce32a83370636)) (q (w 0x12742cf8a3d0f6d 0x11b40718372944f 0x24f43f38a271102 0x26cc06b85a102e6) (w 0x207c28389f286e7 0x1b6c40a881b102e 0x5cc49e89db0e4a 0xdce1b989b30e12)))) (q (q (q (w 0x166c1b985a101ad 0x202c476437381ae 0x24f43f3859f147a 0xc6418f8337042a) (w 0x35c1b9829b138a 0x270c40889b302e6 0x206c446881686e7 0x33ac3e746db902a)) (q (w 0x26ce077880b8ffa 0x35c2d08373114e 0xa7614e8c0286e7 0x205a1b9c3731021) (w 0x2c2c3d149c38b36 0x1ed424a8bfa8f47 0x27764ee88811566 0x141c4ee85a115cd))) (q (q (w 0x206c40a80d7102e 0x17b41b980d70b36 0x277640f87091036 0x25543928893102d) (w 0x1dc44ed859b092a 0x224e40a881b1102 0x35c1b989dd15ce 0x277606b85a10e12)) (q (w 0x141c40b83a314e9 0x123c24884291566 0x1c242f68881092a 0x229c40a881b103e) (w 0x3a469084928e13 0x2774384837293e7 0x2c72384c0d70b42 0x224c1b942b7856e))))) (q (q (q (q (w 0x277445380d70e12 0x3bc3ce88709127 0x229c274800901c6 0x130443d479d81d2) (w 0x1e72513c46d091e 0x1c244ee889308da 0x1c2606b85a106e6 0x1c223cec9c50011)) (q (w 0x325a391c3730e46 0x1e7418c843f0cf2 0x12ec505443f8536 0x27cc077887b0a22) (w 0x1dd423686750872 0xdcc384843f1102 0x2daa43dc723092a 0x1c8c43d8373087e))) (q (q (w 0x319c53e443f8e12 0x21ee14d86b70b36 0x19d421c80ef144d 0x1c8c24a87751102) (w 0x10fc06b887b114e 0x35c2d083730e12 0x1534016838486e7 0x207c25487b4805b)) (q (w 0x20444e887b4887f 0x4fc09a854d97de 0x1c261b980d70012 0x1c2409d81310a99) (w 0x1a7209dc37301ae 0x41c004813f17de 0x4ec23680d706e6 0xdcc59a83730176)))) (q (q (q (w 0x4ec5b589b28277 0x167c66f454d9022 0xdcc2d089011832 0x4ee06b854d0276) (w 0x4ee09d80ef0d59 0x203c1b9c5071845 0x1a7609d881c8a9b 0x311a0e5c2850395)) (q (w 0x85418f46ad916e 0x1c8e1cc84908e13 0x7b2210c6070841 0x23bc27d487b8c06) (w 0x26ce14c8a7c9127 0x122a4e2c0a7035d 0x81418449d18732 0x27ce557842493bb))) (q (q (w 0x18b2391c1410e45 0x51c24842d385a6 0xdec1b44a278732 0x27464e8897694eb) (w 0xd5a56ec45308c1 0xd844774ae795fe 0x2bfe61b81ec95eb 0x6a408089171771)) (q (w 0x1b8603786e09617 0x140258ecbbd063d 0x120c27d4b2b8312 0x2cd65ab88608907) (w 0x18a447d85d10bc9 0x289421a89ec96af 0x18045b38cba944b 0x27964f2864e9707)))))) (q (q (q (q (q (w 0x11825d4cb1709f9 0xeec1d44bc586f2 0x2fee64188d097df 0x2251cca390e71) (w 0x177c15e4c038432 0x301e00c887c857b 0x217260cc9ad0fd9 0x20f260fc65f0cb2)) (q (w 0x308642b882f17ea 0x2fd261bc3bd0749 0x34fc41a4c638e6a 0x24444948c2108fa) (w 0x196c5114c218032 0x205c407881f0ade 0x6440c87b51022 0x196432d885a9447))) (q (q (w 0x252c036878698cf 0x1f62667c01919d6 0x33c63e987d10e7a 0x2ade00c8ccf156d) (w 0x333e00c812108f9 0x1e52631c12118c5 0x10a439e4d1180da 0x26fc37b8cce9a43)) (q (w 0x204c23689669a47 0x6460c881d0f3e 0x62438f84f292cf 0x348c3e74d3b8032) (w 0x31f43ea4d3f9022 0x204a0c9c1930f4a 0x266c36547a591a6 0x1f3a63ec019071a)))) (q (q (q (w 0x62e3da879f0316 0x6408b832b0d95 0xc044d346cb871a 0x1bf43b1855f17ea) (w 0x321c3ba887d131e 0x642b7865b0686 0x1bc3584c87871a 0x350e0768b409a83)) (q (w 0x351658b81a111ad 0x641a18ced18b9 0x33b62d087e698bb 0x1ed43658d47840a) (w 0x203c24a8811102e 0x35262cd8d45103e 0x33b463ec20518f9 0x203c40b87b50656))) (q (q (w 0x207c40884951a92 0x1bdc2c64d4b8b36 0x205c1c687cf068e 0x6ac407881116f2) (w 0x168428087e70312 0x166c26284950d52 0x13426a4cd4b1a92 0x13ca6a5c35106a6)) (q (w 0x641fc806f1766 0x2d946908b429767 0x39c1a1849501de 0x204440b82fb0e3e) (w 0x353e06e879e9a9b 0x166c4078d491a99 0x6463f8d4e9a9b 0x20bc69089ec98ff))))) (q (q (q (q (w 0x203c60088129aa3 0x1bdc5fa4c018032 0x640e486ae9aa7 0x1f3c63188168d5f) (w 0xd0c24a8811101e 0x646a4871f1a9a 0x152c4f74c638b36 0x2064643881693df)) (q (w 0x352624a8c63101e 0x2042306c0190c19 0xd645da4d4d9a92 0x10a43b18461124a) (w 0x35561fb860d134e 0x355e195811718b9 0x20626accccf19e1 0x355c3da4d5b98c6))) (q (q (w 0x35766318c67092a 0x244c5c7cb8f0389 0x205458b836b0bf2 0x15e42fb85a30fda) (w 0x173c24a863b0c72 0x1c744ed89110aa6 0x17de00c83430ee2 0x19ba6afc0dd1831)) (q (w 0x113436e8913171e 0x2a546af8d390c3a 0xdac2d188150a6a 0xc9419487ed162e) (w 0x203c2a985cf0bee 0x21f43aa87371a9a 0x318c63387710e3a 0x646ae8d5b0686)))) (q (q (q (w 0x14144fd45f781de 0x10a42308a0b06b2 0x1f3c2d18ccf102a 0x356c6ae84c50bee) (w 0x276c4948d4d092a 0x318c63387710e3a 0x14022fbc0190686 0x2a560d0866f8836)) (q (w 0x31fa2fbc5f71039 0x203c40987cf07ee 0x235462e81211032 0x2e3e00c83430eea) (w 0x118c525863303c5 0xfdc3b58683139e 0x206440a88130a6a 0x1d545c78325101e))) (q (q (w 0x1dd443e88d50e6e 0xc9663380190686 0x2072383c70712fd 0x12542fb85a3064a) (w 0x25ca192cd4d18c6 0xc9440845f786ba 0x13246028624864b 0x168c6a44973898a)) (q (w 0x68452985009497 0xbfc35d4b8f83da 0x3bc21487ed08fa 0xde431c82d908c2) (w 0x2e3c28085eb18a2 0x276c48889290342 0x202a602c0190686 0x10a423083791656))))))) (q (q (q (q (q (q (w 0x2c5c60287cf199e 0x24a424a8d570f6a 0x641a182fb13b6 0x18e42f581ec980b) (w 0x641a189db1222 0x181406e845898bb 0x204c1fb8d3b03da 0x3174190880f1032)) (q (w 0x11f426881070792 0x39c4f6842908a2 0x23544ed8929092a 0x352c26a83430eea) (w 0x318c1928a4b180a 0x333c3e744598032 0x11644f684950852 0x276c4948c051a96))) (q (q (w 0xc9463183431496 0x2f438a43258032 0x269c4738bf488b3 0x292e32d881891cf) (w 0x32da192cc63064a 0x149c2f14c058032 0x2f1c3ed4c5d8c4a 0x318e62e8460978f)) (q (w 0x204263fc45108ae 0x16ac0eb4325864a 0x6429f41d78c5a 0xc96192881e8a7f) (w 0x220a60fcc1f10bd 0x33044214cb78032 0x1bce37987d89983 0x242a69cc56f1331)))) (q (q (q (w 0xe344de4d3b80de 0x14446908a0a9a93 0x2c1c3df4d2190ae 0x353600c83430e7a) (w 0x356e07380ef1685 0xd0c4ed89291a99 0x35764088d4d8032 0x14446ad8d618852)) (q (w 0x358c6b0884c9ac7 0x203a6b0c2fb101e 0xde423084291aba 0x12546b04d5d8a02) (w 0xc9426584c3098e 0xd0c55b87d09ac3 0x348c3e84ab785f6 0x302c3ec4d639042))) (q (q (w 0x276c494899b17ea 0x641a187750cea 0x359e40788111acb 0x359c0c4866f0ef5) (w 0x1e1c6378a168cdf 0x1dd46b286750fa6 0x1dee55b80190686 0x1e1e20d81ad0a01)) (q (w 0x1e1c3bd81891ab9 0x23bc24a8d610cde 0x94a337c3250996 0xe341ee85610a36) (w 0x2434376898f040a 0x1bc37f86fb102e 0x20543da8783160e 0x1dee00c87e70686))))) (q (q (q (q (w 0x14443bd84291ab5 0x168446b859d034a 0xbec26588ef092a 0x24ce4998818956f) (w 0x1f9c6688d53102d 0x6243e7899b0b42 0x204449988d7156e 0x132c477866f101e)) (q (w 0x1fb2337c325092a 0x2ade00c8c190d76 0x210442a89d90f51 0x643ba873d11aa) (w 0x276639e88168f53 0x24e424a8d539022 0x358624a89d89abb 0x10a46aecd5d101d))) (q (q (w 0xd0c2ce85111ab6 0x1eea6b3c66f05f6 0x45c1ac87c110ca 0x1bbc2148bf508c2) (w 0x276c3ba8d4d1252 0x205c00c838d0686 0x353649c880f1022 0x208c4108c910f6d)) (q (w 0x19bc24a8d4c9923 0x24e46b04d4d9ace 0x133c266884d0852 0x19bc4088343101e) (w 0x35726a6c3251a9a 0x356c214866f0686 0x353617d8d4d0a22 0x21043dd895d0fa9)))) (q (q (q (w 0x35944ed86b91252 0x24e440780190686 0x353433784951022 0x356e35c881292bb) (w 0x210463b858d0fa9 0x2d0c05e85e89abb 0x35661a18d589687 0x24e41a185a119bd)) (q (w 0x358600c8d4d0cde 0x359621480e31685 0x234c2ce85111ab2 0x24e417d84951aba) (w 0x358439a8d4d0cde 0x6433789390686 0x14445a14d619022 0x3564214884d01c6))) (q (q (w 0x24a446a8d5d0f42 0xbec1a189db0eea 0x333c3794b438032 0x12545a146f38032) (w 0x2d0e19284cd099e 0x213421487350de5 0x133c49c8343092a 0x234a379c019099a)) (q (w 0x24a46ae8d591aca 0x6417d834313b6 0x2d0c40786f30a22 0x19bc49c8325092a) (w 0x20446b0895d1a9a 0x10a4433893e8cdf 0x20643f68b070392 0x6440a881d0f6a)))))) (q (q (q (q (q (w 0x1dc438e89db1252 0x3bc00c83430de7 0x12542d387e70b36 0x24ca39ac66f0b46) (w 0x19bc39a895d8b36 0xbec1a1880a8e6b 0x19bc4ae87350032 0x202e26588128e6b)) (q (w 0x1cd64088735064a 0x2f021a7c351069d 0x1254441880f07ee 0xd0c00c84e91272) (w 0x1f6a39ac7350cde 0x1eea441c7d107ee 0x23bc00c83431426 0x284e24a89ed0852))) (q (q (w 0x169c07786f30fcd 0x258a379c0190686 0x118421486f31336 0x284c1a7850106f2) (w 0xd0c24a859b0b46 0x1cd40c4866f064a 0x2044192880b0032 0x1702379c66f12ba)) (q (w 0x14d423189cf141a 0x1ef434183f70ed6 0x2c1c64887c50f82 0x1dd438287370dfa) (w 0x64274834310fa 0x114426983ad1022 0x168c1a789ed0852 0x154c31884950b36)))) (q (q (q (w 0x13a4192866f12ba 0x3744b347358de6 0x205440e88190a6a 0x168c4ae80ef09d2) (w 0xd0c33786f30b36 0x89c1c4889c8f83 0x118c4e785c10b1a 0x1dac29a87370dfa)) (q (w 0x206443e877507ee 0x641a187cf103a 0x12543e0880f102a 0xdac4ae85530c62) (w 0x1cd42cd8a610b46 0x2044192866f0de6 0x17941688b568713 0xdfc28885011616))) (q (q (w 0x189448b88ef0a8a 0x37417b458d8c02 0x230421089710572 0x180447d891701de) (w 0x21d43ed466f81ce 0x204469187af0fb2 0x150c63184291ac6 0x125430086251026)) (q (w 0xc941c4858d0cde 0x31f43ec46f385f6 0x2de445187d30fa2 0x6c43f382350022) (w 0xc8417885a1067a 0x230415883c30792 0x10f4269897104fe 0x27b40f68a6f0bca))))) (q (q (q (q (w 0x245c24a86f30a22 0xd3c337860111f6 0xbec19283890b1a 0xbec3378d5b0032) (w 0x4619283890b1a 0x28cc2f2843d0e29 0x4453085450a22 0x1804312891705f6)) (q (w 0x3322008c3250712 0x3bc5bb82f70ac6 0x2c2c0c48d3f0ac7 0x1254477837f0a02) (w 0x245c30088fb0c4a 0xd3c2cd81ec8cdf 0x10a42d186010cde 0x1bce33188188cdf))) (q (q (w 0x158a0cec19d1025 0xcec0de471581ba 0x34fc40988d305e6 0x10a433784cb0e2a) (w 0x125400885a31466 0x180431288fb122e 0x2062008c3250712 0x337a192c80f07ee)) (q (w 0x2764407433b8032 0x24ac40f4389923e 0x1c56453873c8cdf 0x16744f684290b42) (w 0x19bc24a87ff100e 0x1d0414d87e28e6b 0x16841c4c3890f83 0x16744f685110852)))) (q (q (q (w 0x2ee439a866f092a 0x43c65a47358022 0x1ecc3e68b6b0f02 0x276a3c0c7ff100e) (w 0x205c3da87cf18f6 0x29223e2c019101e 0x1cd65dc873508a2 0x207c40c8765102d)) (q (w 0x1e0a3b2c0190cde 0x1f140d28c0d193a 0x207c4078819102e 0x643378495123e) (w 0x1f846598d288fc7 0x1f1e41787c710ae 0x1ed43e7810f11cd 0x1f1c4078819102e))) (q (q (w 0xc845f08c449017 0x24077893d1016 0x1f8c07480f10536 0x16ac3f386b30312) (w 0x135424a80110ffa 0xfec52147e38e6a 0x1e0c1c6856f0a6a 0x207440c8817102a)) (q (w 0x12540d2881f101e 0x1efa405c0190cde 0x43c43ac7b70e7a 0x33c44ed892908fa) (w 0x1f0244ec0191156 0x202c359425b84b6 0x282c214825b113a 0x19bc26a87e30a22)))))))))) (q (q (q (q (q (w 0x125400887350ffa 0x643b78d2e84b7 0x1c942f58a088e6b 0xe344ed8d3d0e7a) (w 0x118429589ec8edf 0x2ee412d84510e86 0x1f0600887fc84b7 0x20523f1c45113d9)) (q (w 0x207440c87831852 0x247c43e8737101e 0x69460680ef0032 0x24f4337833a9017) (w 0x258a43ec5a70312 0x202c43e489d820e 0x13542d387e70cde 0x1acc12d85a30b36))) (q (q (w 0x2ee426a85a30fc6 0x1dba12dc81104b6 0x295c43a476f8032 0x6467889db1252) (w 0x129e2538a569017 0x1d8243acc67183d 0x68c5ab85df113a 0x6428882970852)) (q (w 0x202c6a8885690fb 0x10a451286b310fa 0x20442d0891f13da 0x240c1c185cc9017) (w 0x6bc0a5804714ca 0x38c3b080f10302 0x13641e3880b0536 0x27b421e87fd052e)))) (q (q (q (w 0x1acc354859d0a22 0x96c24a8011144a 0xf72405cbb909aa 0x205c3c1838d00de) (w 0x1d8243ec019101e 0x2d5c2ef889d8302 0x129a451c2970346 0x1f1c3da87cf1716)) (q (w 0x194c21481891146 0x203c69a87ce894f 0x3bc083847d0dfe 0x2044253829b0ec2) (w 0x16843f3880b0ca6 0x4424a87fd052e 0x10a428886b30312 0x2ee4512859d13da))) (q (q (w 0x129e00c825b09aa 0x1e0c1c683fb1a81 0x6460688171032 0x14c0fe880f1017) (w 0x60c0c085e91682 0x14ae07684610a56 0x206440588a10c19 0x10a452588171236)) (q (w 0x207c076852b101e 0x6943fe80ef123e 0x2e2c68d452b8b56 0x203c3da88170f9e) (w 0x1f9c295893d0f8e 0x30dc00884950b56 0x13641e48189094e 0x204426a825b18fe))))) (q (q (q (w 0x6452589da8a57 0x1f1e44e87fc8c1b 0x97c2a882d303b5 0xc5c1a08235036e) (w 0x33d40a58047009a 0x16bc3e387fd0ec2 0x10f40f685df0c0a 0x2ee4008852b13da)) (q (w 0x21ea169c4a704b6 0xb4c359452b98fe 0x96c5dc84a70a56 0x129e2cd82d389aa) (w 0x14ae3c581c90efd 0x1e0c40a8d3b0fd9 0x292c606880f0032 0x1f9c0d280ef103e))) (q (q (w 0x1abc3f647c789aa 0x22766478b8b102a 0x1ff410c814b0ec1 0x15ac2d380110f8e) (w 0x7b430285df0bba 0x136435983c7094e 0x27b43f1843d0dbe 0x135412d82d30b46)) (w 0x25b9772 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17530531315172179787726854),(7,7261360160768925166130698052501575),(8,1094496220117319739),(10,62871485144761566481203340),(12,95),(14,1720455),(15,1914089222441615402),(17,2292107901804066561900119276527630),(22,596751179678757247349001887889),(23,557128634464950065476003823750),(49,995390086119030925),(56,1823983689688825871),(64,716152614832693386),(66,936862535503716487),(67,788217906391629969),(68,932332544577454225),(73,87420973473870),(90,64079857652130375701569672),(91,134700644655253),(96,103366643761299),(97,133055739748507),(99,703177750965524787600633831443),(106,34155991763780352463994912),(107,614090803521052000414520320094),(127,123709286916303),(132,1841989291971141638),(133,990912328102273181),(137,13651113095330943262770),(146,1824007880823758854),(147,25087350714439489479065606),(148,10671595675),(157,614087779472288341232139903070),(164,7490215850328657715346),(166,981886983952629915),(167,1695790),(177,121508719665298),(197,86871888822305),(201,1008893188151312417),(205,702645114417979425),(206,123155504037921),(218,222104838832168),(226,13208413748962376736809),(229,2332732137901572505995236178280458),(234,100616522227758),(235,1121523866068074694),(237,55012618834602977764950150),(238,14765654112),(241,113652604392412726822567977),(245,833262149740863630),(246,1121530463741853896),(247,623997044361407791257462661287),(249,104580717454789894455574554),(256,32340684347767820887670790),(259,1616826354845016102),(262,32038452888361113923944458),(277,128452353101016640017219596),(294,2434173912501107104681488659439663),(296,747786514375139103323181146126),(299,136351858401432),(301,9298253509369731334300),(315,797232803033186448),(317,131953275027600),(318,14094057610),(328,34456525915544701768908806),(330,1121529913046130869),(331,1121529913046163637),(334,133605830877331),(338,599232499111769452597506064552),(342,62871558931738411075223692),(346,74053495659447466765525128),(347,139102986346675),(350,75264598447100660375011507),(352,12214452287),(366,1842038771873669164),(367,1013413282802032797),(370,299606879753503323454850826265),(371,2103172047373022330904),(372,4427475311459307946008),(380,120410617782426),(386,1414163272303001642),(387,1414163272303001626),(388,1414163272302936090),(389,1414162721943142426),(394,6899884019420209848474),(402,131955220553809),(403,14314948153214964662301),(413,7600842271573506768928),(417,516155),(418,316941063208429071974319644701),(419,10551947470165694996494),(423,1008927827197239452),(431,1837511533753065478),(434,15503868111),(435,1139531116342476954),(441,109412029908202684592807978),(448,136903292166328),(449,128103306305670),(452,188591443240220131250342327405284151551859064432189522),(456,32039633624114613744893962),(457,67797402372312750923445173886997069834),(464,2596428235151315378489095767769102),(472,1630361895557636173),(495,16712007797),(499,102261762416683),(500,14094131338),(522,123709286916241),(528,139104530112690),(531,1080987070167130256),(536,4206235996809310306322),(543,138548934877277),(546,1094498968963309715),(551,174245177351909006016041866308099236151328),(556,12483764403),(557,74054823978158554413744268),(558,1139544310682984601),(577,1013430326843277515),(578,1085495067303846033),(593,1837521980522823709),(598,29017651170518961222123548),(599,37480131907821365445066780),(619,106389641527148872540094481),(621,9298167940976341516444),(622,4612208489316584243260),(623,4929078673845887638372512424124447),(624,316941969902744236751417761818),(625,856689267197407851383156326406),(626,100948885029553636389298190),(627,38688541092472550863355921),(635,13208332681418425950255),(661,8486322008206566809616),(663,1090000867967975594),(670,63140926257734053179022696360545189960),(671,124825760276270868144447562),(672,36573585135081780064796704),(678,109415387251655096578826282),(683,16711065705),(689,626472924476849497216457629848),(691,130305953980587),(710,76473745663677370069655770),(744,833265998635532440),(745,940873120095320660024565923891),(763,255043154254593399433229557778),(764,37783396502006285545832488),(766,15638257874),(774,228714525728830),(775,9335169527061367193780),(783,38690090862203211029659704),(787,1139547611231748280),(794,1094477525197996179),(806,76473708738656327737770163),(808,3099395317538511470598),(810,9334894775043940892811),(811,233105055793214),(818,213856219643910),(819,37783101309053563100954672),(820,213308745809960),(821,222652312666118),(822,224851335921670),(823,16913465473),(824,1859759),(825,1135043461982617789),(826,3514655),(827,3547451),(828,136355885326525),(829,9335151511563211866284),(830,102816552321087),(831,3547409),(832,3547417),(833,12987052816778924777545),(834,3416349),(835,3383583),(839,1008923428546789520),(840,3547423),(841,1099011915244781735),(842,309517654397566396361548759069),(843,220455571390504),(844,237503102304318),(845,3187043),(846,74961887142613322904117342),(847,3186987),(848,1139544862318362829),(849,17531121683048928624328710),(850,3350827),(851,3252579),(852,132506252378321),(854,76171477315281164759916679),(855,38689426536200734379425806),(856,1906744597028558015456429025345550),(857,9298172442926768193692),(858,9298276025712023183453),(859,1094477526070542490),(860,86871888371745),(861,4722789855323237048370),(864,3547447),(865,2170450587824128617940609004707854),(866,3383611),(867,3416379),(869,309517351981630540618521722909),(870,139104060407869),(872,136355885244595),(873,218258695880776),(874,136905573867689),(875,222656742391880),(876,94905289007702009469853725),(877,599233709660650295198338236454),(878,224306009833544),(879,121510196502728),(880,37783101309046414865981457),(881,76473745650166570851860680),(882,72845418363038630533013646),(883,3023183),(886,3481935),(887,3514703),(889,16107184225),(890,1098999269653274772),(891,2842911),(894,3514715),(896,62871706699349633019265160),(897,123709018448075),(899,15348200029416728420384),(900,842270998598467723),(902,9298140884736309698590),(903,986403780672577675),(904,56825306493165181198278796),(905,12802463769505168965646),(906,460566287610163117244990242895),(908,4237642543515028428393852329292736487647207468),(909,1013397337668722827),(910,3449191),(911,16913268865),(912,11437499272096421175334),(913,990912328303370379),(914,3416427),(916,32342381650910976496230442),(921,37480832969660159670714408),(922,5111761502068839011892169032581180),(924,13651153631026661179442),(925,3481969),(926,38689574245281106435366974),(927,69290938346567771454956415572857290778),(928,1099011914909311159),(929,133605831188693),(930,3416435),(931,287236849716500806075570118703),(933,287236849347507371761057022026),(937,36573880323514957748928556),(939,2454451367624149564049094705676313),(940,1139544861244612796),(943,1053937981860438171),(944,9298001285247925452954),(946,76171477301774757547982908),(947,8633918497494601515146),(948,849337884592093207106155828119174595067404417662973329819274190405663),(949,4169401060405654708286),(950,3383667),(951,4928942484120514279423120077611070),(952,230906032537662),(953,1053958323832209555),(954,235304079048766),(955,932356183070220359),(957,38884584261767916257987845011056222267),(960,38884097513648594466612649689203818528),(962,1080977169931051089),(963,123708548259985),(971,846779545021571229),(973,9150404803109803728950),(974,5111781311830436381587432015020166),(976,58491062446391488167112047417361137696),(977,6936818045462168944774),(978,123155906756641),(980,337598992448083788223887815946928405332000),(981,9150666047626010296409),(982,119857237205085),(984,57128644878783260614418486),(992,1094496220117319866),(994,579418203895141881264294551614),(996,4722789854223926706202),(1009,1035949424625959112),(1010,990912328639307915),(1012,8264925050529462878257),(1015,8486430115490425069607),(1020,9150620988537844391975),(1029,594281946330502151987611951146),(1030,9298140900131283918875),(1045,15975362285431414972430),(1062,127007821807820),(1072,16309248198),(1073,95667176218673),(1074,12322934001327489499206),(1075,1720391),(1076,16376070264),(1077,3383655),(1078,1666430276136091730),(1079,9150621011627119288416),(1080,9150621011629736509529),(1081,3449209),(1082,138555110064257),(1083,36574286196931022201487422),(1084,113259361722383),(1085,9187573055373639852232),(1086,100953939941868726341124143),(1087,8966176068551625236614),(1088,38689205319407381657403424),(1089,8855364983771751915550),(1090,38689205319405182097276960),(1091,8855148803293056737310),(1092,3099395317540793450536),(1093,3481959),(1094,316947410622438425180156444710),(1095,240187873635572358946872336410),(1096,133605428519114),(1097,139103322112200),(1098,316949224232528776009104212016),(1099,116562259992721),(1100,71334740879533037279838348),(1101,133605830647955),(1102,69520835506141548071215146),(1103,91277699689437103546294314),(1106,10588710347877613125646),(1108,10603716663),(1109,12215107647),(1110,12322934001327489499150),(1111,594282553118138617285909274763),(1112,11142315338119512449038),(1113,1094477525801844870),(1114,981898531575742554),(1115,76171477315281164759933111),(1116,14020088512500382261301),(1117,91277847339953085911261201),(1118,1135044011537268948),(1119,1906700021816972425492386522808334),(1120,837771247731761298),(1121,128658296430691),(1122,88521223381088),(1123,121504357154906),(1124,103914385932346),(1125,1135044011537268957),(1126,136905574195401),(1127,1139513522008596634),(1128,123709890977992),(1129,86871619936289),(1130,3514721),(1131,132506252288160),(1132,3449143),(1133,34155733486838173420224543),(1134,986374640459989126),(1135,120407060603014),(1136,3383643),(1137,4543774787472882811956385713053832),(1138,102814874558598),(1140,716158662817759366),(1141,139103322103968),(1142,4722789855321626239002),(1143,139103322218696),(1144,120960977551519),(1145,1139531116141191322),(1146,3481903),(1147,1396217593471623206),(1148,639022),(1149,16712106153),(1150,6715398548333900587023),(1151,986404327542448262),(1152,120407194820742),(1153,8154384215269987958920),(1154,1292567181674340390),(1155,2066283061724913590286),(1156,1080981022584717456),(1157,38689426680315922522431502),(1158,3547439),(1159,139103053766856),(1160,3416445),(1161,213310893555784),(1162,788217906391629963),(1163,139104933011640),(1164,932332543839166598),(1165,102815008776326),(1166,12282118282),(1167,12215238719),(1168,1499274),(1169,1139547611231699122),(1170,3383631),(1171,2892111),(1172,3416411),(1174,9335174032310597918945),(1175,1139547611097473208),(1176,139104933011688),(1177,16644964481),(1178,2744607),(1179,198094285153421644000561152017),(1180,16644833409),(1181,1094498968359362743),(1182,11678236735),(1183,13208413754460270542886),(1184,8633787858466026315806),(1185,8929278060856559296542),(1186,8634085096041432768608),(1187,8265123215508995563547),(1188,28411527860064937077628942),(1189,4722789855321626238990),(1190,1135030266030686301),(1191,3121515),(1192,37783101309054662612598832),(1193,120410080493651),(1194,3449203),(1195,6494024117452704669832),(1196,9187523481139364069520),(1197,113810124980367),(1199,120410684883144),(1200,616564261504849560192713941030),(1201,38689094629935189986885658),(1202,133605831123122),(1204,10671440006),(1205,1302666),(1206,73146948904731627220058258),(1207,4612122917624525439038),(1208,76473561110659443088392348),(1209,9187577554025129418909),(1210,91277847263391892178780174),(1211,8634067138824709456076),(1212,990912328639144095),(1213,11437445230550160171055),(1214,10403004550),(1215,12987016787981905813536),(1216,279798327893830694733579763729),(1217,111225640025575111036100625),(1218,1139544862318485724),(1219,1139531116342493384),(1220,120410080764051),(1221,8264789916147932979215),(1222,990912328639144083),(1223,3481963),(1224,32644945066126123295170586),(1225,11621966739224950030378),(1226,139104060407989),(1227,9335169527061367455956),(1228,109411771653779054783848495),(1229,711654509138894875),(1230,1139531116342124698),(1231,35063092006408789468790858),(1232,38689574254271261716135983),(1233,9298262516566905512115),(1234,132506252443855),(1235,14020088508102268911676),(1236,102816282927131),(1237,1080987619922919581),(1238,136349642858551),(1239,1135037413930541228),(1240,85770296074299),(1241,626468388938756412872705859722),(1242,7505387856700126030729720984199195),(1243,133605361270938),(1244,13577366650333239574576),(1245,116562125750471),(1246,13356005721448725102666),(1247,1288079525166710815),(1248,13208386729563971436582),(1249,1974378),(1250,4219177001118470015299023543566472),(1251,10551960980964577107997),(1252,309519165997517732022860587048),(1253,12765709902292852490266),(1254,13577312604388663763017),(1255,13577312604388730871887),(1256,8634067138824709456011),(1257,61057026490673648194666635),(1258,8966176068551893532811),(1259,12987052816778052313120),(1260,70726883228319875366248510),(1261,228707009282110),(1262,11585037196439035699226),(1263,195616893917576365164294520846),(1264,38690238436163497690366014),(1265,15200693646216236204092),(1266,76473745668184817652080828),(1267,76473524289237686672859340),(1268,4722789853673566847002),(1269,1950092727203282982),(1270,126457931743432),(1271,136905372393641),(1272,8486331036855090659496),(1273,623997044361407779714067169424),(1274,15906644173),(1275,130307229122760),(1276,9187559539076058734792),(1277,13208413754460270772294),(1278,136905574195431),(1279,1121528812662317265),(1280,1139547611231781084),(1281,94904624852840169098043423),(1282,62870046267194771252543623),(1283,14020088512500852293692),(1285,9298276039463033012434),(1287,1139544312227045589),(1288,12765845008632473411666),(1290,1139544861982859464),(1291,86441110967250403264249873),(1292,15504007378),(1293,9335151511563212128465),(1294,9335151511563212128460),(1295,846779546229530781),(1296,2535581007247460636867288379924506),(1297,76171182126839191989092411),(1298,9187573055922254758088),(1299,990912328303599755),(1300,114852565058373787260248124),(1301,104576695564619044209549341),(1302,1013430326641533073),(1303,1053937981860438159),(1304,8634062628074497925258),(1305,128108541395150),(1306,1878060425422848074),(1307,133605764063437),(1308,916142128071627735384957280306),(1309,120960976576539),(1310,576504186167099423),(1311,198094285153421643450671120401),(1312,7464506133608252709602844006023184),(1314,1666466560019808338),(1315,1878064824006230098),(1317,16107184253),(1318,37783101309060161110409278),(1319,111225787599529900205940815),(1320,103916265373864),(1321,136905573933257),(1322,9335174027361318961352),(1324,1139543212648267957),(1325,3039579),(1326,680007),(1327,12765570287955624935495),(1328,139103053611165),(1329,1085466478122434705),(1330,132503232192657),(1331,133055538430150),(1332,133056410894537),(1333,1089999217559765193),(1334,1103508366838841544),(1335,139104530219221),(1336,200662080110598),(1337,14161100934),(1338,1049465170840576134),(1339,61147003124512628533347499552801423432),(1340,9335146978823103701131),(1341,1058466873409495179),(1342,76473192009122789901680778),(1343,986391685037965469),(1344,73146911988722182323912850),(1345,8929066404872709161106),(1346,1396214294936748087),(1347,8965959886421984624774),(1348,914333540640178315),(1349,846779546028187787),(1350,1058449279075721355),(1351,10268786822),(1352,1253514),(1353,13577366650333038387277),(1354,1013420427748548753),(1355,133055538405577),(1356,1666466566462398514),(1357,120960977158219),(1358,1094477526137757862),(1359,12617998483),(1360,121510733349021),(1361,1135044011537342665),(1362,1139547610493149365),(1363,9187523510829667917998),(1364,1139539913106481325),(1365,1139547609687875765),(1366,76473487157030168680571050),(1367,1135044011537080521),(1368,17531343052985563827470346),(1369,38689906390261073732845630),(1370,134706416558269),(1371,9150404799263593185330),(1372,1139540462862180509),(1373,139104932921557),(1374,136901614297260),(1375,136904701305001),(1376,76171514204273412018962632),(1377,139100905865373),(1378,133055538430023),(1379,842273747645841542),(1380,8265069165717538734161),(1381,139104597278893),(1382,130306826453197),(1383,986403230916870298),(1384,1094478076094898330),(1385,1121529911972421813),(1386,5132066197314388150353245138157755),(1387,1139544862318100653),(1388,76473745663681218024734920),(1389,76473745663681217957617864),(1390,16443416774),(1391,1139547611030405333),(1392,9335174029561080414408),(1393,932325396946477190),(1394,15089954596491553226758),(1395,1094495120203047116),(1396,133055538389193),(1397,9334894762398953218202),(1398,1094478076094660755),(1399,8929066404873044705419),(1400,1666466560019677234),(1401,136904701190297),(1402,1139534415615615175),(1403,111225898316026437949849648),(1404,8965964399367460831366),(1405,121510733373638),(1406,14094557385),(1407,76171514204273412019036360),(1408,1139547610829095133),(1409,4722789854223926640666),(1410,1950092727270432806),(1412,13288923274),(1413,616567590109691214169331998873),(1414,1058448728716075162),(1415,94018647244934),(1416,1058448728715903115),(1417,1842004685268148230),(1418,1824007878944710662),(1419,123709890822301),(1420,102816485294234),(1421,1139531114798727325),(1422,842270998598508698),(1423,120960977551507),(1424,1013412731167154318),(1425,321263112565330333312722423503567937839244),(1426,13355929156954645700650),(1427,86441553689108172293513230),(1428,85221950218374),(1429,15101198369),(1430,136904768422005),(1431,1103514961828012178),(1432,9799065738),(1433,846779545021571226),(1434,1094501717742616780),(1435,15975159617400802197518),(1436,8265082710607321956496),(1437,1135011021960085660),(1438,1135011021960126620),(1439,842273747042099354),(1440,12013617286),(1442,75263897245622235187871888),(1443,114852675792886373519163437),(1444,61148037648729304142400375150719852561),(1445,133605831172274),(1446,133605831172277),(1447,8966135553747634798738),(1448,1080994218401956011),(1449,1612398074918617126),(1450,986376289995858059),(1451,9187577560622265974936),(1452,13651113095330943262802),(1453,936862535235256395),(1454,986402131471908998),(1455,1878064824006098994),(1456,38689094494803559316799526),(1457,6862891406993494630427),(1458,1974499),(1459,1121530460318908568),(1460,1139531115805253786),(1462,8486511180284925698087),(1463,11585118260682304167978),(1464,1013431426086076573),(1465,1139531665762648237),(1466,9335174031210079281335),(1467,9335174031210683580598),(1468,927828394320977935),(1469,13577731441903123890273),(1470,111225898279992691517685777),(1471,76170628652456088264343707),(1472,8117553794560386285702),(1473,9335174031209676587160),(1474,123155906691105),(1475,134156727894235),(1476,4178636939805184104236678524436511),(1477,113260301246479),(1478,846779545692659851),(1479,75264635363109005893558429),(1480,1433702),(1481,1253439),(1482,1433712),(1483,1433706),(1484,1099002566443196530),(1485,96217938935951),(1486,1892430),(1487,1892398),(1488,100065357193279),(1489,102816753819818),(1490,3813556041609573616943441440530470),(1491,134156727500975),(1492,123708481208477),(1493,9150566928848098377817),(1494,299615645461932319828600889361),(1495,12416442431),(1496,8265123232005697019962),(1497,316941969902739739749866799121),(1498,12322906976431257542726),(1499,12550660251),(1500,1135028616763613340),(1501,8634062630277010899082),(1502,102816082649247),(1503,87420973490319),(1504,1925232),(1505,986391685037899935),(1506,14094573769),(1507,8855491084563197567006),(1508,16175153379),(1509,73146911988722732079726738),(1510,1139547611231781052),(1511,846779546162536602),(1512,945855987910377618),(1513,96217066512527),(1514,6494042137350181625991),(1515,15385147569556775780426),(1516,1139540462124204220),(1517,990912328102027403),(1518,1058466873409249419),(1519,1053939631262097546),(1521,128657693171867),(1522,13577348635934797389872),(1523,9187564045973885362352),(1524,1139547610761617589),(1525,8892393620597372297385),(1526,132506252443860),(1527,1053957225595887754),(1528,139104932921525),(1529,7505090787060778842275767782883358),(1530,12765628834750780792858),(1531,132505379938449),(1532,74051429380880543238307900),(1533,1094498419342008529),(1534,73148498570860252624437448),(1535,13355929156955920621615),(1536,74961665885272724960952352),(1537,1058448728246075526),(1538,27717009467),(1539,27717009470),(1540,128106997809320),(1541,86446239585475346231984159),(1542,131951059410991),(1543,846779546028163206),(1544,123709756276893),(1545,2170445636063934506370168323809294),(1546,79172421296209),(1547,13208386729564038815782),(1548,136351656902713),(1549,13356577678601401155626),(1550,85768416796697),(1552,69291121041790809157195973726378098714),(1553,13355924648408021327914),(1554,623996742166819330510323900585),(1555,9335169527061702738093),(1557,842273747646120104),(1558,1135041812513841332),(1559,76171514204267912849981620),(1560,9298249016208954138736),(1561,1080992019110305960),(1562,65893947393870761792094364),(1563,1053963823470985419),(1564,74055672388769408869400722),(1565,13872496542763753201720),(1566,16309248135),(1567,1058466323049701515),(1568,6899906535768945041562),(1569,6899906541816393212043),(1570,1094478076094898346),(1571,1094477526137757831),(1572,1269903),(1573,111225787599529898527817745),(1574,1139514622124392616),(1575,66800641758581733673123996),(1576,136903225057464),(1577,9298262511619103187123),(1578,139100906021032),(1579,8855148803289835233310),(1580,120410617364555),(1581,37783396492988639789695036),(1582,9187577560622601748679),(1583,1085491220020158675),(1584,1396179110363332663),(1585,1121530463943188690),(1586,38688983890914605919617038),(1588,9187577527084074205336),(1589,9003105611335123452051),(1590,846779546028318867),(1591,981870484633411611),(1592,708167594684214036332414230542),(1593,1292596872448065586),(1594,14020088509750865256508),(1595,8265123242997524987979),(1596,139103322046624),(1597,126034464712438064106168349),(1600,133606300934298),(1601,133605361328329),(1602,11585037196439035723823),(1603,37783101309053563839307835),(1604,9335147005211651268781),(1605,1819518574713471015),(1606,134705208270977),(1607,10603716655),(1609,1080965627274182828),(1610,109412398870107956040917039),(1611,1099011913835569335),(1612,124806113878154),(1613,123709018071193),(1614,309519165923775795572653817873),(1615,76171182140358783877128334),(1616,1824026575072108616),(1617,1837537373954220104),(1618,222109000056931),(1619,1914089222441812010),(1620,87421711687819),(1621,2596457942689168883803926728884255),(1622,37783101309056862575353898),(1623,123708950970513),(1624,123705796829329),(1627,4722803382616404246560),(1628,279806791001833873330267201553),(1629,1139547611231649980),(1630,316941969976580762539573641245),(1631,136905506594969),(1632,8855491120847081283680),(1633,1396217593471623218),(1634,1089998668676251814),(1635,716158662213771398),(1636,139104060121269),(1637,139104932528309),(1638,103916131229862),(1640,86441553765684210439553055),(1641,123709823328401),(1642,8855473062466562695215),(1643,9298140851200600817696),(1644,6899906535768945041547),(1645,9187573052623585460403),(1646,136902688047273),(1647,62266099888730169598787616),(1648,5756032695184325312527),(1649,1121529362954821816),(1650,86441664446150301964304415),(1651,139104932503705),(1652,16712007737),(1653,38689094625415645897162783),(1654,1974318),(1655,136905372786872),(1657,76472675437228434505547921),(1658,981871590655615111),(1659,139104932765880),(1660,66196547657538609962229900),(1661,136905372278937),(1662,842259452384067718),(1663,62870046285209169762017416),(1664,76171514069136283052466355),(1665,38689869402176441069002778),(1666,9298194897145512566875),(1667,1121498023584923801),(1668,8855491110951476633678),(1669,9298212975316300472413),(1670,103912170799132),(1671,1121524414548639913),(1672,9297807599670978142223),(1673,986391134678106251),(1674,98967926169768),(1675,108203104088588605979025455),(1676,73148720008353628869181578),(1678,7600896314764337471503),(1679,5801308944721869864794707848331295),(1680,2810231495502891112119826162936090583573848126),(1682,316946805790553200696800821280),(1683,6862837345655286128655),(1685,8043708236831480209423),(1686,9298240005716868702286),(1687,7707939643711617773674649356976188),(1688,17780331217934466262879278285306675214),(1689,66800715464475091397607563),(1691,1094498968963326135),(1692,896306371543924372040243961903),(1694,316950433269073898224575283262),(1697,12013789322),(1698,1085491220086775965),(1699,132498332278827),(1700,109412398870107956041179215),(1701,1135030266232520905),(1703,1302552),(1705,70730203804383279426691134),(1706,2596457948433337603578768472531004),(1707,73446966471072129072193565),(1709,123155906789409),(1711,136351656960057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564240,get4 s2564240 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564240 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eca169c08b00a5 0x2f45e844a7871a 0x1f1e5458af889ab 0x2fd401a8069024d) (w 0x249447083d908f2 0xe341fc84f30e0a 0x1a63ec877d0032 0x1e0a093c8ab1801)) (q (w 0xfe64078817094e 0x33f2253c0191a61 0x22866228ad1009a 0xe243ff8715100d) (w 0x19bc50584290b42 0x14443a18011092a 0x30e418c43898b3a 0x5840d48ad115da))) (q (q (w 0x152446b8b7f0c4a 0x132458b86a91a8a 0x61c07380808e2b 0x204c1fc819f1952) (w 0x1c7c2d084950fce 0x167428887430e2a 0xe243e0825b025a 0x2d04654819c8103)) (q (w 0xccc0768a2f063e 0x2040c481871666 0x1c542d0812d01ba 0x14443a183890f82) (w 0x2762040c25b0b3a 0x24f43ffc9ed0852 0x352c2d08495101e 0xe243e087150e3e)))) (q (q (q (w 0x1674288874304b6 0x2132040c8110102 0x28421c4c4c50992 0xc844ed83191252) (w 0x17844ec80190e6a 0x247c214866f092a 0x24444058d2e8e2b 0x30345bc824f0d56)) (q (w 0x309464981f712ae 0x1f9c18f81bd03fa 0xc84197833302c2 0x2484450893d026a) (w 0x178438a80f101de 0x16ac33784950712 0xc6413f8ab68713 0x1aae0b0815d0352))) (q (q (w 0x1d9238ac0191749 0x2c2409a87150642 0xdfc6068531037e 0x12543558501082a) (w 0x16ac48f87e70cde 0x2c5c1b18389098a 0x1d0433c88a08a63 0xe2429886ab81e2)) (q (w 0x49e5c281268713 0x207c40b876f1031 0x1c5640785318cde 0x16ac24a876f923e) (w 0xfe440948a38102 0x7dc4ab87e7170a 0x1adc0de80ef1926 0xccc0b08921153a))))) (q (q (q (q (w 0x2284296815f065e 0x19bc24a88a301e2 0x2043fe83890b56 0x1dba1c4c01104b6) (w 0x1ff42d583890d56 0x20412d8011092a 0x15141b181d68713 0x25cc42685dd162e)) (q (w 0x269a0ebc4c50992 0x21044218d49129e 0x4b416944c9908e 0x209c684855c85a7) (w 0x7445946ab905e 0x33f43e3476f8bd2 0x239418c47c79516 0x5ec03487d49147))) (q (q (w 0x1bfc5c28b790d22 0x41c0ae847d014a 0x1a600c8153092a 0x5c009880f0632) (w 0x247c3f3871f01da 0x23866608846914f 0xf2445180f1114d 0x11442f084d10786)) (q (w 0x16ac3fe8a190852 0x4412d838903ae 0x205c6aa88188bc3 0x132438f88a3903e) (w 0x132624a880f0a0a 0xa6c55e81d305ad 0x178419084c883a7 0xe24040825b03ae)))) (q (q (q (w 0x178607888a08993 0x67c18d81fd1015 0x229e3f3812d1666 0x2f44473c5df16ad) (w 0x22cc10881bd15e6 0x239457683190636 0x1ff440788a7052e 0x239c18c48a7923e)) (q (w 0x10a4070801300d2 0x229c076801d002e 0xf0c38f891f0fce 0x75c3fe880f0792) (w 0x204a034c7fd0bc2 0x1a4190871f1146 0x134424a81d7101e 0x75c2d584c90e86))) (q (q (w 0x20412d80110712 0x22ac29840699022 0x1f1c356880f05be 0x1a428887fd092a) (w 0xe26008825b0102 0x18e442a85f910a5 0x1cf41b581df0c76 0x348458b81bd1222)) (q (w 0x1d0433e89db0e6a 0xcbc19981610cf2 0x10a443a84950642 0x6428887431416) (w 0xe2449e87148993 0x1ff426482df092a 0x96c008808100d2 0x69c0418a0485bf)))))) (q (q (q (q (q (w 0x1ea2093c0dd024e 0x3b4455881311a6 0x14443568127101e 0x1e7433e8764824f) (w 0x1f1c190815f02c2 0x10f443a8495024e 0x20450584290ffa 0xf241e1801104b6)) (q (w 0x14443a182df09a2 0x20403485af00d2 0x97454341279022 0x4b459089150122) (w 0x24a430640918342 0x177c18c810708fa 0x74070842916ae 0xb7e00c85110f8e))) (q (q (w 0x14041bf8bf90c49 0x125416f832102c2 0x6404888ab162e 0xe0413f8cc285bf) (w 0x1dc421488d90bd2 0xb7c42b87fb0e7a 0x144424a80911156 0xf72048c019162e)) (q (w 0x641c6873d14ba 0x203c04885ae85bf 0x1a409380110ffa 0x207a048c25b0102) (w 0x85400441279496 0x16bc0af86b70713 0x1444078829d1142 0x132409380908993)))) (q (q (q (w 0x20403480110ffa 0x177c0f6409184b6 0x854169453193da 0x1cf2169c0ed12d2) (w 0x27b421488171156 0xf246a58c3705a6 0x1d0c268880f024e 0x443fe80910a22)) (q (w 0x125412d808100d2 0x132404080690b5e 0x4412d80810ffa 0x169c034c81100d2) (w 0x2462cd80688103 0xe3c58a80b10001 0x10a423c847d059a 0xd7428684610e2e))) (q (q (w 0x72449f851f06b2 0x205440e87ed0a6a 0x236438e880f1032 0x12544ed87711252) (w 0x21d42a981530b9e 0x4448f87e70032 0x1a404080910b46 0x23943ce400184b6)) (q (w 0x42d180e901e2 0x63e0806904b6 0x462288457192d 0x118410c85df063d) (w 0x2a5400b8379012e 0x4b45908b8f0a02 0x24658b81d70342 0xc642b482bd17a1))))) (q (q (q (q (w 0x5740d4831b15da 0x26a423e409782c2 0x276c4868929049e 0x10a42ef80190d32) (w 0x30345bc862508c2 0x140420a837f06f2 0x2c5c2628495012e 0x244093891f0fce)) (q (w 0x43e080810b36 0x22040c25b00d2 0x1f04450815f13aa 0x96c04080e901e2) (w 0x3b444e408180d2 0x15ac0fe82190012 0x27b40f6843d0bba 0x58454f40918e3e))) (q (q (w 0x4b407681870012 0x24604887e6812f 0x57e4f685dd03d9 0xf1c000859b0121) (w 0x13443e085a7077a 0x2046a585a30fc6 0x23ec634409180d2 0x586228845715a6)) (q (w 0x3a40788c030ad5 0xef41e38d4b02be 0x24400884d10b36 0x1a400080810b46) (w 0x1a640880018f82 0xb7a040c0190ee1 0x3392048c6570dda 0x21f20afc019120a)))) (q (q (q (w 0x1afc37686fd14be 0xe340e482cb0d7a 0x26b400c8817102a 0x205a0ebc0dd034a) (w 0x1e412dc7b51826 0x203c40881d70f9e 0x23bc46b81890fce 0x12542d0891f0b3a)) (q (w 0x354a0ebc7ed00d2 0x10a42d5891f1266 0x130c2638495109a 0xaf603481d7101e) (w 0x1a642f486c11509 0x6424a873d0852 0x19e409f8c0e85a7 0xb7e2f1801d0ede))) (q (q (w 0x106c1c7c1a50a01 0x20441698816878f 0x144449980dd135a 0x125449987c488af) (w 0x203c0eb84571022 0x3da22bc7ed057a 0x119c36b81b50192 0x9ac13485710136)) (q (w 0x2df42dd83d90c42 0x1a0439d86ed10e6 0x11e437f86fb0df2 0x14d41fd836b0852) (w 0x20643cf88ef05be 0x24cc24a89ad103a 0x1e0c3f68019071a 0x20540d18189034a))))))) (q (q (q (q (q (q (w 0x204448f88ab0cfa 0x144422b87b5102e 0x1a440781d7057a 0x11b46a7409b8f82) (w 0x204c40c876b0193 0x26c4078495103a 0x24e43e240f78b3a 0x26c24a80f71022)) (q (w 0x204449c87fe81ef 0x26c07b880f069e 0x14fc38240f7892a 0xb0440c838d12fe) (w 0x247c33e81890b42 0x3dc40b88131022 0x26e3e084950136 0x30341fd806f0741))) (q (q (w 0x1f3a07bc8190f06 0x1e1c1e389ad02be 0x23bc0e4853501ee 0x24cc40a881d1032) (w 0x166c2d387e7101e 0x1fb4034809b0b46 0x1fb40e480f682bf 0x206429a8501082a)) (q (w 0x57c0c48815103a 0x24cc26187e7101e 0x26c2d385a30b36 0x26c2d3891f00d2) (w 0x15f4353873082bf 0x1cec28f89cf0a1a 0x1c14385826310d6 0x206429a897f01aa)))) (q (q (q (w 0x1f9c1d6859b0392 0x12543f185a709a6 0x154c03486310b9e 0x207440a880f069e) (w 0x6646a741d79026 0x1fb440981d71ab6 0x57c04d85a30f6a 0x21fc00b80968137)) (q (w 0x4b418d8319151a 0x10a44264097866e 0x168c40788170e7a 0x1f1c66f415f9022) (w 0xb4c4d680dd01c2 0x644078511102e 0x206446d87ce8333 0x203c24a859b012e))) (q (q (w 0x1f9c03484cb1026 0x12540af81990b4e 0x1f0419b84cd099e 0x132c3f688111272) (w 0x24204bc0690136 0x2a3440b40918032 0x1f9c0048b8b0122 0x234c07087c701b2)) (q (w 0x204c04b81890f2e 0xcdc24a8811101e 0x26c26589390f82 0x3b43e3409180d2) (w 0xcdc048891f1156 0x2463e080690136 0x1f5204bc01912c5 0x210442187891972))))) (q (q (q (q (w 0x7b204dc8310f76 0xd3c30085a10b56 0x57e03480910b1a 0x2443008b6516ad) (w 0x2efc053419980d2 0x6f43138c9303ee 0xfe440841d78a4a 0x204c0cdc6f30336)) (q (w 0x2d5c2d787e703ae 0x57c24a8c6b0332 0x18044b883350662 0x58426983c90786) (w 0x1a4048858d0f82 0x152c5f586268333 0x66c04d41d7837a 0x7dc04dc80f015a))) (q (q (w 0x1f9c2a386271926 0x75c62a85af0362 0xcd41e183c90332 0x25c426986430662) (w 0x18043e0849502c2 0x57c03480910b1a 0x586626897082bf 0x24430087c10fc6)) (q (w 0x5820ccc34f00d2 0xbcc0cc8c6308a2 0x16340af891711f6 0x1a404886010f82) (w 0x22ac5d7891682bf 0x57e034809102be 0x3cc2b28cf50639 0x2c2c5b38563179a)))) (q (q (q (w 0xdfc21e8cdb0a02 0x245c31288fb1466 0x168c30087c111de 0x1a4048815f16ee) (w 0x66647d81bc82c3 0x1f8c4b88331066a 0x18043e08161069e 0x1a4048815f0b46)) (q (w 0x2409a816682bf 0xa7c07080fd0202 0x144411f892316ae 0x15142a489170cf6) (w 0x3f630083370c4a 0x161c2b28ba30379 0x245c36a80fd16ee 0x132c56a8a610c02))) (q (q (w 0x2440af84cf099a 0x2c3a07ec0690f82 0x19e45688c4501e2 0x58614e815f8e82) (w 0x641c6871308f1 0x2de440788171022 0x7dc1c283ed082a 0x95c33d8331037a)) (q (w 0x177454e87e701c6 0x14b429280ef0852 0x2d944778363109a 0x131c0b085110ce2) (w 0x3f40088069092a 0x36c12b419b8f82 0x2410d814b188e 0x19e45688c45009a)))))) (q (q (q (q (q (w 0x16845b2829d0e82 0x2b440268c4481b7 0xbb40d8809a809b 0x6f454e81f103ee) (w 0x190419883350d26 0x2449e87e7009a 0x12542d580f101de 0xf241e1829b00d2)) (q (w 0x66c06d801109a6 0x57a008c0fd0f82 0x3f43e080110a22 0x1782008c0fd01d2) (w 0x1f04008809b866e 0x17da008c0fd00d2 0x31c23d89fb0196 0x1a14494871d02b2))) (q (q (w 0x1e7c67286890d16 0x1ed440c88150f9e 0x10a44078811103a 0x325c49e87e70316) (w 0x190408380ef01c6 0x311435b836b0642 0x169c282856911de 0x166c24a81610b46)) (q (w 0x3f43e0801100d2 0x35c40940c78032 0x32e00c893301e2 0x442cd80c70b46) (w 0x3f43e0809b01fa 0x74c0de401180d2 0x240268331066a 0x180464b843d01e2)))) (q (q (q (w 0x322455e89168137 0x1f045ba809b0a22 0x4603480fd0022 0x444f687e317f9) (w 0x26e00c817880d3 0x13d2063c01902f9 0x6427840db8032 0x56600c817a81fb)) (q (w 0x5fa0afc01902ed 0x6423f41618032 0x5e600c847c82ef 0x13ca0bdc01908f1) (w 0x64277417d8032 0x66e00c848082ff 0xf6a0e9c01907b1 0x641eb41d78032))) (q (q (w 0x9a600c83dc847f 0x252215ec0191295 0x6444042d38032 0xbb600c84d685bf) (w 0x1d5a18ec019138d 0x6435d434f8032 0xf2600c861e875b 0x276a1ebc0190d31)) (q (w 0x643ba43d98032 0xf7600c865687b7 0x27a21fcc0190e95 0x6447644578032) (w 0x11ee00c869488f3 0xd1223ec0191109 0x6452643458032 0x120600c888c88ff))))) (q (q (q (q (w 0x2eb2262c0191565 0x6443b44c98032 0x133e00c86b0899b 0x31c2268c01913c1) (w 0x6462d44d78032 0x13c600c87c889df 0x1502279c0191939 0x6465644f58032)) (q (w 0x149600c89a08a1b 0x1cfa296c01912a1 0x64655453f8032 0x158e00c8cbc8a83) (w 0x242a2b2c01916c1 0x6458145698032 0x177600c87a08afb 0x113a2f0c0191a05))) (q (q (w 0x6445f444f8032 0x17e600c8d3c8bef 0x1392306c0190d85 0x6460544e58032) (w 0x188600c8d1e8c3f 0x4ea321c0191711 0x6436d413b8032 0x7ce00c81f28caf)) (q (w 0x349206bc01901ad 0x6444a46818032 0x1a2e00c8cea8d0b 0x1a7234ac01919c9) (w 0x234403440198032 0x18044668ad880d3 0xd4c4d28a248d33 0x321234ec81b17da)))) (q (q (q (w 0x205c3da87fd0656 0x167c00046a7903e 0x6408869d1036 0x6dc0f889af0b99) (w 0x40469b82f68d5b 0x1ab431286050c5a 0x235c316859b16ca 0x446884190a92)) (q (w 0x23ba000c69d1036 0x1804302c6250a92 0x1a7640d869d0002 0x2d8a356cce309f5) (w 0x31a358c09b137e 0x291c34446bb80da 0x1afe03580c68d7b 0x1b72361c05502d1))) (q (q (w 0xbda36bc46508d6 0x81426742bb8576 0x12d427d46db871a 0x29c02e81b08e17) (w 0x1c5603c81d68e27 0x1cd61f7849902f9 0x8540a38b3f04bd 0x1d0624a89a68e7f)) (q (w 0x31023a5c10d02b1 0x229406347578272 0x2cc328476580d6 0x1c4c055476b888e) (w 0x1dbe493817c8e27 0x1dc60b0869107ad 0x33fa3bac13f1621 0x15b4327479780fe)))))))) (q (q (q (q (q (q (q (w 0x1e8610284568f3b 0x12423d4cc4f0a5d 0x2ec18f47bb8286 0xfec3c147c18532) (w 0x1f1e2d3893c8f8b 0x8405984490ca1 0x176c2eb85bf0772 0x1cdc0af809f0142)) (q (w 0x2494348867f0e8a 0x64432986f10dd2 0x14c0b28062813f 0x20440a384910f46) (w 0x27c0e98387071a 0x1b41fd81910046 0x98412c826f0f06 0x203c01981b70f9e))) (q (q (w 0x8542d088190b5a 0x141c45583430ffa 0x8e49e85ab102a 0x4ec3b18a07118d) (w 0x176c314876d103a 0x1c3c24a8ab50852 0x141c32988110922 0xc8402585ab102a)) (q (w 0x8c12f80470f46 0x1e7c3e38817042a 0x9fc074800901c6 0x1ff454e881b05ae) (w 0x24f40e780f10686 0x2f5c46440639156 0x18340e987b50dd2 0xfec0c88063071a)))) (q (q (q (w 0x11c03e87a30f06 0x141c011825f00ca 0x1f1c40b85ab102a 0x16b42d0880f1032) (w 0x38c004879f042a 0x3a416b827f01e2 0x1ff40e78a9d1036 0x22ac49e87cf0686)) (q (w 0x168451088188047 0x1ed4190810f00c7 0x195462087a3103e 0x85400188ab0f9e) (w 0x27e49e83430ffa 0x207a031c0631279 0x1ff4190806318aa 0xfec30640638686))) (q (q (w 0x9b440c878300da 0xb54615825f0b42 0x1ed40c58063062e 0x27c0838047026a) (w 0x1ff410a88ab0f9e 0x21a2031c93d0686 0x1f42488769156a 0x168412f88190096)) (q (w 0x207c59e83210b56 0xc7c32a87a305aa 0x18c40881470eae 0x22ac3e7865301c6) (w 0x85400183cf0046 0x27e49e83430ffa 0x310c09a83150379 0x2e520b2c3430ffa))))) (q (q (q (q (w 0x28ac37d898f1a92 0x1ff462a831684b3 0x344c40843158686 0x1ed418a881f04b2) (w 0x1f3c04f827f02ca 0x1ff410a80231156 0x2e4204fc93d0686 0x206c49e809f0a0e)) (q (w 0x66a04fc93d172e 0x18a0b2c5db14b6 0xc7c0a3881101c6 0x24f410a88ab0536) (w 0x27c5cb83430ffa 0x22aa011c023127a 0x1d02011c0231242 0x8c47c409f8642))) (q (q (w 0x17b440f4023991e 0x1f04594831e84b3 0x22ac16883430ffa 0x18c40843158046) (w 0xc7c18a814703d6 0x3a40788009042a 0xb445c983430ffa 0x323c47c80231156)) (q (w 0x8e49e85a7102e 0x2f8a031c6e703a5 0x13e418ac3eb0b4a 0xd0c5db87fc8773) (w 0x3bc33e460d8046 0x1b9e07780228cfb 0x123c2f1862d0cf1 0x2bbc64084390ce2)))) (q (q (q (w 0x2ebc6a18bbd1786 0x1b9c48f8bbd063e 0xd0c3fe80230c1a 0x1c244b580228cf3) (w 0x1ff4373891f0c1a 0x6dc0ed46fb8686 0xb220edcb3b167a 0x1d6c360873b1692)) (q (w 0x306429a861d0eba 0x17ac0ed8601103a 0x16ac33888150bc6 0x303c57788190582) (w 0x60c6a182150b42 0x68c0d0865301da 0x19f40d287830c1a 0x1fb401183430ffa))) (q (q (w 0x1bec13f86e7123e 0x24450d84fa8593 0x177c2d389170b5a 0x16846078aef03b6) (w 0x2e840768d43042a 0x19e437d82c9018a 0x68430686e7123e 0x1ff4011867d175e)) (q (w 0x30641a740918686 0x1ff433e8189103a 0x205406e879f0686 0x168440c83f70b56) (w 0xb040488813123e 0x14c2164c02301de 0x76c19981bd19ba 0x16842d682c9122e)))))) (q (q (q (q (q (w 0x303c57782b30b56 0x60c0c080ed175e 0x1ff46a182150cfa 0x8c077891f0686) (w 0x223c1fb8b948593 0xb02298c189071a 0x247a160c02301de 0x8c16480ef163a)) (q (w 0x247a164c3430ffa 0x41c16080ef0a62 0x204409687b50cfa 0x1ff401182c90286) (w 0x2e5c04888130686 0x8e01180ef123e 0x3432048c3590e29 0x28fa160c121021e))) (q (q (w 0x2152164c65307f6 0x1bdc0cd45318a0e 0x19e6538857e8c1b 0x5621d3c3bd074d) (w 0x13ea33ec6f10d22 0x27b40348bed13fe 0x2a8c373c59f0b3a 0x49c33780010b9e)) (q (w 0x32340de40018e3e 0x1bcc40941278c4a 0x16942c68a668cdf 0x24cc07f84fb096a) (w 0x13ec57a80010cde 0x42cf866f01fe 0x42d48ade8b1b 0x9343f646f79266)))) (q (q (q (w 0x1bee40a88171036 0x16362c6859f0ded 0x2c0237bc2f51a0d 0xbcc31747158a92) (w 0x5643e742f3991a 0x16cc2ad471f970a 0x163440745b38a3a 0x10bc14781648e83)) (q (w 0x824101867882cb 0x48e09181648413 0x3140de82ef1181 0x449185e30562) (w 0x31cc0ac41659272 0x93a147c27f020e 0x163443c467990f2 0x1c7e329871e8eb7))) (q (q (w 0x1c7c3dd89dd0ff9 0x17543a686910cee 0x41c19085eb0a0e 0x2f6432288170852) (w 0x2ce42cd848b159e 0x2b6440d8423078a 0x4337858d0d1e 0x81440b43c59272)) (q (w 0x19bc190859b0612 0x88c18444238ffa 0x167440a43098452 0x69420a84fe8d1f) (w 0x132c0d584fc89ff 0x1d765cb87e68e3f 0x169c2dc85f70fcd 0x1dc2b581d703fa))))) (q (q (q (q (w 0x5dc2718817070e 0x1a3449486ed17ea 0x189431e809b0d12 0xd641bd810f0312) (w 0x1ed440d85130a02 0xdac54b8a6914ce 0x23bc26184cb0022 0x16340008653092a)) (q (w 0x24cc23888190cde 0x16e62d188168a27 0x26c34686ed176a 0x741ac837906d2) (w 0xfb42c6865308c2 0x144c27e818909f6 0x245a2fbc10f0cde 0xb241ac8a670202))) (q (q (w 0x420a8783035e 0x24cc23881731032 0x19bc28984fd09f6 0x7ca164c10f02a6) (w 0x1da6238858d0b46 0x1da437f86910135 0x17dc21482c915be 0x24cc0008653021e)) (q (w 0x19bc28984fd0312 0x168c0fc8c328593 0x205c53389171262 0x260449b838d06b2) (w 0x11c440c80010ca6 0x62427d83ed1266 0x6ac3c1858d1356 0x144c27e82c90f6a)))) (q (q (q (w 0x27dc32541f98cde 0x7e41608cbb152e 0x13ec16487b51356 0x431884710a26) (w 0x7e633789330b1a 0x1b435d893503a5 0x194c21984150f06 0x13f40c484fb07da)) (q (w 0x19bc2488387091e 0x204431886f3118e 0x6ba164c00103f2 0x144e07180f111ba) (w 0x1ff4324828b15e1 0x19bc27e810b02b6 0x17de000848b0852 0x176437fc28b0ff9))) (q (q (w 0x242f58357144e 0x404070862918a2 0x144c3f685f7035e 0x1e0c50b86890e8a) (w 0x10a4219881b082a 0x194c2458b1f1122 0x13ec40881731266 0x7e446384fd0312)) (q (w 0x19bc00086310de6 0xfa2289c2c9020e 0xb24289804f0912 0x13f20fcc1f91022) (w 0x12d40fc87cf0302 0x7aa164c0010cde 0x3bc1d482f700a2 0x18942d38b9b0c16))))))) (q (q (q (q (q (q (w 0x42c6843b18a2 0x10940d1837f0776 0x1f3c27e81a50776 0x24cc27d858d03f2) (w 0x19bc25a82c9091e 0x1bfc3f645138002 0x3bc2ec82a3063e 0x10ec31285eb0c16)) (q (w 0x74c0fe86e90e8a 0x1f9c4318879099e 0xb2424784290a26 0x10941bf89311036) (w 0x163432983870776 0x13ec1f688191266 0x425a84fd034a 0xb260fc87cf0cde))) (q (q (w 0x13f416481810921 0x1f3c3378001096a 0x2ed440b42c983f2 0x8bc364852f0dda) (w 0x192c190833d060e 0x45c1458001132a 0x1ed41f688110ffa 0x299c1ac881b0342)) (q (w 0xb2454b835713ea 0x1f3c27e81a51212 0x19bc27d858d03f2 0x14a467482c6867b) (w 0x1d142ec842913da 0xb1e37886e90d82 0x21e4212c5a70fcd 0x16345da81d7102e)))) (q (q (q (w 0x218c0fe86788a27 0x194c2d3852f0fce 0x8405045298b1a 0x218c43c880b0402) (w 0x20642c686530fce 0x205c3c182c91022 0xda400284408043 0x14a401085ab13da)) (q (w 0x243433f828d0506 0x77c28986f1058e 0x192c2f58335037a 0x27d419e8aab0c8a) (w 0x2a5c533835706b2 0x1e7c5c189091036 0xfb40c481a3034a 0x432984fb09fa))) (q (q (w 0x1f3c40c866f0b1a 0x24cc164881103f2 0x141c2d940218fda 0x1c742948817071a) (w 0x1ba4375890d0e4a 0x189431e85130de2 0x1e0c1ac837b07f6 0xf1c40d8a67102a)) (q (w 0x23bc261801114d2 0x2064337858d0002 0xb2440881f90f9e 0x3bc01040a19266) (w 0x860fc87cf0142 0x2860d283c718f1 0x8fc0e48b050de1 0xd643f682d90fce))))) (q (q (q (q (w 0x299c07783810b4e 0x24cc32985cf0882 0x1f3c050878307f6 0x23bc1c3881903f2) (w 0x461b866f0986 0x163416483a7000e 0x4440d41df8042 0xb242c681df058f)) (q (w 0x15144988a6883bf 0x24cc47781df102a 0x77e000866f0592 0xdfc49882c9152d) (w 0x242401083bb06ae 0x7e43e780a10b1a 0x24cc33781df09f6 0x68427e40218002))) (q (q (w 0x27020fcc4cb03bf 0x1bac40a871d0392 0x166c4e1887d0b3a 0x1f9c2c680010142) (w 0xb6410342c98b42 0x72428383810a46 0x205c2ce881513da 0xd6432987e70b1a)) (q (w 0x24e42cd820788c2 0xd6407787ed0592 0x10a401085a108c2 0xcf651986248593) (w 0x235c63c43a793fa 0x166c10387ec878f 0x178a103c5a101de 0x440d860116ca)))) (q (q (q (w 0x283c0088bec8a27 0x24e4000881b0b1a 0x10a423882c90a26 0x171427d45298042) (w 0x24e440d85290022 0x163423882c90a26 0x25da164c4290042 0x122c27d83bb0b36)) (q (w 0x449c8811096a 0x81c34e45298b1a 0x8421482c90a52 0x206c4c984228b67) (w 0x162410286990c96 0x25dc40b881506aa 0xe1c2c6859b0b3a 0x424781070916))) (q (q (w 0x16044bb45f78ffa 0x17dc3f3466f8b12 0x2d122fbc9790b42 0x12c120818704e6) (w 0x121c1d48051008a 0x50407580088cf3 0x6f433c8493027a 0x190416c86fb13de)) (q (w 0x189431687e70c16 0x16342ce859b0b42 0x130425e86170b62 0x17dc48785491262) (w 0x18ba09ec7fd0002 0x18be0008c8d1992 0x14a42d9813d1021 0x19e601084290592)))))) (q (q (q (q (q (w 0x2f0c02882131775 0x19fe0a18493066a 0x1a6600380511795 0x27bc34c859b1775) (w 0x50c249867f037a 0x24c42c6862f0cf2 0x20442fb890f0a92 0x10a416485290b66)) (q (w 0x152458080010042 0x16cc40885f7121e 0x421482c90a52 0x1c5449c42c98042) (w 0x17dc487813d0002 0x50c00089390042 0x166c01045b38926 0x1b264f781bc8cf3))) (q (q (w 0x24c42c6867f0d32 0x121c000890f0a92 0x18bc09e89390bee 0x19e41d4890f0a92) (w 0x8449c85f7097a 0x2c042d9858d0002 0x42fb890f0a92 0x267a09ec9390042)) (q (w 0x189440a85eb0a0e 0x206c40b856d0b3a 0x16041c389391262 0x189449c43a98002) (w 0x1fb43a387e6890f 0x27bc3fe85a1102a 0x18f40de87bb0b3a 0xea424385eb0c16)))) (q (q (q (w 0x15b449c89311036 0x42c088170b16 0xea42a4895e8753 0x24e416480210b12) (w 0x72a1d4c13d0002 0x147c2b080b1007a 0x222c4c78423060a 0x8143a687490cee)) (q (w 0x8743fe87e70baa 0xc8419a85a10a0e 0x206c2f58817037a 0x1a842cd89950c96) (w 0x29544878adb102a 0x14cc2a4854b0a86 0xf12058c0011272 0x17342d087e70eb6))) (q (q (w 0x192c2ce8235102a 0x41a884bd090a 0x37407782f68397 0x24e40db862f0c5a) (w 0xbde3208624843b 0x1f9c16c80ef0df5 0x16742cd85a10c5a 0x24e449886170b62)) (q (w 0x108e3fe83c58002 0xb2409e83a90162 0x2cbc3b344858042 0x1a642cd85a10ee6) (w 0x8743dd81bd13de 0x2c431789310c8a 0xea401082c9027a 0x12140a189390002))))) (q (q (q (q (w 0x27bc32a891c843b 0x18b43b9864112da 0x24c42cd85a10c4a 0x2c42428143043a) (w 0x84000813d0752 0x1ff2058c9390592 0x16842cd83c50ece 0x30c2208007018a)) (q (w 0x449c893108a2 0x11043b98422827b 0x166c2d086450c12 0x4f400089391262) (w 0x2ff209ec0b10042 0x28040a1c6450c12 0x1524058858d0002 0x24e4010813d0a86))) (q (q (w 0x11440088bfc843b 0x4f42a48543043a 0x2c449c80210b1a 0x40b28916827b) (w 0xd7409241659272 0x1bf43a8851d0336 0x1c9c39585ff0e3a 0x206c283855b133e)) (q (w 0xa9c55587fd02ca 0x1444221860908a2 0x150c1ab81bd102a 0x18c429985490a96) (w 0x24e430b80210002 0x267a092c817071a 0x206c1c6850707be 0x1a3c00089391262)))) (q (q (q (w 0x16242c08817024a 0x409e856d0b16 0x2c440882c90042 0x4962ce80208163) (w 0x24e405882070a25 0x172c44940b18042 0x2c045f6413d8a92 0x2c40008021027a)) (q (w 0x84058813d1576 0x2aec5f6413d8002 0xea61c683f8843b 0x20040608441040d) (w 0x24341d48d2b1162 0x163428385d50e9a 0x8434e85cf0592 0x17ac05884b5092a))) (q (q (w 0x205c40a80010c82 0x173413081f104ee 0x1f9c2cd80a10d52 0x87455d862d0b42) (w 0x401080b1027a 0x81e010859d0c4a 0x81c49685491429 0x401080b1027a)) (q (w 0x9fc0c0831e827b 0x1ff439485db03fa 0x168440a877b0a0e 0xf1c05081f90b3a) (w 0x255400080210162 0x205c1c6817b0df2 0x842cd84950592 0x171432241f99022))))))))) (q (q (q (q (q (q (q (q (w 0x8405881f909f6 0x106453641f98002 0xfe424a84fb17da 0x205440b838d0a0e) (w 0x7e42f5859d0b36 0xb24010858d1022 0x317c29441f98162 0x4f40fc8471096a)) (q (w 0x4f605880010042 0x40108a6f17d9 0x144409e881b0162 0x12d40084125824a) (w 0x42c6812503f3 0x49609e881b0162 0x160450781f917d9 0x163409e881b024a))) (q (q (w 0x2c605880010042 0x1254463859b04b5 0x2c43e786310ca6 0x24e41e3818909d2) (w 0x2612092c0010042 0xe3409ec81715ba 0x1a341ac86ed03a6 0x20440878b27126e)) (q (w 0x41e381890ca6 0x2fb405887cf00da 0x24e401084fb07da 0x74c49a8a1683f3) (w 0x122c1b38387020e 0xfb420c81f90866 0x1b409284fb17da 0x1f3c32987830f6a)))) (q (q (q (w 0x6b40d481890162 0x24e40008021078e 0x1f9c03c812483f3 0x2c43e784cb0b42) (w 0x49600080211272 0x81e19b85c50c95 0x75c1c683590279 0xd1c34686ed03a6)) (q (w 0xfb45f681890f9e 0x107c0d782070ffa 0x49427d83c70162 0x4010893903f2) (w 0x19bc0ad864a827b 0x4f44088433133a 0x107c0d7878300da 0x7e409284fb17da))) (q (q (w 0xf1c05887cf0b1a 0x1b600080211272 0x33b2092c67d03a5 0x2c401087cf00f2) (w 0x56e58085cc827b 0x49a0ebcc8d0c49 0x15240ad827304ea 0x12d425e84b906ae)) (q (w 0x49e000802100da 0xd5c2a4895902b5 0x8403684bd0972 0x1d920fcc1270002) (w 0xc6a103c653040a 0x81c3fe8317051e 0xbdc1168ad70bd6 0x167440a850703f2))))) (q (q (q (q (w 0x1f3c09e86530fce 0x206c05884c11ab6 0x984498859b102e 0x12e41ab854902b6) (w 0x1e0c010806d097a 0x168400084b5024e 0x1af435d41278042 0x205428384610852)) (q (w 0x194c2cd859d102e 0x24c440d80b10f9e 0x18942f583790002 0x842a4841d0f06) (w 0xd5c09381f980da 0x12f426084b91ab6 0x49e00080b1096a 0x18242c581cb06ad))) (q (q (w 0x45528625037a 0x72e010806d13de 0x188c0de83350549 0x1624350864b132a) (w 0x28cc2198adb06ae 0x49c2c681cb0a86 0x1b401085a113de 0x7e42e641cb8002)) (q (w 0x6f42c5864b046a 0x27bc0e58549154a 0x49c000806d0042 0x1d3434880c68397) (w 0x4565819883f3 0x205428389c28333 0x842ea82078b3a 0x18a415c8198843b)))) (q (q (q (w 0x820ccc0010c92 0x26345e84207840e 0x6f42ea82f50852 0xa2c3fe8335040e) (w 0x72c3f682d9120e 0x4f405887cf03f2 0x206c30585eb0ca6 0x409381990c02)) (q (w 0x2d6440b41cb80da 0x28cc40a859b0852 0x842c6862d19de 0x4f405887cf03f2) (w 0x180440d85eb0ca6 0x1b400081270332 0x19bc214821c840f 0x206c10381cb0c96))) (q (q (w 0x7e40cc85eb0c02 0x1b4010858d0ca6 0x1f3c0008127027a 0x162c55c41998162) (w 0x323419c86488397 0x72c3d28cfb037a 0x2c401081991ab6 0x666093800100da)) (q (w 0x106452a84330cdd 0x66427d8bed0826 0x842c68001024e 0x24d4134412780da) (w 0x204440b838d018e 0x23ec3048a6706b2 0x49c09e86530b36 0x152c49880b10f9e)))))) (q (q (q (q (q (w 0x666000806d0042 0x2c40108cfb0f49 0x6241e3819900da 0x66601080010332) (w 0x62401083c70001 0xbcc531815a83f3 0x45308549083a 0x2e140cc806d0042)) (q (w 0x2c40fc87a51ab6 0x8760e581bc840f 0x81c0e58ce70379 0x40fc8d5b0f4a) (w 0x66403680b10042 0x1a242838a3483f3 0xe341a3881b0ada 0x205c3fe8cbb0c9e))) (q (q (w 0x323452c8aab0672 0x150c0e58815037a 0x4f403680210002 0x2c43e781f90332) (w 0x872103c1271022 0x84000820703ae 0x8220ebc19900da 0x48c2ad85610762)) (q (w 0x277c283872506ba 0x48440d8689094e 0x1ff41c6816509ae 0x296455588170a22) (w 0x18c432981bb191a 0x7e409e85b10002 0x49c40880b10f9e 0x842a1881503ae)))) (q (q (q (w 0x50c4f6412380da 0x48c0de858b1402 0x163400085490a86 0x49c0cc806d0042) (w 0x204408787b48247 0x24c456289de8287 0x50c000806d0246 0x7e409e812703ae)) (q (w 0x59632980b10f9e 0x18240b2838d1385 0x1b401080010c4a 0x48e09181271022) (w 0x270a0b2c62500d9 0x50e5308143094e 0x432981650a92 0x7e409e806d0042))) (q (q (w 0x49c40880b10f9e 0x50a0b2c123092a 0x7e409e80210ca6 0x49c40880b10f9e) (w 0x50e0008123092a 0x190454b8bcf02b5 0x15240cc860b037a 0x59430080210286)) (q (w 0x1ff4083806d0002 0x19e440b84a70242 0x48c24a865303f2 0x204405887cf027a) (w 0x4043164123824e 0x56c2658273035e 0x152420c88d717da 0x1b409180b106a6))))) (q (q (q (q (w 0x1e020a1c0210002 0x1f3c19a84a70242 0x13ec32581cb083e 0x2c42c6865311de) (w 0x162c09181f9027a 0x50c2a980210002 0x19143048bec8287 0x48c0a1849502cb)) (q (w 0x84000858b00da 0x2ab412888068287 0x1a340d782f111ea 0x9cc116892f0fce) (w 0x56c2d08b2704c2 0x15242ce87d90f7e 0x132c47786a90b36 0x4f405886530986))) (q (q (w 0x1b434e85cf03f2 0x48c0a183c70376 0x162c0b280010042 0x8403681230002) (w 0x50e15c892e827b 0x2fb4304864f037a 0x172c5f881bc8397 0x24ba0e5c4fb0396)) (q (w 0xd5a0ebc1bd1992 0x131c0eb863d119a 0x48c09e81cb0986 0x4010806d0332) (w 0x13ec0a189e4827b 0x1b430586050c16 0x50e00080210246 0x1fc4556824d1001)))) (q (q (q (w 0x1f9c0d782d905e2 0x1684532822d125e 0x166c2a4815b106a 0x16c426588ef09f2) (w 0x1a742e786170162 0x6f42ce8833078e 0x1b409181990286 0x49c09e80010042)) (q (w 0x50c0de858b02ca 0x8403681990246 0x2002000c7410002 0x27c2010c61f0d62) (w 0x2554040406d8c46 0x167c40740b18bae 0x49e24a817c8247 0x355a09ec73b07b9))) (q (q (w 0x196c4174143893e 0x59624f853e82b7 0x5820cccb5f07b1 0x9405541cb80f2) (w 0x7c1ee40258106 0x20e46b8ba8803f 0x2b2055c38d09c9 0x18b202fc05f082e)) (q (w 0xf720ebc6250576 0x301c4f141f9931e 0x23aa103c56f0cb6 0x31415142098346) (w 0x876201817c818b 0x8b6669878711dd 0x5da126c3f701b5 0xb6c1484251893a))))))) (q (q (q (q (q (q (w 0x6ec305867a84b7 0x7e1c6801e84ef 0xa3e18c875f062d 0x2052152c8d109f9) (w 0xfc436e42b993f6 0x12a465b42bb87ea 0x45c12842c98cba 0xb6e2f684d084a3)) (q (w 0x123a179c4b50921 0x13ea0a4c48b0292 0x11c18f42f780d2 0x13ba19cc21503d6) (w 0x8c1ec43678046 0x175c3a283a98002 0x7e60fc8560878b 0xf7e3ba82191501))) (q (q (w 0x115a1f8c9eb07ad 0x31c62b43f58516 0xfe64868691049e 0x1c02031c0630b7d) (w 0x1dcc5dd44138776 0x1a2a20bc007028a 0x4c40b344238686 0x115e19b8a1e8263)) (q (w 0xd3a242c2191719 0x1ac169434f87ee 0x124426d849285a7 0xb441498c2e890f) (w 0x23e2d5829b011e 0x18b42a883531a01 0x2c628380b0893b 0x6c2254c3f70a59)))) (q (q (q (w 0xc6c32580a502ba 0x1c4c68a8239046e 0x2fca0aec293066a 0x41d484790e8a) (w 0x251441f42378046 0x1f845e385bc897b 0x8c410d44d78fb6 0x2b7c07f4231814e)) (q (w 0x131c19a8b7289b7 0x13960788ac6898f 0x6246ad802f0315 0x9cc011800108f2) (w 0x10409a80b70482 0x84432a8647020e 0xc0db858b066a 0x2de00082bc805f))) (q (q (w 0x1394149802f0d91 0x140a017c7cf05a2 0x9ce0c48d5b0b8e 0x1e2a277c9a513d9) (w 0x28c3c687910226 0x1ac083831b0476 0xaf423c874500ca 0x6c401180010752)) (q (w 0x9cc27780e30062 0x166c3f3854b0a92 0x33642e486290bd6 0x9fc3148c2d1346) (w 0x6f410887cf0006 0xbc677862d0a96 0xb442d0829b0526 0x44c41a402f89ca))))) (q (q (q (q (w 0x44c3df40319072 0xc6018810f0f86 0xc43de810f1065 0x41d484790e8a) (w 0x116c62940318046 0x3bc01741139346 0x401183da805f 0x243c32086d48477)) (q (w 0x23c248865504e7 0x51c00187a30096 0x7d4316445b89ca 0x116c39f8235037a) (w 0xc14981470f46 0x1f4222dc2d109ca 0x114c22044ef8062 0x13e42d58a3289f3))) (q (q (w 0xa6c22d86290c5a 0x116e3f3829905a2 0x16ac12f81f50939 0xb54168862d011e) (w 0x23e2728215005e 0x4d4289c0e30315 0x14a607784e50caa 0x182431681fb0169)) (q (w 0x2d60c4818b0c52 0x5b418d83cb16a1 0x2a3426581350c96 0x13941498529016a) (w 0xb440c480ef005e 0x1544f985028a53 0x4d458b816d00b6 0x62c15a86288a7f)))) (q (q (q (w 0x6242a781fb0a7e 0x151429f8512856b 0x14a431682b5093a 0xbc07784e50536) (w 0x1e9215ac2d10312 0xad607782b501c6 0x14a60b68cdd14c1 0x195429fcabf0b5d)) (q (w 0x1f722a1ca8d026a 0x8de0008a3d046e 0xa4c2c7853f0379 0x14fe017845b0486) (w 0x51c11bc23709dd 0xd5c18d8545020e 0xad413f853f16a2 0x18b431486090bd6))) (q (q (w 0x3bc22d82430a86 0xb4414d84e5005e 0x161468781bc89df 0x18b432584ef1552) (w 0xb4414986290c12 0x14fe10c87a889df 0x18a42f58abf046d 0x214c2538836846f)) (q (w 0x129c41845498fb6 0x152406a87d51082 0x1f6c06a87d4894f 0x35664784a700f2) (w 0xa4c0de838302b9 0x6f4120827b01c6 0x10426983c3046e 0xc6c0838047028e)))))) (q (q (q (q (q (w 0x182415a800304fe 0x18a431e853f0c5a 0x116c121854309de 0x3bc14982d1005e) (w 0xf5a0aec29b09ca 0x240c0008b7907f2 0x7d42a781fb06ae 0x7f402483130caa)) (q (w 0x18b430484ef02ba 0x323c16884e50c52 0xad4017845b01de 0x8de108824082bb) (w 0x16ba089c1130c51 0xbc22d82430a8e 0x2dea120c2d10c5a 0x26c684868d0e76))) (q (q (w 0x1f44414882f1046 0x327c606427b991e 0x35413082370362 0x51c020894d04f6) (w 0x38c18d8107008e 0x35631682110a66 0x35409a80590225 0x13941498241037a)) (q (w 0x116c16880ef005e 0x2b0202cc15d056a 0x6dc2a7859906aa 0x13c29785a3093a) (w 0x18b402c82190636 0xb44272829b02ba 0xfb40484059805e 0x1a3437684fb08c2)))) (q (q (q (w 0x30b44078c8f0d2a 0xad422d87cf0c52 0x3bc02c86291346 0x246168829b0526) (w 0x24206ac0430635 0x14fc2d7415d89de 0x18a4316863d0a8a 0x2440ae84cb11de)) (q (w 0xbc272829b00b2 0x116c12182d101de 0x18a432a8c2c80b3 0x29ec24785af157e) (w 0x57627c86288123 0x18b40ae85fd0b5d 0x1641878ce30122 0x1394017845b0486))) (q (q (w 0xb4414d82990526 0x8dc2d18a32846f 0xc3c671809102ba 0xbc22d824300b2) (w 0xa6c14c829309ca 0x14ba02cc2d10c5a 0x451e40918736 0x9060c484fc846f)) (q (w 0x1b0a13dc70d0fa9 0x6246ad8b85026a 0x7ec0fa80a2856b 0x2e1409a8c4100aa) (w 0x210a1fcc1891ab6 0x2e1222dc7851592 0x2162253c1890146 0x147412485070b82))))) (q (q (q (q (w 0x341445a44ef8a42 0x1c744098d0b09de 0x301c04082bd0e6e 0x4d44a644ef86b2) (w 0xaf43e7452f828e 0x13f22a1c02300ca 0x129c2a4c6291346 0x3bc31681fb03ea)) (q (w 0x6f402180490312 0xa4c16884e50422 0x129c29480b4894f 0xc4c1088043037a) (w 0x62407784e50526 0x23ac6ad431385a2 0x129e0c4831b026a 0x44a294c2d10a91))) (q (q (w 0x356c5c2813500aa 0x139418984a70a52 0x624168805901de 0x2e1403f83f88227) (w 0x1394168862d0a52 0xc340c4805901de 0x2d432a43138226 0x13941498313066e)) (q (w 0x44c18782d101de 0x195445783b8816b 0x18f4477854f06f6 0x18b407f86ad09f6) (w 0x44e3148cf711d6 0x153c1bd83150ca9 0x8743be431398a2 0x8ec01888d50fb6)))) (q (q (q (w 0x240c01887d50002 0x29841ab81f503f6 0x16a4189890f1812 0x18242f5862d0b4a) (w 0xf1210ec4950c52 0xc4e3ee87d71286 0x1440b784910061 0x11e4083831b0086)) (q (w 0xc5618980230002 0xee600181471701 0x87407180d30629 0x9fc31485eb0c12) (w 0x44c2d485a5016a 0xa6c14982d1005e 0xa6427280ef00b2 0xee401883128227))) (q (q (w 0x16a431485eb156a 0x9fc08983370b4a 0x13940778059016a 0x150c14d829905a2) (w 0xc60778001016a 0x301c15e873709ad 0x19403f8c0d0227 0x14cc00080b509ca)) (q (w 0x8c3f382d10c5a 0x23c02c85a501de 0x124210ec02f0062 0xc0a38b5d15fe) (w 0xc5627d88e28527 0x103c277817d1025 0x17ac189831507da 0x14cc071862908c2)))))))) (q (q (q (q (q (w 0x411d88d50c5a 0xc4e57f815d0046 0x1ac3ca8a410f1d 0xc4c606811309ae) (w 0x7ec60387370526 0x9fc24e81f50a9e 0x405a84e50532 0x1f9c168862d0a66)) (q (w 0x169414d80ef0046 0xbc018808f00b2 0xbe02c85a9043a 0x1e243f4819305a5) (w 0x22a43b8403182e6 0x56c414405982e6 0x1f041178a9e811f 0x5640b28688816b))) (q (q (w 0x1f3c3da8811103e 0x2a7c004415b8002 0x2d464c893a82cb 0x7ee00387c1017e) (w 0x144410ec5a5101d 0x1f3c270898a845f 0xfb444b80ff0a5e 0x11c22f815b07d6)) (q (w 0x3c40048147009e 0x259445b82f10316 0x1f9c28889f11276 0x203c2d685a50b52) (w 0xc840fd80010046 0xccc3b08107036e 0x3bc0dd83350536 0x2e9c34981d882b7)))) (q (q (q (w 0x6e60dc82bf199a 0x16bc1f580ff1025 0x18fc06b8a790ad6 0x24ec2f28b7508be) (w 0x11c1a08421045e 0x56c0008135009e 0xc4414d81b90246 0x1e0a0adc1fb0012)) (q (w 0x30340c987cf0eca 0x117c1f5889701fe 0x16bc49d896501c6 0x275410a85110fce) (w 0x7f4004804900a2 0x7ec011815b0d6e 0x2e7414d80ef0246 0x3c40b2415b81e2))) (q (q (w 0x206a0adc15b009a 0x440b88150162 0x9e01380a68163 0x2ab2036c54f00d9) (w 0x2d442ca81658376 0x7660a289b28373 0x762117c02f05ad 0xbbc11741d9800e)) (q (w 0x26746ad41d183a2 0xa6619b8a7e8527 0x1ed43e7818d0f05 0xb5e30085e2831b) (w 0x1a52189c35513cd 0x12cc3914315869a 0xf161a4889e8773 0x9321fcc3430e95))))) (q (q (q (w 0x198409d424d8cc6 0x10863f289d08277 0x32ba24ec49f0d95 0xd3431044a7835a) (w 0x135e0118656869b 0x1f8a272c35310f5 0xd0c36d44ef86a6 0x6600080188687)) (q (w 0x1642036c54500d9 0x23c69741b98372 0x14a632d85f8811f 0xb2297c65f0d09) (w 0xd2c063402d86a6 0xf7e00383de8697 0xcea058c0230161 0x455b45498046))) (q (q (w 0x3de01180f68a97 0x137a29fca8d0a7d 0x42a144df8046 0x16060d28cae8a87) (w 0x135a09dc6170275 0xd2435744d78002 0xb6e32c82da8b0b 0x1a022c4c2eb1995)) (q (w 0x1074016458d8cc6 0x10760008548805b 0x152a2a4c0011139 0x121429f454b8046) (w 0x137e00084de890b 0x1c2229fc08d0a85 0xca45a34543828e 0x164668887e08b1f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,129),(7,7261360160768925166130698052501575),(8,133605495619790),(10,62871485144761566481203340),(12,1117019163707097185),(14,1720455),(15,38689611206323248063561770),(16,86446239720617420114886687),(17,63),(18,62870636662092568835793031),(19,62871559003791606865297543),(22,8892249488366194991249),(23,136901748514995),(24,4543690600296139803908523778424863),(38,1094478076094898315),(44,576490990953775118),(47,72845344589573134576918664),(49,316946806196318514975489785870),(52,1035951624186085576),(54,75264672225056010184048814),(56,1823983689688825871),(64,28186771518),(65,132506251952285),(66,936862535503716487),(67,788217906391629969),(68,932332544577454225),(71,940910601039015841510602686524),(72,8929287110393857392779),(73,87420973473870),(75,4722780864068645797914),(77,1288063580436160538),(79,14020520895449146466411),(80,139103321710737),(85,100949253977952506867752974),(88,1089999768120098866),(90,102816619536531),(91,34087008198670),(96,103366643761299),(97,133055739748507),(98,1089987120515678387),(99,1288063580436160526),(100,87419295375449),(101,1117024664420090039),(106,846779544618770571),(107,74962256289190918019350625),(109,12987084341976047943712),(123,72540862415688911043289126),(126,12987084341976316444704),(127,123709286916303),(132,1841989291971141638),(133,990912328102273181),(137,41875550224933422075639307563304222734),(145,1974350),(146,198094285300995596590237564942),(147,12987503193784427610144),(148,10671595675),(152,56826413324833400558870668),(157,1035928528602734689),(158,24764219454),(161,8965694149300729634845),(164,66499000698567076326113426),(166,981886983952629915),(167,1695790),(172,10551816850933027127310),(173,133603213631566),(174,9187568539678109270162),(175,1288047087694594062),(176,1288063580369010702),(177,121508719665298),(178,9335142475223409205418),(187,1558296054712582170),(188,1558296054712647706),(189,1558296054712647754),(190,12987084341976316379168),(191,12987084341976316444752),(197,86871888822305),(198,86871888756769),(201,1008893188151312417),(204,4722888963653842223154),(205,1558295504352788506),(206,123155504037921),(218,222104838832168),(220,73148867591322213893497014),(226,13208413748962376736809),(229,10551893428620440625178),(232,1121499123834757255),(233,1504246261309063182),(234,100616522227758),(235,1121523862779265176),(236,76473192153242926384005267),(237,5111635216467800335646038409986182),(238,14765654112),(239,123709823377565),(241,113652604392412726822567977),(245,833262149740863630),(246,1121530463741853896),(247,623997044361407791257462661287),(249,12766200861180406939674),(252,4722848421910810181674),(253,133603213631635),(256,32340684347767820887670790),(259,4612208498113751007292),(260,1139534414675697817),(262,32038452888361113923944458),(270,1925198),(277,128452353101016640017219596),(278,139103321661585),(279,1121499123901980838),(280,4746598883509989897574609851596936),(283,43433863675935),(285,428),(287,1504246261309063238),(288,15101296673),(294,12987016787981637378080),(296,12765583798203610259485),(299,136351858401432),(300,138546586230899),(301,2312338313090069833496874815930374),(308,1504245711217672206),(313,9335174019114981630121),(315,9335174029561348718773),(317,9298167939323516395550),(318,14094057610),(327,8633923006042299809964),(328,34456525915544701768908806),(329,76472823218374094898806817),(330,1121529913046130869),(331,1121529913046163637),(332,1139531114798792861),(334,133605830877331),(338,123709756604576),(342,62871558931738411075223692),(346,67707963308071667656384545),(347,139102986346675),(348,13208904651218371756102),(349,1837530776011939919),(350,576494839311622158),(352,851248505401106459),(355,121510666289266),(356,4612122911575868964893),(361,1771099121151472033809),(363,1139547611231699154),(365,4612231017211466842174),(366,1842038771873669164),(367,4722803382616941117472),(370,299606879753503323454850826265),(371,2103172047373022330904),(372,4427475311459307946008),(374,12987016787981636993041),(377,1139534415481356442),(379,1035951623313670344),(380,120410617782426),(386,1414163272303001642),(387,1414163272303001626),(388,1414190210337841178),(389,1414162721943142426),(393,9335147007963584798933),(394,1288072927291637791),(398,1288061931168718877),(402,131955220553809),(403,14314948153214964662301),(412,6899915547366716153995),(413,7600842271573506768928),(414,1121530463070601422),(417,264946674421302480245042307086),(418,38689020838445948128845853),(419,10551947470165694996494),(421,1288059732145463310),(422,86446239720610822038487071),(423,299615645461932311582263738393),(431,1837511533753065478),(434,15503868111),(435,563016481593065532),(441,109412029908202684592807978),(448,136903292166328),(449,128103306305670),(452,842269349062525062),(455,123709018071185),(456,32039633624114613744893962),(457,67797402372312750923445173886997069834),(464,2596428235151315378489095767769102),(467,1121530463808798926),(468,416),(470,576494840922431538),(472,1630361895557636173),(476,1013430326440222859),(482,11142297321521979711530),(483,139104395993248),(484,4722911482202137542712),(491,28992077886),(492,27918336062),(493,28723642430),(494,28455206974),(495,73148682898672905106964619),(499,102261762416683),(500,14094131338),(504,576494840855281702),(506,4722884429266077171738),(508,10551803340134145040398),(521,7564079388915934544008),(522,123709286916241),(523,8634062628076712738963),(526,113261375897632),(528,1053963273782313099),(529,576510784042172447),(530,1925166),(531,1080987070167130256),(536,4206235996809310306322),(543,138548934877277),(546,1094498968963309715),(551,21270163250965454835942610632910028832),(555,1139513522008613021),(556,12483764403),(557,1080987069696835665),(558,1139544310682984601),(572,576494839311622170),(573,37782916796570231252451357),(574,4722803380417380991008),(575,4612194984016132833342),(576,38689869460746876463071270),(577,1013430326843277515),(578,73148720008355277063020683),(579,76170591763467142023053466),(590,37782879876059936313393181),(593,1837521980522823709),(595,123708950913169),(596,37783101309056311812931632),(598,29017651170518961222123548),(599,37480131907821365445066780),(606,8634112177563386011744),(610,4722888963654916128830),(611,1139534414541709485),(612,36574175471427282584936465),(614,4464634545523806371902),(615,198094285300995605387404460046),(616,4722929496601989447742),(618,945855989319712920),(619,1089999768119722022),(621,76473745650164372164190415),(622,4612208489316584243260),(623,73448995856122863337988127),(624,316941969902744236751417761818),(625,856689267197407851383156326406),(626,1121529913986040021),(627,38688541092472550863355921),(631,126458669998286),(632,576493741612089370),(633,37783101309046415067316241),(634,4464548965584470523936),(635,13208332681418425950255),(636,1103514964244193426),(639,1013430876665798801),(646,4612194984015730008106),(649,100615918420001),(658,4722848401019082522671),(660,4612208498113751253054),(661,8486322008206566809616),(662,4612194984014522073136),(663,4464621029225822404656),(664,9150638968851158327395),(670,63140926257734053179022696360545189960),(671,113809051181088),(672,316950431165883833704062992415),(673,986391134678147211),(676,8486430115495793778730),(677,136351656902706),(678,109415387251655096578826282),(683,16711065705),(689,38689205305889983759122461),(690,4722645732437975711782),(691,130305953980587),(692,4722830383871055749134),(702,576493741612023834),(704,123708950962321),(706,4722830383870988599310),(708,139104932520117),(710,4169401058206027333664),(711,114852675792886373519155245),(712,9297870661063897899023),(732,1892458),(744,833265998635532440),(745,940873120095320660024565923891),(750,7140022271288023457899419850735648),(752,4722884429816101527578),(774,1292583126337929242),(775,9335169527061367193780),(787,1139547611231748280),(794,1094477525197996179),(801,510087517066062512721049681951),(806,76473708738656327737770163),(808,3099395317538511470598),(818,213856219643910),(819,37783101309053563100954672),(820,213308745809960),(821,222652312666118),(822,224851335921670),(824,1859759),(825,1135043461982617789),(826,3514655),(827,3547451),(829,9335151511563211866284),(833,12987052816778924777545),(835,3383583),(839,1974374),(840,3547423),(843,220455571390504),(845,3187043),(847,3186987),(849,17531121683048928624328710),(850,3350827),(851,94909975052706117683920943),(852,132506252378321),(853,896344759624742151614636867626),(857,9298172442926768193692),(858,9298276025712023183453),(859,1094477526070542490),(860,86871888371745),(861,10551893428619433992209),(863,10551816859179431485457),(864,3547447),(865,66496823744058005491163275),(866,3383611),(867,3416379),(870,139104060407869),(872,136355885244595),(873,218258695880776),(875,1837521980254421017),(876,94905289007702009469853725),(878,224306009833544),(879,121510196502728),(880,37783101309046414865981457),(881,76473745650166570851860680),(882,72845418363038630533013646),(883,136905372737736),(886,3481935),(887,3514703),(890,1098999269653274772),(891,136901614207129),(894,3514715),(897,123709018448075),(899,15348200029416728420384),(901,139103322202320),(903,986403780672577675),(904,56825306493165181198278796),(908,4237642543515028428393852329292736487647207468),(909,1013397337668722827),(910,3449191),(911,139103321694353),(912,11437499272096421175334),(914,3416427),(921,37480832969660159670714408),(922,106390194929469433955590176),(924,13651153631026661179442),(926,38689574245281106435366974),(929,133605831188693),(930,3416435),(937,36573880323514957748928556),(939,8080516178031825715357),(940,1139544861244612796),(942,868398),(944,9298001285247925452954),(947,8633918497494601515146),(949,28110587807869520008265734),(951,12359895043470191624224),(955,932356183070220359),(963,123708548259985),(971,62871780292669494613074056),(973,9150404803109803728950),(974,1139544860908814445),(976,4722848400468722704410),(978,123155906756641),(981,9150666047626010296409),(982,119857237205085),(984,57128644878783260614418486),(994,79172421165135),(1015,8486430115490425069607),(1020,9150620988537844391975),(1030,9298140900131283918875),(1045,15975362285431414972430),(1072,16309248198),(1073,95667176218673),(1074,12322934001327489499206),(1075,1720391),(1078,1666430276136091730),(1079,9150621011627119288416),(1080,9150621011629736509529),(1084,113259361722383),(1089,8855364983771751915550),(1091,8855148803293056737310),(1092,3099395317540793450536),(1093,3481959),(1096,133605428519114),(1097,139103322112200),(1099,116562259992721),(1100,71334740879533037279838348),(1101,133605830647955),(1110,12322934001327489499150),(1112,11142315338119512449038),(1113,1094477525801844870),(1116,14020088512500382261301),(1117,91277847339953085911261201),(1118,1135044011537268948),(1121,128658296430691),(1122,88521223381088),(1123,121504357154906),(1125,1135044011537268957),(1127,1139513522008596634),(1128,123709890977992),(1129,86871619936289),(1130,3514721),(1132,3449143),(1135,120407060603014),(1136,9298240005718076661856),(1140,716158662817759366),(1143,139103322218696),(1144,120960977551519),(1145,1139531116141191322),(1146,3481903),(1147,1396217593471623206),(1149,16712106153),(1150,6715398548333900587023),(1151,986404327542448262),(1152,120407194820742),(1158,3547439),(1159,139103053766856),(1160,3416445),(1161,213310893555784),(1163,139104933011640),(1164,932332543839166598),(1165,102815008776326),(1166,12282118282),(1168,1499274),(1169,1139547611231699122),(1172,3416411),(1176,139104933011688),(1181,1094498968359362743),(1183,13208413754460270542886),(1184,8633787858466026315806),(1187,8265123215508995563547),(1190,1135030266030686301),(1193,120410080493651),(1194,3449203),(1195,6494024117452704669832),(1197,113810124980367),(1199,120410684883144),(1200,616564261504849560192713941030),(1202,133605831123122),(1204,10671440006),(1205,1302666),(1207,4612122917624525439038),(1210,91277847263391892178780174),(1211,8634067138824709456076),(1213,11437445230550160171055),(1214,10403004550),(1215,12987016787981905813536),(1217,111225640025575111036100625),(1219,1139531116342493384),(1220,120410080764051),(1223,3481963),(1224,32644945066126123295170586),(1227,9335169527061367455956),(1228,109411771653779054783848495),(1229,711654509138894875),(1230,1139531116342124698),(1234,132506252443855),(1240,85770296074299),(1242,7505387856700126030729720984199195),(1243,133605361270938),(1244,13577366650333239574576),(1245,116562125750471),(1246,13356005721448725102666),(1247,1288079525166710815),(1250,4219177001118470015299023543566472),(1252,309519165997517732022860587048),(1253,12765709902292852490266),(1254,13577312604388663763017),(1255,13577312604388730871887),(1257,61057026490673648194666635),(1258,8966176068551893532811),(1259,12987052816778052313120),(1270,126457931743432),(1274,15906644173),(1276,9187559539076058734792),(1277,13208413754460270772294),(1280,1139547611231781084),(1281,94904624852840169098043423),(1283,14020088512500852293692),(1285,9298276039463033012434),(1294,9335151511563212128460),(1297,76171182126839191989092411),(1299,990912328303599755),(1300,114852565058373787260248124),(1302,1013430326641533073),(1304,8634062628074497925258),(1305,128108541395150),(1307,133605764063437),(1308,916142128071627735384957280306),(1309,120960976576539),(1314,1666466560019808338),(1319,111225787599529900205940815),(1320,103916265373864),(1321,136905573933257),(1328,139103053611165),(1331,133055538430150),(1332,133056410894537),(1333,1089999217559765193),(1335,139104530219221),(1337,14161100934),(1338,1049465170840576134),(1339,61147003124512628533347499552801423432),(1340,9335146978823103701131),(1342,76473192009122789901680778),(1345,8929066404872709161106),(1348,914333540640178315),(1351,10268786822),(1352,1253514),(1353,13577366650333038387277),(1355,133055538405577),(1356,1666466566462398514),(1357,120960977158219),(1360,121510733349021),(1361,1135044011537342665),(1363,9187523510829667917998),(1364,1139539913106481325),(1367,1135044011537080521),(1368,17531343052985563827470346),(1370,134706416558269),(1377,139100905865373),(1379,842273747645841542),(1381,139104597278893),(1382,130306826453197),(1391,1139547611030405333),(1392,9335174029561080414408),(1393,932325396946477190),(1394,15089954596491553226758),(1395,1094495120203047116),(1396,133055538389193),(1397,9334894762398953218202),(1399,8929066404873044705419),(1402,1139534415615615175),(1403,111225898316026437949849648),(1405,121510733373638),(1406,14094557385),(1407,76171514204273412019036360),(1413,616567590109691214169331998873),(1414,1058448728716075162),(1416,1058448728715903115),(1417,1842004685268148230),(1419,123709890822301),(1420,102816485294234),(1421,1139531114798727325),(1425,321263112565330333312722423503567937839244),(1426,13355929156954645700650),(1429,15101198369),(1430,136904768422005),(1431,1103514961828012178),(1432,9799065738),(1434,1094501717742616780),(1435,15975159617400802197518),(1438,1135011021960126620),(1445,133605831172274),(1446,133605831172277),(1447,8966135553747634798738),(1448,1080994218401956011),(1449,1612398074918617126),(1450,986376289995858059),(1453,936862535235256395),(1458,1974499),(1460,1139531115805253786),(1462,8486511180284925698087),(1463,11585118260682304167978),(1464,1013431426086076573),(1466,9335174031210079281335),(1468,927828394320977935),(1469,13577731441903123890273),(1474,123155906691105),(1475,134156727894235),(1477,113260301246479),(1484,1099002566443196530),(1485,96217938935951),(1486,1892430),(1487,1892398),(1493,9150566928848098377817),(1496,8265123232005697019962),(1498,12322906976431257542726),(1499,12550660251),(1500,1135028616763613340),(1501,8634062630277010899082),(1504,1925232),(1506,14094573769),(1508,16175153379),(1510,1139547611231781052),(1513,96217066512527),(1514,6494042137350181625991),(1517,990912328102027403),(1518,1058466873409249419),(1519,1053939631262097546),(1522,13577348635934797389872),(1523,9187564045973885362352),(1524,1139547610761617589),(1526,132506252443860),(1527,1053957225595887754),(1530,12765628834750780792858),(1531,132505379938449),(1533,1094498419342008529),(1534,73148498570860252624437448),(1535,13355929156955920621615),(1538,27717009467),(1539,27717009470),(1542,131951059410991),(1544,123709756276893),(1546,79172421296209),(1547,13208386729564038815782),(1548,136351656902713),(1549,13356577678601401155626),(1550,85768416796697),(1552,69291121041790809157195973726378098714),(1553,13355924648408021327914),(1555,9335169527061702738093),(1557,842273747646120104),(1560,9298249016208954138736),(1562,65893947393870761792094364),(1565,13872496542763753201720),(1566,16309248135),(1567,1058466323049701515),(1570,1094478076094898346),(1571,1094477526137757831),(1572,1269903),(1573,111225787599529898527817745),(1579,8855148803289835233310),(1580,120410617364555),(1582,9187577560622601748679),(1584,1396179110363332663),(1586,38688983890914605919617038),(1590,846779546028318867),(1591,981870484633411611),(1594,14020088509750865256508),(1595,8265123242997524987979),(1597,126034464712438064106168349),(1601,133605361328329),(1603,37783101309053563839307835),(1605,1819518574713471015),(1610,109412398870107956040917039),(1613,123709018071193),(1615,76171182140358783877128334),(1616,1824026575072108616),(1617,1837537373954220104),(1618,222109000056931),(1619,1914089222441812010),(1620,87421711687819),(1623,123708950970513),(1624,123705796829329),(1627,4722803382616404246560),(1628,279806791001833873330267201553),(1629,1139547611231649980),(1631,136905506594969),(1634,1089998668676251814),(1635,716158662213771398),(1638,103916131229862),(1640,86441553765684210439553055),(1641,123709823328401),(1642,8855473062466562695215),(1643,9298140851200600817696),(1648,5756032695184325312527),(1654,1974318),(1657,76472675437228434505547921),(1660,66196547657538609962229900),(1663,62870046285209169762017416),(1669,9298212975316300472413),(1675,108203104088588605979025455),(1676,73148720008353628869181578),(1678,7600896314764337471503),(1683,6862837345655286128655),(1686,9298240005716868702286),(1689,66800715464475091397607563),(1692,896306371543924372040243961903),(1699,132498332278827),(1700,109412398870107956041179215),(1709,123155906789409),(1711,136351656960057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564240 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9223dc56f08f5 0x11642f343a58776 0x11663018c5c8777 0x5c22cac6750475) (w 0x1060a8814d0082 0x1f5441884231005 0x10f414f85e8829b 0x16661c28898853f)) (q (w 0xa420a8c04702a1 0xb3416582918552 0x168624d85288553 0x16ce0c4816d1ab5) (w 0x20743cf834f1031 0xd3e409880f102a 0x1f6c3be82e10991 0x1f5c3e587df0f32))) (q (q (w 0x163442d44c98faa 0x28022e2c82d108a 0x5aa11eccbb047a 0x2bd423040418082) (w 0x11bc17182e482d7 0x272463a42e388ce 0x1482172c46308d2 0x1942db83eb06b2)) (q (w 0xfb42c283c50392 0x1fb460c897a88cf 0x123a237c02301de 0x10e400e83a312fa) (w 0xfcc65145219122 0x6f206dc0fd01b6 0x12b207ec26d04de 0x334098426f876e)))) (q (q (q (w 0x4c648883a8819b 0x206440a8af71039 0x8e432544ad8002 0x29ac47745b7846a) (w 0x8d411c8bcd0986 0x1f3a2e3c5b7096a 0xf643da880f18f6 0x419d45cb8002)) (q (w 0x172c40b433b8b4e 0x204426584950676 0x3bc0eb433b896a 0x624011833b1936) (w 0x23bc1bc83610a02 0x6dc5e685c714ce 0x12d426182350472 0xe340e9433b8b6e))) (q (q (w 0x43c4cd87b286c3 0x23ba2dbcc6f1002 0x180447d45c78a8a 0x15f6102857c8b97) (w 0xd441a986111439 0xf744c7855a8bab 0x44088817071a 0x17e601783168bef)) (q (w 0x17f619a864b0466 0xf8c1b485ab0839 0x62400e84610302 0x1b442ea84fb09fa) (w 0x2aa456581bb0bfa 0x8cc18d83170b16 0x5aa0c0c3350c96 0xcd406084c30882))))) (q (q (q (q (w 0xf8e0c084b50466 0x191c05a84f902d5 0x60425a833507c6 0x84c2428d18816b) (w 0x12d419a84c70b0e 0x83c2fc416b8302 0xcd40dd860f0b5e 0x97a109c0b502d6)) (q (w 0x52c2d782d5030a 0x52e18d83170182 0xc5c2d782d504bd 0x8cc0a5831b008e) (w 0x5ac05a82130472 0xcd40c084cb096a 0x12d453488ee808f 0x2f9a023c181008e))) (q (q (w 0xcec26188ef0d52 0x6040238c270b16 0x37c12b4047866a 0x8cc0048bcd188e) (w 0x11c622804d03f6 0x3c28e4047866a 0x1e0c6068c4a801f 0x26dc00840b59032)) (q (w 0x5ae2e78aa28297 0x6061d783b50ab5 0x6160f381e10a3d 0x32ec48b85cb14a1) (w 0x1e7c60e881283cf 0x84e10283c483f7 0x2342119c8b31619 0x8f40f342578f0e)))) (q (q (q (w 0xec1ae865083cf 0xdb4217842b1846 0x141c5fa82690302 0x1bb41c683610e7a) (w 0xf6c37e83dd131e 0x103c2068c0c8077 0xb5629a8d16847b 0xcee40c8c0d1371)) (q (w 0x8c209ec13d0b81 0x1ac3ed423197be 0x8c1eb436d8f1e 0xbb440c43af8002) (w 0xa92176c8130f06 0x1c465242a58f0e 0xed610288b1078a 0x1a6c03885850a15))) (q (q (w 0x98c1328669036a 0x1c61028c95076a 0xed61fd806f06c1 0x24021f1cbc513d9) (w 0x10e417c842b81da 0xeee1dd862a885f 0x11661ab845908c1 0x32da043c1a5010d)) (q (w 0x32c2242c65d0936 0x130408544c38356 0x125c1f986dc898f 0x1cd436b82df08fa) (w 0x11e21f9c3db11aa 0x1dbc0e9450b8236 0x124c2478387092a 0x1c14093848a8b0f)))))) (q (q (q (q (q (w 0x5640928687070e 0x192a093c587020e 0x423c45878ace 0x17061fb82c88b17) (w 0x19d41edc00107b5 0x83c02381648bab 0x17f600083dc8bf3 0x1ed22ffcbb50dda)) (q (w 0x30344584117822e 0xe1c4da460590f2 0x124404f831a8c13 0x26f42ae838703fa) (w 0x10b42ed409f8ade 0x1cc433286d3050e 0x16d42bf87330e5e 0xe4006822703ca))) (q (q (w 0x305c129856506e2 0xf7444583d7121a 0x7e41d983d90e8a 0x8c26640398a0e) (w 0x94e2f6820683cb 0x13ec5f6843507c5 0x171c4984287934a 0x4603437183ce)) (q (w 0x10b62838d488767 0x244a266cbfb0021 0x2baa24bc4970932 0x8142a0412d825a) (w 0xa0414480708933 0x1264486898f0516 0x206a038c3d707ba 0x28ec0cc42819696)))) (q (q (q (w 0x349a1eec28b07ea 0x338423c82bd021a 0x12d424742bd857a 0x12662f4881a88f3) (w 0x206a2bfcc831035 0x18d440d45c78bca 0x205c12988188bcb 0x144c3f645e9903e)) (q (w 0xcac3e7810d0bc2 0x62c0c6822d103e 0xcae00087b51ab6 0x32bc152801119a5) (w 0x624195881b0023 0xa966ad818b031a 0x13c404b87630ba5 0x78a195c001180e))) (q (q (w 0x62400841e387da 0x466ad818b031a 0x1ff2152c2a50ff9 0x409e44f19446) (w 0xae615c8818827b 0xfc203ec07d13a5 0xd241fa828b0496 0x1bc3f743498002)) (q (w 0x10e440d406f8a56 0x10e62f1881a87e3 0x206a289c5e71035 0x173c308450f8a1e) (w 0x178e2e786128ba7 0xa8a28ac5cf0a29 0x173c22042a38b9e 0x179e300881a8883))))) (q (q (q (q (w 0x186a300c6071035 0x430e46078002 0x10d621a881a8c17 0x206a21bc4371035) (w 0x177c40d443d887a 0x16fe00085be8bbf 0x18ea2ddc0010b75 0x42de460f8002)) (q (w 0x184600086368b7b 0x5fa0bec00102f9 0x431c417f8002 0xa6e14d881a8c27) (w 0x206a301c6031035 0x173c45e461b936e 0xb7e00082de8c3b 0x206a30fc93b1035))) (q (q (w 0x275440d46219416 0xeb600083ac8c47 0x206a189c3131035 0x173c4cb4625946e) (w 0x18d62e78a668c5f 0xf2231bca6f1035 0x117440d43c98002 0xf5e00083d688bb)) (q (w 0xf62040c0010101 0x439e43d98002 0x18ee3a1881a8c73 0x29a231ec9651035) (w 0x429e463f8b9e 0x1906430881a8a7b 0x2a5a323c5cf155d 0x173c57446538b9e)))) (q (q (q (w 0x195e0008c048cab 0x206a32ccb4f1035 0x2dd440d465b969a 0x11f6000847c8cbb) (w 0x2bba14bc2971035 0x173c465465f8b9e 0x198e2e78ab48cc3 0xd12061c5cf0185)) (q (w 0x424043458002 0x131600084c48903 0x206a334c9231035 0x2e1c40d466f987a) (w 0x19f60008cb68cf3 0x30c2270c00109c1 0x311440d467f8b9e 0x1a165e6881a8d03))) (q (q (w 0x206a268c00109a1 0x463246278c4e 0x149600085248d13 0x206a345c9171035) (w 0x173c0f74295852a 0x1506000854083df 0x139a2b1c0010ac5 0x42b244e78002)) (q (w 0x15a600085688acb 0x206a2eec0010bb9 0x42f044df89be 0x113e000844e8bc3) (w 0x135a321c0010c85 0xa7440d44d78b9e 0x1396272881a853b 0x206a06bc00101ad))))))) (q (q (q (q (q (q (w 0x2b9c40d4445888a 0x108e00084228d1b 0x206a349ca791035 0x226c40d46959616) (w 0x161600085848d33 0x3da026c04d1035 0x2cd440d40f78002 0x25e00080968d37)) (q (w 0x50e40d80010285 0xe8234ec5cf15fd 0x173c66243a18002 0x1ab635b881a8d43) (w 0x206a357c5cf17f9 0x173c59742d785ae 0xfd600083f48d63 0x7e2031c00100c5))) (q (q (w 0x400f41f98002 0xf7e2e783de803f 0x1620dcc5cf0371 0x56c40d40598002) (w 0x5762e7815c82b7 0x44a058c5cf0161 0x173c04841138002 0x1ade2e78a828123)) (q (w 0x13e20ccc0010331 0x42c744f98b9e 0x5962e781648b1f 0x119a290c5211035) (w 0x52c40d44678002 0x1af600087a08297 0x36a2e5c5cb1035 0x40a640db8002)))) (q (q (q (w 0xa7e14f881a829b 0xea2bec0010af9 0x116440d403b8002 0xfce00083f288b3) (w 0x206a1ddc3bb1035 0x8cc40d41e783ce 0x3162e780c48467 0x49a217c42f1035)) (q (w 0x428541278002 0x173e2e785f88a17 0x206a01cc0010071 0xdc440d4287850e) (w 0x1336266881a86e3 0xf72038c00100e1 0x415e43dd8002 0x46008881a8003))) (q (q (w 0x334a15eccbf1035 0x280c40b425784ae 0x17e640887cf0ffa 0x1b2616688d90101) (w 0x153640a854d1021 0xf62365c7ad17e9 0x18b42a546d39252 0xb343f646d583ea)) (q (w 0x97c0df808111b2 0xccc0de81eb0daa 0x374045802303b6 0xc6c18f827f1632) (w 0x2edc4b580ef042a 0x1a2c2a541bf81da 0x197c06e81bd03d6 0x22c18f827f1632))))) (q (q (q (q (w 0xc6c0df833501de 0x22e5db896b042a 0x329a0dfc4950d99 0x209c0edc5fd0a0e) (w 0x27b20f5c023104a 0x24341eb46af8d5e 0x203c24e87b48d9b 0x14d460b449d902e)) (q (w 0x201468b87ea8dab 0xa2c05846d7900e 0x3b466346db8fda 0x205c68b87ec8dd7) (w 0xa2c35e46f1902a 0x1bae07386ea8d7b 0x1bf446a868309c5 0x9bc30844e387b6))) (q (q (w 0xcfa137c5ed140e 0x4a40c3433f846a 0x68460846838342 0x1be65b884fc8de7) (w 0x1be237dc4b7058d 0x70c1d046ff8352 0x7ea0e1c2650a72 0x194c35741fb81ba)) (q (w 0x1abe03585688743 0xa2c380c0230759 0x45e08b88108e13 0x2052386c70502f9) (w 0xd2402c47138392 0x5600a84608e2b 0x63e3dc818f1061 0xaac1968225049d)))) (q (q (q (w 0x322c2eb42258602 0xc1429281ff0a12 0x19ac38b86cf044a 0x5d408c81c9038e) (w 0x1c541d682cd023a 0x19dc360890d0516 0x466040895507ae 0x16fc0e985590b71)) (q (w 0x243439b86ef049e 0x8c1eb83b307b6 0xfec3f385b1181a 0x5c004807b0f06) (w 0x24e03280931736 0x1fb404985691029 0x2403d8c0d01de 0x16c45cd87e7002e))) (q (q (w 0x11e4149409380ca 0x196405e828082eb 0x896011809a83ff 0x207a149c5e91039) (w 0x22c3f3432d9362 0xeb62b781da8117 0x256a284c2670d5d 0x2b8c5c24659817e)) (q (w 0x1fc44b83ea8cd7 0x7b406b88128d5f 0x103c44b840b08a6 0x3c42cf83eb0b52) (w 0x1b3e07880bf15c6 0x2da38bc023016d 0x1e0c0c8872380d6 0x16b43f387278f3e)))))) (q (q (q (q (q (w 0x38c3e780230d9e 0x1c9e01187268d9f 0x1f9a394c1210c19 0x26fa393c5ad0e4e) (w 0x38c39347298e52 0x3c453947278f9e 0x204439487fc8e5f 0x1e92398c31f0852)) (q (w 0x1cc439ac1890a02 0x13c1cf838707c2 0x1cee00c88128e63 0xb4407187310f9d) (w 0x1cbc02886cf0e5e 0x640ee42d18d9e 0x3c431a815d08a2 0x18b42ef806c8033))) (q (q (w 0x16dc2c5406d8c52 0xd5c036873b0986 0x3c400c815b086a 0xf8439a83cf0046) (w 0xe5c1cf85ad0b52 0x1b3c07187cf017e 0x3c400482d10e4e 0x13c0b44019817e)) (q (w 0x41c248404f808a 0x1b0a036c0230b16 0x117c00c41dd834e 0xfb411e84ac8033) (w 0x8c1d98737081a 0x1e2c68b878c85a3 0x6ec15143e18efe 0x1b0e35b87670436)))) (q (q (q (w 0x1afe3ec86bf0f19 0x1ac1b6852d0f29 0x17562ea86cf818e 0x2da196c32d0ff9) (w 0x99c169472786da 0x1fd43c688490392 0x2db401842d390a6 0x2fc59840319086)) (q (w 0x1b424a867c8e5f 0xc601187e70062 0x724398c53312c1 0x315c3eb813d0a0e) (w 0xc43e584c90fb6 0x2407081930d7e 0x16b41f688970fce 0xf6c33a872f07d6))) (q (q (w 0x2fc21480230b52 0x167c2d283f10032 0x1f7a018c45f0866 0x4f428381c90e62) (w 0x221c62b87d71306 0x1f643be87d50fb6 0x2cb43c9413d8f96 0x141c36a8533098a)) (q (w 0x1c74284878d07c2 0x31a1f0c1c90102 0x1e3c421836d032a 0x72447b83e086db) (w 0x1c8a1f0c3d70d82 0x6563c5883f032a 0x1fb2264c8fd016d 0x4f41b6819507c2))))) (q (q (q (q (w 0xecc1ed87370cea 0x1abc2d687e70b52 0x10a4011859f0062 0xfc4219845f0032) (w 0x64c26440318b4a 0x6541b680e107c2 0x2fc21487e70012 0x8c2d683db0cea)) (q (w 0x1694018839f0b52 0x4f62cf83f10032 0x1e9c31482e10ff1 0x176416c81c90bd6) (w 0x1b5c1458c61059a 0x4c07083850a66 0x16b436187e70012 0x1fb4360871d12aa))) (q (q (w 0x4f444b83d70102 0x117c05f84290046 0x10cc1ca83570912 0x1694018839f0b52) (w 0x1f3209ec3f10032 0x158414581fd0d6e 0x25044aa87250bb6 0x1f643eb808107b2)) (q (w 0x12242d4813d0f96 0x8c1f88031070e 0x169400c80bf0852 0x1fc439487ea8063) (w 0x6240278d5a827b 0xd340ee802085c3 0xfac2cf84268043 0x5a40ee804f007e)))) (q (q (q (w 0x5e41a48bb0807f 0xfc2db818f02c2 0x8c01081890fda 0x25c29a86b4807f) (w 0x1b5c4048a1d03da 0xd2440088051006 0x41c0b0859f0fda 0x19d437e871d007e)) (q (w 0x16b43f383db0102 0x10a4011800301e6 0x2fc27c86550f9e 0x18d4228845506aa) (w 0x16942d4803108be 0x3843d2403f8032 0xfc0c7c00902f3 0x12145d54349817e))) (q (q (w 0x28740f6880d08fa 0x167c1f6858b029a 0x8c00b80e107d6 0xfc1d583490012) (w 0x2fc27c86550f9e 0x117c31a845106aa 0xfe2d285a90062 0x16b42c581070d85)) (q (w 0x643e780bf0046 0x2fc0c785a5007e 0x41c02886b6829b 0x25320c7c0230b16) (w 0x167c1f6817d143a 0x1c144a3818f07d6 0x2dc032858b0766 0x7743c1418f8046)))))))) (q (q (q (q (q (q (q (w 0x2dc083806b031e 0x3cc3f382b50b16 0xfc0a680030b5a 0x13e41aa845508a2) (w 0x6405f80230c6a 0x1f3c2d2803108be 0x1d429582a8807f 0x16b43f388fd00d6)) (q (w 0x53617d80330046 0x162c05b86c10b52 0x7740c7c02307ae 0xc07987cf026a) (w 0xaa601f80bf0032 0x162c05b86c10299 0x2cf20a6c02307ae 0x29c54485df143a))) (q (q (w 0x1141ab8c350056 0x1fc357839700a2 0xaa41a4c18f112e 0x167c3e785a50062) (w 0x3cc22f803f086a 0xaa605f80190006 0xd2621a859f0691 0xb4e60685d505a5)) (q (w 0xb4c4098c151031 0x5b2169c7e7066e 0x16a42d682d301aa 0x35609a859f0046) (w 0xd2406a88970f2d 0x117c15480f901f6 0x10d43e780310b4a 0x6400180f3007e)))) (q (q (q (w 0xab436f40d5817e 0x1fc3578055034e 0x10d40c781a7912e 0xe5c357818e8553) (w 0xc406a82a909a6 0x117c01f84350f9e 0x2fc00c800301e6 0x19d41a6814e81ab)) (q (w 0x16dc0d3818f87b6 0x69e21a80230b16 0xd3407c80fb0f2d 0x16dc2d687e70042) (w 0xf6c2c58675020e 0x8c0c740218046 0x8421a889701f3 0x1f3c01880d5034e))) (q (q (w 0xc079845f007e 0x2e12010c0bf0032 0x8401f8435112e 0x114156835681ab) (w 0x11603f86af072e 0xfc21a80d5170a 0x2fc00180f308be 0x8600c80210312)) (q (w 0x64a022c8970089 0x3e206ac00901c2 0x1f3c01080d50062 0x96c16540f9817e) (w 0x1ac0e48779059a 0x2dc360803511fa 0x1f9c0ca83d70b16 0x2400580e10b5a))))) (q (q (q (q (w 0x8c06a80f905f6 0x16a43e78019017e 0xc6a06ac03f0042 0x1fcc09e817b0f62) (w 0xc0c14840f98fe2 0x7241e282cd0596 0x1b04083803501f2 0x162c05b86fd121a)) (q (w 0x2c21483db07ae 0x177c0f6854a81f3 0x26a09ec31f04fe 0x201409e81070c1a) (w 0x98407c88330e52 0x1f9c1a883c1014e 0x16b411883870756 0x5c070859f010a))) (q (q (w 0x6421480230026 0x16a43e785a50062 0x10d406a88970042 0x8405f8009007e) (w 0x104c0098008810b 0x117c05f83eb0756 0x225c2d280210062 0x62401f843501aa)) (q (w 0x5c3354013810a 0x4e04280bf0026 0x10cc07f848307d5 0xfac38183aa8043) (w 0x33541f088fc8063 0x1afc36780b70e4e 0xfe3f383db0cea 0x1f6c62b852f0fbd)))) (q (q (q (w 0x13f40c4803f0fae 0x11442d481ed143a 0x1034202843508a6 0xfb4204840f01fe) (w 0x1f9c21480210062 0x129c04a40318046 0x16b4018801701e6 0x4c22f8019017e)) (q (w 0x16a416840318b4a 0x534000403f8fce 0x601184410f9e 0x1144000853f0041) (w 0x13ec0c481ad0352 0x117c01f85a90a02 0xc400180f30fce 0x600980bf0032))) (q (q (w 0x8438580650225 0x16942cf80130046 0xd04147403f88be 0x15442c581b70b6e) (w 0xaf434585df0f9e 0x14cc01f84410d2a 0x114460686290c5a 0x6240d681a90202)) (q (w 0x140427d85a50b3e 0x3cc01187e70b52 0x2fc00c80310006 0x13f201fc0010026) (w 0x10d4228815d0202 0x401f80ff0866 0xc400180f30026 0x62d680bf0032)))))) (q (q (q (q (q (w 0x7b41d987370959 0x10241f680230b52 0x3fc11e8453081a 0x2052009c5ad0fce) (w 0x16a41eb86c108de 0x1a2a00cc0230fce 0x6433485cb0ba2 0x144422083bd09b2)) (q (w 0x16b422883eb0042 0x13ec0d081830b52 0x2fc06e845f0a02 0x3bc2d280130002) (w 0x11ec40f40138002 0x204c40b88190ffa 0x3bc00040198f6a 0xc600988128043))) (q (q (w 0x401fc0ed14e5 0x2fc0ae868a810b 0xb6460c896f103e 0x1c4c21482cb1022) (w 0x53c04088d90fda 0xe7c2d480210046 0xc60188387010a 0xc204ac52d102d)) (q (w 0x84a018c00101ba 0x20fc401884304ce 0x24343f988410f12 0x157204dc3d70cfa) (w 0x210c04f85230072 0x210425e883f16da 0x19f438e87630e4a 0x2041d983d903fa)))) (q (q (q (w 0xfc41f586b707da 0x125400980bf08be 0x1f9c2cf85a50922 0xc42d480230b5a) (w 0xfb404d40b78042 0x8c22f83eb0d5e 0x114424a80310026 0x1f9c04280b70042)) (q (w 0x16942d685a90b3e 0x432c80310922 0xa82010c00111fe 0x3b40104085856e) (w 0x25441b40218002 0x224606881f0936 0x8c33e894d0256 0x1eb2044c7e71026))) (q (q (w 0x1cdc25688631952 0x8c1f6867d0766 0x25406e87aa812b 0x19f423e849503ce) (w 0xfb404480231026 0x2342cf85a507d6 0xc422f85ad0b52 0xfc00080130042)) (q (w 0x2244b5403f8002 0x287400085ad0026 0xd5427c859f0b4a 0x8401f844108a2) (w 0x24641f54021817e 0xc422f802107da 0x8600080bf01da 0xc422f865907d5))))) (q (q (q (q (w 0x4c0fd40318002 0x3b447480010042 0x62401883e5030e 0x605f80010042) (w 0x1104163401395fa 0x16c699816c8043 0xf5c0378b368063 0xc8c193403f8aca)) (q (w 0x45408885250cca 0x7040e386bd0516 0x1be24a81e680b7 0x6e175801b045d) (w 0x1b8a044c00106c9 0x7440de408d8972 0x47c0ac401b8036 0x137c24c409580e6))) (q (q (w 0x8c46181f88137 0x105427d40b78aa6 0x7cc214809a817f 0x1f3c2a481210da6) (w 0x144423883cf0046 0xe3410280b70aa6 0x3560758cc68137 0x45c1a281bf0af9)) (q (w 0x25d2075c4710f6a 0x3ce43c82690a36 0x24342b680eb01aa 0xf5c0fc801f0dde) (w 0x20541e780230476 0x26c2a98511053a 0x3e61c68205016e 0x35207fc2c703cd)))) (q (q (q (w 0x1bbc48680f301ca 0x127411d83d703f2 0xf3c01180f9103e 0xe3410288150aa6) (w 0x1bac24e40d58136 0xf3c43c809b0aa6 0x3543f682050b0a 0x1bac04d40e5902a)) (q (w 0x1fb42c283cf10f2 0x3ac102881501aa 0x7c2b680e5103e 0x26e102838d0046) (w 0x127440f838d01d5 0x3561e78553040a 0x1f3c27f859d0c09 0x55c2898cd10c02))) (q (q (w 0x9fc4098429092a 0xc2c12881f302ee 0x243434886770dfa 0x26644c8872d0e56) (w 0x26c1c680d50ada 0x207c23881170f6a 0xf3c2a98205093a 0x39609a892081ab)) (q (w 0x123a075c26d17a9 0x1f3a079c43309de 0x3e63cf87830322 0x207c40b85ed0b41) (w 0x181a088c81d1022 0x44e29d851d06de 0x18ba095c51103fd 0xcd418d413d8ace))))))) (q (q (q (q (q (q (w 0x9fc2f585c6829b 0x125c1b785fe82af 0x25ba0acc02309d6 0x1b34458417b8046) (w 0x60e01187e710a6 0xeca0c7c50710a5 0x8c16f41918046 0x656011858a8327)) (q (w 0x31a0d3c023049d 0x8c0b040c78046 0x6a601182ca82c3 0xb320d6c0230589) (w 0x8c1e441b78046 0x2060118080837f 0x18e20e0c0230bf9 0x8c23e41c78046))) (q (q (w 0x8c6011847e83a3 0x131211ec0230901 0x8c33e424f8046 0x96e01184e084a3) (w 0x1342136c023099d 0x8c279428f8046 0xaa60118688853b 0x14b2156c02309e9)) (q (w 0x8c27342b78046 0xb2e0118564858b 0x32e2166c02309b9 0x8c22742d18046) (w 0xb7e011852885a7 0x14ba175c0230b19 0x8c66b43038046 0x25e01180968617)))) (q (q (q (w 0xb6a191c0230d75 0x8c10342db8046 0x7e601181f8840f 0xb2200fc023003d) (w 0x8c09242c98046 0x6660118198824b 0x17da193c0230b89 0x8c01d43458046)) (q (w 0xd2601183f28077 0x142a093c023024d 0x8c2e0434d8046 0xcae011832a86cb) (w 0x12a2038c02300e1 0x8c01c436d8046 0xe1601183dc8073 0x17a21cac0230bfd))) (q (q (w 0x8c12943978046 0xfe011803e84a7 0xeb20e1c0230385 0x8c24243ab8046) (w 0x72e01181ca875b 0x76a1d9c02309c5 0x8c36441db8046 0xa4e0118292877b)) (q (w 0x25208cc0230231 0x8c08840958046 0x39607286ac8047 0x190a088c40d09b5) (w 0x424943c182e6 0xf261cf8141078b 0x186a1ebc59507f1 0xd4434643d9873e))))) (q (q (q (q (w 0x184c40f43db86a6 0x1ff418386c50ec6 0x10e424c85eb04fe 0x125408385a50a22) (w 0xcb41e480070292 0xfc41cf83db130e 0xf6409b83cf02b6 0x16a440a41498b52)) (q (w 0x1ff41eb87b4860f 0x8141d583068793 0x20643fe881f102e 0x167c0a485ad0fce) (w 0xe7c1e243078b4a 0xe7c000870e878b 0x2bf44874307860e 0x424540c38186))) (q (q (w 0xc1c0a4839f0186 0x17843f640c3878a 0x1a1c38641498ffa 0x1ebc16487e0860f) (w 0x1694095439f8faa 0xf5e06183c5028e 0x19b429b835f0479 0x202440286d70392)) (q (w 0x41c0ca435f8d7a 0x1f3435e81fe87b3 0xf6e28887cb0fb2 0x7241af828d036d) (w 0x164402880700ea 0x1c741d786c10e2a 0xf6c3f683d70102 0xcc1e785a50b3e)))) (q (q (q (w 0x41c2d687e70186 0x16a41e28141028e 0x5061f8848e8187 0x1a8a1afc29f03fd) (w 0xe34611855b0446 0x1cdc28c85bc878b 0x1f9a1ebc1910596 0x33c38841cb8396)) (q (w 0xc2430743db81fa 0xf9c40b43dd8652 0xf9617a810487c3 0x2a401280550011) (w 0x2f4c35c88d30312 0x2e145fb84e9170a 0xfdc093402589d2 0xf9e01c81da824f))) (q (q (w 0xc1e24d8307068d 0xeba1a3c47710d9 0xd7413443eb8d82 0x4843fe426980ee) (w 0x199424b43f39022 0x8fc0e9800d06de 0x74e04a811b08ea 0x207211fc49b05b5)) (q (w 0x9c401243f986ce 0x10160e481a8804b 0xef2204cb6d0351 0x194c37d440d96da) (w 0x347402c4413962e 0x20ac1d744278e2a 0x1ed221cc8411006 0x3e2227c783032e)))))) (q (q (q (q (q (w 0x1e94228c18b0986 0x384076845088ab 0x94a0bcc0ed02f2 0x4dc40b816d0642) (w 0x356c0c4805517ba 0x4cc246445f970a 0x2f6c004446f8876 0x11be6ad817908de)) (q (w 0x22c423bc5b91029 0x1f9c03282610ad2 0x2fdc01280a5015a 0x5e400480550312) (w 0x2e143d2802b1ab6 0x15a41b68476804b 0x150412281b688ef 0x2e2c23b42458f9e))) (q (q (w 0xebc360880f048a 0xc1419083da848b 0x1f9c03e81fd12ae 0x19dc0128819048a) (w 0xa2c40983af121a 0x2402a87fd0312 0x1e940158d5b02f2 0x38c3f64025970a)) (q (w 0x2a8425d8025048b 0x11bc061814b0f4a 0x356c0bc8009026e 0x207a012c7a501b2) (w 0x356c21d813302ea 0x4dc5b4881e8267 0x5e401281330012 0x1a842d740259ab6)))) (q (q (q (w 0xdfc1bc80fd03d2 0xac05280a317ee 0x3446798357037a 0x12c1cc8141019e) (w 0xb8406181370746 0x207c00484c100aa 0x1e940bc81890266 0x4ce0128b851ab6)) (q (w 0x7740b680cf067d 0xde457d813780aa 0xd5c01580a50146 0x154025839919f2) (w 0x2e146ad87a50312 0x1e940bc8a8f0c62 0x356c012813311be 0x5e4004402582f2))) (q (q (w 0x9425b82408267 0x62c12b818c8297 0x1e0a012c0250296 0x3743cf819716aa) (w 0x39c0bc87b50012 0x4ca0a5c6f30312 0x5d6012813381ce 0x3740c48b550339)) (q (w 0x96012814b02ea 0x7ea0a5c32d0bc1 0x3740ce41758dd6 0x104c27e417582ea) (w 0x113c3cf41978df2 0x6240cb80dd033b 0x7a60ba80251656 0x52421a85a313d9))))) (q (q (q (q (w 0x9427887fd022e 0xcb420a841b083e 0x4cc05080ef1952 0x2cac207817503d2) (w 0x62a099c17503d2 0x130c152418b8986 0x6240cb41e98266 0x4cc0f4818d004a)) (q (w 0x7ee1ca881683d3 0x1f9a120c43508c1 0x168c0fd425784be 0x8340f081b683f7) (w 0xebc1ca82ab0d82 0x109c1fa87090442 0x38c3f681490516 0x4cc3e7802507e6))) (q (q (w 0xde40fd8368841b 0x203c40883ed06b2 0x7ca0fdc179004a 0x16437e8b8b084a) (w 0x1f3c01283f30476 0x7a43d280e30fda 0x7ec23084290266 0x8c4549839083d3)) (q (w 0xba20fdc53508d2 0x1c040db82a703c2 0x180c289827f0542 0x5fc1ee81fb103a) (w 0x244439b86c11396 0xebc37e88d50d8e 0x1fb411d83a90322 0x2a44071849b0066)))) (q (q (q (w 0x117421a80d9103e 0x1ff46ad83cf07da 0x225c22180f51022 0x941f98813102a) (w 0x1e9404488190f9e 0x7a40998b850822 0xc8434e804082ff 0x36440f849b0656)) (q (w 0x20443fe818915be 0x204c6ad87a501a2 0x4cc3e7802507e6 0x204c2d2802283c3) (w 0x298406c80408047 0x35c0a483210046 0xfcc40c817f03c2 0x5e40c487cf1026))) (q (q (w 0x3442058411004a 0x2e140448d5b112e 0x8e09981e90f4a 0x103c07c86ff0319) (w 0x8e09981e90046 0x6342818013162d 0xa9207cc189170a 0x6242818013162e)) (q (w 0x19aa009c1330046 0x9120bfc17901b2 0x2a440b82610426 0x36400480550b4a) (w 0x24342d687e702fe 0x3e40bc8189075e 0x20543fe8d5b0046 0x1e92009c1330026))))))))) (q (q (q (q (q (q (q (q (w 0x4cc07c80130316 0x4cc22a40138046 0x5fe0118b2a81f3 0xb920c5c23f1025) (w 0x204c5c584ed0386 0x17b440a85a70fce 0x20440f28c3b0316 0x940c887630eaa)) (q (w 0x20742f68013102a 0x207c5e0813302fe 0xbf416688128317 0x205c28383730bae) (w 0x17b41d487450e4a 0x205440f818b103a 0x944088013101e 0x22220c5c17f0ffa))) (q (q (w 0x7142eb85f10bde 0xd6c07187ed0516 0x141c2b8857313f6 0xe342ad80810e3a) (w 0x2dec40941c38a0e 0x5fc40941e18a6a 0x1fb408c87ce83d3 0x169c3f381e90276)) (q (w 0x356c0a987fd02f2 0x5fc40e818b0c62 0x20440e188170266 0xea43a28725103a) (w 0x3e43fe880f102a 0x62e40c80250026 0x166c40b8d4706e5 0x20541d487251022)))) (q (q (q (w 0x943fe818b101e 0x15a43f3418b8026 0x29413080fd00ca 0x15406780fb015a) (w 0x21bc1e885ba8387 0x1642b685831086 0xd5c13d83cd0936 0x66c04b838d102e)) (q (w 0x1bf44088429086a 0x207c0c887370476 0xa40158ac313da 0x13c0838151014a) (w 0x1fb40e1816902e2 0x2054004805501c6 0x5e40c48b85101e 0xb1c09980110046))) (q (q (w 0x3e40c580d9004a 0x62c16385030026 0x8c01281890026 0x20642f582de8023) (w 0x2984372881f03da 0x205c014802b037a 0x62403f85a50f2e 0x12545c28d5b0f4a)) (q (w 0x5e416382bd151e 0x4e0c485010f4a 0x1954530859f0d39 0x4c0c485011ab6) (w 0xb6438487ec809f 0x18d453a862d01c6 0x5e4009804f09de 0x4e0c485010f4a))))) (q (q (q (q (w 0x574027ca330c59 0x38c3f6870905b2 0xcfa02cc7a501b2 0x18a402082bf1586) (w 0x2a4014810301f6 0x2433580550f2e 0x356c0bc805901b2 0x1ff400987a5170a)) (q (w 0x8c00881890a02 0x2a202cc0250266 0x1040ee833f02a2 0x70c3f6407f80aa) (w 0x4da07cc18901c6 0x40e05680a502a2 0x36400480f900fd 0x4c02c81e7057a))) (q (q (w 0x2e146ad802502f2 0x14043d288150ffa 0x4409981890046 0x4e02a81028023) (w 0x8ec03b867502c1 0x204c3e7881d0766 0x15b4293856a80b3 0x5dc2dd8461070e)) (q (w 0x1bf439b8429102e 0x64404b8c8703fa 0x38c3f683f50476 0x206419286610a66) (w 0x204c1f980590b3a 0x18fc530881f0f9e 0x1ff46ad8495058e 0x5fc40780251022)))) (q (q (q (w 0x16609980110112 0x10a423083590419 0x203c40887fd012e 0x5e406c80090066) (w 0x4cc3e7802507e6 0x2240bf8813064a 0x3f43f3407f8022 0x54406781190152)) (q (w 0x1fc2d981710936 0x204c1f981490642 0x1ff401181890f9e 0x1540a980251022) (w 0x356c0bc80d90012 0x4cc0bf8059170a 0x442ce80e30fda 0x25e37a824080ff))) (q (q (w 0x327c4c882710fcd 0x25c1ab83cd0ada 0x2b0c0de838d057e 0xa40158235102e) (w 0xc8405280a90b46 0xb84020810702a2 0x1ff4011818902d2 0x22440780251022)) (q (w 0x36400480550022 0x5fc5c28d5b02f2 0x10603f80590266 0x60c21c83f70685) (w 0x1f9c2d18275102e 0x98407e80651586 0x3ec05680a50026 0x20443fe80230312)))))) (q (q (q (q (q (w 0x44044880f004a 0x5e406c800900aa 0x1040678059170a 0x46099817f1ab6) (w 0x6f41ab82391645 0x29405480290056 0x34400885b302a2 0x15402c8041019e)) (q (w 0x5fc6ad8b850012 0x4cc01281790312 0x4cc22a80d90046 0x4e25b85208023) (w 0xac2bf804b19fd 0x186c06c8aa10012 0x5e40c481390282 0x445c28d5b0f4a))) (q (q (w 0x154163816c8047 0x440c481350b4a 0x1e940bc8a8e804b 0xac09a8b108057) (w 0xef2020c0111ab6 0x1f9c02cc8150392 0x2e146ad807d0b46 0x1034214817a80ff)) (q (w 0x1f9c1bc85a308c2 0x12c1ab85a7014a 0x9fc03f83870736 0x207c0de80290082) (w 0x9419b8333065e 0x8c40887a50312 0x1fb410c8b8500aa 0x356c01581350c46)))) (q (q (q (w 0x169416340258022 0x1e9401280d1056a 0x356c01580110046 0x16641b18814804b) (w 0x9840fa83570ad2 0x1fb40c480ad079a 0x19403e87e701ca 0x6f401482b501a2)) (q (w 0xb1c2d98333065e 0x1c0bc80530cd6 0xac02a81350046 0x2e143d280111ab6) (w 0x244451488128083 0x1041f683610dd2 0x205c40888190b26 0xc844078065004a))) (q (q (w 0x16cc19b881f0666 0x5e4029866b058e 0x15409a8023000e 0x356c0088b850056) (w 0x2fdc13a80ac8083 0x3440de80290082 0x16cc15a8333065e 0x624029866b058e)) (q (w 0x1c01187a502f2 0xac02a8011026a 0x59a020cb851ab6 0x207a029c0cf065e) (w 0xc8419b827b0cce 0xe3413685b300f2 0x34444b880f058e 0x7c41f68819020a))))) (q (q (q (q (w 0x255c052826104ea 0x1243f381bd0052 0x20440fe8211042a 0x14c01288170046) (w 0xac09a8b8500aa 0x62400887a51ab6 0x225c068810480fb 0x29405183a503e2)) (q (w 0x26ec022407f8052 0x59c01882c701a2 0x1fc0de833302da 0x14c03e80410096) (w 0xac09a8055004a 0x1e9400881890046 0xc6a011cb851ab6 0x33400481350422))) (q (q (w 0x5e40c4805d0666 0x2e146ad87a50022 0xae18d8010804b 0x1842018c27500bd) (w 0x205c048856d0262 0x2072020c5ed04a6 0x2064011804111f6 0x6f43d280290062)) (q (w 0x6246ad8b85004a 0x8c40f83550bc6 0x178c06882b48063 0x356c19b87a50cc6) (w 0xf9424a83f88083 0x1e940148189056a 0x70c40a4045970a 0xd5c3f6837906c6)))) (q (q (q (w 0x207c071804501a2 0xac19083370062 0x2e140118025037a 0x1e946ad813500a6) (w 0x204a025c1890022 0x117c1b388110936 0x18aa02ec8190046 0x17440e82f50a9e)) (q (w 0x58c1ab804b005a 0xc4020804501a2 0xac1908337103e 0x6f40038023170a) (w 0x1e946ad813500a6 0xae01281890022 0x207c40a84c70c7d 0x1fb416582b70392))) (q (q (w 0x356c3d2801101c6 0x207a011c3ed0046 0xf0c2d98337056e 0x2064068802306ae) (w 0x9d40f883ed020a 0x1f9c40b80a504c2 0x864028804912ae 0xa401581fd042a)) (q (w 0x62409a8053037a 0x2e146ad87a50022 0x1e940bc8a8f004a 0x8c02a8a8e8047) (w 0x5e43d28d5b170a 0x8c07a84508047 0xa62618022804b 0x72a015cb2b0045))))))) (q (q (q (q (q (q (w 0x43c33a80690b56 0x203c46888110476 0x1ed4015840f0836 0x334c01180290f9e) (w 0x9601180250f3e 0xa62808c11032d 0x6240118025031a 0x960bc89690047)) (q (w 0x1c6c06e80290339 0x440118025027e 0x4601181750312 0xe0c31681f703ad) (w 0x9603b8b128047 0x1a6a014c4950841 0x1f9a015c45906a6 0x10040e8402d841e))) (q (q (w 0x106441839e8063 0x5f2022c4c316f1 0x281a025c3ef094a 0x12dc25a88c7065a) (w 0x14e2748471092a 0x1564078237173d 0x275c36e846301b5 0x4402a405d8096)) (q (w 0x108400440558b52 0x157428285c680bf 0x80c2c785770bd6 0x1c5c012819480d3) (w 0x31c02283c0804b 0x11611d867502e6 0x1ed203ec22d0f05 0x3c409d407f863a)))) (q (q (q (w 0x25e2f583848123 0x29da051c4290c11 0xbac4bf89d708c6 0x15dc2ae40a587ee) (w 0x273465140a98406 0x20740488c18815b 0xc040ca40cd80aa 0xedc15640cf83b6)) (q (w 0x33c11487330302 0x1c9440e87fd0556 0x20438e81850752 0xfca068c055102a) (w 0x36605b81071536 0x64c30c80910db5 0x12441f940db8ffa 0x37c09d40f5820e))) (q (q (w 0x36c24a80f50292 0xea4392855b070e 0xc2206fc8171186 0x3663fe822301b2) (w 0x1ccc2f882850161 0x36c24a83b101b2 0x61406880cd01be 0x1ff42cd88c3102e)) (q (w 0x1c742d88815103a 0x1c941d786770102 0x192a066c0550752 0x12d407a40d1918e) (w 0x28c23c40d987e6 0x36e08383f301b2 0x166c4618817032a 0x207c3fe80cd1026))))) (q (q (q (q (w 0xea4392808112aa 0x31843f640cd80aa 0x1ff404088d90122 0x33602a80cd103a) (w 0x167c3ac8345101d 0x76c17e80b10bd6 0xc8440b88c3102a 0x108c068881e81bf)) (q (w 0x1ff419080df0ada 0x204c40f859b00aa 0x36c3fe40d1819a 0xea4392808112aa) (w 0x36c2be8cec81b7 0x205c066881301a2 0x1543fe859b1186 0x29410e40cd903e))) (q (q (w 0x205440e88191026 0x3340c887370e0a 0xf22068c55300aa 0xf4c28087830356) (w 0x20642d2880f07f6 0x36e1f680d1019a 0x19d40af82490849 0x1f1440740df8476)) (q (w 0x3643da839d145a 0x24fc06f83f3021a 0x2f942dd83ed01b6 0x207440c85350ffa) (w 0x1c740c88737102a 0x34402a80cd0102 0x114c31740cd903e 0xfcc23c84b50c8a)))) (q (q (q (w 0x2e2c3f340d9820e 0x57c2d280db8b4e 0x344066856d01b2 0x8ec33a881f02e6) (w 0x267405180f4819b 0xfcc08687b50982 0x2044aa87fd020e 0x28e0ca83a90e4a)) (q (w 0x334068c8c3102e 0x28e2066c055103e 0xb6c308849505fe 0x91206cc1070bda) (w 0x11b4651879f05ba 0x1d4c305860708d2 0x22e425284a10652 0x17b43fe82db0c22))) (q (q (w 0x37e0c887630eaa 0x1b7416e80910fd9 0x2a4c23184690af6 0x30ec29a873701be) (w 0x20640f281910eaa 0x3342f68055102a 0x78c28140f5903a 0xa2c14288c505ce)) (q (w 0x10a417187390f3e 0x36424785790af6 0xfcc08680530f6a 0x1cdc2f687fd020e) (w 0x25540c887630eaa 0x36a029c8130102 0x14c2d2815f02e6 0x20640f28c3b01ea)))))) (q (q (q (q (q (w 0x3342f688150b36 0x19d40c88755103a 0xd9a029c0550476 0x65408e82ff0ed6) (w 0x37c09d85750016 0x9ba06cc7fd102a 0x43417f8367088e 0x2e2c67640df8242)) (q (w 0x37c2cf815f02e6 0x44c40b86db01b2 0x2054040871d0eaa 0x14c05888c3049e) (w 0x3340c887630bda 0x8ec33a87fd103a 0x15bc06740d980aa 0x205c06c88190526))) (q (q (w 0x15440a87fd00a6 0x25fa029c0cd0c62 0x33e1fb80cd83a6 0x11e206cc4950281) (w 0x13040a040df87e2 0x3e61df8a1c81eb 0x3ee22280c31239 0x3f64bf84950a41)) (q (w 0x40e3fe84231021 0x17640f802500b9 0x5cc1f880db024d 0x203c40c80530206) (w 0x36e2d288130b36 0x1ff408680130f69 0x36c0818053032a 0x1ed407a805c8027)))) (q (q (q (w 0x1c143fe8107021a 0x40c40e81950322 0x3ec0ff405d80a6 0x14c081805d101e) (w 0x4e00980550a22 0x43424784b70f69 0x1ff41f88195020e 0x14c08180131026)) (q (w 0x1dc06340138022 0x15624a848c80a7 0x17a02ec43313d9 0x25fc07e84950cde) (w 0x179c1d3405f87e2 0x179c19e40db87e2 0x10a452240f587e2 0x1912082c9ed03da))) (q (q (w 0x17ac2148a1d159a 0x22089c5d70bb6 0x41c05d825b0052 0xeec301869b05f2) (w 0x143c1f886410a4e 0x189401540298cde 0x10f4150402b87e2 0x15208cc2d70cd2)) (q (w 0xff429e40558852 0x1c5c006893e823b 0x36040871d039a 0xc2090c1c916a5) (w 0xa0c100403188d2 0x1c5c0db8075051a 0x6a2098c08111b2 0x72403a81b70522))))) (q (q (q (q (w 0xf44564035806a 0x31a01ec07302be 0x1a443608225006a 0x1ce21b848e806b) (w 0x1e7201cc03909ed 0x11d40cc855f0bd6 0xea4392849508e6 0x84c04e858480eb)) (q (w 0x264115409d840a 0x26638c88b10652 0x4ce441827b04a1 0x176c2f584290679) (w 0xa2c4a085d7026f 0x2044aa87cd0fae 0xe601c8bfe8277 0x3744bb84950bb9))) (q (q (w 0x94209fc3f1085e 0x2f240ff406f80de 0x10a462c81f88283 0x52604089550bb6) (w 0x5461d786c10809 0x1f9a0a9c49509f9 0x85c3f3415d839e 0x58e121821a82c3)) (q (w 0x1f9a0b3c2150fcd 0x90c2d7416984ba 0x5c612a87e682db 0x1f9a0bac24304f1) (w 0x197c3f341778ce2 0x5ee1218a7c82f3 0x10720becc6d0fcd 0x90c3b3417f8486)))) (q (q (q (w 0x60e12184168303 0x1f9a0c2c3390fcd 0x90c0ec41898a86 0x63611987e68317) (w 0x1f9a043c0870fcd 0x1a4c3f341978b9e 0x66e1c487e68333 0x2a9a075c0eb0fcd)) (q (w 0x9fc292419d8486 0x1f3a034c32900d2 0x68404141a98026 0x70e0ab81ac8357) (w 0x6443aa8c3b0e42 0x147c28283af0d82 0x20438e85350392 0x8b407b880e8397))) (q (q (w 0x14d40e58c190412 0xb0c40a88190392 0x20546af81ca839b 0x10940d482c30ffa) (w 0x7343fe41cb9782 0x72e0e5881c839b 0x18b43148a991465 0x79c07a82c6839f)) (q (w 0x74e32a8ae081eb 0x7240d682d9039d 0x1b043fe88150516 0x3d40408955075e) (w 0x6b60e584250b4a 0xeb425080250725 0xc94025897f007a 0x207c3e785a5101e)))))))) (q (q (q (q (q (q (w 0x154c40a88131032 0x1a440c88705035a 0x1ff411d86ef075e 0x1ff414580588397) (w 0xc8c3c14059884a 0x76640781cf8986 0x140427e86470d39 0x78e0d086f883bb)) (q (w 0x1f3a0f2c5371111 0x72c21285a5008a 0x206407e880e808b 0x644382881300b2) (w 0xeb440840fd8b4a 0x16940e5c81f064a 0x3f60d6881301fa 0x7fc32085050241))) (q (q (w 0x20438e82c3102a 0x1ed2090c059084a 0x20440a182c703be 0x1ff409085a5103e) (w 0x6b402c804501fa 0x1741ab40458022 0x1bac3c1405982d6 0x11207ec7b500bb)) (q (w 0xbaa022c5a30b36 0x204c40c880f0192 0x3241764121903a 0xc920a1c8130dd6) (w 0x1ed440885630112 0x6fc36081c28113 0x41c4a9416b875e 0x255414583f50bb6)))) (q (q (q (w 0x72c40941ad8102 0x70e0ff8810837f 0x4ea046c3530119 0x34209dc1a9008a) (w 0x25fa068c13b008a 0x205c2b78025015a 0x207c40c880f0f9e 0x1cdc38288151026)) (q (w 0x53c3fe80d10322 0x2122056c011008a 0x214c42a8827014a 0x64439b87051082) (w 0x230c09b86da814b 0x53c04089550242 0xa2c05680450586 0x4bc0a540ad8ffa))) (q (q (w 0xe1c02a40d1820e 0x230c4de897f0bb6 0x207c40c880f102e 0x25540c887051026) (w 0x1561d487250102 0x2b2097c14f037d 0x63c42540ad8022 0x12d44618112826f)) (q (w 0x2b4022808112aa 0x8c2089c7fd0516 0x9436e82bb0a6e 0x1b6c4de85f30716) (w 0x203c3e788171186 0xb0c40a881f1032 0x1ff402283a90e4a 0x79209dc14f0226))))) (q (q (q (q (w 0xa741c5823104d6 0x26f42fa85f307f6 0x230c36d87830152 0x207c40c880f102e) (w 0x21c1d48725102a 0x44c0a7813b01a2 0x2b402282c30ffa 0x17c41ad8888810f)) (q (w 0xcf440e89fb038a 0x15cc2b884290892 0x1b6c1a285db0bd6 0x206440788171186) (w 0xa2c38e82c3102a 0x21c022808112aa 0x205a043c14f0ffa 0x20644078811085a))) (q (q (w 0x21a054c815103e 0x16d45ff40878022 0x205c46186f10426 0x1ff416188151032) (w 0x20438e83af121a 0x21c02283a90e4a 0x2042056cb9f010f 0xe1c2ac8555035a)) (q (w 0xdbc4e78865072a 0x1bbc0c8873706ee 0x1922068c8190476 0xc843da84c1012e) (w 0x149408685f9103e 0xa2c03882050d7a 0x1ff440c88170f9e 0x11405683af0cee)))) (q (q (q (w 0x12bc2b88b24821b 0x344225807502aa 0x203c192824d12fe 0x1c1404388130b52) (w 0x18c41d487250322 0xc8435e82051032 0xa2c02288170a4a 0x1d6203ac0ad0ffa)) (q (w 0x1e0a04bc4b5012e 0x204408b83b50e3e 0x1d42d4880f012e 0x81435e85250642) (w 0x1bbc0438819102e 0xa2c02280ad0476 0x100c19d40758ffa 0x204c37588190f06))) (q (q (w 0x1a9c08681910e6e 0x207c14583af0cee 0x1143fe881700ea 0x2d44074087815a) (w 0x21c0d081e31962 0x1cdc40b881f0d4e 0x2b41d786770322 0x1ff4145810d008a)) (q (w 0x9da03ac01100ea 0xb0c33481190566 0x1442043c075008a 0x17ea04bc08706e2) (w 0x2b616f8193089a 0x204c40e80c905a5 0x4c3e78631102a 0x326008881900ea)))))) (q (q (q (q (q (w 0x22409f80c312d5 0x3243fe80750286 0x11411d88d50352 0x22ea044c81d1026) (w 0x4404440c984ce 0x346192806e8113 0x22404385a90a21 0x3444094087808a)) (q (w 0x4403a8089010e 0x14d4527880e810f 0x207c409881d029e 0x1cdc40c8817102a) (w 0x2e7c02280870322 0x157c1c384668113 0x14d42b7823103c2 0x1cdc40a881f103a))) (q (q (w 0x20438e83af121a 0x81440c83a90e4a 0x1140438191102e 0x1c62086c0890ffa) (w 0x145c40f881d00d2 0x1c9440c8817021a 0x6441d487370ec6 0x21c3fe80750112)) (q (w 0x7fc0df4069808a 0x1d41618511029e 0x2265cf8087008a 0xa6161802903fd) (w 0x2b2044c0110111 0x6d434b8ca10e9e 0x27345b7826504c6 0x143439b867707ae)))) (q (q (q (w 0x1d440a8191075e 0x15bc40980690c2e 0x81440c8087103e 0x11440b87fd0112) (w 0xa41838810815b 0x5cc2d483251716 0x207c4098089015a 0x1d43fe808700d2)) (q (w 0x1b8402e80188053 0x1f3c2d4880f064a 0x20643fe80ad0052 0x21c40f8045102e) (w 0x6600880891026 0xa600980dd0f9d 0x39c2e382c70109 0x30ec2f5814f03fe))) (q (q (w 0x144440a80291832 0x4c40e87cf173e 0x1d5403a88190586 0x11404b80450322) (w 0x70a02ec01900ea 0x1d416187cf0846 0x1a602285110ffa 0x288c64381a102a5)) (q (w 0x53c40781ff1022 0x1ff4161851100d2 0x17440f88171032 0x2e7c022801900ea) (w 0x6403a809680bb 0x2160d4804500d3 0x205c3e78071103d 0x1743fe80851032))))) (q (q (q (q (w 0x3544634071808a 0x3243c184c309fe 0x20740e685a9101e 0x13a43fe8819102e) (w 0xc4c318807100ba 0x243400c804500ea 0x2f9404c4085875e 0x81460687830676)) (q (w 0x34e40e140878ade 0x14140438581101e 0x1d440e881f192a 0x1cdc0e080710032) (w 0x1c941d7890d0ec6 0x64440b88190752 0x1ff41618045010a 0x1a6022806900ba))) (q (q (w 0xffc03381150ca1 0x12ac45885bd06ea 0x1e0c2be860f0512 0x1a9c3da8c0d0676) (w 0x640f18581065a 0x6443b1873700e2 0x1ff41d78677121a 0x205c034881f0ade)) (q (w 0x19e022805d1032 0xcb43538157040d 0x203c05a81a51962 0x207c64a850500ce) (w 0x643fe8819102e 0x64439b807500e2 0xea439283af0cee 0x44034804500ba)))) (q (w 0x1760d183c68033 0x1a3a033cced0031 0xa460c87210392 0xebc36087fd0586) (w 0x14c01900ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1728719),(6,36574175471404191230189575),(7,886396504000112935318688727112),(8,33),(9,16644522015),(10,63476280095962207840485516),(12,16107651127),(13,1121499123834781831),(14,1720455),(15,486447589735653418),(16,8154442781860782784658),(17,1121496372975050886),(18,1842015682263515167),(19,62871559003791606865297543),(20,136351925035063),(21,1121523315909550194),(22,102815948431406),(23,136901748514995),(24,544997683828957216),(26,1072090532207288853196399968287),(28,4036922185888840249218562394648995687376961574),(29,34760565381073707878440974),(30,827030388608137522873677111307),(31,69520835506133846121111594),(32,5111761499046524597998770563842078),(34,15772106807),(35,1139534413333717165),(37,12987070831176561827872),(38,846779546564911218),(39,1121522765146996920),(41,1288072926284996615),(42,343044507442832886027757372782853084299296),(44,623997044324469261067932500083),(45,34760565182894980355907613),(46,1139543211976679577),(47,871575981732494356485925101600),(49,34156139261164601313984526),(51,12482699310),(54,990912328101003295),(55,9335173960282921369632),(57,990912328840200306),(62,139103321661456),(63,1288115259294613535),(64,420),(65,132506251952285),(69,12550660142),(70,76473745650166570784825548),(71,940910601039015841510602686524),(72,126456119107681),(73,87420973473905),(74,10551947481160811274251),(77,8485984209099603533871),(78,747748126294438480562763456529),(79,7708211984171665776226566818062434),(80,139103321710737),(81,76471420797393502849990687),(82,5030631863655118206320157563633696),(84,896344759624742164816830513267),(85,100949253977952506867752974),(88,1053968764427460658),(90,111230030490288337657126959),(91,1035891143395065898),(95,123709823811729),(96,103366643761299),(97,14698537099),(98,950359589014364275),(99,157232310509582),(101,1117024664420090039),(102,3925385819705789048481302547171431579302223899),(103,479173073694554327207190252339709734019099),(104,76473745650151170574655520),(106,47152313304554536801099823),(107,9150666050926625734753),(108,120406858940509),(109,9335174030110098047090),(111,1139534415480963186),(114,842273747042017394),(117,6383339152709354840110),(121,1035948325114331290),(122,1139547610359119986),(123,8855085730906832756774),(124,76473561182727483963441355),(125,1017933926202007666),(126,10670538768),(127,1139547609553813618),(129,119859249938463),(130,916150893558925510649477750882),(132,1841989291971141638),(133,990912328102273181),(136,9335174024063186772175),(140,76473745587089785239273586),(142,517249969341432040698140380590894528208968),(144,9150666047629634560032),(145,1974350),(146,24181431311140196295327758),(147,542281209981927381692559122446),(148,10671595675),(149,8634112174819372351602),(150,1139513520800653469),(151,9298240000220115353632),(152,2332742040212813377453618920423455),(153,5111761499046967536030421218492446),(155,8855491124144945102947),(158,626472621396740794924316057715),(160,8892384606249815556210),(164,66194370739048437453832234),(166,1139513521673158810),(167,1695790),(168,56628607377455),(172,117269752542751101043810383),(173,102816619053134),(174,100616656707630),(175,1288047087694594062),(176,129205167022126),(177,1053936882281431087),(178,9334894774494520754291),(179,102815813951534),(180,11476787246),(181,68308773433751125872795686),(182,1080992568866095151),(184,11879669806),(186,1080961228892078127),(187,1859630),(188,6899902023371278147630),(189,76473192009122788559372335),(190,846779545893888046),(191,113260301246496),(192,8633918497493259206703),(193,8634062628076712517679),(194,6899915547366313254958),(196,986391134677852206),(197,76473192153242926383783983),(198,71031291678273249297186862),(200,413),(201,53332488683552),(202,2147737626),(203,9335065914029139451950),(204,9334894775041994407982),(205,842267148361449518),(206,9187523510829667917871),(211,1360113478899417102),(213,132506251944093),(219,170427993702438),(220,72544293987523164351414387),(223,9298240000220116664352),(224,424),(227,481935743771099215),(229,9298239996920775581728),(231,10552551006394986528799),(232,53332220182560),(233,626472924366146532920622940275),(234,100616522227758),(235,1121523862779265176),(236,10552551033338255900703),(237,517973337956999210),(238,76171514195260714870112371),(241,123708950962333),(243,139104932823154),(245,70730646877534465519370282),(246,1121530463741853896),(247,623997044287575753677247668339),(249,12766200861180406939674),(252,58830449360938),(255,1017933924792713330),(274,157232310509594),(279,1121499123901980838),(283,43433863675935),(285,428),(286,517972787932479526),(295,63779392733266),(296,53332488618016),(299,792727004046802990),(300,138546586230899),(308,12322888955435275247623),(313,9335174019114981630121),(315,9335174029561348718773),(318,14094057610),(320,124259512238194),(323,1085493969134780530),(327,68727262249052),(329,9298276037814301646908),(330,1121520564311597170),(331,1121520564580032626),(332,1139531114798792861),(333,102816619585650),(335,124257364500594),(337,819754100241612915),(340,409871001766641678),(348,13208949747138566045766),(352,851248505401106459),(354,355801964828901393),(355,121510666289266),(356,563003285104230429),(360,34156102417216046910119953),(361,307045703955184262902547415072),(362,886401642377635721902182293551),(363,1139547610090717298),(367,563013732679901276),(373,508960090113040416),(377,1139534415481356442),(379,1035951623313670344),(385,544997684231667760),(389,1135026959375073312),(393,9335133493865563725938),(394,1288072927291637791),(401,1288072926284996625),(402,131955220553809),(403,74962256262181963698995232),(419,111832242766699426004688923),(420,15052980063343929983001),(421,1288059732145463310),(422,50029926801427),(423,614090803521236687583271387168),(431,1017933924523991154),(432,12322906976431257542670),(434,4612194978516896579613),(438,4612194984015663063088),(440,1139547610426384498),(441,109412029908202684592807978),(448,136903292166328),(449,128103306305670),(455,123709018071185),(458,481935193277063238),(459,9298240005711164497980),(464,8486484175187420495987),(468,416),(469,4612203994514123972650),(470,563003285842821152),(471,432),(472,1630361895557636173),(474,100949475383917387656323089),(476,1013430326440222859),(482,60149737269758787654810196241998233606),(492,10402136095),(495,71031291804385585078034547),(496,128655343083563),(497,126457931768014),(499,307043890308155370335036063782),(500,14094131338),(501,311),(504,14698569842),(505,119859249930267),(514,1396172513092231215),(516,767592345856524664549379858479),(522,123709286916241),(528,1053963273782313099),(530,1925166),(533,14698143899),(536,4206235996809310306322),(538,14295916658),(543,138548934877277),(544,981901281160478835),(546,1017933924591100018),(555,1139513522008613021),(557,1080987069696835665),(572,1139534415481421978),(579,76170591763467142023053466),(588,124258908258418),(593,1837521980522823709),(598,13577920662914648899632),(599,37480131907821365445066780),(606,8634112177563386011744),(611,1139531115805499549),(614,1013431426220671090),(618,945855989319712920),(619,1053968764359983142),(626,1121528264047370354),(635,13208332681418425950255),(650,15705333875),(658,481918149437308975),(664,9150638968851158327395),(677,136351656902706),(678,109416273159295822887477290),(683,16711065705),(691,130305953980587),(692,463901001410535438),(704,123708950962321),(706,463901001343385614),(707,9335043406478376927403),(708,139104932520117),(712,9297870661063897899023),(714,287),(733,1657386792527921232),(734,1657386792527921200),(735,1657386792527724592),(739,134155586650226),(745,1117027411990839411),(751,134704335839346),(754,842266599142613106),(755,139104933027954),(782,1135044010866016371),(783,1017928977057505394),(784,9298276030116244635762),(787,1139547610493157490),(794,119860996128883),(795,139103389261938),(797,124259646742642),(798,124259109585010),(806,76473708738656327737770163),(809,119860794826867),(810,119860660609139),(811,3383355),(813,124259512262770),(814,9335174021861613166706),(816,1135044010866090099),(820,1139547610090455154),(825,1135043461982617789),(826,3514655),(827,3547451),(828,134155586986098),(829,9335151511563211866284),(831,9298239943588489093232),(832,846779546565165170),(833,123705729720462),(834,1139547610761625714),(839,1974374),(840,3547423),(844,124255217016946),(847,3186987),(849,17531121683048928624328710),(850,3350827),(852,132506252378321),(853,896344759624742151614636867626),(854,842273747041992818),(856,1103481976277581939),(857,9298172442926768193692),(859,6899902032168378056819),(864,3547447),(869,856720399398518237010145697818),(872,136355885244595),(874,108203325485551235583762470),(876,94905289007702009469853725),(878,224306009833544),(881,76473745650166570851860680),(883,136905372737736),(885,10671595665),(886,3481935),(887,3514703),(888,108207494967663784778072111),(891,136901614207129),(894,3514715),(899,15348200029416728420384),(903,986403780672577675),(907,2147737614),(909,1013397337668722827),(910,3449191),(912,11437499272096421175334),(914,3416427),(924,13651153631026661179442),(939,8080516178031825715357),(942,868398),(944,9298001285247925452954),(955,932356183070220359),(973,9150404803109803728950),(982,119857237205085),(1075,1720391),(1080,9150621011629736509529),(1084,113259361722383),(1089,8855364983771751915550),(1093,3481959),(1097,139103322112200),(1121,128658296430691),(1127,1139513522008596634),(1128,123709890977992),(1130,3514721),(1136,9298240005718076661856),(1144,120960977551519),(1145,1139531116141191322),(1146,3481903),(1158,3547439),(1159,139103053766856),(1161,213310893555784),(1165,102815008776326),(1166,12282118282),(1168,1499274),(1190,1135030266030686301),(1194,3449203),(1199,120410684883144),(1204,10671440006),(1205,1302666),(1215,12987016787981905813536),(1220,120410080764051),(1223,3481963),(1230,1139531116342124698),(1244,13577366650333239574576),(1246,13356005721448725102666),(1250,4219177001118470015299023543566472),(1254,13577312604388663763017),(1274,15906644173),(1276,9187559539076058734792),(1277,13208413754460270772294),(1299,990912328303599755),(1304,8634062628074497925258),(1321,136905573933257),(1328,139103053611165),(1368,17531343052985563827470346),(1379,842273747645841542),(1391,1139547611030405333),(1394,15089954596491553226758),(1420,102816485294234),(1421,1139531114798727325),(1448,1080994218401956011),(1453,936862535235256395),(1458,1974499),(1477,113260301246479),(1484,1099002566443196530),(1486,1892430),(1487,1892398),(1500,1135028616763613340),(1501,8634062630277010899082),(1522,13577348635934797389872),(1524,1139547610761617589),(1527,1053957225595887754),(1530,12765628834750780792858),(1531,132505379938449),(1535,13355929156955920621615),(1542,131951059410991),(1548,136351656902713),(1549,13356577678601401155626),(1552,69291121041790809157195973726378098714),(1557,842273747646120104),(1567,1058466323049701515),(1572,1269903),(1595,8265123242997524987979),(1617,1837537373954220104),(1638,103916131229862),(1654,1974318),(1669,9298212975316300472413),(1686,9298240005716868702286),(1700,109412398870107956041179215),(1709,123155906789409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564240 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x204440b809b0245 0x203c43c80aa80d3 0x20443c180690b52 0x1ff416181410dd6) (w 0x8ec37780130f9e 0x640338045102e 0x203a038c8130052 0x204403485a901aa)) (q (w 0x1ff400c82c30282 0xa4022881700ce 0x7240b5402980e2 0x1c62ce8511102a) (w 0x1c840d5805b0f69 0x1a202dc3af0d82 0x17460c805b0282 0x1f3c03380290586))) (q (q (w 0x1ff402288170026 0x167400c40138032 0xb0c09540138026 0x16e06d80fe8053) (w 0x230c10281c90071 0x1c9438e8817102a 0x11401cc0810752 0x17603387fd0c62)) (q (w 0xac434285c30c4d 0x17433481190566 0x6402282c30a22 0x4e00c859d0026) (w 0x17640e82590161 0xe4292863317fd 0x1c9440b80b11186 0x19c3fe828b0752)))) (q (q (q (w 0x7fc0814039808a 0x11428882c30f9e 0xe401440698072 0x27407e4029808a) (w 0xa440883ad0db2 0x1ff41d78677121a 0x11440b806900ce 0x204c009881f102a)) (q (w 0x21e420f838e8027 0x8142c280130b3e 0x11400c8817102a 0x4403480670ffa) (w 0x10c40598bf48027 0x16740094029838e 0x663f680138032 0x205c40f88c31379))) (q (q (w 0x273408e40399032 0x19e1aa808c808b 0x1a632a81111125 0x230c1d580a3103d) (w 0x20543e7881707c2 0x1d640c814f0b4a 0x64081851101f5 0x16a43e780750b4a)) (q (w 0x64077859f0022 0x1094042c17f00eb 0x2261f88126810f 0x15bc4e680251945) (w 0x1cdc12880a3103e 0x2e7c40a88c30cae 0xc9440b880f1032 0x672012c7cf00ea))))) (q (q (q (q (w 0xe34092408d8a8a 0x1d440783f31022 0x204c0428024812f 0x17a012c0870ffa) (w 0x8ec08188d5088a 0x1444409880f1032 0x9400c8075010e 0x25a00cc7cf173e)) (q (w 0x205c1928b8b0112 0x21c40c880f1026 0x1f3c00c802500ea 0x4c07787ec8033) (w 0x1fa00cc0190027 0x1ff43e7880f039e 0x641d7869100ea 0xb1c05f40198026))) (q (q (w 0xf8c27d402589ca 0x4400c407587e2 0x4c008808519da 0x193a00cc2fb0027) (w 0x267447986d10372 0x4e419b82990982 0xf541a5407f8026 0x2dc40782b9010b)) (q (w 0x20743f687cf1186 0x70444583af0d22 0x18c405281fd010f 0x26742b3864c8113) (w 0xcdc26382990982 0x22204bc0130272 0x25a044c425029e 0x10940448d5b00fe)))) (q (q (q (w 0x89c352820a80ff 0x25fc25685bb0946 0x1ed401e80310a6a 0x20544078325010e) (w 0x207440c87cf1026 0x1a440c887370e0a 0x356c0e086ed075e 0x21e05280318032)) (q (w 0x4c58d8d5b0c62 0x1fe212807f029e 0x22642783ab10bd 0x27ec3fd80850fc1) (w 0x141c1d586ab03f2 0x263c44583af0d22 0xd9441240858382 0xd2a042c08510a2))) (q (q (w 0x4dc16481f907a2 0x1fdc41487db10ba 0x2161d78691010a 0x2052044c08910b5) (w 0x93a04bc81f0756 0x10a404b81370cfe 0x2143da81391776 0x21600988170112)) (q (w 0x25e41f88e103b5 0x205c04b80110109 0x4c0fe8167029e 0xc6c09c8030810b) (w 0x205c04283970642 0x1fc0a7881d0026 0xd943de4031884a 0x1b203fc3ab104a)))))) (q (q (q (q (q (w 0x141c24a81f9070e 0x1c14417885112fe 0x1fe03f806d8322 0xc7c0bc80c51775) (w 0x1f82042c0131632 0x26e3eb80998756 0x1f6a04ec50710a1 0x25c420409b8136)) (q (w 0x28e1988012812f 0x4a055c1610025 0x51400940ad828e 0x2ce09c80128163) (w 0x4a05bc30f0025 0xc5c00940bf826a 0x32618d8012818b 0x4a06ac3190025))) (q (q (w 0xc7c00940db866e 0x3f600c820a81f7 0x4a081c29b0025 0x59c009402d805a) (w 0x4461868012821b 0x4a089c2110025 0xc440094115866a 0x46648d8012822f)) (q (w 0x4a08ec61f0025 0x197400941238bca 0x3060608012824b 0x4a093c70f0025) (w 0x5e4009412b852e 0x4e60bd8012826b 0x4a09dc0190d45 0x2c6c009413f97d2)))) (q (q (q (w 0x50e61580128283 0x4a0a2cc3f0025 0x6455841479732 0x54e34080128297) (w 0x4a0aac17d0025 0x1340094157944e 0x5863b08012809b 0x4a0b3c1810025)) (q (w 0x1ab4009410b8216 0x5ce3ab801282d7 0x4a0bcc1830025 0xf7c009417b830a) (w 0x6060dc801282fb 0x4a0adc15b0025 0x8bc00941838312 0xbe0178012830b))) (q (q (w 0x4a0c4c6b70025 0x62c009418f88ae 0x5960b280128317 0x4a023c0470025) (w 0x634009419d853e 0x65e0cb8012831b 0x4a04fc09f0025 0x66400941a39632)) (q (w 0x4b609680128333 0x4a0cdc19b0025 0x2b1c009408b8116 0x6e00d80128353) (w 0x4a072c0e50025 0x131c00941ad9312 0x5360a68012836b 0x4a0dcc0190789))))) (q (q (q (q (w 0x6401a4013919e 0x6d426085868033 0x9cc06a403581b6 0x6b415183d90922) (w 0xe1c09f81bd027e 0x6b60ed81f90ada 0xb440a81fd0a0e 0x12420dac0310eba)) (q (w 0x15b41c3864b022e 0x141c0ed849503f2 0x6d43e887d712fe 0x53c0fe81910e0a) (w 0x4dc0d641178eba 0x6d60fe884b0fb6 0x1f5441f84bd0359 0xc421281b5022e))) (q (q (w 0xc63ae802d03fa 0x25fc1c384950215 0x1b42b781eb0abe 0x263c0c8870500fe) (w 0x25c04d88190382 0x7f4212875d0062 0x16fa018c011029e 0x1cdc2b9821f064a)) (q (w 0xf64042406d8322 0x5046ad814f00ff 0x1043ea40978f9e 0x53c04280b300fe) (w 0x442128031012e 0x19a4088867a8063 0xd7c13e40418bce 0x17c409407f87e2)))) (q (q (q (w 0xd7c0c88705101e 0xc421285111032 0x18ec2104031829e 0x19e41f8807f0c2a) (w 0x44018405f8cb6 0xc408689208063 0x1940af87ce80ff 0xc204bc3af0d22)) (q (w 0x5740c2409b8196 0x3a40cd40cb85de 0x2472085c02d0036 0x1fc07d81830162) (w 0x7bc0c241178062 0x53c0a6805482bb 0x156065814304fe 0x125411c864b087d))) (q (q (w 0x116c04b825104ae 0x2dc0d481d501d6 0x109402a8107015a 0x50c03f814f02e6) (w 0xc404d80cb022e 0x25e0ea80ea80ab 0xb1400487890036 0x3ec0c181070162)) (q (w 0x53404f8846816f 0x6a404b8788813f 0x27c08380ad058a 0x1d8c4c780b70286) (w 0x210425e81910382 0x206402a87d51046 0x1fc0a780cb084a 0x95a02ac0310136))))))) (q (q (q (q (q (q (w 0x2411a81d5002e 0xa540c18341002f 0x40c092844502a6 0x32c03f817300aa) (w 0xc421285110136 0x213a018cced0022 0x153405240558a62 0x7044c7807f8c62)) (q (w 0x7f4018814f084a 0x356c04340978022 0x109404b80c901b6 0x2a2043c631029e) (w 0x109404bc1c1131e 0x21e0188087029e 0x20443e782c10329 0x25fa04fc6310137))) (q (q (w 0x33c0ca40b78f5a 0x1f3c40a82d3019f 0xebc348880f1022 0x8ec37781910e0a) (w 0xc408bc8190c62 0x20ea043c14f010e 0x1f7c193882d019e 0x1c14377808710b6)) (q (w 0xebc0c8823b0d22 0x204c008814f0062 0x33e0ce819a810f 0x53c0188087037d) (w 0x1fc04b40878022 0x7044c781fd0156 0x19ea03fc14f0062 0x27c06080c50d62)))) (q (q (q (w 0x6543ef409f82ca 0x109403f809e8183 0xc421280970062 0x45c060407f829e) (w 0x21c083807f029e 0x654099407f8062 0x21c083803100fe 0x1fe4098011029e)) (q (w 0xdac36e8109095d 0x141c22583b1020a 0x20d4175805312fe 0x1a4441088371066) (w 0x263c0c88705075e 0x21e04089550382 0x141c009834703f1 0x2044aa88270f6e))) (q (q (w 0xfdc06682ea8027 0x64438283af0d22 0x4a04fc23b0dde 0x36c064882503fa) (w 0x14c0dc40138f6e 0x4c04f813710a6 0x21c08d811f021e 0xebc34884250c62)) (q (w 0x1a4411281c1131e 0x53c07f814f075e 0xdc03680fc8027 0x263c1b9869f06c2) (w 0x70403781590dde 0x1f4c0e882510476 0x1f443eb88830fb2 0x53c21280130fb6))))) (q (q (q (q (w 0x1f3a009c03100fe 0x4e009803787b2 0x3f2029c34d0371 0x273410f89130d3e) (w 0xeac2b7836d0942 0x20d4025897f007a 0x1a4441088371066 0x64439b8705075e)) (q (w 0x7aa036c23b0dde 0x14e4007406f9a5a 0x88415785f30296 0x209c047828f0a0e) (w 0x27c1fe88251a5a 0x222c0c88763084a 0x47c24d83ad0382 0xc4009812e801f))) (q (q (w 0x4e67688130022 0x14a03fca6102dd 0x263c42888570a0e 0xebc34880950382) (w 0x23e048883a810f 0x20b402a803d00a5 0x1bbc1d786910122 0x20640e0898f0476)) (q (w 0x2e04780d70016 0xf631880a50f9e 0x14e4138d0b12fd 0x1c1401e81330016) (w 0x33b400888190322 0x53c21280130062 0x1dc1ae82a88017 0x441a680950372)))) (q (q (q (w 0x210425e8c771046 0x2c3ea883f1062 0xebc0e08691131e 0x2e0188425029e) (w 0x2402681990ce5 0x51c31e80f101d2 0x1094288800b0206 0x6c0cd400b8026)) (q (w 0x41c07d401b805a 0xf600d802f032a 0x1360de811502a9 0x1624026803d0f9d) (w 0x1b441e403d8196 0x6544e6800e809b 0x1cdc4178d2d00de 0xd74043400f8322))) (q (q (w 0x3c1fb8d49072a 0x1340e0898f0a0e 0x3e0c8870500a6 0x3c412809f0329) (w 0x206401e8133009a 0x2c212814f0062 0x9a40dc400f8026 0x3a01ec38d0a0e)) (q (w 0x25401e400f99da 0x19d4377898f009b 0x208c11d834d0382 0x1f5441f88311082) (w 0x10940a78011001e 0x3084383400f8062 0x3940838321129a 0x10a400d816b02a6)))))) (q (q (q (q (q (w 0x1444334811d01d2 0xf3c0818031084a 0x3c676881902b6 0x4440980130016) (w 0xd40a0400b8116 0x33b40168040801f 0x2ac518819a8027 0x6c21280848037)) (q (w 0x1242018c14f026a 0x27201ac4b5027a 0x35413f81490e72 0x205c04482930642) (w 0xd4676808112aa 0x2ac5dd84290866 0xc4002818903fa 0xc60058135029e))) (q (q (w 0x63201ac4b100e5 0x743108511028a 0x2c01a83f108f2 0x12445f784fa806b) (w 0x191407c84908083 0xd2029c4b519da 0x153440b40318062 0x7f40e0898f00ab)) (q (w 0x1ce0fe805480db 0xc40a7842500d9 0x1f5c04c87d880db 0x1f3c026881680ef) (w 0x2bc4078811102a 0x1bbc33a806d0312 0x10940e0898f0476 0x7ca026c14f0062)))) (q (q (q (w 0x126440884290582 0x8ec37e86310222 0x192c4fa8b5080db 0x53c28882c700da) (w 0x13400580310156 0x19cc2e3406d8f9e 0x152a044c111010f 0x22406a827f01c2)) (q (w 0x1b4067801d086a 0x33b402680ab0a22 0x152c168807c803b 0x204440b880f0f6a) (w 0x13606d87cf1032 0x2f941a6821f0275 0x254006856f003e 0x205440f8817101e))) (q (q (w 0x19d40c887371022 0x53c3f688190476 0x2c212804d0f9e 0x3ec13f881d0062) (w 0x33b400e814f0192 0x7603b87da801b 0x1e2a00fc9f50301 0x16443c7878d0756)) (q (w 0x3601b800c8063 0x32026c0870189 0xfc4027400d8022 0x6c0b88026809f) (w 0xc8c0328031082a 0x12c44688675018e 0x1840fe84b500de 0x12cc042802d096e))))) (q (q (q (q (w 0x109409a823b0082 0x12d400e800b029e 0x53c04281fd0082 0x33b409a800b084a) (w 0x1bdc4e2401d806e 0xdf4265862d00c2 0x13ec280835106f6 0x5c431a83a105ee)) (q (w 0x340cb8adf02d2 0x4d4005814f003a 0x62405e80fa804f 0x27e41d04027804e) (w 0x18d2016c65307c6 0x13ec1a9866106f6 0x9c018c02d05ee 0x74006800b029e))) (q (q (w 0x6f40bd83e8804f 0x4fc22082a30702 0x7c56f80bb05ee 0x2c0a78197005a) (w 0x9c00e8425001a 0x7c0a78030803f 0x33b400e800d0016 0x140408084d4803b)) (q (w 0xfc4140804f099a 0x740bb814f00ea 0x8200fc00b001a 0xb5c18981e70246) (w 0x10940a78ced0026 0x7640b0401382ee 0x7b2010c23b0cea 0x177c010402794a6)))) (q (q (q (w 0xb1c27d83e3004e 0x5dc095814f19da 0x3400e801f0026 0x4401b87cf0016) (w 0x3c400d400d8116 0x172009c00d021a 0x3ec2e9827f00a6 0xd407980130346)) (q (w 0x4e212814f0016 0x6e08689210019 0x26a00ec1d50011 0x4c31880c90022) (w 0x25c0b5401f8036 0x53c009801b003e 0x32009c00d084a 0xbc07d401f8216))) (q (q (w 0x4e0068013003e 0x204404a834d0079 0x19d440a8817101e 0x7044c7823b0dde) (w 0x33b4009401f8f9e 0x2c448e800c8027 0x7a010c013015a 0x1094010814f0022)) (q (w 0x1a640cc891c803f 0x340098511003e 0x53c054401f884a 0x7044c7801f0042) (w 0x18f40264021884a 0x3400f80210206 0x7e00d84250a22 0x11c06280a30379)))))))) (q (q (q (q (q (q (q (w 0x7e676801e8043 0x95a010c0cb0041 0x33341a08c49046a 0x2cc05880ad003a) (w 0x6c01080130062 0x53c006800b003e 0x54a00ec01b018a 0x6bc3594017802e)) (q (w 0x5c0c180e3004a 0x39434c814f0682 0x54c09586690c7a 0x4c2128511003a) (w 0x6c006801f0016 0x3ac0d781dc802f 0x6c05980ad0352 0x57416782f10026))) (q (q (w 0x40c0658143008e 0x5c006800b003e 0x50c0a780470062 0x32c00580170206) (w 0x22c676800d003e 0x3660d88168017 0x5fa005cb9f0015 0x5e00580138b4a)) (q (w 0x20743f682d5102d 0x4c41f3401b902a 0x205c37884d70a72 0x20543f681c9002e) (w 0x70444586310f9e 0x4c200ec8190016 0x1bc40e483ab0a72 0x222c40a881f102e)))) (q (q (q (w 0x4c3e787ed0382 0x44005801d1032 0x1c5c2cf8b8a8027 0x4e00987cf0016) (w 0x4a00ec5330de1 0x2d6c0fc40138022 0xc0c125835907da 0x70444586d513f6)) (q (w 0x23d40d3401f80ca 0xf9c11e40218382 0x16a403c880e804f 0x1f3c38b800b0026) (w 0x2c5c587168027 0xbe2d4802d8f9e 0x2344210815712bd 0xd605182768063))) (q (q (w 0x9e1238249004d 0xde061818b0011 0x6c406d80bf00fd 0x34c2208057002a) (w 0x19541aa84070012 0x3c407181d301d2 0xb400985a90b3e 0x1e0c032859f006a)) (q (w 0x5c01b871700d6 0x4c005802d01e2 0x3c4005803700d2 0xb400985a9002e) (w 0x135c3bb89b88027 0x1c5c032824b048e 0xe440a83870756 0x1cdc00588190b52))))) (q (q (q (q (w 0x207c1d487250322 0xb400b859f102e 0x9c00f40138026 0x205c40e86310e2e) (w 0x92c38b40159032 0x230c36a8015001a 0x207440b88151032 0xea439280810e3a)) (q (w 0x4c01785a50016 0x1f3c016859f005a 0x144478400d8022 0x3b448781890012) (w 0x34005842b02f2 0x203c05b88128027 0x206411d88d5002b 0x14540468013002f))) (q (q (w 0x32009c5a30016 0x4e009801f81de 0x25aa013c19f0259 0x462017c00d02fa) (w 0x5b4017803781da 0x3401380130016 0xd5a009c00d01de 0x19c487800902ae)) (q (w 0x23400b800b02f2 0x5e2d1800b0a2a 0xc00282a30271 0x168c01a800b002e) (w 0x1b8c1e5864a802f 0x298415180b902de 0xdc00b818f01b6 0xd428a800b011a)))) (q (q (q (w 0x34077800d0b46 0xdc0738188802f 0x3bc606803f03fa 0x340058013002e) (w 0x5e43c80208027 0x86606818903fa 0x2440c81790029 0x5611d88d50016)) (q (w 0x151c1c18175014d 0x121c21983c30c3a 0x10c0df81270922 0x1c0c480510226) (w 0x2c00a807b01ba 0x3407686eb0026 0x6ec0b140158b46 0x9e0b381890546))) (q (q (w 0xd6006817d12d1 0x8201cc9690019 0x540058039000e 0x2a003c00d01da) (w 0x1e003802f02da 0x34003842b037d 0x1e00680ef0026 0x1a009c0931031)) (q (w 0x443340158b52 0x240e4817d09ae 0x3400588150fda 0x340738015000e) (w 0x3401b800d01da 0x32003c011003e 0x6a00ac0070242 0x20438e85a50b52)))))) (q (q (q (q (q (w 0x206400a80070016 0x75a003c011003e 0x5605382750b92 0x167400784bf00b1) (w 0x6cc5fb8014801f 0x10cc06e8023001e 0x12424988f1030e 0x62400480510086)) (q (w 0xd22007c007001a 0x1e7c0db835d15ca 0x205446181c909ee 0xebc04086c10e3a) (w 0x204c3f6880f1022 0xcc0be859d01ba 0x1c006800b0012 0x3e00680e7001e))) (q (q (w 0x64c3cd840510e1 0x1fca00ac3af0d82 0x1b042ce80150812 0x125406e83af1832) (w 0x624004805111e2 0x56003800d0016 0x6e006817d0011 0x622010c59d000d)) (q (w 0xea4392801b00e6 0x39c010800f002a 0x166c003400f801a 0xc0058027002b) (w 0xe00f800f000a 0xe001859f000d 0x203c40886cb102d 0x4a411d86fd1026)))) (q (q (q (w 0xc00a81070856 0x44003859f001a 0x3407780348007 0x30342ce8054800b) (w 0xbcc1d48725002e 0x2840c481fd00a2 0x2c002800d0012 0x1c6c00440078006)) (q (w 0x207a007c003001a 0x5640b880f016a 0x165c130801d0b99 0x7f40898419007e) (w 0x6242ce83b90062 0x20438e800d004e 0x1a3a00bc0030016 0x205c408849f0076))) (q (q (w 0x203c3da881f10f2 0x64439b8015002e 0x1c0058005001e 0x1a0c0418012800f) (w 0xc00680070342 0x34077800d01ce 0x20540e484d68007 0x16a423083590fda)) (q (w 0xc00080050016 0x3b40064003803e 0x3b400681190006 0x168c1a74003801a) (w 0x56c18a800a800b 0x641d740078006 0x3e008802c801b 0x25aa003c595000d))))) (q (q (q (q (w 0x72c00ac3f1028a 0xc2cd85a301ea 0x4406840178022 0x36412840198006) (w 0xc9400881cb0856 0x6da00cc0030032 0xa200dc28104fe 0xc2c24d846508d6)) (q (w 0x1b04025801b1022 0x8ec1d786fd11aa 0x207c28888150392 0x205c00c805b0b3a) (w 0x2c4078003002e 0x166c00240178022 0xbac40c40058022 0x20742368011101e))) (q (q (w 0x14038879f1026 0x5c60c881d08da 0x1e7c005800f0006 0x15a2002c8130fda) (w 0x540128c0d10f2 0x2054001859b0016 0x143f6800f0b46 0x303443c8062802b)) (q (w 0xe3438d856f07da 0x464004881f09f6 0x3b41b882c71022 0x2c40c816d0056) (w 0xc0738817101e 0x7241f5801a8013 0x1b9c14388151772 0x6ac02d859d16ca)))) (q (q (q (w 0x54001800b0012 0x2600287ed001e 0x3b40098119030d 0x3dc009c1a501ce) (w 0x168c40a81c90a6a 0x203c00788190016 0x2440e80050fda 0x10ac06f40158b36)) (q (w 0x8ec37783b4802f 0x2843c180171022 0x6640b80030016 0x64439b80130169) (w 0x205c0058019103e 0x14407800f1032 0xb1c27d4013802a 0x144431b80170d52))) (q (q (w 0xa1a00bc0030b3a 0x144400b805f058e 0x5400980030b3a 0x1600780050012) (w 0x1600280ef001d 0x3440a40098b4a 0x56c00587cf0fda 0x3e0018005079e)) (q (w 0x3c009c5a90009 0x416b400f8022 0x1fb2000c5110006 0x141e7815b0036) (w 0x1141d640158006 0x1cdc001830b0936 0x15bc40881910ec6 0xb7a00bc81f102e))))))) (q (q (q (w 0x303424f85bd0aae 0x204c0f185810f6a 0x185c40c856f002e 0x440f81910e6e) (w 0x20440058815102e 0x7241f580148003 0x56c3f688150002 0x24288800b079e)) (q (w 0x14007859f0026 0x30640a840018006 0x141e7815b0fda 0x4c40a80010006) (w 0x2a000c0110016 0xe40a8003001a 0xc00582371739 0x1f3c00387cf0fda))) (w 0x37400040038022 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h95 h96 h107 h108 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2564240 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1027,Z2028,Z2992⟩,⟨Z331,Z1236,(R Z2302 u61 61),Z3439⟩,⟨(R u75 Z597 75),Z1455,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3745⟩,⟨(R u75 Z751 75),(R u98 Z1838 98),Z2781,Z3902⟩⟩,⟨⟨⟨Z146,Z4104,Z146,Z146⟩,(R u18 Z1081 18),Z2058,(R Z3096 u59 59)⟩,⟨Z378,(R Z1282 u81 81),Z2341,Z3521⟩,⟨Z634,Z1500,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z807,Z1894,(R u127 (R u119 Z2841 119) 127),Z3928⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4136,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,(R Z2115 u97 97),Z3222⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),Z2365,Z3579⟩,⟨Z659,(R Z1552 u96 96),(R Z2673 u50 50),Z3832⟩,⟨Z922,(R u98 Z1938 98),(R Z2884 u55 55),Z3957⟩⟩,⟨⟨(R Z298 u66 66),Z1182,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),(R u63 Z3270 63)⟩,⟨(R u107 (R u75 Z547 75) 107),Z1404,(R u63 Z2392 63),Z3651⟩,⟨Z713,(R u107 Z1777 107),(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨(R u18 Z972 18),(R u119 Z1987 119),Z2958,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4061,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1043,Z2042,Z3003⟩,⟨Z335,Z1247,Z2320,Z3462⟩,⟨Z619,(R Z1471 u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3760⟩,⟨Z777,Z1854,Z2793,Z3909⟩⟩,⟨⟨⟨Z184,Z4110,Z184,Z184⟩,(R u18 Z1094 18),Z2064,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z403,(R u18 Z1290 18),Z2345,Z3536⟩,⟨Z645,Z1509,(R u119 Z2626 119),Z3806⟩,⟨Z816,(R Z1901 u97 97),(R u127 (R u119 Z2849 119) 127),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z471,(R (R Z1365 u11 11) u59 59),Z2370,Z3594⟩,⟨Z665,(R u63 Z1571 63),Z2690,Z3839⟩,⟨Z935,(R u98 Z1949 98),(R u119 Z2892 119),Z3963⟩⟩,⟨⟨Z307,Z1198,Z2240,Z3321⟩,⟨(R u107 (R u75 Z554 75) 107),(R Z1420 u32 32),Z2435,Z3682⟩,⟨Z719,(R Z1795 u97 97),(R u119 Z2739 119),Z3877⟩,⟨(R u82 Z997 82),Z1997,(R (R Z2964 u123 123) u125 125),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4069 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,Z2047,(R Z3015 u114 114)⟩,⟨Z343,(R Z1260 u17 17),(R (R Z2326 u111 111) u125 125),Z3467⟩,⟨Z624,Z1481,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3764⟩,⟨Z782,(R Z1875 u33 33),(R Z2800 u114 114),Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4124,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R (R Z2088 u33 33) u43 43),Z3177⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2356,Z3542⟩,⟨Z650,Z1533,(R Z2644 u123 123),Z3813⟩,⟨(R Z826 u96 96),(R u34 Z1910 34),Z2859,Z3944⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1154 u55 55),(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨Z498,(R u75 Z1370 75),Z2376,Z3613⟩,⟨Z670,(R u98 Z1735 98),(R Z2696 u114 114),Z3848⟩,⟨Z951,Z1962,Z2921,Z3969⟩⟩,⟨⟨Z314,Z1218,Z2276,Z3333⟩,⟨(R u107 (R u75 Z558 75) 107),Z1430,Z2458,Z3688⟩,⟨Z723,(R u34 Z1802 34),Z2756,Z3883⟩,⟨(R u82 Z1007 82),Z2014,Z2969,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4075 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,Z2054,Z3087⟩,⟨Z357,Z1273,Z2331,Z3493⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2598,Z3774⟩,⟨Z790,Z1887,(R Z2805 u114 114),Z3919⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R u107 Z2102 107),(R Z3200 u61 61)⟩,⟨(R u65 Z440 65),(R u82 Z1325 82),Z2361,Z3574⟩,⟨Z654,Z1545,Z2654,Z3827⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),Z2879,Z3951⟩⟩,⟨⟨⟨Z281,Z4162,Z281,Z281⟩,(R u119 Z1165 119),(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨(R u107 (R u75 Z542 75) 107),Z1394,Z2380,Z3635⟩,⟨Z694,Z1746,Z2710,Z3861⟩,⟨(R Z966 u81 81),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),Z3976⟩⟩,⟨⟨Z320,(R Z1230 u96 96),(R Z2297 u61 61),Z3341⟩,⟨(R u75 Z592 75),(R Z1446 u96 96),Z2476,Z3737⟩,⟨(R Z747 u11 11),(R u98 Z1826 98),Z2767,Z3895⟩,⟨(R u82 Z1011 82),Z2020,Z2978,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,Z2031,Z2994⟩,⟨Z332,Z1239,Z2307,Z3445⟩,⟨(R u75 Z599 75),Z1464,(R (R Z2487 u108 108) u128 128),Z3756⟩,⟨(R u75 Z755 75),(R u98 Z1841 98),Z2782,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,(R u18 Z1083 18),Z2059,Z3112⟩,⟨Z400,(R Z1285 u81 81),Z2342,Z3524⟩,⟨Z637,Z1506,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨Z810,Z1898,(R u127 (R u119 Z2843 119) 127),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4137,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z2117,Z3223⟩,⟨(R u65 Z450 65),Z1341,Z2367,Z3582⟩,⟨Z660,(R u63 Z1566 63),Z2678,Z3833⟩,⟨Z924,(R u98 Z1942 98),(R u119 Z2886 119),Z3958⟩⟩,⟨⟨(R Z299 u66 66),Z1186,Z2235,(R u63 Z3272 63)⟩,⟨(R u107 (R u75 Z548 75) 107),Z1410,(R u63 Z2396 63),Z3661⟩,⟨Z716,(R u107 Z1780 107),(R u119 Z2727 119),Z3873⟩,⟨(R u18 Z981 18),(R u119 Z1990 119),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,(R Z1044 u17 17),Z2044,Z3004⟩,⟨Z340,Z1248,(R (R Z2323 u111 111) u125 125),Z3463⟩,⟨Z620,(R Z1473 u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3761⟩,⟨Z778,Z1855,Z2794,Z3912⟩⟩,⟨⟨⟨Z185,Z4111,Z185,Z185⟩,Z1100,Z2070,(R (R Z3121 u108 108) u123 123)⟩,⟨Z404,(R u18 Z1299 18),Z2348,Z3538⟩,⟨Z646,Z1510,(R u119 Z2632 119),Z3808⟩,⟨Z818,(R Z1903 u97 97),(R u127 (R u119 Z2850 119) 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4154,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z472,(R (R Z1366 u11 11) u59 59),Z2371,Z3595⟩,⟨Z666,(R u63 Z1572 63),Z2691,Z3840⟩,⟨Z936,(R u98 Z1950 98),Z2897,Z3964⟩⟩,⟨⟨Z308,Z1201,Z2241,Z3325⟩,⟨(R u75 Z555 75),Z1424,Z2446,Z3683⟩,⟨Z720,Z1799,(R Z2751 u125 125),Z3880⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),Z2965,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z4070 u32 32) u96 96),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1058,Z2051,(R Z3016 u114 114)⟩,⟨Z344,Z1262,(R (R Z2328 u111 111) u125 125),Z3488⟩,⟨Z625,Z1490,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨Z784,(R Z1877 u33 33),(R Z2801 u114 114),Z3916⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,(R u82 Z1109 82),(R u107 Z2091 107),Z3195⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),Z2357,Z3543⟩,⟨Z651,Z1534,Z2647,Z3817⟩,⟨(R Z829 u96 96),(R u34 Z1911 34),Z2870,Z3945⟩⟩,⟨⟨⟨Z244,Z4158,Z244,Z244⟩,(R Z1155 u55 55),(R u98 Z2151 98),(R u63 Z3236 63)⟩,⟨(R Z509 u66 66),(R u75 Z1375 75),Z2377,Z3620⟩,⟨Z671,(R u98 Z1736 98),Z2700,Z3854⟩,⟨Z952,Z1965,Z2922,Z3971⟩⟩,⟨⟨Z315,Z1224,Z2283,Z3335⟩,⟨(R u75 Z559 75),Z1436,Z2459,Z3697⟩,⟨Z724,(R u34 Z1810 34),Z2757,Z3884⟩,⟨(R u82 Z1008 82),Z2016,Z2971,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z4076 u32 32) u96 96),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R Z1072 u81 81),Z2055,(R Z3092 u59 59)⟩,⟨Z359,Z1274,Z2332,Z3495⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2610,Z3784⟩,⟨Z792,Z1888,(R u127 (R u119 Z2834 119) 127),Z3923⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R u107 Z2103 107),(R Z3201 u61 61)⟩,⟨(R u75 (R u65 Z443 65) 75),(R u82 Z1329 82),Z2362,Z3575⟩,⟨Z656,Z1546,Z2655,Z3829⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R Z2880 u55 55),Z3952⟩⟩,⟨⟨⟨Z282,Z4163,Z282,Z282⟩,(R u119 Z1168 119),(R u98 Z2163 98),(R u63 Z3266 63)⟩,⟨(R u75 Z544 75),Z1397,Z2381,Z3639⟩,⟨Z700,Z1752,(R (R Z2721 u55 55) u61 61),Z3862⟩,⟨(R Z967 u81 81),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),Z3977⟩⟩,⟨⟨Z328,(R Z1232 u96 96),Z2298,Z3392⟩,⟨(R u75 Z593 75),Z1447,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3738⟩,⟨Z748,(R u98 Z1828 98),Z2768,Z3896⟩,⟨(R u82 Z1012 82),Z2021,(R Z2989 u50 50),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2039,Z2995⟩,⟨Z333,Z1242,Z2309,Z3452⟩,⟨(R Z617 u108 108),(R Z1469 u61 61),Z2488,Z3758⟩,⟨(R u75 Z761 75),(R Z1850 u108 108),Z2787,Z3906⟩⟩,⟨⟨⟨Z172,Z4108,Z172,Z172⟩,(R u18 Z1087 18),Z2060,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z401,(R Z1286 u81 81),Z2343,Z3525⟩,⟨Z638,Z1507,(R u119 Z2621 119),Z3803⟩,⟨Z812,(R Z1899 u97 97),(R u127 (R u119 Z2846 119) 127),Z3931⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4139,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),(R Z1363 u59 59),Z2368,Z3589⟩,⟨Z663,(R u63 Z1568 63),Z2681,Z3835⟩,⟨Z926,(R u98 Z1943 98),(R u119 Z2888 119),Z3959⟩⟩,⟨⟨Z300,Z1189,Z2236,Z3317⟩,⟨(R u75 Z550 75),Z1414,(R u63 Z2398 63),Z3670⟩,⟨Z717,(R u107 Z1789 107),Z2733,Z3874⟩,⟨(R u18 Z983 18),(R u119 Z1994 119),(R (R Z2960 u123 123) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1046 u17 17),Z2045,(R Z3012 u114 114)⟩,⟨Z341,Z1251,(R Z2324 u111 111),Z3464⟩,⟨Z621,Z1478,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3762⟩,⟨Z779,Z1866,Z2795,Z3913⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,(R u82 Z1103 82),Z2074,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z405,(R u18 Z1303 18),Z2351,Z3539⟩,⟨Z647,(R Z1526 u32 32),(R u119 Z2633 119),Z3809⟩,⟨Z821,Z1905,(R u127 (R u119 Z2852 119) 127),Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4155,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1151 u55 55),(R u34 Z2131 34),(R Z3228 u125 125)⟩,⟨Z486,(R (R Z1367 u11 11) u59 59),Z2374,Z3596⟩,⟨Z667,(R u63 Z1573 63),Z2692,Z3841⟩,⟨Z937,Z1955,(R Z2911 u128 128),Z3965⟩⟩,⟨⟨Z309,Z1211,Z2242,Z3327⟩,⟨(R u107 (R u75 Z556 75) 107),Z1428,Z2453,Z3684⟩,⟨Z721,(R u34 Z1800 34),Z2753,Z3881⟩,⟨(R u82 Z999 82),Z2011,Z2966,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4073 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z2052,(R Z3017 u114 114)⟩,⟨Z347,Z1265,Z2329,Z3489⟩,⟨Z626,(R Z1494 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3769⟩,⟨Z786,Z1880,(R Z2802 u114 114),Z3917⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),(R u107 Z2093 107),(R Z3198 u61 61)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u82 Z1322 82),Z2358,Z3560⟩,⟨Z652,Z1535,Z2652,Z3823⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1917 34),Z2872,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨Z275,Z4160,Z275,Z275⟩,(R u119 Z1159 119),(R u98 Z2152 98),(R u63 Z3246 63)⟩,⟨(R Z510 u66 66),(R u75 Z1381 75),Z2378,Z3632⟩,⟨Z681,(R u98 Z1739 98),Z2706,Z3858⟩,⟨Z960,Z1971,(R (R Z2933 u59 59) u61 61),Z3972⟩⟩,⟨⟨Z317,Z1227,Z2285,Z3337⟩,⟨Z565,Z1440,Z2460,Z3733⟩,⟨Z726,(R u34 Z1811 34),Z2761,Z3885⟩,⟨(R u82 Z1009 82),Z2017,Z2972,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z4077 u32 32) u96 96),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1076,Z2056,(R Z3093 u59 59)⟩,⟨Z363,Z1277,Z2333,Z3496⟩,⟨Z632,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z795,Z1892,(R u127 (R u119 Z2837 119) 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R u107 Z2106 107),Z3220⟩,⟨(R u75 (R u65 Z446 65) 75),(R u82 Z1331 82),Z2363,Z3577⟩,⟨Z657,(R Z1547 u96 96),Z2656,Z3830⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),(R Z2881 u55 55),Z3955⟩⟩,⟨⟨⟨Z287,Z4164,Z287,Z287⟩,(R u119 Z1171 119),(R Z2166 u108 108),(R u63 Z3267 63)⟩,⟨(R u107 (R u75 Z545 75) 107),Z1398,(R u63 Z2385 63),Z3641⟩,⟨Z701,Z1765,(R (R Z2722 u55 55) u61 61),Z3864⟩,⟨(R Z969 u81 81),(R Z1984 u55 55),Z2946,Z3978⟩⟩,⟨⟨Z329,(R Z1233 u96 96),(R Z2299 u61 61),Z3397⟩,⟨(R u75 Z594 75),Z1452,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3739⟩,⟨(R Z749 u11 11),(R u98 Z1829 98),(R Z2778 u50 50),Z3897⟩,⟨Z1023,Z2025,(R Z2990 u50 50),(R (R Z4050 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,Z2041,Z2997⟩,⟨Z334,Z1245,Z2311,Z3460⟩,⟨Z618,(R Z1470 u61 61),Z2499,Z3759⟩,⟨(R (R Z774 u95 95) u111 111),Z1852,Z2788,Z3908⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,(R u18 Z1089 18),Z2063,(R (R Z3119 u123 123) u128 128)⟩,⟨Z402,Z1288,Z2344,Z3531⟩,⟨Z639,Z1508,Z2623,Z3805⟩,⟨Z814,(R Z1900 u97 97),(R u127 (R u119 Z2847 119) 127),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4140,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z460,(R (R Z1364 u11 11) u59 59),Z2369,Z3591⟩,⟨Z664,(R u63 Z1569 63),Z2682,Z3837⟩,⟨Z934,(R u98 Z1948 98),(R u119 Z2891 119),Z3960⟩⟩,⟨⟨Z306,Z1192,Z2239,Z3318⟩,⟨(R u107 (R u75 Z551 75) 107),(R Z1415 u32 32),(R u63 Z2402 63),Z3680⟩,⟨Z718,(R u107 Z1790 107),Z2736,Z3875⟩,⟨(R u18 Z985 18),(R u119 Z1996 119),(R (R Z2961 u123 123) u125 125),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4067 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,Z2046,(R Z3013 u114 114)⟩,⟨Z342,Z1254,(R (R Z2325 u111 111) u125 125),Z3465⟩,⟨Z622,Z1479,Z2525,Z3763⟩,⟨Z781,Z1867,Z2799,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4113,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2083,(R (R Z3123 u108 108) u128 128)⟩,⟨Z406,(R u18 Z1306 18),Z2354,Z3540⟩,⟨Z648,Z1532,(R u119 Z2639 119),Z3810⟩,⟨(R Z824 u96 96),(R u34 Z1906 34),(R u119 Z2855 119),Z3940⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4156,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1153 u55 55),(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨Z497,Z1369,Z2375,Z3603⟩,⟨Z668,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3847⟩,⟨Z948,Z1958,Z2912,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨Z310,Z1214,Z2243,Z3328⟩,⟨(R u107 (R u75 Z557 75) 107),Z1429,Z2456,Z3686⟩,⟨Z722,(R u34 Z1801 34),Z2755,Z3882⟩,⟨(R u82 Z1000 82),Z2013,Z2968,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z4074 u32 32) u96 96),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1064,Z2053,Z3071⟩,⟨Z349,Z1268,Z2330,Z3491⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2594,Z3773⟩,⟨Z788,Z1882,(R Z2804 u114 114),Z3918⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),Z2096,(R Z3199 u61 61)⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),Z2359,Z3572⟩,⟨Z653,Z1536,Z2653,Z3826⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z2878,Z3949⟩⟩,⟨⟨⟨Z277,Z4161,Z277,Z277⟩,(R u119 Z1162 119),(R u98 Z2160 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u75 Z541 75),(R (R Z1389 u95 95) u123 123),Z2379,Z3633⟩,⟨Z687,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2707,Z3860⟩,⟨(R Z964 u81 81),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),Z3975⟩⟩,⟨⟨Z318,(R Z1229 u96 96),Z2294,Z3339⟩,⟨(R Z586 u11 11),(R Z1441 u96 96),Z2461,Z3735⟩,⟨(R Z746 u11 11),(R u34 Z1813 34),Z2762,Z3886⟩,⟨(R u82 Z1010 82),Z2019,Z2977,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z4078 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2057,(R Z3094 u59 59)⟩,⟨Z377,Z1280,Z2339,Z3517⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨Z805,Z1893,(R u127 (R u119 Z2840 119) 127),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4135,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),Z2109,Z3221⟩,⟨(R u75 (R u65 Z447 65) 75),(R u82 Z1332 82),Z2364,Z3578⟩,⟨Z658,(R Z1548 u96 96),Z2665,Z3831⟩,⟨Z917,(R u98 Z1937 98),(R Z2883 u55 55),Z3956⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,(R Z1176 u95 95),(R u107 (R u75 Z2211 75) 107),(R u63 Z3269 63)⟩,⟨(R u75 Z546 75),Z1403,(R u63 Z2390 63),Z3644⟩,⟨Z707,(R (R Z1768 u33 33) u43 43),(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨Z970,Z1985,Z2948,Z3979⟩⟩,⟨⟨Z330,Z1235,(R Z2300 u61 61),Z3399⟩,⟨(R u75 Z596 75),Z1453,(R (R Z2485 u111 111) u128 128),Z3741⟩,⟨(R Z750 u11 11),(R u98 Z1837 98),(R Z2779 u50 50),Z3901⟩,⟨Z1025,Z2027,(R Z2991 u50 50),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
