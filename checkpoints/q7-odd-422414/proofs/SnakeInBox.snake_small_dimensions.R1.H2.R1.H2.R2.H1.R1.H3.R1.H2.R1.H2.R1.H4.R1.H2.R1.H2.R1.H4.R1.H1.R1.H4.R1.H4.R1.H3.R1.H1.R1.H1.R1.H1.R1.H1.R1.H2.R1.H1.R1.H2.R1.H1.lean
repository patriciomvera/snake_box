import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16711622809) (lf 132506722107568) (lf 141838208024582)) (node (lf 10403111059) (lf 14564335817) (lf 3350935) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 16443449557) (lf 126456051843126) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 1859683) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 109961364447366) (lf 1548349) (lf 16443662549) (lf 109961364447366)) (node (lf 3691175955) (lf 14832771277) (lf 3162467) (lf 3691175955)) (node (lf 53328528777241) (lf 1777753) (lf 123158187999296) (lf 53328528777241)) (node (lf 63225878470707) (lf 127558852591782) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 112160656195725) (lf 35738222010417) (lf 4722911483303528562744) (lf 112160656195725)) (node (lf 1253401) (lf 62128917192777) (lf 128652524994576) (lf 1253401)) (node (lf 19596148776) (lf 123709622395033) (lf 126458199326806) (lf 19596148776)) (node (lf 1515669) (lf 129207851638955) (lf 1515669) (lf 1515669))) (node (node (lf 927837190347636870) (lf 1630279) (lf 15839494332) (lf 927837190347636870)) (node (lf 102265051635858) (lf 1728595) (lf 113260167282716) (lf 102265051635858)) (node (lf 129205167055019) (lf 1008927826794610844) (lf 131956831289446) (lf 129205167055019)) (node (lf 1515577) (lf 7449960527) (lf 1515577) (lf 1515577)))) (node (node (node (lf 9799024774) (lf 33539064422427) (lf 4501537042520553046066) (lf 9799024774)) (node (lf 14161240211) (lf 15638012041) (lf 3260709) (lf 14161240211)) (node (lf 2147663886) (lf 9003002018649834406036) (lf 136351656640566) (lf 2147663886)) (node (lf 35737416622121) (lf 16242229475) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13624254603) (lf 1423171021246398492) (lf 2007253) (lf 13624254603)) (node (lf 5838921751) (lf 15906480269) (lf 3187075) (lf 5838921751)) (node (lf 106113677893785) (lf 66526963769369) (lf 133053792796736) (lf 106113677893785)) (node (lf 12550824083) (lf 136905372803303) (lf 12550824083) (lf 12550824083))) (node (node (lf 3154239499) (lf 576496490189815840) (lf 136905574121656) (lf 3154239499)) (node (lf 6789122479188201341064) (lf 132505178595529) (lf 95667712540696) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 9150593986187708924056) (lf 136353804124246) (lf 127005875364007)) (node (lf 2007189) (lf 129207784521898) (lf 2007189) (lf 2007189))) (node (node (lf 88520417992841) (lf 127008023060679) (lf 1007727) (lf 88520417992841)) (node (lf 51131384569883) (lf 133605092909203) (lf 136349911810076) (lf 51131384569883)) (node (lf 128655344124075) (lf 15034138830) (lf 133056611369066) (lf 128655344124075)) (node (lf 66524279136281) (lf 7449731119) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11208351879) (lf 549472143847866394) (lf 134156727894194) (lf 11208351879)) (node (lf 10537345173) (lf 128656686547147) (lf 3211577) (lf 10537345173)) (node (lf 4362346525) (lf 531472590289027094) (lf 123157785346106) (lf 4362346525)) (node (lf 132504104607919) (lf 4353927054535982596134) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11476885643) (lf 12685107357) (lf 8121147447) (lf 11476885643)) (node (lf 118207768879239) (lf 14027448523) (lf 100065222246416) (lf 118207768879239)) (node (lf 123708011454621) (lf 136904298930391) (lf 123159127523406) (lf 123708011454621)) (node (lf 133603213631667) (lf 136355549880550) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 106115490054304) (lf 8255332459) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 132506252353741) (lf 117657945423896) (lf 7969822190145161576584)) (node (lf 126455515504774) (lf 1567303803253391388) (lf 1966192) (lf 126455515504774)) (node (lf 531455546046693398) (lf 15906726093) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 6493974569610265067656) (lf 963883583378350214) (lf 8658034785) (lf 6493974569610265067656)) (node (lf 103914386186381) (lf 6241820755) (lf 128654538260526) (lf 103914386186381)) (node (lf 1433647) (lf 576514084792107040) (lf 136355683172466) (lf 1433647)) (node (lf 12953526455) (lf 4722875450107926020144) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 7305658333200028598407) (lf 103366643826842) (lf 204517216788564) (lf 7305658333200028598407)) (node (lf 1237015) (lf 6241787981) (lf 3227973) (lf 1237015)) (node (lf 6509830169) (lf 14430134423) (lf 136351925076026) (lf 6509830169)) (node (lf 131954281685166) (lf 128108608413863) (lf 131954281685166) (lf 131954281685166))) (node (node (lf 86321394720907) (lf 1581245) (lf 7986798679) (lf 86321394720907)) (node (lf 963853893275631750) (lf 936862535504150670) (lf 117657408552976) (lf 963853893275631750)) (node (lf 123708011454609) (lf 136904298930389) (lf 133054732320846) (lf 123708011454609)) (node (lf 1548467) (lf 1925227) (lf 1548467) (lf 1548467))) (node (node (lf 113811198697607) (lf 1679561) (lf 15906611389) (lf 113811198697607)) (node (lf 3959660571) (lf 123709085524113) (lf 131951596797976) (lf 3959660571)) (node (lf 1400875) (lf 123709890863261) (lf 128657893703776) (lf 1400875)) (node (lf 101167352135846) (lf 7584211047) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7674638256168252850312) (lf 5973286983) (lf 8657838145) (lf 7674638256168252850312)) (node (lf 121508719763613) (lf 14832804051) (lf 113261912113206) (lf 121508719763613)) (node (lf 97318524510375) (lf 15101305041) (lf 97318524510375) (lf 97318524510375)) (node (lf 136902151184567) (lf 132506789224625) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1138823) (lf 136902151184537) (lf 1990771) (lf 1138823)) (node (lf 12013723795) (lf 15638077641) (lf 3178789) (lf 12013723795)) (node (lf 8117414157133615890572) (lf 14564368533) (lf 128655075131446) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 194620672491619) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 1138699) (lf 35738222026797) (lf 2007283) (lf 1138699)) (node (lf 5838659603) (lf 15906513101) (lf 3285391) (lf 5838659603)) (node (lf 53330676293661) (lf 66526963769431) (lf 126456722931776) (lf 53330676293661)) (node (lf 12550856883) (lf 127008761233574) (lf 12550856883) (lf 12550856883))) (node (node (lf 1171471) (lf 576496490458316848) (lf 4722911483303528431672) (lf 1171471)) (node (lf 88520954929301) (lf 53331750363153) (lf 131951059927056) (lf 88520954929301)) (node (lf 1368103) (lf 136904298930329) (lf 128657222615126) (lf 1368103)) (node (lf 2007225) (lf 129758144512202) (lf 2007225) (lf 2007225))) (node (node (lf 1187857) (lf 56630687948871) (lf 1056891) (lf 1187857)) (node (lf 102265051635850) (lf 63227757764691) (lf 1277980) (lf 102265051635850)) (node (lf 129204361715851) (lf 1843415) (lf 133056342933606) (lf 129204361715851)) (node (lf 35737953558569) (lf 7449960495) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 9597689991) (lf 67624059232283) (lf 4501537041969656250418) (lf 9597689991)) (node (lf 14161436819) (lf 1663051) (lf 3309861) (lf 14161436819)) (node (lf 1318945) (lf 1761367) (lf 113262180548666) (lf 1318945)) (node (lf 35737416622097) (lf 16242262243) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 10403045515) (lf 12953559227) (lf 8121147507) (lf 10403045515)) (node (lf 100615582834835) (lf 1695823) (lf 3219847) (lf 100615582834835)) (node (lf 123705863938201) (lf 136903762043093) (lf 136352327729216) (lf 123705863938201)) (node (lf 16308986035) (lf 132506789404873) (lf 16308986035) (lf 16308986035))) (node (node (lf 3154239495) (lf 106115557105825) (lf 136905573990584) (lf 3154239495)) (node (lf 7969714099905612644488) (lf 132506252353743) (lf 100065759117336) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 1810525) (lf 1835104) (lf 127005338427527)) (node (lf 1098981675520901268) (lf 1941613) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 97317584773257) (lf 127008023109831) (lf 974959) (lf 97317584773257)) (node (lf 103914654638235) (lf 133055269994707) (lf 100067235512366) (lf 103914654638235)) (node (lf 128654538793098) (lf 1843297) (lf 136355146301546) (lf 128654538793098)) (node (lf 66524816023593) (lf 1974385) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 11208417415) (lf 103916399648939) (lf 134156727763122) (lf 11208417415)) (node (lf 117108525703317) (lf 113263389532298) (lf 3277117) (lf 117108525703317)) (node (lf 6509830173) (lf 14564384979) (lf 128655343566906) (lf 6509830173)) (node (lf 132503030849681) (lf 4353927054535982366758) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624369291) (lf 1548475) (lf 7986896999) (lf 13624369291)) (node (lf 118209782161559) (lf 14027448519) (lf 102264245534736) (lf 118209782161559)) (node (lf 106113677861009) (lf 136903762043081) (lf 126457662455886) (lf 106113677861009)) (node (lf 133602945163411) (lf 131957033582792) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 113809185431687) (lf 106115489988768) (lf 8255332411) (lf 113809185431687)) (node (lf 7969822190145161560200) (lf 123709085556881) (lf 1245208) (lf 7969822190145161560200)) (node (lf 126456052375686) (lf 15101305045) (lf 1982578) (lf 126456052375686)) (node (lf 531455546046595094) (lf 16175177933) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 7674566190327676371080) (lf 1035941177416278150) (lf 8658034753) (lf 7674566190327676371080)) (node (lf 121506572230797) (lf 7852433491) (lf 131953073193006) (lf 121506572230797)) (node (lf 495422350444281870) (lf 576514084792041504) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 12416639129) (lf 4722875450107657584688) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 84122371432583) (lf 103366643761306) (lf 16712114419) (lf 84122371432583)) (node (lf 3691192343) (lf 14027432139) (lf 3342661) (lf 3691192343)) (node (lf 4362346513) (lf 118211661586583) (lf 113262583201856) (lf 4362346513)) (node (lf 131953275027600) (lf 127008828350631) (lf 131953275027600) (lf 131953275027600))) (node (node (lf 112710479126669) (lf 12953559197) (lf 7986798647) (lf 112710479126669)) (node (lf 963870386017198226) (lf 1712209) (lf 1179664) (lf 963870386017198226)) (node (lf 1008894837687255184) (lf 123709622493337) (lf 136353267253326) (lf 1008894837687255184)) (node (lf 1466517) (lf 130307900334283) (lf 1466517) (lf 1466517))) (node (node (lf 783705509597364358) (lf 1745097) (lf 16376496348) (lf 783705509597364358)) (node (lf 102814874558611) (lf 132505178546321) (lf 133051108442136) (lf 102814874558611)) (node (lf 58827831894059) (lf 15101304989) (lf 131956428636256) (lf 58827831894059)) (node (lf 101167352135830) (lf 7584211023) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10134659219) (lf 14027399367) (lf 3162371) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 16443416787) (lf 117659958689846) (lf 6936696433977169445004)) (node (lf 97318524477583) (lf 15101304993) (lf 97318524477583) (lf 97318524477583)) (node (lf 136901614297241) (lf 132506990739664) (lf 136901614297241) (lf 136901614297241))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 67627817787443) (lf 1204359)) (node (lf 14161207443) (lf 15638143177) (lf 3195173) (lf 14161207443)) (node (lf 2147696662) (lf 16443482325) (lf 131953610063926) (lf 2147696662)) (node (lf 1450033) (lf 133606435250403) (lf 1450033) (lf 1450033))) (node (node (lf 2885902347) (lf 35738222026781) (lf 16712114389) (lf 2885902347)) (node (lf 3691175943) (lf 15906611405) (lf 3342709) (lf 3691175943)) (node (lf 53330676293657) (lf 53332287348761) (lf 128655746220096) (lf 53330676293657)) (node (lf 12282388627) (lf 1908841) (lf 12282388627) (lf 12282388627))) (node (node (lf 3154255887) (lf 576496490458316832) (lf 4722911483302723125304) (lf 3154255887)) (node (lf 101715631349911) (lf 62128917192721) (lf 136349106503696) (lf 101715631349911)) (node (lf 56628540203047) (lf 136903761928345) (lf 131955757547606) (lf 56628540203047)) (node (lf 1548437) (lf 129758144512170) (lf 1548437) (lf 1548437))) (node (node (lf 79724190736521) (lf 127007486189767) (lf 1056879) (lf 79724190736521)) (node (lf 102264984453258) (lf 63227757748243) (lf 123155772080156) (lf 102264984453258)) (node (lf 129205167022219) (lf 1843407) (lf 136354877866086) (lf 129205167022219)) (node (lf 35737953558553) (lf 7449927759) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13355786375) (lf 67623924883483) (lf 134706483716307) (lf 13355786375)) (node (lf 7748434236364146507923) (lf 129206509478091) (lf 3326245) (lf 7748434236364146507923)) (node (lf 2214830105) (lf 531473140380483606) (lf 117660227125306) (lf 2214830105)) (node (lf 62126769446959) (lf 1892455) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11476787339) (lf 106115557187741) (lf 8121147495) (lf 11476787339)) (node (lf 118207768879251) (lf 495439944778072078) (lf 83572547584016) (lf 118207768879251)) (node (lf 106113677893777) (lf 119311441764505) (lf 117661569302606) (lf 106113677893777)) (node (lf 16308920467) (lf 136904835915977) (lf 16308920467) (lf 16308920467))) (node (node (lf 5301985295) (lf 106115288670369) (lf 136904768684216) (lf 5301985295)) (node (lf 7969822190145161576596) (lf 123709085573265) (lf 105563317338136) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 53332555767837) (lf 1884262) (lf 127005875298439)) (node (lf 1499191) (lf 16175177963) (lf 1499191) (lf 1499191))) (node (node (lf 114910844559497) (lf 127007486173319) (lf 70376932425838) (lf 114910844559497)) (node (lf 121506840682651) (lf 117661972979858) (lf 1425454) (lf 121506840682651)) (node (lf 128655344099466) (lf 576514084792107088) (lf 133057014022256) (lf 128655344099466)) (node (lf 66524816023577) (lf 62129856716849) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13355901063) (lf 102816351084699) (lf 133605831098546) (lf 13355901063)) (node (lf 14295441557) (lf 128656552321162) (lf 3350935) (lf 14295441557)) (node (lf 2214797329) (lf 14564384967) (lf 131953878499386) (lf 2214797329)) (node (lf 132504104607889) (lf 128108608643271) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 13624500363) (lf 12685107357) (lf 7986896983) (lf 13624500363)) (node (lf 118209782145171) (lf 14027448463) (lf 105562780467216) (lf 118209782145171)) (node (lf 123705863905425) (lf 119311441666201) (lf 128656685744206) (lf 123705863905425)) (node (lf 133603213598867) (lf 136355080093896) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 113811198713999) (lf 106115221553312) (lf 8255266875) (lf 113811198713999)) (node (lf 1269787) (lf 132505178579089) (lf 123155503644696) (lf 1269787)) (node (lf 3825541159) (lf 123709890928797) (lf 2031736) (lf 3825541159)) (node (lf 531454995955236886) (lf 131957302051020) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 7674638247921714299016) (lf 1035945575462789254) (lf 8657969249) (lf 7674638247921714299016)) (node (lf 121506840682645) (lf 6241853525) (lf 136351119769646) (lf 121506840682645)) (node (lf 495422350444249102) (lf 576514084523606048) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 16711622839) (lf 132507057856689) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 110511187435657) (lf 846779546229620890) (lf 136905641320661) (lf 110511187435657)) (node (lf 5838675991) (lf 14832738507) (lf 3244381) (lf 5838675991)) (node (lf 6509830161) (lf 14430036119) (lf 117660629778496) (lf 6509830161)) (node (lf 131954281685136) (lf 127558852821190) (lf 131954281685136) (lf 131954281685136))) (node (node (lf 112159850864778) (lf 1548445) (lf 7986667575) (lf 112159850864778)) (node (lf 963870386017198214) (lf 62128917192783) (lf 123154966773776) (lf 963870386017198214)) (node (lf 1008911880453062800) (lf 136903762026649) (lf 1753174) (lf 1008911880453062800)) (node (lf 2007219) (lf 130307900334251) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414786698) (lf 1745101) (lf 16376496316) (lf 927837190414786698)) (node (lf 102814874558603) (lf 132506252353681) (lf 136349643374616) (lf 102814874558603)) (node (lf 10994736874783114616842) (lf 14832803997) (lf 136354475212896) (lf 10994736874783114616842)) (node (lf 101167352037526) (lf 7584210991) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403094675) (lf 14564270279) (lf 3293443) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 14295916693) (lf 1490998) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 15101272225) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953526425) (lf 132506990739632) (lf 12953526425) (lf 12953526425))))) (node (node (node (node (lf 1204363) (lf 33539064487963) (lf 67627683438643) (lf 1204363)) (node (lf 12013756563) (lf 14564270217) (lf 3227941) (lf 12013756563)) (node (lf 2147696654) (lf 14832803989) (lf 133053121708086) (lf 2147696654)) (node (lf 35737416622125) (lf 15705358563) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10403029131) (lf 35738221912093) (lf 2040053) (lf 10403029131)) (node (lf 5838659591) (lf 14832738445) (lf 3252619) (lf 5838659591)) (node (lf 88521223381137) (lf 66526426882073) (lf 131954281152576) (lf 88521223381137)) (node (lf 16308953267) (lf 66528037642343) (lf 16308953267) (lf 16308953267))) (node (node (lf 5301739535) (lf 576496490458251296) (lf 136905574121688) (lf 5301739535)) (node (lf 119307817394327) (lf 132505178595533) (lf 85772107743256) (lf 119307817394327)) (node (lf 100617059360903) (lf 8265118743802991411352) (lf 133055269191766) (lf 100617059360903)) (node (lf 2007229) (lf 129758144315562) (lf 2007229) (lf 2007229))) (node (node (lf 114908697059469) (lf 113812943986823) (lf 1007735) (lf 114908697059469)) (node (lf 1286173) (lf 133605092925651) (lf 128653330300956) (lf 1286173)) (node (lf 102266259726474) (lf 1761487) (lf 131957099724906) (lf 102266259726474)) (node (lf 66524816023607) (lf 7449927727) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 10134610055) (lf 549472143847866410) (lf 134156727894226) (lf 10134610055)) (node (lf 10268876947) (lf 129206509461643) (lf 3244331) (lf 10268876947)) (node (lf 2214830097) (lf 531473140380385302) (lf 1523770) (lf 2214830097)) (node (lf 106114751783057) (lf 4353927054535982596166) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13624270987) (lf 12953559227) (lf 8121147479) (lf 13624270987)) (node (lf 100615582834823) (lf 495439944778039310) (lf 85771570872336) (lf 100615582834823)) (node (lf 123705863938193) (lf 123709622509769) (lf 1687630) (lf 123705863938193)) (node (lf 102816619585683) (lf 136905372803273) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 106115490054320) (lf 1121530463204868280) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 132505178595473) (lf 113259898847256) (lf 7969822186296669536392)) (node (lf 100067236438150) (lf 53332555702301) (lf 1917034) (lf 100067236438150)) (node (lf 531455546046693414) (lf 132507057873101) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 114910844690577) (lf 127008023044231) (lf 8658034801) (lf 114910844690577)) (node (lf 86322065875085) (lf 133055269986450) (lf 123156980039726) (lf 86322065875085)) (node (lf 3288703019) (lf 436899747296051232) (lf 136355548954736) (lf 3288703019)) (node (lf 11511308765289750265880) (lf 4722875450107926216752) (lf 11511308765289750265880) (lf 11511308765289750265880)))) (node (node (node (lf 13356032135) (lf 103366643826858) (lf 2007157) (lf 13356032135)) (node (lf 954848893111279762) (lf 6241755211) (lf 3178821) (lf 954848893111279762)) (node (lf 4362346521) (lf 14564384919) (lf 133053390143546) (lf 4362346521)) (node (lf 105564995960976) (lf 128108608643239) (lf 105564995960976) (lf 105564995960976))) (node (node (lf 7453250302387237781643) (lf 12953559197) (lf 7986896951) (lf 7453250302387237781643)) (node (lf 118209782145159) (lf 13893165199) (lf 113259361976336) (lf 118209782145159)) (node (lf 123708011454617) (lf 136903762043033) (lf 131955220676686) (lf 123708011454617)) (node (lf 1515699) (lf 136355549880520) (lf 1515699) (lf 1515699))) (node (node (lf 113811198697611) (lf 178126521466952) (lf 16443613405) (lf 113811198697611)) (node (lf 1946378251) (lf 132506252353737) (lf 128653061865496) (lf 1946378251)) (node (lf 3825606697) (lf 15101305037) (lf 126458870415456) (lf 3825606697)) (node (lf 100617327796375) (lf 7584211051) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7674638256168252850316) (lf 5436416071) (lf 8657969217) (lf 7674638256168252850316)) (node (lf 103914654638221) (lf 14564368595) (lf 105565330604086) (lf 103914654638221)) (node (lf 495421800352890894) (lf 15101305049) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 106115288719513) (lf 132507057660081) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 109960827576454) (lf 102816283967642) (lf 16712114419) (lf 109960827576454)) (node (lf 47832447000599) (lf 15906480331) (lf 3318163) (lf 47832447000599)) (node (lf 6510092321) (lf 972895731106496662) (lf 1572928) (lf 6510092321)) (node (lf 1466419) (lf 127558852821158) (lf 1466419) (lf 1466419))) (node (node (lf 112160656171146) (lf 1581121) (lf 2039929) (lf 112160656171146)) (node (lf 963870385950048390) (lf 53331750412305) (lf 126453501706256) (lf 963870385950048390)) (node (lf 1008911880453030032) (lf 136904298930377) (lf 123159664394326) (lf 1008911880453030032)) (node (lf 1548473) (lf 130307900137643) (lf 1548473) (lf 1548473))) (node (node (lf 927837190414786694) (lf 14228750536) (lf 16376365244) (lf 927837190414786694)) (node (lf 85772310036618) (lf 8855446076609772716176) (lf 105563585773596) (lf 85772310036618)) (node (lf 102816082649227) (lf 14832738461) (lf 128658296356966) (lf 102816082649227)) (node (lf 100617260679318) (lf 7449960551) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013707411) (lf 15638012103) (lf 3326211) (lf 12013707411)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 123157516910646) (lf 8117414157133615939724)) (node (lf 96768768688270) (lf 1013430876934635680) (lf 96768768688270) (lf 96768768688270)) (node (lf 16711688377) (lf 132506990543024) (lf 16711688377) (lf 16711688377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ce1ec83db0a65 0x5ca2bac28104bd 0x62c1244577808a 0x156c19484d88af3) (w 0xe141ce457b8ade 0xcd619a825e8afb 0xe422bfc11f06e9 0x160e0ec85818286)) (q (w 0x60a2c0c58103bd 0x51c0ee458582c2 0x6341244587815e 0x91411284e28b13) (w 0x163622a850e8b17 0x163e216842f0a81 0x16461eb83df0ac1 0x163c2b284390a91))) (q (q (w 0x10bc21e85088b1f 0x152421884fa8b27 0x10c428045958b26 0x10ec2b24597885a) (w 0x5ca2cbc5970a12 0x46c25e459982b6 0x6d4004459b823e 0x14f4135854c8b3b)) (q (w 0x9fc1cc83b48b3f 0xe4e1d383928733 0xfea2d0c09b0211 0x5241cf45a3879a) (w 0x169e19b844c8b4b 0xf0a2d4c41b0825 0x11e428f45ab879a 0x37400445ad8a96)))) (q (q (q (w 0xd4c12f45af81b6 0xcb419a435786ae 0x16c60a4817c866b 0x3822d9c3650a5d) (w 0x842070c0e3000e 0x10f427b40e3833e 0xcdc22545b58a3a 0x124425584848b6f)) (q (w 0x120424644858282 0x106c22544818282 0x12461178218891b 0x12ae10c8031042d) (w 0x93a2dcc161078d 0x106c20845bb8322 0x16fe20d84468b7b 0x17062a283a90a81))) (q (q (w 0x170e23784750ab9 0x171629084710a55 0x171423c84730ab9 0x13fc23885088b8b) (w 0x16362c6854e8b8f 0x60a2e4c1490741 0x57c0c145cb8292 0x7be24281ee8b9b)) (q (w 0x12162ab84710ac9 0xffc1fe82830769 0xf7c1ec85668acb 0x10e421985468b9f) (w 0x156c238856e8873 0x6bc0ed45c38b86 0xa1420045d18156 0xf8c27945d38502))))) (q (q (q (q (w 0xf5c27844f38ace 0x1562278c4f307ba 0xb7a279c4ef07c6 0x8422eac25b04ba) (w 0x6140b945d78342 0x6fc10c45d984a6 0x56c0bb45db836e 0x11ee254847a8bbb)) (q (w 0x177e0a080010906 0x74a2f0c1e503a5 0x61412445e38286 0x7940f384dc8bcb) (w 0x14640ad84f48bcf 0x110e0f4844289eb 0xf222f4c2c904bd 0x9222f5c0310066))) (q (q (w 0xc141b045ed83ce 0x17c61e6845a8bdf 0x7a42f9c09b03a1 0x11840e3845a8beb) (w 0x17e611c845e8bef 0x91a2fdc3ab07f5 0x8bc22f45fd8442 0x14ae0f4852a8bff)) (q (w 0x97a300c2650739 0xcfc12f460385fe 0xfbe1d383ee867f 0x60a302c3b3088d) (w 0x6fc129460782c6 0x18260cd825584aa 0x95c000847b092d 0xb5e16b825e88f7)))) (q (q (q (w 0x87a24bc1b103bd 0x884230460b8362 0x183e180845a8c1b 0xdd213ec27d04e1) (w 0x6fc0ed4611858a 0x103a309c1b10432 0x8941234615860a 0x118c19283708c2f)) (q (w 0x13ac02284b08c33 0x13ae06a81048963 0x105230dc09d0209 0x6940ed461d8362) (w 0x18861c2840e8c3f 0x112a311c0d90c35 0x11cc1224625837e 0x18a61d484008c4f))) (q (q (w 0x97a315c12904a1 0xcfa19dc3410676 0xb4416b43398672 0x6f40e3821685a3) (w 0xcfe023810685af 0x41a1a0c0d90209 0x6c4208462d823e 0x18c611c82508c5f)) (q (w 0x112a319c0470211 0x8ec1284635836e 0x18e631a84128c6f 0x41231dc1fd0c61) (w 0xca41b8463d8152 0xe3e1d2838e8c7f 0x104a320c34b06e1 0x8b43154643834e)))))) (q (q (q (q (q (w 0x126e24d8256845b 0x112a322c23b0c55 0xc9c221464783f6 0x192609b82508887) (w 0x192e1b382750571 0x7640ed801302a1 0xdb615e836c82a3 0x117a326c08503b5)) (q (w 0x126412b46258c4a 0xe7c00b827084af 0x9b41d14499873a 0x19461db839c8c9f) (w 0x116a329c3a9088d 0x5c18f46558836 0x196604d81048caf 0x1172321c41f0c85))) (q (q (w 0x2a40e8465b8372 0xc2604983088cbb 0xf141e180350525 0xd4e1a9845a8527) (w 0xfea32fc35708b5 0x7b431346618752 0x19960f282488cc7 0x199e0ed801303b1)) (q (w 0x18422bfc4790afd 0x11e41b8461188ea 0x11f623e80008cd3 0x502000c47f0001) (w 0x121c0a0447f8906 0x121e24481408907 0x12820a0c48b0281 0x129c24144898952)))) (q (q (q (w 0x95e25382568907 0x11f2243c4a3090d 0x1254000447d893e 0x122e08686228003) (w 0xffa24ac11d067d 0xc40b5449f854a 0x86401880de8943 0x27e04f830c8947)) (q (w 0x1052253c2f90c29 0x912254c41105f6 0xf541a9461583da 0x29c051800086a7) (w 0x21417640018212 0x188e04582ec814f 0xffa335c14d03b9 0x7f412845e58bca))) (q (q (w 0x86425082168cdb 0x19c608b861a8cdf 0x422339c22f08c1 0x70c22f46758152) (w 0xf6c236467784a2 0x19ee00880088cf3 0x41a33ec22b0cd9 0x1144236467f821e)) (q (w 0x1a0e170830c8d03 0x117a342c45308d9 0x35431e4687837e 0x1a2e04c81048d13) (w 0xf0a346c1f70c55 0x48c334468f853a 0x1a461e685f68cd3 0x1a4e1e6834b0bed))))) (q (q (q (q (w 0x1a561ae835f04bd 0xb9c184469788c2 0xbfc30746998842 0x18ae0fe862a8c1f) (w 0xeac1ce469b8476 0x654129469d84d2 0x1a761c2869c8d3f 0x1a8613f827b07f5)) (q (w 0x1a8e1ff828307f9 0xf0a352c1f303b5 0xb9c20746a7870a 0x108c20846a98842) (w 0xe14356c1a70d57 0x95c24e83508d5f 0xe8c13f839e84af 0x1276117821a86a3))) (q (q (w 0xa4a358c1e10489 0x1a9e1c286a7053a 0x1ace10f81b90435 0xa0614082850b45) (w 0x1ad621181ab0821 0x103422e46b7870a 0x1ae606e821a881b 0x103414946bb82ca)) (q (w 0x1af604e8632881b 0x168c14983ab0711 0x6c40ec46bf879a 0x120c247815c8d83) (w 0x120e15e837282bb 0xf0a247c0d5020d 0xebc12f46c3879e 0xccc195825e8d8b)))) (q (q (q (w 0x1b1e1d6839c8657 0x1b261a2833d04bd 0x15d617f82a10ae9 0x1b2e21381f50891) (w 0x109c366c23308bd 0x1b460fa844a8d9f 0x8c4369c1a30431 0x1b5e21386528dab)) (q (w 0x109c36cc23d08bd 0x1b7621384468db7 0x1b4236fc1a303b5 0x2bc33546d1883e) (w 0x1b860d882188cd7 0x1b8e20f81ab0825 0x195422e823506c1 0x6fc22e46e58836))) (q (q (w 0x103c31184108dcf 0x1ba617d825e8c47 0x27a375c42504bd 0x35c000409f864a) (w 0x71c10c4001820e 0x3406740d7837a 0x17da006c275002a 0x1b0a13ac25f07a2)) (q (w 0xa0c32846c3851a 0x1bbe12d83608ddb 0x942378c12d04a1 0xe941d046f383f2) (w 0xb1e16385e88deb 0xf34140860f04bd 0x17a61d586008503 0x193a300c2010895))))))) (q (q (q (q (q (q (w 0x9b41d0460f829a 0xf4c2fb46f7829a 0x1bee214825e8df3 0x11b2132c2650d8d) (w 0x167410c46c78b1e 0x9d61ab82748b3b 0x112237ec4270895 0x15d422346ff884e)) (q (w 0x6842f9445b88b6 0x1c0e211845e8e03 0x1122382c42308b9 0xb141b94707838e) (w 0x4c04280088e13 0x1c360b183c68e17 0x1422387c15902e5 0xc841ba471183da))) (q (q (w 0x1c560b0821e8e27 0x5ca38bc32506e9 0x18fc2654719809a 0x1c6e0c682468c7f) (w 0xd561ac835504bd 0x53a1acc11d0c21 0x86a0a7c01102f6 0x6e422f42318462)) (q (w 0x103a38fc4130e3b 0xda180c30105ee 0x64c0bf440f82c6 0x1c8e0b0821a8e43) (w 0x5842dc83f702fd 0x1c9617b82ec87ef 0x602393c16d0305 0x6ac10b47298326)))) (q (q (q (w 0x1cb60da82188e57 0x40a397c47908d9 0x85a398c0ff00fa 0x5d2399c21b010e) (w 0x178c1d147358286 0x1cde04180088bc7 0x77239cc15f0d65 0xb3c25d473b8292)) (q (w 0x1cf60c6818b0aa2 0x117439fc2a506c1 0x634332474188be 0x1d160c681728e87) (w 0x196a3a3c3af07f5 0xcac311474987a2 0xc0420d84110e92 0xc0620d84110c6a))) (q (q (w 0x18d60268045096d 0xc323a4c04d0211 0x12d23a5c0a9087a 0x27a3a6c521023a) (w 0x464269409f887a 0x142c06c84e08e9f 0x5f4015867a8ea3 0x86c399867b82fe)) (q (w 0x51c05781de8ea7 0x1d5e15f83728eab 0xe8a3acc35104e1 0x6fc10b475b870a) (w 0x1d7e17c82ec8ebb 0x6dc3ae47618826 0xafc16285368ebb 0x155419484d2858b))))) (q (q (q (q (w 0x1d961e683fc8ec7 0x13123b3c14703bd 0x11723b4c53b057e 0xa941ea476b8836) (w 0x117c22e81610edb 0x1dc60e1875d0edf 0x3ec07e82a70079 0x8ac3ae8250854f)) (q (w 0x1dd60b083c88ee7 0x1cb639680890825 0x1db622e876d08bd 0x1dc6115877104a1) (w 0x52c0c047778322 0xb4c16c825e8ef3 0x3c009818085a7 0xd823bdc73705b3))) (q (q (w 0xc1434a82a106ae 0x112c14283b28efb 0xfca3c0c4490eff 0xc410c43f387ba) (w 0x1e0e0de81c705ae 0x1e161f3818d07dd 0x93a3c3c01d0195 0x11e41244789845e)) (q (w 0x11743be84608f17 0x1e361d483fc8efb 0x1e3e213823308b9 0x16ea3c8c3cd08b9) (w 0xb6c12f47938472 0x1e5e19587248f2b 0x11823ccc3850601 0xd2c230479b8d4e)))) (q (q (q (w 0x1e7e14183b68f3b 0x13523d0c1f10c61 0x1572193c323064e 0xc9e19384dd064a) (w 0x152429f832909a1 0x6f40ec4327864e 0x604016817c89bb 0x1e96154803c8f47)) (q (w 0x3f40818461004e 0x1ea608686588f4f 0xf1a1f9c47507e5 0x165423647ab8546) (w 0x1ebe04880d28f5b 0x1eba2ccc3e30b31 0xd1a3d8c6c90402 0x1d323d9c25904ba))) (q (q (w 0x2dc3b3459b8b36 0xcb619686988e9b 0x1e1234cc4750905 0x10f4221476788de) (w 0x19e623a86788887 0xdd230ac4710c29 0x11cc2f2478588e2 0x178e21885e28bcb)) (q (w 0x17602e800300bd 0x17e05d80050179 0x1cb205dc35d0659 0x11dc3a140bd836a) (w 0xcb61ee8744836b 0x185235fc2590d7d 0x11dc2c44125824a 0x1cb611c824e8c2b)))))) (q (q (q (q (q (w 0x1e8c0b6474383e2 0x7c412747b582fa 0x1ee60fa81da8f6f 0x1e023ddc00f03b9) (w 0x1ef60ee87818292 0xeda33dc0310cf5 0x188a1cfc39f06a2 0xd40b344a7894e)) (q (w 0x942311c3c50786 0xea422447bf83e2 0x1f0e0d281d88f83 0x1f1622481bd03b5) (w 0x37a3acc7590745 0x7c43c947c78102 0xc06f85da8f27 0xb2c09d47c9800a))) (q (q (w 0xaa401f42cb859e 0x1d602a8074807f 0x8623e5c02b0435 0xf3433947cd8102) (w 0x1f3e05981da8ce7 0x124a3e8c00501bd 0xcc06f4487890e 0x1d4a019c7330436)) (q (w 0xa3c1e4449382c2 0x48e09183728fa7 0x60a3eac1a3043d 0x6c410b47d780a2) (w 0x1b0400981da8fb3 0x4c36f47db8362 0x1f7e19383708fbb 0x1f860d181f503b1)))) (q (q (q (w 0xe823f1c1c30ed9 0x112a3f2c38704de 0x1eea3f3c42505fe 0x99c15c47bb8022) (w 0x9f618b827c84cf 0xe3a3f4c08103b5 0x5240ec426384c6 0x1fae1918370871f)) (q (w 0xc5c22681c30ca5 0x8cc10c46538752 0x1fbe1b3852e8fdb 0x1fc622e83f50891) (w 0x1fce1f383e30abd 0x41c3fac0d909c5 0x109c3f8824e8fef 0x106c22447f18472))) (q (q (w 0x175e22985d68ff3 0x11723fdc22f042d 0x7fc3f847fd845e 0x114c22885128fe3) (w 0x10ee21d85628fff 0x1346054809b09a1 0x20060d0843703a1 0xf2401c47108d9)) (q (w 0x201608180fd004e 0x1344265809d09f5 0x45408c84bc89a3 0xf8c0ad857689f7) (w 0x20261678400900f 0x912405c0a903a5 0x772406c1e5022e 0x2c400447dd8fba))))) (q (q (q (q (w 0x1f34004480f815a 0x76c00981c70f06 0x20460de81c303b2 0x11b2409c04d02e9) (w 0x114084481587ce 0x206616385a2902f 0x206e1f483e30a69 0x94a40ec19900ed)) (q (w 0x6c4209481f831e 0x208e05781dc9043 0x22327c14b0c9d 0x58c0bf40db81b6) (w 0x1c9e02c8726904b 0xf1a413c3430895 0x20ae1e78829851a 0x20b620a84a905d9))) (q (q (w 0x20be20f81ff0895 0x16ea418c1b704a1 0xe8a419c1b9036e 0x17f241ac181056e) (w 0x11cc2f645fd88f2 0x20e60088152906f 0x106241dc23d0e05 0x1b2422642f385e6)) (q (w 0x1094169837e8833 0x105c2f8483d8686 0x20fe20d845e882f 0x93a324c1fd0c91) (w 0xa9412f484183fa 0x9422e9c3ff0ba6 0x1340bb484383fe 0x211621282c682ef)))) (q (q (q (w 0x14b41e6866108b6 0xf741f485450b82 0xbcc205445b8a82 0x122425283830812) (w 0x150a179c47f0902 0x11f21c1c3e308b6 0xae2204c04b0092 0xb60b3802d072a)) (q (w 0x174a0b3c3cd07fd 0xb543ca440b85fe 0x7643d1877a88b7 0x1b9a23ec1490e76) (w 0xbe4053447f8386 0x69c211841303b6 0x12062158546814f 0x1fe441f82850d29))) (q (q (w 0x109c3bf4489891a 0xb6c2fd44a58d96 0x151e1e587668a87 0xb6e1d582db0801) (w 0x1a5a2e0c4270ed9 0x6fc0ec45438a86 0xf9c1c145d38372 0x1cec0db81de8707)) (q (w 0x109436245fb8292 0x16442e7855e884b 0x173e0f382448b23 0x14e62b483e10a71) (w 0x15c621784350ae1 0x17b234bc7a50201 0x57c35c46c58316 0x1b9e02284ba8d73)))))))) (q (q (q (q (q (q (q (w 0x1de23bdc67509f9 0x121c114477980b2 0x121e34c85048453 0x1dfe21e84350a0d) (w 0x1f5a3cac321061d 0x10f432e47a582c2 0x1f5e02c81828cbb 0x19d2423c3d70aa1)) (q (w 0x1fac2aa48498dce 0xf841eb85369097 0x12dc15e84c2909b 0x79c0e842c5858a) (w 0x1552428c0a9109f 0x3b410c48538646 0xa141a340f981f2 0x112c22482ff10ab))) (q (q (w 0x21661ee855090af 0x132e2f387110995 0x14ae2f3852b0999 0x11b22f3c30b09a1) (w 0x212427e47119036 0x1806213860090b7 0x1a54367485d8642 0x1daa42fc601068a)) (q (w 0x1e3a430c83f0e7e 0x180419e86cf0e7e 0x218e38d85508e7f 0x1cfa414c3d11051) (w 0x1fcc236473f90be 0x1a06340854e90bf 0x155427e88510a3d 0x6f422e48518b26)))) (q (q (q (w 0x1cfc4284865879a 0xf342a74851833e 0x1a02433c3e310b2 0x219c3088551079a) (w 0x15542a984bb0646 0xf1a340c57109da 0x68c4284869851e 0x21ae16785e490a3)) (q (w 0x147c433855103ce 0x21b61ee855509fa 0xc3c22282610de9 0x202c0a181450a9a) (w 0x147c054832303ce 0x1bd62c9855509fa 0x13b2405c1e70b11 0x1cfe39f85c50dea))) (q (q (w 0x24437c2330955 0x21c60f985d10cce 0x21c2434c16510d1 0x117239fc73f10a2) (w 0x156a428c2331022 0x13ce27983dd079a 0x85a39fc73f0a95 0x1cfc29e48718e1e)) (q (w 0x14da43ac36710e7 0xfa440d83dd079a 0x21e61f8855090ef 0x12da43dc2c506e5) (w 0x14da43ec53b0d8a 0x1f7243fc3e907ba 0x37a440c1fb015e 0x9cc18f48838056))))) (q (q (q (q (w 0x14056808904e7 0x21f428d40ad81be 0x65c3c6487d89f2 0x221e19b8600910b) (w 0x1d5c25d488990e6 0x95a445c4ed10fa 0xdd414b82f504f2 0xfa415f82ad055e)) (q (w 0x39c43e888b0976 0x13b4085813d0c6a 0x147213cc8751112 0x9e42e28479110e) (w 0x221c29f42798e7e 0x157214bc73f04f2 0x12f414b85c50d8a 0x42c13c852109fe))) (q (q (w 0x3a4083427989da 0x63402682470906 0xa5e443836881d3 0xbd61a7834d0935) (w 0x13a21a6c3cd0e09 0x13f42c481e701d2 0x117416a85ee81d3 0xd3e1e6816708c2)) (q (w 0x5ac10d873301bd 0x120c01185de8907 0x67c0e880a1014a 0x61c0c4834f0cde) (w 0x79c2188249030a 0x154427e84ed0aaa 0x171428f84ed01d2 0x15542e784fc8047)))) (q (q (q (w 0x171401182210a3e 0xda43f7854b0047 0x42c13c8127052e 0x68c3e740a190ea) (w 0x68c35240a583e6 0x284052887281d3 0x14f442d84ec8143 0xb3c33042798216)) (q (w 0xf9c43388590a9a 0x1cf40b38550852f 0x120e0548340869f 0x14f428784fd09c6) (w 0x42c13c81270937 0x36408342798142 0x177e40b84ba8a3b 0x168a2f7c6c90c01))) (q (q (w 0x1b161d487c1108a 0x7ba39fc0a10a1d 0x9240ba822702aa 0xea42a64155848e) (w 0x13020f7c3e710b2 0x89e26184bf0d8a 0xf9c43388850a99 0x1a1225fc4ed10b2)) (q (w 0x12242a946c5886a 0x7ec12382210d8a 0x21160c584ba8d8b 0x42c09e84bf0d8a) (w 0x1cfc13c853d09da 0xa5e14b84ec897f 0x59c0a8858d01c5 0x63439e85510c52)))))) (q (q (q (q (q (w 0x36412384ed030a 0x49c071c4e3044a 0x7ec050810b097e 0x12fe1b4873f04f2) (w 0x65c0ec83970ec9 0x8f422e81bd0c46 0x219c2a6854f03e6 0x1b161f183e710b2)) (q (w 0x2842768279027a 0xc8c349866890e7 0x155427188590a9e 0x49c43ac4ed07c6) (w 0x21ce29e84bf10e6 0xf3443ec58d08d9 0x212c1a58461110b 0x91c2aa842f0442))) (q (q (w 0x12ec19186110aa2 0x138a308c8450aaa 0x22141ff46178c2e 0x155439e8551085e) (w 0x185c39ec18d030a 0x1cfc4398611024e 0x28429e84ed0216 0x41a25fc54b097e)) (q (w 0x12fc1b446118416 0x5441e9865a897f 0x109c30087c10d92 0x11dc2ad85c503f6) (w 0x147c13c84bf08f2 0x12fe39a81dc84f3 0x5ca30bc3e90fdd 0x11e408382470412)))) (q (q (q (w 0x143c30b84bb0316 0x13b41b386350216 0x8262a582790142 0x185e3fb804d0fdd) (w 0x284276810b0a1e 0x147c104812704f2 0x1b9c08f877a8143 0xaec2d1420989da)) (q (w 0x7ec22683210afe 0x21640f7854f0412 0x7be27683e30a7a 0xa9a13cc11f0c79) (w 0x35411a86bb0122 0x11425c84c104f2 0x9e627683e30962 0x13b41c1811f0ce9))) (q (q (w 0x2213cc27909fa 0x6c43ed82a78956 0x13b4022862c8707 0x1b4c08f85fc8963) (w 0x89c0c584b101aa 0xf9c1f1827903f6 0x89e27680a107ba 0x9e629e80a909f9)) (q (w 0x3540b981590461 0x11408f81070316 0x22118c4ed0976 0x89c11844b19102) (w 0x47c13c85de844f 0x212c340879c8463 0x17441c1811f08f2 0x11e411a824903c2))))) (q (q (q (q (w 0x13b40c58231023e 0xda411384bb0a7a 0x826104853c844f 0x30427181ef02a9) (w 0x62c0e6811f08f2 0x30621f84ed008a 0x15fc161800105e9 0x138c2aa884b0646)) (q (w 0x13b4022811f08f2 0x2082000c0c10a7a 0x11620d848d0e4a 0x89c10480010975) (w 0x3061a586ce8003 0x47c23c885d06e1 0x6ac33740c18182 0x123419e886082ab))) (q (q (w 0x82608f878a83df 0x89e27684790de9 0x14f2118c3cd10d5 0x12c2060c0c1044e) (w 0x1b540fd85d101ba 0x89e3ed800881bb 0x154a14bc2970001 0xbd639782c3886a)) (q (w 0xe0e2a784510aa5 0x37c43483d10bdd 0xbd2258c1fb0ba2 0x1f52258c4b10706) (w 0x7ec2e8800902ca 0x12c417a83831102 0x37414b80450a7a 0x11606081fb0ba2)))) (q (q (q (w 0x1ca06ec0af0011 0xc8407783750576 0x11b2039c0d10192 0x1ca077c4790ae2) (w 0x16bc00d80af00a6 0x1b5408f847903e6 0xa5e00187d080e7 0xbd606f81a310dd)) (q (w 0x12c60d780ab0d49 0x4060807305ea 0x6ec06440738142 0xbd600d80af0cce) (w 0x1fb225cc5d10011 0x219c434457f8362 0x12e61f184b90a9e 0x218a077c38301dd))) (q (q (w 0x5941e6821b0442 0x15fc29e80ef10d2 0x174417a84b90012 0x7cc08f847909da) (w 0x4050804500e6 0x112a000c3690182 0x1ec4364801d0dd6 0x1141af845e808b)) (q (w 0x1161008427047a 0xd7c048823d0f4d 0x11605080450bde 0x4022811f0935) (w 0x11e4071850e80e7 0x1cc1b481fb023e 0x216a022c001008a 0x47c276853d10da))))))) (q (q (q (q (q (q (w 0x11e42f6855480e7 0xd3c2c640a1823e 0x2840c2818d0e5e 0x1654276807309fa) (w 0x1b14276407386d2 0x153411e85428143 0x2841f3886710b2 0x114039887509da)) (q (w 0x15aa039c0010a7a 0x10bc39740a189ea 0x82c08f81048183 0x28c204810681c7) (w 0x1e2c0f5814101c6 0x91c08f82230416 0x13b408f84790182 0x155427684790e7a))) (q (q (w 0x11429e80730a1e 0x47c30840018002 0x60008368808b 0x2ec12f4073910e) (w 0x1ce03985548147 0x82205dc4310e5d 0x39c11440c183ce 0x61c102811f0046)) (q (w 0x3040c4818b0976 0x10fc27687ef09fa 0x13f42e7800100e6 0x294039811f08f2) (w 0x69c3e740238002 0xfa405d40a583e6 0x11205dc7ef09fa 0x13f42e787ef009a)))) (q (q (q (w 0x2ec08f84790a1e 0xfa439740bb89da 0x10ac05285528183 0x2ec27687ef0182) (w 0x1ce000802300e6 0x11a40b9820d020d 0x185c16a80a28177 0x62c0b386a30976)) (q (w 0x15441e680bb030a 0x154c02680450e36 0x163428784530fde 0x47c000802300e6) (w 0x62a584ed08f2 0x862011c4731015 0x171423640458d12 0x28e137831e80e7))) (q (q (w 0x59c35182330ef9 0x1e6c29940bb879a 0x3061f483e710ee 0x117422f83bd094d) (w 0x15c4240854881c7 0xe1c0a6800881df 0x61e100848c8283 0x14ea0c4c3230889)) (q (w 0x158a0f5c4f903ce 0x82621c8541086a 0x1042106c1850485 0x22410c4229836e) (w 0x147a121c415105a 0xb8c23d40018002 0xbd608984de85c7 0xd3e21b84330a01))))) (q (q (q (q (w 0xd3e1a7843b0a0d 0x1ffc28b84550ad1 0x1fc423a85508813 0x10e62388554882b) (w 0x10e20bac63502e9 0x10242364415882a 0x11b421b84fc8877 0x13b440d854f08a2)) (q (w 0x1fc42a844518aa6 0x420a845088ab 0xd141d944158a96 0x80c3f8848d0ff2) (w 0x13b440d887c88a3 0x420a84510b2e 0x13408987f688f7 0x143c240c52f09c6))) (q (q (w 0x14ec27a81768973 0x11c42e381450ad6 0x4228847b090a 0x5de20a84ed1036) (w 0x28a228c2390001 0x104c0d680090162 0xa4419a803705ce 0x1174152804106c2)) (q (w 0x4a40b4842308be 0x384228863b0266 0x4cc02e87110b2a 0x43f8863b0252) (w 0x28e0bb841509da 0x5de00084510cd9 0x10c62aa843109f9 0x1c4c246447b8e22)))) (q (q (q (w 0x4cc162847b0406 0x405181770216 0x12ba051c41509da 0x28a0bbc113023a) (w 0x147427440a38b1a 0x8e43b6447b8a32 0x13b431a847a890b 0x42c094813308aa)) (q (w 0x28c23a84710c76 0x8bc0aa40a38002 0x420a80a308ab 0x6e40e384108147) (w 0x13a62ca887c88f7 0x13d618c83130199 0x159a280c0d9067d 0x14720adc51502b6))) (q (q (w 0x4a409984e50c6a 0x4288863b0216 0x1052051c0a309da 0x28e00080a308aa) (w 0x130427380d90929 0x1cb220ac5130a6a 0x115600080a303ee 0x29e21180a708bd)) (q (w 0x195c00444c181de 0xd8401b82ff05f2 0x117415280410522 0x7740d281bd08be) (w 0xde05987cf01c2 0x10623885990a31 0x130423680a70811 0x92c0b48041006e)))))) (q (q (q (q (q (w 0x1fc420a8455030a 0x18d40fb86451036 0x28c31d813300ba 0x93a01bc00109da) (w 0xdc22880418336 0x40fb863b0266 0x2cc1b440378146 0x8bc0d1866e814f)) (q (w 0x18d405384be8167 0x1e2412881850266 0x7dc276881b045e 0xde01b80010146) (w 0x42c094850109c9 0x4cc33e40a3897a 0xde01b854a814f 0x19fa0b4c6310001))) (q (q (w 0x44c34c40d981b2 0x105608983408523 0x427681290971 0x28c288412982d2) (w 0x5a409981290a62 0x21fc23640a38002 0x40fe80a28253 0xebc05682188147)) (q (w 0x8ac0de87830752 0xda42db85a7066e 0x11c43b440ad845a 0x33c190837106de) (w 0x37c12c87cd003e 0x42c10c829706c2 0x1e0c21481c9037a 0x1174128834b0a96)))) (q (q (q (w 0x29c11783cd08c2 0xdc05180ad045a 0xde00081fd0002 0x94412781330335) (w 0x28c000822f015b 0xde00081fd006e 0x153a051c10f09c9 0xd9c274416987c6)) (q (w 0x15ac40384c48457 0x8aa116c4710a32 0x6140ca822d02d2 0x1fc422884ed1082) (w 0x5a62a580370002 0x80c2ca85c308d9 0x1eb2115c58d0c8a 0x7bc3bf422d8406))) (q (q (w 0xd9c116846d0b26 0x7be2788001006e 0x4cc0c285770985 0x56c1018251049e) (w 0x8ac0f784750b86 0xd9c29e800109da 0x13c422880370b1a 0x20aa0adc54b02d2)) (q (w 0xd841c4828d005a 0x168c311869b0846 0x118422e8305058e 0x56c016c3cd0472) (w 0x21220adc0370002 0x5a627e84bb023a 0x56c22881fd0159 0x29c0b440ad8002))))) (q (q (q (q (w 0x14f400080ad09da 0x29e2a5803706ce 0x21f2056c4230ed9 0xd9c11c84c1005a) (w 0xdc05381f70fe2 0x2bc153415b8002 0x56c2e880e90346 0x405381f70472)) (q (w 0x56e00087f10872 0x5a610c84ab01bd 0x8e401688650ba2 0xf8c2a781f70c8a) (w 0x29c01b84ed02b6 0x94409980410002 0x405381f70472 0x215c22f40018a96))) (q (q (w 0x133201bc427005b 0x154a053c11f0232 0x1efa0adc50f08a6 0x2742ef41ef825a) (w 0x8ec29e81ef03ef 0xdac0b8800109a6 0x42c3df41ef86ce 0x7be11d81ef0407)) (q (w 0x14f201bc239006d 0x143a115c555085e 0x134a116c4e3082a 0x8b629e822d013a) (w 0x86425587c703b5 0x8bc0f8828d8346 0xd9c0b88001045a 0x4ea0f7c36b03de)))) (q (q (q (w 0x8b6128824f032a 0x14ea0f7c1ef0a3d 0x12e2153c4cf0652 0x12e2146c1f1051a) (w 0xe72146c28d045e 0x76c0a8838b063a 0x1a441fa81bd0846 0x12b20a8c46108be)) (q (w 0xa9c15f84c50652 0x102215fc37106e6 0x108c260846d0166 0xd2c22f869102a2) (w 0x40cd87f1057e 0x944096836b02e2 0xa340f8823b049e 0x150c1a582be8167))) (q (q (w 0x21dc29986910fe2 0xf9c1f4881b10fe 0xdac0b880010166 0x8ec101828d0476) (w 0x2ce0f7851f051a 0x142a0a8c1f50df9 0x14b20f7c50d06ce 0x1d4430d42038fde)) (q (w 0xa54133428d899e 0xc7634c8550857f 0xdcc15382bd0af5 0x12b2153c36b06e2) (w 0x1bc208ec11d0232 0xf3431143298476 0xdce007849686df 0x1056215842d0ac5))))))))) (q (q (q (q (q (q (q (q (w 0x11460a1804d0bb9 0x9f2229c5770989 0x2ac30f427d802a 0x12b61a084e288ab) (w 0x179a25cc23f0165 0x13cc27741cd839a 0x13060fa87c4897f 0xfba261c0830f99)) (q (w 0x46c40b43ef88de 0x306060881a898b 0xd4a1f7c3d907dd 0x66c3db43538842) (w 0x122c27244e98472 0x12ec08a84d28917 0xd060868340822b 0x15cc2b083e50a6d))) (q (q (w 0x13c604180b889df 0x13ce2ab83e50a61 0x28e0bb80a30979 0x14062a683df0a9d) (w 0x18da1f7c18507dd 0xf84299450783e2 0x1514191855a8a1b 0x13c41245178ade)) (q (w 0x14ce0f686148a33 0x15060af82330fb1 0x150e08985af09bd 0x20b22a2c70f043d) (w 0x56419645498362 0x16443e984ee865b 0xb9e17384128ac7 0x87e0b081af043d)))) (q (q (q (w 0x11b41ba83ed0491 0xbd608f82f487db 0x148a2b4c11f0a35 0x47c2a14523823e) (w 0x15c608f851e8a87 0x222b9c1bb0201 0x22c326421f843e 0x15ee0de871c8117)) (q (w 0x14d2286c50d0abd 0x143628683df07ca 0xb8a09fc13f1009 0x51c39342e385ca) (w 0x157e0b5875c85cb 0x15fe12c83d10cbd 0x922173c42105cd 0x70406844218996))) (q (q (w 0xf3414940cb8196 0x21341ed856681a3 0x46c08884ae8383 0x47427d84d4895f) (w 0x13ee2b48530823b 0x13522b3c11f0a49 0x4442714569822e 0x137c08684cc8b2f)) (q (w 0x131e08b84c6899b 0x149628d83e10a49 0x16662a783e10a5d 0x127a2d1c5710a95) (w 0x70429a449f8542 0x46434c41c1909a 0x444263453589a6 0x15862168560898f))))) (q (q (q (q (w 0x152c2d3c76306e1 0x148408884e48b5f 0x1ac439d45b785ea 0x15862b0856e8b8f) (w 0x134c23680a50861 0x16342718225024a 0xd8c2a58555040a 0x200a052c54f07c2)) (q (w 0x152c2aa82050b1a 0x15be2a783e106c6 0x17241d0845109d9 0xeac18e445187c2) (w 0x10b42a6826908a2 0x29434a856f0862 0x147c2a5854f0ae2 0xd8c2e2852f0aaa))) (q (q (w 0xf3435140a58696 0xa94354836088a3 0x152a2e4c6a7070a 0x96437745cf86c6) (w 0x1ce1b580728bbb 0x15922efc31d0a5d 0x418e83cd0326 0x49419f84d30976)) (q (w 0x147c27182250fea 0x17241a5852f0aaa 0x33c153412586d6 0x6dc14483190376) (w 0x115c2be86210822 0x1a9c1c2869d04d2 0x97c1b585c50696 0x173c092835f06ba)))) (q (q (q (w 0xf940394269814a 0x1ce2aa854d085a 0x614082820b048d 0xc7c11e840c8513) (w 0x114435082890132 0x147c039831d079a 0xd7412f82690a5e 0xdac2e2812506be)) (q (w 0x1ce052834b0b9e 0x173a052c04f0011 0x1ce03981258ae2 0xc64134c1b70b51) (w 0xbe40df87408513 0xd8c1148395063e 0x1234144841b088e 0x8a61c382288513))) (q (q (w 0xa2620d848d0512 0xa2434a83ad0451 0x1cc20d8447091a 0x18141e6847e8453) (w 0x106c24685dd0b92 0x177c2a5428986c6 0xcfe053854a863f 0x1a541d78601063e)) (q (w 0x111c1b182290512 0x1ce1a580730836 0x1542114c4390a95 0xb9a144c55508de) (w 0x64424f83611066 0x12042a5431f86c6 0x1cc1b1831f09da 0x138c1488550863f)))))) (q (q (q (q (q (w 0xd2c148c52f0a96 0x15ba18fc31f06c6 0x4721cac52f0862 0x170c153810b103e) (w 0x103611d869b0a96 0x154420680010a69 0xe541a6852f0a96 0x1cc1a5831f0476)) (q (w 0x8a425c431f86c6 0xd363c984ed0a96 0x1cc1a5829106c6 0x1ca148c31f06c6) (w 0xd3618f8363069a 0x152c2a8876306d9 0x1a341a685c30a5e 0xd8c18f82910476))) (q (q (w 0x1cc41780730696 0xa46197835680e7 0xdc218fc1e70bc9 0x11c4190834b0226) (w 0xa4427185550a96 0x4642d7411380e6 0x134c2aa854b08e2 0xd2c089835f066a)) (q (w 0xdc2089c0730522 0xc8427181210b5a 0x134c198854b0696 0xa460398113066e) (w 0x48414887f10639 0x14bc2a584d309c6 0x44c19b83310696 0x44c199869500e6)))) (q (q (q (w 0x131c266407380e6 0x48635c859c8227 0x125a148c1850841 0x36a18ec14d016e) (w 0xcbe3ec86e10062 0x9be137814b0745 0x36e35c80db0241 0x486152829d0b71)) (q (w 0xa7617c83051041 0xcce0c681451025 0x143a1a6c2f90dc5 0xa942f2407380e6) (w 0x6ac173436d8542 0x79c1b6439586c2 0x16dc2aa851f072a 0x48a1b6c36300e6))) (q (q (w 0x138c2a8854b057a 0x14bc28f85c50696 0x48e27e836d06c6 0x14da1b6c3630b91) (w 0x13fa206c1eb0c2a 0x8c2ad4421890e 0xccc2ad40238aba 0xeac05643338aae)) (q (w 0x36c0a5826f0fca 0xb6c25d40db846a 0x132c12481850316 0x9bc153802284df) (w 0x142431f84fe8047 0x36c27680010046 0xe1c35a40238b8a 0xd6c34a802304df))))) (q (q (q (q (w 0x8e1a580730246 0x15a206dc0db04dd 0x36c000826f823e 0x1cc34a835b0046) (w 0x58439540238246 0x61433242db846a 0x13e420684cf08a2 0xa461488450881b)) (q (w 0xa4421082a70665 0x1adc13780c1081a 0x8c16d84ed0002 0x1a541ad85c50696) (w 0x147c0918073046a 0x8bc25187fa8047 0x93424f83948183 0x552091c22f045a))) (q (q (w 0x8bc09182530322 0x8c11780ad06c6 0x7f42dd412380e6 0x2b4126c22f045b) (w 0x8c11781230002 0x1a52091c36300e6 0x554039812301b6 0x36e0398023045e)) (q (w 0x584091c1ab0ff5 0xba4261827282ab 0x8640608349052e 0x17740d5822f05ce) (w 0xdb40aa800106c6 0x36c1b180730046 0x1ad41de847e82ab 0x1fec07c825104df)))) (q (q (q (w 0x36c0aa81ab045e 0x1d02011c0730046 0xd8c20d834d0466 0x16a206dc02300e6) (w 0xebc1ea40f98626 0x55620d832b088e 0x55418083bd0eb9 0x8d434a835f0912)) (q (w 0xd7c1ae835b0dca 0x8e039802301b6 0x36e37080310fb1 0x5561b082a510a1) (w 0x8c039829d06c6 0x36c3a6816a84e7 0x9cc11a832f0fb2 0x9ce01180730362))) (q (q (w 0xd8c011829d02a9 0x1f6413787da82ab 0x1cc0aa8235065e 0x15aa011c02304e6) (w 0x22039c53b07c2 0x2d60ef874d016a 0x5560d1875d03b5 0x9be20e82f90c71)) (q (w 0x9ce22383af06ad 0x5fa148c7f70a1d 0x4220bec17d1072 0xef422e429d8086) (w 0x112c1d786e8854f 0x13415742db889a 0xc063e7813a855f 0xcbe0fa84dd0f81))))))) (q (q (q (q (q (q (w 0xcce00180070171 0x19ea0efc1a303bd 0xcec1bf4349800e 0x21440ad434d826a) (w 0xdb60a3858486bb 0xe563eb80570011 0x1482206c1490745 0x109c31240b38166)) (q (w 0x109c23f844a883b 0x10b623985548843 0x116421cc3390839 0x16b428f842d07a6) (w 0x17dc1bb8420888f 0x111c2d6851f085a 0xde43a38356888f 0x115c139444d88c2))) (q (q (w 0x11341e983390872 0x147c2d6842d088e 0x9ce28f84770aa2 0x10b625e88070ab1) (w 0xa7221cc1c309b9 0x19bc0c084d10226 0xfd43e4815306ce 0x1b3c3c78695079a)) (q (w 0x6dc30086dd075e 0x109c22581f5037e 0xa7642f84ec8303 0xfd41a782730f6a) (w 0x54c0c083cd0812 0x1b74213844b03ea 0x9cc0be829c82a7 0x5b4213844b03ea)))) (q (q (q (w 0x9cc236429d8302 0x54c001829c888f 0x56c21083cd07ea 0x112c0c081f5069e) (w 0x1d020a9c6dd084e 0x20fc137869506ae 0x109c22581bf02a6 0x54e36b86dd075e)) (q (w 0x15620c0c4ad0a1d 0xf343be426f87be 0xd3e3f98446853b 0x19920a9c1530a5d) (w 0x9ec1ce43af822e 0x7ac28d427b8932 0xdec1be841c83d7 0xce21bec2390de6))) (q (q (w 0x13b219cc44b0afe 0x89a094c1610252 0x104a113c1b10fd2 0x141a0e3c1c70372) (w 0x4dc31d44218262 0x11660b082d6889b 0x1e21ffc2cf07fd 0xd32239c0510036)) (q (w 0x1e4154801d06aa 0x3cc2ed42a980ee 0xec19d834d0f5e 0xd560df870681e7) (w 0x90a23bc001068d 0xeba121c1ab08f6 0x52c3eb4481831a 0x8cc16b845c8297))))) (q (q (q (q (w 0xe641598400890f 0xe66364844e8567 0x113e0b083cd090d 0x1282243c1e70c4d) (w 0x11fc3ae85db079a 0x104c05e875e8913 0x6ac3b044998bfe 0x128622f849f817a)) (q (w 0x128e139858b0a3d 0x111a083c10b020d 0x164423644ad847e 0x1c2c1c3861c897b) (w 0x57c0b086c10292 0x13362cb851e898f 0x128a26ec279061d 0x54a251c50f099a))) (q (q (w 0x58c1e444f98502 0x11a40b944ff851e 0x146e093878682e7 0x134a290c1bd0ff9) (w 0xb5c22f41b5836a 0x14de11984928a6b 0x113e0ad844f0705 0x14d229dc23f0ae1)) (q (w 0x152c2cb823506b6 0x56c1c181610a76 0x14ec3b9851e8a77 0x56c1c181610216) (w 0xd2c384854a8a77 0x63c25d857b0c92 0x1fec12684930aa2 0x6740b08463045e)))) (q (q (q (w 0xe0c249844f0a76 0x34a031c06302b6 0x4d41ab833b003a 0x49c34580c8833b) (w 0x93606a85dd003a 0xbfc06a868b019d 0x6ec0ce824d04be 0x48429d87230eba)) (q (w 0x85c03184bb0af6 0x113e0ad838302c2 0x113c035868b0199 0x674126825f05fe) (w 0x15ec3ae81bb0242 0x85c06a80630976 0x14ec0b084930e46 0x56c119815b0706))) (q (q (w 0x486119815a80c7 0x6762d081a309f9 0xac00487a5022a 0x18c269804302f6) (w 0x1ccc10b87230926 0x56c1c181610242 0x13f40f281ce822b 0x4542c281430346)) (q (w 0x119c0908217033e 0x134c0ad838302c2 0xdec09d411580c6 0x12742bd80ed031e) (w 0x124c3fd81910ee2 0x45428f8161045e 0x18e1c1815b00c6 0x672043c0871105)))))) (q (q (q (q (q (w 0xf340cd4115821a 0x944099819d8a42 0x45426981fd0f12 0x56c117804300c6) (w 0x13f208ac4e30706 0x4242a5809b0972 0x20c4231810b0262 0x18c276862b09a6)) (q (w 0x10c08a815b045e 0x86406a8106822b 0x11a42ec815b045e 0x564021806309da) (w 0x4540ad87fb045e 0x15c42d9854a820f 0x13b403082ab0c2a 0x456083851f00c6))) (q (q (w 0x220e7c6150aa1 0xae015824d8f76 0xbc1e383cd10c5 0x8d42cb87bb0012) (w 0x118c015821b0442 0x147c03184ed0706 0x6dc0ad81af020e 0x6bc0b2824c8057)) (q (w 0x56c1c181b70056 0x12ec1ac854a8057 0x86a017c1270256 0x33c190802f010e) (w 0x56c2d084d30192 0x6e427e81b70086 0x2c007802b0376 0xbe0f285f28017)))) (q (q (q (w 0x32406682870c05 0x2c3e58008810f 0x6dc0ad80870216 0x119c27e802f09a6) (w 0x1e442a881bb033e 0xf442bd81070a3e 0xac0dc81bd08ba 0x213c2aa400b8706)) (q (w 0x3c05f83350896 0x11741e8800b0132 0xbc26981b70706 0x147c0cf846709fa) (w 0xac0de81b9020e 0x33c03480cc8017 0x15540f3811480d3 0x1a414086c90aa2))) (q (q (w 0x1fc02d80611052 0x2c00280070106 0xe0c233802f09a6 0x67c083851f00c6) (w 0x2e01584fd036e 0x6f43c887450aa1 0x11a400581590426 0x18c276838302b6)) (q (w 0x2e083851f0086 0x10c031817309d9 0x564247821c8057 0x63400580430056) (w 0x18c27681070a3e 0x3ca015c15b0466 0xd6c081806700ca 0x134c25d854b0122))))) (q (q (q (q (w 0x133408b811b0ae2 0x56c119802b0216 0x21c2015c1070a3e 0xb1c02e402f88d2) (w 0x614017405b88b6 0x1e44182805b02ce 0x13b40ad812108c2 0xf34005804300c6)) (q (w 0x2e1c1802b0aa2 0x634234848f0a89 0x15c41b2854a8057 0xf2c1e68878805f) (w 0x118c156828b078e 0x162202dc38308d2 0x1014221405d88c6 0x1960e8806188c6))) (q (q (w 0x19e23181190b4d 0xd8c29e80610cb9 0x15541a580670a96 0x8bc0e181ff08be) (w 0x7f4269855303c2 0x1860f884fd02b6 0x1343f780650a79 0x119c04d81e90212)) (q (w 0x42c03184ed0aa6 0x56c117806104a2 0x4cc2bb84ba80cb 0x13b4234806509a6) (w 0x1e240c2815900c6 0x56c117806104a2 0x1f9c3a0406589fa 0x109c36783290272)))) (q (q (q (w 0x1942aa87f10336 0x184128878900c6 0x1b7a032c15b045e 0x4e425d88170132) (w 0x42c03284b90a96 0x13b4231806104a2 0x1960ad822f00c6 0x85c031819d0705)) (q (w 0x19e0ad822f00ca 0x138c26987a909f9 0x19c19481330346 0x354030878904a2) (w 0x8bc03282170436 0x1e440cc406182b6 0x19e10b8065837a 0xe0c031806100c9))) (q (q (w 0x15c41ad854a80cb 0x18f429e407f899a 0x14ba041c02f06ce 0x13b423480830e32) (w 0x61427e806100c6 0x564032821901aa 0x56c031806100ce 0xaf402d40658706)) (q (w 0x16e03184ed009a 0x88411a8597048d 0x56c231818500ca 0x1bfa032c0610a3e) (w 0xf441cc40678402 0x20e100878f084e 0x1544240806709a5 0x18c27680650eca)))))))) (q (q (q (q (q (q (q (w 0x13f4030851f08c6 0x26c2f040678706 0x101c1c8408788ce 0x514233846903aa) (w 0x9e41b180008137 0xe9404384d30136 0x514030851f00ce 0x154c27e806309da)) (q (w 0x51423381d280cf 0x147c0f3806309da 0x15e2043c4fd00c2 0xffc149409b88c6) (w 0x73c1e6816705aa 0x4940f3809b0976 0x19c2aa808704f2 0x13b41c1838d0712))) (q (q (w 0x13f4030851f00c6 0x40da406780ca 0x13f428f806309da 0x21e030857106d6) (w 0xd8c2d982790e91 0x26e2a5806309da 0x1bb413d40f3810e 0xbc15483bd107a)) (q (w 0x118429a845f024a 0x1fc11a84d30976 0x42c26681170236 0x18428f800b02b6) (w 0x15341f5838300ca 0x3cc043854b00ce 0x1144090877c8017 0x1544017c3cd02ce)))) (q (q (q (w 0x2e03283830016 0xbe032802f0705 0x2c13084690725 0x119c03184ed028a) (w 0x19627e802f0aa2 0xe0c0ad827f0105 0x118c24084d30016 0x13f42a680650aaa)) (q (w 0x18428f802f0aa2 0x20a033c06309da 0x134c1c1815b0766 0x154403184ed0902) (w 0x18428f8463005e 0x1534032855509fa 0x1742a8406580ce 0x13b4030851f005e))) (q (q (w 0x134196405d80c6 0x8d42a585b30a6a 0x56c266857100fe 0x18428f806309da) (w 0x26a033c02f0aa2 0x98423482af057a 0x13b401785510016 0x1802017c06700c6)) (q (w 0x9ac2cf82790f2a 0x134c2aa802f0a5e 0x19c02e81e503ce 0x2c1308065071a) (w 0x18428f846709fa 0xcdc1a284768017 0x544031833d0686 0xd74005402f8016))))) (q (q (q (q (w 0x1961c1805d879a 0x15441b285470525 0xd94335827080cf 0x19c2a6865106c6) (w 0x18c276827504ba 0x7cc2aa80610a3e 0xe0c01780650016 0x75c09084aa80cf)) (q (w 0x3a433583510012 0x56c00581f30ba2 0x1fc3b3854c80ff 0x15541b282930796) (w 0x18428f80650aa2 0xe0c017806309da 0x18c000806704b2 0x133411a86ba805f))) (q (q (w 0x264004804d0212 0x12c433580010b66 0x7cc017838901d2 0x18403184ed0706) (w 0x1f72017c15b0016 0x42404c861503c2 0xac0d78009009a 0x18428f8117009a)) (q (w 0x134c0ad806309da 0x173a015c00b005e 0x14f4015816500b6 0xe0c0268109013a) (w 0xbc269811702b6 0x13b4030851f031a 0x68c3dc402b80c6 0x16c299855480b7)))) (q (q (q (w 0x134c0ad800b022e 0x13b4030851f005e 0xefc15c400b80c6 0xb04171830c80b7) (w 0x118c30c83750532 0x152c192809908ce 0x12c024811706ca 0x1fbc04c853d0212)) (q (w 0x154c015852f0016 0x134c08b806309da 0x2e030851f005e 0xe0c005805d0aa1) (w 0xae2ba840a8017 0x111a017c00b08d9 0x12e16180498016 0xba02ec29b0f55))) (q (q (w 0x1c42cd40618586 0xd9c05c40638216 0x130c00440658002 0x68c33381db0956) (w 0x200a033c1f1045e 0xe241e284090b22 0xe3c2dd8179082a 0x11fc3a181bd03b2)) (q (w 0x8a038c45d0846 0x19c038407f86ce 0x2dc3ef40718472 0x7740858471015e) (w 0x7642bd834b0f42 0x15c43d408383e2 0x11c404180090c0e 0x1f0c3a1818f0216)))))) (q (q (q (q (q (w 0x16ec0de84850f42 0x7642bd834b0472 0x115c34b408383e2 0x4ec040807b0396) (w 0x240d2845503b6 0x164416283f080f7 0xf44151829f0c96 0x63c0c2847104b2)) (q (w 0x20c0bd8149028e 0xf2c0f885bb0e86 0xc02043c0710472 0x13fc1b480290202) (w 0x7241c483c90bd6 0x4ea014c45f0846 0x115c0e580f50186 0x21ea014c1db0052))) (q (q (w 0x15ec1c4834b09fe 0x21c1ea8029034e 0x1ec0a4810b08e2 0x20c0a385bb02f2) (w 0x1e840f88743031e 0x1a12043c0710472 0x69c1c4856d0ac6 0x2b421d40298052)) (q (w 0x14542b080290b22 0x5240bc807b010e 0x16ec0c78083028e 0x11c43d081f10e86) (w 0x155403380710472 0x1c60d386a48053 0x20cc0de87bd0051 0x1ee0f8854b03b6)))) (q (q (q (w 0xb2014c0290a95 0x5442138317018e 0x1ec0f8824b0052 0x114a014c7a10e86) (w 0x12e423884650142 0x10b4288407b89da 0x1fc40c2819500f6 0xa403384ed0e86)) (q (w 0xe5c40c817480f7 0xe240ec84650286 0x108c0de84290972 0x1e440c281950a96) (w 0x13b411c874306de 0x1ec033802903e2 0xf443f3836080f7 0x13a422e845f0652))) (q (q (w 0x170c11c84270b82 0x20e03d81f10052 0x12742bd80ed0065 0xa32019c22f0ff6) (w 0x108412a810b026e 0x1ec1b283630a5a 0x108406c84e0810f 0x65427684b70c6a)) (q (w 0xd9428580870322 0x4b4020408780f6 0x1060f882370a0e 0x13541b3853f0916) (w 0x425c85110a62 0x16cc014808309da 0x125a043c067010e 0xdca00bc017002a))))) (q (q (q (q (w 0xc7425040118022 0x18bc05e83870012 0x26e1c180db0386 0x19bc04d84c703b5) (w 0x26e11983830fb2 0x28604e84670619 0x12d204dc09b0b19 0x2de25784df021e)) (q (w 0x133411a835b0e05 0x16341c185710a96 0xc43bb816a8187 0x8bc3fd82530432) (w 0x30e2c6810b0186 0x54a041c08304e5 0x1fc25340c78fe2 0x36e12e835281b3))) (q (q (w 0x2ca079c1f308a9 0xd9403240b38106 0x3d63f884f880cb 0x1372080c46f0889) (w 0x11e41f641078616 0x8fc1398246821f 0x46e0fa84a4822b 0x147a083c435020d)) (q (w 0x8bc24c4121848a 0x117c152876a824b 0x106c1d6823304be 0x3543f6858c824f) (w 0x26c27e80c30c7a 0x14f40118702825b 0x8841b38383025a 0x14f40618463048a)))) (q (q (q (w 0x79c27e4023825a 0x104a011c0230136 0x2417481438846 0xc41c1812d0a7a) (w 0x16343fd822f0432 0x134a018c0230a3e 0x1a6c06041458cb2 0x30c0188005028a)) (q (w 0x8c28f809b09fa 0x8bc09040238b1a 0x7842c684630442 0x20fc1af87408063) (w 0x1fe419583310062 0x106c1c381270b7e 0x8c2c685550b7a 0x4b429e82e70186))) (q (q (w 0x35410c40238706 0x1634119858d0046 0x42c026851c8047 0x10427280870f42) (w 0xa427684b90a22 0x1ec2e180670053 0x134c35e84ba8063 0x4e409b810b0a7a)) (q (w 0xc6043803106c6 0x10604d81b10b19 0x1e82026c2390e05 0x63c12a40318062) (w 0x20e09c808280f7 0xe8c1c583390a95 0x1e041c7827d034e 0x46c04184e90f7a))))))) (q (q (q (q (q (q (w 0x21c15584270dfa 0x1e8423a803103f2 0xdf401840838aa2 0x21c0418028810f) (w 0xa601887f100ce 0x1fc1c2857b0821 0xc42f884ee8063 0x1664211836700fe)) (q (w 0x9c081403186ce 0x1fda013c0e501c2 0x16da033c50f0c6a 0x156a041c10b01fe) (w 0x3e420e40878c2a 0x17e204dc07f0af6 0x5a2060c42300fe 0x71427a40bd817a))) (q (q (w 0x15ec22f8413037e 0x38621180c380fe 0x33e1898319019d 0x117a07cc07f0e3d) (w 0x1fc07c80cf038a 0x1ac211807f0d0e 0x4f4061406b81c2 0x108c060836300d6)) (q (w 0x70c0df80bc80d7 0x4f407040bd8356 0x11b2061c0c106c6 0x240b180230862) (w 0x33c034801b02fe 0x714189831905d2 0x117c04d8413037e 0x9cc018807f0af6)))) (q (q (q (w 0x1ac1b180010182 0x147a018c4230186 0x9cc27e84d3101a 0x1fc211845f0442) (w 0x3f2018c0310182 0x20ec0184027804e 0x70c343403180fe 0x1fc18c81db00d3)) (q (w 0x69c0a18031034e 0xe540c140318062 0x47434d80a280d7 0x1cdc0b1806a80ff) (w 0x1cec1c781490156 0x3cc2c380088137 0x175417640a383e6 0xd543cc83b28183))) (q (q (w 0x33e1a286008187 0x13f413482e1013d 0x33c269885703ea 0x152c018853d0d2a) (w 0x147a04fc00b0836 0xc841a582390cd2 0xbfc04f874109c6 0x27e2a5800b0836)) (q (w 0x2c04f81bf0919 0x134c19280a081c3 0x181413480cf05c2 0x27c24680e10f22) (w 0xe14018853d0a96 0x2c20d80d90b1a 0x14bc13185be813f 0x153404f836506ee))))) (q (q (q (q (w 0x119c234858d070a 0x3641c080310a7a 0x30a04fc00b0836 0xd540118285079a) (w 0x20fc32a841d0af6 0x155404fc00b013e 0x832061c7670143 0x118c27e817d03ce)) (q (w 0x13b42c180a1071a 0x8841c083bd0186 0x108c2bd845f0d56 0xe9c1e5846708d2) (w 0x117c11c851f0142 0x15ec35540c38846 0x1544061854d070a 0x5bc0ae40c3879a))) (q (q (w 0x96108820f004a 0x147a067c48309f9 0x38c10b40e18ce2 0x2b611981ab015a) (w 0x42404c80e904f1 0xd8c1ad80e38522 0x6ec047816881d3 0x11c074408f81a6)) (q (w 0xd6c26683650a5e 0x894047850e808f 0x92412381e10442 0x133428f84e304e6) (w 0x13341b180e2811f 0x61404740e386b6 0x74071804300f2 0xd6c1ab80470976)))) (q (q (q (w 0x10e1bb837b06f2 0x10a023c7f50a1d 0x1142874043889a 0x13f4269810d019e) (w 0x8e412881b709c6 0xdec02180290a7a 0x2b2022c36306b6 0x13ac39140798846)) (q (w 0x44c2d9874909da 0x1344119835b008a 0xd5a047c3630086 0xd943c884230d7e) (w 0x3bc09440ad86f2 0x23c0d18151042e 0xd9405680790016 0x114139837706c6))) (q (q (w 0x166402540798466 0x1141b183650a7a 0x108c24f407980f2 0x1e61b1823300f2) (w 0x11c29e80e109a5 0x1e41ad8043008a 0x186c29e404386c6 0x116089804706c6)) (q (w 0xf6c26b869109b1 0x114269407987c2 0x153c1e68550808b 0x11842d983e107b6) (w 0x2c139846d0086 0x23e1b1853d0586 0x12e1b1804b0a79 0x1d62056c6910a19)))))) (q (q (q (q (q (w 0x140c0a485c7015e 0x14e427385d70222 0x9cc05686910716 0x5242e940af8442) (w 0x33c2eb8504819f 0x13b405784ef0ada 0x16cc1f483e107b6 0x11c1b1804306ca)) (q (w 0x12c0478221008a 0x144c3488514811f 0x23c28583e107b6 0x147c02183650096) (w 0x17dc0df80c28097 0x209c1c286c6811f 0xd8c21181bf08f6 0x1141398043011e))) (q (q (w 0xe1423d408f8096 0x12c1b2808f09de 0x209c07987ac811f 0x108c0e381bf05da) (w 0x1634022827306c6 0x23c0e0804b01b6 0xb4c1a6408f86ca 0x10c0478702815f)) (q (w 0xb741a6408f8096 0x19e05b80668187 0x7ac0f383e10a05 0x11b40398525048a) (w 0x19c276838f0b2a 0xcec16d80c3016e 0x104c1c38221037e 0x15ec21186ab08be)))) (q (q (q (w 0xd941e683d30b1a 0x11413983630086 0x10c2fb808f0096 0x134a025c44d008b) (w 0x12c26884e30682 0x143c1b180450052 0x117c0e480fc808b 0x18cc25d812f047a)) (q (w 0x13f4014851f022e 0x10c1b280d50a5e 0x1fa427b404b808a 0x724128802701fa) (w 0x15ec11e845f0386 0x12c33881050216 0x1141b1853d0086 0x1e4236404b89a6))) (q (q (w 0x2740148273099e 0x10c1b2804b09a2 0xd8c29e82c30016 0x19e01484468097) (w 0x10c022883b0095 0x114021883a8097 0x1e640084da80e7 0x2032047c43d0e01)) (q (w 0x14e42b683cd0c1a 0xd941ed808f0a52 0x1e429782730086 0x734039852b0092) (w 0x12c1b1853d087a 0x4c433b404986ca 0x11402180490476 0x11402186d9084e))))) (q (q (q (w 0xec05740498a1e 0x4ac02181030f4e 0x117c21480450092 0x124021823d0122) (w 0x10c3674045808a 0x5e42004049808a 0xb4412f83510756 0x117c10b838b0852)) (q (w 0x2b42bd82330d22 0x11402183650df2 0x15442d983e909da 0x182025c5b307b6) (w 0xd8c024853d0512 0x70c2dd40618096 0x10c2bd40738cde 0x117c030804500e6))) (w 0x3bc00584470086 0x1ce02583630092 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(5,1982587),(6,569517707961641409315949715604),(8,1094477526070321287),(11,1094484123408851079),(17,15704932475),(18,302089408333727603462756483112),(19,66497856892333821558685842),(20,1581239),(21,132505983983792),(22,75264635291042613279785112),(23,133049497862254),(24,1990871),(25,914336839779041441),(27,9187487472684585386136),(31,130302598029450),(32,133606367748219),(33,1843421),(34,1843386),(35,12483526683),(36,2040033),(37,16242188399),(38,16309256385),(45,71637525718743957326094478),(46,129206643695786),(47,117659959230615),(48,16242311393),(49,67706930240855147390500897),(50,932340790511943814),(51,100613502189678),(52,1802425),(53,932341341542989970),(56,133602944950422),(57,133056612278460),(58,62871780364736984255660168),(61,106114617442449),(63,123158255501345),(65,67707963330606158870315041),(67,72543813750604074475446304),(69,116010826260627),(77,581901641567992283501677453446),(79,16711630971),(80,12483256440),(81,100617059246218),(82,788210208870621318),(83,105563317608481),(89,1008911881928704047),(90,7932924208295196278922),(93,132506923262128),(94,133603213648028),(96,72543814282109105122459792),(99,136905372663886),(101,972865490711134344),(104,1085496717980844236),(107,16443203738),(108,134156727894237),(110,824242854582960266),(119,136355683942519),(122,1121528814138654798),(128,4464643552723128221752),(131,819718360006320198),(135,302093037066712476841127903264),(138,35738154827808),(142,123155504037921),(145,133603616317610),(146,9003105600340409934002),(159,4543804506497560939118584090755216),(160,8634098644228005576842),(161,16309174450),(165,1040445325121503367),(167,100067437764751),(168,16711876791),(170,102816619511958),(179,132506923434160),(187,85771571437601),(192,102265050628118),(195,136905506881689),(196,38690090871215908446724152),(239,102816619479190),(247,102260353384506),(251,648566178251538457),(257,13825130574),(260,133056343752823),(271,71031291808897980798419078),(275,8965959894120512315530),(276,16644833409),(277,16644751479),(278,1085473625686270105),(280,596758130965060786951930970144),(289,133605831131323),(298,12953452704),(299,418880949934686236),(306,1121523315976560841),(307,7674777890850203615367),(311,1053965465556934752),(313,1572993),(316,14362787863),(331,10470252679),(334,1085496716839944380),(339,1099007516929917099),(345,9150670541882943471783),(351,579418810166048820720061988999),(353,16241320023),(357,8892272009660383592600),(363,16443203754),(364,96768768532615),(370,70729798237272470224715911),(377,2474751112922487190193693247504424),(378,105563586043937),(388,73752592536779443454320793),(399,72846488431799445993480224),(403,1117015867252736089),(405,136903762043084),(407,1121528813870047398),(409,117657945956491),(410,119311441690777),(415,123158188458017),(420,96768768565387),(423,8634112159971669884975),(438,8670811988390866698375),(449,16242262139),(455,1040432681274720431),(463,1117024664487215270),(471,576496490122706969),(503,797203662082244711),(505,4169432588351288246319),(507,72846451542859436610936974),(511,1085497266461343889),(518,1040455772025577647),(519,71031845175179849388621963),(523,132506923532405),(524,1121523864255791257),(530,1121531013564801228),(540,16443170982),(547,105561304514670),(552,132506923376816),(556,134705946517679),(569,62870636662092568835793031),(574,1040432681274704047),(575,1933497),(578,134156526633153),(579,544971293066715168),(580,132503702020270),(584,106115422896282),(586,53331615760401),(589,963872587053760544),(591,9003105604190109925563),(593,105565599793208),(596,133605831123122),(598,67078129041473),(606,8855491124145817600118),(607,1067476268666970208),(608,136904768413846),(610,35737282199569),(613,1116992773347090489),(616,117659959230487),(629,10402136086),(632,963868736749756550),(633,1035951073422860384),(637,1008919579114192929),(639,1058470171138973835),(640,15705358447),(651,9150666047630171045977),(652,1058442681200550027),(653,65289410557456870878118033),(657,1035933474257379361),(665,4464621008332886638617),(667,129205167063215),(672,1094477526070583435),(673,7084391982655930638369),(676,8966135550998922846354),(687,1053945129558458506),(690,1117025214578606256),(691,1053947873035296801),(696,12885696545),(697,8117414167578976403596),(701,1802419),(704,453139857111976738960368787554),(706,1058448728514674830),(707,828762948495417479),(711,136354878636151),(713,136351656632407),(714,136353804632183),(716,15705161839),(717,123158188392481),(721,15033958433),(722,1044962122311065775),(725,132506923581642),(728,1040432131049119914),(730,963875885588340800),(731,123158188490785),(737,136355549806721),(741,1040432130981970062),(742,842269348726947979),(743,1761376),(745,12685074598),(746,1080987070167130256),(747,517946946456313882),(749,12550873242),(750,123160135016604),(753,69823804902845401987997718),(754,72846488431799445993488416),(756,1085494518957596873),(760,134156593750236),(762,545000429789265945),(765,127005875363990),(767,134155184119995),(772,1080970025119252624),(773,1094477526070542490),(775,1040455772629557383),(777,1094477526070411414),(781,47830903504921),(787,544971293066723360),(788,1121528813870252208),(797,12953321625),(798,47832447057946),(800,995365892903338016),(801,136905506832567),(803,1121530462130856089),(804,123708011675801),(807,1040455772629491847),(809,1121528813870309527),(814,47832514355250),(816,1121528814205984976),(817,544971293066526745),(819,101167352135815),(821,1040432681274515591),(824,47833118097433),(825,1085496717578084539),(828,549504033309335631),(830,106115422748825),(833,950324398467506198),(837,10133700634),(839,1062978719844114637),(840,16175161564),(841,16175161437),(842,14832697501),(845,12953297049),(847,1085473625686147217),(854,16309305527),(855,133606435250359),(857,12550750362),(860,846779546028187787),(865,1085496717980852429),(868,136903761952921),(869,16712007863),(870,16376365243),(871,16711909563),(872,136905506881719),(875,136905372786904),(877,16711909533),(879,102816686727318),(880,1094478076094898330),(881,136905506832571),(891,1044962121035997319),(893,16443343048),(897,16309256380),(898,16309387452),(901,116009685147786),(902,1062978718233125003),(906,1058448728716075162),(907,4722803379867624931353),(912,1085463728873414798),(913,1058449279075868826),(914,119311374639250),(915,70729798237268071574225031),(916,1085463728604979342),(920,8117414157133615882380),(921,103366643761299),(923,98416425255046),(924,102816082509963),(925,1040432681274695830),(928,1099001468609331356),(933,48384350765111),(935,10201341985),(937,846779546095444138),(938,824256600088977543),(939,4722803382616336891921),(941,1094503917571063974),(942,12550873258),(943,121510397894802),(950,134156526633148),(951,9003092075247473909931),(952,1080970025991790752),(954,1058470170803527855),(956,1040445325188653191),(962,544988887132012576),(964,106115422945456),(966,1121528814205984944),(968,134156593750204),(971,1121515618388508818),(975,136355549880529),(977,96768768655499),(978,8670811983992216232071),(985,1008925627905581208),(1003,932341341542989959),(1004,1094478076094898346),(1005,1094477526137757831),(1008,136901748514982),(1009,131957100347577),(1013,4722911471757045719072),(1014,12550815898),(1015,1761358),(1016,16712081601),(1018,10469466139),(1022,134156257861819),(1024,517946396499173398),(1028,1085495067438088337),(1030,576496490458308633),(1031,118207768879242),(1032,16443203767),(1034,576527830432407599),(1038,594274090083935931278956806284),(1039,869298093920878737),(1040,1099011913835569335),(1041,828762947891437703),(1046,1094498968627724434),(1050,8523413689380864647334),(1051,544971292731113504),(1057,136902151209120),(1059,16107036779),(1065,136345952133207),(1066,8597191663976556691608),(1067,75264635291046463315312792),(1068,16107036719),(1071,8634112124787297796143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x114039822f088d 0x12c1b180ef0016 0x19cc22340738092 0x3bc025806100e6) (w 0x11402183630016 0x8cc02240498092 0x10e02180490e06 0x19aa022c2c30a79)) (q (w 0xa8c314404983f6 0xc8c186404b8f1a 0x1ce021836880c3 0x1e61e6868f01a1) (w 0x208a047c0310015 0xa428f40ad83f6 0x2de42b857a815f 0xa419f40c383b2))) (q (q (w 0xa41b280b2819f 0x16602c836c8167 0x2f42e9825d027d 0xd9417682f905fa) (w 0x1f6c0d888210eaa 0x1f6c0e181470052 0x96414182be817b 0xa41a740d18006)) (q (w 0x10400540db89da 0x82206dc0db0083 0x5340a080db0a92 0xc00281df028e) (w 0x36c00987e081b7 0xe2c2af87da81b7 0x217a070c0030c1e 0x9cc27680e10b1e)))) (q (q (q (w 0x38e06d80410052 0x163c020850100cd 0x183c05e838a80cf 0x1406d80e300ce) (w 0x2f626284ba80cf 0x19c02c84ed015e 0x38e0d1866681b7 0x5340ef809901b5)) (q (w 0x38e0fa80e281b7 0x20841fe80c10571 0x1d7440883bd0782 0x6c400b882d032e) (w 0x16401480110fb6 0x306002836500ce 0x9cc00588150a99 0x99a074c58f0052))) (q (q (w 0xec42b282c90776 0x3040cb882d076a 0x38c07480110362 0x19c02c84ed01b6) (w 0x99a008c0050052 0xec43ae82c90782 0x207202cc387076a 0xfec06f80eb01e2)) (q (w 0xf041dd860b0fb2 0x1400180290572 0x21a00bc01700a6 0x5c15d82cf06ea) (w 0x33c193838700b2 0xd9400081e1105a 0xa413987db0362 0x440298005015e))))) (q (q (q (q (w 0x3a4276401789da 0xb3c3cf4017802e 0x16600880170dee 0xf040d1875d03b1) (w 0x183c02c82b901c2 0x14c00b814d04da 0x3441db40178022 0x1bdc2c784bc80b3)) (q (w 0x1e94394804100b2 0xa41398017028e 0x38c008c01100a6 0x7640de80c2802f) (w 0x51c056814703ea 0x69c33340538002 0x14c0de80b680b3 0xd9c0fa866706ca))) (q (q (w 0x134c2c3800080a7 0x19e05081e103da 0x2c1e6847f00b1 0xc17240598082) (w 0x2b60c683f2810f 0xe941d386f70a99 0x16605080590aa2 0x19c2a581890a79)) (q (w 0x147c02c83650062 0xa4139800b0142 0xd9c008405988ce 0x184a008c05300b2) (w 0x89a02cc089010a 0x134a033c0070386 0x106c2aa862703da 0x88427680b3067e)))) (q (q (q (w 0x184c37087150156 0xd94014882100ce 0x16602c81b10046 0x5940aa854100c9) (w 0x6c401180590012 0xa9a02cc00b0022 0x76c3568423037e 0x2400581b30046)) (q (w 0x11a42c040678022 0x15441d3854d08ce 0xe0405083c7079a 0x6cc01183850a9a) (w 0x16400880670012 0xeec23f81da80cf 0x2403381b30046 0x19e00586ad0022))) (q (q (w 0x419f853309a5 0x16428f80a106ca 0xf342a884ed0052 0x10414784ff0786) (w 0x8c405e40b380ce 0x2740f685330aa2 0xd94276800109a6 0x28400580310a7a)) (q (w 0x76c0f08100816f 0xf342a881a7074e 0xc8c05b8163078e 0xc42a5853d0ae2) (w 0x2cc1c2854d06ca 0x104050851f051e 0x119c01480670016 0xfbc0bf406780b2)))))) (q (q (q (q (q (w 0x186a059c05702c6 0x134c331850f0416 0x2cc055c0090156 0x28403380110796) (w 0x2dc00580310a7a 0x147c1b2854b0ae2 0x2ce01480590082 0x14f401480ab0a3d)) (q (w 0xa3c38640a18142 0x4405980a10157 0x2dc005803100ce 0x147c1b2854b0ae2) (w 0x28601480590082 0x2439b80850285 0x2842a883cd0156 0x19c008854d016e))) (q (q (w 0x15c4020800b0a3e 0xa402c83650a96 0x46020800b0d5e 0x31a020c0310aa5) (w 0x6e42b940598556 0x2860d3882c80cf 0x1dc2055c6490001 0xce0b087750066)) (q (w 0x2ce009800f0b09 0x12c330817900b9 0x80420c404b879e 0x59c228829c80bb) (w 0x5241b380be816f 0x2f63bc80070f46 0x30611f82731019 0x104a061c1a7071d)))) (q (q (q (w 0x154a063c30505f2 0xf7426440cf8eb6 0x34634f881f09b2 0x492010c02100e9) (w 0xc42ed82150846 0xc6117824f0ea6 0x64409184230edd 0xb7a018c22f0062)) (q (w 0xe6c15c83650bba 0xe240b0806b02f6 0x1ccc01983bb00e6 0xf44391816101da) (w 0x8bc3fe85ff0eda 0x6443b8818f0062 0xe7c2e184bc8067 0x8c1c581790086))) (q (q (w 0x6f422c82d7084e 0xc416181910066 0xb2c01040238a7a 0x177401f813b052e) (w 0x94c2ed806901da 0x11fc117824f03fa 0x1d740b087e302be 0xd941178023049e)) (q (w 0x4e442b402180e6 0x6dc3c482510336 0x1fc411784270042 0xc1c03e80968047) (w 0xc40ff81ca8063 0x8c10c884301da 0x152a011c22f084e 0x1b3a018c55108ea))))) (q (q (q (q (w 0x6ac09240238046 0x122412740338846 0x19042bd403f832a 0x41406a854b0922) (w 0x134401185c3064e 0xfc09c80290216 0x134a01fc021045e 0x13b4085853d03ee)) (q (w 0x12fa01fc03f0042 0x11b408280d10232 0x16542e1800b09a2 0x35424486090066) (w 0xa423f85db0042 0x8bc01f82510046 0x8bc05540238086 0x8a2010c0230042))) (q (q (w 0xc402182730fe2 0x108c24240238086 0xce011846c8063 0x29201fc1610d65) (w 0x2bc2da405180a2 0x402a836880d3 0x55c0d0802480e7 0x1d60d38552804b)) (q (w 0x154a03ec1ad0aa5 0x108c2a94097883e 0x2ae2098552814b 0xe2a068c3850aa5) (w 0x8c12440db8806 0x386011837081bf 0xbaa071c0230881 0x100c17740e98806)))) (q (q (q (w 0x3c6201838881db 0x154a079c6430aa5 0x1b442a940f98952 0x40e37185528203) (w 0x154a084c6af0aa5 0x100c077410d905a 0x446201820881df 0xeba089c0230ead)) (q (w 0x90c2a941178046 0x48601187168237 0x1faa091c49f0aa5 0x3642a941258046) (w 0x2e201800a81b3 0x112093c4030705 0x1342a940458806 0x2860508552809b))) (q (q (w 0x8e0118403005d 0x154a017c0c30aa5 0x1c142a940c3818e 0xc60188552818f) (w 0x154a094c1870aa5 0xf84289407180e2 0x15ec10c412b8a16 0xf4c37d412d82da)) (q (w 0x152a097c46108be 0xf8c276413190a6 0x4e6423854e826f 0x3fe39880e501fd) (w 0x38a068c0d101b1 0x148c2ab40e383ce 0x1fe03f859a8277 0x1ce00080730e51))))))) (q (q (q (q (q (q (w 0x11cc03b80390011 0x3a617b80e880ef 0x36a09fc3db0a29 0x88c179414182c2) (w 0x52c0a0864e8287 0x79c191810e8283 0x51e1378556828b 0xd9429e83270619)) (q (w 0x26405c80530b1e 0x3741b3808505c2 0x4dc2a740dd810a 0x3b406780870066) (w 0x8ac00480170022 0x21406e800900a6 0x34a00bc70b06ce 0x1b6036808783e6))) (q (q (w 0x146405e83870141 0xd94199800100da 0x1b400f808680db 0xbf412d87250006) (w 0xccc04280ed05da 0x103a00fc01706ce 0x72c1c380f701d6 0x4f401780750142)) (q (w 0xe1c086406d8052 0x146423e808783ae 0x314036806f0f46 0xbec17e82b9003e) (w 0x15c04280ed05da 0xd941b383330002 0x21c0c1401f802e 0x7c14780350b96)))) (q (q (q (w 0xccc1b2800100ae 0x2141b380ed002e 0xbec3238554802f 0xb3409a837e803f) (w 0xc44217801e806b 0x14f417082610e4a 0x5405c809905da 0x5e00b831b010a)) (q (w 0x7e15c83650ba9 0x3e403f80670301 0x2cc1e080e5007a 0xa541b280010fae) (w 0xc02f8099003e 0x2fc00780150026 0x974076875f002e 0x155201ec08505da))) (q (q (w 0xe1c08d406180c2 0xb6439383f90742 0xc14a82b90002 0x17c400780150026) (w 0x2fc02f803d06ca 0x974076875f002e 0xe04282ed05f6 0x16542a5812900c1)) (q (w 0x3b400180350252 0x14f402f87250ebe 0x5c04282e10132 0x884243400386ce) (w 0x3e32e819f0432 0x30433882070cb9 0x88405b401383ca 0x37c2438185002b))))) (q (q (q (q (w 0x105c071401783ce 0xff422883a50d2a 0x1040344035879a 0x2bc27b403d886e) (w 0x1041b4403d807a 0x18602180008083 0xc3a033c043067d 0x1e434840698132)) (q (w 0x18f406a803e80db 0x1be08f8526807f 0xca03cc42f0289 0x27c01940858222) (w 0x15c2e580f0810f 0xcba02bc16309fe 0x1a6c08e40998292 0xdac2cd817706d6))) (q (q (w 0x28601e8032813f 0xbd4053810b00ed 0x1de1b5859b00a2 0x11f40b181b70169) (w 0x7ba053c5b10292 0xf6c2a840b3827e 0x2de1b380b58a5e 0xc54195804b0741)) (q (w 0x1b6078806c8097 0x153436b83a90095 0x14bc1f483e509da 0x12e05b83670b32) (w 0x5242e984390f21 0x147c41b84fc816f 0x2dc03640bd8aaa 0xd8c1b38041017a)))) (q (q (q (w 0xd9c0c885990096 0x1b61b380b5030a 0x2de27683e90405 0x1b61b3830b00da) (w 0x16641f280a70a99 0xd9c03680b70a5e 0x17d426940a78616 0x2de27e855508d6)) (q (w 0x2dc34d80350a3d 0x2d42aa84fd0342 0xd623587f50b32 0x8b200ac0150bad) (w 0x5427e40b78472 0x29c01a8599016a 0xd8c020804b00da 0x14dc276401586ce))) (q (q (w 0xd9c3f7859907d2 0x44a01ac0150a1e 0x13b40c984b30d26 0x2cc285812b07d2) (w 0x1acc06a84948097 0x13b40c981610976 0x166429780b507d2 0x173c00a80350096)) (q (w 0x4ba00ac30b06ce 0xca01ac23d0d2a 0x130200ac015011e 0x13b2025c3a90ca6) (w 0xc5c1d2873b015a 0xaf40fa81510d96 0x10dc27e80af0fde 0x10ac2aa84330a9a)))))) (q (q (q (q (q (w 0xd8c1b38041002a 0x1b4025855080db 0x10cc2a6842b0aaa 0x10400a843709fa) (w 0xd8c2a5836306ce 0x6a42a18218802b 0x54002810b0cfa 0x5e403140058b9e)) (q (w 0xc5419a80190076 0x6c06480cb0eba 0x16dc00480910162 0x42c03f867d00a2) (w 0x141b18001002a 0x1ae433e85b6800b 0x400a810b000a 0x1a6c0bb400586c6))) (q (q (w 0x42c1298019831e 0xf6c08f80a08037 0x13ec047819300de 0x400d859b06ce) (w 0x12e00a85cf06c6 0x146c0e1830904bd 0xec0448335019a 0x42c07f802701fa)) (q (w 0x16dc048859b000a 0x173c000801b101e 0x1a52002c363002a 0x16dc048859b0a36) (w 0xd8c000801b101e 0x9e00a85cf000a 0x9c015867900dd 0x23c08f803d000a)))) (q (q (q (w 0x173c000801b09f6 0x12c00a836306ce 0x74049825e800b 0x18c07d80830542) (w 0xe4027834900ee 0x166c0258005000e 0x54085801b0b6e 0x161b180010b9e)) (q (w 0x952003c23d0b6d 0x1c00080190216 0x541b185cf000a 0x173c3a78014800b) (w 0x6dc0554005800a 0x1401040078386 0x66002853c802b 0x6e2a584d3064a))) (q (q (w 0x7600280ef0045 0x9e2ed80d70895 0x95a00dc0430035 0x103409b402b8532) (w 0xc3c06d854f04c2 0x48415d85e5079a 0x2bc0f6810f0aa2 0xaec2f2403988d2)) (q (w 0x140401dc121079a 0x147c0f6810f0aa2 0x6c01484690072 0x140778555013a) (w 0x65a01cc01d0032 0xad415882cf07ee 0xf605d83cd0bca 0x41a01cc0390a95))))) (q (q (q (q (w 0x14042f1804b84c2 0x2004287803d01b6 0x1429e84fd0aa2 0x132c234810f047e) (w 0x1426880ef0036 0x13e0f484fc807b 0x14627e88010a1d 0x144010c0210a3d)) (q (w 0xda4268803d009e 0x15540028039003a 0x4642a5401d8a96 0x10bc2aa401d803a) (w 0x10400880330032 0xc0034011803a 0x153c09b802f0bf6 0x7b401d40078212))) (q (q (w 0x14f400385510a02 0x6c235810f000a 0x1554057846903da 0x152c00e80410022) (w 0x143a003c029067e 0x14f4008c4fd0026 0x147a009c007000a 0x6c070834b009a)) (q (w 0x13f2009c013003a 0x13ac007401d800e 0x14f42688555003a 0x1c2658013000a) (w 0x152c00280130042 0x134c021854b0232 0x3e0028368800f 0x4e01180050089)))) (q (q (q (w 0x7d43d9808b0f2d 0x1c002810101e6 0x860218013003b 0x64010843d09f9) (w 0xbdc42a84488043 0x186c06a80270bb6 0x25c00280870206 0x640098043000e)) (q (w 0x8f40c040198042 0x1c0028427005a 0x17ec278838e8043 0x14f404e80208047) (w 0x10c003800503ea 0x76021801c8043 0x147a016c69301c1 0x1429e80210022))) (q (q (w 0x19404087ec8023 0x7d40d180230dbe 0xda40038053000a 0x87c2804021800a) (w 0x76c19980b90102 0xda402981f50346 0x1532011c007000a 0x8c017c4ed07ce)) (q (w 0x10c00880190042 0x8e01f84fc8043 0x14010853d0022 0xc0c0d4808c8067) (w 0x1ce400480e9068e 0x13ac0038005004e 0x1c01980db04ca 0x504010805f09a2)))))))) (q (q (q (q (q (w 0x2600283690022 0x6140c588090975 0xea427e851f022e 0x141b48021000e) (w 0x64276885909da 0xcc28040098012 0x2401780090032 0x40a004c0430032)) (q (w 0x14f4003801b0d06 0x11ac00e800509a2 0x2600480110032 0x22008c0050109) (w 0x7fc01b400980ce 0x10c0048007000a 0x904012400789a6 0x15c05140099002))) (q (q (w 0x6e00380010033 0xadc05185cd0a1d 0x52400d80db081a 0xb200dc0070002) (w 0x8c287401d8646 0x14f400380010043 0x8e002800f0036 0x9600281310a79)) (q (w 0x6e007801b09f9 0xd2c39c812d0d65 0x8cc08280e101aa 0x6c05480070002) (w 0x8c002853d004a 0xf5c2b5401b8a1e 0x1a011c5170646 0x174c22e40258032)))) (q (q (q (w 0x169441a83f50872 0x40a4802501b6 0x640114027800e 0x4002853d004e) (w 0x1a42fd4019800e 0x9406d840d04c2 0x400c80050a7a 0x142200cc46b000e)) (q (w 0x5c28f401d803a 0x1429e801d0aaa 0x5e009800f0032 0x147c0f380350945) (w 0x17a410284fd0aaa 0x6c00c801701b6 0x154200bc013001e 0x13f42aa851f00f2))) (q (q (w 0x64002853d08d2 0x152c00b8013001e 0x26c04c8138802f 0x6600381fb0092) (w 0x1400c80210a79 0x4009800f002e 0x6427e401b800e 0x8634a86da803b)) (q (w 0x240f181430229 0x2a40d0851f1002 0x11a41c68171003a 0x1429e843f08d6) (w 0x3c00b801b0772 0x2600380010026 0x1641ce83210095 0x2406d81390752))))) (q (q (q (q (w 0x1400b80190a7a 0x3c00980070002 0xacc02d40098b46 0xb3c03983ff0e42) (w 0x402a80050326 0x28c0034013800e 0x174212844a802f 0x6600386c90402)) (q (w 0x3c400784ff002d 0x5e00380010012 0x147c2aa831f09f9 0xf342d582b101ea) (w 0x3c400786c30556 0x12b2007c0170012 0x147c2a6855107b2 0x3c00580050222))) (q (q (w 0x49c008400f8012 0x242808009001e 0x2c008400f801e 0x64009400b8012) (w 0x13ec03780118d86 0x27c29183e507b2 0x3c00480f10016 0x2c1ef813a8027)) (q (w 0x3c00480130ace 0xf64008855a8027 0x166c005814709e6 0x3c400780130aae) (w 0x54004c0430012 0xa4002849a8017 0x1c005869b0012 0x1ec03f400b8012)))) (q (q (q (w 0x10c004800b0216 0x2e05b80068013 0x26003800900c1 0x3e00380b70001) (w 0x24003868b00e1 0x46002849b008e 0x1d400180a50155 0x104003800900e2)) (q (w 0xbc401540038012 0x1d2c3c2812504ee 0x9e42aa8131061e 0x14f42c9854b09fa) (w 0xc00880e7000a 0x4a41a280208007 0x440018009000e 0x29406840038b46))) (q (q (w 0x2c0048031009a 0x2e00180070002 0x34035814f003d 0x25406182ff00fa) (w 0x31c3a083bb077a 0x177406c8133049e 0x13431d8239014a 0x400480050062)) (q (w 0x1c0fe869b0052 0x2c0048041001e 0x48c36640018006 0x240028233014a) (w 0x430002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  intro h31 h45 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u90 Z1436 90),(R (R Z2910 u119 119) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R u98 Z1836 98),Z3328,(R u65 Z443 65)⟩,⟨Z722,(R u98 Z2157 98),Z4044,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),Z2488,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1500,(R u126 Z2997 126),(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z524 15),(R u98 Z1942 98),Z3765,(R u15 Z524 15)⟩,⟨Z790,Z2223,Z4070,Z790⟩,⟨Z1248,(R (R Z2645 u119 119) u123 123),Z1248,Z1248⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1617,(R Z3093 u188 188),(R (R Z299 u66 66) u86 86)⟩,⟨Z565,Z2028,Z3913,Z565⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2267,Z4118,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2745,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R Z352 u79 79),Z1746,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z352 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),Z2064,Z3949,(R (R Z667 u79 79) u109 109)⟩,⟨Z1064,(R Z2377 u109 109),Z4154,Z1064⟩,⟨Z1394,(R u63 Z2820 63),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1455,(R Z2934 u185 185),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),Z3493,(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2166,Z4048,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1187,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1525 u26 26) u62 62),(R u126 (R u90 Z3010 90) 126),(R u65 Z227 65)⟩,⟨(R u15 Z531 15),(R u98 Z1950 98),Z3866,(R u15 Z531 15)⟩,⟨Z815,Z2242,Z4076,Z815⟩,⟨(R u90 Z1267 90),Z2678,(R u90 Z1267 90),(R u90 Z1267 90)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1631 u31 31) u160 160),(R (R Z3119 u123 123) u128 128),(R u15 Z314 15)⟩,⟨Z612,Z2043,Z3922,Z612⟩,⟨Z961,Z2275,Z4122,Z961⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2752 u119 119) u125 125),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z384,Z1780,(R u63 Z3238 63),Z384⟩,⟨Z681,Z2106,Z3959,Z681⟩,⟨(R (R Z1071 u81 81) u86 86),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4159,(R (R Z1071 u81 81) u86 86)⟩,⟨Z1404,(R u63 Z2826 63),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1470 u31 31) u157 157),(R (R Z2960 u123 123) u125 125),(R u65 Z126 65)⟩,⟨(R u90 Z497 90),(R (R Z1899 u97 97) u109 109),Z3582,(R u90 Z497 90)⟩,⟨(R u15 Z780 15),(R (R Z2196 u47 47) u171 171),Z4056,(R u15 Z780 15)⟩,⟨Z1217,(R Z2616 u179 179),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1532 90),(R u63 Z3025 63),(R u65 Z237 65)⟩,⟨Z547,(R u111 Z1986 111),Z3901,Z547⟩,⟨Z819,Z2255,Z4105,Z819⟩,⟨Z1274,(R (R Z2695 u84 84) u114 114),Z1274,Z1274⟩⟩,⟨⟨Z332,(R (R Z1655 u95 95) u128 128),(R u63 Z3135 63),Z332⟩,⟨Z616,Z2051,Z3929,Z616⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2354 u45 45) u62 62),(R (R Z4129 u45 45) u109 109),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u126 Z2787 126),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z400,(R Z1794 u97 97),(R u63 Z3270 63),Z400⟩,⟨Z705,(R u34 Z2122 34),Z4029,Z705⟩,⟨Z1129,(R (R Z2458 u47 47) u176 176),Z4165,Z1129⟩,⟨(R u90 Z1421 90),(R Z2883 u184 184),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1496 u95 95) u125 125),(R (R (R Z2991 u26 26) u50 50) u62 62),Z139⟩,⟨Z512,(R u34 Z1916 34),Z3635,Z512⟩,⟨(R u15 Z784 15),(R u111 Z2209 111),Z4063,(R u15 Z784 15)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2630,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨Z275,(R u126 (R u90 Z1539 90) 126),(R u63 Z3035 63),Z275⟩,⟨(R Z560 u79 79),(R Z2007 u119 119),Z3907,(R Z560 u79 79)⟩,⟨Z823,Z2261,Z4111,Z823⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2700,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z345,(R u98 Z1735 98),(R u126 Z3223 126),Z345⟩,⟨(R u15 Z621 15),Z2055,Z3936,(R u15 Z621 15)⟩,⟨Z1023,Z2370,Z4136,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2811 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u34 Z1801 34),(R u63 Z3274 63),Z404⟩,⟨Z713,(R u98 Z2148 98),Z4038,Z713⟩,⟨Z1156,(R u111 Z2463 111),Z1156,Z1156⟩,⟨Z1427,Z2904,Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1439,Z2912,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),Z3488,(R u65 Z446 65)⟩,⟨Z723,(R u98 Z2158 98),Z4045,Z723⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1502,(R u126 (R u90 Z2998 90) 126),Z194⟩,⟨(R u15 Z525 15),(R u98 Z1943 98),Z3823,(R u15 Z525 15)⟩,⟨Z793,Z2229,Z4073,Z793⟩,⟨(R u90 Z1262 90),(R (R Z2646 u119 119) u123 123),(R u90 Z1262 90),(R u90 Z1262 90)⟩⟩,⟨⟨Z300,(R (R Z1628 u31 31) u160 160),(R Z3094 u188 188),Z300⟩,⟨Z592,Z2029,Z3914,Z592⟩,⟨Z917,Z2268,Z4119,Z917⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2747 u119 119) u125 125),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z353,Z1763,(R u63 Z3232 63),Z353⟩,⟨(R (R Z668 u79 79) u109 109),Z2067,(R (R Z3951 u45 45) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1065,(R u127 (R u111 Z2414 111) 127),Z4155,Z1065⟩,⟨Z1399,(R u63 Z2821 63),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1457,(R Z2938 u185 185),(R u65 Z115 65)⟩,⟨(R u65 Z452 65),Z1852,Z3495,(R u65 Z452 65)⟩,⟨Z777,Z2170,Z4053,Z777⟩,⟨Z1190,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1527 90),(R u63 Z3019 63),(R u65 Z231 65)⟩,⟨Z541,Z1958,Z3868,Z541⟩,⟨Z816,Z2252,Z4077,Z816⟩,⟨(R u90 Z1268 90),Z2679,(R u90 Z1268 90),(R u90 Z1268 90)⟩⟩,⟨⟨(R u15 Z317 15),Z1646,(R (R Z3120 u123 123) u128 128),(R u15 Z317 15)⟩,⟨Z613,Z2045,Z3923,Z613⟩,⟨Z962,Z2329,(R (R Z4124 u45 45) u109 109),Z962⟩,⟨(R u90 Z1337 90),Z2753,(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨Z396,Z1789,(R u63 Z3241 63),Z396⟩,⟨Z700,(R (R Z2111 u97 97) u109 109),Z4017,Z700⟩,⟨(R (R Z1072 u81 81) u86 86),Z2435,Z4160,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1412,Z2859,Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1478,(R (R Z2961 u123 123) u125 125),(R u65 Z128 65)⟩,⟨Z498,(R (R Z1900 u97 97) u109 109),Z3602,Z498⟩,⟨(R u15 Z781 15),(R u111 Z2197 111),Z4060,(R u15 Z781 15)⟩,⟨Z1218,(R Z2619 u179 179),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z238 65),(R u126 (R u90 Z1533 90) 126),(R u63 Z3029 63),(R u65 Z238 65)⟩,⟨Z548,(R u111 Z1989 111),Z3902,Z548⟩,⟨Z820,Z2257,Z4108,Z820⟩,⟨Z1277,(R (R Z2696 u84 84) u114 114),Z1277,Z1277⟩⟩,⟨⟨Z333,(R (R Z1656 u95 95) u128 128),(R u63 Z3137 63),Z333⟩,⟨Z617,Z2052,(R (R Z3930 u45 45) u109 109),Z617⟩,⟨(R (R Z967 u81 81) u84 84),(R u126 Z2367 126),(R (R Z4130 u45 45) u109 109),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R u126 Z2793 126),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z401,(R Z1795 u97 97),(R u63 Z3271 63),Z401⟩,⟨Z706,(R u34 Z2125 34),Z4030,Z706⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2459 u47 47) u176 176),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u90 Z1423 90),(R Z2884 u184 184),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1497 u95 95) u125 125),(R u126 Z2992 126),Z172⟩,⟨(R u15 Z518 15),(R u98 Z1932 98),Z3641,(R u15 Z518 15)⟩,⟨(R u15 Z785 15),Z2211,Z4067,(R u15 Z785 15)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2636,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨Z288,(R u126 Z1542 126),(R u63 Z3036 63),Z288⟩,⟨(R Z561 u79 79),Z2011,(R (R Z3908 u45 45) u109 109),(R Z561 u79 79)⟩,⟨(R Z825 u79 79),Z2262,Z4112,(R Z825 u79 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2732,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1736 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z347 u79 79)⟩,⟨Z650,Z2056,Z3937,Z650⟩,⟨Z1038,(R u126 Z2371 126),Z4137,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2814 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1826 98),Z3317,(R u65 Z434 65)⟩,⟨Z718,(R u98 Z2151 98),Z4039,Z718⟩,⟨Z1161,(R u111 Z2465 111),Z1161,Z1161⟩,⟨Z1430,(R (R Z2906 u119 119) u128 128),Z1430,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,Z2919,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),Z3489,(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z2160 98),Z4046,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1182,Z2525,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z211 1),Z1503,(R u126 Z3003 126),(R u1 Z211 1)⟩,⟨(R u15 Z529 15),(R u98 Z1948 98),Z3849,(R u15 Z529 15)⟩,⟨Z796,Z2230,Z4074,Z796⟩,⟨(R u90 Z1264 90),Z2647,(R u90 Z1264 90),(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1629 u31 31) u160 160),(R Z3096 u188 188),(R u15 Z308 15)⟩,⟨Z597,Z2031,Z3916,Z597⟩,⟨Z935,Z2269,Z4120,Z935⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2748 u119 119) u125 125),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z380,Z1778,(R u63 Z3234 63),Z380⟩,⟨(R (R Z670 u79 79) u109 109),Z2080,Z3952,(R (R Z670 u79 79) u109 109)⟩,⟨Z1069,(R u127 (R u111 Z2416 111) 127),Z4156,Z1069⟩,⟨Z1400,(R u63 Z2823 63),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1467,Z2946,(R u65 Z118 65)⟩,⟨Z455,Z1881,Z3496,Z455⟩,⟨(R u15 Z778 15),(R (R Z2193 u47 47) u171 171),Z4054,(R u15 Z778 15)⟩,⟨Z1191,Z2594,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z232 65),Z1529,(R u63 Z3023 63),(R u65 Z232 65)⟩,⟨Z542,(R (R Z1982 u47 47) u167 167),Z3895,Z542⟩,⟨Z817,Z2253,Z4103,Z817⟩,⟨(R u90 Z1271 90),Z2681,(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨(R u15 Z320 15),Z1649,(R (R Z3122 u123 123) u128 128),(R u15 Z320 15)⟩,⟨Z614,Z2046,Z3925,Z614⟩,⟨Z963,Z2342,(R (R Z4127 u45 45) u109 109),Z963⟩,⟨Z1341,(R u126 Z2781 126),Z1341,Z1341⟩⟩,⟨⟨Z398,Z1791,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z398⟩,⟨Z701,(R (R Z2112 u97 97) u109 109),(R (R Z4024 u45 45) u109 109),Z701⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2456 u47 47) u176 176),Z4162,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1413,Z2869,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1490,(R (R Z2964 u123 123) u125 125),(R u65 Z129 65)⟩,⟨(R u90 Z501 90),(R (R Z1903 u97 97) u109 109),Z3613,(R u90 Z501 90)⟩,⟨(R u15 Z782 15),(R u111 Z2201 111),Z4061,(R u15 Z782 15)⟩,⟨Z1228,Z2623,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z239 65),(R u126 Z1536 126),(R u63 Z3030 63),(R u65 Z239 65)⟩,⟨Z554,(R u111 Z1993 111),Z3903,Z554⟩,⟨Z821,Z2258,Z4109,Z821⟩,⟨Z1280,(R (R Z2697 u84 84) u114 114),Z1280,Z1280⟩⟩,⟨⟨Z336,(R (R Z1657 u95 95) u128 128),(R u63 Z3139 63),Z336⟩,⟨Z618,Z2053,Z3931,Z618⟩,⟨(R u18 Z972 18),Z2368,(R (R Z4131 u45 45) u109 109),(R u18 Z972 18)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2802 u86 86) u114 114),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z402,(R Z1796 u97 97),(R u63 Z3272 63),Z402⟩,⟨Z710,(R u34 Z2128 34),Z4032,Z710⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R Z2460 u47 47) u176 176),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R u90 Z1424 90),Z2898,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩⟩,⟨⟨⟨Z185,(R Z1498 u125 125),Z2994,Z185⟩,⟨(R u15 Z519 15),(R u98 Z1936 98),Z3745,(R u15 Z519 15)⟩,⟨(R u15 Z786 15),(R u111 Z2214 111),Z4068,(R u15 Z786 15)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2641 u119 119) u123 123),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u126 (R u90 Z1545 90) 126),(R u63 Z3037 63),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z563 u79 79),Z2019,Z3909,(R Z563 u79 79)⟩,⟨(R Z827 u79 79),Z2265,(R (R Z4114 u45 45) u109 109),(R Z827 u79 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2733,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1739 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z350 u79 79)⟩,⟨Z652,Z2057,Z3938,Z652⟩,⟨(R Z1046 u17 17),(R u126 Z2374 126),Z4139,(R Z1046 u17 17)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2815 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1827 98),Z3325,(R u65 Z437 65)⟩,⟨Z720,(R u98 Z2152 98),(R (R Z4040 u45 45) u109 109),Z720⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 Z2468 111),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1432 90),(R (R Z2907 u119 119) u128 128),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1453,Z2930,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R u98 Z1840 98),Z3491,(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z2161 98),Z4047,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1184,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z225 65),Z1514,(R u126 (R u90 Z3004 90) 126),(R u65 Z225 65)⟩,⟨(R u15 Z530 15),(R u98 Z1949 98),Z3854,(R u15 Z530 15)⟩,⟨Z814,Z2233,Z4075,Z814⟩,⟨(R u90 Z1265 90),Z2652,(R u90 Z1265 90),(R u90 Z1265 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1630 u31 31) u160 160),(R (R Z3118 u123 123) u128 128),(R u15 Z309 15)⟩,⟨Z598,Z2040,Z3918,Z598⟩,⟨Z960,Z2271,Z4121,Z960⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2750 u119 119) u125 125),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z383,Z1779,(R u63 Z3237 63),Z383⟩,⟨Z671,Z2093,Z3956,Z671⟩,⟨(R (R Z1070 u81 81) u86 86),(R u127 (R u111 Z2425 111) 127),Z4158,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1401,(R u63 Z2824 63),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1469 u31 31) u157 157),(R (R Z2959 u123 123) u125 125),(R u65 Z125 65)⟩,⟨(R u90 Z488 90),Z1894,Z3521,(R u90 Z488 90)⟩,⟨(R u15 Z779 15),(R (R Z2195 u47 47) u171 171),(R (R Z4055 u45 45) u109 109),(R u15 Z779 15)⟩,⟨Z1216,(R Z2615 u179 179),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z233 65),(R u126 Z1530 126),(R u63 Z3024 63),(R u65 Z233 65)⟩,⟨Z546,(R (R Z1983 u47 47) u167 167),Z3896,Z546⟩,⟨Z818,Z2254,(R (R Z4104 u45 45) u109 109),Z818⟩,⟨Z1273,Z2690,Z1273,Z1273⟩⟩,⟨⟨Z329,(R (R Z1654 u95 95) u128 128),(R Z3123 u128 128),Z329⟩,⟨Z615,Z2047,Z3928,Z615⟩,⟨(R (R Z964 u81 81) u84 84),Z2344,(R (R Z4128 u45 45) u109 109),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u155 155),Z2782,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z399,Z1792,(R u63 Z3269 63),Z399⟩,⟨Z702,(R (R Z2116 u97 97) u109 109),Z4025,Z702⟩,⟨(R u18 Z1077 18),(R (R Z2457 u47 47) u176 176),Z4163,(R u18 Z1077 18)⟩,⟨(R Z1418 u26 26),(R Z2881 u184 184),(R Z1418 u26 26),(R Z1418 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),Z2965,(R u65 Z130 65)⟩,⟨(R Z507 u66 66),(R u34 Z1910 34),Z3632,(R Z507 u66 66)⟩,⟨(R u15 Z783 15),(R u111 Z2203 111),Z4062,(R u15 Z783 15)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2624,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z244,(R u90 Z1538 90),(R u63 Z3031 63),Z244⟩,⟨Z558,(R u111 Z2002 111),Z3906,Z558⟩,⟨Z822,Z2259,Z4110,Z822⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2699 u84 84) u114 114),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z342,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 Z3220 126),Z342⟩,⟨(R u15 Z620 15),Z2054,Z3935,(R u15 Z620 15)⟩,⟨(R u18 Z981 18),(R u126 Z2369 126),Z4135,(R u18 Z981 18)⟩,⟨Z1381,(R u63 Z2808 63),Z1381,Z1381⟩⟩,⟨⟨Z403,(R u34 Z1800 34),(R u63 Z3273 63),Z403⟩,⟨Z711,(R u98 Z2145 98),Z4035,Z711⟩,⟨(R (R Z1155 u31 31) u151 151),(R u111 Z2462 111),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1426,Z2901,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1499 u95 95) u125 125),(R u90 Z2995 90),(R (R Z190 u66 66) u84 84)⟩,⟨Z522,(R u98 Z1937 98),Z3756,Z522⟩,⟨(R u15 Z787 15),(R Z2220 u123 123),(R (R Z4069 u45 45) u109 109),(R u15 Z787 15)⟩,⟨Z1235,(R (R Z2642 u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1606,Z3071,(R (R Z298 u66 66) u86 86)⟩,⟨(R Z564 u79 79),Z2020,Z3912,(R Z564 u79 79)⟩,⟨(R Z828 u79 79),Z2266,Z4115,(R Z828 u79 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2736,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R Z351 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z351 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z2063,Z3946,(R (R Z666 u79 79) u109 109)⟩,⟨Z1063,(R u126 Z2375 126),Z4153,Z1063⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2817 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1828 98),Z3327,(R u65 Z440 65)⟩,⟨Z721,(R u98 Z2154 98),Z4041,Z721⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2487 u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1433 90),(R (R Z2909 u119 119) u128 128),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
