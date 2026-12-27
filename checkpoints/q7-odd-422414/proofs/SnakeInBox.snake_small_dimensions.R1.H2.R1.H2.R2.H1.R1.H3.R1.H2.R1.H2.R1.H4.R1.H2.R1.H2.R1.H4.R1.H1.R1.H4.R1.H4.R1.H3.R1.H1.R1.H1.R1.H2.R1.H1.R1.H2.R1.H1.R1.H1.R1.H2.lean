import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568376 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737416572945) (lf 66526426882073) (lf 974911)) (node (lf 1187857) (lf 1116998273120764056) (lf 123709823844560) (lf 10469425180)) (node (lf 10537361555) (lf 14228750536) (lf 7584211047) (lf 12885729344)) (node (lf 783718705347707014) (lf 53331750412305) (lf 16443416757) (lf 783718705347707014))) (node (node (lf 13355901063) (lf 132504104607913) (lf 136904298930329) (lf 3293443)) (node (lf 14161191059) (lf 846779546229620890) (lf 4353927054535982596134) (lf 13825761358)) (node (lf 846763051944411276) (lf 14027399367) (lf 1974385) (lf 13825294414)) (node (lf 32438747504683) (lf 123709085524113) (lf 16577880295) (lf 32438747504683))) (node (node (lf 10403045515) (lf 1089970077883973778) (lf 120960373571738) (lf 85771570872336)) (node (lf 47832447000599) (lf 106115557073053) (lf 1908841) (lf 123156980039726)) (node (lf 35736342732817) (lf 7315529805) (lf 1085498367919587536) (lf 136354475212896)) (node (lf 11611234445) (lf 1089988771796639890) (lf 136905641238713) (lf 11611234445))) (node (node (lf 9731956875) (lf 4353710855362368028694) (lf 15101305037) (lf 10939990040)) (node (lf 119309428007061) (lf 4722659250934311682080) (lf 67627280851043) (lf 16643981366)) (node (lf 1384611) (lf 114912858300615) (lf 133605898215603) (lf 1384611)) (node (lf 131403519221931) (lf 4353854988144777674774) (lf 16376496316) (lf 131403519221931)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 119311441764505) (lf 4722915986902753198142)) (node (lf 114908697059465) (lf 33539064487979) (lf 1859683) (lf 117658213859356)) (node (lf 12550627475) (lf 127007486189767) (lf 7449960527) (lf 133053792796736)) (node (lf 11879653543) (lf 132505178595533) (lf 8121147495) (lf 11879653543))) (node (node (lf 92918464454791) (lf 8855301943827497320616) (lf 9150593986187843240088) (lf 3309861)) (node (lf 12013756563) (lf 35738222026797) (lf 128108608643271) (lf 15436374118)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 4722875450107926020144) (lf 123159664394326)) (node (lf 58827026554891) (lf 8855378520966094717072) (lf 2039929) (lf 58827026554891))) (node (node (lf 13624369291) (lf 12685058227) (lf 53332555702301) (lf 102264245534736)) (node (lf 118207768879251) (lf 12684992669) (lf 132506789404873) (lf 133052584837166)) (node (lf 53328528744465) (lf 13758980237) (lf 1085497268139327664) (lf 133056342933606)) (node (lf 15906250925) (lf 16443416787) (lf 1121531563521933496) (lf 15906250925))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 14832738461) (lf 105563317338136)) (node (lf 972878684850667668) (lf 106115490054320) (lf 4501501009324950700074) (lf 117660227125306)) (node (lf 1482921) (lf 131405666967695) (lf 1099011914909499570) (lf 1482921)) (node (lf 131403384971407) (lf 135804116164807) (lf 134156258083004) (lf 131403384971407)))) (node (node (node (lf 9597689991) (lf 132503030849705) (lf 136903762043081) (lf 8658034785)) (node (lf 7674638247921714299016) (lf 4501284809600976371738) (lf 15436898466) (lf 131951865233436)) (node (lf 1532059) (lf 127008023109831) (lf 7449731119) (lf 15033172035)) (node (lf 12416589993) (lf 114912858284177) (lf 7986896983) (lf 12416589993))) (node (node (lf 110512261243017) (lf 63225610018867) (lf 14832787659) (lf 3318163)) (node (lf 99516339626131) (lf 106115557187757) (lf 131407143297191) (lf 16241680498)) (node (lf 10335993998) (lf 15638012041) (lf 132507192107185) (lf 131955757547606)) (node (lf 102816082649227) (lf 133605092925651) (lf 4722911483303528431672) (lf 102816082649227))) (node (node (lf 95118293082253) (lf 12416622741) (lf 15101304989) (lf 117657408552976)) (node (lf 14429642899) (lf 4362592303) (lf 136905372803273) (lf 548918)) (node (lf 352291) (lf 15906611405) (lf 4501537042520553046066) (lf 16643981418)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 8255332459) (lf 8707709976289488486540))) (node (node (lf 11745222795) (lf 136902151184565) (lf 1843297) (lf 123155503644696)) (node (lf 1269787) (lf 581699) (lf 13429734148748914294828) (lf 12483117114)) (node (lf 30239724216359) (lf 131405532684431) (lf 13724918087123332661300) (lf 30239724216359)) (node (lf 1071953480082833550) (lf 1108004270019068102) (lf 1056863) (lf 1071953480082833550)))) (node (node (node (lf 10134610055) (lf 106114751766673) (lf 123709622493337) (lf 8657838145)) (node (lf 3422740499) (lf 846779546229620890) (lf 893029) (lf 1335350)) (node (lf 103914386186389) (lf 963883583378350214) (lf 16040911055) (lf 16643981379)) (node (lf 15637881001) (lf 132506252353741) (lf 7986667575) (lf 15637881001))) (node (node (lf 1138699) (lf 133603213615283) (lf 14765670602) (lf 3342701)) (node (lf 810733705035423890) (lf 12685107373) (lf 8781695141208057757862) (lf 105564793733166)) (node (lf 10335993998) (lf 13758980235) (lf 132507057856721) (lf 126458870415456)) (node (lf 837765199679471754) (lf 16309215443) (lf 136905775554745) (lf 837765199679471754))) (node (node (lf 918828892453732493) (lf 9002857885867424759956) (lf 14832738461) (lf 131951059927056)) (node (lf 101715094462613) (lf 1581121) (lf 1117024664621465800) (lf 15435874358)) (node (lf 1400995) (lf 4058707078566841499718) (lf 135806129692883) (lf 1400995)) (node (lf 4058562945784431853582) (lf 1761367) (lf 16443613373) (lf 4058562945784431853582))) (node (node (lf 13892706439) (lf 136902151184537) (lf 4722803383716721328160) (lf 133051108442136)) (node (lf 10537361547) (lf 11953940565911115726914) (lf 15906480301) (lf 12885450816)) (node (lf 96218610196615) (lf 1071971074416623758) (lf 16443662549) (lf 96218610196615)) (node (lf 35737416622097) (lf 1108003719927611542) (lf 1007711) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 62126769446953) (lf 66526963769369) (lf 909407)) (node (lf 97316511015053) (lf 1116994424494424216) (lf 15101296856) (lf 102265050841116)) (node (lf 102814874558603) (lf 1630279) (lf 7584211023) (lf 126456722931776)) (node (lf 1035920284480454790) (lf 62127843434513) (lf 1117027414004367540) (lf 1035920284480454790))) (node (node (lf 13356032135) (lf 132503030800529) (lf 136903761928345) (lf 3350935)) (node (lf 10403111059) (lf 102816283967642) (lf 4353927054535982366758) (lf 14362001443)) (node (lf 990878240020267148) (lf 14564270279) (lf 62129856716849) (lf 131955220676686)) (node (lf 58827026571307) (lf 132505178546321) (lf 16577880279) (lf 58827026571307))) (node (node (lf 11476787339) (lf 7852171315) (lf 14094516378) (lf 10939924496)) (node (lf 47832446984211) (lf 12953559213) (lf 66528037642343) (lf 126455514972206)) (node (lf 53328528777233) (lf 14027432139) (lf 1085498367919587504) (lf 868453)) (node (lf 15906218155) (lf 7852433491) (lf 136905641107641) (lf 15906218155))) (node (node (lf 113809185431691) (lf 4353710854812276670486) (lf 123709890863261) (lf 95667712540696)) (node (lf 119309428007049) (lf 4722659250934043246624) (lf 67627280851019) (lf 105565599039546)) (node (lf 1417379) (lf 131405666967755) (lf 1108019665061036242) (lf 1417379)) (node (lf 97318524477583) (lf 4353854987594686316566) (lf 16376365244) (lf 97318524477583)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 123709622509769) (lf 2023663)) (node (lf 114910844559497) (lf 4501284810151336230954) (lf 63229100089443) (lf 123155772080156)) (node (lf 1269907) (lf 113812943986823) (lf 7449960495) (lf 136352327729216)) (node (lf 12416524455) (lf 114912858316945) (lf 8121147479) (lf 12416524455))) (node (node (lf 92919001325703) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 3326245)) (node (lf 14161240211) (lf 35738222026781) (lf 135805324288167) (lf 868387)) (node (lf 990895282651824268) (lf 14027399305) (lf 4722875450107657584688) (lf 14362124374)) (node (lf 102816082665643) (lf 8855446076609772716176) (lf 66528440295513) (lf 102816082665643))) (node (node (lf 13624500363) (lf 12148170901) (lf 15101305045) (lf 105562780467216)) (node (lf 10268893319) (lf 7084401006900703232156) (lf 132506789404841) (lf 136351119769646)) (node (lf 53330676293657) (lf 14832771277) (lf 1990771) (lf 136354877866086)) (node (lf 12684992653) (lf 14295916693) (lf 1121531563521802424) (lf 12684992653))) (node (node (lf 11745239183) (lf 66524279136281) (lf 6510338135) (lf 10201096216)) (node (lf 7969822186296669536392) (lf 12953551032) (lf 4501501009324950503466) (lf 123157785346106)) (node (lf 1482925) (lf 131405532717255) (lf 1108019114164240562) (lf 1482925)) (node (lf 792729753094504590) (lf 118211661586583) (lf 1056891) (lf 792729753094504590)))) (node (node (node (lf 10134560903) (lf 106114751783057) (lf 119311441666201) (lf 8658034753)) (node (lf 936845489248256140) (lf 103916399648923) (lf 16242204834) (lf 133051376877596)) (node (lf 12550627475) (lf 118211393151111) (lf 16175194343) (lf 15435874371)) (node (lf 11879653513) (lf 132506252353743) (lf 7986896951) (lf 11879653513))) (node (node (lf 756688309946753158) (lf 63225878470707) (lf 14832787611) (lf 3162467)) (node (lf 117110136283283) (lf 106115557187741) (lf 135805189808295) (lf 16644333688)) (node (lf 1261718) (lf 8560262142083443769480) (lf 132507192074449) (lf 133055269191766)) (node (lf 837765199746654370) (lf 118211795902611) (lf 4722911483302723125304) (lf 837765199746654370))) (node (node (lf 112710479126669) (lf 16443187381) (lf 1810645) (lf 123154966773776)) (node (lf 14429642887) (lf 4228341815) (lf 136905372803241) (lf 13825065014)) (node (lf 417827) (lf 14832738445) (lf 4501537042520552914994) (lf 133057014022256)) (node (lf 1433647) (lf 16443482325) (lf 8255332411) (lf 1433647))) (node (node (lf 13892706443) (lf 136901614280857) (lf 4722803383716721393744) (lf 126454038577176)) (node (lf 32437539397651) (lf 614467) (lf 16175177933) (lf 131953878499386)) (node (lf 30239724199943) (lf 1071971074416656582) (lf 16712114419) (lf 30239724199943)) (node (lf 1071952929991475342) (lf 972895731106496662) (lf 1056831) (lf 1071952929991475342)))) (node (node (node (lf 11208351879) (lf 132504104607917) (lf 136903762026649) (lf 3162371)) (node (lf 5570453523) (lf 103366643826858) (lf 958565) (lf 12482723875)) (node (lf 121506572230805) (lf 1035941177416278150) (lf 16040911023) (lf 117661569302606)) (node (lf 15637749897) (lf 123709085556881) (lf 16712130803) (lf 15637749897))) (node (node (lf 9597722763) (lf 133603213598867) (lf 120960373571738) (lf 3178869)) (node (lf 954862087250813074) (lf 12685107357) (lf 9076843046387410583718) (lf 11677491246)) (node (lf 18143888220177) (lf 13893197963) (lf 132507057856689) (lf 15033253984)) (node (lf 4094042157) (lf 14430134419) (lf 136905775456473) (lf 4094042157))) (node (node (lf 1171471) (lf 65424633258023) (lf 1810589) (lf 133050571571216)) (node (lf 119307280507029) (lf 2398355985748246003744) (lf 1080992019110232232) (lf 868406)) (node (lf 1466531) (lf 4058707078566841499662) (lf 135806129692851) (lf 1466531)) (node (lf 4058562945784431820814) (lf 52232641470487) (lf 16443482301) (lf 4058562945784431820814))) (node (node (lf 113811198697607) (lf 136901614182553) (lf 4722803383716452892704) (lf 136349643374616)) (node (lf 12550643867) (lf 1679561) (lf 131957301805228) (lf 113262583201856)) (node (lf 127005338443943) (lf 1071970524325265550) (lf 16443662517) (lf 127005338443943)) (node (lf 62126769446959) (lf 1777753) (lf 1007679) (lf 62126769446959))))) (node (node (node (node (lf 1204359) (lf 62126769446929) (lf 123709622509781) (lf 909375)) (node (lf 114908697059469) (lf 1116998273120665752) (lf 15101296848) (lf 105563585773596)) (node (lf 10537361547) (lf 56630687948871) (lf 7584210991) (lf 12885770304)) (node (lf 1035923583015338118) (lf 62128917192721) (lf 2023543) (lf 1035923583015338118))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 9150593986187843240136) (lf 3178789)) (node (lf 12013723795) (lf 1548349) (lf 4353927053985891008550) (lf 14362632278)) (node (lf 990895282651873428) (lf 15638012103) (lf 4722875450107926216784) (lf 133054732320846)) (node (lf 32438747488267) (lf 132506252353681) (lf 16577781975) (lf 32438747488267))) (node (node (lf 13624270987) (lf 7852204085) (lf 1810525) (lf 95667175669776)) (node (lf 47832446984199) (lf 12953559197) (lf 108807456308923179341512744) (lf 11677810734)) (node (lf 53330676293661) (lf 14832738507) (lf 1085498367919390896) (lf 15435907174)) (node (lf 12685025453) (lf 14564368595) (lf 136904835801273) (lf 12685025453))) (node (node (lf 9731956871) (lf 1515577) (lf 15101304989) (lf 10200989720)) (node (lf 828746454143238280) (lf 106115557171377) (lf 67627280850987) (lf 12482797626)) (node (lf 1482915) (lf 114912858300559) (lf 1108019665061036210) (lf 1482915)) (node (lf 131403519221903) (lf 135804250415315) (lf 15839494332) (lf 131403519221903)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 136904298930391) (lf 2015470)) (node (lf 792713258540826760) (lf 4501284810151336230938) (lf 106993846205060452603936802) (lf 126454307012636)) (node (lf 12550627467) (lf 127008023060679) (lf 7449927759) (lf 13825065027)) (node (lf 11342766217) (lf 123709085573321) (lf 8121147447) (lf 11342766217))) (node (node (lf 92919001391241) (lf 8855301943827363070096) (lf 9150593986187843141784) (lf 3277107)) (node (lf 14161436819) (lf 35738221977629) (lf 128108608413863) (lf 1335402)) (node (lf 10403111055) (lf 15638143177) (lf 132507192107241) (lf 126458199326806)) (node (lf 96218878664843) (lf 1728595) (lf 4722911483303528562776) (lf 96218878664843))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 15101305037) (lf 9664225296)) (node (lf 14429659287) (lf 4362592315) (lf 136904835915977) (lf 12482723894)) (node (lf 53330676293649) (lf 15906513101) (lf 67627817787443) (lf 16107044970)) (node (lf 15906349229) (lf 14832836821) (lf 1121531562716496056) (lf 15906349229))) (node (node (lf 13892722831) (lf 66524816023577) (lf 6510338127) (lf 113259898847256)) (node (lf 972878684850667656) (lf 12953551024) (lf 4501501008774590709802) (lf 12483076154)) (node (lf 98967590600866) (lf 113813078204559) (lf 2007157) (lf 98967590600866)) (node (lf 1071953480082866342) (lf 135804116164759) (lf 1056887) (lf 1071953480082866342)))) (node (node (node (lf 11208302727) (lf 132504104607919) (lf 136903762043033) (lf 8657969249)) (node (lf 936845489248256136) (lf 103916399583387) (lf 827491) (lf 136349911810076)) (node (lf 12550627467) (lf 127007486173319) (lf 16175194319) (lf 868419)) (node (lf 15637815465) (lf 123709085573265) (lf 7986798679) (lf 15637815465))) (node (node (lf 900812294115631238) (lf 92487031319405306755432466) (lf 14832722075) (lf 3309923)) (node (lf 99516339658901) (lf 12953559227) (lf 9076870068535266394310) (lf 11677384750)) (node (lf 1261710) (lf 1663051) (lf 132507192074417) (lf 136353804124246)) (node (lf 783720904639398026) (lf 16309199059) (lf 136905775554793) (lf 783720904639398026))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 14832803997) (lf 126453501706256)) (node (lf 963853893275631750) (lf 4228341807) (lf 132506789159081) (lf 14362001462)) (node (lf 811043) (lf 15906480269) (lf 4501537041969656250418) (lf 136355548954736)) (node (lf 61026184060967) (lf 14832803989) (lf 8255266875) (lf 61026184060967))) (node (node (lf 113811198697611) (lf 106115288604825) (lf 3579091739248066953248) (lf 10201415704)) (node (lf 32437539397643) (lf 680003) (lf 16175177901) (lf 133053390143546)) (node (lf 56628540203047) (lf 936862535504150670) (lf 136905641320661) (lf 56628540203047)) (node (lf 1450033) (lf 1108004270019068054) (lf 1007735) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 132503030833297) (lf 136904298930377) (lf 3187075)) (node (lf 10134659219) (lf 103366643826842) (lf 1892455) (lf 12483584058)) (node (lf 103914386186381) (lf 1035945575462789254) (lf 16040714415) (lf 123159127523406)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 16712130791) (lf 8560118009301034123400))) (node (node (lf 10403029131) (lf 837768498751226002) (lf 14765670554) (lf 3187075)) (node (lf 954862087519248530) (lf 106115557138589) (lf 9076870068535266164902) (lf 113261375242286)) (node (lf 35736342732825) (lf 113263389532298) (lf 132507057660081) (lf 131956428636256)) (node (lf 11879686315) (lf 133605092909203) (lf 136905775456441) (lf 11879686315))) (node (node (lf 43433863553039) (lf 4353710855362368127014) (lf 15101305045) (lf 136349106503696)) (node (lf 119307280507017) (lf 4722659250934311747632) (lf 1117020816129196200) (lf 16107044918)) (node (lf 1859747) (lf 4058707078566841466894) (lf 134706483585203) (lf 1859747)) (node (lf 4058562945234340462606) (lf 4353854988144777773126) (lf 15906611389) (lf 4058562945234340462606))) (node (node (lf 13892968591) (lf 864792845361676440) (lf 4722803382616941264928) (lf 10940022812)) (node (lf 1286299) (lf 1745097) (lf 1957999) (lf 117660629778496)) (node (lf 127004935774343) (lf 1712209) (lf 16712114389) (lf 127004935774343)) (node (lf 62125695688721) (lf 66526963769431) (lf 974959) (lf 62125695688721))))) (node (node (node (node (lf 1335431) (lf 106114751783085) (lf 136903762043093) (lf 778303)) (node (lf 97316511015049) (lf 1531963) (lf 15101264080) (lf 113260167282716)) (node (lf 12550643867) (lf 118211393167559) (lf 7449960551) (lf 131954281152576)) (node (lf 1384489) (lf 123709085573325) (lf 8121147507) (lf 1384489))) (node (node (lf 84122371432583) (lf 7084346957107568115856) (lf 8265118743802991411352) (lf 3260709)) (node (lf 14161207443) (lf 35738222026805) (lf 131407277777123) (lf 15033720928)) (node (lf 990895282651873420) (lf 14564335817) (lf 4722875450107926216752) (lf 136353267253326)) (node (lf 58827831894059) (lf 8265082710607389065360) (lf 1117028513516142806) (lf 58827831894059))) (node (node (lf 11476885643) (lf 12416622771) (lf 53332555767837) (lf 9664118800)) (node (lf 10268893331) (lf 12685058205) (lf 136905372803303) (lf 131953073193006)) (node (lf 35736342700049) (lf 15906480331) (lf 1085498367650955440) (lf 131956831289446)) (node (lf 11879686285) (lf 14832804051) (lf 1121531563521933528) (lf 11879686285))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 14832803997) (lf 102264782405656)) (node (lf 972861642219094152) (lf 106115490054320) (lf 4501501009324950700106) (lf 113262180548666)) (node (lf 1417385) (lf 114912858267791) (lf 1108019665060905138) (lf 1417385)) (node (lf 131403384971431) (lf 119311441748119) (lf 134156258083004) (lf 131403384971431)))) (node (node (node (lf 89070240874630) (lf 97318524493969) (lf 123709622509721) (lf 8658034801)) (node (lf 936828446616682632) (lf 4501284810151336165402) (lf 106994141352965631956762658) (lf 10469851164)) (node (lf 1269899) (lf 118210990497927) (lf 7449927727) (lf 14362001475)) (node (lf 15637749927) (lf 132505178595529) (lf 7986896999) (lf 15637749927))) (node (node (lf 110512261177481) (lf 1466419) (lf 9150593986187708924056) (lf 3293509)) (node (lf 86321931657363) (lf 106115557187765) (lf 131407143526599) (lf 16107462768)) (node (lf 10335993998) (lf 14564270217) (lf 132507192107217) (lf 14362165334)) (node (lf 102815948431499) (lf 14430150867) (lf 4722911483303528562744) (lf 102815948431499))) (node (node (lf 86321394720907) (lf 12685090997) (lf 1843421) (lf 113259361976336)) (node (lf 118207768879239) (lf 4362592311) (lf 136904835915945) (lf 12885426230)) (node (lf 319523) (lf 14027432077) (lf 4501537042520553046098) (lf 16241279082)) (node (lf 15906218125) (lf 16443449557) (lf 1121530463204868280) (lf 15906218125))) (node (node (lf 113811198713999) (lf 106115288703129) (lf 6376054863) (lf 117657945423896)) (node (lf 972878684850651272) (lf 12953518256) (lf 1941613) (lf 126456320278586)) (node (lf 1368103) (lf 131405532717199) (lf 66528306159669) (lf 1368103)) (node (lf 1071953480082866318) (lf 135804116066455) (lf 1056879) (lf 1071953480082866318)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 136904298930389) (lf 8657969217)) (node (lf 936845489248239752) (lf 102816351084699) (lf 860261) (lf 11678277678)) (node (lf 86322065875085) (lf 127008023044231) (lf 16175194287) (lf 16107044931)) (node (lf 12416524425) (lf 132505178595473) (lf 7986798647) (lf 12416524425))) (node (node (lf 900812294652502150) (lf 102816485367955) (lf 14161633435) (lf 3309929)) (node (lf 117108525703317) (lf 12685107381) (lf 9076870068535266394278) (lf 102266258800686)) (node (lf 1228942) (lf 13893214411) (lf 132507191877809) (lf 15033213024)) (node (lf 837764100167843978) (lf 14295916691) (lf 136905775554777) (lf 837764100167843978))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 1810637) (lf 9664544784)) (node (lf 1253401) (lf 4228309039) (lf 136904835670185) (lf 15033172022)) (node (lf 1368227) (lf 1695823) (lf 135806129692899) (lf 136355683172466)) (node (lf 4058562945784431853606) (lf 9003002018649834406036) (lf 16443613405) (lf 4058562945784431853606))) (node (node (lf 11745222791) (lf 136902151184553) (lf 4722803383716721393696) (lf 131951596797976)) (node (lf 10537361555) (lf 811075) (lf 132507057627309) (lf 136351925076026)) (node (lf 56628540137479) (lf 1071971074416656526) (lf 136905641320629) (lf 56628540137479)) (node (lf 35737416622121) (lf 1108004270018969750) (lf 1007727) (lf 35737416622121)))) (node (node (node (lf 11208417415) (lf 106114751733905) (lf 123709622395033) (lf 3285391)) (node (lf 10403094675) (lf 103366643761306) (lf 4353927054535982596166) (lf 12886237248)) (node (lf 121508719730837) (lf 7047094345) (lf 1080995317645164718) (lf 126457662455886)) (node (lf 1400875) (lf 132506252353737) (lf 16712130775) (lf 1400875))) (node (node (lf 13624254603) (lf 1089973376486105250) (lf 14765605018) (lf 83572547584016)) (node (lf 1237015) (lf 12953559221) (lf 9076870067985174806694) (lf 117659421818926)) (node (lf 53328528777241) (lf 1679437) (lf 132506789224625) (lf 133055940280416)) (node (lf 12684992683) (lf 16309182611) (lf 136905641238745) (lf 12684992683))) (node (node (lf 43433863536647) (lf 4353710855362368126998) (lf 123709890928797) (lf 85772107743256)) (node (lf 101715094446217) (lf 4722659250934311747616) (lf 1117024664621220008) (lf 16241279030)) (node (lf 10773348927599370633250) (lf 4058707078016750108686) (lf 135805995212979) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 4353854988144777773078) (lf 16376496348) (lf 97318524510351))) (node (node (lf 7600842263877932630150) (lf 1116998273120764072) (lf 123709890961617) (lf 95667980976156)) (node (lf 102814874558611) (lf 1745101) (lf 7584211051) (lf 123158187999296)) (node (lf 127005338427527) (lf 62128917192783) (lf 16712114357) (lf 127005338427527)) (node (lf 62126769446957) (lf 53332287348761) (lf 974943) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b023acc3b907e1 0x1ae23adc65303fa 0x192a3aec1fd040a 0x1d763ae864503f6) (w 0xdfc281846d06b1 0x1404281871e8ebf 0x1d8e19383008ec3 0x1d961bd832106ed)) (q (w 0x14aa3b3c589093d 0x141436147698eba 0x143c363476b8e8e 0xb8a3b5c76b0a02) (w 0x5d4252476d83f2 0x1ce426187408edf 0x1dce20983008ee3 0x16b626185890b59))) (q (q (w 0x1dd616882cf0d69 0x18223bbc2690b61 0x9a412e47798a02 0x63c26f477b859e) (w 0x1dfe00c83788efb 0xde43c0c3430ec5 0xe2c1c883008f07 0x1e1e18183dc8f0b)) (q (w 0x961b2832b0049 0x11ea3c4c17503ad 0x7ec171478b86fa 0x4dc05181348f1b) (w 0x1e4606581368f1f 0x1e4e1c2814908f5 0x1e5616682cf0d99 0x1e5e2c4858b0e59)))) (q (q (q (w 0x1e6627f85070e8d 0x1e5c3a585950e69 0x1b2c2c586be8f2f 0x162c2cc86e08f37) (w 0x1cd42c686d48f3b 0x1e0c1bd479d8f3a 0x16242c686d88f07 0x1b842cb874a8f3f)) (q (w 0x10421f479f8f3e 0x1e8e0d381d88f43 0x1e960ad823b001d 0x1e9e190832707ed) (w 0x162428384c30945 0x1eae123823c8f53 0x6fc3d6c1c30bc1 0x1ec622786fe8f5f))) (q (q (w 0x1e023d9c2c5024d 0x120c24287b5878a 0x17323dbc43f087a 0x15cc2b347b9882a) (w 0x1ef6137816c8f77 0x171a3dfc393090d 0x169430647c189a2 0x1f1606681368f87)) (q (w 0x1afc3e3c0cd0265 0x1f2e03e81348f93 0x1b4a3e6c6a5001d 0x3a3e7c6b500fa) (w 0x1ad434c87d180e2 0x1f5616682e08fa7 0x121a3ebc22105dd 0x186437547d9873e))))) (q (q (q (q (w 0x1a7c00747db8dc6 0x1f7e353800e8fbb 0x3e43f0c69d001d 0xe3418047e381ee) (w 0x121c3f2c46108ba 0xc441b947e78906 0x1fae1c384848fd3 0x107c20c830108c2)) (q (w 0x117418047ed8fce 0xbb23f8c4610fdf 0x1fce16185e50392 0x1bea3dec2750f79) (w 0xcdc21f47f58676 0x10243b947f788ae 0xee42d183f08ee7 0x1fee22787b68ff3))) (q (q (w 0x1ff63ef80730e39 0x1a9438d8073001d 0x1ca23ffc7fd08d6 0x1ffc400c46d08de) (w 0x4cc06380cd0fff 0x1f43604803826a 0x99413048058e3a 0x1bfc23586fc900f)) (q (w 0x1c6c03e86be9013 0x1ae2405c80508d6 0xc02406c6fb0a3a 0x204637d880f870e) (w 0x42c409c10f001d 0x205e23786a5102b 0x113c24287810871 0x206e1a685de9033)))) (q (q (q (w 0x1b4a40ec3010b06 0x3a40fc7270b1a 0x81c17648218d32 0x1cd2412c2c31047) (w 0x209e37e86d504d2 0x1b82414c4570601 0x20ae36b86d507fa 0x1d02416c4150b95)) (q (w 0x20be36b86ff04d2 0x4d2418c07d0271 0x20d6086883380e6 0x5b241bc7ed0da5) (w 0xac43de4839840e 0x7ba41dc6cd0d32 0x81c35b483d80fa 0x1a7436687bd05ae))) (q (q (w 0x8d430f862c907f 0x1a940b642358c4e 0x5640ad829a8c3f 0xb0c17646278f7a) (w 0x103c210879c8c5b 0x141428784c49083 0x57c311862a898b 0x18ae053843c8c47)) (q (w 0x1ae4421c0710269 0x1b3c3ee82d7021a 0x31c09948458dc6 0x2114424c109108f) (w 0x15cc2e548458dc6 0x20e610688389097 0xac417481bd0535 0x213e15a829c909b)))))) (q (q (q (q (q (w 0x1ba2428c1110271 0x1f72429c6eb08d6 0x1bec1dd885580e6 0x1cc03886bc90af) (w 0x216e038813890b3 0x1ae242ac8550df5 0x1b3c03e885d85ae 0xb3c3e7485f8df6)) (q (w 0x1b5a42fc85f05a2 0x1c2a430c6ff059e 0x1d02431c6cf0b1a 0x1832432c6d70b1a) (w 0x85417448678a3a 0x21ae2b9856490d3 0x4cc09a80d10fa1 0x198c03e866c8fa3))) (q (q (w 0x21be085813290db 0x21c62cd85730b8d 0x21ce30786170e15 0x21d639884c70e59) (w 0x21de30786150e81 0x21e637f86110e15 0x21e430c86130e81 0x5ec26584bc90f3)) (q (w 0x1b5c30886e090f7 0x5b441c862c90fb 0x1b1a316c6a70d82 0x121241cc6c3098e) (w 0xe1c1bb887f868a 0xbb2440c07d0a3a 0x221616188838436 0x2f2443c59f0b99)))) (q (q (q (w 0x47e12a83d5023e 0x46405e4889813a 0xcec21c4119813e 0x1a4c15586f49117) (w 0x1ae428886fa911b 0x224634b800e911f 0x27c1ea811b0179 0x224e350800e8237)) (q (w 0x225639c86110e95 0x1d444bc1b103dd 0x150c19484dc9133 0x14043a6489b8a8a) (w 0x18443aa489d8a0e 0x151a43bc8770e7a 0x1b1a44fc327065a 0x1b12450c74d0a16))) (q (q (w 0x2286450850509fe 0x228e35f83fd0d95 0x1b04452c50b0e75 0xe3c2648332914f) (w 0xbf417f83aa9153 0xa0c0c882ec9157 0x22b612985b90502 0xa3a457c31506f1)) (q (w 0x5a414048b1834e 0x5ac1414281850a 0x17c43b6428582ce 0xeb422148b38c0e) (w 0x10042d848b5866a 0x22e6119828c916f 0x1cf245dc1110539 0x44409948bd8a86))))) (q (q (q (q (w 0x9fa460c0cd117f 0xcf2461c16702d6 0x231621e8443068a 0x10c09a48c780fa) (w 0x232e0a282de9193 0x4ca466c079001d 0xeb42a748cf81a2 0x234e20185b091a3)) (q (w 0x17e446ac2330aa1 0x2366117855091af 0x3a46dc1f503b1 0xcec46ec0d301a2) (w 0x1d2246fc4430272 0x1cca470c5a50b46 0x2386470872d0b42 0x4d405180d31025))) (q (q (w 0x93c14e4813826e 0x44409a48e3848e 0x239e068886e91cb 0x237e09c83ed11bd) (w 0x1baa474c23304c5 0x69c0ee48eb91ca 0x23be303860311db 0xa8c478c1bf0369)) (q (w 0x44403988f3853a 0x1a9c237871d11eb 0xa8c02188f091ef 0x1a9c08888f1853a) (w 0x189431e861a91f3 0x68c0d4815f0002 0x23ee08882a28353 0x23e411d80790ff9)))) (q (q (q (w 0x23e62d188010e3a 0x1f7c08583bb1189 0xd5c400807100ee 0x231a402c8050d82) (w 0x1dc449810b0776 0x154247ec8590d7a 0xf6c12f48ff8bf2 0x240630385f90aa6)) (q (w 0x8bc11988f70dd5 0x1ba403e88f49207 0x11ac23686a50e36 0x200c135867091eb) (w 0x74c4818728920b 0x1cfc36b88011016 0xf6c2aa49038b36 0x1d021edc2630bf2))) (q (q (w 0xf4405e4905920a 0x24261978034920f 0x1f32485c0190265 0x1e403988030216) (w 0x1d2c2d28734921b 0x16742cf872c921f 0x8cc47a490f921e 0x1f342c280a511fe)) (q (w 0x11b438d807300f2 0x9a4382491188d6 0x167c39949138ea2 0x168c39a49158b36) (w 0x1b7a48bc9150eae 0x248cc6d50b46 0xc7230dc61d0c36 0x2406a461d8642))))))) (q (q (q (q (q (q (w 0x3f409a491b8006 0xac40de82e8923b 0x11f248fc1b9036a 0x8cc48b49218806) (w 0x1614130826304d6 0x234e13588d29247 0xde2492c91b0271 0x18ac09c49278042)) (q (w 0x43c492462b8216 0x24ae08587de9253 0xdda496c26b04c1 0xcec30ec37b0c3a) (w 0x182c06380cb0fbe 0x24c60de81b6925f 0xb7a499c01f026d 0x24c40f84935904e))) (q (q (w 0x5d435f493783e6 0xa9416f493991c2 0x24f60fa82e29277 0x182c0ab815903e5) (w 0x24fc3058936927f 0x99c134867a926f 0x250e24584ec9283 0x1b2a4a2c0071025)) (q (w 0x1ae24a3c6f7034e 0x1c924a4c6b504d2 0x1b4a4a5c73f08da 0x1c9a4a6c6d708da) (w 0x10f24a7c74108da 0x122c46b49518222 0x254e0ba826091af 0xc024aac26b0b61)))) (q (q (q (w 0x8cc1484957871e 0x7724acc6070bf2 0x99c337495b82ea 0x1e409b495d9012) (w 0x8cc15186ea92bf 0x1cfc36b8961845e 0xca41d349638b46 0x1c6a4b2c5430a8a)) (q (w 0xb8a4b3c71d08d6 0x213c375496984d2 0x9724b5c22f0466 0x15b42a8496d82ea) (w 0x5bc0cf81f292df 0x25ce01181f092e3 0x17c44bac2ab05bd 0x8cc12e49778c0e))) (q (q (w 0x25ee19885ce92f3 0x1b844bec59f0da9 0x260636b846b12ff 0x7624c1c2330aa9) (w 0x114c414498583fa 0x110a4c4c439130f 0xfa4187898b902a 0x259e4008966931b)) (q (w 0x263e303860312b5 0x843e6846b0fbd 0x29c099499187de 0x265608584431327) (w 0x265e0b585830f5d 0xfca4ccc17503b5 0x23ba4cdc7730192 0x265c0da499d82ea))))) (q (q (q (q (w 0x267e219829e932f 0x23c414f82b70481 0x268e05f82609343 0x222a4d2c1130879) (w 0xdec1f48307130e 0x261a4d3c60b0676 0xdec21c89a9860e 0x69c4ac49ab8c16)) (q (w 0x26be39f86eb135b 0x26c62f282570bbd 0x182c0e181c903dd 0x6fc0e281ee9367) (w 0x182c4d985e5136b 0x26e60c481ee936f 0x7c0c149bb8306 0x182c0f781f30312))) (q (q (w 0x26ae1f489aa937b 0x182c49b804703e5 0x26364c68300937f 0x1a844c649c18d4e) (w 0x114c22b89c108da 0xfa61f489ab0872 0x17942ef82570b05 0x10d417f8347131b)) (q (w 0x1242d1859f067a 0x1a5c245876e9357 0x1a6435486b1127e 0x26ac189800f0d5a) (w 0x168c2d286030b0a 0xfa4024810b0606 0x139a1f4c3ef0272 0x1e041e785df09de)))) (q (q (q (w 0x17e406983ef87e6 0x10dc4d583790c06 0x182c1f48335086a 0x3c49f88909383) (w 0x2706024810b1382 0x26b434e88dd07dd 0x3c430185f91382 0x10dc4d583790222)) (q (w 0xfa419a8049086a 0x7bc36249c38c16 0x9740db853d02ea 0x177c13581cd09f6) (w 0x1e041e786750bc6 0x237411983f30ee6 0x1ab43a889c58de2 0x167c30385851386))) (q (q (w 0x26ac1bc83370222 0xfa40248435086e 0x26b44e049c38c16 0x16944e187450dde) (w 0x13aa4e0c11101e2 0xa9414649c3834e 0xfcc3c083cf0bc6 0x1aa437788dd0466)) (q (w 0x169430385f90916 0x26ac1bc811101e2 0xfa40248435086e 0x1d124e0c9c10c16) (w 0x27043568751138a 0x16942cf86070b0a 0x26ac1bc83370222 0xfa40248435086e)))))) (q (q (q (q (q (w 0x270c36449c18c16 0x13ec0db853d03de 0x178c2ef84ef039a 0x23741f98781079e) (w 0x17e43a786b10dea 0xcdc08885a30c06 0x10d421b89ab06f2 0x182c1f483350092)) (q (w 0x237424583ee938b 0x270436d86990db2 0x10dc4d58379138a 0x17e43058049086a) (w 0xcd41f485a50c06 0x1a6446f894c87df 0x1af413589529357 0x237c4a7871f0cda))) (q (q (w 0x167c303858508da 0x26f44d580cd017e 0x34c068800f0096 0x237e2d283ef0272) (w 0x237c4b1890504bd 0x181c2c2800f0096 0x34c06880bf0b3e 0x237e1f789ab0272)) (q (w 0x224434e81751245 0x1aa449f86610546 0x237c005815902b6 0x34406680d31356) (w 0x181c1f78139017e 0x110a1f7c5a507b2 0x224a46fc13907da 0x25144a7c7df08da)))) (q (q (q (w 0xdec46f810f0216 0xfa61f4860b07de 0xfbe22983b50871 0xd3421c85590bbd) (w 0xfbe1f7830108ae 0xa944df88b10d7d 0x1f3442985e30046 0x3c408781110792)) (q (w 0x10e4315843f0782 0x17e439783ef130e 0xdec1bb83210c0e 0x251630583e912ce) (w 0x26fc458c8b10d81 0x214c2f18023054a 0x43c08883c9001e 0x18ac21f83c101e2))) (q (q (w 0x1cec1f789870872 0xc844a2846b0d4e 0x17e4305837b06ee 0xfbe1f489670c0e) (w 0x250e30185f91285 0x69c39c83ef066a 0x214c39d89bf0d82 0x25161f481390222)) (q (w 0x178c2b482490479 0x251439f89638af2 0x12441808111086e 0x8c18a830b0272) (w 0x18ac00783371322 0xfa44b3833b0d4e 0x258c180494587de 0xcdc09c8025086e))))) (q (q (q (q (w 0xde419d862b001e 0x24b433840258c16 0x5d401280bf125e 0x181c2c289370d82) (w 0x1b5c4a289670676 0x1a9c248859b0e82 0x11ac2d0873907de 0x18ac007893307d2)) (q (w 0x1a9c1f489670676 0x13ea012c46b07de 0x23cc2ef838f136e 0xed42af85590602) (w 0xcdc0128111087a 0xde435383ef0676 0xfa44b3846b128a 0x270c36040258c16))) (q (q (w 0x14f44b1c1ef125f 0x13bc0e681b709f6 0x180c2fc85e30bbe 0xfbc19d8337066a) (w 0x25141bc873b0d4e 0xfa4429860b12ce 0x26ae1e483c09323 0x13d429e81b712c5)) (q (w 0x180c2fc860b09de 0x259c1f7833b066a 0xfa4429873b0d4e 0x150c26585a692c7) (w 0x182c0b682cb0442 0x20bc11989009383 0x17944e082c30dae 0x15b4429858512c6)))) (q (q (q (w 0x16044d5843d01fa 0xde447289910afa 0x1a9c315860b128a 0x9439f83e912ce) (w 0x26dc458490188d6 0xa9439d86070bf2 0xa410f808c9163 0x22c402b816d0596)) (q (w 0x1a9c315800f066e 0x214c1f789670676 0x26cc497402987d2 0xa42f284ef09f6) (w 0xbf42c089010756 0x1cec19a86030bf2 0x10f407e80f110a6 0xde447289911356))) (q (q (w 0x259c19b860b128a 0xfbc315802508d6 0x26bc36b402987d2 0xcdc27d89b30d82) (w 0x1cec1f4896707de 0x1b5c46b87388757 0x179412b85830b3a 0xa4180838f0756)) (q (w 0x15b44d5843d01e2 0x1cfc47288531322 0x18ac4a28379004a 0xfbc19b860b0b0a) (w 0x11ac39d83e912ce 0xa621a8134804b 0xde2012c3ef004a 0x14f427d43ab871e)))))))) (q (q (q (q (q (q (q (w 0x32c063800e9163 0x8cc49b893891af 0x1614491825f02de 0x243c24589169203) (w 0x214c3038900925f 0x19bc36a80bf11ca 0x259c19d86a511ae 0x240601283e907de)) (q (w 0x5bc0ba89370d7d 0x2404135890f1246 0x2fc47288530c0e 0x1a9446b866f0daa) (w 0x941f789670676 0x13bc2f2490187d2 0x17e414784eb054a 0x26c2491c6070c06))) (q (q (w 0x5e41bc816d1162 0x26fc4db81ef0046 0x182c0cf81a70d7e 0x3c49186a50e5e) (w 0x4e4078810b086a 0x1a9447288531202 0xcdc19d80250e5e 0xfa44b383ef066a)) (q (w 0x24bc4888132804b 0x1cbc3948981122e 0x1a9403c800f0216 0xfa6012896700e6) (w 0x15021f7c5f90a9d 0x161446949018992 0x1b541f487290be2 0x13240b784b887d3)))) (q (q (q (w 0x23d418084fb11de 0x177c05683b7039a 0x16c305843d0bc6 0x1fdc40080251016) (w 0x12e2469c9670216 0x22a42648033031a 0x11f61c2847c831b 0x261c214818d0e62)) (q (w 0x182c469844508a6 0x1e4007872f0be2 0x19440a480d700e6 0x15b4012896700da) (w 0x1ca420183e90b3a 0x1cb435285a10926 0x261c21f418d921e 0x1cb40c6836d0612))) (q (q (w 0x1a9403c800f0216 0x636012896700e6 0xfa630386031309 0x1a9403c8995001d) (w 0x10a6012896700e6 0x22a630185f909d9 0x23d4469c0a50265 0x1ca4400880b034e)) (q (w 0x1e4007810b0e5e 0x944b380730d4a 0x2446117825c91eb 0x16c245898f1231) (w 0x9439788011016 0x23d445488f5031a 0x6363978429066a 0x19bc012890d12cd))))) (q (q (q (q (w 0xa94170418d831a 0x42c467818c8853 0x253403988cc9003 0x168c4d046998d32) (w 0x1b9c23686ea9153 0x3c02080731152 0x23ec34e48cd804a 0x1e4373469d82b6)) (q (w 0x9437588cd08da 0x44445448cd8d3a 0x1a7634e8025119a 0x69c0c681d31002) (w 0x200400748a9833e 0x11b4390807300f2 0x94454873b0d5a 0x1b6c4c787449003))) (q (q (w 0x22a62d2802500b6 0x94400805b131d 0x7f42a38746919b 0x261c19681d903ea) (w 0x181c301860b0caa 0x246247ac02500b6 0x169447a88cd1286 0xd9403683351002)) (q (w 0xd1419e836d07e6 0x110c0128009087a 0x22a40c683bb01a2 0x22a60858801031a) (w 0x902466c3d30bc9 0x6d408888f102d6 0x168c0ac80430372 0x3c03c87208373)))) (q (q (q (w 0x1c7a478c73b08da 0x267447ac73908da 0x23c40078079121b 0x1a7434c85a500b6) (w 0x6e60e980250372 0x16c039898f11e9 0x1aa234ec5a5004a 0x1a6434e81b9131e)) (q (w 0x9402d88011152 0x21ba0dcc18d0b4a 0x1f434b889111ba 0x11b447e885900f2) (w 0x940c681b9100a 0x23e44ce8852831b 0x74c39d805b0b4e 0xf64405849d08d6))) (q (q (w 0x6e60c6846f004a 0x240c39f848b07b5 0x16140ba81b90b36 0x941ec880b0c0e) (w 0x634235873b08de 0x6e60c6846b0dae 0x202c0e988d311ed 0x1a9c007810b08de)) (q (w 0x944b3807300f2 0xf6e0c6846b07b2 0x200c33880c104bd 0x7640fc880912d6) (w 0x16c30386030b0a 0x1b4329846f1016 0x167448285a10e7e 0x1e4353800f0216)))))) (q (q (q (q (q (w 0xf64012896700e6 0x11ac0dc87390dae 0xf6c42941b9831a 0x11bc405873b034e) (w 0x63423583d9004a 0xe4c24040258372 0x1e403e8890831b 0xf6e03c87908373)) (q (w 0x1a76151815911e5 0x178a353c32f012d 0x1f435c4801856a 0x1b1c0fc86589007) (w 0x202e0e981fb100b 0x16ba402c75d1009 0x22a62f188598ada 0x10fc055810f0fb9))) (q (q (w 0x14640c248f18872 0xdd41b9807d11e7 0x112c2268301071a 0x1bec404869f11e2) (w 0x75a47bc6fd08de 0x1d7437188f9834e 0xe5409c87070222 0xdd428a851d101a)) (q (w 0x23dc03c801f06f6 0x20240b786070c06 0x1c1437e846f0df6 0xc8c1c6848691ef) (w 0x10fc225844d0602 0x1bec4048023102a 0x1a7c47b86fd08de 0x23f63ae81da91ef)))) (q (q (q (w 0x1ae447cc75d11f1 0x1c2a481c6070c06 0x1474479490584d6 0x24cc40a813491e7) (w 0x23f438349238d3e 0x60425581890a8e 0x1a7c3038603030a 0x1e403e805b02de)) (q (w 0xdbc1b2880300da 0x1bf423786fb1246 0x248c1b7860d11ee 0x23dc37e846f0df6) (w 0x1e400f813891ef 0x102c19b830091fb 0x10141804923880a 0xfe41fa8307125f))) (q (q (w 0x250e40a81329273 0x110a4a2c4370271 0x215c22149638772 0xdea42bc8150272) (w 0x1fa24b5c5190622 0xe3440847e98a32 0x113418048118df6 0x7c01183f89303)) (q (w 0x26861e683009323 0x26ae03e851d06ed 0x26ce00d802306e9 0x262c409c01b1025) (w 0xdca4c5c8f70d3e 0x1e442a49c1860e 0x113c47848558df6 0x270e47b869f1026))))) (q (q (q (q (w 0x1c1c382838b11f1 0x145428e880d0602 0x8c4d9837b0f4e 0x5bc3038603003e) (w 0x21541d786fb004a 0x270c37f846d0776 0x23f2406c8f71316 0x1bec40686e30222)) (q (w 0x20364e186ff08da 0x23cc1bd83eb0271 0xeec42a880d102a 0x270c37f846d0df6) (w 0x203647b869f1316 0x4e2479c9590e11 0x23f646e88f98216 0x1a7c0f7804b001e))) (q (q (w 0x60c0c4880d11ee 0x23dc34f8311030a 0x205409c498b8046 0x6124d9c69f0046) (w 0x112c21e49bb9376 0xce44dd830d0602 0x26cc1f588dd0096 0x1bec23686ff102a)) (q (w 0x203447b869f1316 0x1ea4385498b8046 0x62c38287070b9a 0x60c19183250a2e) (w 0xdac381831b030a 0x1a7c4c5860b0962 0x8c181880d02de 0xc6c17d833c86d7)))) (q (q (q (w 0x12c6011804506da 0x10143c0887f0601 0x12c42d2830d07ea 0x11b437f88dd0776) (w 0xdb402286fb001e 0x23dc34f802306d6 0x3441fc436b901a 0x3c1b588f70776)) (q (w 0x169434f880d008a 0x42c3e844b191ee 0x11400784b1030a 0x61640688f70d3e) (w 0x3c0c288fd11ed 0x16944dd44b18d3e 0x10c43db47a98c16 0x11b437f840b07e2))) (q (q (w 0x12c3d4804906d6 0x23dc0c2880d0962 0x12c440687f50d3e 0x1fd623687f48fa3) (w 0xc041d7840507e1 0x23dc34f87a90672 0x1f44025818506d6 0x203425887f50dfe)) (q (w 0x61634f88f71026 0x15042a2819509b9 0x12c61e7830086d7 0xc023d4c3630c19) (w 0xfe23e8c4050816 0x17fc49647f58626 0x1074180480d8c0e 0x21fe19183009027))))))) (q (q (q (q (q (q (w 0x4ca47bc7d107e5 0x2b421e48fd886a 0xd9447e84849317 0xeec42a48fd826e) (w 0x9440489b387f2 0x4dc1ab836d11fa 0x13041c1876891fb 0x17c428984bb0e0e)) (q (w 0x1da632581850c06 0x122c1f7856d0bbd 0x124c30687690e06 0xd1c03280770e0a) (w 0x10c43e887090fba 0xfdc1d683b90776 0x11434f85ff07f2 0x1bf423686ff026e))) (q (q (w 0xfbe47e86fb08de 0x1f443b4c3450879 0x205400783bb07ea 0x11434f83ef003a) (w 0x1bf423686ff026e 0xfbe47e86fb08de 0x4dc34f801d1285 0xd1421888f69287)) (q (w 0x270e1a184849377 0x120a4e2c9bb11ee 0x250c4dd89c507ca 0x11bc37f86fd07de) (w 0xf9647e86fb08da 0x1c121f7c7d10905 0x1ae43ae81d9034e 0x23c408880770dc6)))) (q (q (q (w 0xf943038603087e 0xe641cd870700b6 0xfbe1f78137090a 0x11bc37d895f11e1) (w 0xfbe1f283ef0dfa 0x11b41dd8855026d 0x9440486ff07f2 0xf1c47b48fd87de)) (q (w 0xc0247bc34b1022 0x941fc87a7078e 0x23de47e834b11ee 0xdd41b9860b1365) (w 0x23de1f286fb11ee 0x23f447b846d0f61 0x1d744cc86ce91ef 0x146428a87030e0e))) (q (q (w 0x26ac02d880300da 0x112c408837506e6 0x1bf4404846f0df6 0x181c30188fd11ee) (w 0x11c43d8480387ca 0x23f612482ca91ef 0x1fba47bc8f70909 0x23dc19083ef0696)) (q (w 0xc4c42b43ef9006 0x11b437d83e50d3e 0xfbc40488030dfe 0xfbe087883287cb) (w 0x11b437d869f11ba 0x1282401c3e50dfe 0x113c401485782ea 0x10f402488dc91ef))))) (q (q (q (q (w 0xf9434f83b90872 0x1a7c46e494391ee 0x23dc21e49b387ca 0x26ec02484389377) (w 0x9f24d9c8f71366 0x177c2e6857f0322 0x14a426184ef0e16 0x7d430185f10a56)) (q (w 0x614306851f03d6 0x12ec381870706fa 0x12040c28329073e 0x1141808493019a) (w 0x10fc19d83390096 0x23dc401869f021e 0xf941f383eb1286 0x1a7c46e89b3075e))) (q (q (w 0x5d4406480387ca 0x23de123827c901b 0x171c2e5819909b5 0x26ce0ca85cc9287) (w 0x1a7c06988151375 0x200e1f2880307da 0x69c38185a111e5 0x26fc48186b902ea)) (q (w 0x3c43678705030a 0x44437183e5025a 0x1bec1c98707072a 0x200c40486fd08de) (w 0x11bc37d83790c1a 0x1bf440a8021025a 0x6161f2869f1006 0x10d40c283630909)))) (q (q (q (w 0x1bf423786fb1012 0x11ac3d841859006 0x200c37e8185087a 0x21540c281348d3f) (w 0x1bf4237869f014e 0x20420c2c3e51006 0x641ba8483078a 0x1ec447884390042)) (q (w 0x11bc23581850df6 0xf9440188090dfa 0xf961c6880e830b 0x1e8a34fc44f0871) (w 0xdea401c6070c06 0x3a404c51d00fa 0x93c17646618cc2 0x5ac115880f85de))) (q (q (w 0xdc047481182d2 0x23c60308093043e 0x1eac11e824905d5 0x240e28d849091e7) (w 0x26ee1fa83c70905 0x20720b0c161001d 0x12142418327081a 0xee440a843302ca)) (q (w 0x6441414815875e 0xc024e2c2ed05d6 0x113c241439f873e 0x205409983e7138f) (w 0x27260308134902b 0x121c1f883210601 0x1f44226844b0c16 0x24ba4e5c815089a)))))) (q (q (q (q (q (w 0x12142418343064e 0x205640a89cb0872 0x1f441cc88111039 0x4cc1dc8433090a) (w 0xfdc205840d078a 0x1dc032801d07f2 0x182c40a80d3026e 0x121c1a58482902b)) (q (w 0xbec17f842b103b 0xf3c27d85de925f 0x130c29549cb8602 0x273e0fe81da939b) (w 0x28c09b49d18ca2 0xd141b7833c93a7 0x4d40538443087a 0x2756004810b0266))) (q (q (w 0x275e449846f0f99 0x200e0fe88030e41 0xbaa4ecc2b1053d 0x14a24edc2ef038a) (w 0x16c40149dd8706 0x1dc35e81110dce 0x275444980650c9e 0x120a401c46f021e)) (q (w 0x113c4efc485064e 0x11bc401872293c3 0x177a401c44f0f6e 0x14bc18089e3879e) (w 0x1ef407249e58732 0x177c1e08573125e 0xbfc1a68819017a 0x19400888110752)))) (q (q (q (w 0x200c35287cd00ee 0x43c09680fd13ca 0x1fcc24284830f6e 0x278440a89d5089e) (w 0xcf41e284388d4b 0x113c24247bd8602 0xda635283691007 0x1a9621a84330d3d)) (q (w 0xd8c34f83c507c9 0x4d435284850906 0x11bc397469f86d2 0x11bc35f46a58e42) (w 0x205c35048118d7a 0x177a350c8d70196 0x10e41e088178ae6 0xbfc1a68343125e))) (q (q (w 0x1a7c350848513aa 0xda409a8137021e 0x120c19387bd102a 0xda409a810f090a) (w 0x1af21b4c44f0d3e 0x201428a864f03f2 0x182c26b85c68d3f 0xbe01783008d43)) (q (w 0x1ef6390846d0e75 0x258c40ac0a701a9 0xc8c18c48198886 0x27561c2847a91af) (w 0x27961dc85a307e9 0x1f524f3c3d30ac5 0x174436249e98556 0x17ec2f582de93d7))))) (q (q (q (q (w 0x212e2cd884a93db 0x17e42f583ff08ed 0x27c622785e293df 0x27ce2e381990b95) (w 0x27d61fc832307e9 0x90c2a6823502bd 0x90e3b48442846b 0x12f22a6c39b0909)) (q (w 0xcf23b4c3290642 0x27de21e84390092 0x27e6126855d0b05 0x18224fdc61305bd) (w 0x8842a149fd8c2e 0x140c1bf835a93ff 0x280e26385469403 0xc02502c59d0b91))) (q (q (w 0x204a503c41f0832 0xe641cf4813882e 0x93412b829a873f 0x282e20185b29413) (w 0x4401b4a0d8986 0xfe2507c0970126 0x26e40f94a118622 0x1041bb49b98a3a)) (q (w 0x14443044a138092 0x1b0c2c48608942b 0x1b409b4a178ed6 0x286e1bf85249433) (w 0x4ba50ec0c107c1 0x2fc1f04a1f80c2 0x4fc07c867e9443 0x28961c0847a9447)))) (q (q (q (w 0xbaa513c44508ed 0xc141f04a29858a 0x16b62d686c69457 0x1dac3b3c4c30ecd) (w 0xb7a516c6c30d8e 0x14e42e34a2f8296 0x16b62d686c29463 0xfd2519c0450269)) (q (w 0xdca51ac3f10042 0x255251bc377003a 0x66417749558802 0x182c11085471473) (w 0x28f61c98a369477 0x28fe51a831b07e1 0xc72520c06d0c89 0x14a2521c373146e))) (q (q (w 0xfec2394a4586fe 0x29262068480948f 0x292e1a883470871 0xf7250dc6151435) (w 0x1202526c6bd060a 0x1ada527c351069a 0x228c23b4a518222 0x29561bf847294a7)) (q (w 0x133c25b818b0b99 0x29662cc86b494af 0x12d425b80230631 0x297618a84be94b7) (w 0x1df625a877d097d 0x237252fc4c70b8d 0x4fc23b46978d2e 0x29461698a5091bb))))))))) (q (q (q (q (q (q (q (q (w 0x185436087f1102d 0xbe631782f894c3 0x2902317c13d05bd 0x4542214a41829a) (w 0x127e182849e94c7 0x177a532c2d30d6d 0x11742ef4a6788a6 0x12141e6848694d3)) (q (w 0x3ec159829c94d7 0x234e05488d294db 0x1832537c7f10bbd 0xc441f84a718b42) (w 0x29d6263854094e7 0x29de0998041026d 0xd722d6c5ad0d95 0x99c1714a798606))) (q (q (w 0x298430786ca94f7 0x12460ae849094c3 0x124a0c0c1570301 0x56c120449382ba) (w 0x6ce0ac81b28483 0x6d20dbc159036d 0x55c0c141b582b2 0x8fe0ad823e8307)) (q (w 0x1eaa11ec15b0479 0xb6440247ab82b6 0x6e603981b8900b 0x240a498c1591261) (w 0x167452f490382ba 0x28462d28a1094bf 0x15c2528c2d714a1 0x126427845718936)))) (q (q (q (w 0x123e0aa848e89e3 0x13120aac1550919 0x147444c448d892e 0x131616c869e892f) (w 0x189a34fc6150f25 0x56448f4627856a 0x226649f89bc8f27 0x23ca48fc0731251)) (q (w 0x18544ea48f382b6 0x24fe2ce8a569253 0x8d247fc59311fd 0xb4c13142358936) (w 0x6a60a881a88937 0x11da4dec46b07c1 0x11b423d49d58c32 0x29f630a852494af))) (q (q (w 0x28324cbc159132d 0xffc50e4a0d8c22 0x29fe2cc8608943b 0x223ec61508f9) (w 0x18940af40018c42 0x57e314815e8c43 0x2312c63d0c65 0x18c417c40018c62)) (q (w 0x55e0ab800e85f3 0x3a0b2c165001d 0x564007415d82ba 0x56e0ad800e82b3) (w 0x3a0b1c163001d 0x1ac400746298d52 0x18ce357800e8c63 0x3a31ec67d001d))))) (q (q (q (q (w 0x1ab4007467d8d66 0x3e321800e8d53 0x5b2003c00702d9 0x340b6400b8016) (w 0x5b617b848e801b 0x5b20aac2f702a9 0x12540aa416d892a 0x123e1e489f882ab)) (q (w 0x28f224ac34d1161 0x16343bd46438a2a 0x1abe2368a008d5b 0x28320a9c1530469) (w 0x166450e42358b12 0x14942778a6e8d63 0x1ace36285070986 0x1ad23bdc5070c11))) (q (q (w 0x1acc36348b185a6 0xf3c3d4848093f3 0x112c2b1843913ee 0x1ea62488301076a) (w 0x2806005800702b5 0x27e61be839913f1 0x15124bbc26d12ed 0xe1c28f4a0d86a2)) (q (w 0x6406a4a1d8732 0x2a062e082e8947b 0x1a72541c0470369 0x1832542c0090156) (w 0x10e250ec481143a 0x10fa4e1c44d1386 0x2a260888a878672 0x293250ec44d1439)))) (q (q (q (w 0xf7a526c595070e 0x6e41ba4a8b8182 0xc0c18286bd066e 0x2936526859507ba) (w 0xfec52687eb1021 0xee41df86bf143a 0x113436189c3075a 0x298436347a98f52)) (q (w 0x290a3f5c34d0732 0xf3c35949c3866e 0xdf41c986c70fce 0x29ac2cd86cb0d86) (w 0xc0422583b513ee 0x2a411e46b38f52 0x178c2b482bf056a 0x1acc30986b90af2))) (q (q (w 0xc041da844b087a 0x1ea42cd86cb0922 0xdae279836a8d67 0x182c3f5860f0d8e) (w 0x1acc3d4859b0d96 0x1ad452887b6943b 0x10e42ac89f8949b 0x11342cd86cb0686)) (q (w 0x1acc50e844d090a 0x279a359c6c30f52 0xf242b547a9878e 0x228430449e78aca) (w 0x2876289860c93f3 0x27da530c5090c11 0x2a36180844b06ae 0x1af4547c5190c19)))))) (q (q (q (q (q (w 0x1acc2d08a8d1523 0x2a4e0e684fa951b 0x29a65348a958bc6 0x2a3618083b51519) (w 0x235c00e8021026d 0x2a6653086c4952f 0x3e409a803b0245 0x2a7616082ec9537)) (q (w 0x49c04e82550175 0x153254fc1330246 0x10c0da4aa188c6 0xa7415182b11547) (w 0x24f42a24aa5826a 0x2aa62c68608954f 0x2242555c51314e1 0x2ab6005800d000e))) (q (q (w 0xbb413a826f0436 0x13e45414aaf85d6 0x1794558c29d0536 0x29362268a4c9567) (w 0x182255ac2b50bc9 0x2ae635b8ab78baa 0x2a3452686c50222 0x10fc45083b90f36)) (q (w 0x11341a183990872 0x714113479b951a 0x15042a285e50996 0x1212526c51309e6) (w 0x2af65468abb889a 0xd0c21c479b8f36 0x113452483b9157f 0x205c1a684849493)))) (q (q (q (w 0x2a34226879b1583 0x10e41dc88108f37 0x2b0e2268343070e 0xddc21c83bf0371) (w 0x2b164088519066e 0x2244069831707f1 0x90c21c83390216 0x11345618ac50772)) (q (w 0x1acc2d08a8d0f36 0x1e6e1c984848d67 0x1acc54687eb1579 0x1fae245854e8d67) (w 0x2a360fa82a505d9 0x2ab255ec5150c19 0x1ada561c27104ee 0xc741bc48b19162))) (q (q (w 0x1492562c0450006 0x13bc2924ac78a06 0x2b261e485e28a4b 0x177a565c5030c11) (w 0x6c0ab4acd8a4a 0x2b460228890959f 0x1ad2569c7ef0905 0x4da528c43d14a2)) (q (w 0xf145284ad580ca 0x29463f7830115a6 0x139a56bc3ad07b9 0x17444fc4ad98916) (w 0x1b2456dc5870d8a 0x17443044add8d66 0x28c024889095bf 0xfd451a8439087a))))) (q (q (q (q (w 0x284c51b889095c3 0x2b743654ae3886e 0x17445304add94a2 0x1acc36485870d8a) (w 0x2b743f7818d0d7a 0x182256eca510d96 0x1e6c4fb4ae58ba6 0x294456e83c515b6)) (q (w 0x1b2436587ef0602 0x65451c4a518d66 0x7c2d384b909be 0x1ae256dc1370c1a) (w 0x191409d8adb12ee 0xe541c9836306c2 0x204436586b3090a 0x224435b81b90cfe))) (q (q (w 0x44408580fd0926 0x10e421e888b0cc6 0x10141e284191022 0xc043598a510906) (w 0x71411543638fde 0xb8a4bbc2ef05d6 0x42c4484a51828e 0xac41764adb821e)) (q (w 0x105c5694add8436 0x177a1b1c30106c6 0x2b9e2be8ad3952a 0x48a574c57d0bbd) (w 0xfe2575c13301b6 0x5144ea4aed803a 0x2bbe1c0847493ab 0xfd252aca550d8d)))) (q (q (q (w 0x11a41804af1819a 0x188c31c4af388ce 0x18e61e689e28c47 0x52c33149e3931a) (w 0x2bde07b889095eb 0x12d257cc2c505d9 0xc3428985a50992 0x2bf611282ec95f7)) (q (w 0x191433f8aff858a 0x52c0a4813f0d72 0x9d41378aac9603 0x151419485429607) (w 0x2c1e06683f6960b 0x158a584c2250a8d 0x2c2e2d185790762 0xcf2586c57b0ac9))) (q (q (w 0x29c4484b0f868e 0x10fc099804500ca 0x2ab2588c135087a 0xbbc589c2bf043e) (w 0x1ae432287f305d6 0xfe258ac1450286 0x198a58bc317019e 0x4fc58a86b91606)) (q (w 0x163435a4b03828a 0x2b8254cc6cb1532 0x186a570c3b90b46 0x9342c140398072) (w 0x2a644f586c8962b 0x12fc19284b69633 0x2c761bf847a9637 0x1b142ea89510d6d))))))) (q (q (q (q (q (q (w 0xa8c15c81b4963f 0x2c7e58f8a989643 0x177c2f2855d1641 0x2c8619e8437068e) (w 0x2c84591c111087d 0x2c8636285d50d6e 0x10fa592c2b5053d 0x1adc59081151466)) (q (w 0x2a641ab86c50baa 0xa7258fcb19163e 0x2952590c5e30aba 0x168458f8445143a) (w 0x1b1252acb191146 0x28840994b278baa 0x1adc08883050bea 0x228c52a86c3164e))) (q (q (w 0xfda510ca990d7e 0x90252ac5a5062e 0xa8c14f8b298492 0x2cb606988909657) (w 0x11da597c2930bc9 0xfc420986631602 0xa7a209c5a3088a 0x176c08a89630096)) (q (w 0x12442b585630f4a 0xee42d1830f061a 0xfc41fd8412861f 0x168c1dc8987061e) (w 0x111452383f0861f 0x1b12209c37f0b46 0x130c5168ac709c2 0x104c181830d0d86)))) (q (q (q (w 0xc3c363837f130e 0x2c9c35b8b190772 0x288454c86cb163e 0x10fc05583c0861f) (w 0x13861cf84848827 0xf04510c0ad1509 0x291e1fd85b2945b 0xbac076888901dd)) (q (w 0x138420284829113 0x2a6619e843e950b 0x27dc1e080090156 0x2c644f086b2958f) (w 0x2f2187c30f0d82 0x2c6607680ef013a 0x183258fc2b91559 0x8941774b278b3a))) (q (q (w 0x2cce0698a549663 0x191259ac37f08f1 0x1a5c33180610292 0x1afc09987c9026a) (w 0x2c4607e8b108f93 0x177a59bc0230301 0x2cdc25a4b3989e6 0x164c35a4b37896e)) (q (w 0x1b143648a611677 0xc02530c6c913d6 0x101c1804b3d89a2 0x133425a4b3f8822) (w 0x12d41918a5a9683 0x108c20d830094b7 0x2d1613c82ee9687 0x1d8e1e6834b0ec5))))) (q (q (q (q (w 0x2ab2209c4130871 0x9e42e64b47849e 0x2d2e080843c9693 0x12ec00f818b0301) (w 0x16fc5664b4d87ee 0x2d342e64acd8982 0xadc2f14b4d861a 0x2a41204b4f8afe)) (q (w 0x2ab25a8c29b053e 0x2bd435c4b538afe 0xbf417f836295eb 0x1434281883886c7) (w 0xb1c1648aac9073 0x2d5e19283f096ab 0x18325acc93f166d 0xefc2b54b5b8b36))) (q (q (w 0x13dc10e854896bb 0x2d860e685e296bf 0x19fc16181450d71 0x2d8e1278b55155a) (w 0x1242292c5250bc1 0x2d962cd85631556 0x2cfc5258457102d 0x29841878b678772)) (q (w 0x296652c86be96d3 0x13bc53e4b6996d2 0x261c363881706fe 0x29f6260832d098e) (w 0x131c363837f1599 0x2dae1a58300959b 0x2db636185970d69 0x2b841dc8b57130d)))) (q (q (q (w 0x15cc2e38a5916af 0xc3c530859b16d2 0x88c1398aac94b3 0x15042a3866309ea) (w 0x1b1c32285131602 0x11dc1be837f0702 0x166c53e85c908e6 0x29842b983fb0d82)) (q (w 0x29f63628509061e 0x1ae413d8a2f0cc5 0x9941278ac3155a 0xa940e68acd0b92) (w 0x29f422288170bc6 0x14242b986c10b36 0x28be1878a610d8a 0x12441828ad70ac5))) (q (q (w 0x2d9c35f8a2f0d86 0x29842cd83fb0ae6 0x2bd2517ca59061e 0x29665568ac304e6) (w 0x19fc53ec1070269 0x2d8c16f4acd828a 0x1ae42928265054a 0x11cc1ff866304f2)) (q (w 0x1b041bf8b570d7e 0x20e426085cb13e6 0x166c51785730b8e 0x1782292c30f14c2) (w 0x93c58f483989ea 0xc04279881695af 0x2c7e1da898715eb 0x131c26884910ac6)))))) (q (q (q (q (q (w 0x15cc2e385250d8e 0xc3c530859b145e 0x178c0e68b468a4b 0x172c2928445102e) (w 0x166c517857313e6 0xba2292c30f14c2 0x165c3044a2f8562 0x2d5e2278480968f)) (q (w 0x166c2b985c70652 0xc3c53086b3083a 0x1b409a430f8a4a 0x136e0ca84da8a4b) (w 0x298628c83110969 0x288c0368697026d 0x1a5e0a487c90c8a 0x19143e4c0fd0a49))) (q (q (w 0x288e09f81490cfe 0x2da61b983231485 0x104a34bc3d90d2d 0x1dfc1fb4b6f866e) (w 0x15f44a1477f8626 0xf241804b7185fa 0x1a4031889096e7 0x2dde2be830096eb)) (q (w 0x2a42545c3ff1515 0x2b9c1804a91861e 0x2de617f8b6e95cf 0x2ba64c38ae90601) (w 0x1dea5bdc14308f1 0x2dfe3628b7d8ba2 0x2cec5488b818d86 0x2b441bc4b3b8d92)))) (q (q (q (w 0x2b4618887e90efe 0x10fa566ca411599 0x116c5884b8395e6 0x2e1606381b89623) (w 0x2cec2c2859d1701 0x29c1fb4b878d92 0x2b46539831115a2 0x2b8a5c4c04306ed)) (q (w 0x6c0c04ae38156 0xc4428c83791717 0x161c4fc4b8d831e 0x2e4615f8aac971f) (w 0xbbc17582191625 0x2e461618b909627 0x2e025c9c2b50535 0x2e1c36585870b4a))) (q (q (w 0x25225c0cb3b0d92 0x178a589c2651626 0x28ec5c84b959722 0x12457b4a3b955e) (w 0x19fc1bb813507b6 0x28ec35c81451482 0x11cc580837d0cc6 0xc3c35e8b8f08ee)) (q (w 0x2cec30586cb0d92 0x1b045c38b811146 0x198a4f5c6c913d6 0x146434b8ad1082a) (w 0x2dd40e7808e9483 0x2d8c19883bd0bc2 0x27cc4a1856314b2 0x105424885cb0b8e))))) (q (q (q (q (w 0xe143318a410c8a 0x11dc239869706fa 0x15cc363830f0d7a 0x1a5e36089eb0d96) (w 0x205a520c3451341 0x15cc19b8431152a 0x29643c3837494b3 0x15941d680ad16ea)) (q (w 0x1b0c24885950ac6 0xdf41c286451522 0x15cc34b86bf08e6 0x1b0418786bd0d96) (w 0x189a34bc6c713d6 0xad417582ed0432 0x1adc56686b914b3 0x198c3228a170baa))) (q (q (w 0x11dc2398a23070a 0x1af434b8a910d8a 0x1a5e36386c1061e 0x178a50bca9116d9) (w 0x175435b8ad7133e 0x91c55687af13f2 0x2a4424885630aca 0x172c4f986c5142e)) (q (w 0xfec4f586cb0ae6 0x26a4570499f8d2e 0x267c2d488a30eb2 0xc3c35e869707f6) (w 0x150234bc9eb0d82 0x131c3f48759868e 0x255a4cfc3890a2a 0xe3c4e049578712)))) (q (q (q (w 0x270619b87e89353 0x27e617d82ff0849 0x285e1bd80490269 0x1a5c1878abd0d79) (w 0x2a56124823c8d2f 0x294a566c4cb13fd 0x16ca529c5a30b36 0x16141c286451626)) (q (w 0x1b1c26185a31146 0x166c36585a10d86 0x166c2d188a308e6 0x19fc1628aae95a3) (w 0x198c0a681430d72 0x2c4433f4aaf9602 0xe5c51d86b9028a 0x2c043318aaf0c8a))) (q (q (w 0x27ac34b8ad114a6 0x1a5e360830f0d7a 0xdea043c0870069 0xedc21e49eb862a) (w 0x16742638b369477 0x4ca557c93f14a7 0x2bde1ef8ad1817e 0x2d2a588c1b906f5)) (q (w 0x29c5394b13877e 0x2cee18885a507ee 0x2d2e05580a31421 0x1df625a832d0ef9) (w 0x26322a9c56d0aa5 0x17325b1c2ff09e6 0x2db62ce84cf04f6 0x2dd62d289910301)))))))) (q (q (q (q (q (q (q (w 0xeec18083371621 0xc4428c8b75075e 0x12fc5c6818f0652 0x1694188849314c2) (w 0x2c4618786bd0a32 0x2d0628c83091681 0xde25bac10b0371 0x2dd456d83150f16)) (q (w 0xeb421e85190d82 0xc3c35e8697088a 0x1af45ba8af695b7 0x2dd60c4818095ef) (w 0x1af428c8af706f1 0x2c4435f8591061e 0x16443c38adb0d92 0x2b6c3648b110d7e))) (q (q (w 0x2a3a3c3c6c10f16 0x1e1c4518adb8b3a 0xc3c35e86c11622 0x1b0c2c78b7e8f0f) (w 0x2a4a3c3c6c90f0e 0x2a4e2f185df069a 0x16b62b685730b59 0x2cb257bc2ff09f5)) (q (w 0xfe2588ca111696 0x2a4183889101a6 0x1244585856b085e 0x10f419b87731622) (w 0xee45b384391116 0x1a5c22285a315c2 0x2b8618786bd0f0e 0x2a42588c5a1151d)))) (q (q (q (w 0x2a52548c7870b42 0x10f42b480a90526 0x6d41518ab8965b 0x157c571843f0676) (w 0x1af4362860d165a 0x177c2f181cd061e 0x1a5c22286c10f16 0x1e1c36285070922)) (q (w 0x1b0c57086bf0b2a 0x1e4c5c9478b9522 0x1adc2d882651292 0x156c44586090baa) (w 0x1a5c222860d0ab2 0x1b14283830f0d7a 0x1b0c57086bf0b2a 0x15cc365856d1522))) (q (q (w 0xb2a3c5c7870f16 0x9cc13c8ad7039a 0x172c33185e316aa 0x166c2b9881713e6) (w 0x1afc1fd88a307fe 0x1adc2ea828c8f27 0x13ec3fb80f10526 0x159415281cd045e)) (q (w 0xc3c35e85df0bc6 0x182c28a85ad0d8a 0x2a443c9878b0922 0xc3c35e878715c2) (w 0x16b634b84450d82 0x3f448e8b850265 0x1e2e51186630f0f 0x4c23c9c773160d))))) (q (q (q (q (w 0x161430648a381ee 0x2c0c3f986b89293 0x1e2c33f4a23828a 0x1b0418786bd1446) (w 0x16b62d68697088a 0xfc234bc4510909 0x104a3c5c307077a 0x288e409840d089a)) (q (w 0x16b41b183e51005 0x2e52187c30f0d7a 0x178a1b1c4d30b7e 0x2ab45c885ad8afe) (w 0x15042a384f50442 0xd442f0436386c6 0x134c2df83011722 0x2dda548c3cd065a))) (q (q (w 0x2e442f285e309e6 0x173a55cc4d109a6 0x8845618aad0afe 0x2b5e2a0854709ea) (w 0x15142f0821b16a5 0x2b0c1744ae19722 0x2e4457084f50a76 0x2e4256bcad709a6)) (q (w 0xc02570c5e513fe 0x2e441a585e107a6 0xca429c84d31572 0x2ab42bf85e095c7) (w 0x150c4ff821b1722 0x2c1e2ec82e89607 0x14d45c88a810bc1 0x1722540c4d30a5a)))) (q (q (q (w 0x8845618aad0afe 0x2c1c2e44b2d8436 0x2c1e59684f51586 0x2d2e2ef87630b8d) (w 0x121c242841d0fe1 0x177c2db860c96a7 0x175c56185ce96ab 0x2e062bd85e296ff)) (q (w 0x15025c2c57b0bc1 0x2e425c3c30106a2 0x2b8c2f185cf04ee 0x2e3e05f825e971b) (w 0x15225cac59f0c19 0x182c583cb2d160e 0xd8e1b18ab9172f 0xfec5848aef0c89))) (q (q (w 0x198c58086190d72 0x1b1c30886cb0846 0x261c5488b970c2a 0x186435c8363088a) (w 0x185436386110d96 0x2c061e289f695df 0x2e5e2798b098602 0x1b0c36283ad0fd5)) (q (w 0x144c364856d0872 0x2c0c40b85df0686 0x1d8c5718b9715d2 0x1b2c3638aef064e) (w 0x186430886150d72 0x1af418785ed0bd6 0x2e6605683c095df 0x113c3598b9713c5)))))) (q (q (q (q (q (w 0x2bbc40186c0972f 0x105c1a184129737 0x1b1a5cec813081a 0x2e743658b970c1e) (w 0x113c5cd83270d66 0x2bbe1878aef0d82 0x2e5e3648ad90d85 0x13bc19a859b0b3a)) (q (w 0x227c2a08373165a 0x1b144c38a910646 0x1ae4363851506c6 0x17bc2f586190c2a) (w 0x113c3598b6e86c7 0x1074409840d082e 0x2bbc18783630d82 0x1ace1c3881286c7))) (q (q (w 0x281419a8b65172d 0xf3c1e28ac30872 0xc0427784f50d8a 0x1b1c1c48ab915d2) (w 0x1b0430c86150d72 0xd8c19387630d66 0x2bbc18785ef0bd6 0x2a46227879a86c7)) (q (w 0x184430786c10d8e 0xc3c57783630d96 0x182c5408b0686c7 0x1ae436586c715ae) (w 0x2a0630c86110c2a 0x2a0455cc4870d81 0x173256bc363061e 0x2e443058aef84ee)))) (q (q (q (w 0x2b1a570c5e515c2 0x13cc27a8ac3110e 0x2e342b9857d15c2 0x23441f8488795c6) (w 0x11d2468c6c90642 0x122c46886bf07fe 0x15cc36186c50d92 0x171c33185130ada)) (q (w 0x17b42f58b490c1a 0x50c2228ae306fa 0xe8c322845b0cfe 0x186435c8887130e) (w 0x18543638ad706c6 0x2dfa23ac6c1061e 0x11d43058b0309ea 0x1ae43638ae3110e))) (q (q (w 0xc3c36086190c2a 0x271a23acad706c6 0x11d623a864586c6 0x1b2c30886450d81) (w 0x27da23ac30f08ea 0x15f45c64645875e 0xe241c789870602 0x185454086b90d8e)) (q (w 0x1b1655c86c38c32 0xe341c9844b15cd 0x1b04362838707ca 0x1efc36346c38d86) (w 0x1b2c308860f0d82 0xc3c1b184750d86 0x177c2df8540861f 0x94c175436389e6))))) (q (q (q (q (w 0x1b0e0e485e088eb 0x184362c10f0269 0xd261a480548d8f 0x221e00f80a702ad) (w 0x1b4a468ca27087d 0x2082513c6db0a12 0x2ae60208a8181ee 0x1b3256bc1110d99)) (q (w 0x1992570c68113d2 0xdb42214ae38d3e 0x1b82581c3bb07f2 0x334332426d84da) (w 0x2cb60238158960f 0x1b844158403160d 0xf143c14b0788e2 0x2d263fa831307ee))) (q (q (w 0x11ea540c0f91501 0xb825b7c3ff08d6 0x117c1804b7f83f6 0x163c5724b8d88c6) (w 0x2e46088844295cb 0x2e5e006800b1041 0x1b6a5cdc107053d 0x2aac2494b9d8a12)) (q (w 0x12e25d0c4b5173f 0x16843c1849303c6 0x141c35a86d91742 0x13f436d889f0a16) (w 0x1b4c191832d05fa 0x78c5ba4b9d973a 0x2e7436e4b758036 0xde25cec6db09fe)))) (q (q (q (w 0x1b4c28584fd0f9e 0x7b25d0c6db0a12 0x1c5cb4ba3842a 0x2e9e25581ec974b) (w 0x2ea61e783c50ac5 0x7ba033c06703e1 0x3444104bab842e 0x2eb62d283f901a6)) (q (w 0x2ebe08580c70271 0x1e465d787911041 0x2eb43c88b270859 0x13f43e788090676) (w 0x141c36c850b0d6a 0xe2418083c50726 0x2e745d084ff0dba 0x10b636d85090da6))) (q (q (w 0x167425a8b650925 0x1d41bd4791898e 0xc041e2888a96cb 0xddc3b18b9d0712) (w 0x1b6a5d0c4fd00ea 0x2e865d086dd09fe 0x2ec64dc818303e5 0x2e825d9c2490bc5)) (q (w 0x142c36d4ba18676 0x10f25d0cba10d6a 0xf344c04bb58216 0x7c449881f29303) (w 0xc545da8820976f 0x2e8436d85070db2 0xcdc18083c5085a 0x2ac21c4bb9973a))))))) (q (q (q (q (q (q (w 0x20845dc8bbb887e 0x1b6c28386d9062a 0x2e744c38ba1085a 0x10b60bd84b6862b) (w 0x10f218ac315144d 0xde25cec3cd078a 0x29c4624ba180fa 0x12442b485a69773)) (q (w 0x4340848820977b 0x2f061ca8484977f 0x87c5e1c27505dd 0xb0415e8b96978b) (w 0x2f1e13782ea972f 0x86454e4bc9857a 0x2f2e11d829c953b 0xddc1bc834510fd))) (q (q (w 0xaf4175487f8c16 0x100c1ff897e979b 0x2f3e03781f092ff 0x4aa5e8c4b30305) (w 0x283a5e9c127013e 0x2f5604b819b0662 0x2f5e0e281c90bc9 0x2d725ecc18f0305)) (q (w 0x7b25aec8210f4a 0xabc5d24bdb82f6 0x2a414d4bdd8562 0x7142a24bdf853e) (w 0x4940e5805497c3 0xe0c3234be38246 0x284c4104be58dba 0x9d45d24be78146)))) (q (q (q (w 0xd941994be984de 0x115c221833d06da 0xc025f5c43d130e 0x160a5f6c7f70612) (w 0x18325f7c5590792 0x69c2744bf1804a 0xc4c034837497e7 0x2fde4c3843c97eb)) (q (w 0xfda5fcc24d0481 0x56a5fdc3f1110e 0x10f25fec0a50032 0x69c2764bff879a) (w 0x22ce13388b29803 0xe9a601c10b0885 0x2ffc1804c058686 0x23e606888f897ff))) (q (q (w 0x17c4603c26705bd 0x97a604c2ab0c0e 0x34c3ef4c0b84ce 0x303e052815a981b) (w 0x110c21f83c716d5 0x59c0db4b6b8642 0x30465db8bb10306 0x15ac2b1824d0479)) (q (w 0x2ec40238c109827 0x7cc0238bb69823 0xde43da83f6982b 0xc4c3fa88090f6b) (w 0x34c087894e8627 0x259c47c8137026a 0x1dc473894e982f 0x30664b38c1700e2))))) (q (q (q (q (w 0xfd460dc3230635 0xee42b54c1d87f2 0x158c126856a983f 0x8f42b54c218772) (w 0x3062610c3b91842 0x2caa60ccbf10a3a 0x181c6054c238362 0x42c4a74c0b8bfe)) (q (w 0x90c5ff4c25821e 0x5640ab81f297ff 0x1f40698312984f 0x12c5d843138a3a) (w 0x14741bc83770622 0x285e0398a169853 0x12d425f818f0301 0x30b60d3873a9857))) (q (q (w 0x3022617c3030945 0x5044f44c09827a 0xcd42764c3183f2 0x24ae087892a9867) (w 0x2942616cc2d0dd5 0x4cc063867104ce 0x1ff436b86070be2 0x194c0fc835700f2)) (q (w 0x4d460c86c100da 0x22be28c88ae8ffb 0x4dc0658c090ce1 0x24ac375868b00f2) (w 0x1ff436b811101fa 0x19461886528ffb 0x3f461286eb0d16 0x306436085f10222)))) (q (q (q (w 0x252c4b08c0a94a3 0x253c022804312c6 0x334068894d0ce2 0x294409980bf01a6) (w 0x1ff63fe8967182e 0xa7c15182af0481 0x29463d187bc92c3 0x1834289890d0f79)) (q (w 0x1b04012875b0e7a 0x1844a6805b1832 0x1144b189610dd6 0x305c069894f0086) (w 0x1bfc4b3813301a2 0x181c528490d8ffa 0x243460c86c10c06 0x10c4b189610dd6))) (q (q (w 0x34c068894f008a 0x305c02d89670266 0x2532486c7fd0dfe 0x183428988f5133a) (w 0x3064360875b0e7a 0x19408886eb00b6 0x305c4868025184a 0x180c30381a703b2)) (q (w 0x1bac02d8c190d82 0x1cec60b890d0222 0x104c4358740921b 0x1b0401288ab101a) (w 0x256439f480d9832 0xe2c18089e71157 0x94219880d0722 0x306436081a701e2)))))) (q (q (q (w 0x15ac455480d8e72 0x14644798491101a 0x941bd83750a2a 0x444078890d0dae) (w 0x1b0447581a70216 0x8405f873b1832 0x24ac065867101a6 0x1ff437f8137026a)) (q (w 0x12442b589ae86eb 0x1b04012851911e6 0x1cec48686d71832 0x10dc085811101e2) (w 0x1ff437f813506ea 0x110a1bac0250c1a 0x4cc0538bf106de 0x1cc03c87df1256))) (q (q (w 0x1f821bac90d06ea 0x18a4552817511de 0x6e428c815b0d52 0x4cc00c805b00e6) (w 0x144c4c287228ffb 0x181c0d3898f11ea 0x11b460c86bd0c06 0x258437387bd06ea)) (q (w 0x224c03080430c9e 0x1ffc4b186990ffa 0x11b460c8443014e 0x4cc00c805b06ea) (w 0x1c6c068894e8ffb 0x643fe836f008a 0xdd4236846b0266 0xffb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(18,16577724511),(20,14832722062),(23,954875282531164297),(28,14352192925980401221638),(51,8781442908838572466311),(67,7379494858986439647366),(140,954867036932235413),(141,121508115734677),(143,121508719665298),(169,37178785752499914044407826),(170,194620672491619),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(192,95668787273862),(193,126455112851590),(194,12885680192),(198,1085491220020134095),(212,2170465435547780508135207559380998),(217,102266259734699),(218,95669055742090),(219,102266125508746),(220,113809252540462),(282,4464621029226963206169),(286,102266662445202),(287,133053390684339),(288,133052988022930),(289,14094540954),(310,1116928445541433369),(320,136352328261784),(322,136351858401432),(380,14942313105852063088706),(391,95663820357678),(393,1108003719726096519),(394,14563532854),(420,914325292021031050),(433,75264524673631866286899405),(436,131406740594783),(437,74962293218733705947357384),(442,15033172063),(463,132506252378321),(469,8892402614052262035598),(493,13892788359),(498,123709286916303),(500,4169392028464300826638),(503,1695883),(521,1089992070465749194),(532,6973445756352802979872),(534,74357719601440902301999273),(570,134703127953589),(574,4169401060405654323217),(582,13282155690358707970088),(583,136355885244595),(584,1884387),(585,1982691),(586,130306155094188),(587,932347939015483531),(589,4353697344013394558998),(591,35667370430758769427931215),(600,134704738697416),(610,8818327372738400362545),(621,1080992019110232241),(624,132506252443860),(632,1639371844329504812),(658,13892796561),(678,123709823754385),(681,9039454100151123722290),(696,1675405039931916340),(726,136903963148469),(781,14351864145614343323654),(782,71939572733228475556675718),(783,963869287847886934),(784,14315123789751604543522),(785,13466573562360965169186),(786,3187043),(787,869297544836251801),(788,1035908187906162790),(789,14765154446),(790,8265010638717283205166),(791,38688024583653881836445721),(792,1089951383434608754),(793,1080944184179867760),(796,15839469781),(798,702641815480746012),(801,1085491219147604103),(802,990910129817370828),(816,684627416971264024),(830,1116972981198831736),(843,15101198493),(844,1008886590477164598),(846,842270998531358858),(847,4169401061505165893649),(848,9187577558422571786409),(850,117661569466463),(851,8006823787225169404044),(852,80273610948714),(854,544971292731129894),(855,508960089509019662),(856,3579091736498079719449),(857,1121520016837714127),(865,134153036505261),(866,1163403),(867,1187979),(940,8892402627796627202251),(941,8264925050529462878257),(942,864786795631353905),(943,508960089509019718),(944,126457662546031),(945,14832836817),(946,1071970524325290126),(947,4464621033075656900678),(948,9076870067984033980582),(949,131956831797359),(950,38688024583651682209234961),(951,35667370426252419142180911),(952,9150621011627119288416),(953,119311441690777),(954,11677474879),(955,38690090871222504912330807),(956,38690127764709004070862910),(957,38690127764705705535979582),(958,614092617278964055144870387910),(959,74357719529374510963351687),(960,119311240405195),(961,8781627576767011668110),(962,116562259992721),(963,113809990819886),(964,33249260347934903160397866),(965,74357903996815247991709843),(966,38689795484596856347287584),(967,1204366),(968,75264635367617003970511046),(969,1108003719524958361),(970,12482781247),(971,136354878636151),(972,131956831281259),(973,132506252443855),(974,16644751479),(975,16644882551),(976,120959836217483),(977,33249407921889691860066318),(978,1094477525801844870),(979,1108003719860527254),(980,1108019114164330709),(981,102266997989522),(982,134153036472491),(983,16375980203),(984,121508920557632),(985,990898031430942860),(986,4990062086944559027944035955425422),(987,15101296794),(988,9187586561773468582041),(989,1121531563454644402),(990,123159127605343),(991,132506252411087),(992,9187586568372283441353),(993,15973802199),(994,14429659278),(995,14429667481),(996,13892821137),(997,13892968602),(998,963850593868234838),(999,78620316319790),(1000,123709622509772),(1001,657604169670508590),(1002,4722659249834732945440),(1003,132504104665257),(1004,132506252411081),(1005,1008911882130563130),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,837755852756664378),(1010,123709890896079),(1011,15101264079),(1012,1040449725382910154),(1013,36876591452328371157786706),(1014,15101190297),(1015,123709890855112),(1016,15101305032),(1017,14765531309),(1018,9076766473647597731975),(1019,13893214362),(1020,133605160050886),(1021,1843354),(1022,8818552579662904680543),(1023,8265105195616082903135),(1024,134155184119995),(1025,1843408),(1026,1080959577744744497),(1027,6825826766117115576342),(1028,113813011087535),(1029,1080943079768596527),(1031,12953493680),(1032,963883581632667694),(1033,136904298930380),(1034,963886328935800966),(1035,136905507045596),(1036,8966027431620168048774),(1037,134155184251085),(1038,15101264077),(1039,136353267245134),(1040,80273610948662),(1041,106115489980589),(1042,12953444525),(1043,1117010368217661497),(1044,14832795848),(1045,1117015867252219958),(1046,9187586568370538348697),(1047,1117015865775882297),(1048,113811198787734),(1049,13892796555),(1050,13893066891),(1051,123705326420022),(1052,134156593365165),(1053,7121294494496553648182),(1054,1071970522580246698),(1055,58337533818464525743546426),(1056,123709622001783),(1057,11745312907),(1058,7084238848719030050874),(1059,10336018579),(1060,12550611091),(1061,136905506881720),(1062,869297544769192109),(1063,106115422896282),(1064,12550586510),(1065,1008923976758190138),(1066,864771402401169472),(1067,35667370430758769427669039),(1068,9039481123398356893752),(1069,96217603424395),(1070,864786790262235191),(1071,105562713473087),(1072,123158187999295),(1073,136352327721024),(1074,136354475204704),(1075,16510476463),(1076,1085473625686343855),(1077,1121531563454775474),(1078,684625763676569624),(1079,1228947),(1080,136905507012824),(1081,136352327802993),(1082,9187528005075795230806),(1083,136355549806721),(1084,136354475802753),(1085,74357830308926940444483753),(1086,136354475286582),(1087,74659323799481612492202126),(1088,123708951339183),(1089,132504104698029),(1090,16174817453),(1091,116009685147786),(1092,8154433764214355206280),(1093,120960373612683),(1094,8929061886975671803965),(1095,927847088032440384),(1096,783706608773414958),(1097,927821796849270862),(1098,1117019166458519654),(1099,8781492448984833310859),(1100,9113727496545490886798),(1101,74962293218737005958398120),(1102,16107036775),(1103,1085498366644265136),(1104,16107552879),(1105,86321730314382),(1106,123152752181295),(1107,123156980162656),(1108,66497856631103600076849208),(1110,1112523810752897176),(1111,1040445877024571527),(1112,102266258841646),(1113,28714386540300845317300241),(1114,10335445067),(1115,38690090871222504845148185),(1116,36876480528639309231087642),(1117,12617998514),(1118,71939794175231497467723872),(1119,1532054),(1120,14429937817),(1121,136352328261805),(1122,115462546604170),(1123,945852139351171210),(1124,11476877451),(1125,38689205188786497910145053),(1126,134706013839548),(1127,14429667475),(1128,61056436064227560790884384),(1129,1466515),(1130,36876591452328370553446455),(1131,977398780709625990),(1132,6604483882421530288226),(1133,6530642832140206948366),(1134,38689205319407381657133081),(1135,1112507319017750670),(1136,135797337276502),(1137,102816753819802),(1138,1532046),(1139,1761427),(1140,35667554709024130031992854),(1142,33249407921889691792883726),(1144,515043509754826765136007618694),(1145,106115355795602),(1147,864792845294567576),(1148,14429610126),(1149,12550815914),(1150,7084401006900636123292),(1151,4280162592940209135666),(1152,8892402629997193986249),(1153,16040878255),(1154,9150449786876590481433),(1155,977380085656101010),(1156,977373487780929670),(1157,10335936647),(1159,135797739929686),(1160,6604465837232668205094),(1161,1116998267818156087),(1162,136905774481494),(1163,135797740027990),(1164,135797337145398),(1165,117657945956491),(1166,1286286),(1167,117661636952203),(1168,38690090776633718060875801),(1169,1013429227600077003),(1170,963854992854335627),(1171,8781587041617827709063),(1172,4169401061505165950993),(1173,123155705282656),(1174,36574359754197344006119446),(1175,1117016417008984216),(1176,102266461053066),(1177,11208343687),(1178,5030567478075590503226951418216480),(1179,9113529338161618075786),(1180,74357239909522246041436310),(1181,6973445756352803045408),(1182,6530723898583773806624),(1183,9187550532427432263849),(1184,1116976274834137143),(1185,75264709168105197135397064),(1186,116012101058702),(1187,9150422825756194070571),(1188,1949815),(1189,1089994268951330911),(1192,14765670587),(1193,35667111987164711735386134),(1194,38690090871222504845139993),(1195,132505379938511),(1196,4243179011357081419802),(1197,33249260347934903093248014),(1198,554661822215434069496056717367),(1199,13892763783),(1200,8929093429219252453522),(1201,133605092835482),(1202,596759038729692485308101558416),(1203,123159665295455),(1204,38690090632502035633012768),(1205,1040449725315760270),(1206,35667111987164711735410735),(1207,9039454100151123853362),(1208,1071952928111419431),(1209,8781546492180361756807),(1210,38688024583653332080656413),(1211,8855306451275415355536),(1212,35667554709024130099240998),(1213,9187577545777181294729),(1214,136905774252086),(1215,1112442440247590937),(1216,123709890961608),(1217,36876591447815424003498039),(1219,1810632),(1220,14094516424),(1221,120958292803731),(1222,1117025764334338260),(1223,3800457151388492054542),(1224,1108003719927357575),(1225,14161232019),(1226,1654931),(1227,9150675048229672149130),(1228,33249260347934903160397838),(1229,7933045819780329840787),(1231,9187564043225576104141),(1232,121510599164104),(1233,5571448169104933314598),(1234,120960373448851),(1235,1112507319353196683),(1236,8892402618450711232713),(1237,114363102478511),(1238,34760565345026766501437466),(1240,15839494325),(1241,9187586552975295127721),(1242,1071960626908471438),(1243,1112510065985036430),(1244,932341341543014542),(1245,9076811512942943707286),(1246,4353868498943659786262),(1247,9113529338161618182286),(1248,1040449725382910157),(1249,71939572733229025648550088),(1250,1116998823077904536),(1251,1843416),(1252,10335953035),(1253,8855428066609309745324),(1254,38690090848701209247350832),(1255,34156212967058508257304590),(1256,4340792216068984735397028978540558),(1257,10403078286),(1258,3579091739248066830365),(1259,7896134285344537362527),(1260,869297544030929050),(1261,12953518253),(1262,38689795687284129889910801),(1263,15101296841),(1264,1843401),(1265,1117025764334338265),(1266,133605160050838),(1267,1108019114164265138),(1268,4722659249284238802973),(1269,8781690624412679782535),(1270,553978492321464352),(1271,4538335941879778246681),(1272,16376406204),(1273,1121531563521802409),(1274,1108003719927636118),(1275,120960373604556),(1276,1117015867454570701),(1277,4464404833902378024992),(1278,36876591438814822623879230),(1279,8892402629997260972201),(1280,810746350761476242),(1281,9187564047074940551344),(1282,1121530463204991160),(1283,123709622419609),(1284,134702725243050),(1285,38690090871215908446470169),(1286,8892402621749313249456),(1287,62871522110316104501043340),(1288,1040449725517127830),(1289,1071971074416271499),(1290,38690127764698557099524143),(1291,130855776862347),(1292,13892763793),(1293,4169459615997977436239),(1294,16510755047),(1295,84672462856331),(1296,116011027513491),(1297,9187568543526802849994),(1298,38689205319405182029922321),(1299,13825335350),(1300,12953518237),(1301,35667112131297494145032214),(1302,8929188018558074314926),(1303,869297544769175725),(1304,75264709168105747360973009),(1305,13624361099),(1306,1108004270019068039),(1307,1071971074416656519),(1308,128106058088617),(1309,120960574505107),(1310,963853893275631759),(1311,74357424381469331744735432),(1312,121510599155912),(1313,71939572733229025648525512),(1314,38689795687284131098124336),(1315,8006463455270622003256),(1316,1121529912979284173),(1317,15906521293),(1318,596756922519140291203741106320),(1319,130307229155533),(1321,75264524673637914204553384),(1322,1040450275608019079),(1323,4722803380417381130272),(1324,106115422691473),(1325,609138438975003871660796985550),(1326,74357719596934552620417159),(1327,1121530463808970968),(1328,9076843046387410723023),(1329,115462278439051),(1330,837765192430837806),(1331,16376496341),(1332,9003092095590653927628),(1333,15101239504),(1334,106115422896285),(1335,134156258123976),(1336,16309403879),(1337,9076838534540707905743),(1338,9187564047075276284112),(1339,1228939),(1340,7342299588977828159502),(1341,38688024583651132520529945),(1342,12550643854),(1343,38690127728669760617431095),(1344,86322065752118),(1345,95669055742107),(1346,132506252443863),(1347,120960037634187),(1348,120960037904523),(1349,35666890770368059538858009),(1350,12952510513),(1351,16510673103),(1352,16175079631),(1353,134156526518481),(1354,103916332540050),(1355,119311374598343),(1356,990905181410640010),(1357,120956816359563),(1358,106114483200145),(1359,8117522241875204046988),(1360,123708816728209),(1361,95669055742095),(1363,4888650045273050192476414616731680),(1364,38690127778218153081290807),(1365,16309428455),(1366,810743601982406702),(1367,75264524673637914204897454),(1368,8744680032228582244526),(1369,8117490733722457489582),(1370,129757137608891),(1371,38689980154724318236360763),(1372,707150363245985846),(1373,15101198541),(1374,16510755023),(1375,120960373629133),(1376,1121529912979325133),(1377,9187347845151943131182),(1378,589328979830612178112788103307),(1379,8929215041255417430220),(1380,120960574972092),(1381,38690127764709003466760254),(1382,8892402629997193863337),(1383,91819019985034),(1384,1261591),(1385,134156526518476),(1386,10067517575),(1387,10402349110),(1388,36876480744838482845556810),(1389,16711999695),(1390,132504104689837),(1391,38689980177243966513332286),(1392,56220806572727744059539488),(1393,45943350546417413804965905),(1394,38689869474257676955795515),(1395,1121528263376208072),(1396,136905037021384),(1397,8117544759873340907660),(1398,9076766473643772469383),(1399,9187586561773535764649),(1400,1108004270019068057),(1401,14832697501),(1402,9187573055922724569288),(1403,131957301878956),(1404,12953452701),(1405,1085494518957662409),(1406,132504104698001),(1407,132504104444049),(1408,990911229328998604),(1409,74356870938581184680190095),(1410,1085498367919333552),(1411,1116975727226069046),(1412,990911228859220168),(1413,133605831139541),(1414,1108019114164002994),(1415,130305953980554),(1416,16309346511),(1417,133605428011155),(1418,1117027414004367539),(1419,9076838533990616080519),(1420,65289816507438526236926088),(1421,9076870067985174831270),(1422,38689795628729638756933664),(1423,1121529914052993224),(1424,8966108527751958323354),(1425,14765605051),(1426,106115422830746),(1427,16712057063),(1428,133053592002706),(1429,1089973925570625682),(1430,94018647244934),(1431,1062970470889316507),(1432,132504104665233),(1433,127008090284167),(1434,38689795628729639025369120),(1435,74357719601440902301991080),(1436,134156593627341),(1437,1040450275608486035),(1438,1121528814004502732),(1439,136903762043084),(1440,9187586561224451154121),(1441,136903761952921),(1442,136902151110809),(1443,38690127728674708889518135),(1444,74357719524866509396623495),(1445,9187586568371948028113),(1446,5050929127934815294000939356725422),(1447,136903963140277),(1448,1089974476467503274),(1449,16711950544),(1450,1121527164938453209),(1451,15101264080),(1452,616568497283720817802066198702),(1453,16712098030),(1454,74357904041835846471565366),(1455,8892375593004521857169),(1456,134156325191853),(1457,1117025764669882573),(1458,8781582535272575656075),(1459,136905506889943),(1460,71939572746743123132670154),(1461,114912522723482),(1462,1121523315305160857),(1463,4722803379867624931353),(1464,9187586566172521988309),(1465,134704336044232),(1466,11879637135),(1467,136905641001160),(1468,1089992070465708237),(1469,38689205319407381120262161),(1470,38689980177242316977455166),(1471,38689795484596856615723040),(1472,133605428265141),(1473,111064097464474),(1474,133606502006965),(1475,72846562326917117336223944),(1476,8781587041621250498699),(1477,95668787273871),(1478,123709890822301),(1479,5571448169104933314610),(1480,14094516411),(1481,106115422896298),(1482,16712057047),(1483,7121294485150973870134),(1484,1089988771796639923),(1485,103366643761309),(1486,14564368538),(1487,16175128803),(1488,1071971074416623791),(1489,8892402606353935581350),(1490,98967590600758),(1491,74659951060848155867603114),(1492,1108019114164297941),(1493,8892402596457995182222),(1494,8523364151435707105334),(1495,10268860558),(1496,71939572701685683831554182),(1497,134155184021683),(1498,14765670547),(1499,8781487944834846146698),(1500,927826195768303754),(1501,14765605011),(1502,74962514606684188628893874),(1503,102814740168758),(1504,123709823770769),(1505,106114684625049),(1506,106114214731921),(1507,106115490029721),(1508,106115020071065),(1509,1094478076094660755),(1510,106115221594269),(1511,8781582520977380917393),(1512,1112498520643133574),(1513,990895282651816076),(1514,8597119583838369095820),(1515,14765400237),(1516,128108541042822),(1517,8781690607368437842089),(1518,869298644482064438),(1519,103366643761299),(1520,8892402629995650326701),(1521,66498447057536491931697290),(1522,1080943080842584118),(1523,71938761044935444219871286),(1524,869296444452053046),(1525,70125667476928928400097416),(1526,1040448076048294042),(1527,1117028513717313716),(1528,15973744735),(1529,36876296268389996135145519),(1530,7933036814230610911367),(1531,14094499994),(1532,134706416214162),(1533,9076770979995400331402),(1534,98416425296010),(1535,119311106113690),(1536,36876296263881447094837295),(1537,14094516371),(1538,8265082710607321956496),(1539,38688024583653881769361433),(1541,3505174138220519301142),(1542,8265109701964690702432),(1543,98416425255046),(1544,589328979572258664293644484742),(1545,9076892583233458749586),(1546,8781487944834846253198),(1548,15033819231),(1549,1035947225132884102),(1550,74357424376962983069401222),(1551,1108019114164281522),(1552,9076892583233794293906),(1553,8929066401023344656523),(1554,1008919576631623775),(1555,8781438389294415822982),(1556,64987437582162320977649798),(1557,74357719596934552016502918),(1558,1008908577555210283),(1559,7342335626572550955046),(1561,7489927593560938135594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568376,get4 s2568376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252c34c89ad0f79 0x1b9c00e83f90772 0x9438d86bd184a 0xdd4236846b1832) (w 0x4b4085811101e2 0x69c1f447bd8ffa 0x3c3f086a90c66 0x6e403680790a2a)) (q (w 0x444087810b0f7a 0x1f821f4c05b0ffa 0x1a623dec1110f46 0x4cc06686611166) (w 0x1ffc354814d0f7a 0x180c30381b9001e 0x1b4039805b06ea 0xdbc262899500f2))) (q (q (w 0xdd42368c1900da 0x1b9a3dec3e9030a 0x252c11782330546 0x11402189631816) (w 0x33444986990cda 0x61409980bf0032 0x1ef438d88e707d2 0x1a661ba846b08da)) (q (w 0x51415584c505c1 0x3094373868700ca 0x1ef434c811101fa 0x181c2f883e9030a) (w 0x2fc41ba846d1832 0x19bc0688660830b 0x131618884be87d3 0x1cb22f8c185026d)))) (q (q (q (w 0x181c5f8851912a6 0x306435f89670bfe 0x1e222ffc37508d6 0x214c397872d034e) (w 0x183408881f50a32 0x9944ae813505de 0x61401286030c0e 0x11ac60c86bf12ce)) (q (w 0x2fc06585ff06ea 0xdec5b583768bff 0x1f342ff86d48c07 0x6141ba846b0d8a) (w 0x256431843758be2 0x4443f08c21034e 0x57409a86a901e2 0x34c36288911042))) (q (q (w 0x1a6622d81268bff 0xdd23dec30d0601 0x306401285f10bfe 0x960c2878f030a) (w 0x29ea0c2c3111855 0x9342f0437583f6 0x1ed450845f18482 0x75a2ffc31112d6)) (q (w 0x5d425147b583ea 0x128624584a08947 0xa2a3fec4af0921 0x22d42aa47ff834e) (w 0x7460d480d89da 0x3aa429c3f907ea 0x7425f48ab8326 0xc345ff48b38036))))) (q (q (q (q (w 0x76245ac3f907ea 0x29c09c48eb83f6 0x116c21f48ef8216 0xf1c21f48f581fa) (w 0x1a22486ca630782 0xcd4275494b93d2 0x253e1e383c0929b 0x1f7a4a9c1750e71)) (q (w 0xc2c1d549598196 0xed45fb430b8a2a 0x2b245fb43ab8602 0x12da4aec2fd08a6) (w 0x8bc1454967898e 0x24b6060892c930b 0x2d4a457c079115d 0x1acc24249958d66))) (q (q (w 0xc724cec0250906 0x3e409a431d8646 0x26be2688540935b 0xc141ae49e98a2a) (w 0x1dd442e86ce94a3 0x21764a986d68eeb 0x2a2a4a9c6151639 0x3ec0994a8b8b32)) (q (w 0x286e2818a1a954b 0x158a564c1910b91 0x1c3184b1d8772 0x81c0034b6b8016) (w 0x6fc0db4bf1841a 0x2c00387e097ff 0x302e16987e09813 0x4d406580710fa6)))) (q (q (q (w 0x4da60bc1d30266 0x208260cc0cb00ee 0x306e0878c0b9816 0x211a612cc171832) (w 0xb5c5324c2b8216 0x20ec16a86b494cb 0x146c0c1483b94ca 0x7b2618c1ef03d6)) (q (w 0x2c003815902ae 0x6c40388c30986b 0x5640ad88fa986f 0x30de4248c19186e) (w 0x7bc0f68041159d 0x30de13a8c36959f 0x2f7415882d71559 0x9d41378c3705da))) (q (q (w 0x2f7441d82ec97bb 0x305e4238c169077 0x42c5ee8c251075 0x20ee5ee883b182e) (w 0x1ad25eec00d1811 0xb4c16a8be9040e 0x4bc0ef8bde982f 0xa6261bc0c70212)) (q (w 0x4d40ef807102b6 0xb940888c371832 0x30de41d8c17107e 0x6f461cc111053d) (w 0x1b6261ecaad1877 0x30ec5f449cd939a 0x20fc61b8c3d05ae 0x9bc41d82e5182e)))))) (q (q (q (q (q (w 0x43414f483b84ea 0x305e5ef8ace907f 0xa7a61ac00d1869 0x30de0d58c17982e) (w 0x17942f083d30b05 0x2c00687dc987b 0x44c5674c3f800e 0x310e03b87dc9883)) (q (w 0x2112622c51703d9 0x1dd436782d31832 0x42409c483b9076 0x1dc0b24845818e) (w 0x1c46214c4780e2 0x6b403b81589887 0x82c622851703e2 0x42408687dc9893))) (q (q (w 0x313605684429897 0x1b3a627c38108f1 0xc1437e4c5185a6 0x93c14d4c538e06) (w 0x315e0c581ec98ab 0x70c61c4c598322 0x317615c8b5098b7 0x70c466c8cd0b05)) (q (w 0x145c27d4c5f8f5e 0x178c2f081b506a2 0x2d842ef4c618f5e 0x314662886e296c3) (w 0x4d2631c0770271 0x4cc06580c70fa6 0x319641d82cf05a2 0x7aa62ac24718a9)))) (q (q (q (w 0x2b5a633c1910316 0x319441d82cf059a 0xe041c287229077 0x43408487de95af) (w 0x4fc3314c658dd6 0x240c2b2467f8cfe 0x214e1dd885298d3 0x289630385f31449)) (q (w 0x3142635c51b0c19 0x1c46054c518f2a 0x31be09b8c6d80ee 0x302660482d31749) (w 0x6b460580d318dd 0x31b4604820703d6 0x31be628827104ee 0x2ac28d851d1839))) (q (q (w 0x240028139176e 0x7a43064c7181a2 0x31ce637859f18e2 0x1f40f6851b10a5) (w 0x341038c7118e6 0x9dc2cf8c6f01a2 0x2892429cc5104e2 0x1b5c512c3f507f6)) (q (w 0x1a041fa813b081a 0x191c0998ab90156 0x344618806b0f9e 0xb4c0e9859f000a) (w 0x31b44998c309573 0x20ec33288531572 0x9dc1698ba5040e 0x183255ccc5104e2))))) (q (q (q (q (w 0x214c2cf8ab903ce 0x28942068c6483cf 0x1a0c055813b07ea 0x34400682c10266) (w 0x31b417686e70c92 0x1dc5ba807d00d6 0x30c2512cc510b3e 0x30246058207035a)) (q (w 0x289409b80d1003e 0x20ec42981e70cce 0x6b6628827104ee 0x299445882d50d99) (w 0x306a0d6c1ad03cf 0x4d4068885381a6 0x17cc4e64a25826e 0x29e45d649cd8c0a))) (q (q (w 0x85436e8383139a 0x181412782ed03ea 0x6b43708c510c0e 0x2ac3e7807100b6) (w 0x1dc3e980d10266 0x1ad4512806b0c8e 0x30724e6c2d305aa 0x315a53cc60b0a36)) (q (w 0xa0c1068a79036e 0x34409980ab139a 0x1dc3e9807d00e2 0x20ec1428c51144a) (w 0xb4c16a86b5035a 0x1dc0c58182939b 0x1832512c1ef03da 0x26fc09a4a798b46)))) (q (q (q (w 0x302c02388989573 0x4dc09a80d101a6 0x2eb44738c6c975b 0x29943e1860d175b) (w 0x233a60dc9cd0d9a 0x43c3f04c5781ee 0x12141a7812a98df 0x10cc09a4c7188c6)) (q (w 0x1e9c1f880d118da 0x121c1d48c738642 0x182c0408483103a 0x299460d851d0a2e) (w 0x6da63ac9cd0d9a 0x4d46338c77808e 0x30761de8c1c98f3 0x18042f98a4718e9))) (q (q (w 0x146c37784c304ca 0x145c37981ad0dee 0x27343668a651836 0x291c11a86ea948f) (w 0x146c28b86ef0de6 0x20ec33382651836 0x1b3453281ad0dee 0x319c61841ad939a)) (q (w 0x34406987e1008e 0x84c0358137026a 0x1b3453281ad0c92 0x233a0d6cc51139a) (w 0x1c400748cf8212 0x23124e6c07700d6 0x34c6314a47815a 0xeec46388f89837))))))) (q (q (q (q (q (q (w 0x6c40888c1b02b2 0x9c413b800691f3 0x310c16787d298cf 0x6b263ac1d300ee) (w 0x23940d64c7b91f2 0x31fe08881ac98fb 0x31fc0998c0f0545 0x31ec63e807700e2)) (q (w 0x44460d4c7b835a 0x31fe1a387d098fb 0x320647182410539 0x320e44882d71041) (w 0x321636082d70dad 0xa7a643c0d3117d 0x322608681350086 0x6b2645c5130921))) (q (q (w 0x9041514c87990e 0xa8c40c8240991b 0x10c022883b11c6 0x320c0868133026a) (w 0x6b44678c7b190e 0x1b5416b86be9033 0x321e08888e29907 0x2ff609a8bfd0539)) (q (w 0xd72647c5730bc1 0x32245fe4c9180ba 0x2ff415a877497fb 0x1743234c898266) (w 0x32260888c889927 0xac076890701c9 0x1dc47249078196 0x325e15782ea992b)))) (q (q (q (w 0x13ea64acc951911 0x32662f185e106a2 0x64c0724c9b84a6 0x327e0868134993b) (w 0x1c40ef815b0545 0x31d40888ca185de 0x23944248c891076 0xa6611b82989947)) (q (w 0x1c4652cbb90265 0x4ca653c10900fa 0x329c3304ca9981e 0x32546518c8900e2) (w 0x32ae0c581f0994f 0x1982656c1090269 0x329c64a8ca3193e 0x15264acca7195a))) (q (q (w 0x327e090812506a6 0x328263acc750269 0x1dc09980d518f6 0x4d464a80d71912) (w 0x31d60888c8918ea 0xbaa63dc5a11779 0x31d2456c5e3115a 0x246524c95995a)) (q (w 0x1f463a81091943 0xbba63acc89192a 0x12242744c8984ee 0x159c2d08490992b) (w 0x2f2e5e580ab0ad2 0x120a651c17f03e1 0xe841804ca58842 0x7c0f84ca78736))))) (q (q (q (q (w 0x261c2f24cad8032 0x14ae282852a995f 0x6da658c2ff074d 0x3164659c1f10086) (w 0x32d60c8818b02ce 0x240265bc2b505d1 0x144c2a149018a26 0x144c26e4cb9898e)) (q (w 0x178226ec5450a92 0x238a65dc57f056e 0x120265ecc551506 0x145c3064cbf873e) (w 0x330e29c85de9983 0x27ba662c57f0bbd 0xe8c1804cc78296 0x332e083843c9993))) (q (q (w 0x12da666c32d09bd 0x14542a34ccf899e 0x334e41d80e899a3 0x335637b84010ccd) (w 0x2eb636a85a51759 0x335e37084010cc9 0xb4c35a8287175a 0x7c55c4bad85aa)) (q (w 0x4d448d80a3184e 0x2ae62cf860b026e 0x2ae402d8a510f9d 0x25fc36b848706fa) (w 0x16744be86d90cca 0xa1c1fd86b5175a 0xb4c16a86070c0a 0x81c2ed82ec92fb)))) (q (q (q (w 0x171c13b8271174a 0x121c24183290b9a 0x14cc28d894294a3 0x1ac1d445338b8e) (w 0x26d4263894380fa 0xbb40df8533144a 0x172c1388ba5040e 0xc041e989f30b8e)) (q (w 0x2074243848314a2 0x6540e28ba48a67 0x173417582ef04ae 0xffc36a81ad0b96) (w 0x1b3c1fd85330dae 0xa1c16a86b5059a 0xca426f453385a6 0x2ec40688b2c944b))) (q (q (w 0x147449c8a73026a 0xea41e3831300fa 0x8541098c730602 0x2074243848305de) (w 0x100c36a86d7035a 0x199429986e119ae 0xa1c1fd86cf0d6a 0x25f416982d5059a)) (q (w 0xff42008670835b 0x19ec1ff8740859b 0x100c33742cd859a 0x43c09c45338e52) (w 0xbf417f83a892fb 0x42c087815694a3 0xb3429987349573 0xfc41928a3e859b)))))) (q (q (q (q (q (w 0x1cec1ff86748a67 0x19e41ff873e947f 0x81c16182e8975b 0x335e0e68c3498e7) (w 0xd266cc04303d9 0x334c0778b0712f6 0x1b5c5d2825504ae 0x84c60c883b07f6)) (q (w 0xbac177820d040e 0xb5414386b518a2 0x25ee0d6883b05a6 0x84c583c32b0069) (w 0x120c1778889041a 0x20ec60c8c51090e 0xfec4bd86b519a7 0x6b416982d5050e))) (q (q (w 0x25ee03a8c28835b 0x152614ccd903e1 0x4ac2f2803d06aa 0x281c3ec4cd9824a) (w 0x166c2b54cdb85f6 0x307e2d18c1e99bb 0x1aa266fc27905d5 0x9c4633800b001a)) (q (w 0xc942e64c6784ee 0x225a670c59f07e2 0xc144de489780e2 0xa7c0d88c0e99c7) (w 0xb3c37e4ce5853a 0x146c5384ce78daa 0x88410d8ba499d3 0x1b741bf86d299d7)))) (q (q (q (w 0x1b5c30a852a99db 0x86410f8ba499df 0x33ce22887b699e3 0x182267ac7d1090d) (w 0x142c3d14cf78a16 0x1a6607e869899f3 0x33ee155814505c1 0x20824c0c40b1301)) (q (w 0x125267ec0c70196 0xda401244958392 0xd2601f834886d3 0x2d02530c5a514c1) (w 0x144c53a4b418b3a 0x2f460118bd094eb 0x2b32435c59b10d5 0x15e45334acd8a26))) (q (q (w 0x2d7e1ce8b5e94cf 0x2e9a43dc51310f5 0x345004ba78c16 0x27a61c789e89403) (w 0x2b525edc51b17b5 0x182c6344cff8196 0x131628c84c498d3 0x1e2a604c00d1811)) (q (w 0x168c610478b8b46 0x248630889209843 0x2fca59ac6151669 0x10446704bf38baa) (w 0x1ac623586b099c3 0x2ec2557c513155d 0xc4bd4bb18a3a 0x21fe1e6887e92f7))))) (q (q (q (q (w 0x6121bac2cf06e9 0xb4447541858a32 0x25562cc895491d7 0x3282483c169120d) (w 0xc4784d018216 0x270e17d89c291e3 0x2d62565c6151595 0xb440ec4b598b3a)) (q (w 0x29ee1678a7a9a07 0x11ea682c46f07b9 0x105c5114d078c22 0x304628e8c109447) (w 0x1e42684c2d10f19 0x184c55347918a26 0x29ce2d28a729a17 0x13124d4c5151351))) (q (q (w 0x11ac54544c58b4a 0x2cd62368b349517 0x2fca5e5c23b1795 0x11b44a94bf38a16) (w 0x17fe28c85fe92a7 0x308a43fc76310fd 0x185c1ba4c238012 0x6162d2818486eb)) (q (w 0x2b2a483c005120d 0x163c5be446d88da 0x2df630b8d089597 0x13ea56fc59115bd) (w 0x16545154d098386 0x146c28e86d90da6 0xc141c08c909a1b 0x94c174446b88d6)))) (q (q (q (w 0x2c562ad8b149923 0x1bc2576c01915d9 0x1d9a687c6ef0a0e 0xeb460147678a02) (w 0x300e303860107be 0xbbc175820d172d 0x50c33286811076 0x181c2f9847b0292)) (q (w 0x191c03b8c51035a 0xa1c16a86b500d6 0x2ffc0f54b9785a6 0x206406a891b003e) (w 0x28c17782ed1076 0x31445ffc137026a 0x344e15f82ea9a23 0x81c1068c091076))) (q (q (w 0x314416982d50d6a 0x191c36e8ae3050e 0x6b43038213042a 0xa1c16a86b518a2) (w 0x1ad46288bff05a6 0x2e5c169828705aa 0x327a571c2d30dae 0x2415e80b101ee)) (q (w 0xcd40d68c028163 0x2fc302860706b6 0x2e5e16980d10daa 0x2ffe3c7805b10de) (w 0x3434601c01f176d 0x300a64fc0d51236 0x327a686c0d51236 0x4dc05f81ad07b2)))))))) (q (q (q (q (q (q (q (w 0x1ad45ff860718da 0x6b6169828705aa 0x4dc0d688530da9 0x1ad45ff8c6d026a) (w 0x6b6169828705aa 0x1ad428e83d91a19 0x4dc3c782d305aa 0xc445d84853850e)) (q (w 0x34c6058a17008e 0x4d43c788530daa 0x1b4c3e7851d026e 0xb4c16a86b5035a) (w 0x31c61241ad850e 0x107c01a825501ca 0x20ec6698c1905d6 0x81c1068c09035a))) (q (q (w 0xb5435a8c510426 0x6b61438ae305a6 0x1f3c02d8b9718d9 0x1ad414381ad1a22) (w 0x31b443782d305aa 0xb5435a81ad1a22 0x7aa0d6c2d3050e 0x269c48f41eb9322)) (q (w 0x121c43f848490a7 0x1b7430683850dae 0x7c410982150c8e 0x2f9243fc37d0a3a) (w 0x344448fc213042a 0x314443f86d31323 0xb4c14382d50d6a 0x26440d6487f835a)))) (q (q (q (w 0xa1c62882d50d6a 0x12b45ec499185a6 0x2f9c09a44ad8046 0x14741bc8023026e) (w 0x1ad443f89910da6 0x6b41be82d305aa 0x151c0cc8cd690ff 0xbb440785170a8a)) (q (w 0x191c1c186dd05de 0x21fc3e7806b123e 0x314435a81ad06fa 0x6b616982d5050e) (w 0x6da169c33509cd 0xb560f68c290386 0x3412273c8c70271 0x32cc0f6487f860a))) (q (q (w 0x247e1d68d04918f 0x295a4c8c04b0c39 0x4fc34249a786fe 0x2b8e0238ace94af) (w 0x137e25b8b1b09bd 0x28aa58dc0a90265 0x26b2515c6070c02 0x261c5434b9780e2)) (q (w 0xb942f043ab8756 0x2f9e03c830a97cb 0x1c725ffc2570b91 0x4da605c6530706) (w 0x30bc1bc4c2580d6 0x31b66808c46985f 0x327e3a484c30ead 0x2c669c00d184d))))) (q (q (q (q (w 0x335e103820d17e2 0x2fc4005800d0c51 0x19f2682c20d040e 0x3436003800b001a) (w 0x26f2688c0710d89 0xd0c3ac49bd8606 0x345608586328eb3 0x27c268bc45b0bc5)) (q (w 0x2fbc4fb4d1984a6 0xb542a24d1b84a6 0x347e4c385e29a3b 0x2421aac35500ad) (w 0x28c14e406f80de 0x348e541829c9a43 0x20e2692c4f50bc9 0x1792466c4f5119a))) (q (q (w 0x130425d4d27889e 0x2c006815c9a53 0x340ab4d2b800e 0x1ec4b9837a9a5b) (w 0x34be10682e892e7 0x182c4b94d3184ee 0x44c626829c92e7 0x182c03d89ea989b)) (q (w 0x2c762d18b1c93d7 0x28d62d183b91469 0x326a699c51b0f85 0xc8c4d04c9b82d6) (w 0x13a24d0c3f507f2 0x2bdc2c14d358916 0x326257bcc99187a 0xc9c2e64d378afe)))) (q (q (q (w 0x64c4444d398652 0x281269dc2ef0906 0x9c46954d3d84ee 0xa7269eca051a7a) (w 0x12c4b14d3f856e 0x31d43334d41808e 0x113c0124d43835a 0x351e51984429a8b)) (q (w 0xfa61ec80d307d1 0x21b6282850310d9 0x1c005800d0cc1 0x352e51085669a93) (w 0x6b421f80f10521 0x2c00386a89a9b 0x1c0ac4d4f801a 0x1c4494d51801a))) (q (q (w 0x1b4a6a9c00d0016 0xa3a6aac71f02ea 0x13cc657428f835a 0x215a6acc3011aaf) (w 0x215e285848b0b2e 0x356e287850b0e89 0x33e2458c8b1061d 0x11dc39f4d5d835a)) (q (w 0x357e01285eb0ba2 0x353a6b0c48b17e5 0x6b428b8aad0ffe 0x1ffa6b1c2330ba6) (w 0x359611985d3035a 0x353c6b28ba31559 0xad45ee82a51ac6 0x28044358b6b02b2)))))) (q (q (q (q (q (w 0x2c00381571a56 0xbac15f82c3001a 0xbac15f82c3174a 0x2e8e3058ba29ac7) (w 0x353c5d187ff1559 0x6b4152815702b2 0xb0c5ee82330ba6 0x17226b2c2bf056a)) (q (w 0x104a6b3c59b0ae6 0x142c2754d698f02 0x1b32275c5d5034e 0x22e26b5c1ad05ae) (w 0x88464448b98ba6 0x2f726b1cd631adb 0x122c14d8ac317e6 0x18a40ac8d651746))) (q (q (w 0x353c5d28b6b02ae 0x2c500800d000e 0x9dc13884ef09ea 0x2b0e2ce859b1ac6) (w 0x16e45618be50a85 0x16f66b1860b0b7a 0x25e2561c513166d 0x2e8e16b859702ea)) (q (w 0x21ac5b58b9317ba 0x9940ad81590c52 0x9c413b8d2b174a 0xad42f04be59ac6) (w 0x9c40038be49acb 0x9dc0058d6304ee 0x9dc0068d6304e2 0x2b0a5f2cd6304e2)))) (q (q (q (w 0x16f40e98be5098e 0x358c13882771a56 0x2f9628b8c348b7b 0x9c42de8aad042a) (w 0x16f64428d6304ee 0x1bc2556c05d0e49 0x1d226b1c5d30ba2 0x164c12f4d6f8b2e)) (q (w 0x69c36d4d718466 0x18443044d738d9a 0x3400387de9aeb 0x50c0074d778016) (w 0x4fc31f4d798c7a 0xf402a4d7b8286 0x25e202ac12b024a 0x25e26bec1ad0b26))) (q (q (w 0x6dc0f74979835a 0x60c6bfc0030036 0x360e005800e9b03 0x2c00680070c51) (w 0x2dae0068b6a9b0b 0xee412189a10879 0xc9419687f89b0f 0xc8419387f8864b)) (q (w 0x56c19d85329b13 0x1fe42b384a9014a 0x29041e987a9146a 0x361c4b183250602) (w 0xee421e82430b46 0x36360d6828c9b17 0x2bba586c2391619 0x15fc43c4aef899e))))) (q (q (q (q (w 0x345e68b86889b1f 0x36462c985990e65 0xd619580890069 0x226405875d0e0d) (w 0x33e436d81750e89 0x142c39041db83b6 0x184c3aa475d8a22 0x118c503480b8c2e)) (q (w 0xbb267cc40f0d12 0x9ec6a94d938426 0x31d43734d9584e6 0xda43064d97835a) (w 0x366648181b486d3 0xbb25d5c06b1755 0x14341ae4d9b8432 0x5e40f8435d860a))) (q (q (w 0x367607c87cc82f3 0x367409a4d9f9832 0x2ff65fe81329b3b 0x5fc52e4da181f6) (w 0x368e0358a7c94bb 0x1f326d2c0fb0a49 0x3dc42340ff81fe 0x369e1df89a4908f)) (q (w 0x27226d4c06b0269 0xcec4434dab81f2 0x36be19d83769b5b 0x1f326d8c2b31b41) (w 0x4243e64db380ee 0x36de2cd89349b6b 0x28126dccc690c19 0x209c4fd4dbb898e)))) (q (q (q (w 0x5ec6674dbd8e6a 0x36fe0d682de999f 0x3706108820b0c3d 0x329a6e1c1ad0c11) (w 0x121c22fc48308be 0x371e5508a071b8b 0x50433788470d11 0x1c432887cd028e)) (q (w 0x1f326e4c06b00ee 0x31c4514dcb808e 0x1c461587cc9147 0x32b46e54dcd80ee) (w 0x1a226e5c0a303de 0x51c0a0866f1b3e 0x372409b81350146 0x3726283872e9b3f))) (q (q (w 0xbbc16082750c3d 0x2f6a6e7cbc905da 0x270a659c17b1966 0x81c30f4dd1870e) (w 0x373e6e78bc9041a 0x37360788dcd0269 0x9439a82cd1a0d 0x9c42e54dd38e52)) (q (w 0x2fc24d4dd58aee 0x37346c6449b82de 0x1ca41c08dd29b9b 0x375e2cd88269ba7) (w 0x281a6dbcdb70c19 0x301c3374dd9870e 0x1944035891c980f 0x1c6c6e986509bb7))))))) (q (q (q (q (q (q (w 0x92412388689ba7 0x924469823c9bbb 0x37862ea872e9bbf 0x261a6f1c9570a8d) (w 0x37846e14de5960a 0x2f6600d8bd89bcf 0x281a6e4cdc90e59 0x15cc6de4de9869a)) (q (w 0x186467d4dbd8bc6 0xf0e1e1857099f7 0x23f22b8c4cf0921 0x1143e648fd839a) (w 0x23d4615891d1832 0x166c2b98db89bd7 0x6b46f58c069b73 0x301e37e86d50dd2))) (q (q (w 0x37ae27084170905 0x185c39487350e62 0x376a6f6c6190c26 0x1bf46f68c071b3e) (w 0x4dc6e58134980f 0x4dc07b8db29b97 0x2740924db38266 0x1c43e68db301ee)) (q (w 0x301c152891d00ee 0x22e60d688b8980f 0x1bf43748c071295 0x329439a494b83ea) (w 0x252c30c86130e52 0x1064653494b8dfa 0x1ca4652c483090a 0x367c0a286511b67)))) (q (q (q (w 0x301c34486fd1296 0x10f400c88149297 0x20560788133026a 0x19bc133813d05b5) (w 0x1b540d681f51296 0x1ba460386890556 0x145c6db494b8dfa 0xb2c0b481829b6f)) (q (w 0x376e0e682d51afe 0x24d46dc88fd102d 0x301c34482ab035a 0x363247ec6fd0dd2) (w 0x174c1198dcd102a 0xaac36a88fd0e66 0x1bf43748c070d12 0xaac0d68dbc91fb))) (q (q (w 0x1bf43748c070d12 0x373433748fd91fa 0x174c1198dbf04ce 0xaac36a88fd0e66) (w 0x1bf43748c070d12 0x17642da854291fb 0x36346ed85de9b1b 0x363628b860d0b3a)) (q (w 0x32fa6dcc5730bc5 0x178c306857d0b6e 0x1cd439885171b1a 0x186430986170e52) (w 0x252e4a58c070dfa 0x5143288db30cdd 0x252c47e8d9f027a 0x23f660386890dfa))))) (q (q (q (q (w 0x24d437e494b889e 0x243c2e98778926b 0x6b43068585122a 0x165c55b4c078b52) (w 0x13f428d872d0e5e 0x1ca40a28935180e 0x1bf436a81ad004a 0x2ade2838ae4926b)) (q (w 0x1ca2603c45b11f9 0x1a2415581ad1196 0x209c37e86e9180e 0x1dec39748cb9296) (w 0x161448a890f0ba6 0x16a437481ad0c1a 0x1cc23bdc0251196 0xaac49a877b0a2e))) (q (q (w 0x1bf43748c070d12 0x1f623bdc8fd089e 0x1cc4465c7f1083a 0x184c30b87290e6a) (w 0x23f437e877b0c32 0x23f62eb85c68ef7 0x178a49ac26505d5 0x24824a5c2bf08ea)) (q (w 0xe146e7866f0292 0x1a22490c4450ca2 0x252c222892116f6 0x187c0128729070a) (w 0x84c3288207041a 0x1cd410a87310c1e 0x252e28185289243 0xafc4908d1905d5)))) (q (q (q (w 0x1dec10682070c3e 0x2dee12985e29243 0x370a603c5171969 0x2dec1744d8d8baa) (w 0x301c1774d9f857e 0x367c161861f1b67 0x1f46e94dbd8ef6 0xbbc6e5827500d6)) (q (w 0x1cb26e5c2c30c3e 0x1cc46e5851b046a 0x4fc39a826b1b7a 0xb0c30f8bc30cde) (w 0x1a2449086d51b3e 0xbb4394877b058a 0x31e211ac9210ef6 0x2f0c603892f1286))) (q (q (w 0x277c24282c30c3e 0x8d440782ef05da 0x237211ac9210ef6 0x1a245e1866f059a) (w 0xafc16182c50c3e 0x1ca43088025088a 0x24843bd82ed0e6a 0x8d611a844f046a)) (q (w 0x81c30f82bf0b59 0x133c6b345ad841a 0x23762cb8d910e5a 0x13f4280890f0c19) (w 0x24862de87310b52 0x9dc49088dd1bcd 0x185415f82c30c3e 0x187a46ec5bd0e62)))))) (q (q (q (q (q (w 0xbb464489438586 0x8d43bd85ad101e 0x9dc26b85ce8b5b 0xafc16185db0c3e) (w 0x237263cc7f1083a 0x178246ec729004a 0xe142bf852909de 0x84c10386510c3e)) (q (w 0x16f4398861503ea 0x1ca446e82ed1a62 0x9c430f48dd9242 0x34c417682eb040e) (w 0x8d42d688dd18f2 0x8d636a86e90ef6 0xa2a2d6c50b0e5d 0x2d1a12dc1d704b6))) (q (q (w 0x6b412d477b835a 0x227c1a8830084b7 0x2f542a448dd8a8a 0x204c210835106a6) (w 0x19441d28487090a 0x7d40fd81f90e62 0x24860d6825c86a7 0xa2a5a3c9790e65)) (q (w 0x2f56119828b835a 0x18226cfc1a70e5d 0x2aac3964dbd9b22 0x373613882ea9b97) (w 0x1cbc67bc1ad19ed 0x201a6e9cd911b9f 0x7d409b82ef017e 0x6b40ee81d700b6)))) (q (q (q (w 0x2aac3984807834e 0x121c23188129bb7 0x33cc3444463890a 0x23fa6f3c0f101e6) (w 0x379c000863502aa 0x1a8c387828b034a 0x3f409941558466 0x23fe3ff872e8c6b)) (q (w 0x18646e14ded835a 0x946f0850f0b2e 0x1ba436a86fd0e52 0x376a6f7c2350d7e) (w 0x37c611a86bf0a0a 0x9437481ad0c12 0x1ba45a387290c32 0x75416e4b478daa))) (q (q (w 0x6b45a38609035a 0x9411a86bf0dd2 0x378439687290c32 0x1bf44138def0f3a) (w 0x13cc1804b478dd2 0x32e444f83c51be7 0x7ec398851314be 0x1cbc0d3825b03ea)) (q (w 0x15cc2ce822f0ace 0x1b540d68dc311fe 0x18643968df10e5a 0x8d435f80250e52) (w 0x15f44ab425b8dd2 0x15441e185549beb 0x1ba412d8dd28787 0x9411a86bf0daa))))) (q (q (q (q (w 0x2d1c6f087290c32 0x96e37e86e91bde 0x1afa2aac5ad0c11 0x945a3c2351b9e) (w 0x1bf437487290c32 0x373e3748de10f3a 0x15526e9c45b1b71 0x940d68dd31b22)) (q (w 0x1a2415287290c32 0x15cc39945558556 0x373c2aa85d31a2e 0x1bf412d82a50556) (w 0x8d435f86d50dd2 0x155615f894284b7 0x250e0128b470dd1 0x1ca439a86110f3a))) (q (q (w 0x345e6f086e8968f 0x1dec36a4dcf968e 0x16f439886150a0a 0x374e2678d3c8ef7) (w 0x2fca6f7c2c30aaa 0x12246f78c8f09de 0x15cc396886b1bdf 0x15cc6f74df78e5e)) (q (w 0x69c0d689849bdf 0x8d435f86e90e5e 0x1ca412d877b1bee 0x1ba411a86bf004a) (w 0x1ba40d68dbd1b9e 0x1afc28280250daa 0x16f43988615046a 0x3784394825b1b9e)))) (q (q (q (w 0x35d439a477b8dd2 0x165c3948025035a 0x2b411e49858a1e 0x21ac2b1816b1b7b) (w 0x18543044dcf89f6 0x6b44c285bd0e62 0x96c39480250dd2 0x1afc36a850f0b2e)) (q (w 0x37bc6e74985846a 0x323c6dc872f06a2 0x8d435f86e90ae6 0x96c2de877b054a) (w 0x26143968b470b3a 0x1cc430a89428ef7 0x1ca412d8b470b7a 0x96c3bd8d9084b7))) (q (q (w 0x96e3748de10daa 0x1dee28786131b85 0x121404a832f0fe1 0xe944c7805b090e) (w 0x7ec0fc87310ca2 0x1cbc0d382dd03ea 0x1dee3bd8613035a 0x75c0fd84e10e61)) (q (w 0x1ccc2f1857903af 0x143c0d682330512 0x1a2423282a502ea 0x12123bdc77b0556) (w 0x1dec3564943874a 0x2874398477b82ea 0x184c0d682dd03f6 0x1dec396823311c2))))))))) (q (q (q (q (q (q (q (q (w 0x1cd43ce86fd104e 0x1b5411a86bf04b6 0x6b416e49858dd2 0x6b44c288fe931f) (w 0x23fe37482350d7e 0x2fca0ebc1ad03ad 0x5c4310862502da 0x13bc2bc872f03ae)) (q (w 0x1ccc6f885e50bc6 0x1a8c39582330512 0x1e74413877b0e5a 0x1b5411a86bf0e6a) (w 0x119415382a9054a 0x1ba447f82ab0d12 0x35320b6c25b0dfa 0x11942f284ef129a))) (q (q (w 0x5b4397850b034e 0x23fc15282ab0d12 0x8d435f86e90dfa 0x37c4396416d84b6) (w 0x75e11a86bf0a1e 0x5d447083691b85 0x8cc39788070513 0xf3446e42a98daa)) (q (w 0x201c0ba8dca86d3 0xaa430787310e5e 0x1cd436a82330e66 0x8cc39981d70f3a) (w 0x8d435f86d50dd2 0x25b439642a982da 0x6b4144825c8c4b 0x1892144c54b0daa)))) (q (q (q (w 0xa2430787311556 0xa9449a86d5035a 0x1afc37481d71bda 0x5b43ce8735046a) (w 0x367c14841d78552 0x113c40a4289835a 0x1e7449086d48c4b 0x120c6f489e28ef7)) (q (w 0x151a403c44f090a 0x15bc0af48158726 0x22e46f381550002 0xa2c0d381a50342) (w 0x1a8c395870f1b86 0x1ccc3ce87350daa 0x346430f40018b5a 0xbac17682850322))) (q (q (w 0x5c44038001054a 0x1b543bd817502e6 0x2e3c09940018d7e 0x6b414681ad01e2) (w 0xa220aac79d0daa 0x86c30f8bc70c4a 0xa9417582ed0322 0x4307873102aa)) (q (w 0x19ba000c7350d7e 0x75c000826b100e 0x1ba439a816d0552 0x612d82350daa) (w 0x51c5a983a50ca1 0x15fc05d415585b6 0xd3c1a68bd30bd2 0x204c210841718e2))))) (q (q (q (q (w 0x1a2423284630906 0x120a0afc2a50556 0x108466d816d8fe2 0x5c40aa866e82e3) (w 0x6b44c786170e62 0x5560af86bf06a6 0x19bc0afc421138d 0x1ba437e815504ce)) (q (w 0x412d82350daa 0x9dc2aa89f082ab 0xefc11e41718ae6 0x133c248886b0ac6) (w 0x11846dc82bf0aaa 0x5c44258d671026 0x412d85730b36 0x31e4241417182aa))) (q (q (w 0x120a0b9c42119be 0x22e20d0c5e30b86 0x1ccc36a81730c4a 0x75e24984ba834b) (w 0x5bc0ba872d121e 0x1fc4194832112f2 0x69415282eb0342 0x1b546c88b530b52)) (q (w 0xa9445c41a18e66 0x9941758625034b 0x5c439981730342 0x1b54374800102aa) (w 0x378412d82350d7e 0x13dc59e40018dd2 0x33220aac5450a8e 0x5560aa8171873a)))) (q (q (q (w 0x17820b9c1ad15c9 0x32ba0d0c253049e 0xcb426d4235960a 0x326212dc84b1ace) (w 0xa260b5857f0492 0x151a146c62309e1 0x2cd2154c4c90746 0x6b455b42db888a)) (q (w 0xb4e1698b6886a7 0x120a231c3c50905 0x12ee242839b1026 0x12ec26dc3a10fe1) (w 0x17468144f196a6 0x37606e808e8aab 0x15be3cc889d0e89 0x1c92311c26905bd))) (q (q (w 0x1ab2312c74f0a12 0x7e44b446a3845e 0x1dee2858ade8e57 0xf8e17882f507c5) (w 0x17323ccc07b1945 0x32e244ec30109ae 0x7ca46ec1cd038a 0x144438e48e180f6)) (q (w 0x142427f872291ff 0x193c1bf86589243 0x143c38f493595ae 0x1b624b6c511129b) (w 0x25324bcc5990b2a 0x109a4a6c609142a 0x172c2e483cd065a 0x134c1118546930b)))))) (q (q (q (q (q (w 0x254c36e498f872e 0x1c844a9874c942b 0x25041368664956f 0x2504482866884db) (w 0x19b42848674920b 0x2b5e0058d509283 0x2b962bf82730b95 0x2bcc18084f30bc9)) (q (w 0xae415b8d76967b 0x26662878998968f 0x1e3259bc189166d 0x1744392478d84d2) (w 0x348c14d4b8f8e42 0x29160fd8a4497a7 0x34922aac1f90aa9 0x14143914c798572))) (q (q (w 0x9a43234ca38a22 0xb7c0fc8cc98cba 0x1743254cdf85c2 0xb443ee4d198df6) (w 0x186437e48919122 0xc142514d238e52 0x34961648d248947 0x17326a6cb051809)) (q (w 0x67c6814d51898e 0x3fe08180fe9a07 0x360a081c051024d 0x28026c1c007001a) (w 0xa940e84d9f849a 0x40e164810283a3 0x49605a82c70249 0x1e324a3c9470ea1)))) (q (q (q (w 0x5d4356478d8c26 0x373e06588929b97 0x37860a2814d0c81 0x186413483fd0b65) (w 0x37a63b181229bcf 0x25e439685970da9 0x1c006863c9bdb 0x133c5024def8016)) (q (w 0xb441704df184f6 0x287e07c8a1e85c3 0x2c003800d0c65 0x37e60a286869bef) (w 0x359a6fdc0f90d51 0x2dc444e4dfd89a6 0x37fe4318608913b 0x29d2700c5770b91))) (q (q (w 0x7342a14e0389e6 0x381e0de8ad69c0b 0x2c00685930c61 0x1b62704cba5000e) (w 0x1b7a705c5930b1e 0x353a6b7ce0b1ade 0x1d3a706cbdd0baa 0x383e6b186f50baa)) (q (w 0x384639985d10e5d 0x2f72709c2c31199 0x16f43a84e15843e 0x17543904e178e9a) (w 0xafc6954e198dce 0xafc7064e1b8586 0x17543a84e1d8586 0xafc6864e1f8dee))))) (q (q (q (q (w 0xafc64c4e218586 0x95c2b24e2382d6 0x1b342ea86da9c4b 0x1bcc0d3874c9c4f) (w 0x38ae15f8bc69c53 0x35ae63a8d6b1161 0x38b6366858d0ded 0x3262717c3890a89)) (q (w 0x38ce0b58e318af6 0xba271ac2b11b35 0x2b5c5c94e378436 0x19bc0a486509c73) (w 0x197c0a486409c77 0x4fc6f74d7b9af6 0xb0c6cd4e3d9a92 0x390610f8c889c7f))) (q (q (w 0x390e336813f0d0d 0x391633b813f0d21 0x48409383d50175 0xf5610c82e68177) (w 0x386c723ca0110d5 0x15cc6dc8b61057e 0x2ea426b84269c93 0x1bca5d4cd671096)) (q (w 0x384a725c74d0baa 0x17543a24e1382d6 0x25745cc4e4d8dde 0x41c22d8ccb053a) (w 0xf5616083d49733 0x1d22665c77d07ed 0x1d5a727c5870b12 0xe0432d458f8b1e)))) (q (q (q (w 0xc446654e518e4a 0x29cc6d687e89997 0xc44530877d144a 0xd1c21f44df89be) (w 0x393c2c7874a8efb 0x289618883f68b1f 0x34b26d6c2c31c6d 0x3262696c00b000e)) (q (w 0x74c28f46c38d86 0xfe4191842e9c6f 0x14643c1442f87ea 0xf244fb4e4f8622) (w 0x178c2f2858309f2 0x394e0e4822a89f3 0x395633385d50ce9 0x20ca51fca3f0e5d))) (q (q (w 0x11b4721483381f2 0x43c6c34e579c8a 0x86c70282ec9cb3 0x24c19580369c0b) (w 0x11403f4037811a 0x220e16088829cb7 0x397632e805d0e4d 0xd52556caad0cb5)) (q (w 0x4401a4355839e 0x2260e98088806b 0xfa2577c59d15dd 0x6b414843e9819a) (w 0x17fe2d285fe8523 0x1ee25d5c5171755 0x11bc1ae47b98b3e 0x326e1278c9a86bb))))))) (q (q (q (q (q (q (w 0x2382154c5130551 0x14544c748e18a3a 0x387615a8e1c931f 0x3962709c5bd1c25) (w 0x2946904e598b46 0x11ae288846a9a43 0x22da058c16b0161 0x9d469d48b78b16)) (q (w 0x361e2d18d869a77 0x379a3b6c2d10ed9 0x17543ff4de78b1a 0x29a622e8a688fff) (w 0x214a466c16b1199 0x1634496485380e6 0x352e11d8d4a925b 0x291267bc5d519ed))) (q (q (w 0xb443954a458a22 0x266616b89988e57 0x128a72fc5110aa9 0xb5c3c644a38a1a) (w 0xa3624c828c8f1b 0x16c224cc5a51169 0x14440ec48b58c22 0x76e0d681da9cc3)) (q (w 0x25a216ec2d105b9 0x142c4764e63859e 0x39962c485b291db 0x35aa5ccc2bb1731) (w 0x14745d046078c0e 0x35ae0d68d709743 0x29a23ffc1ad0ffd 0x144c5294a698af2)))) (q (q (q (w 0x291630b8a4494a7 0x128a395c6130e55 0x6b467d44a38b2a 0x76e6ad81da99f7) (w 0x5526b8c6131cc5 0x16946654155843a 0x137e2d284de9997 0x32c2731c38106b9)) (q (w 0xbfc54c4cb185fa 0x2a6646283c1078e 0x2b5a733c1bd1545 0x280471c4e698386) (w 0x39ae0de81b49c73 0x19e4736c5d30ccd 0x39c602e835c9cdf 0x10aa739cdab0fbd))) (q (q (w 0x24bc1d4848714d6 0x335666a86e894d7 0x43c09a80450875 0xac41578b6a8877) (w 0x39de6b484849ceb 0x39e6241841909c1 0x1a9e24386a7141d 0x283e39784010ce9)) (q (w 0x1baa73dc44f0fe5 0x1c8a374c6e907fa 0x1d863b087470a1a 0x39f63a785070e91) (w 0x2c1e2438b0701dd 0x2ff2411c2c11045 0x63c26f4e7f8222 0x146453084c51996))))) (q (q (q (q (w 0x332e1dc843889bf 0xe6c65387d11375 0x3a06284871e9377 0x3a0e5ee85d316d5) (w 0x3a1637585d30e7d 0x1bda743c5d30de5 0x175450746e98dd2 0xbba507ccd51c3e)) (q (w 0x175439d4e89841a 0xda746c6eb1d17 0x192a01bc1ef0382 0x43c21f41c18292) (w 0x5344e64e8f8676 0x52c33349cd9886 0x4145c14e918dc6 0x3a4e08481329707))) (q (q (w 0x2e3a74ac2bb1b41 0x3ec31e4e97934e 0x44c3194e998212 0x17543824e9b822a) (w 0x18242d5852a9d3b 0x70433445ab83f6 0x3a7e2ea86568383 0xdea74ece9d0dc5)) (q (w 0xec42b34ea18a3a 0x11ec29182e29d47 0x1f842ea86a88a47 0x1c142e887089d4b) (w 0x148e29186089d4f 0x392754c45b0879 0x3452484c0e91212 0x92c0944d15821e)))) (q (q (q (w 0x424086867c8253 0x3aae6d5867c8497 0x3ab638185070e09 0x1aa25c4c04b1711) (w 0x192a757c6290a0e 0xc02235c6fb08d6 0xbfc1c4836b86d6 0x3ace0ad869c9d63)) (q (w 0x2eca6f2c5dd1bc9 0x314c37d4bb3849a 0x3a06740874498a7 0x3ad633a85d10cf1) (w 0x3ade3a485d10e89 0x1c821b9c95706e5 0x3a0475cc5070a1a 0x3aee24a85de9d03))) (q (q (w 0x1c0c3718d610e11 0x93c1654ebd8e0a 0x2a4055856a9d7f 0x5340a5863e9d83) (w 0x4340a28e989d87 0x51431e4c4b9896 0x1a140a1864a9d33 0xe342404de19bc2)) (q (w 0x3b1e3f380249d8b 0x2eda764c3371025 0x309a765c07b0a3a 0x3a8a766c51d00fa) (w 0xec449c4ea38af2 0x243249cc38707ca 0x13e2486c009022a 0x263427d816b039a)))))) (q (q (q (q (q (w 0x9422789f7075e 0x28ee0858a3a89f3 0x3b3e17f83470825 0x1034202840b06d5) (w 0x2a1a768c5150726 0x284c21f4a87821e 0x5742624ed38676 0x2cee1888b3b17f6)) (q (w 0x10fa76ac3bb1349 0x278a72dc51b1cb6 0x3b5e20687d1069a 0x13e255fcabf13ed) (w 0xe7c012898d149e 0x293e2d38abc89f3 0x2b5a76cc33b1219 0xa941454edb8436))) (q (q (w 0x3b7e02e8d5c9dbb 0x2b52770c1410c7d 0x3dc54f4ad581a6 0x3b9621981329dc7) (w 0x3b9e01287f10909 0x190609e81470c81 0x572770cee10cbd 0xca774c491115e)) (q (w 0x3bae2a383330326 0x92776c93b13e1 0x3a773cee713c2 0x1ef43fc4eef828e) (w 0x27cc47b85648f7b 0x2f42778c59b0b96 0x3bce49b81b702ce 0x2ec277ac16f1af9)))) (q (q (q (w 0x166c5a84ef78362 0x3bee08786309df3 0xee41d78ed709f1 0x3b9c012844f157e) (w 0xe1c3e88ec689f3 0x13e627c8ee7004a 0x13e42068d450905 0x69c14744f9804a)) (q (w 0x17943738811054a 0x275c1a6846f1832 0x42c08783010002 0xf1421580f10222) (w 0x2afc4ef84830f6e 0x3b9c01285f90d4a 0x159a237cd4509f2 0x7c4af44f998f6))) (q (q (w 0xf941e784828bf3 0x11bc1c3839315a6 0x11be77380251a8a 0x9423787e51339) (w 0xd3440b46a59dce 0x10dc4098a230fcb 0x3b9c55f87b70906 0x96012844f08de)) (q (w 0x921c6c38d15cd 0x4344e440258d4a 0x1a9603c813888df 0x1904770481181a6) (w 0x199c09e8682933b 0x288e2c686da93af 0x1822554c0251551 0x24143674609804a))))) (q (q (q (q (w 0x2484281874c957f 0x35166b886f698f7 0xfda763c1a71cc1 0x37fa1fbc01d0032) (w 0x5343274dff804a 0x195a770c71d0df6 0xaf46e64ee7829a 0x1c140a586749dfb)) (q (w 0x3c0601284769dff 0x303a511ca230ea1 0x3b9c39d4f0381a6 0x313e0128c4e9dcf) (w 0x3b0c33881470ca5 0x1bec28487049d87 0x370e0128dc29e0b 0x1c0a506c34b1419))) (q (q (w 0x1c82783c6fb0a1a 0x121a490c92118f6 0x7f44cc4f098742 0x3c3603086a89e17) (w 0x1c7e38f85970da5 0x3c3e3a285970db5 0x158a788c0a50f55 0x1b72254c5c70952)) (q (w 0x3222789c7470b2e 0x191a4d9c2771366 0x8346444f158b2e 0x3a2613a8e889e2f) (w 0x202e439880b0e0d 0x15aa439ceff0e75 0x168c1fa8c13014a 0x1c74284873a9dff)))) (q (q (q (w 0x3c6e10b82a89e33 0x1c1a6dfc2ab1b7d 0x1bfa78ec6150c32 0x1b5a0e0cec30382) (w 0x183c3914f1f8b2e 0x183c3a64f218e4e 0x18443934f238ea2 0x18446864f258e3a)) (q (w 0x184439d4f279aee 0xa1c45881a7128e 0x183c3a34f29804a 0x9a46854f2b8e96) (w 0x37e66fc86fa9a17 0x11b438381450d21 0x11de01284771bf2 0x18fa6fccdd30921))) (q (q (w 0x4f40a0866108de 0x4344e486408c7f 0x18fe31f865f0c7a 0x34c09b80651339) (w 0x2dfa31fc8cf0c7e 0x28e42a4464185a2 0x5d43234b7f89ba 0x6ac5004f2d8caa)) (q (w 0x3cbe14f829d0472 0x1a72033c17f00cd 0x65c0464f318f4a 0x3cd610881789e67) (w 0x1ce279bc0fb0f8d 0x9b416e4f1f9e3e 0xc5c0bf84be85bb 0x146c6674f398a36)))))))) (q (q (q (q (q (q (q (w 0x11e60128478999f 0x1b724a6c0251299 0x35d279dc74702ea 0x88476d4d75804a) (w 0x391e6958e469db7 0x3cf62c685930ead 0x3cf436f85870dc1 0x1c9c28487509e7f)) (q (w 0xf7601283dc9e83 0x1a7a23dc02508f5 0x94239469f804a 0xf8601283e088e7) (w 0xd6a1efc02507bd 0x941ac435b804a 0xd7e012835e86b3 0x29fa494c0251251))) (q (q (w 0x940b94a7f804a 0xc3e012830e82e7 0x341a565c0251595 0x9456f4d07804a) (w 0x36360128d8c95bf 0x22c24eac02513a9 0x9467b48b1804a 0xd4e012835299ef)) (q (w 0xf8a3bdc0250ef5 0x944fe43e3804a 0x1de6012877893fb 0x16aa291c0250a45) (w 0x9446845ab804a 0x18542de8752804b 0x220c77e8b6a91a3 0x17b41ef4f439ada)))) (q (q (q (w 0x3d1e06083de9e8b 0x14541c98ec916d1 0xeb41ee4b69881a 0x3d2606083e09d93) (w 0x2bd27a5c3ad07bd 0x1f062cd85730f82 0x3d3600e80110665 0x39da6eac59b1ba9)) (q (w 0x6c0c14f4f881a 0x30d27a9c1ef1ea3 0x7ba7aac27704e2 0x7625eccc4517b2) (w 0x20327abc5f30bde 0x20362f785ed0bd6 0x2cfc2498bfb0989 0x161419d8311066e))) (q (q (w 0x3d666b78d911e7a 0x196a7adc3f71675 0x19e41c587530d3e 0x105459f873f06e6) (w 0x3cf41fd840d080e 0x3d643f483110a32 0x6121c5cd911ade 0xfdc7ad8b650926)) (q (w 0xc447ac896b0716 0x35bc6c885850a32 0x2ac59986308717 0x3345788a770266) (w 0x364420a8d6f0b0a 0x30941874a779e7a 0x3d66129827c96cb 0x4dc06980d10c61))))) (q (q (q (q (w 0x34477d4f5d935a 0x3bee09b813501a6 0x18c40878e5b0c19 0x396e77d88e7088a) (w 0xfec20689290e7d 0x16140408e5b07ee 0x3bec79e838b1ade 0x19431840819b22)) (q (w 0x20432d8e5b8d8e 0x2066c888e71df6 0x2041c58b350e49 0xe2e20689c68103) (w 0x3cf46c880810e7e 0x3bee22884828103 0x4f439f8693081a 0xe2c6c84f5f8296))) (q (q (w 0x2a747044f619e7a 0x196c3498efd1c82 0x3d8439f8149027e 0x3cf40408f5f0e12) (w 0x2066c88a770cf2 0x1d4c2c28a1d1add 0xe6470140818102 0x380e228869294ef)) (q (w 0x12fa704c1470ed9 0x18c1bc44bf8926 0x3cf61a383009c83 0x17342e584d116e5) (w 0x3d7e1be847896e7 0x2f82501c5131405 0x15f452f4be189ea 0x29d40e48a029ec3)))) (q (q (q (w 0x17b42d5847a9ec7 0x16ae2fa85fd0c02 0x18c2040c0810dbd 0x33fc7b2c13301ee) (w 0x14143044f67943e 0x5347b3865a9ed3 0x52c33c81450d26 0x3dae04086089ecf)) (q (w 0x128a7b6c5110c11 0x36ac31844a38982 0x196c7b380c70196 0x5140a686790d26) (w 0x9e45144f678296 0x3dbe0408d750eae 0x181c7b78db11c1d 0x1b2439286790a22))) (q (q (w 0x196c03880730292 0x3d9c3848dab135a 0x32c06386309edf 0x196c72d891c9ee3) (w 0x3dbc7b886790292 0x48404182ec9ee7 0x2740518135058a 0x19e40a4865b1ee6)) (q (w 0x3d9c3848f6f1ee2 0x3dbe30a8f689ecf 0x19e432d86c71ee1 0x3d9c349813f0286) (w 0x3dce10f8b6a9ecf 0x3dd613a826f16d5 0x396a7bbcf670265 0x1a4c0a1865b0216)))))) (q (q (q (q (q (w 0x3d9c7bb813701fa 0x4cc07b8e5a9ecf 0x3dcc1774f77826e 0x48254eca9d179a) (w 0x27457c808305ca 0x20e54e812d1cb6 0x247204ec60f0c11 0x1cfa041cf770106)) (q (w 0x335a34bcf670d2e 0x35402a8cad057a 0xf943c7813707a2 0x1d8c28e807d070e) (w 0x3c5c5b540559046 0x29aa3c7c8231dfa 0x18c202ac32700aa 0x1c403b834f1dc6))) (q (q (w 0x1547ae87d1080a 0x20c7b3873f0f1e 0x15634b87630a42 0x10141a780fd153d) (w 0x1d8c7b3873f0fa2 0x3f45f1478f8d2e 0x10ac54ec3d11536 0x1d8c7b3873f125e)) (q (w 0x1e3c0418697064e 0x1bd46ae874e8f1f 0xd3c5568a9f01f6 0x1cfc40984170d66) (w 0x7f434b87631ece 0x20c32d80550d92 0x24bc54e40558f1e 0x1d4c7a18a8509c2)))) (q (q (q (w 0x20c7b3873f00aa 0x1567b3873f08a2 0x120c7b384510e7d 0x1567b3873f00aa) (w 0x20e0d68c750de9 0x20c53f46979ed6 0x2604359c7330dbe 0x3d9c39f8487090a)) (q (w 0x120c20286b28f1f 0x1cfc3c78ca708ba 0x1a4c09d865b1ece 0x1ace281867900aa) (w 0xbbc02b8e5b1e65 0x3a0c10f86c71476 0xf3c2f182bf056a 0x329c1cd845d0906))) (q (q (w 0x196c71f8f670e7e 0x15433c86930276 0x3d9c39f86b31006 0x13c43ab439b8e4a) (w 0x1ace7b3873f0c1e 0x1acc1cd844f1781 0x4ec32d8f670e7e 0xe6e33c80550d26)) (q (w 0xbbc0cc85dd0a91 0x2dac0e586a68d67 0x250c57e880f0d66 0xe6c3a98225074a) (w 0x154349813b0cb6 0x1567b3873f0cf2 0xe6e07480cb160d 0x1822353c09d0ead))))) (q (q (q (q (w 0x46c073478f8a06 0x201c39f4a9d8906 0x9e4556c0551ece 0x1822583c9db00aa) (w 0x22c1cd4bcd89fe 0x121c69d8889023e 0x31c55684210906 0x2c1c7ba82eb05de)) (q (w 0x22e7b3873f00aa 0x121c69d80351111 0x4404340358906 0x21e5b5825501ca) (w 0x5a40c9811901c9 0xd420f8419010e 0xbac04581370266 0x1cfc5838f7505de))) (q (q (w 0x380a01ac0551ece 0x1c247b3873f0282 0x1b1c02ac65b006a 0x3dc44378630810f) (w 0x15602a8cff010e 0x1cfa043c00915c5 0x22e02a8f67194a 0x504349834f15d5)) (q (w 0x120c503808b0cb6 0x1c247b3873f00aa 0x3d9c39f8485006a 0x50434980fd00aa) (w 0xd4384808b0cb6 0x22e232894280ab 0x15433c813d1c05 0x3d9c39f80350e12)))) (q (q (q (w 0xf1407e8ea88233 0x371408c8485194e 0x51c09e865b0d26 0xd438480550cf2) (w 0x27f201acf670e7e 0x6b47b5405585a2 0xfcc2d2831a8233 0x120439f411f95e2)) (q (w 0x11ea18dc37d06fe 0x1521cdc37f0c2e 0x23443ab40558a0a 0x44c5dc44658c22) (w 0x21be2458c328cb7 0x23460d68c750dc5 0x24324fec51b164d 0xdf46834a07808a))) (q (q (w 0x2b8e0e28de4955b 0x72e0e281cb012d 0x2bae2f685eb0a9d 0xcca583c8ef0781) (w 0xcce0c1801517a2 0x2e005800719a5 0xddc048803f06a9 0x30fc30c8d76807f)) (q (w 0x13d42e38d8f0123 0x1bfa1aac9e909a2 0x30ce78e873d0c2e 0x2d5e61983e516ad) (w 0x1b3a669c7e71865 0x335e38187091746 0x1ce439f8ba30dad 0x34ec30c8cd69a77))))))) (q (q (q (q (q (q (w 0x334a69dc30f19af 0x2af46194cd3957a 0x242701ccd3081a 0x3b8e65d85e10572) (w 0x29340f18a79097d 0xc4472784f30a8a 0x14541b587f10602 0x202c1c984050816)) (q (w 0x78e6698e0310f2 0x21e44058ed10f7d 0x78e0f185a50b3e 0xdae43c87bf1015) (w 0x6dc00180751321 0x134c77144bf8366 0x2a8c0018990949b 0x18643814991836a))) (q (q (w 0x166c2e34cd38e72 0x1cec30c87049c07 0x3c7662a8b509da3 0x9942cd8cd70fb6) (w 0x31647a98c449e67 0x3d0e2f98f33061e 0x3d4e269819119a1 0x3d765f0824f0121)) (q (w 0x3af424586190e7d 0x334c2f785eb09d2 0x13a63ed8ed1034e 0x3af636b86190d9d) (w 0x8447b3c4e9061d 0x26c45f080909ed7 0x185c61f4f738bca 0x93c048818d1bee)))) (q (q (q (w 0x178c4f985cb16c2 0x23f27bac57d08a6 0x23f64c389e909a2 0x13441aa8f530b99) (w 0x1f0420983370602 0x3dd43df895711fa 0xe321aacf7516ae 0x30cc22784811ba2)) (q (w 0x78c1aa859d0c16 0x32d469d438d86d6 0x2d5e13285f30fb6 0x44c21b80b907ad) (w 0x1a741db8b288173 0xd940f880b917ee 0x2d5c5cc8ed91646 0x93c048827b0316))) (q (q (w 0x182c29c853d0b9e 0x78c1aa859d0b36 0xbf45748b610bc6 0x1efc1b5857d05fe) (w 0x3d4c2e740b9871a 0x2f647b34b9989a6 0x173c5a7853b097e 0x2e45cc8f5d0122)) (q (w 0x2ba42f18b6109de 0x17cc17e82ff0afa 0xd542cd859d0c16 0xe343df836b03c6) (w 0x363c13985ce8173 0x2447a988aa9a77 0x2c1a455ccd11a76 0x29c4558eeb06da))))) (q (q (q (q (w 0x10f41e080a1000a 0x13d426889570c16 0x104c19b830113d2 0x2e40f183550b36) (w 0x22ae1c6836b0f7e 0x34ee39f86190e11 0x2426e8cf4d0615 0x42c6e8816502c2)) (q (w 0x27a426884f51156 0x255c19b833b0602 0xd542cd80b90826 0x78c1c687bf06d6) (w 0x2e2403a804c8173 0x89a026c33b1426 0x175c5cc8cd11356 0xdac26889e909ea))) (q (q (w 0xe3405c8987071e 0xdb44718bb69157 0x3bac02688ab086a 0x244199822704e6) (w 0x374402c8b990b9e 0x134427a85d719a2 0x115c22d89e9071e 0xe343df80b9130e)) (q (w 0xdac1aa860b0b3a 0x1074619404d83c6 0xc9c24240599016 0x30fa05cc04d089e) (w 0x334a1aacd0d0c26 0x34ec5a0836b95b2 0x17ac6dc838d8926 0xcb42a084ef0bde)))) (q (q (q (w 0x3b4419a80590a2a 0x13405c8879064e 0x17bc2f5838c8f7f 0x21e4768833509de) (w 0x145419385410172 0xe36026832d00b2 0x166c2b38f5311ed 0x10c42eb838d1ace)) (q (w 0x145419685410f7e 0x21e42118059064e 0x3d721c6c04d0172 0x1efe43c85151ea6) (w 0x359c502836b1a75 0x3b441c685d90f7e 0x17ac19a80b910f2 0xcb42a084ef0bde))) (q (q (w 0x13419380590a2a 0xc8c02c851506e6 0x89a05cc04d05fa 0x28ec03c807d02c2) (w 0x145419d837919a2 0xc0431c84f5130e 0x89e02683370172 0x12fc2758acf061d)) (q (w 0x17cc51d89510fb6 0x89c29e8ed1066a 0x13d4277851503c6 0x1e4420b8bf70c72) (w 0xc041e78987078a 0x89e02680b9066e 0x89c1b5c5bb0c19 0x21e2113c04d0a2a)))))) (q (q (q (q (q (w 0x2e44c382270f36 0xe362428878844f 0x6dc27581f3061d 0x3b442f989510fb6) (w 0x1efc6dd831d0046 0xd841b6838d082e 0x178c27784f5044e 0xc041e78639078a)) (q (w 0x1340f18515130e 0xcec19b83350172 0x202c4098c328047 0x8e02683370046) (w 0x13440589951865 0xf1458f83c0844f 0x78c4c389891776 0x89c01180b9009a))) (q (q (w 0x5840b28354809b 0x190c7698bbb02c6 0x13443c8393089e 0x8e01182270a2a) (w 0x2baa026c59b0ac5 0x2cfc16940b98916 0x13cc27785ef0bd6 0x12444358d3b0916)) (q (w 0x36ec6698ed11766 0x2446c785e30f7e 0x263c28a8f7309ea 0x121443c80231866) (w 0xfc00b837883c7 0x2b141db816500d2 0x167c1808a4307ae 0x173c2e584d10a76)))) (q (q (q (w 0xb1c12a8dbb03c6 0x2446c785e30f7e 0x263c7b984f509e6 0x121443c8c330a2a) (w 0xe54619403f8046 0x3cca0f1c023072e 0x85c2e7830f1322 0x167466885dd0bae)) (q (w 0x23f426889e902aa 0x8c2f9898708a6 0x30cc28a887903c6 0x14545ca81e3007e) (w 0x1f6a113c8791866 0x2a8c0b28d5d0532 0x390421a805b00d2 0x3b4419183730f06))) (q (q (w 0x7d427985dd0602 0x263c1e681550122 0xda410b830f10f2 0x78c01f8515044e) (w 0x8e2f98c330046 0x89c011836b0a81 0x78c43c8c330a2a 0x8e0f1803f089e)) (q (w 0x8c37d86190e39 0x1cdc30c8700807f 0x261c1b18b0880d3 0x30cc2f98f6a83c7) (w 0xa1c2744227850e 0x2fc63681368533 0x89c04882c787c2 0xfc66983050bda))))) (q (q (q (q (w 0x348c14c830f0046 0x17cc1fd88790822 0x227c4d784ef09ea 0x21e40118b5b03c6) (w 0x16fc52642279866 0xb4e61988790a82 0x2fc61c8aa310a1 0x17b416385ed07c2)) (q (w 0x348c18283fb0046 0x12c48642c7807e 0x8441aac1b5063b 0x1774163809116a2) (w 0x13d4011859b158e 0x21e461984f3167e 0x175c56342c785fa 0xb1c30643618ae6))) (q (q (w 0x1f6c16981e3113e 0x21e40118cd3044e 0x2e7c52d41e39866 0x131c53a84f3167e) (w 0x21e401181e30b3a 0x2b43d541e39866 0x335c43c886b009a 0x182c43c85c904ca)) (q (w 0x145c1878c8b0a26 0x89e3ed85f31866 0x177478e831d18c1 0x8c43c8361158e) (w 0xb1c764804c858f 0x17b41b085c9044e 0x182c43c83fb0046 0x334c69183051916)))) (w 0xb1e01f8c330a26 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,8781460923237484789902),(6,98967590600851),(7,657604719695413264),(17,13893107841),(18,7453178230496528367648),(20,14832722062),(23,954875282531164297),(26,16241279009),(27,4827649293459813953034050209955974),(28,14352192925980401221638),(31,123158188269646),(38,1121530463943147730),(42,549504033309073455),(44,1080983221070987393),(51,8781690607368437637255),(52,123158188269669),(55,62871780364736984255660168),(64,16241320050),(65,16241279039),(67,1071953480082743435),(68,1080969473349263407),(69,132506251927697),(72,8265006135117924860033),(78,4501550554418812665918),(88,869294244422115472),(92,4759782451802939383890),(93,56826155056903920744022156),(110,65591900248762061748813964),(127,7896048723000072126550),(129,990887036314665105),(140,8928800659505587011643),(141,121508115734677),(143,534855084482648927517243785350),(146,990891434361176217),(148,66497856869826268782346380),(169,37178785752499914044407826),(170,9187564047073665196177),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,16711950489),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,15101264072),(184,132505379938449),(185,576523981604839483),(188,8781442908838773768327),(192,95668787273862),(193,126455112851590),(194,8523413693780991524998),(198,1085491220020134095),(208,15839207605),(210,851243555451494426),(212,2170465435547780508135207559380998),(214,516155),(217,102266259734699),(218,95669055742090),(219,102266125508746),(220,113809252540462),(224,1008911879848984609),(229,936852637952909448),(232,8707655931444491026493),(235,9076888082933775646886),(237,1035860353109843982),(241,8781659104713249390721),(243,12483674175),(245,609131486839636622279615561863),(275,73753293585117884561440897),(282,1085498367919227056),(286,102266662445202),(287,133053390684339),(288,133052988022930),(289,14094540954),(293,1116995522328051832),(301,9187573055373639614641),(310,136349642924089),(320,136352328261784),(322,136351858401432),(324,136905305268403),(325,549472143847866410),(326,33853944681719847509622818),(327,549472143847800858),(328,549471593488007194),(332,599232500513758001304804220975),(340,1085494517279621265),(355,39715493879622313230057393083534278785),(358,1117015867252736089),(362,8781717634463827353766),(365,995357646566055968),(366,74959009202801906993725487),(368,4722659249833994739744),(380,14942313105852063088706),(389,1085481323139809415),(391,11677450286),(393,1108003719726096519),(394,14563532854),(397,73148129626917696531210319),(402,133606300901577),(409,611612505590990670080905642151),(420,111611974123661),(425,576523981403512891),(426,8929188004811695816875),(428,495439944778072134),(429,495439944778072078),(430,463918595744325646),(431,495439394686681102),(432,75264672243077557465497804),(441,8892402616801443791046),(442,4169256924873861890073),(453,16711950551),(461,4169401058206027358240),(463,132506252378321),(469,133604085809291),(481,921064265893571236389594759218),(490,869295894763380881),(493,13892788359),(494,531473140380483654),(495,531473140380483606),(496,531473140380385302),(497,64877025058838),(498,123709286916303),(500,118207634554904),(503,1695883),(507,1108004270018519175),(521,1089992070465749194),(532,6973445756352802979872),(534,74357719601440902301999273),(535,614092616688564651548300476566),(541,14765670539),(559,1013428677441200273),(561,123709823819987),(562,1089977221353717857),(565,510089329938044392780948045871),(566,4501537040870077489214),(567,12550545547),(569,576514084792107088),(570,134703127953589),(571,326705303759601306392072420910147715137598),(572,576514084792041504),(573,576514084523606048),(574,4169401060405654323217),(582,13282155690358707970088),(583,136355885244595),(584,1884387),(585,1982691),(586,15906513073),(587,932347939015483531),(588,1040449725516693654),(589,6161892629037869097010),(591,35667370430758769427931215),(592,35667554925223303713710118),(593,8596646656944328073263),(596,616568497505131286281810755783),(598,15637995687),(600,134704738697416),(605,136904298954897),(607,71939572733228474483179691),(610,1040455773166624934),(621,123709890896017),(622,74962293209714411527602344),(623,9150666051479267893455),(624,132506252443860),(627,945852139351228554),(629,486447588594638895),(632,16711950481),(636,9150684072474041794738),(657,21270122678718304475071195484671901728),(658,13892796561),(661,4722875446807511826479),(665,74357535124984718876623054),(678,123709823754385),(681,9039454100151123722290),(682,4058639516323945988113),(695,16108011631),(696,136904835883177),(711,136355684073591),(725,299617459219596615550576746528),(726,117655193960495),(734,16712081601),(760,1090000864813670546),(764,13892903047),(767,1040449725315334286),(769,1071970524324905102),(771,1425471),(772,576527830432464958),(781,14351864145614343323654),(782,71939572733228475556675718),(783,963869287847886934),(784,14315123789751604543522),(785,38690090632502035968614432),(786,133054732320879),(787,869297544836251801),(788,1035908187906162790),(789,14765154446),(790,8265010638717283205166),(791,38688024583653881836445721),(792,1089951383434608754),(793,1080944184179867760),(794,1286294),(796,15839469781),(798,702641815480746012),(799,7932942210597533524001),(800,4722875425365692899360),(802,990910129817370828),(813,927844337710162058),(816,684627416971264024),(830,1116972981198831736),(831,6420169582762187407393),(843,1089941486756053102),(844,12617752716),(846,842270998531358858),(847,508960090112598033),(848,9187577558422571786409),(849,806210858115325990),(850,113809789468807),(851,614091403999172342835942637630),(852,80273610948714),(854,544971292731129894),(855,508960089509019662),(856,436896997308817433),(857,72845935029516825448022185),(865,134156526256305),(866,1163403),(867,1187979),(884,9150593984536695742522),(911,126457662595150),(917,4464404830053214715921),(940,1085498367650930891),(941,8264925050529462878257),(942,13825335343),(943,508960089509019718),(944,131956832059503),(945,14832836817),(946,1071970524325290126),(947,544997684231815238),(948,9076870067984033980582),(949,131956831797359),(950,4722659247634904252433),(951,35667370426252419142180911),(952,9150621011627119288416),(953,119311441690777),(954,12886327359),(955,38690090871222504912330807),(956,4722915986902954598462),(957,4722884455656503885871),(958,130306893521050),(959,74357719529374510963351687),(960,119311240405195),(961,8781627576767011668110),(962,116562259992721),(963,113809990819886),(964,33249260347934903160397866),(965,8966090515553747280019),(966,4464621008333423632416),(967,4722915986902954401854),(969,1108003719524958361),(970,12482781247),(971,136354878636151),(972,8781690624410935222407),(973,132506252443855),(974,16644751479),(975,16644882551),(976,120959836217483),(977,33249407921889691860066318),(978,1094477525801844870),(979,1108003719860527254),(980,1108019114164330709),(981,102266997989522),(982,134153036472491),(983,16375980203),(984,121508920557632),(985,990898031430942860),(986,6530642832140206948390),(987,15101296794),(988,1121523864993988761),(989,1121531563454644402),(990,8966158070098450612428),(992,9187573055922724602068),(993,15973802199),(994,14429659278),(995,14429667481),(996,13892821137),(997,13892968602),(998,963850593868234838),(999,78620316319790),(1000,123709622509772),(1001,657604169670508590),(1002,4722659249834732945440),(1003,132504104665257),(1004,132506252411081),(1005,1008911882130563130),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,837755852756664378),(1010,1121529912643690701),(1011,15101264079),(1012,1040449725382910154),(1013,36876591452328371157786706),(1014,15101190297),(1015,123709890855112),(1016,15101305032),(1017,14765531309),(1018,9076766473647597731975),(1019,13893214362),(1020,133605160050886),(1021,1843354),(1022,16040878279),(1023,481918149437308975),(1024,134155184119995),(1025,1843408),(1026,1080959577744744497),(1027,136355684032665),(1028,113813011087535),(1029,136355549544577),(1030,46548403833107027887276074),(1031,12953493680),(1032,118211392782471),(1033,136904298930380),(1034,8892402627797768069296),(1035,136905507045596),(1036,14429921343),(1037,134155184251085),(1038,15101264077),(1039,136353267245134),(1040,80273610948662),(1041,106114617548957),(1042,12953444525),(1043,1117010368217661497),(1044,14832795848),(1045,1117015867252219958),(1046,9187586568370538348697),(1047,1117015865775882297),(1048,113811198787734),(1049,13892821131),(1050,13893066891),(1051,123705326420022),(1052,134156593365165),(1053,12416393279),(1054,1071970522580246698),(1055,103366643761291),(1056,123709622001783),(1057,11745312907),(1058,102814606057614),(1059,10537345171),(1060,12550611091),(1061,136905506881720),(1062,869297544769192109),(1063,106115422896282),(1064,12550586510),(1065,135803578810507),(1066,864771402401169472),(1067,4243233079294842822703),(1068,9039481123398356893752),(1069,96217603424395),(1070,1035951066040360999),(1071,105562713473087),(1072,123158187999295),(1073,136352327721024),(1074,136354475204704),(1075,16510476463),(1076,1085473625686343855),(1077,136905506963634),(1078,684625766025912344),(1079,61357486868970853215559722),(1080,136905507012824),(1081,1008911879848673313),(1082,9187528005075795230806),(1083,136355549806721),(1084,136354475802753),(1085,9076883578782177681577),(1086,136354475286582),(1087,4353895520541424107599),(1088,123708951339183),(1089,132504104575133),(1090,16174817453),(1091,116009685147786),(1092,8154433764214355206280),(1093,120960373612683),(1094,8929061886975671803965),(1095,927847088032440384),(1096,7084333430913241235519),(1097,927821796849270862),(1098,1117019166458519654),(1099,1071959527463968907),(1100,9113727496545490886798),(1101,74962293218737005958398120),(1102,616568497357498778649835798697),(1103,1085498366644265136),(1104,16107552879),(1105,86321931640974),(1106,123152752181295),(1107,123156980162656),(1108,66497856631103600076849208),(1110,1112510067193118872),(1111,127007553347719),(1112,12483674158),(1113,9076870067985174356103),(1114,4464643554371925901368),(1115,4722911482202070384665),(1116,517946946456313882),(1117,12617998514),(1118,71939794175231497467723872),(1119,1532054),(1120,14429937817),(1121,136352328261805),(1122,115462546604170),(1123,8781487945385206186150),(1124,11476877451),(1125,136905372737757),(1126,1117025764669620397),(1127,14429937811),(1128,12885426239),(1129,1466515),(1130,36876591452328370553446455),(1131,977398780709625990),(1132,6604483882421530288226),(1133,6530642832140206948366),(1134,1121528813870096557),(1135,1112507319017750670),(1136,932341341542989959),(1137,102816753819802),(1138,1532046),(1139,1761427),(1140,35667554709024130031992854),(1141,4169459592354651783182),(1142,3947882487389488463886),(1143,14161174670),(1144,62871522186868501603516555),(1145,106115355795602),(1146,1654941),(1148,118210050777259),(1149,12550815914),(1151,1008919573678522415),(1152,1085497268072218825),(1153,16040878255),(1154,1116998270905163831),(1155,828755250638954631),(1156,55616786497414924738887814),(1157,10335936647),(1158,1089988771125354635),(1159,135797739929686),(1160,6604465837232668205094),(1161,1116998267818156087),(1162,136905774481494),(1163,135797740027990),(1164,135797337145398),(1165,117657945956491),(1166,1286286),(1167,7785057472245811241030),(1168,16107815023),(1169,1013429227600077003),(1170,963854992854335627),(1171,8781587041617827709063),(1172,508960090112655377),(1173,123155705282656),(1174,4464503913093844484121),(1175,1117016417008984216),(1176,102266461053066),(1177,11208343687),(1178,1080977169931051089),(1179,9113529338161618075786),(1180,74357904037347644772311190),(1181,6973445756352803045408),(1182,6530723898583773806624),(1183,9187550532427432263849),(1184,113259899117592),(1185,132506252443793),(1186,116012101058702),(1187,1116994973847191595),(1188,1949815),(1189,4722875449006535335984),(1190,69520835262927376312942639),(1191,1089992620221554834),(1192,14765670587),(1193,508960090113040416),(1194,4722911482202070376473),(1195,132505379938511),(1196,8264830478787793731680),(1197,33249260347934903093248014),(1198,14295728282),(1199,13892763783),(1200,8929093429219252453522),(1201,133605092835482),(1202,596759038729692485308101558416),(1203,75264709154593298808848550),(1204,38690090632502035633012768),(1205,1040449725315760270),(1206,126457662529583),(1207,9039454100151123853362),(1208,1071952928111419431),(1209,9113623928597871190151),(1210,38688024583653332080656413),(1211,8855306451275415355536),(1212,15436013655),(1213,968388282986913931),(1214,10067493003),(1215,1112442440247590937),(1216,123709890961623),(1217,36876591447815424003498039),(1218,616568497505045712391198146712),(1219,1810632),(1220,14094516424),(1221,120958292803731),(1222,1117025764334338260),(1224,71939572733228473677873323),(1225,14161232019),(1226,136904298930383),(1227,9150675048229672149130),(1228,463901001410535438),(1229,7933045819780329840787),(1230,702645114417717281),(1231,9187564043225576104141),(1232,9076793497994342793366),(1233,5571448169104933314598),(1234,120960373448851),(1235,4722875442959758254112),(1236,1085485721589465289),(1238,10537255051),(1239,9187564047075276095689),(1240,15839494325),(1241,1121531561642565801),(1242,1071960626908471438),(1243,1112510065985036430),(1244,932341341543014542),(1245,9076811512392784724113),(1246,7342335619424651501590),(1247,9113529338161618182286),(1248,1040449725382910157),(1249,8781686124661746294989),(1250,1116998823077904536),(1251,1843416),(1252,10335953035),(1253,8855428066609309745324),(1254,7084337934513203847201),(1255,34156212967058508257304590),(1256,4340792216068984735397028978540558),(1257,10403078286),(1258,436899747295928349),(1259,6862891440529069260833),(1260,869297544030929050),(1261,12953518253),(1262,38689795687284129889910801),(1263,15101296841),(1264,1843401),(1265,1117025764334338265),(1266,133605160050838),(1267,1108019114164265138),(1268,1121528814205788361),(1269,9113732017739451981959),(1270,553978492321464352),(1271,4538335941879778246681),(1272,16376406204),(1273,1121531563521802409),(1274,1108003719927636118),(1275,120960373604556),(1276,1117015867454570701),(1277,4464404833902378024992),(1278,16711999663),(1279,8892402629997260972201),(1280,98968060395688),(1281,1121528813870252208),(1283,1089988770118361227),(1284,134702725243050),(1285,38690090871215908446470169),(1286,1085498366912733360),(1287,9150548933144977825881),(1288,1040449725517127830),(1290,8854874052928253378592),(1291,130855776862347),(1292,13892763793),(1293,508966138500882511),(1294,16510755047),(1295,86321730297995),(1296,116011027513491),(1297,16643973226),(1298,9076838534540707881110),(1299,13825335350),(1300,12953518237),(1301,3800425643785434161174),(1302,8929188018558074314926),(1303,869297544769175725),(1304,75264709168105747360973009),(1305,13624361099),(1306,133605160050823),(1307,1071971074416656519),(1308,128106058088617),(1309,14765695123),(1310,963853893275631759),(1311,1008923974476578905),(1312,121510599155912),(1313,71939572733229025648525512),(1314,4169450602749730758703),(1315,927839939864977546),(1316,1121529912979284173),(1317,15906521293),(1318,5050924178894925745583086393319553),(1319,9150675064176349200591),(1320,1080981022584717456),(1321,9187564043226314031272),(1322,1040450275608019079),(1323,7084252339176946802713),(1324,106115422691473),(1326,74357719596934552620490887),(1327,1121530463808970968),(1328,1044962122311327951),(1329,115462278439051),(1330,102266258841655),(1331,16309387477),(1332,1094506665947603148),(1333,614090803336724210853124178064),(1334,106115422896285),(1335,134156258123976),(1336,16309403879),(1337,1040450275608510671),(1338,1121528814205984976),(1339,1121528813870391501),(1340,16309403863),(1341,4722659247085215547417),(1342,12550643854),(1343,4722915982503162921015),(1344,86322065752118),(1345,95669055742107),(1346,132506252443863),(1347,14765629579),(1348,120960037904523),(1349,436896998114123801),(1350,12952510513),(1351,16510673103),(1352,16175079631),(1353,134156526518481),(1354,103916332540050),(1355,119311374598343),(1356,8929188015255713890442),(1357,120956816359563),(1358,68010047157495888950247560),(1359,8117522241875204046988),(1360,123708816728209),(1361,95669055742095),(1362,12550643862),(1363,4888650045273050192476414616731680),(1364,4722915988552020377655),(1365,16309428455),(1366,941318849084194848),(1367,9187564043226314375342),(1368,8744680032228582244526),(1369,8117490733722457489582),(1370,129757137608891),(1371,8855364955184449650720),(1372,11208450182),(1373,15101198541),(1374,16510755023),(1375,1116998270905221177),(1376,1121529912979325133),(1377,74357830281905344559300776),(1379,8929215041255417430220),(1380,9187586568371679142057),(1381,576523981403512894),(1382,1085497268072095913),(1383,8781442908838840983698),(1384,1261591),(1385,134156526518476),(1386,14429593735),(1387,98967590625448),(1389,16711999695),(1390,132504104689837),(1391,4722884457307113709630),(1392,56220806572727744059539488),(1393,1085498366912602285),(1394,1121531561642467481),(1395,1121528263376208072),(1396,136905037021384),(1398,1108003719927160967),(1399,1121523315305357481),(1400,1108004270019068057),(1401,14832697501),(1402,9187573055922724569288),(1403,9150675063623774535852),(1404,12953452701),(1405,1085494518957662409),(1406,132504104698001),(1407,132504104444049),(1408,990911229328998604),(1409,74356870938581184680190095),(1410,1085498367919333552),(1411,1089988771796639886),(1413,133605831139541),(1414,1108019114164052149),(1415,130305953980554),(1416,16309346511),(1417,133605428011155),(1418,1117028513717321907),(1419,9076838533990616080519),(1420,65289816507438526236926088),(1421,12013715603),(1422,134156727894231),(1423,1121529914052993224),(1424,8966108527751958323354),(1425,14765605051),(1426,106115422830746),(1427,16712057063),(1428,133053592002706),(1429,1089973925570625682),(1430,94018647244934),(1431,1062970470889316507),(1432,132504104665233),(1433,127008090284167),(1434,508960090381475872),(1435,609138438975003871658112303271),(1436,134156593627341),(1437,74357461274957478961954950),(1438,1085484071852146845),(1439,136903762043084),(1440,1121523315976560841),(1441,136903761952921),(1442,136902151110809),(1443,1008910232930549856),(1444,74357719524866509396623495),(1445,9187586568371948028113),(1446,5050929127934815294000939356725422),(1447,136903963140277),(1448,1089974476467503274),(1449,16711950544),(1450,1121527164938453209),(1451,4908932453063903717585681672118401),(1452,75264413966151874183364782),(1453,16712098030),(1454,74357904041835846471565366),(1455,1085495067303846033),(1456,16376365229),(1457,1117025764669882573),(1458,82473103376430),(1459,136905506889943),(1460,9187564042676491460815),(1461,1089970077414260850),(1462,1121523315305160857),(1463,4722803379867624931353),(1464,9187586566172521988309),(1465,75264709154581202838585528),(1466,11879637135),(1467,136905641001160),(1468,1089992070465708237),(1469,120958897037493),(1470,508942495779250208),(1471,74962293209714411527741616),(1472,133605428265141),(1473,111064097464459),(1474,133606502006965),(1475,72846562326917117336223944),(1476,1071971074416402571),(1477,95668787273871),(1478,123709890822301),(1479,133054732394574),(1480,14094516411),(1481,106115422896298),(1482,16712057047),(1483,11745337483),(1484,75264635367604907799077033),(1485,103366643761309),(1486,14564368538),(1488,114363102445743),(1489,4243215040154167599151),(1490,98967590600758),(1491,9113741038131101425834),(1492,5050929131259176821492131644645528),(1493,132502896590993),(1494,8929233021562488823895),(1495,10268860558),(1496,8486434615247936536710),(1497,14765433011),(1498,14765670547),(1499,8781487944834846146698),(1500,927826195768303754),(1501,14765605011),(1502,74962514606684188628893874),(1503,102814740168758),(1504,123709823770769),(1505,106114684625049),(1506,106114214731921),(1507,106115490029721),(1508,106115020071065),(1509,1099011912359174291),(1510,4722915986902954631230),(1511,8781582520977380917393),(1512,135803042070695),(1513,846779546229653676),(1514,4501523500931586908202),(1515,14765400237),(1516,72846562331425662349729962),(1517,1040428282691272873),(1518,837768498281513018),(1519,103366643761299),(1520,1085498366040187053),(1521,66498447057536491931697290),(1522,8892141388229699272872),(1523,132505044328583),(1524,869296444452053046),(1525,70125667476928928400097416),(1526,1040448076048294042),(1527,1117028513717313716),(1528,869293696008708231),(1529,486447590205251631),(1530,7933036814230610911367),(1531,14094499994),(1532,134706416214162),(1533,9076770979995400331402),(1534,12617998490),(1535,9187586561771723751605),(1536,36876296263881447094837295),(1537,71937949244078813296541831),(1538,8265082710607321956496),(1539,1085469777194246313),(1540,837768498281513023),(1541,8265069165717538734161),(1542,8265109701964690702432),(1543,98416425255046),(1544,69520872417653441661354118),(1545,9076892583233458749586),(1546,8781487944834846253198),(1547,8781496958631842013354),(1548,11745304711),(1549,118209245298823),(1550,609139950058419345058776113286),(1551,133605831139506),(1552,1094498968694898834),(1553,1089973925906169995),(1554,11745280145),(1555,8781438389294415822982),(1556,1071953480082833547),(1557,1253523),(1558,1008908577555210283),(1559,4827728531292590850953033294864422),(1560,6494042137350315819142),(1561,131956429291649),(1562,8781460923787441963176),(1563,8781496958631842013357),(1564,12617998506),(1565,103366643818669),(1566,1117025764334076084),(1568,8781492448984833540251),(1569,864787345521631296),(1570,1085464278964977830),(1571,99517547561103),(1572,1085463729074913426),(1573,7084391982655930638369),(1574,111063292403859),(1575,4722803382616336891921),(1576,12886425663),(1577,8486466157489234174016),(1578,102816753819818),(1579,14429692051),(1580,1071958427885191337),(1581,130304745889965),(1582,1089973926241869994),(1583,9150675035035935285419),(1584,1099009713335787658),(1585,96217603424391),(1586,1008891537675518010),(1587,1121502422503882858),(1588,1099011915781652655),(1589,16510673071),(1591,837754752641056826),(1592,1013422628717961364),(1593,106115221545133),(1594,1531967),(1595,102266125508763),(1596,132505916629165),(1597,131955220668495),(1598,118210050777223),(1599,1067476821309317323),(1600,8929070911222122234002),(1601,117659421818943),(1602,123156980039743),(1603,12550873269),(1604,136902151110825),(1605,16175194339),(1606,8929066403773197533330),(1607,136905507045564),(1608,1103488024195801264),(1609,648561780674912271),(1610,8375371309099063795754),(1611,106115422945461),(1612,134156526256300),(1613,16107643061),(1614,6789199049178161004692),(1615,9150675058121249792105),(1616,13825687699),(1617,131955220668463),(1618,123709823328401),(1619,123709286916241),(1620,98416626581638),(1621,8781483441785578791054),(1622,1071953480082710663),(1623,15839330492),(1624,1008923428546789520),(1625,71939609500598789167481001),(1626,1071958978312134825),(1627,106115422945456),(1628,1121528814205984944),(1629,136905036882101),(1630,842274847291981996),(1631,1085491220020134100),(1632,16510754991),(1633,1099010815867715793),(1634,136905037152437),(1635,4538335941879778517017),(1636,1116971876787626000),(1637,133605428486346),(1638,1117024664621359272),(1639,9187586561224450891945),(1640,1085495067505451184),(1641,1035951072483483750),(1642,9150548933144977547322),(1643,599232500513758001301515862063),(1644,8117414163730685657232),(1645,132506252288153),(1646,1121529913046352050),(1647,614061785537713993934566711328),(1648,1121514518809747640),(1649,35667112144808293027143702),(1650,6936818041062713122950),(1651,117660629778495),(1652,16309346479),(1653,1085473625149415478),(1654,1080977166776803382),(1655,67704015330998237478125615),(1656,869293696008462390),(1657,15100780698),(1658,123709488234700),(1659,576525630670594095),(1660,8302030247994227081244),(1661,436884901942657053),(1662,84122774093878),(1663,10268844167),(1664,1687699),(1665,6309281904905026920462),(1666,8486371567602402451558),(1667,544988887132012576),(1668,131957301805227),(1669,4888650045273050160951217225130016),(1670,1116991675178483832),(1671,126456320352314),(1672,1433739),(1673,12953518261),(1674,131951798304880),(1675,117660227428438),(1676,7600923328665922953231),(1677,74962514611182290161205433),(1678,72846562218811482409656486),(1679,16376201404),(1680,103366643605651),(1681,1008923977161121878),(1682,132505916514461),(1683,15839535292),(1684,9076838540037124833385),(1685,124806650757288),(1686,98967590600871),(1687,869298094524981417),(1688,1121502422705234089),(1689,15503909039),(1690,36876480744838482845556778),(1691,1121528261228535980),(1692,1121531561172869304),(1693,1089994268011929714),(1694,75264635327080758764904620),(1695,102816485359770),(1696,133605092581515),(1697,10201063448),(1698,74960263297668294092652576),(1699,14094123147),(1700,810742502202212376),(1701,9076897096177391354003),(1702,4888650045273640853155868172484752),(1703,98967590600810),(1704,9187586566722344911032),(1705,927840490828922958),(1706,1035941169227751463),(1707,132504910102716),(1708,132505379864764),(1709,15435948079),(1710,481917598943272974),(1711,73148276782031671162241056),(1712,4243237584543737667631),(1713,12483256435),(1714,134156257861819),(1715,136905507012792),(1716,8929215042904819138769),(1717,517946396499173398),(1718,136905372475561),(1719,16242229367),(1720,544971292731113504),(1721,102258205646891),(1722,4501550554418611232830),(1723,1008905284121591904),(1724,47153494062834282639663137),(1725,702645114417979425),(1726,517946396499173414),(1727,71937949248595609076949127),(1728,589328978797450377202710675623),(1729,810742502202146832),(1730,1035926881885814886),(1731,133605092442262),(1732,133605092892873),(1733,133606300901530),(1734,576525630872313915),(1735,1103505066894467201),(1736,133055269232695),(1737,106115489980561),(1738,9187406391946964574286),(1739,13825065023),(1740,1076485117055426698),(1741,106115489964177),(1742,7895913608963064643670),(1743,134702188298408),(1744,12617998493),(1745,102816082534545),(1746,113812004118673),(1747,133605428256915),(1748,11745312913),(1749,10537279627),(1750,132504104665261),(1751,1071971074416165003),(1752,12953542813),(1753,8892199940522480361641),(1754,7896048721899419648086),(1755,330794507981436284128841764329844967440416),(1756,136905506914492),(1757,1121530463808970936),(1758,116010960453811),(1759,4722659249284775673885),(1760,8892294512816187367510),(1761,576527830432464955),(1762,123709554925713),(1763,123705595469969),(1764,126458199400534),(1765,4464575972337149952047),(1766,136902151209141),(1767,7600747692134249873486),(1769,75264635322574957832405161),(1770,1121529912375124149),(1771,9113786064782599307321),(1772,1013429227197423769),(1773,1094501717406253142),(1774,1085473625216540847),(1775,12685099187),(1776,864776900026572833),(1777,8892402627796895654064),(1778,1085498366912602288),(1779,4464580493531110973495),(1780,8006828266634064593036),(1781,136905372737756),(1782,15436791927),(1783,810742502202245148),(1784,1121530463137374361),(1785,132507057684680),(1786,1121531013564604623),(1787,1080962878159519856),(1788,9187577551823958278313),(1789,707150363447312490),(1790,1121529914052772009),(1791,74960484942359143194820670),(1792,9187586567821923385525),(1793,1121530463943196888),(1794,1085498367650832557),(1795,98967926169768),(1796,4722659247634904195089),(1797,15436013683),(1798,837768498281513083),(1799,16241868923),(1800,133055269265494),(1801,133057081778349),(1802,58337533795946528882434106),(1803,106110926061674),(1804,113262180917326),(1805,124807523311784),(1806,106115557032059),(1807,136351925100664),(1808,1116998823144915064),(1809,134156526297269),(1810,9076892583232049422514),(1811,12483256374),(1812,1080966172666880043),(1813,12953493657),(1814,136351925067834),(1815,8892402629995583348912),(1816,1094506663464313004),(1817,133606770442421),(1818,106115422855313),(1819,1080995317645164591),(1820,869297544500707496),(1821,7895891089862395871265),(1822,54408008319310178454085665),(1823,12953428113),(1825,7600761203479598972961),(1826,8855139800492855271457),(1827,1121529909959033000),(1828,1121529912643559592),(1829,131953878589552),(1830,126456320450662),(1831,8523373161384681005198),(1832,8929151952371149709393),(1833,8855504605810728960144),(1834,102264782938136),(1835,4868288383326301803093576500363297),(1836,133605092409483),(1837,1089951383904444530),(1838,9150512881256066572303),(1839,355820107844632593),(1840,2914864813214439653390),(1841,3800466176182080118798),(1842,4722911475606074622008),(1843,97318457401487),(1844,130304208887976),(1845,97318457401482),(1846,837753101829955608),(1847,1089973374606598168),(1848,3800421136337515962385),(1849,8264848490437457002592),(1850,8929093430319905046642),(1851,8929237562552424775892),(1852,132506252443801),(1853,15101075629),(1854,133056342933615),(1855,1540283),(1856,15436726383),(1857,8929061900173704495227),(1858,1089994267609227360),(1859,1080966173405634672),(1860,106114617516185),(1861,123153557487675),(1862,123157785567328),(1863,14765645963),(1864,7084387477404552478753),(1865,12550586515),(1866,1532061),(1867,599225243416754694206402527264),(1868,47153494035810483368894497),(1869,1080966725309087856),(1870,105565599522880),(1871,79173092073488),(1872,932356186829086862),(1873,1108019113426067634),(1874,837749804301860987),(1875,133053792870464),(1876,14094147738),(1877,9150292205975515480184),(1878,126456723005504),(1879,1035908187906162799),(1880,74962293218733705880248520),(1881,6899865994574729134214),(1882,133051108515864),(1883,133056343007334),(1884,13825335399),(1885,134155184251057),(1886,123158188269622),(1887,7084401006901038776476),(1888,1108019114163789971),(1889,1008889889078911009),(1890,1013430876934627529),(1891,32341680539510592244146190),(1893,7637789812264853913735),(1894,932341339932147846),(1895,1090001416717254861),(1896,123158188269674),(1898,120960708993171),(1899,8929237562552424784081),(1900,1089988771460898955),(1901,1085473625149415595),(1902,851247403742150698),(1903,3947959048583220944913),(1904,8265069192107898028065),(1905,616567892746987983952527294593),(1906,14832787606),(1907,1008885488482263073),(1908,1022431478515122314),(1910,73752776607822039547838496),(1911,44131105699797613446176793),(1912,75264635376617605148704920),(1913,74658512003110437374771338),(1914,752164363649351735),(1915,69520872422157040416284806),(1916,9187591041181961060522),(1917,15101264029),(1918,136902151151773),(1919,8966135552100313743546),(1920,576514084792107040),(1921,118209513709706),(1922,113262583472192),(1923,1035941176878686272),(1924,123709555286161),(1925,4169428061659701846030),(1926,657605269786771562),(1927,15436013674),(1928,102266997989527),(1929,131956831346800),(1930,79172823998480),(1931,136902151102633),(1932,123159127646304),(1933,1085494517279613073),(1934,1089974476467544234),(1935,126458870554720),(1936,1117024662808698958),(1937,136355549028458),(1938,1117015866715676750),(1939,9150593965844059193473),(1940,9150593962542637735979),(1941,1117024664419311718),(1942,1035907082286850064),(1943,8965964399368870363290),(1944,8965959888621007880326),(1945,41377231693497733508295558160322666543),(1946,8892402596457928048775),(1947,118210050629785),(1948,9076838540038265757831),(1949,1080990361922691111),(1950,130306356633800),(1951,16644980855),(1952,136353267253359),(1953,2776779016243401624349483509414799169671217281),(1954,581012736281559062),(1955,4353827965996921970713),(1956,4353827965996116664345),(1957,950324398467506198),(1959,9187568543527004217556),(1960,126455112851599),(1962,75264413790486196592697516),(1963,580990743364321294),(1964,1103487474238554264),(1965,74357461274957478961995914),(1967,941322697374924832),(1968,1121528813870317781),(1969,1121528813870252205),(1970,8928931279289554354290),(1972,4722915986902954262575),(1974,4722915986900672561199),(1975,4501537040870077349935),(1976,1089955232597753970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4e43c8ac91dc5 0x145c0b383551871 0x30ec048431d9866 0x15cc56385db063a) (w 0x21e40118cbb05a6 0x89a18ec2c70c16 0xc743ed82990ae6 0xcb420882c70a92)) (q (w 0x144c43c82fb05fa 0x30cc0f18517061e 0x14b411342998be6 0xb1e61989870bbe) (w 0xb1c2b98d611a75 0x144c66988790fb6 0x78c28b830f1da2 0xb1e14c85f31866))) (q (q (w 0x261c54481110d39 0x122c46c8c330a2e 0x15f42b983011a76 0x21e42f685eb0ada) (w 0x78c768851319a6 0xc7616382991866 0x30cc29a853105a5 0x29342a442d38c16)) (q (w 0x2c021b1cc3310f2 0xd8c2798301079a 0xa64163831d05a6 0xa6661981e30046) (w 0x16fc19688290bbd 0x18e461988790a92 0x89a163c29909de 0xb4e619853505a6)))) (q (q (q (w 0xc762f685eb11a9 0x34ec24587db1d7a 0x1864329436399a6 0x3af21b4c05d1a32) (w 0x145c18785ef0f12 0x334c16381f50be6 0xdae61981e30a26 0x17c59f835d1a45)) (q (w 0xa340d4833f0682 0x154417a809b0462 0x14842f685eb0a9e 0x34ec2458069007e) (w 0xc3c0d1815119a6 0x2440c38ebd0be6 0xd8c1b5819f18ba 0x145c768856d0ae6))) (q (q (w 0xb4c2bf8c330a26 0x21e40f18299058e 0xfc011836880bf 0x14f429b8b5480d3) (w 0x17c43c8c330ec6 0x5c41ce8b008137 0x17c3b18c330046 0xeb42b687ea82a3)) (q (w 0x17ac21c85df1da2 0xe9c1a68c050bda 0x8c6588af51a76 0x3b420d1c8791866) (w 0x17ac152828f034e 0x68c66941a98fb6 0x5441d3834d1972 0x30cc43c80230136))))) (q (q (q (q (w 0x17e02f83270ec6 0x82c1088cc50121 0x27da04dcc3310f2 0x17c1cc847f0046) (w 0x78e1cf805e82a3 0x5460f183c502a1 0x78e33480c10d9d 0x22e2118c26d157d)) (q (w 0x113c563426d8556 0x17c0a88484851b 0x12120a8c05f089e 0x11847a74299994e) (w 0x16440584170602 0x1242163c05f02a2 0x118456042d3894e 0x16440584170602))) (q (q (w 0x166163805f02a2 0x8c37d86170e45 0x54602c89c680bf 0x3c240b642c79866) (w 0xd061198290867f 0x171a1b1c30506b1 0x5b21b4ca5f0a66 0xd0c4fb416d8fb2)) (q (w 0x21e422784390902 0x17921b5c0590046 0x8c4fb84f30352 0x35320d4c43d01e2) (w 0xb2c5f081c502aa 0x177c4d885e50afa 0x13cc4fb436d8046 0x145c0d4830e871b)))) (q (q (q (w 0x254407e838d06da 0x8c2f98439087a 0xc3c1328cd68353 0x182c28985170b9a) (w 0x13441b6c8710be6 0x1f6c02c81a9130e 0xe76034835c872f 0x1646c781a10b9d)) (q (w 0x348c1ce8cd2874f 0x1734670859d073b 0x17cc1088191061e 0x105e16384d100b2) (w 0x2abc669848b0639 0x34ec02c84931da2 0x7142f0856d063b 0xe8c20b80910416))) (q (q (w 0x26bc5828ebd06fa 0x21c43ed8417872e 0x261c26883a700b2 0xeb41b581510352) (w 0x12c6464439858e 0x110c46284e98012 0x8c1d384390222 0x6a44c384d110e2)) (q (w 0xeb41b5805902a2 0x22641874439858e 0x12c0228f330272 0x8c2f98435067a) (w 0xccc0f9452d88ae 0x3d0c1878c470a7a 0x2d5c0db8cd70122 0x42c088810f0fb6)))))) (q (q (q (q (q (w 0x182c132852d0886 0x175c52f85c70b9e 0x21c421c84f50bba 0x5440d4898709a2) (w 0x1642f983ad06d6 0x311c5db436b858e 0xc3c29e80910666 0x89c7998f4316ae)) (q (w 0x6dc52f85c70b9e 0x17cc27a85dd0bae 0x21e402c84d110e2 0x89c1d38416844f) (w 0x6a44c384d110e2 0x42c43c8059058e 0x110c08887db021e 0x7d40348e60844f))) (q (q (w 0x69c4d78b050746 0x261c2f987db072e 0x3b4416388790352 0x134443884e880d3) (w 0x6a421a8059130e 0x844005433390f2 0x1a4582830f0416 0x17cc1d38333072e)) (q (w 0xcf4022898709a2 0xb1c43c81a908ae 0x173a034c2270046 0x175c52f85c70a5a) (w 0x134411380690bba 0xb1c02c81a9130e 0x15b405c406990f2 0x167c57d85c719a6)))) (q (q (q (w 0x34ec76882fd0782 0x21e402c88710926 0x8c279833d0012 0x2442748b568173) (w 0x171c2e7824f0c16 0xc042be8f6112ba 0x8c21b833d0172 0x16443884f309ea)) (q (w 0x3afc2e740b990f2 0x261c2be8b230bc6 0x23d443c80590602 0xf0421989928353) (w 0x8c2e3859f158e 0xbf443c805910e2 0x89e27a84f30352 0x33046698d61061d))) (q (q (w 0x2c8c2cf8afb0fb6 0xbf411385d706c2 0x34ec24980b90352 0x16401185f310e2) (w 0x13cc27a84ef10f2 0x127c69140b99da2 0x334c1d78d3b0916 0x13442638301163e)) (q (w 0x13cc76880b90982 0xdac16385ef0bda 0x3b4205cc06910f2 0x2ce469d856d0fd6) (w 0x2ba44c38b1f19a6 0x17b42f584d1098e 0x68c2a441a990f2 0x179446e81c519a6))))) (q (q (q (q (w 0x21e417d845716be 0x17343c9827c8347 0x150c190860b158e 0x8c2f281c50a92) (w 0x59c1d3805910e2 0x21e40d18ae905fa 0x171c30585428047 0xdb2113c5db038a)) (q (w 0xc72199c87900b2 0xccc5828ebd0416 0x8c11385e10ada 0x16443881a315d2) (w 0xc72011c7db10f2 0x1784582856d0422 0x261c22d82cb0666 0x8c0488ebd0fb6))) (q (q (w 0x21e41d3805910e2 0x8c2a985de8047 0x17ac3ed8ebd0466 0x6a44388d3b0bda) (w 0xb1c1b580690172 0xc3a011c87900b2 0x26c2ce859f073a 0x150c306837d02e2)) (q (w 0x15f416385f30a82 0x1a72048c8790bbe 0x24428b8a2117f2 0x21c42ef8b2309d2) (w 0x1a40d483a700b2 0x21e405c82c706d6 0x3202048c0230222 0x171c2e68a210bb6)))) (q (q (q (w 0x26e438860b0a2e 0x28b405681df0545 0x18342cf83c1160e 0x244229809b0a86) (w 0x6a443880230222 0xb1c02c80690172 0x29d2011c87906d6 0x5440114069873e)) (q (w 0x2462278cbe8047 0x6ca05cccab1869 0x124c49f415186aa 0x68e26988710a26) (w 0x173a034cf6100d1 0x32d418741a99986 0x6ce13282871746 0x8c02f816d007d))) (q (q (w 0x1db435e402380b2 0x32e43278ee10416 0x354c27a815500d2 0x144c7b080230df6) (w 0x99452f857f0346 0xc0201fc59d1aa2 0x29d469584f31682 0x15fc01f89571ec6)) (q (w 0xfe52f8f610346 0x22c402ccd5b0c11 0x1a6011860880bf 0x217c03e8059061d) (w 0x175c5cc40598046 0x1aa20aac00d0c56 0x89e31886291596 0x1c180857d1731))))))) (q (q (q (q (q (q (w 0x224411342c78616 0xcec0aa82c7184e 0x270c2cd802306ee 0x55628a8abd0b3e) (w 0x208400781f91331 0x383a0fcc6290fba 0x2e6402c85d916a2 0xc3c4c881f9001a)) (q (w 0x1f4039807900da 0x14540aa805b10be 0x2af42cf859b0b0a 0x261c51d4155807e) (w 0x2ec402f41f98602 0x31440db8e0f00b2 0x7e426885cf11c6 0x161401181650216))) (q (q (w 0x2af42cf89c30b36 0x5542bf803f0a2a 0x17e0398dae80b3 0x954010894507ad) (w 0xc044c38d1f06f2 0x1645f38a3700f2 0x167c4e181550afe 0x145401f8abd00be)) (q (w 0x17e4f48ae880b3 0x1620aac5d10c11 0x167c4e1805f09ea 0x16628a803f157a) (w 0x1a2a0aac58502a9 0x8c37f86eb12ea 0xb1e1c78986844f 0x383a18ecdf50bc5)))) (q (q (q (w 0x7e4594806911f6 0xc743ba8d5b0712 0x26442c2853910e2 0x13d40e98a310b3e) (w 0xe3c28a8df50bbe 0x1dd41874333858e 0x13d429e80b886ab 0x93c30685b90bbe)) (q (w 0x145403e8df50352 0x2e419983548173 0x1bfa05cc2c7063a 0x162163cd7b1d86) (w 0x182202cc03f0172 0x174c30440b985a2 0x82c61b431d835a 0xe342ef43338a2e))) (q (q (w 0x20e415c823c86c3 0x15945728d95015a 0x15cc2cd8ef10ac6 0x18221b5c0591096) (w 0x1b4c38f86fb059e 0x3a04011803f00b2 0x2e3a1b6c03f00b2 0x1641b6849106d6)) (q (w 0xa5421f403f807e 0x31542e540598bba 0x1e74304436b8afe 0x1bf45e3866e86db) (w 0x250a1c6c1410276 0x4fc39483a50d66 0x187c34482750cde 0x2bf440782ef0566))))) (q (q (q (q (w 0xe5e00082251c6a 0x4f4394808b0d11 0x22e1cb86fd0296 0x33fc6d588490f99) (w 0x33fc23787cc872f 0xe7633780011092 0xe5c337408b8116 0xe721cbc7290296)) (q (w 0xabc73f439d827a 0x136c4d243a58002 0x15c3e68097014e 0x4d409989c900ca) (w 0x1ca4644892f032e 0xbb41598689027e 0x87c17782750cde 0x471a83a50c3e))) (q (q (w 0x1f34032808c874f 0xe9c086810900ae 0x19bc09f8729125e 0xacc13a81970d12) (w 0x87c64482ed05de 0x471a83a50c3e 0x65c1ce86fc832f 0xb7615282dc873b)) (q (w 0x7ec3e68d210d7e 0x371435f80651026 0x29f44e48aa51542 0x22c3988da31b8e) (w 0x65c37e80010046 0x1a2407d839d0d12 0x1a241cb8001073a 0x65c00086fd073a)))) (q (q (q (w 0x1a244518d9c8117 0x1ca471d86510286 0xacc14f41978116 0x1f3402080430002) (w 0x50c3448847032e 0x38ec328814d0dfa 0x20cbc08b0e52 0x65c065813301f6)) (q (w 0x1ca40a18e3b0d12 0x20cbc08b0ca2 0xace06581330222 0x407d890b14f9) (w 0xacc337813b0d12 0x1a22159c08b0ca2 0x19bc703813b1736 0x22c328827904e2))) (q (q (w 0xbb417581910002 0x212441f87cc872f 0x271470380010566 0xe5c17682eb0322) (w 0x4cc05880d4872f 0x9bc1c6868901fe 0x22c32882eb072e 0x415a80010566)) (q (w 0x336c5c68e788163 0x33e406d8a9a871b 0x212409987cd1df6 0x504337868901fe) (w 0x2c400086fd028e 0x22c32881970566 0x170c129827e8117 0x45c00c80e68163)))))) (q (q (q (q (q (w 0x36e0138097012a 0x151a07fc0851bd1 0x48a0cbc4cb0a26 0x166436d4123815e) (w 0x93c5ff42b38e5e 0x13bc15c8c8e872f 0x6d45518924873b 0xe9e5fe8000874b)) (q (w 0x18042f6808b0851 0xe9e08883a687af 0x187a1ebc00107ae 0xe76277839d1976) (w 0x130426788750a4e 0x10a6674830e882f 0xc6221cc2711c01 0x9dc6b3446f803a))) (q (q (w 0x36441eb86fd0f3a 0x2774328449f8daa 0x127c30f839d1c6a 0x183439885190e36) (w 0x17b42c284391556 0x36443ce8ded0bfa 0xf5c37e80010daa 0xabc158861e873b)) (q (w 0x17b420b839c855f 0x165c3ce8ded0bfa 0xe7600086d51b22 0x1cc40fd8c890df9) (w 0x3644300830f1556 0x1e741ce81f50daa 0x36446f68ce91bda 0x3d642e643d78daa)))) (q (q (q (w 0xefc0ac44178b8e 0x36446748dec893f 0x38d437e44db8daa 0xe740fe865103f6) (w 0x180400084db061e 0x36446f6861f1bb6 0x2f4a293c3d70daa 0x8e40b58875072e)) (q (w 0xabc13882e88a5b 0x149c29681fb0dfa 0x7d41eb84db061e 0x1e746c88597073a) (w 0x1b5400085850c02 0x5ac2908c98873b 0xf5e00082b70aee 0xad401186410df9))) (q (q (w 0x22c1528ce90d7e 0x15cc64c44db8002 0x149e26d81670a42 0x42b987af1871) (w 0xf5c293861f09b6 0x136e1ce860887af 0x22d2293cce91905 0x381c61c452d8ada)) (q (w 0x1b0c0c882530a6b 0x415a82ed05d6 0x2df4214453b8a42 0x209c37e85270116) (w 0x27b21ebc3d70a76 0x3d440f64429854a 0xabc175452783de 0x239400042af843e))))) (q (q (q (q (w 0x2d0c425454f80b6 0x18060458b7c8aa7 0x2662157c2af05dd 0x1afc36a86fd03f6) (w 0xabe2a78001055e 0x274231cc505139d 0x1b540ba854f055e 0xabe35f85051906)) (q (w 0x42a7c1110ff5 0x38447b786be8c87 0x1cb41eb8c83073a 0xabe3218729055e) (w 0x19ba321c24d1c45 0x1b5441382670aa6 0x2cd439446898dfa 0x1ace0458445089e))) (q (q (w 0x3c2235ec0ad0481 0x107e65287f1083e 0xabc13286010d7d 0x180662f8f1c855f) (w 0x1bf41d3c2b5074d 0xbb2157c001055e 0x320c26d4701856a 0x7fc0a985ae89b7)) (q (w 0x1cd426182e30406 0x22c117809910d6 0x97413080998e66 0x1b5413284910c12) (w 0x339c011839d050e 0xf5c39685010dfa 0x2620a9c0010e66 0x974130872d0922)))) (q (q (q (w 0xa1c39685010c12 0x1ca42778a1a8133 0x115c21084c1102e 0x1c6c344884b1ace) (w 0x375c337860d0a3a 0x54c04c882704ce 0xe7436a873307ae 0x339c0118001055e)) (q (w 0x38445e640998dfa 0x339c2a581538e5e 0x26604c839d0046 0x20ffc17f11c1) (w 0x26604c8203874e 0x93457b8d3115ad 0x34da1d3c1ab1932 0x14745e7442182d6))) (q (q (w 0x1c6c35988a88b5f 0x7d410286510b5e 0x22c16f82e3054a 0x130c37e809902de) (w 0x339c0a983d70e5a 0xabc1ce853b0046 0x2b4c149877c8133 0xa4e2b98db9102e)) (q (w 0x183428e871b0d66 0x26439a891710d6 0x13fc30485d10a42 0x339c0a983d70922) (w 0xabc1ce853b0046 0x115c14940998002 0x994413868910d6 0x54c1eb84910132)))))))) (q (q (q (q (q (q (q (w 0x8c0008521073a 0x266397853b19ce 0x7c466883670971 0x3704265817b02a7) (w 0x35c2157c5170c3e 0x30f21b3c6d50116 0x372469a43d78342 0x384439787330e5a)) (q (w 0x4446268a988a77 0xba41eb84f3067a 0xad460b81b10b52 0xaba2d7c2150a2e) (w 0xba470985af190e 0x13bc29d82b5042a 0xba460b819f07ae 0x1bf410a83d7856a))) (q (q (w 0x264398851706ce 0x1c021b3c5a90002 0x1cc4011853b842a 0xf5a2d7c0010132) (w 0x404c87310a2e 0xf5e1b381f50b52 0x424b89eb1b69 0x94c2f184350c1a)) (q (w 0x230c15782b711c6 0x404c87310a2e 0x160405982588cdf 0x13d415782b7046e) (w 0x1f34668854312ae 0x125c28b817f0956 0x8dc084829c8167 0x1ec15787cd056e)))) (q (q (q (w 0x2cc62281f10356 0x2a3c24b85170cde 0x404c87310b52 0x2ce1eb836703ea) (w 0x7c425c832108dd 0x145c265817b032e 0x1c6c284860884b3 0x3844397839d0166)) (q (w 0x2ce1eb8ce70b5e 0x2cc157cdc90c11 0xe742d783d719ce 0xe7415740b39c22) (w 0x1cc42de8ce70046 0x2cc39a8b270132 0x26439885171c22 0xabe2558a8e8167))) (q (q (w 0x22d2059c4930165 0x9a44fd436784d6 0x11be395865087af 0x1afc2d680b309b5) (w 0xde224bce110166 0x136e25c84ab96ea 0xbaa2d6c50b0c11 0xad470980b3197a)) (q (w 0x8c04c87310002 0x11c64045af892e 0x8840da82e90012 0xad42d7861f16a2) (w 0x2cc24b80231c26 0x2ce04c87310002 0x8e4797843309f1 0x1dc0bc449782d2))))) (q (q (q (q (w 0x370460b81b10f9a 0x178c5e584970c3e 0x2c8422044978a2e 0x151c4ab833d0222) (w 0x13cc2eb830109aa 0x370460b81b10af2 0x370411a85170af6 0x2cc24b857b0c3e)) (q (w 0x26439885170002 0x11042cd8cc08883 0x110605980990e62 0x8c059808b1b6d) (w 0xa9410186fd19ce 0x110622080990e62 0x11ba24bc08b1275 0x11be0458aa702e2))) (q (q (w 0x19440fa81710a8d 0x13542d7c72b05c6 0x209c23784f30602 0x22c2b985790e6a) (w 0x2cc04c87310daa 0x80c37e8ce70046 0x16ba328c4410d7e 0xd4418084d50116)) (q (w 0x114c35f85e10bc6 0x245c30645af8bc6 0x19bc13485ae8cdf 0x339c37e84970a96) (w 0x1cc405982030046 0x209a24bc6d50132 0x125c2d7c2651bfa 0x264398861f0ca2)))) (q (q (q (w 0x125e22082030166 0xadc69f8a830535 0x405984970472 0x16bc39844978882) (w 0x16be10180b30132 0xe7436a891117a5 0x16bc49d8ce70002 0x1cb458681750c3e)) (q (w 0x125c30585131916 0x1b5404584410d7e 0x405980990e62 0x80c37e8ce70046) (w 0xa74219856a8883 0x322c39681751222 0x209c237860b0a26 0x17942bc86bf0e6a))) (q (q (w 0x13d441c8333191e 0xe7436a84410572 0x405980990e62 0x80c37e8ce70046) (w 0x150c44f8df28133 0x21c42b38191078a 0x2ce2b984d31ace 0x67c101c50f0f11)) (q (w 0x322c7128bd2873b 0x110611c816b0c16 0x21f2237c26f10d1 0x1e6c43e4497889e) (w 0x1b8424b860f0dba 0x1743d186cc8b5f 0x2ecc35a8bd30c8e 0x7d46758215044a)))))) (q (q (q (q (q (w 0xba230fc4f50db6 0x16bc369861f1a36 0x17bc27984970bc6 0x1b8430786dd0be6) (w 0x125e43e8d270046 0x182c2d7ca390a85 0xafc67582c3174a 0x1b8430786dd092e)) (q (w 0x118c1cf461f8046 0x187c27985dd13ee 0x1b8430786dd092e 0x1f44215446390fa) (w 0x118c24083c5113e 0x2e945e1860b13ee 0x21f415f8ceb0586 0x183c36e84f30046))) (q (q (w 0x125c370861f0bba 0xcd427586b488c7 0x65c0c78a4305aa 0xe4c668889f0fa2) (w 0x13cc2ee8463031a 0x2e9436d861f09de 0xafc16186cd19d6 0x183c36e8497056a)) (q (w 0x182c370802310fa 0x6b463a86cc88c7 0x1b7c231877a892f 0x31d42d0859d0db6) (w 0x278a275c0990d6a 0xee4120461f9302 0x169427546518776 0x161430481ad0d9a)))) (q (q (q (w 0x1b7c2e8859d08c6 0x1f3c285807d0b42 0x1b6c1a2833d06ae 0x10d4519860d0052) (w 0xbac0c88e068053 0x16f436e434585da 0x308c41044eb88c6 0x19be2d180d301a2)) (q (w 0x6c461185a11131 0x1ace2ed89508d13 0x21ba35fc59b09f2 0x182c36c861d0a0e) (w 0x1b7c2e882a3033e 0x303c41080a70d7e 0x1a2436d866f19ca 0x18765df883100fa))) (q (q (w 0x19be30580290c05 0x2084053861d12a2 0x1f45df88310d12 0x168424984b88c3b) (w 0x16146e146898c16 0x182c0888bb68d7f 0x1f2c001801f00fa 0x7ca36ac07d026e)) (q (w 0x1f43058bb10966 0x1bf602388428967 0x187403e84b31de6 0x19bc0c144b38daa) (w 0x2edc0b38ab90c56 0xdec02581b71042 0x187403e860b0966 0xa431541838daa))))) (q (q (q (q (w 0x2ec419d860b1042 0x182c259837b0306 0x2082014c6d500fa 0x23bc46241838216) (w 0x12ce01480090216 0x208230ec04b11bd 0x12ce259866f8d8a 0x1b3c09e811115c1)) (q (w 0x32c33281350046 0x1a042598cad03ea 0x113c45646d58c16 0x32b436a8bf1057e) (w 0x12ce259860b0196 0x4da36ac60b1e69 0xb6403444b38966 0x1dc03881828e37))) (q (q (w 0x1434304472d8966 0x1cb40148ca08e6b 0x12cc03b80711042 0x12cc07e8cf30967) (w 0x8c30a84ea8967 0x2a62396c47b09d7 0x4444288c230cb6 0x85c4d386dc8cb7)) (q (w 0x199409f8cad12fe 0x28c67e86811042 0x36a43638137123a 0xa4369860b00d6) (w 0x13ae25986d709d6 0x13ac32383810e59 0xa436984b30dae 0x30643e9891c8053)))) (q (q (q (w 0x50c33286811856 0x12cc36b81d30292 0x30643e9866e8e5b 0xa44bf86651856) (w 0x74c27586470e5a 0x4ca014c4b30dae 0x1dc32d44b39502 0x121c1918a4089d7)) (q (w 0xdde1bb8379090a 0xa3a32dc9db0045 0x9a4371466f854a 0x584114472d8dee) (w 0x1e343ab422982c6 0x35ba39bc6df0e12 0x12c618476d8772 0x25ac188887b0a7e))) (q (q (w 0xc2d2897b14c2 0x16746a8477580e2 0x1df62ed843c8ef7 0x1e262ad8559053a) (w 0x70c44d88770c11 0x182c2c28167037a 0x168439c85070b36 0x1e4639d85d5035a)) (q (w 0x1ce428385d50c11 0x16140d6873b0b42 0x13d410d889a8f37 0x182c0b3802310ee) (w 0x22f23d1c5a10b36 0x1cec45384ff174e 0x218456f87bf8c16 0x1cfc39d85a50e52))))))) (q (q (q (q (q (q (w 0x1ffc36047298046 0x1f3636b85270466 0x6b40aa47cf8c16 0x1f4e2ce8c3c82ab) (w 0x1f660118e1310ed 0x229c27f820b0e79 0x5ac5a847db8e76 0xc723ffc54b0fd7)) (q (w 0x1ffc37585850fb2 0x1f6c2a581c5037a 0x1b5c10187389017 0x1bac0d3880b0b3a) (w 0x7140fa873b0ffe 0x1e8c30447ff837a 0x1f6c2c287ff0e7e 0x122c3e987388fb7))) (q (q (w 0x1b023e9c16b0a96 0x17823edcc850fb6 0x1bac39f829b0ab6 0x1a2a3ffc5d50ba2) (w 0x1bac6b881411b42 0x166c3cd87410dae 0x81c37f802303ea 0x1ffc3ed82090ca6)) (q (w 0x1cec0e281c9037a 0x7140de87ea8f37 0x15b42f047db8f36 0x1f4c36b82330aa2) (w 0x1e6c39f87db0dd6 0x7140e481bd0ffe 0x25ba0e4c5850e76 0x3584360479b8b0a)))) (q (q (q (w 0x178427781c30a4e 0x1ce4119848b0f36 0x182c0b3859d0dae 0x1e6c3ec86be8f37) (w 0x1afe2a5873b0392 0x1afc27f88cd0e79 0x152c0e4873b0f36 0x1cec3df81548d7f)) (q (w 0x1cec0b387d90f9e 0x734152854b0392 0x1f320aac6bf037e 0xa940df81550b3a) (w 0x182c39d81670d7e 0x16e43d641558392 0x8c1588a2f1df2 0x321456546bf82d6))) (q (q (w 0x1e6a3d6c1ab0f37 0x1ce435f87ad0a4e 0x1afe30581670b3a 0x16143cdcc850c11) (w 0x1bac35f87d90f5b 0x141c2a581c902aa 0x59c293873b0e72 0x1ca23dfc1c90c16)) (q (w 0x1efc5a881cd0562 0x1bac2a581c902d6 0x229c3d6472982aa 0x1afc3ec87290356) (w 0x1cec2a581550dd6 0x141c3d641558392 0x6ac3c886ea8d7f 0x1cec39c87a30d7e))))) (q (q (q (q (w 0x1afe0aa873f0b42 0x59c35f85270f35 0x1e8c0e4860b0b0a 0x168439d87390a0e) (w 0x226a0aac1550e7e 0x316a35fc16709ea 0x20ba394c167168e 0x17823c8c26505d2)) (q (w 0x21640b38b470e52 0x1afc39e87710f22 0x2d1c2cd85a10e82 0x17542e886eb0e7e) (w 0x182c0e481550bd6 0x55639d81670b0a 0x3d220e4c21117b5 0x2047b647298802))) (q (q (w 0x1e461fe8f008ee3 0x1dea3cdc1cf0bc9 0x9a433c87571686 0xb8c3d6c26504ce) (w 0x25c01d80568f7f 0x1f3e01687cd812a 0x2043a78e0f1799 0x23123e9c6f5035a)) (q (w 0x1f6600481131442 0xbac0c8825316d5 0xff44a947db85da 0x29c05080ea8fd7) (w 0x2d0c13d87b90782 0x135c17e82fb0062 0x28606780ea8063 0x3592075c5a51449)))) (q (q (q (w 0x82c50043c197f2 0x202e2c880808fff 0x26543f348278c12 0x20a628989668fcf) (w 0x234241cc515142d 0x20fe011860905a2 0x216649a8c0b0e79 0x182233fc67f0d81)) (q (w 0x16243bc45878b0e 0x3ca430886ea8ef3 0x16f4792485f928e 0x227c1cf842690c3) (w 0x36ec3bd8a03079e 0x844af44278a26 0x43c085886f8fc2 0x20240d684431722))) (q (q (w 0x180c087886e90eb 0x21d44778c75035a 0x180e03e88090a3a 0x4dc024801f0fc1) (w 0x21be03e81ad0f96 0x21bc0f9804b1261 0x1f2a437c07d0a3a 0x21bc43ac07d13a6)) (q (w 0x6b42fc87e090df 0x21bc0f7804b03e2 0x31d443a807d0a3a 0x1ada2fccd970c06) (w 0x17e40d682d718ea 0x180e55181348bf3 0x125a35bce6b1871 0x44441845f98bf2)))))) (q (q (q (q (q (w 0x20264de880890df 0x147410980870f95 0xdec1a1837890f3 0x22462b986c290f7) (w 0x22a66fb860f1a19 0x388a455c19505dd 0x184432e48ad8afe 0x85417748bd8ca6)) (q (w 0x23661a385e491ab 0x113c4098ec50519 0xdbc09c428d8602 0x23de22b8b7891c3) (w 0x18c447ec07b0615 0xc0412b829d0226 0x2b1a492c583162a 0x24c65b189f70792))) (q (q (w 0xf4c2ed8b151175 0x23e450449359c1e 0x2d8c4fb893117de 0x24c67078cc1126a) (w 0x255c4928b891411 0x2a492c5170b06 0x18c403d89b70daa 0x16041e489a51116)) (q (w 0x145c6608b63124a 0xf4c22b89248017 0x383c66089310016 0x222e1088b6a8017) (w 0x176c2eb8333160a 0x2b1a199c517130e 0xd5c19984130eb2 0x16d42be857f007e)))) (q (q (q (w 0x2c2cf85bd0b6e 0x2e28b8e0f1982 0x31646148b0f00b1 0x2b1c1e281a90316) (w 0x178c660859f06c2 0x8442a38b390bbe 0x310202cc51709a6 0xfc5ce81a9852a)) (q (w 0x151c02c835712ae 0x2d845b5821109a6 0x16f428b8b4f0bc6 0x151c27a888a8667) (w 0x3d7c2688517135e 0x5144c384450bd6 0x113c39f845b0d26 0x3ad22bec5bd1d4e))) (q (q (w 0x3adc13983050d62 0x171c01f85cf122a 0x113c39f85bd14be 0x261c26886df0afe) (w 0x171c1fd8d5e8b8f 0x1a4c0a284450e9e 0x3a9c227873f08b6 0x383c199857d0b7a)) (q (w 0xd9421f43338016 0x9640bd829503e2 0x84428b81970392 0xcf403d86d48393) (w 0xd96611843f0c62 0xd9476a81c90b4d 0x145c10881a90926 0x2dac1998b631982))))) (q (q (q (q (w 0x383c00585e30572 0xadc00585e28353 0x3792005ce0f0352 0x145c15b82b91116) (w 0x313412088ba8353 0x6c42a38957067a 0x2dac5a8821109aa 0x114c4c384570a2e)) (q (w 0x383c00581a9119a 0x23e427541c98666 0x3304626863112e6 0x2c0d48c170362) (w 0x56a1b2ce0f0a2e 0xcf414e823711fa 0x305c0d88365086a 0x6a44c384570a2e))) (q (q (w 0x2e0e48e0f0016 0x7d410a89691d4d 0x17ec2f586df0016 0x2e19980350eae) (w 0x1a740d4cbb30481 0x288459581c98096 0xcce4a881111646 0x10f421f8a210391)) (q (w 0xa5446681b48393 0x317214ac1c9022a 0x9345a8436582d6 0xa541b285e317a6) (w 0x3a9a14ace0f0016 0xa5415282b50c46 0x1b7c2fd8e0f0bd6 0x187214ac757006a)))) (q (q (q (w 0x18340a881b51546 0x379446681111872 0xa560058e0f052a 0x2c1461c84f502a1) (w 0x18344c38de50b3e 0x383c00582950666 0x2d0c20a88f6852b 0x13ae2de8b8f007e)) (q (w 0x15f600583331c1d 0x1f6419e804b1655 0xe3c5f684da8b8f 0x28b426484430b8e) (w 0x169e30684930b4e 0x30e44cd82dd1d4d 0x10c47358631164a 0x2f9c4d483070676))) (q (q (w 0x44422b85a70bd6 0x261c22985fb061e 0xa540fa8e0f0afa 0x399c46f42dd8016) (w 0xb743ec85c71656 0x383c30681110b4e 0x261c22b800b052a 0x1ada16ec57d08a6)) (q (w 0x171c02f8ed90bba 0xb742cf8a2d0886 0x18342be845708a6 0x2c70782950222) (w 0x134459f809a80bf 0x19e472d87c48137 0x357c23c84031ca2 0x1d5c39f80350bd6))))))))) (q (q (q (q (q (q (q (q (w 0x171c5c88a2d0136 0x115c4c38453089e 0x1f643a78333088a 0x44402f800b0a2a) (w 0x454318400b9c1e 0x34241b284fa80bf 0x6d40b582408137 0xa5600280030d3a)) (q (w 0x2cac14a80770269 0xb760028e0f0222 0x2caa199c93b0bcd 0xa560028111052a) (w 0x12c569848f0545 0x113c21e843f1512 0x176c350457d822a 0x32ec1208b6b17a6))) (q (q (w 0x115c4c3809b167e 0x2cac0d781510392 0x238422141c98012 0x1a743ec80a51442) (w 0xb7470781c90c62 0x17a0e4c00b03a6 0xae45b5405f8226 0x16d62da84d70bc2)) (q (w 0x173c2ed839d17bd 0x19e21cec1fb0bf6 0x994133839d1686 0x3adc04d85b516fa) (w 0x8dc3fb89a517ee 0x1a743ec8a210b3a 0xd400587530c1a 0x17c0e486df03a6)))) (q (q (q (w 0xe7616e86311c1e 0x16d64c38a8915cd 0xa8615c81af0541 0x383c02f81c90c19) (w 0x13a448641c985ba 0x13ec0e48cbb0b3e 0x16d417d82dd00be 0x726707800b073a)) (q (w 0x7240b582410541 0xb7402f839d0012 0x1d4c16c87371c1e 0x18320e4c0350016) (w 0x1ebc30085b911c2 0x31343ec8237145e 0x18c40da8e6b181e 0xad414e8b2503a6))) (q (q (w 0xb7402f81c90e12 0x175c1e042a19c1e 0x12c0d7843f1932 0x2c9414e82a10012) (w 0x2c0e48709056a 0x72670782dd00be 0xc3c16e805f1845 0xa8670785fb0392)) (q (w 0xa8c30681e911dd 0x2b42fd81c9061e 0x17c1508631087a 0xd8a0f4ce0f05ba) (w 0x16742db8eb70636 0x1d4c2fb8b8f03d2 0x384421f83350016 0x34fc1db85831daa))))) (q (q (q (q (w 0xa84318843d015a 0x7a670782dd00be 0xc439f8a8b1d69 0x7a43fb8301051a) (w 0xedc1d685830dbe 0x34fc5b58ed51c22 0x10f4056829d0572 0xb7402f82a10c62)) (q (w 0x3b3c2ef40319c1e 0x3b54005803115a6 0xb7415086311c1e 0x357c4248bac8063) (w 0x111431880350e9e 0xa840188e11089e 0x282a0f4ce0f05ba 0x246475a8905193e))) (q (q (w 0x18344cd8915122e 0x34cc462851d060e 0x1cfc0f483d90776 0xc422b8987089e) (w 0x2c3a985f50bd6 0x17ec0e4830f00be 0xb7415086311c1e 0x2c941d3829c8063)) (q (w 0xc3c01881e9856a 0x17ec16e805f0392 0x333a005c00b1c1e 0x99c31740318b3a) (w 0x3a9c15285fb0bd6 0x383c15d868f056a 0x17e00585d10db6 0x2c8c51084e91d65)))) (q (q (q (w 0x726088829512a2 0x27ec0a288070e75 0xa942fd875104d2 0xaec34782b51d4e) (w 0x17c33a86db1c1e 0x20b2146c00b0ba2 0x2f405042a18b3e 0x176c2da8ed50d52)) (q (w 0x33045b884d70336 0x10543dc8d330542 0x353c13d82bb0b3e 0x3a5a050c2b70572) (w 0x3304306874d0a3a 0xaec34781450bd6 0x2c2e882b51d4e 0x15c037419b9c1e))) (q (q (w 0x2de4107802d1db2 0x11141be86570e42 0x3c0423d8929134e 0xae46a785eb0e9a) (w 0xaec3478145056e 0x19d405082b51d4e 0x383c00585d100be 0x176402c4057851a)) (q (w 0x13ac6f2854306ae 0x182c02b84d30422 0xadc15c8d4f0336 0x174402f86751c1e) (w 0x72202bc28d0016 0x44459540598bb6 0x1ee41ab81510fb2 0xa3413d84d309d6)))))) (q (q (q (q (q (w 0x383c15b82b91a9e 0x174402f867500ae 0x19043a6406f8016 0x51402b830f00de) (w 0x3a9c15285fb0bd6 0x383c15d868f056a 0x1cea02bc00b0ba2 0x19d4146805702be)) (q (w 0x15e00585d100be 0xfca037c5eb0c45 0x32c0b040a18862 0x1aa20a8c139108a) (w 0x308c0a880771092 0xadc15c8d4f0222 0x2c2e8805f0cea 0x107c32b41519c1e))) (q (q (w 0x1a3c0a281410e76 0x1b6c152806e8337 0x17c33a819b0bf6 0x383c15d82b51d4e) (w 0x722037c00b0ba2 0x383c15b8151130e 0x135c02c85ce8337 0x1bc3a8827b0336)) (q (w 0x19d402b83fb02a2 0xadc15c8d4f00be 0x15e00585d11c1e 0x22ea02cc1111c1d) (w 0x39da02fce0f00ae 0x120c40183cf1dae 0x54628a837280df 0x2a6414a88f91871)))) (q (q (q (w 0xc02c80571c1e 0x26c2f8419b800a 0x1e418581c9853a 0x16470780050336) (w 0x66e4c3845700ae 0x3b643548d210271 0x174402c80571c1e 0x28213dc19b0016)) (q (w 0x339475080a18f06 0x2843b2428d8a3a 0x28840e440a1860e 0x28430585151342) (w 0x2864c3845712ba 0xa5628a8d210391 0x1d9419d8d210d51 0xc1c14680a1052a))) (q (q (w 0x1644ae8e0f04f6 0x17444c3845700ae 0x1aa2050c19b0016 0x2840cd80d100e6) (w 0x1d3213dc00b0ba2 0x18c0a886570c72 0x1644ae85fb0676 0x5d4050805b00ae)) (q (w 0x18e00585d10db6 0x2c0c2cf8997053d 0x61475b80630d52 0x383c24985fb061e) (w 0x66c02b805912ba 0x17444c383070142 0x28403e827b0016 0x2c14475874c80c7))))) (q (q (q (q (w 0x39ac0da81c306de 0x17dc14f8c4d033e 0xc3c02d898700ae 0x383c76c86a900fa) (w 0x1640cd80a100c6 0x18e2fd800b0ba2 0x308c14e8a470d51 0x66c03187d90143)) (q (w 0x2c2e8805700b2 0x5d435141519c1e 0x171c4868afb1d6e 0x32644c386a908ae) (w 0x17c120816b17f2 0x284187849302a2 0x15c02c819b00c6 0x174436d85fb1c1e))) (q (q (w 0x2cfc5b9427b8016 0x298c13d87510b3e 0x91c64c85c7121a 0x17c1208bf902d6) (w 0x18c05081510d52 0x174470784570336 0x17e02c80570016 0x10f414e80ad0351)) (q (w 0x15c707805900be 0xa7435e843c80bf 0x93445d40638222 0x15c40080630143) (w 0x2c2e8805f0e0a 0x80c75b40639c1e 0x16f42d3830f15f6 0x35940fa85311bba)))) (q (q (q (w 0x8dc1268cb70392 0x2c9414e88e3033e 0x15c24985fb00b2 0x383c02f87050db6) (w 0x18c229898708ae 0x378a0a8c00b0ba2 0x39a46308edb09aa 0x97204dc5d70136)) (q (w 0x39ac0ba8a2f04ca 0x7a475b830f036a 0x26c61e89e91682 0x9040048c4d067a) (w 0x17d42fd829d045e 0x261c22b86db0926 0x5445a8806308a6 0x174402f870500ae))) (q (q (w 0x2e02c8e0f0016 0x22d202bc3fd0ea1 0x3a2c374405987fa 0x17e2d4800107fa) (w 0x18e2fd89ef044d 0x261a04dc5f507bd 0x66e5b08151899a 0x159a0d4c2bf1c65)) (q (w 0x19220e4c579076a 0x101427c41e99d3e 0x89e0058579076a 0x387411bc90702c1) (w 0x16c413282691d3a 0x2a1c07e856d049b 0x24bc1a685e514de 0x1e041808ccb1776))))))) (q (q (q (q (q (q (w 0x17d42f58e1f044e 0xfec4ef8e270016 0x89e22787b70906 0x120c11387e51025) (w 0x1f02113c00b089e 0x13ec1808c8b113e 0x7245b0834d092a 0x166c4358573102e)) (q (w 0x168c27c427b8016 0x2c2bc83b50392 0x39545e18e1c8393 0x7a40a681491d3a) (w 0xd342f18ad302e2 0x1564306428d892a 0x2c1c7852f13ee 0x395214ac34d0602))) (q (q (w 0x3a74461814b1632 0x13ec0e786990fe6 0xa342bd85d9052a 0xd3418083270656) (w 0x2c62146ce8d0016 0x255472a429584ea 0x387416282950bd6 0xa56180832b064e)) (q (w 0xff414a87771d39 0x17ac1808d890132 0x3a34713800b0bea 0x177c2b685e51362) (w 0x23d4087824c852b 0x17ac4aa8e550bea 0x3a341fe8e1f1c4e 0x2eec21f80991c3e)))) (q (q (q (w 0x15b414a83431996 0x2c14685e50bbe 0x1b1c752424d9c3e 0x93214accff051b) (w 0x936113827b0392 0xa8634185d50d1d 0x395414acc2b0529 0xb760a181e9027e)) (q (w 0xb74150845b0499 0xb9a126c2271d1a 0x4aa183c21f04ea 0x73c1ea809701be) (w 0x15ec1838e0d0432 0x2c16285e50bc6 0x149419e41cf88b6 0x8a2029c053009e))) (q (q (w 0x83c111806500c2 0xb40298097011e 0x23d408181251c1a 0x2c58981cf01fa) (w 0x73e16e82a108b6 0x3f466c80d90265 0x3a741628a290fe6 0x116c0e781e9029a)) (q (w 0x271206cc2dd0542 0x28a42f18db904a6 0x39540a58e9d058a 0xb74150845b01b2) (w 0x200c74640d98016 0x340206cc24d01b2 0x6455181590f96 0xa8c09981350086))))) (q (q (q (q (w 0x36445d82b90222 0x73e36386a881b3 0x31ea107cc2b19fe 0x1194011422386ae) (w 0x9362d28f388453 0xfa026c5730099 0x147441e403f8b7a 0xc6e28b84408617)) (q (w 0x29a2195c8610045 0x115c5b1436385fe 0xdce30b864086df 0x2052033c51b00cd) (w 0xb5c101439d8a2a 0xe9e28c87988407 0x23b21dbc51b0859 0xd4476743c1835a))) (q (q (w 0xf3e2d28f5a86a3 0x24e2216ca2b0bf1 0x143c4ad44418b46 0x135e28b8bd888cb) (w 0x35d2274c1ad1d8d 0x6b438d44eb8b16 0xf862c883e08a5f 0x3ac2298c5950e69)) (q (w 0x166c25445598a2a 0x169e28b8d1c8953 0x337a08fc0cd023d 0x84412c42d185a2) (w 0x136e28c84da84b3 0x2ea22d8c1f505dd 0x186429145b58b36 0xde0b380368a47)))) (q (q (q (w 0x18022dbc0231bfd 0x8c23b45b98572 0x2ce2cd80b288ef 0x6ca2e3c6130c11) (w 0x74c30341b3835a 0x17462d18ea28b9f 0x1de221cc59b0871 0x169459d45e78c1e)) (q (w 0x119616b84648be3 0x3b5a01bc209006d 0x23442db420988fe 0xda62cf836888ff) (w 0x12422dbc16b0b71 0x1a2dcc3f9062e 0x13e2300c27504de 0x184e1d688b70ada))) (q (q (w 0x2a30bc0cb18c5 0x1254240461996b6 0xfec166844f0bbe 0x17d463481f107be) (w 0x1362240c3d90016 0x78419e819d05f6 0x3304591860d0a3a 0x176c3c48ad719d2)) (q (w 0x12020f0c1b10572 0xa040f084f9075a 0xa8c69f83d90016 0x7c05f829d056a) (w 0x1832009c1390026 0x7862cd886b1b32 0xa7415c800b0026 0xf6406a82a30362)))))) (q (q (q (q (q (w 0x1df427c40138272 0xf6409c8013014e 0xa8c15c81b103c2 0x2312009c29d0016) (w 0x4c03e8077093e 0x44415181b10016 0xa8c15c83a48027 0xf6400981111176)) (q (w 0x22ec15c86028027 0x139a0f0c1110546 0x185c0ac80c7077e 0x44415181e10362) (w 0x24f2009c0130016 0xd220f0c5fb0bd6 0x116c47a812700a6 0x7a2029c16701fa))) (q (q (w 0x27e43e781278e56 0xc3c0b38e1f1006 0x1092140c5fb1832 0x39c1408227064e) (w 0x7240658e2701b2 0x7842148053017a 0x9a40e4800501b2 0x1a62029ce271c3e)) (q (w 0x39405e845b0f36 0x383421480cb000a 0xf6406c805304fe 0x387c13481c905b2) (w 0x17a029c0131c4e 0x392a0f0c3fb138e 0xb8c18782051892 0xac0f48e0d0e56)))) (q (q (q (w 0x17ac0298015004e 0x9a400280d90bf6 0x14e0098e1f1c4e 0x15ec2fd85eb0665) (w 0x2b3a140c9870016 0xc3c6128c69045a 0xa041a3843f16fa 0x261c1808b391c96)) (q (w 0x1416c80d90bf6 0x5a471382690196 0x5ac0db800b0af6 0x2aac726422d8006) (w 0x7842fa83dd060a 0x2f9c70c800b07b2 0xa0617d816b09f6 0x11142278f011d19))) (q (q (w 0x2c2bd85eb0bbe 0x13e41d6822d0502 0x7240f080530af6 0xf6406c800b1c3e) (w 0x108c52f40538026 0x38620e4c573163e 0x115c1cd827b1dd2 0x3645be82650aa6)) (q (w 0x33a418780050006 0x12440e48e4b0bf6 0x166c2b9856710d6 0x66c69541c98016) (w 0xfec572887116da 0x12440af8e8d0392 0x14c2cd886b0ae6 0x3952029c0130016))))) (q (q (q (q (w 0xeb4713815f9516 0x66c7768e8c8337 0x17ac2cd85730ace 0x99c06c800b0bf6) (w 0x4c71380531caa 0x17ac30983de8337 0x99c060800b0bea 0x283c70f8e271caa)) (q (w 0xf6402980130336 0xe601c862080a7 0x1aa20cdc69b0fc2 0x66c2ea86ab0072) (w 0x7dc5b281e88073 0x4c20cdc5fb0402 0xa8408288f5008a 0x41615382ad0fc2))) (q (q (w 0x7263a185d50dd9 0x1b9204dc3fd0135 0xe20f0c7150baa 0xb7c17181bb0336) (w 0x7840e485fb0bd6 0xe408282de8073 0x26c05f80c3018a 0x17ec2f583ad077e)) (q (w 0x13e201cc2690016 0x17d41fe80390a5a 0x14c1ec80d90016 0x4c7138e1f04d2) (w 0x3a3411388028073 0xe600980390137 0x10745a1815f1d19 0xeac17d84cd10e2)))) (q (q (q (w 0xeb41df815d021e 0x21ac2b985670922 0x2c02980390b36 0x374a01cc0131c4e) (w 0x15cc724849116c2 0x389a029c00b10d6 0x14b2061c0131516 0x17d470f84f904d6)) (q (w 0xffc71383d90016 0x166c3dd40c5875a 0x30c1d680c5020b 0x154a061c0130016) (w 0x2c13c805308ae 0x9d41378e0c80a7 0x8844948e4a818b 0x57e17582ef1c3a))) (q (q (w 0x2214222847d1c95 0xff40af80c50fe6 0xa540f480531c3e 0x3a7406c80c31caa) (w 0x4c04d80130072 0xae415b8d2a8027 0x14e28c89f68073 0x27dc0ab801b0f05)) (q (w 0xc8c17d843b1b4e 0x15ac2488053097a 0xc8c19682fb0016 0x113c78087408137) (w 0x3642f5809b088a 0xfec0058579020a 0xe601c85e28187 0x572062c31702b9)))))))) (q (q (q (q (q (q (w 0x2fdc4c483390146 0xfd4248830d0f7a 0xee460f8a350ff2 0x4c04c85a30ba2) (w 0x42c06240d98016 0x168c72c8d8707f2 0x13d45e940c58772 0x147453c415f8bca)) (q (w 0x6ee142884c8337 0xee42b386b31175 0x2c00980990b46 0x26c79e85e48393) (w 0xee406c85d11996 0x2c00980990b46 0x28c069815c8137 0x7de2ed843b087a))) (q (q (w 0xee466588d900a5 0x3a341b38e5480a7 0x14c22b844f0ee6 0x183425783f903ee) (w 0xfec2b681c91c4e 0x307c06c85670922 0x2642d185f50772 0x26a029c00b0026)) (q (w 0x159c06c80c3130e 0xee40828e1f0b46 0x1acc00580130132 0xee408285671c3e) (w 0x2c00980990b46 0x393c5fd405380a6 0x131445983110006 0x31fc21f409b830a)))) (q (q (q (w 0x772061c44f0c3e 0x70c44d40d980ba 0x19743078658820b 0x13841cc8b008393) (w 0x13dc26e41f79006 0x89e15f8b808403 0x8b610389b505d9 0x1b0a05dc03b0175)) (q (w 0xb0c22e82ed0b06 0x183c37b427b8fe6 0x17432c42818de6 0xa9e7888566852b) (w 0x12a2156ce910dd5 0x3c5432a430d8aea 0x205c0e68a008667 0x1b321d5c86b1b72))) (q (q (w 0x9a43aa43d98e5a 0x34ba1eec6dd0e0e 0x1bba1ffc1670c4e 0x205a212c6cd0b2e) (w 0x302a214cdb9039a 0x19b21adc35b0d5e 0x178a21dc6d306ea 0x8443ff447d9c42)) (q (w 0x127e2778a448903 0x12a621f894f0885 0x1f72257c33b1705 0x300a25ec10f0216) (w 0x4dc08884bd021e 0x136603e851d026a 0x1b7a26ec50b1b85 0x345a273c6cd0ba6))))) (q (q (q (q (w 0x3a747468e55198e 0x113c43884230822 0x1344222800b0b7a 0xf343b18b8689ef) (w 0x13de27b8986879b 0xf7c36c80c10ce5 0xee44d044fb90fe 0x166c78889ef0002)) (q (w 0x261c17d8053088a 0x113c74682a105ba 0xc944c242dd8016 0x113c2b9859b1ace) (w 0x2c4c38e5505ba 0xefc248804c85bb 0x108c438823d099a 0x13dc029842105ba))) (q (q (w 0xb7622d800b130e 0x391c13b845b0595 0x13de2ee81a10016 0x420e826500c5) (w 0x72c16340638822 0x18c16f8668858f 0x13dc16482c3058e 0x108c193841d065e)) (q (w 0x261c22285fb0bd6 0x18e16e8265054a 0x17ec2f582df1d39 0x1bfc0a08652858f) (w 0x72c193cde10d16 0x994152844f058e 0xb2443883310652 0x18c4f98e470586)))) (q (q (q (w 0x17740d0859b0ae6 0x18e16e800b130e 0x18c6b3832d1095 0x1bea031c00b130e) (w 0x2a2a0d0c70706fe 0x9c07341cb875a 0xd1c5dd823c858f 0x28044f988171686)) (q (w 0x18c21480531766 0xb76005859b0ae6 0x12441a688030b69 0xcb426984cf15ce) (w 0x27cc5b388171ace 0x10a40298bb31402 0x2c2cd857300c6 0x2c4c16542dd85ba))) (q (q (w 0x280416e82770f56 0x36e421480531766 0x1d1a031c0630016 0x1822165c72306ba) (w 0x5fc0f942dd8016 0x134e00585868663 0x2a8467a87d108bd 0x1bcc27f86f088bf)) (q (w 0x14b62278bd689ef 0x154e2d185830bc1 0x3b6076825101cd 0xbe10f802f0f99) (w 0x1fc22c1c4f51201 0x15cc4f94587899a 0x17ee11081968ba3 0x17c2309c2c51389)))))) (q (q (w 0x1dfc3f48379008a 0x1460e45f18b4a 0xa7c11c83448c2f 0x9c464b429d853a) (w 0x2c11c80528c3b 0x32e41a68a028c3f 0x17441278e468c43 0xfd2317cdb91096)) (w 0x204c3b10812 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,1982587),(6,98967590600851),(7,657604719695413264),(9,11946385495),(17,1572993),(18,7453178230496528367648),(20,16577323062),(23,524949448326762068645235622033),(24,1121523315976298665),(26,16241279009),(27,71937543406702542388838534),(28,1099003118413635752),(31,136905372663886),(38,136905506963666),(41,1458299),(42,549504033309073455),(43,1116950988214444119),(44,4464643554371925893176),(47,8265105217604973174873),(49,16711630971),(51,1040428282691068039),(52,864758206584176702),(55,134706416591068),(64,16241320050),(65,16241279039),(67,1071953480082743435),(68,1080969473349263407),(69,14362001441),(72,132506252411092),(76,1753174),(77,609138438938087859467591475374),(78,4501550554418812665918),(80,134702792401077),(88,1103501218603802792),(89,9187573055923932250281),(92,4722915986902752960559),(93,465519862226156918735029526667),(97,9150675055379383771290),(98,1094501718279512214),(108,33248374904214966652682257),(109,534852967607865303783185719431),(110,65591900248762061748813964),(117,1040450275608486038),(118,972877035583225992),(127,65591937160266257146192015),(129,990887036314665105),(130,614091106047866501526417924264),(140,8928800659505587011643),(141,121508115734677),(143,65289927305010855409819782),(145,8117274542246364078220),(146,990891434361176217),(147,460557220482111602338044436512),(148,66497856869826268782346380),(168,136904835915997),(169,4888650044064973364520012540666022),(170,135804719833184),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,8892321538812669214894),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,16175079640),(184,132505379938449),(185,576523981604839483),(188,8781442908838773768327),(192,95668787273862),(193,85221413273654),(194,8523413693780991524998),(198,1085491220020134095),(203,1085494517749383337),(205,133605092876463),(208,8855365002463449587776),(209,1121528813870317737),(210,851243555451494426),(212,133606770483381),(214,516155),(217,71937912323549274286022711),(218,95669055742090),(219,102266125508746),(220,113809252540462),(221,9150454358104304099480),(224,1008911879848984609),(228,1117024658647949328),(229,950312853528043545),(231,80274080710762),(232,8707655931444491026493),(235,9076888082933775646886),(237,1035860353109843982),(240,12483256387),(241,864774697177841687),(243,12483674175),(244,102264246067216),(245,609131486839636622279615561863),(251,1085491220020142286),(252,13691846803),(255,1040445325121503367),(256,614091104940949280307501441192),(257,463901001410535466),(260,1089994819446169809),(263,10268844138),(273,16107036751),(275,133605428306101),(276,133049564938337),(278,1071962825931726990),(280,136352327991353),(282,1085498367919227056),(283,6789163013234316427402),(286,102266662445202),(287,133053390684339),(288,133052988022930),(289,14094540954),(293,1116995522328051832),(294,1040455773166362759),(300,72846304045474638944657577),(301,9187573055373639614641),(310,4243043903368260198426),(317,74962330121226302835294381),(320,1117024661466521658),(322,136351858401432),(324,136905305268403),(325,549472143847866410),(326,837749804771623035),(327,549472143847800858),(328,549471593488007194),(329,9187573055372968550579),(330,8855085735304879267855),(332,123709823811729),(334,1094480824941109402),(336,102265051373596),(339,74357941011897835161329815),(340,1085494517279621265),(342,8265006138415116664865),(343,128108608479399),(345,14362271850),(355,7969682573058819367047),(357,72544035606954758604718094),(358,1117015867252736089),(360,74958714054896727640891424),(361,16040927459),(362,8781717634463827353766),(365,995357646566055968),(366,1089941486487584830),(368,4722659249833994739744),(380,14942313105852063088706),(387,869298093518168209),(389,113811266068650),(390,75264598429080764441837767),(391,11677450286),(393,1108003719726096519),(394,14563532854),(397,1094507216642728117),(398,576525631207882811),(402,133606300901577),(403,1008911880117420065),(405,1085490669324083278),(408,8781690606818346254471),(409,126453501845520),(415,15101264017),(416,4501523500381562552346),(418,106115490021547),(420,111611974123661),(424,133056813514957),(425,576523981403512891),(426,12886327342),(428,495439944778072134),(429,554659402592731777021990486030),(430,463918595744325646),(431,495439394686681102),(432,1099010814995218638),(433,133606770745557),(434,133053457735850),(435,36574359997414816983998489),(436,75264635367604908268863694),(437,9187586552975496487082),(438,9150548901257127247934),(439,136355684163789),(441,508942496047685664),(442,4169256924873861890073),(443,1071980420332642446),(453,16711950551),(454,132506251927705),(459,1121531562716274869),(461,4169401058206027358240),(462,1085495068646301872),(463,132506252378321),(466,7895990184452327424152),(467,1040445325188653191),(469,9187573047676387098792),(475,9076843046387410395305),(480,481917598876090382),(481,921064265893571236389594759218),(486,8892402627797499715784),(487,8523368657784717566090),(490,869295894763380881),(491,4464404833902378016800),(492,1116998273186873401),(493,13892788359),(494,1117024661869035577),(495,531473140380483606),(496,517962341498273814),(497,64877025058838),(498,123709286916303),(500,118207634554904),(503,1695883),(507,1108004270018519175),(511,7121289991997915209881),(516,9076892577186345853078),(521,1089992070465749194),(523,75264709114048804916887704),(527,15100747921),(528,136905305325749),(530,126456320417850),(531,75264524642103368145567896),(532,136905506914477),(534,463919145969770518),(535,614092616688564651548300476566),(540,1121529913448865973),(541,62265288029301453409869856),(544,8966131047950527881366),(559,123709487816849),(561,136356018790454),(562,463901001343385614),(565,510089329938044392780948045871),(566,4501537040870077489214),(567,8892199941622327533721),(569,576514084792107088),(570,134703127953589),(571,39881018525341956125309573114901495870),(572,576514084792041504),(573,576514084523606048),(574,9150684059828248445048),(575,1116998268892332096),(576,1085466478256726191),(582,13282155690358707970088),(583,136355885244595),(584,1884387),(585,1982691),(586,15906513073),(587,516150),(588,1040449725516693654),(589,6161892629037869097010),(591,8744265651027836411951),(592,35667554925223303713710118),(593,8596646656944328073263),(596,1089988771125084306),(597,8781587041620982112423),(598,15637995687),(599,113812876533899),(600,134704738697416),(601,86321730207798),(605,136904298954897),(606,105563519238208),(607,71939572733228474483179691),(610,1040455773166624934),(617,8928800658955898306622),(619,8892380108696830992554),(620,113812339810368),(621,70126220951338424833982641),(622,4722915986902551584815),(623,9150666051479267893455),(624,132506252443860),(627,133053390217270),(628,3947959048583220944910),(629,4501550550019692224574),(632,16711950481),(635,131953878491194),(636,9150684072474041794738),(637,69518842969512725629780047),(657,2474746159650508610282520186388512),(658,13892796561),(659,8781686103768810471592),(661,4722875446807511826479),(662,15100944557),(663,549504033107746875),(664,4722915978654872363070),(665,74357535124984718876623054),(666,846779546363895976),(669,132504104689839),(678,123709823754385),(679,1843387),(681,74962514570647145138323636),(682,4058639516323945988113),(684,9150670554527864299720),(695,16108011631),(696,136904835883177),(702,1117024664084242571),(705,1085494517749588141),(707,1121524415823880413),(711,136355684073591),(723,8892267494516890919078),(725,299617459219596615550576746528),(726,4722915986902551609391),(727,8892402629994643587241),(728,12953518129),(730,616567590146598210915469172888),(731,1117025761045717165),(732,9076820519592106573959),(734,16712081601),(739,4501550554418610970686),(743,516143),(744,1121531563454693545),(755,549505682576826430),(760,71939609635728220680216774),(764,639039),(765,1085494517749522601),(767,1040449725315334286),(768,869296444452053127),(769,95669055742106),(771,1425471),(772,576527830432464958),(777,1116998822540845208),(779,74357904059865642707370131),(780,16712056955),(781,14351864145614343323654),(782,136902151200949),(783,12550840443),(784,1121528813870227632),(785,38690090632502035968614432),(786,133054732320879),(787,869297544836251801),(788,1035908187906162790),(789,14765154446),(790,8265010638717283205166),(791,9187586567821118341292),(792,1089951383434608754),(793,1080944184179867760),(794,1286294),(798,702641815480746012),(799,7932942210597533524001),(801,131954348826803),(802,990910129817370828),(808,118211661430963),(813,12349448321),(816,684627416971264024),(823,851247403742085146),(830,1116972981198831736),(831,8264925057129149480993),(836,1112516666813104294),(843,1089941486756053102),(846,842270998531358858),(847,508960090112598033),(850,113809789468807),(851,614091403999172342835942637630),(852,80273610948714),(854,544971292731129894),(856,436896997308817433),(863,9150670558927454077101),(865,134156526256305),(866,1163403),(867,1187979),(894,11745452171),(896,12953542832),(909,549504033107746878),(911,126457662595150),(916,4464643538427195088921),(941,8264925050529462878257),(942,13825335343),(943,508960089509019718),(944,131956832059503),(945,14832836817),(947,544997684231815238),(948,9076870067984033980582),(949,131956831797359),(950,126458267328631),(951,35667370426252419142180911),(952,73144735002669766719029295),(954,72846304045475188767580299),(957,1121528813870317752),(960,119311240405195),(962,116562259992721),(963,113809990819886),(965,8966090515553747280019),(966,4464621008333423632416),(967,4722915986902954401854),(968,4722911471757045719072),(969,1108003719524958361),(970,12482781247),(971,136354878636151),(974,16644751479),(975,16644882551),(976,120959836217483),(977,1112522713657090177),(978,1094477525801844870),(979,1108003719860527254),(980,1108019114164330709),(981,102266997989522),(982,599235825318070393513273925687),(983,16375980203),(984,121508920557632),(985,990898031430942860),(986,6530642832140206948390),(987,15101296794),(990,8966158070098450612428),(991,329433378858583189892614528350620163112992),(993,15973802199),(994,14429659278),(995,14429667481),(996,13892821137),(997,13892968602),(1000,123709622509772),(1001,1089973372995911793),(1002,4722659249834732945440),(1003,132504104665257),(1004,113262248444051),(1005,9039994573342993907826),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,837755852756664378),(1011,16711950543),(1012,1040449725382910154),(1013,4464621025927757422624),(1014,15101190297),(1015,123709890855112),(1016,15101305032),(1017,14765531309),(1018,9076766473647597731975),(1020,133605160050886),(1021,1843354),(1022,16040878279),(1025,1843408),(1026,1080959577744744497),(1028,512568233474929876468153114646),(1029,16241320023),(1030,46548403833107027887276074),(1031,12953493680),(1032,118211392782471),(1033,136904298930380),(1035,136905507045596),(1036,14429921343),(1037,134155184251085),(1038,15101264077),(1039,136353267245134),(1040,80273610948662),(1041,106114617548957),(1042,12953444525),(1043,8928800659505318387774),(1044,9187586566722344992934),(1045,1117015867252219958),(1047,1117015865775882297),(1048,113811198787734),(1049,13892821131),(1050,13893066891),(1051,123705326420022),(1052,132505044304011),(1053,12416393279),(1055,864758206584176687),(1056,123709622001783),(1057,11745312907),(1059,10537345171),(1060,12550611091),(1063,106115422896282),(1064,12550586510),(1065,135803578810507),(1066,864771402401169472),(1067,4243233079294842822703),(1068,1080987069696835665),(1069,96217603424395),(1070,1035951066040360999),(1071,9150593969142727974955),(1073,136352327721024),(1074,136354475204704),(1075,16510476463),(1076,1085473625686343855),(1077,136905506963634),(1078,684625766025912344),(1079,113812004266134),(1080,136905507012824),(1081,1008911879848673313),(1082,13892968595),(1083,136355549806721),(1084,932351237483012235),(1085,1071970524526592142),(1086,136354475286582),(1088,123708951339183),(1089,132504104575133),(1090,16174817453),(1091,116009685147786),(1092,8154433764214355206280),(1094,8929061886975671803965),(1095,927847088032440384),(1096,1121529913985695921),(1097,927821796849270862),(1098,1117019166458519654),(1099,1071959527463968907),(1100,9113727496545490886798),(1102,616568497357498778649835798697),(1104,16107552879),(1105,86321931640974),(1106,123152752181295),(1107,123156980162656),(1108,9150666023438097121409),(1109,128106058154153),(1110,136905305366709),(1111,127007553347719),(1112,12483674158),(1114,4464643554371925901368),(1116,517946946456313882),(1117,12617998514),(1118,1117015862554927120),(1119,1532054),(1120,14429937817),(1122,115462546604170),(1123,8781487945385206186150),(1124,11476877451),(1125,136905372737757),(1126,1117025764669620397),(1127,14429937811),(1128,12885426239),(1129,1466515),(1130,132504104665263),(1131,977398780709625990),(1132,120960038035644),(1133,6530642832140206948366),(1134,1121528813870096557),(1138,1532046),(1139,1761427),(1140,35667554709024130031992854),(1144,62871522186868501603516555),(1145,106115355795602),(1146,1654941),(1147,133055269953741),(1148,118210050777259),(1149,12550815914),(1151,1008919573678522415),(1152,1085497268072218825),(1153,16040878255),(1155,828755250638954631),(1156,55616786497414924738887814),(1157,10335936647),(1159,135797739929686),(1160,6604465837232668205094),(1161,1116998267818156087),(1165,117657945956491),(1166,1286286),(1167,7785057472245811241030),(1168,16107815023),(1169,1013429227600077003),(1171,8781587041617827709063),(1172,508960090112655377),(1173,123155705282656),(1174,4464503913093844484121),(1175,1117016417008984216),(1177,11208343687),(1179,9113529338161618075786),(1184,113259899117592),(1185,132506252443793),(1188,1949815),(1189,4722875449006535335984),(1190,69520835262927376312942639),(1192,14765670587),(1193,508960090113040416),(1195,132505379938511),(1196,8264830478787793731680),(1197,33249260347934903093248014),(1200,8929093429219252453522),(1201,133605092835482),(1202,596759038729692485308101558416),(1205,1040449725315760270),(1206,126457662529583),(1208,1071952928111419431),(1211,8855306451275415355536),(1212,15436013655),(1214,10067493003),(1216,123709890961623),(1217,36876591447815424003498039),(1218,616568497505045712391198146712),(1219,1810632),(1220,14094516424),(1221,120958292803731),(1222,1117025764334338260),(1228,463901001410535438),(1230,702645114417717281),(1231,9187564043225576104141),(1232,9076793497994342793366),(1233,5571448169104933314598),(1236,1085485721589465289),(1238,10537255051),(1240,15839494325),(1241,1121531561642565801),(1242,1071960626908471438),(1244,932341341543014542),(1245,9076811512392784724113),(1246,7342335619424651501590),(1247,9113529338161618182286),(1248,1040449725382910157),(1249,8781686124661746294989),(1250,1116998823077904536),(1251,1843416),(1252,10335953035),(1253,8855428066609309745324),(1254,7084337934513203847201),(1258,436899747295928349),(1259,6862891440529069260833),(1260,869297544030929050),(1263,15101296841),(1264,1843401),(1266,133605160050838),(1267,1108019114164265138),(1272,16376406204),(1274,1108003719927636118),(1277,4464404833902378024992),(1278,16711999663),(1279,8892402629997260972201),(1283,1089988770118361227),(1286,1085498366912733360),(1288,1040449725517127830),(1290,8854874052928253378592),(1292,13892763793),(1294,16510755047),(1295,86321730297995),(1297,16643973226),(1299,13825335350),(1300,12953518237),(1302,8929188018558074314926),(1305,13624361099),(1306,133605160050823),(1310,963853893275631759),(1311,1008923974476578905),(1316,1121529912979284173),(1317,15906521293),(1319,9150675064176349200591),(1320,1080981022584717456),(1321,9187564043226314031272),(1322,1040450275608019079),(1323,7084252339176946802713),(1324,106115422691473),(1326,74357719596934552620490887),(1327,1121530463808970968),(1328,1044962122311327951),(1329,115462278439051),(1330,102266258841655),(1331,16309387477),(1333,614090803336724210853124178064),(1334,106115422896285),(1335,134156258123976),(1336,16309403879),(1337,1040450275608510671),(1338,1121528814205984976),(1339,1121528813870391501),(1340,16309403863),(1341,4722659247085215547417),(1343,4722915982503162921015),(1344,86322065752118),(1346,132506252443863),(1347,14765629579),(1348,120960037904523),(1349,436896998114123801),(1350,12952510513),(1351,16510673103),(1352,16175079631),(1353,134156526518481),(1354,103916332540050),(1355,119311374598343),(1356,8929188015255713890442),(1358,68010047157495888950247560),(1359,8117522241875204046988),(1362,12550643862),(1364,4722915988552020377655),(1365,16309428455),(1366,941318849084194848),(1368,8744680032228582244526),(1369,8117490733722457489582),(1370,129757137608891),(1371,8855364955184449650720),(1372,11208450182),(1373,15101198541),(1374,16510755023),(1377,74357830281905344559300776),(1382,1085497268072095913),(1384,1261591),(1385,134156526518476),(1386,14429593735),(1389,16711999695),(1390,132504104689837),(1393,1085498366912602285),(1395,1121528263376208072),(1396,136905037021384),(1398,1108003719927160967),(1399,1121523315305357481),(1400,1108004270019068057),(1401,14832697501),(1403,9150675063623774535852),(1404,12953452701),(1405,1085494518957662409),(1406,132504104698001),(1407,132504104444049),(1410,1085498367919333552),(1413,133605831139541),(1414,1108019114164052149),(1416,16309346511),(1417,133605428011155),(1419,9076838533990616080519),(1421,12013715603),(1422,134156727894231),(1423,1121529914052993224),(1425,14765605051),(1426,106115422830746),(1427,16712057063),(1429,1089973925570625682),(1430,94018647244934),(1431,1062970470889316507),(1432,132504104665233),(1433,127008090284167),(1435,609138438975003871658112303271),(1438,1085484071852146845),(1439,136903762043084),(1441,136903761952921),(1442,136902151110809),(1444,74357719524866509396623495),(1445,9187586568371948028113),(1446,5050929127934815294000939356725422),(1447,136903963140277),(1448,1089974476467503274),(1449,16711950544),(1452,75264413966151874183364782),(1453,16712098030),(1454,74357904041835846471565366),(1456,16376365229),(1459,136905506889943),(1460,9187564042676491460815),(1461,1089970077414260850),(1462,1121523315305160857),(1463,4722803379867624931353),(1467,136905641001160),(1469,120958897037493),(1470,508942495779250208),(1471,74962293209714411527741616),(1474,133606502006965),(1477,95668787273871),(1478,123709890822301),(1480,14094516411),(1481,106115422896298),(1482,16712057047),(1483,11745337483),(1488,114363102445743),(1489,4243215040154167599151),(1490,98967590600758),(1493,132502896590993),(1494,8929233021562488823895),(1495,10268860558),(1497,14765433011),(1498,14765670547),(1500,927826195768303754),(1501,14765605011),(1502,74962514606684188628893874),(1503,102814740168758),(1504,123709823770769),(1505,106114684625049),(1506,106114214731921),(1508,106115020071065),(1510,4722915986902954631230),(1512,135803042070695),(1513,846779546229653676),(1514,4501523500931586908202),(1518,837768498281513018),(1520,1085498366040187053),(1521,66498447057536491931697290),(1522,8892141388229699272872),(1524,869296444452053046),(1525,70125667476928928400097416),(1528,869293696008708231),(1529,486447590205251631),(1530,7933036814230610911367),(1531,14094499994),(1532,134706416214162),(1536,36876296263881447094837295),(1538,8265082710607321956496),(1539,1085469777194246313),(1540,837768498281513023),(1542,8265109701964690702432),(1543,98416425255046),(1544,69520872417653441661354118),(1545,9076892583233458749586),(1546,8781487944834846253198),(1548,11745304711),(1549,118209245298823),(1551,133605831139506),(1552,1094498968694898834),(1553,1089973925906169995),(1554,11745280145),(1556,1071953480082833547),(1557,1253523),(1558,1008908577555210283),(1559,4827728531292590850953033294864422),(1562,8781460923787441963176),(1564,12617998506),(1565,103366643818669),(1566,1117025764334076084),(1569,864787345521631296),(1573,7084391982655930638369),(1575,4722803382616336891921),(1576,12886425663),(1577,8486466157489234174016),(1578,102816753819818),(1579,14429692051),(1580,1071958427885191337),(1586,1008891537675518010),(1587,1121502422503882858),(1588,1099011915781652655),(1589,16510673071),(1591,837754752641056826),(1592,1013422628717961364),(1593,106115221545133),(1594,1531967),(1595,102266125508763),(1596,132505916629165),(1598,118210050777223),(1600,8929070911222122234002),(1604,136902151110825),(1605,16175194339),(1607,136905507045564),(1608,1103488024195801264),(1609,648561780674912271),(1610,8375371309099063795754),(1612,134156526256300),(1613,16107643061),(1614,6789199049178161004692),(1617,131955220668463),(1619,123709286916241),(1620,98416626581638),(1622,1071953480082710663),(1623,15839330492),(1624,1008923428546789520),(1625,71939609500598789167481001),(1626,1071958978312134825),(1628,1121528814205984944),(1631,1085491220020134100),(1632,16510754991),(1634,136905037152437),(1636,1116971876787626000),(1637,133605428486346),(1638,1117024664621359272),(1640,1085495067505451184),(1642,9150548933144977547322),(1646,1121529913046352050),(1649,35667112144808293027143702),(1650,6936818041062713122950),(1652,16309346479),(1654,1080977166776803382),(1655,67704015330998237478125615),(1656,869293696008462390),(1657,15100780698),(1658,123709488234700),(1659,576525630670594095),(1661,436884901942657053),(1662,84122774093878),(1663,10268844167),(1664,1687699),(1665,6309281904905026920462),(1666,8486371567602402451558),(1667,544988887132012576),(1669,4888650045273050160951217225130016),(1671,126456320352314),(1672,1433739),(1673,12953518261),(1674,131951798304880),(1676,7600923328665922953231),(1680,103366643605651),(1682,132505916514461),(1684,9076838540037124833385),(1685,124806650757288),(1686,98967590600871),(1688,1121502422705234089),(1689,15503909039),(1690,36876480744838482845556778),(1692,1121531561172869304),(1694,75264635327080758764904620),(1695,102816485359770),(1696,133605092581515),(1697,10201063448),(1698,74960263297668294092652576),(1699,14094123147),(1700,810742502202212376),(1701,9076897096177391354003),(1703,98967590600810),(1705,927840490828922958),(1706,1035941169227751463),(1707,132504910102716),(1708,132505379864764),(1709,15435948079),(1710,481917598943272974),(1712,4243237584543737667631),(1713,12483256435),(1715,136905507012792),(1716,8929215042904819138769),(1717,517946396499173398),(1718,136905372475561),(1721,102258205646891),(1723,1008905284121591904),(1724,47153494062834282639663137),(1725,702645114417979425),(1726,517946396499173414),(1727,71937949248595609076949127),(1728,589328978797450377202710675623),(1729,810742502202146832),(1730,1035926881885814886),(1731,133605092442262),(1732,133605092892873),(1733,133606300901530),(1734,576525630872313915),(1737,106115489980561),(1741,106115489964177),(1743,134702188298408),(1746,113812004118673),(1748,11745312913),(1749,10537279627),(1750,132504104665261),(1752,12953542813),(1753,8892199940522480361641),(1757,1121530463808970936),(1758,116010960453811),(1759,4722659249284775673885),(1761,576527830432464955),(1765,4464575972337149952047),(1766,136902151209141),(1767,7600747692134249873486),(1769,75264635322574957832405161),(1770,1121529912375124149),(1772,1013429227197423769),(1774,1085473625216540847),(1775,12685099187),(1777,8892402627796895654064),(1779,4464580493531110973495),(1781,136905372737756),(1782,15436791927),(1783,810742502202245148),(1784,1121530463137374361),(1787,1080962878159519856),(1788,9187577551823958278313),(1789,707150363447312490),(1793,1121530463943196888),(1794,1085498367650832557),(1795,98967926169768),(1796,4722659247634904195089),(1797,15436013683),(1801,133057081778349),(1802,58337533795946528882434106),(1803,106110926061674),(1804,113262180917326),(1805,124807523311784),(1807,136351925100664),(1808,1116998823144915064),(1811,12483256374),(1812,1080966172666880043),(1813,12953493657),(1814,136351925067834),(1815,8892402629995583348912),(1816,1094506663464313004),(1818,106115422855313),(1819,1080995317645164591),(1820,869297544500707496),(1822,54408008319310178454085665),(1823,12953428113),(1825,7600761203479598972961),(1826,8855139800492855271457),(1827,1121529909959033000),(1829,131953878589552),(1830,126456320450662),(1831,8523373161384681005198),(1833,8855504605810728960144),(1834,102264782938136),(1835,4868288383326301803093576500363297),(1836,133605092409483),(1838,9150512881256066572303),(1839,355820107844632593),(1840,2914864813214439653390),(1841,3800466176182080118798),(1842,4722911475606074622008),(1845,97318457401482),(1846,837753101829955608),(1847,1089973374606598168),(1848,3800421136337515962385),(1849,8264848490437457002592),(1850,8929093430319905046642),(1853,15101075629),(1854,133056342933615),(1855,1540283),(1856,15436726383),(1857,8929061900173704495227),(1858,1089994267609227360),(1859,1080966173405634672),(1860,106114617516185),(1862,123157785567328),(1863,14765645963),(1865,12550586515),(1866,1532061),(1868,47153494035810483368894497),(1869,1080966725309087856),(1870,105565599522880),(1874,837749804301860987),(1876,14094147738),(1877,9150292205975515480184),(1878,126456723005504),(1879,1035908187906162799),(1881,6899865994574729134214),(1884,13825335399),(1885,134155184251057),(1888,1108019114163789971),(1889,1008889889078911009),(1893,7637789812264853913735),(1894,932341339932147846),(1898,120960708993171),(1902,851247403742150698),(1903,3947959048583220944913),(1904,8265069192107898028065),(1906,14832787606),(1907,1008885488482263073),(1911,44131105699797613446176793),(1914,752164363649351735),(1915,69520872422157040416284806),(1917,15101264029),(1918,136902151151773),(1919,8966135552100313743546),(1920,576514084792107040),(1921,118209513709706),(1922,113262583472192),(1923,1035941176878686272),(1925,4169428061659701846030),(1926,657605269786771562),(1927,15436013674),(1928,102266997989527),(1929,131956831346800),(1931,136902151102633),(1932,123159127646304),(1933,1085494517279613073),(1934,1089974476467544234),(1935,126458870554720),(1936,1117024662808698958),(1937,136355549028458),(1939,9150593965844059193473),(1941,1117024664419311718),(1942,1035907082286850064),(1944,8965959888621007880326),(1947,118210050629785),(1949,1080990361922691111),(1951,16644980855),(1952,136353267253359),(1954,581012736281559062),(1955,4353827965996921970713),(1957,950324398467506198),(1962,75264413790486196592697516),(1963,580990743364321294),(1970,8928931279289554354290),(1972,4722915986902954262575),(1974,4722915986900672561199),(1976,1089955232597753970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568376 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c33881450cd1 0x190609e868a8c73 0x73612781cd1aed 0x2cb2127cb8d0909) (w 0x36a45d58c19018e 0x128c2a3465f984a 0x1a6e02287a08d33 0xc9c42a8023189d)) (q (w 0x113c22d80610c96 0x2434d84450f62 0xee42d18aec8d37 0x5d428784a48d43) (w 0x18be214862e894b 0x20a465c818914a5 0x3f4485891c8d47 0x1abe1fe8d068d57))) (q (q (w 0x249a073c3c501cd 0x7d40e843c58032 0x39a0e8c2e305be 0x184470b40e78796) (w 0x1d477b46b38046 0x26ec24346b78006 0x1b56363863c8d7b 0x1a3a05cc5ab0171)) (q (w 0x376424145ab89fe 0x34433e46e9890a 0x444610467d81a6 0x3166c380c50216) (w 0x304c58e85db053d 0x202376c3b9087a 0x166404c859314f2 0x43c1dc8d468e57)))) (q (q (q (w 0x1e7c2c680c50cfa 0x166404c85930102 0x34b469588288cfb 0x1cae289872a8e5b) (w 0x2984262853f0955 0x2d22255c5130622 0x13140c28b8b003e 0x1cde43d83008e6b)) (q (w 0x1d661dc84911dfd 0x15d41fa82a70b95 0x145453c42a78762 0x164c04085990132) (w 0x337405286168763 0x16141dc84911826 0x164c04085990132 0xec4395879f050e))) (q (q (w 0xa1c5b387588763 0x2042cc80990f3e 0x34450845758b26 0x1e4039815d077a) (w 0x43c0ae472b9c9e 0x31412180d301a2 0x2a5409440c58772 0x31459f4129847a)) (q (w 0x164c04085750cfa 0x12623acc5990132 0xee4610810b01a2 0x26e28c809a8933) (w 0xa1c3ac84990ae9 0x166404c85930102 0x1cde18887368eb3 0x2cfc180830d07e1))))) (q (q (q (q (w 0xfc62d18616861b 0x185e0df88dd09ad 0x41628b810509ad 0x18c2084c1090c61) (w 0x18223b2c07700e2 0x2c34b47738452 0x1dce3b9873e8eef 0x20c040822905b9)) (q (w 0xd166e6834485bb 0x1cfa128c2510241 0x183c11487570fce 0x1df67098bd28ef3) (w 0x1dfe04080830b59 0x8a436480830ee1 0x204c35347718016 0x7dc10483510ea6))) (q (q (w 0x1bc40184830bbe 0x14440418081089e 0xd5c3b8873f0016 0x232c6f543518d92) (w 0x2c3bc877e8d4f 0x142c3b947718e9e 0x20400580830e9e 0x1c943b887531522)) (q (w 0x3d921a8c6c906a2 0xd4460c8b971ee2 0x5ec10881528d93 0x14fc3a941538996) (w 0x39f427f83c50972 0x843a784930c4a 0xf161a88cad003e 0xd4431280750269)))) (q (q (q (w 0x2c940114075821a 0x6c408680750d2e 0x8a03ac00b06a2 0x28c30481b1909e) (w 0x189403a8c0f0c62 0x14fe041800b0102 0x18c405181b10eed 0x1c22392c075181e)) (q (w 0x1b7c73a87570c46 0x1d4c66081530b3a 0x14743928e7d09fe 0x339415281b10a7e) (w 0x1d43188c0f0146 0x124c01a83510106 0x13f41e240758e9e 0x854361407580ea))) (q (q (w 0xad441282ed0fb6 0x2c34b83510046 0x34cc3a4407580ea 0x82c5b541b186a2) (w 0x189427f875302a6 0xd4428d84930e9e 0x188e03e83508a7f 0x39f234bc39306ed)) (q (w 0x151c2d38625055e 0x1cca157c3510a2e 0x1b242ff86790182 0x1b7c3d68261017e) (w 0x188c1c481f102de 0x20415786251cfa 0x22341a885170106 0xabc1768708855f)))))) (q (q (q (q (q (w 0x16042f442af854a 0x169e1c7895715e6 0x1892392c7bf0dbd 0x82c5b5853d0b4e) (w 0x1b7a29ec3510422 0x17a42bf87571a16 0x169e1a885170106 0x169c57989011cf9)) (q (w 0x82c5b582150e12 0x39f22d3c3510422 0x14f42d384f30e4a 0x7d410a8709111a) (w 0x20c14782a5055e 0x46608c828706a2 0x8c1a8821505d9 0x231a08cc1190cde))) (q (q (w 0x462157c167031e 0x13fc6e141198016 0x1d4c040800b0e9e 0x370a29ec0230232) (w 0x2042bf87570c1e 0x1d4c3a784ff0016 0x8341038b6b0232 0xafc4f8853d06a2)) (q (w 0xd44106820716d6 0x8a43e9453d8a7a 0x1d4c143853d0e7e 0x9cc3bd453d8232) (w 0xfec5d683fd0eae 0x12b41bc45a788e2 0x18ac31844ad83e2 0x169c4ea84451d1e)))) (q (q (q (w 0x85425587090e66 0x1f429f81ff0ea6 0x1d3c3128e7d09fe 0x7fe16e83510926) (w 0x85436f8a7b0e11 0xd443a784ff0ea6 0x7d416e8229006a 0x1a4c36482298cf2)) (q (w 0xd429e819f03fe 0x1d4437862483ff 0x2022255c2dd06a2 0x1dd439985a70676) (w 0x14fc24980810c62 0x1d3c27f87531cfa 0x189441883c5017e 0x12ac37a81ff01e2))) (q (q (w 0xf1616e84fd06a2 0x20c41e280c70451 0x3c416e83510c4a 0x7fe25586f503fe) (w 0xd408c80f10f95 0xd61a8830b033e 0x1d444b81091061 0xd437a410986a2)) (q (w 0x13fc1d387530212 0x13f41a8874f1cfa 0xb7431281ff05ba 0x1ccc24e81b0806b) (w 0x4662068ccc8213 0x12b20d8c9df14d5 0x146c1ce83930c46 0x7fe01a873f06a2))))) (q (q (q (q (w 0x8a604180810e35 0x7fe0ff86250016 0x2040ff8bcd0ea5 0x8c3a7800b0106) (w 0x1d474941ff85b2 0x30a43b281bf036e 0xbb428d81f103da 0x1d61a881ff0e12)) (q (w 0x1d40bd882516d5 0x7fc3848351101e 0x81c6898b6a80eb 0x7b61a88075041a) (w 0x9c43ab860f104d 0x1d4c5b584ff03da 0x20c10a820d040e 0x1d3c005810906a2))) (q (q (w 0x1f434b407580ea 0x182427f86250ea6 0xd439f80830102 0x1d3c00583510a36) (w 0x32ba03ac0750046 0x8341038b6b057e 0xd4424a82290e12 0x179c3a941098016)) (q (w 0x2dac6448c070eae 0x1d240418825056a 0xbbc40782ed00ea 0x1a4084800b06a2) (w 0x1a600580830102 0x121401a87f10e7d 0x278401a873f00d2 0x1d473e80350e7e)))) (q (q (q (w 0x1a6227843e806b 0x4d203ac50b107d 0x248c66540818176 0x20e336840b0fe2) (w 0x19ec2c485f90139 0x2c2ac8677081a 0x102c33985070106 0x19d433687d1081a)) (q (w 0x19b41f287d11382 0xb5c3324083880a 0xd204ecd330cc6 0x361c06140bb89a6) (w 0x144c2be811107d2 0x42620685a50c1a 0x103433d858d0cc9 0x30c1dc8bf683db))) (q (q (w 0x1822061c40b081a 0x20c33a850903da 0x2760848e55013a 0x2743078a1d0ced) (w 0x2762d2840d0cf6 0x19440618a4b165d 0x1f440298e550c3e 0x1424304840b0fe2)) (q (w 0x183c2c480830cea 0x19cc206867b0cee 0xf02041cd43013a 0x1fc4542409d82ea) (w 0x244041c0830816 0x63417f86448123 0x246041809108ba 0xd2061c3e9117d))))))) (q (q (q (q (q (q (w 0x258c595410992c6 0x4d4022804303db 0x30e061810d0012 0x7fe317858710e1) (w 0x19d2114cd890fe1 0x19b4331880509d2 0x16c030807300e2 0x199c33480910d8a)) (q (w 0xfa409942dd8186 0x39ba1cec2dd06a3 0x161429743a793ca 0xb741f481368783) (w 0xfd40558660878b 0xf1443683c107ee 0xb741f483a7073a 0x19dc04180c30cce))) (q (q (w 0x38e2048c6690122 0xd144d98e7b06d6 0x20c24140c3856a 0x3dc0ac4083889e) (w 0x315c33042dd81f2 0x287a1a2cdab15aa 0x1f2431c436b9236 0x19821cecec305b2)) (q (w 0xdac355839d1772 0x18e407e81331d86 0x3b0c31c834505b2 0x116c3d9434585b2) (w 0xe7660f803486d7 0x185433d85bd0ced 0xec1b543a78c22 0x239c48e80fd0cc2)))) (q (q (q (w 0xdae1a286690d56 0x1b1c56a88e70cc1 0xdae338836b1af6 0x364c33b85050cc5) (w 0x34cc12c43c195fa 0x16dc1418af702a6 0x38e20a9c51b0926 0x85410682071c62)) (q (w 0x32621e2c2b50e02 0x2821f2c215056a 0x83471c83e5056a 0xd92050c2b505da) (w 0x2861e280a10356 0xf1636e86150dad 0x4e21d3c3a70ce1 0x348471a803317d6))) (q (q (w 0x6bc0b38c81000a 0x30f413c85c30b82 0xad40de82e902d6 0x70c55a83d3145a) (w 0x44405083650f5e 0xad4088829c8067 0x167425b40338066 0x194c738871c835f)) (q (w 0x6f642c86c10e72 0x70e33b80c10db9 0xad408883a51871 0x2a14ec0330142) (w 0x189c17543a594e2 0xce15a8033053a 0x16f471486151859 0x262a14ec8b110be))))) (q (q (q (q (w 0x113c5d9823d0152 0x185435943e580a6 0x5b422781f687eb 0xfd439d81f79522) (w 0x113c317440b8e9a 0x10842cf840d16a2 0x2a5a22ec2b50066 0x167457781d7081a)) (q (w 0x195c6b3805d03b6 0x353c10f8189032a 0xbbc32d82eb057e 0x3c8c3f387210b62) (w 0x8c1fa873b0a42 0x62473d8c668313 0x8c0cf845d0de2 0x1cec20585211e46))) (q (q (w 0xa74011418987ea 0x6403f41db83a6 0xa7609981351236 0x6240d381f70501) (w 0xd3440b84128313 0x29441d4840d0f02 0x113c25d89df0906 0x16f4205c7e716a6)) (q (w 0x38e20c4c0230312 0x3c7411c81910a5a 0xad45c982eb05da 0x6260cf80230312) (w 0xd5c32c805d0595 0x31540c88e388473 0x2b7415a82eb05da 0x22445a842cb8046)))) (q (q (q (w 0x21dc15a842105da 0x8c0c481db0596 0x183c3704189833e 0x2aac01a41db8dba) (w 0xe9e1d380228597 0x1cea209c4c110ad 0xbac01143f587ea 0x86c2de8f27048e)) (q (w 0x3d5a22ec0230442 0x27c422e44ab83ea 0x8c110821b1b3e 0x3c4458d87aa88bb) (w 0x27142968626895b 0x30a25dc02305d6 0x12ec019859f081a 0x8c1758247095a))) (q (q (w 0x2fe40048e6a8187 0x2244361842116a2 0x91c210823e848f 0x74c06188771122) (w 0xbec6ab40c388ba 0xc0464a87a8848f 0x225222ec5ef0bd6 0xbb401144138826)) (q (w 0x772061c0c3095b 0xba25dc5f30bde 0x8c653848508c2 0x134e15a8dde88c3) (w 0x5e0ce80170631 0x8a0cec44f0879 0x1bda061c0c309a6 0x34aa18cc6eb0c22)))))) (q (q (q (q (q (w 0x15cc02684911ba6 0xb0c54a823f015a 0x9240118877056a 0x9265ea8034847f) (w 0x256a269c5eb17a9 0x178a297c5f30bde 0x3c9c18082bf0b02 0x8c2de84f509e6)) (q (w 0x26c40e28f268a7b 0x8c2de85e50a8a 0x334424984da8a7f 0x3c9c2648309044e) (w 0x17ec29f84f50a7a 0x14fe28a80230b7a 0x14fc2acc95b1129 0x21f40c485f30bde))) (q (q (w 0x7dc19580230b7a 0x16064d88f268afb 0x6242f985ef0ab1 0x2b342c0455990fa) (w 0x160629e80230b7a 0x5d42be805b185d 0x151c2fd84c1112a 0x16f443e85ef0bda)) (q (w 0x8840fb832b0a2a 0x17b4250457d8046 0x15e42ef44a18bde 0x225442e84a1006a) (w 0x16f426084cb0a72 0xeb47a344a18046 0x13e627c8099059a 0xc646b0803514f2)))) (q (q (q (w 0x30c2f682b50bb2 0x8c2de887d07ea 0x7dc1d3832b0a2a 0x358401a453989de) (w 0x2f4c2f183190af2 0x30c0e988950a72 0x150c2778bc302ce 0x16f418086110942)) (q (w 0xfd42be838f0712 0x8840fb832b0a2a 0x5f40b045398046 0xc0c0fc88530d12) (w 0xb3406083e187c2 0x29c42d280350132 0x18442508abd0a72 0xe9c28a887d07ea))) (q (q (w 0x16f418082211786 0x15f41c783890046 0x243a250c1f70656 0xba21f0c49d07c2) (w 0x3041f045399dba 0x2af4530890f059a 0x132c53880350926 0x16f428a887d093a)) (q (w 0x8c1108bc3074e 0x8cc0d9853887c3 0x6ce01182210bd6 0xd453c857909f1) (w 0xe9c43e85ed0366 0x2f4a0d9c0230b7a 0x6cc18c84cb856a 0xc0425083e1112a))))) (q (q (q (q (w 0x2f0c2be8389071e 0x6240e981670442 0x7dc19585150186 0xd20d9c0230b7a) (w 0x13d46b08f270af6 0x388423e85e509de 0xfd444a80230b7a 0x6cc710815f0632)) (q (w 0x16f40fb81d30186 0xe3c29e43898046 0x38841c4853f0bca 0x7dc19580230b7a) (w 0x14fc44a43898366 0x14f401a838f1ac2 0x3c9c4d8822709de 0x16f41fa8abd02aa))) (q (q (w 0x6cc0fb832b0046 0x3c9a0aac3890c22 0x16f4175888504de 0xafc79343898046) (w 0x16f41c4888507c3 0xb0c1f043898046 0x55418c43e18046 0x74c0d983e102be)) (q (w 0x8c2de81f70186 0x122c21a880c82ab 0x169418088951352 0x624306845306de) (w 0xcac0aa851507ea 0x7dc43e82330a96 0xcaa0afc0230b7a 0x7dc0af854b149e)))) (q (q (q (w 0x12e20d9c0230b7a 0x22bc26483090302 0x114c47b89570602 0x152c249815f0366) (w 0x554195851503a6 0x3d2c5de415f83ee 0x1e8c0608f270af6 0x29e455e8099059a)) (q (w 0x21f406185ed14e2 0xcac01185bd0a2a 0x6060fb8389074e 0x57c18c81bb17a5) (w 0x74c1c48181006a 0x16f40fb83e10186 0x136c2a3415f8046 0x261c4ab84c90612))) (q (q (w 0xca0c0c51508a6 0x15120d9c02314f2 0x279c2b289570bae 0xe3c22e41bb8a2a) (w 0x1244566819709de 0x88450683f50376 0x378a0cbc0230a2a 0xba45de8199078e)) (q (w 0x14542de85dd0bae 0x2ef20ddc0230442 0x15144ab83d3078e 0x29e40cb85a10376) (w 0x8c11085bd0a2a 0x27fc5668412832f 0x6ee01185bd10fa 0xc646b081811129)))))))) (q (q (q (q (q (q (q (w 0x6ec27785dd17a6 0x59c2de851507ea 0x65c24980350046 0x7dc195815502be) (w 0x5560e981890186 0x22f20afcd351129 0x152406cc17101b2 0x17841e982e90332)) (q (w 0x8842f985ef0bca 0x21f4566889502ea 0x3620c0c0230b7a 0x21f40ba85f30bde) (w 0x152426a8b7e81b3 0x88406189e701b2 0x55456688950922 0x182c01185bd0312))) (q (q (w 0x666269887c832f 0x66401a81970b5d 0xad418c82a50442 0x16f40c481550302) (w 0x176417641818046 0x884061860b0aca 0x127424880230302 0x16f434c887c8303)) (q (w 0x247a0cbc0230442 0x15e45e28569059a 0xc140cb80d91962 0x17b40c08a790132) (w 0x8c2de80c30312 0x1274248815506ae 0x364555889481b3 0xc6206cc0230b7a)))) (q (q (q (w 0x17ac15282b517aa 0x12b401185bd10fa 0x62411080d9006a 0x261c29e40d98046) (w 0x8c2de83e1195e 0x1a240b784ba8303 0x14bc24988951586 0xc8443e81d30a96)) (q (w 0x8c2de81890302 0xd7444a419781b2 0xd46c4809914e2 0x5541be8181032e) (w 0x65e06c80230b7a 0xca40cb853705d9 0x16f406c83e10302 0x16f42ac41818046))) (q (q (w 0x236c2a341978046 0x6242f985ef0992 0x6060cb85130302 0x152c4c38e130b01) (w 0x65c0c080d90046 0xf844f38d588333 0x168464a80230b7a 0x65c0c08199006a)) (q (w 0x30c0c485ef0bd6 0x22f20c0c0d907ea 0x8c02e84ad044a 0x6660c484aa832f) (w 0x55406c83e1032e 0x3c9a0ddc0230b7a 0xf8470985e11922 0xc162a580230b7a))))) (q (q (q (q (w 0x3c9c6d683890509 0x6ec1828035170a 0xf840cb818109de 0x55401185bd01b2) (w 0x29c401a40d983ee 0x1bcc30a86ea82ab 0x1a4430a868a8303 0x6660cc84ac832f)) (q (w 0x359a0ddc8910069 0xd4142c86b05a6 0x35da145c28b0466 0xa2a169cdf70c2a) (w 0xf140c082d304ee 0x36406181890bd6 0xafc16182b5054a 0x75a145c0230332))) (q (q (w 0x7640b781f5002e 0x10742f985ef03ba 0x9dc5778285081a 0x2a3c01180c30312) (w 0x92200bc60b0516 0x2f7470d8ba510d6 0x30c0c485eb002e 0xafc16182b5054a)) (q (w 0x361200bc0230332 0x2f745d28d4f013a 0x3cb40fe8f3a813b 0x17cc2f781dd03b2) (w 0x176c5e080d90312 0x147c04e82770b92 0x182c06c81d3002e 0x66415f82c3056a)))) (q (q (q (w 0x22aa00bc28b0046 0xb0c15a809d04ee 0x5c0118199057e 0x15342e28976813b) (w 0x13343f88ae7103a 0xa2c00b809d099e 0x5e01180d903a6 0x27643b80f10ff5)) (q (w 0x5c14081d9851e 0x17ac0cc82a5056a 0x5e06c81890046 0xe1c0e4805d1e41) (w 0x12144e588770a9a 0x8c4ef87f30906 0x113c06c8877002e 0x22a20ccc0d910ee))) (q (q (w 0x77601181c988ea 0x664011827705d5 0xa142ed806e8517 0x182c06181950b92) (w 0xbbc0cc802304ee 0x66401182770516 0x21ac1a08034850b 0x38e45ee8ba51a56)) (q (w 0xa1409a80f1115a 0x30c0c480230bd6 0x66400b805b01b2 0xa1473d8022850b) (w 0x86410f82d2850b 0x3224169428b8046 0xa2e0118e3f0516 0xd45d188bb0de5)))))) (q (q (q (q (q (w 0x1464248874710d6 0xa3e32c805d0e46 0x1c7428c82030e71 0x18543ad865300ba) (w 0xf1400b818903a6 0xa1401188ad0516 0xa3a182c0d90332 0x5c06182e904ca)) (q (w 0x22b4182828b078a 0x3640cc82850046 0xba65ea8180851f 0x17ac14782a5056a) (w 0x21ac01a83c50312 0x1c8c28c80c30922 0x22b4145865900ba 0x5c0cc82850046))) (q (q (w 0x3cec3da830501b2 0x196402e87230a32 0xa14456828b060a 0x17cc2f780170332) (w 0x5e06c81890046 0x66639c86150e8d 0xa162ce8b37035d 0x6642ce80170c19)) (q (w 0x3640fa81890406 0x644296822a8517 0xa2c011822b85d6 0x3612145c1d301b2) (w 0xbac1388203164e 0x7d41458219043e 0x12b400b81890046 0xa3e5ad80348517)))) (q (q (q (w 0xf14278822b0959 0x3640e980230516 0x1f9c76f86d28457 0x1b34278864703fa) (w 0x3641e286db0dba 0xa2e011822b056a 0x113c241840d1ad1 0x1f9c5a98a5116b6)) (q (w 0x391a182c01701b2 0xc2643585731bf2 0xc2401a830505d1 0x36406181890bd6) (w 0xad415f82c3054a 0xba614580230456 0x17ac0c083090491 0xa9406c80c30312))) (q (q (w 0x8ac15a82bf0586 0xba20c0c28b0046 0xd20c0c18109e2 0x17ac0ec422b8612) (w 0x5c0d982810312 0x12b20ecc0d90302 0x764152820303ea 0x76c0c485a11e56)) (q (w 0xd4306818101b2 0x2741484017802e 0xa0411981890bd6 0x74c06181670996) (w 0x6040ed80170046 0x94c13d40c381b2 0x21dc01182eb03ba 0x62601182ed0d86))))) (q (q (q (q (w 0x8c16182bf1151 0x5c2a5818883b3 0x3640c080c303b2 0x9dc13882d2802f) (w 0x2cfc44e40c38046 0x8e439140d98b3e 0x85428b82348303 0x17cc00b830f10ee)) (q (w 0x246c42d41898046 0x2ae47a283ad118a 0xb3416a80c11afe 0xe3c69988bb0132) (w 0x21f44c384c90a8e 0xe9c6ee8517042a 0x62427a8f2708de 0x17cc00b830f0046))) (q (q (w 0x21a412985e310ee 0x8c0c484f51e4e 0x21dc2f98017061e 0xc3c6c082d483bb) (w 0xd2101c5f3002e 0x67c10181b31a6a 0x17ac0ee88950a4e 0x8c10a83f50bde)) (q (w 0x17cc00b830f0a2e 0x21dc0c484f509de 0xd40a9815e83bb 0xffc62c81b3033e) (w 0x13bc0ee8169180e 0x145c43483f50312 0xc3c2f785eb10ee 0x54e01185f3002e)))) (q (q (q (w 0x854103820d0391 0x17cc00b830f095a 0x54e0a989f10046 0x17cc00b8825061d) (w 0x1084169415f8046 0x5c1878d3102be 0x8c0a985bd0be6 0x271c2e189f082bf)) (q (w 0x8c0a9815f05d6 0x57e2ab803482a7 0x6260118bc3074d 0x15b4401844f1d75) (w 0x1674682848b0aa2 0x353c2f685eb0c1a 0xb4c0ec8b5b006a 0x5c1878215041a))) (q (q (w 0x54c15f82c30be6 0x2d6c01a82330046 0xc3c10a820d03b2 0x8c0a985f3002e) (w 0x1fc403785de8367 0x96c5a98d39092a 0xb4c0d9860b0a36 0x85410682e503b2)) (q (w 0xb0c2f98017061e 0x6ce0118153057e 0x12142e1881b1025 0x6cc22782ef0906) (w 0x6cc17741c98046 0x2f940ec41dd8046 0xb0c2f98017061e 0x7660118153057e))))))) (q (q (q (q (q (q (w 0x176c4ef8c1f14d5 0x124415a87ab18d2 0x5c187851d19d2 0x80e01181530be6) (w 0x80c05380ab0265 0x301c65a836308c2 0xad416282c303ba 0x7240ec8bc302a6)) (q (w 0x17cc00b830f0366 0xfc40d841dd8046 0x304c23085db1e22 0x182c28e85630ad6) (w 0xb0c6038cb506c6 0x12440a982b5058a 0x17cc00b830f19d2 0x2f0c0ee82ef0046))) (q (q (w 0x6cc01181c903b2 0x301c04e88b88363 0xa942f98017061e 0x7640118153056a) (w 0x6c401a81b30392 0x2760d9802305de 0xad41f08c0711a9 0xc3c04e887702a6)) (q (w 0x6c601185f3002e 0xb0c18481a50069 0x6c404e85bd047e 0x7260118153057e) (w 0x5dc30d863b0785 0x16a42f685eb029e 0xc40cc848b0466 0x17cc00b830f0926)))) (q (q (q (w 0xb4c184803507ea 0x3d415f823f0586 0x16f40cb81c901e6 0x8c0a982c50362) (w 0x8cc2f68263013a 0x8fc18480350be6 0x16f416981890182 0xafc161809d0362)) (q (w 0x3ce0d9802302a6 0x3d638b86150e21 0xd407982451ad5 0x30407a823f0612) (w 0x6c42de82d30312 0x54c15f82c3013a 0x17ac2a881b30046 0x66424582330bda))) (q (q (w 0x5c18784930062 0xc2401a83f50be6 0x16f411f82c305a6 0x54c15f81b1013a) (w 0xce40b040f38046 0x115c121843f0776 0x3cc04c80d91836 0x124c01881c901e2)) (q (w 0x30c169823f0612 0xc3c04e81b10b7a 0xafc16185f3002e 0x330204ec02302a6) (w 0xc3c01185bd08c6 0x76a061c5f3002e 0x2e9410680c31912 0x17cc00b830f013a))))) (q (q (q (q (w 0x8c0a982bf0586 0x30e28d8cb2813b 0xafc1618f1717b9 0x2742f98017061e) (w 0x3660118153056a 0x83406c8db30501 0xafc15a809d17ba 0x5c18781530586)) (q (w 0xd200bc0230be6 0x5c1b6402399d2 0x1b4c6788c92813b 0x3ce00b860881b3) (w 0x3d63a585070ea1 0x53e30586a103d5 0x54e46280ad11f5 0x1402987a50015))) (q (q (w 0x281c54c41778012 0x65e00b8f6c8313 0x29fa0ccc3450cd1 0x5c3c741b1802e) (w 0x17410f86488367 0xad416186e717ba 0xbac0c885348393 0x19246cd8e1483b3)) (q (w 0x7640e486e700ba 0x30ea0e4c2870392 0xa5439141d98562 0x7640f4860883b7) (w 0x86410d8ca300ba 0x5c0b580d905ae 0x328c70c860883b3 0x7640e4801705ae)))) (q (q (q (w 0x7660b580d90436 0x76433e85930375 0x86c0b580d9038a 0x77600b831c83b3) (w 0x193c38e869f0cd9 0xfec206841503b6 0x76e5778221043e 0x9c42bb8dbb0351)) (q (w 0x166404c81db1aa6 0x764369871f103e 0x894263833283b7 0x76c02e84390352) (w 0x191c11281a883d3 0x76c02e81e90cfa 0x72424c8d8483d3 0x359a0e4c21f1a56))) (q (q (w 0x7646c181950322 0x3640ed867d00ba 0x165c04c81c903d2 0x7640f480d90b32) (w 0x4641be8cee832b 0x172c260832d11e2 0x208412b8397007a 0x2b5409b82eb0146)) (q (w 0x8943e286dd026a 0x1740b482710c8e 0x164c04c86d301b2 0x65401a8f3f1016) (w 0xf602d81f50b0a 0x2aa208cc0171299 0xee401a4169802e 0x7262d18034832b)))))) (q (q (q (q (q (w 0xd20ecc59b0069 0x1e9401a41db8ace 0x7ae2a5849283d3 0xb8a101c5610069) (w 0x152c1204235802e 0x8fe00b847a8473 0xd2120c0171e01 0x5c2d942458ae6)) (q (w 0x96e1da80348493 0xd213bc3bf0069 0x157c01a427b877a 0xa2e2ae80348503) (w 0x11e214ac0170a51 0x5c23942b1802e 0xb4e2d08034859b 0xd2171c55b0069))) (q (q (w 0x5c16f423b8476 0xb9600b87d485bf 0xd2174c8170069 0x292401a430586c6) (w 0xc662a5898c8613 0x370a18ecb0b0069 0x299c01a4321802e 0xcae3fc80348653)) (q (w 0xd2196cb670069 0x5c0b94333963e 0xce63c5803482e7 0xd21a0cb130069) (w 0x5c53d43459842 0xdb62a5896086c7 0xd21c3c54b1845 0x5c295438996ba)))) (q (q (q (w 0xe9e4358034871f 0xd21dac0171b19 0x2c7401a43b9946a 0xef62a588cc8777) (w 0xd21dfcc8f0069 0x2c4401a43c394f2 0xf1e6b38034878b 0xd21f0cc130069)) (q (w 0x362c01a43f19a82 0xffe6c4803487eb 0xd2209cd870069 0x352c01a4435961a) (w 0xc9619280348873 0xd4a22ec01719ed 0x5c1704353802e 0x118600b8e6485c3))) (q (q (w 0x384a231c54b0b1d 0x16d401a446f8a96 0x11d672c803488e7 0x3a0a23cc54b1d09) (w 0x5c012447b8a96 0xdbe2a5836e804b 0x822220c4410069 0x3b0401a42098a96)) (q (w 0x122e2a58f3e88fb 0xd2249cccb0069 0x3cc401a44998f7a 0x75e2a581d6893b) (w 0xd2026c04d0069 0x375401a44a190e2 0x12b600b8e088957 0xd2149c2930069))))) (q (q (q (q (w 0x5c6df40b38166 0xb4600b82d08973 0x16da25dc01716dd 0x5c29844c98a96) (w 0x134e00b894a899f 0x1e4218dc31b0069 0x5c41344d5802e 0x66c01a44db8a96)) (q (w 0x13c62a588f68337 0x1ba27cc54b1655 0x152c005406f8a96 0xd962a583648017) (w 0xd2254c54b0951 0x391c01a44298852 0x89e11380348a3f 0x139a1d5c3ab0069))) (q (q (w 0x5c26e44e78a96 0x149e2e8803489bb 0x3da2294c72b0069 0xc3401a452b802e) (w 0x14b600b85ac861b 0xd205cc0170171 0xa9c01a452f8c5e 0x10262048034854f)) (q (w 0xd20e8c01703a1 0x1bb401a40c5818a 0x14de35080348a63 0x2ea29cce030069) (w 0xd200bc54b002e 0x7fc01a40bb8452 0x8a62a5877c83ff 0xd20d4c1a90069)))) (q (q (q (w 0x152c0c44035829e 0x626664864a829f 0x4cc03680f7064d 0x1f42ff453d826e) (w 0xb3e16788d08a7f 0x23e4592454581e6 0x154600580f28a97 0x3ca2abc59301e5)) (q (w 0x4442a545599242 0x156e70580f28a97 0x152c167850901e5 0x157663e8ecd1126) (w 0x1aa22afc1951189 0x3a022aecc7d0aba 0x34408888311a66 0x15742a582cf01e6))) (q (q (w 0x233c69986288a97 0x152e63e854b0b2e 0x31f42a588cf1041 0x157a2aec1770a97) (w 0x152c2ae8ecd0016 0x444421811118fa 0x157662880f28a97 0xc2a2b0c0f910b5)) (q (w 0x1f44b58ecd0096 0x1b9c28486f08097 0x21c4d1885a8ac7 0xb3c28d823503ea) (w 0x275a043c16f0b26 0x4dc5cb80cd1afa 0x5bc038854b010e 0x21c37e81f2810f))))))))) (q (q (q (q (q (q (q (q (w 0x3ca043c0710a36 0xb642ae45658916 0x152c11880630a96 0x140c42d80cd05b2) (w 0x216c06682670cee 0xb6404382670cda 0x199a2aec85b019a 0xb3c05f80cd11d2)) (q (w 0x99c0b7897d0b26 0x16940388087096e 0x12de2a582d90a36 0x7cc26280470ab9) (w 0x8cc263826302de 0x19843338071096e 0x93428d82670462 0xb6406680d1017e))) (q (q (w 0x11e2c9854b0f2a 0x11c0438d6b0fc1 0xb6406880bf049a 0x142c18740478a96) (w 0xec407940878c0a 0x12de2228240849b 0x1b4a2aecad51ce5 0xc54079456792a6)) (q (w 0x15ae45080f28ad3 0x12da259ccfd0965 0x15ce4c086d707f6 0x19943678a590c8d) (w 0x15cc09f81450286 0x15ce34089810dae 0x8fa2bbc2410dad 0x2ac455a45798702)))) (q (q (q (w 0x8e4559457b856a 0x15f659f8b4f1daa 0x15436987e91c15 0xd341a386dd0736) (w 0x5f40eb405589e6 0x177c2df855b062e 0x15f415c8ba500aa 0x8e4410857b0d9e)) (q (w 0xc541fd8ed51512 0x2d3c20686d7061e 0x15cc59f859f0016 0x1b5c09f84970a96) (w 0x1a0420a8665081a 0x5f618a855080ab 0xd3624581d7892e 0x122c190405580aa))) (q (q (w 0x156a1cdc6cd09ce 0x7ac27384f30d46 0xdcc36e455b8736 0x5141cd859f0ab6) (w 0x1b3434082ab062a 0x156e24b830f00aa 0x156c36b840d0735 0x15922adc055062a)) (q (w 0x15ce2738497062a 0x125c2b48d331c15 0x15922bdc05509ce 0x15ec2ad457d881a) (w 0xc5459f85648ab7 0x156c02a84e7092e 0x125c18a857c8ab7 0x15ca2bdc05509ce))))) (q (q (q (q (w 0xc540ee457380aa 0x159a2bec0550d9a 0x382c1fd8c6b0136 0x15ec36b813f03d6) (w 0x15cc2cf84070d02 0x15cc2de86dd0afa 0x7722adc55b0d9e 0x156c33284150916)) (q (w 0x15618a80550d9a 0x75e04c859103ad 0x107c323405580aa 0xc5424b80f28ab7) (w 0xd3c54f45679082 0x3fc5f1434f8602 0xbfc20283d11236 0x121409a8133069e))) (q (q (w 0x3fe07e845113be 0xf4600580550ace 0x1a02202ccfb0d01 0x15ce09f856788b6) (w 0x15cc2bdc44f0dad 0xafc67845738cca 0x38fc5f482ef05d6 0x191c0a1857a8afb)) (q (w 0x1b5a2bdc5730afa 0x156e0a281410ab6 0x15cc2ad857b0d9d 0x13c67e45678ace) (w 0x20822b9c131011e 0x1840328a810246 0x2a02042c135010a 0x2c2042c08519fe)))) (q (q (q (w 0xb1c07285e30322 0x2a0408b811d19fa 0x2540478573009e 0x12ca042c0850afa) (w 0x216042806100ca 0x2a0408181251749 0x159c0428027005a 0x156c2be86ce810b)) (q (w 0xc12042c0850d02 0x250c19f829900aa 0x159c340813f0dae 0x33c204ac0850cca) (w 0xb1451482ed16f6 0x3fe07f8efa8163 0x2c4367814b0dae 0x25404286650ace))) (q (q (w 0x94c0708612810b 0x120c2f18c710b86 0x1fcc5f44095858a 0x25436b40b18cca) (w 0x191c2b380b10292 0x178a04aca29010a 0xb144ef84830962 0x1b5c0a480b081c3)) (q (w 0x159c514809501c2 0x23d204ac0850c8e 0x121477d84190f02 0x5340a386d70cca) (w 0x191c2b380950d9e 0x13a436d4095810a 0x3a240fa86b501b2 0x1b345f48ba505de)))))) (q (q (q (q (q (w 0x103c71580330fe6 0x1b3c37488370906 0x50c0a086650dae 0x191c04a86810276) (w 0x33ca042c567010a 0x14042a8409581fa 0x3661d88e2c8163 0x3ca070cf1901e5)) (q (w 0x261c63c4103914e 0x9143cf80d915f6 0x166404c85930776 0x10a457183be822f) (w 0xffc2c1412389ea 0x1e7c06c8c79130e 0x26408b8c8b0246 0x74208bc5930b32))) (q (q (w 0x1832091c6ff105e 0x2c140e285e102be 0x57e4c384f51916 0x48e26a82cf0245) (w 0x21c1da8c390ded 0x71c19381230ea2 0x86c1058e07038a 0x13d40b3816b043a)) (q (w 0x113c22d8445022e 0x197472e8e628247 0x128c2a441918e4e 0x1d2c39381910746) (w 0x145404c87410d96 0x13d458285130a2e 0x1cec746852c8323 0x1784132856d00b2)))) (q (q (q (w 0xb0c6d688b114ca 0x26408b84f50066 0x3cc488801280b3 0x71e167882f10ba) (w 0x1ab474e82b91cfd 0xd540ba8013045e 0x261c27a8b050a2e 0xb3c27e811701e6)) (q (w 0x7464c384f5160a 0x74434689d50e05 0x1641aa81c707fa 0x13f428b85130322) (w 0x45c04c8123160a 0x113c22d844509ea 0x14d41f04059930e 0xe7405285490bb6))) (q (q (w 0x268419283ff0776 0x57c02c81c9032a 0x13d40b3816b130e 0xb4c35f405988ae) (w 0x11f421e41238c16 0x4c2a2415f87c2 0x123c0ca81170132 0x1afc27e8c8b02be)) (q (w 0x48c63c8b610586 0x13d402c85e5038a 0xb3c08b80f28247 0x13d402c85e50586) (w 0x3a3402f8d0682bf 0x1abc7a0405f9c3e 0x26402f815f1e32 0xe7c60283270926))))) (q (q (q (q (w 0x2f841be895702e2 0x7140918513160a 0x17946928c790586 0x16627a832900b2) (w 0x2ba42688b4b0a91 0x9141df8457038a 0x13d402c81d90852 0x164237854480b3)) (q (w 0x17e02c800b022e 0x1d8c1aa8511007d 0x13f458285410416 0x13d44c384d100be) (w 0xfa02fc05908de 0x3a042a183570b7e 0x3c445c412389fa 0x18c09180f282bf))) (q (q (w 0x31e45b088dd038a 0x45c27a805f0bca 0x17e02c846f059e 0x45c35f84fd0aa1) (w 0xef40e2846f059e 0xc9a091c05900be 0x2fda0c8c1f71756 0x2d8418c83c902be)) (q (w 0x13d458282a5130e 0xef40918513038a 0x27ea091c05900be 0x1bc407980870322) (w 0x48c37b86e307b2 0x11bc16781170016 0x6fc16482b9054a 0x16602c805f077a)))) (q (q (q (w 0x1baa02fc141001d 0x45e3718683028a 0x3ca091c4c10491 0x2843774141810e) (w 0x2e5c31440a1835a 0x1ce40a2868d10ea 0x19ca0afc7031522 0x2a4439c814b07b6)) (q (w 0x38ba0afc2d902be 0x16ec660419189e6 0x1ce411f837d0a8e 0x57c27e81911026) (w 0xfc1fd8e81010e 0x1b620c8c7450a12 0x15bc2de870304ce 0x3a040af8605046a))) (q (q (w 0x16f4381819103ea 0x57e3a280870ade 0x2d0c20a89571385 0xfc0af86730836) (w 0x14242b78e8109fa 0xafc57e415f8e8a 0x180401380ee8323 0x3be043883e804f)) (q (w 0x315c6d58ad50fb9 0x7460688c0c838f 0x1bfa10ec14b0c81 0x8760cc821d14ae) (w 0x19fa15cc45b089e 0x364c72282c78a56 0x395a164c2bf0322 0x38f4017878502e2))))))) (q (q (q (q (q (q (w 0x1a0c0d685d30592 0x4fc04285930066 0x18f2164c2fd05f6 0x1b1c1648ad511ce) (w 0xae422d844f1c7e 0x1cf2164c987027e 0xe441d1871d0366 0xb1c39e41b3805e)) (q (w 0x35dc15f81911b26 0x114c4c384570366 0xcc3758479035a 0xae471f80850b26) (w 0x64622d844f0592 0x2b5436388e70fbd 0x113c16481910367 0x6960d280848323))) (q (q (w 0xb1e6a183c101e5 0xe4433f875d09d5 0x32240178da90cf6 0x69471e80f1043e) (w 0x261c22b82c7057e 0xcc3338e6d08a6 0x19c46a1836b0116 0x2142c98e3f0322)) (q (w 0xbe15c845b089e 0x194c338813b0d15 0x116c227802f1af6 0x4d40228958805f) (w 0x64661584a90266 0x1b040d2c4dd0e75 0x6444958c19043f 0xcc37584790b26)))) (q (q (q (w 0x189a0c8c085005e 0x2bb4175859f0992 0x1f143758c65056a 0x18b215cc0cd0266) (w 0x164c13a826f034a 0x46c64e41a58ba6 0xbbc16182bf1aee 0x10cc15c81a505d6)) (q (w 0xbc0c880cd0266 0x50c6f74191810a 0x43c6bc41a59b06 0x46e08d80e5018e) (w 0x35e403988590599 0x46c0998135018e 0x64c110888907f6 0xb0c15f81a5120e))) (q (q (w 0xbc22282eb05de 0x155a08dc3270322 0x50c32b41938016 0x64a15cc68f0443) (w 0x69402c88251142 0x46c13a826f1076 0xbc19380850322 0x180c27c411b889e)) (q (w 0x134a0c8c10d070e 0x23443828e6109ca 0x1ae4290808900b6 0x19432583831886) (w 0x34a41c7419390aa 0x444462869d0406 0x6c00e800306ae 0xb4c42a864b0706))))) (q (q (q (q (w 0x16c36789990e06 0x1ae429080650112 0x1b3c0c985571886 0x310c35c851111a2) (w 0x1a6c3ee401b90aa 0x21425b401b8036 0x11f405284128327 0x80e0e48345073a)) (q (w 0x11345258b2f0485 0xb1e1ce81950fa2 0xb260ca89510405 0xee41fd82c70aed) (w 0x72404281150712 0x64a163c4450406 0x113c36b83b907f6 0x20841f885308327))) (q (q (w 0x80c1ce823b0326 0x64e16482c70392 0x64c0ca81c90b71 0x10f4024818301a6) (w 0x15da0c1c1950926 0x11141fd80851302 0x1ff41e141838306 0x60e0c981830656)) (q (w 0x64e2578bbb1041 0x16442458b3f0131 0x2c24b831501e6 0x16442e78568858f) (w 0xb2635a800b0132 0x382c164859f151d 0x285218cc1e702fa 0x2141a1834714ea)))) (q (q (q (w 0x382c18c86d311ea 0x1b5c02a83fb02fa 0x5f60f382c707a2 0x191c19b8bf50325) (w 0x254c1c2837d0da6 0x5f41b786dd047e 0xf4436b808507f6 0xb1c02a846905f6)) (q (w 0x26c705417d8592 0x64e04289528137 0x167c0f5809b0aa1 0x2cf436e81930da6) (w 0xf4436b82fb05fe 0xaec16483fb062a 0x17e4163805502fa 0xf4436b83fb0326))) (q (q (w 0xbfc15d8b3d0dba 0xb1c17d805502fa 0x85c310409b869a 0xdfc1c086dd0c8e) (w 0x8fc1be89c10da6 0x214163809b03ae 0x382c1e886d707f6 0x125c005831501e6)) (q (w 0x27343ef409b869a 0x1b720bec07100ee 0x4341c341938a06 0xaee74c87dc83af) (w 0x3c3ef814d0fb9 0xae01580e4858f 0x1cb2072c0770661 0x82c3bd8a5f04a6)))))) (q (q (q (q (q (w 0x68c20b420b8422 0xb26019835484a7 0xb3c2ac431598d6 0xc6412c8c348633) (w 0x2b40a98d3f03be 0x1f408888c5029e 0x2642c881d70a36 0x23940f5800b0066)) (q (w 0xa616483150052 0x31ba0a7c51b14b9 0x141c07941538216 0x77e28080f283af) (w 0x208212cc45d061d 0x1cc00c805b08ca 0x12a416942c98372 0xb246c284c5151e))) (q (q (w 0xa8c5ee86a9034e 0x58c0b2816102ba 0x6e44438c0f02b2 0x10c4053801900e6) (w 0x69e1fe89bc80e7 0x3ca0dcc1d90a5d 0x1da439b42c99d5e 0x17c41f68887079e)) (q (w 0xc5628c83eb07ce 0x2b4a18cc5750849 0x4d2192c5df068e 0x29c06a8079086e) (w 0xc5470582c88657 0x6541d7833b0016 0x34c05383570bf2 0x14c0a042c98656)))) (q (q (q (w 0x208460786a90b32 0x32c04c833b1d9a 0xd5c2fc82c9019a 0x1db46f642c9814e) (w 0x10fc0398134862b 0x2ecc11e40738592 0xc54079832b80a6 0x17e41bd84fd0a32)) (q (w 0x4b416480a706ae 0x4b603981110866 0x3a942cc81411a9d 0x20840b1816102ca) (w 0xfac01080991d9a 0x1cc088810f025a 0x8605383570bf2 0x30d2039c2750fad))) (q (q (w 0x802053c5171046 0x382096c2fb0436 0x2f0c6bb812d12ae 0xec40d6880f168a) (w 0x87a070c2ff0dae 0x1b5c1d880e1042a 0x3a3410a810281c3 0x1bac36b83b1035a)) (q (w 0x6b412c873a8207 0x30d2096c6d70762 0x50640782ef196a 0x185c4b280e10505) (w 0x734702807d00d6 0x203c1768d77136a 0x145c65a812d0a2e 0x40c74686eb025a))))) (q (q (q (q (w 0x3ca070c10305de 0x6b439d84ff1d1a 0x386070873d0dd6 0x5dc07941038222) (w 0x1dc3ef80e118ea 0x40c3e58f1900e2 0x552070c103026a 0x1b5c78f851b0b26)) (q (w 0x1f0c01940e181c2 0x3002096c5130207 0xbdc17988b1010e 0x8a0e6c6e503c2) (w 0xec417a82f71306 0x29cc01080ea8403 0x14fc068804a81d7 0x1b940f082008097))) (q (q (w 0x932096c12d039a 0x80628486e503c2 0x2524284812d0a89 0xb2a10fc70d0a26) (w 0xf1210fc21f0016 0xd52126c21f0016 0x2cfc07540ef81de 0x1c3c164c99f04b3)) (q (w 0xbd62c685990e32 0x87c17a883f06a9 0x3304043824d025a 0x164014431585a6) (w 0x3bc0e983151a66 0x87c17a824d025a 0x30540bf8ab881df 0x1f428980bf1062)))) (q (q (q (w 0xf8c10f80ef039a 0x19aa126c21f05ea 0x3341c98ec306c6 0x14fc5d081f5042e) (w 0x169418883130096 0x3bc0e6824d0e1e 0x12e10f812d0df2 0x8547448bc9014d)) (q (w 0x12e0258714814f 0x3be17b82f10949 0x1aea096c7130b2e 0x6b4100421f8ede) (w 0x80638a853b0dca 0x44430682811189 0x2c30f8481112e 0xb3c0eb81e100a6))) (q (q (w 0x1c4c2cb83570402 0x75e28b87150096 0x16403d8179000d 0x2c30f81e90902) (w 0x1c3435b851700a6 0x165c079804b03ae 0x12c38987150a0e 0x3ca0bcc1d70bf2)) (q (w 0x75c2fc817903c2 0x1c4c38a85070b2e 0x1c54283821f0096 0xbc402587130b2e) (w 0x1d9c38c404b85ee 0x1c620ebc71302f3 0xb4c0ec87131b96 0x14c005822f0c1a)))))))) (q (q (q (q (q (q (w 0x141407981e18df2 0x806025871705ae 0x8042cb81550e25 0x141416b81e10aae) (w 0x78635d804b0e2e 0xd7c100c05b0269 0x141417982f10222 0x1464386804b0e2e)) (q (w 0x78435d80ef0e26 0x1c441be8b5281df 0xbcc178875f06b2 0x1c6428c870d0a0a) (w 0x3bc2cb858d0e26 0x12c38b86bb03c2 0x7864c0848481df 0x1c441be864d067e))) (q (q (w 0xd7c3af835900ba 0x1c5c28282f305e2 0x1464096421f8096 0x4b6019821f0e1a) (w 0xcc5ca810303ad 0x12c38b82f705e2 0x3be07786bb025a 0x1c52081c75f0e21)) (q (w 0x66c077c0ef039a 0x20c405f83e2825b 0x4b6077812d0e1e 0xbc40e6c06302f1) (w 0x3cc025871705ee 0x1c4c280812d0222 0xd5c2fc804b0e2e 0x12c0588716825b)))) (q (q (q (w 0x1c4c09683570bf2 0x1c4c28083208163 0x1b940e6804b0e2e 0x1c5c38982f705e2) (w 0x77c389412d8096 0x40a0e6c04b0e2e 0x40e17982f1089e 0x40c0bc829300a5)) (q (w 0x12c38b82f705e2 0x734058870d0e26 0x734005812d18ea 0xe92058c12d18ea) (w 0x2c607780b10a36 0x40e0d68c750dc9 0x1c5c07984ff0e29 0x12e05881030096))) (q (q (w 0x16643898d330e1d 0x12e077804b0b2e 0x1b42058c2ab05c9 0x114c573404b8096) (w 0x5ec10881f081df 0xa9417041038a36 0x5e65d98238825b 0x73662b8ad51d55)) (q (w 0xf1a0ebc4030481 0x1f420efc4730ae2 0x1244c442118a9a 0xfe4054831702b6) (w 0x14c0ca841313ea 0x6541fc40498392 0x20fa054c1c9062e 0x74c3b582d90f3e))))) (q (q (q (q (w 0x87e0e9856a82b7 0x203c1778c071811 0x6b4366821500b2 0x181a126c60718ea) (w 0x82424142938a96 0x3022104c44f1006 0xbbc15f820d841a 0x181c169cc7305d6)) (q (w 0x832149c2931032 0x3022103c1e7040e 0x81c0f38c89104a 0xa0a106c2930066) (w 0xb5e0b38c731076 0x30421680c30141 0x30245e1866719aa 0x264103820d05ae))) (q (q (w 0xa4c01986cd03ce 0xb4c1268c9b035a 0x286149803303ce 0x28605082cf092d) (w 0x28407940c3899e 0x97a0f3ce81035b 0x84c38342078142 0x9361be82cc841b)) (q (w 0x3ca12fc50f0359 0x1b72149c0a11d0e 0x2a3c46242cd8b26 0x1614085800904ee) (w 0x1cf2166c2cd1e26 0x10444c0875506ce 0xce446242cf87f6 0x15b41e98301059e)))) (q (q (q (w 0x324052867703b6 0xb3400481c90826 0x9dc085843d0486 0x32616680f2814b) (w 0x141228ca903b5 0x76408582770012 0x10f422284d481e7 0x1d5439882770216)) (q (w 0x3cc36e80a50e7a 0x113c722873c814b 0x42c21e8c2b1d52 0x67405240f384ee) (w 0x29613b810b01e6 0x15aa079c0a109b5 0x15bc0d6410b8142 0x2c43a856a83b7))) (q (q (w 0x9de05082cd014a 0x9dc39182230191 0xa4a064c1770142 0x248405280c9059a) (w 0x1b409840a584ee 0x9de13384ac8193 0x6c2149c0a107ad 0x2aec67a41b18142)) (q (w 0x8d60508234859b 0xb7a130c0a104c1 0x28412e42cf8142 0x98e050826284bb) (w 0xbe2169c0a108d9 0x284187404b8096 0xb66050892c85af 0x148a16fc0a10bcd)))))) (q (q (q (q (q (w 0x2842e342e18142 0xbc6050847685cb 0x14aa0b4c0a102d1 0x28429642f38142) (w 0x65e050819685eb 0x159200bc0a1002d 0x28408c42f78142 0xbe605085508233)) (q (w 0x272187c0a10aad 0x28410f409d8142 0x87e49081ac8143 0x298a188c4fd0359) (w 0x3a6c31981951466 0x34c0994313814a 0xc5e188860c862b 0x104a190c22f040d))) (q (q (w 0xc4e189811101a6 0x149a198c1c90811 0x1674396433983b2 0xafe15f8dcc8677) (w 0x82a1a2c58b0e51 0x1664131420b8b3a 0xd362ce86a2868f 0x7fa1aac59f0d79)) (q (w 0x164c26e41ff83b2 0xd7e2cf855286b3 0xd6a1b3c97909f5 0xad4114435b86ae) (w 0x2600480808453 0x6b2040c5030359 0x3cc000436f9ab6 0xdfe079809886f7)))) (q (q (q (w 0x6b21c2ce0b05f1 0x356c17c43879c16 0x358c0d643899c16 0x382c1018dec871f) (w 0xe7e03181ac8723 0x10f2091c1230a8d 0xa9416743a3832a 0xec60fa8234874b)) (q (w 0x19ca1dac75d0359 0x193a1dec6550292 0x3b321e0c06b00fa 0x21d441983c99266) (w 0x360a1e7c3c10c9e 0x5ec10a8883101e 0x143428183bd0cb2 0x11c40e08d7b079e))) (q (q (w 0x4d21dec14901ae 0x203c783806705ba 0x1ac27e81ef06ae 0xd5c0a58f0480cf) (w 0x5ec598874685bb 0x220c111417b8316 0x19c16e817b186a 0x14341de814b09fa)) (q (w 0x85c10640678a06 0x5ec033868e82f7 0x52c09f85090a06 0x7c7664067877a) (w 0x21d443c820d9432 0x4fc06b86851c86 0x20cc10642178296 0x47457e420d90ea))))) (q (q (q (w 0x7c3b0808d025e 0x84c035817f002a 0x3d541414015841a 0xdc177880f0316) (w 0x1ac27e8213002a 0xde26c86fa802b 0xef40338217002a 0xda00ac14b01ae)) (q (w 0x7c4109817b0a06 0x305201bc4fd00d6 0xf0432787cb01f6 0xdc6bd814909fa) (w 0x19e06b814b002a 0xdc03385090cad 0x560a58149002a 0x144457f87c90e45))) (q (q (w 0x4fc34782d70a0a 0x35c4398015010e 0x195c2388015010e 0x560a48015010e) (w 0x5433a88470d51 0xde35580871066 0x3b3407d801f1d95 0x1f443a87cb026e)) (w 0x352201bc833006e 0x40c10a8883101e 0x140c16b86730cee 0x19e33685110a1a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(4,6936786505969716887691),(5,1007731),(6,98967590600851),(7,657604719695413264),(9,11946385495),(10,61029405171737),(11,8121114734),(13,7084391977708732424256),(16,14161666199),(17,15503581298),(18,909811793634459680),(19,65289115477105685801607303),(20,8523359635189950996526),(21,6789163011584847675527),(23,121506236358689),(24,1121523315976298665),(25,14362878139),(26,591800326289641298431027765362),(27,932331441978351649),(28,1099003118413635752),(30,7600927850411183169551),(31,136905372663886),(35,571996610391542078202509271095),(36,1040449721489907826),(37,1824012830304206920),(38,136904365981810),(41,1458299),(42,119307481538614),(43,1116950988214444119),(44,16174653495),(47,44131105699797613446176797),(49,16711630971),(51,62266800860514568295538712),(52,15101149338),(55,134705275699315),(57,132504104542361),(58,864758206584152111),(64,67078129066063),(65,123709487775768),(66,442401),(67,11677851755),(68,1080969473349263407),(69,14362001441),(72,1013428126544494616),(74,1843357),(76,1753174),(77,14563565622),(78,136353804140654),(80,131949583581231),(82,16107331696),(83,1085473624813707417),(84,1040449721490006130),(88,292766414593589277),(89,9187564047071383462002),(92,2474753587291223978450729214271520),(93,1013431426623348850),(97,67077122220111),(98,1040456322922422386),(100,113809789468817),(108,1117025211222253623),(109,534852967607865303783185719431),(110,65591900248762061748813964),(112,123158255755360),(114,1071983716652630151),(115,959382729375531144),(117,127008090284239),(118,972877035583225992),(119,1121528262906446024),(121,67077927714903),(122,136354877866095),(127,15100780696),(130,614091105863399060789456642216),(132,118211057238130),(133,131953073274998),(139,8265006138415385100321),(140,1035941172181123119),(141,995381289220464673),(143,65289927305010855409819782),(145,596759037696458597663236620344),(146,990891434361176217),(147,460557220482111602338044436512),(148,66497783073830679860101260),(150,851216066922536992),(160,8781519476080223051948),(167,9076838540037728886919),(168,136904835915997),(169,102264984354874),(170,15973802098),(171,91819019944070),(172,94018043199622),(173,9150666050922531528751),(174,124804368777350),(175,136904633606246),(176,92918531571846),(177,95117554827398),(178,99515601338502),(180,67078330368055),(182,16175079640),(184,132505379938449),(185,63229301415995),(187,12550561915),(188,120958292738163),(190,8265006132367400755233),(192,594280739692317511422292131887),(193,14429339702),(194,8523413693780991524998),(196,1116998270368292880),(198,1085491220020134095),(200,842267698117304435),(201,131948845064246),(202,14430134386),(203,67078128787503),(204,1008911879848075288),(205,118211392954482),(206,15101214874),(208,8855365002463449587776),(209,1121528813870317737),(210,54408008319310177917214753),(211,7342349141769009684502),(212,131954348826738),(214,8188248174),(215,9187550532977523703974),(216,67077591982135),(217,123159731904608),(218,95669055742090),(219,102266125508746),(220,136903963377778),(221,1121528261228503154),(222,594280740356679555341418758231),(224,1008911879848984609),(225,1080947480969535511),(227,968379483538202688),(228,16577650802),(229,950312853528043545),(230,1117010915625148536),(231,80274080710762),(232,1008924524165546080),(235,544988887400054809),(236,16712130674),(237,131956831371382),(238,64878904459323),(239,75263897376227174674268274),(240,123709622509776),(241,864774697177841687),(243,126457662619766),(244,842271545871089778),(245,1859699),(246,7933009781635583000722),(251,1974497),(252,13691846803),(255,1121523315909525618),(256,1261583),(257,124259243868274),(259,531455546046693398),(260,15101255795),(261,9187564043225642967215),(263,10268844138),(264,1013430877001801873),(270,1008911880117485601),(271,131955220758646),(272,648576626967453725),(275,120959232548978),(276,8892199941072370385011),(277,9187347842403432497266),(278,1071962825931726990),(280,136352327991353),(282,35737886392352),(283,6789163013234316427402),(284,98968060182643),(285,102816350888050),(286,102266662445202),(287,53332220182560),(288,53332488683552),(289,14094540954),(290,16712114290),(291,16174915772),(292,545000433077911608),(293,1116995522328051832),(294,114905475416152),(295,123709018407069),(296,6936809037162194616460),(297,616568497394401282243652223128),(300,1121523315238363340),(301,14295916658),(302,531455546046693414),(303,67078128984111),(304,531455546046595094),(305,531454995955236886),(310,4243043903368260198426),(315,292764215503167505),(317,118211661160562),(320,135803847467122),(322,75264413966151874183045294),(324,136905305268403),(325,134704335839346),(326,837749804771623035),(327,16712056946),(328,549471593488007194),(329,544971293066715168),(330,508967238280806448),(332,123709823811729),(334,7896134300738774040720),(336,102265051373596),(339,75264709041990662532579442),(340,1085494517279621265),(342,8265006138415116664865),(343,8781699620065317871785),(344,53332488618016),(345,14362271850),(348,702640713821331489),(349,58034195383254618657792033),(351,16711688373),(355,67706930105748257946779681),(356,1121528813870309583),(357,16175128690),(358,15101255888),(359,35738154893344),(360,9150233614644433772576),(361,549504033309335631),(362,8781717634463827353766),(363,1425454),(364,544983387358937113),(365,995357646566055968),(367,67078330392679),(368,302093037066712476841127903264),(369,135806129168498),(370,549505682912428097),(372,136905037152370),(376,4868288394206781753577828749377624),(377,67078129066031),(378,67078129016879),(379,136347630067822),(380,7919788142),(386,131956496572530),(387,869298093518168209),(388,1121520016703463538),(389,113811266068650),(390,616568497025389828030118559858),(391,67077927714871),(392,16040018038),(393,1080982120619196528),(394,14429667463),(395,16509780086),(396,126456320417847),(397,1085498914386649202),(398,124259244089458),(400,806209208243904534),(402,134156526518475),(403,1008911880117420065),(404,15839436914),(405,120958762500219),(406,136903762042994),(408,968391028141899890),(409,1121528812528009330),(412,136903694557298),(413,9187564043223227007144),(415,15101264017),(416,120956816351346),(418,544983388365709337),(419,391843407506751510),(420,111611974123661),(422,9187564045975429071022),(423,66498742439654141279289496),(424,118207835881496),(425,63229100089403),(426,9187491977385200500881),(428,4501523526770110160943),(429,67705159069679698469011470),(430,463918595744325646),(431,9113754540136306540724),(432,1099010814995218638),(433,292764215570333721),(434,102815948423283),(435,8486186869434104823887),(436,75264635367604908268863694),(437,1008924524231794712),(438,7121285479051029528691),(439,126452025442351),(441,508942496047685664),(442,4169256924873861890073),(443,1071980420332642446),(445,963872583026892910),(447,117655932395630),(450,15435980910),(451,126452025417838),(452,15435980847),(453,16711950551),(454,132506251927705),(455,102262501171310),(456,126459005321335),(459,1121531562716274869),(461,1116994969887686710),(462,124259243802738),(463,136901680873582),(465,120960708722802),(466,103908211359776),(467,136904365719666),(469,9187496483181502464114),(472,97311141593120),(474,113257885909039),(475,9076843046387410395305),(476,118761685311602),(477,134155586953330),(479,136905036890226),(480,96216864636944),(481,15973671026),(482,15503843442),(483,136904768422002),(484,7637740268269564182666),(486,8892402627797499715784),(490,869295894763380881),(493,13892788359),(494,1117024661869035577),(495,531473140380483606),(496,9076816013242089488498),(498,15101018235),(500,118207634554904),(503,1695883),(504,118208976740466),(506,128107534303346),(507,1108004270018519175),(511,118211527385202),(514,5755821035899322810416),(517,16712073441),(521,118207835979890),(523,75264709114048804916887704),(527,15100747921),(528,136905305325749),(530,126456320417850),(531,75264524642103368145567896),(535,614092616688564651548300476566),(538,1108009765697921138),(540,9076897065390193139826),(541,62265288029301453409869856),(544,8302003222002040750194),(558,64878367170607),(559,123709487816849),(560,544992736429408312),(561,136354877857907),(565,510089329938044392780948045871),(570,118207567454322),(573,6862999537922155176051),(574,1108009763550158962),(575,1116998268892332096),(581,16643973235),(582,13282155690358707970088),(584,1884387),(585,120960709116018),(586,15906513073),(588,8523368657785053610098),(589,6161892629037869097010),(590,6899865994574192230514),(591,8744265651027836411951),(592,136904768684146),(597,1121515067424546930),(603,121502545149984),(604,292766415130460189),(605,436896997979717657),(606,105563519238208),(607,71939572733228474483179691),(610,1040455773166624934),(613,869297544366506156),(617,508966136890122288),(618,544988887400505376),(619,8892380108696830992554),(620,113812339810368),(623,9150666051479267893455),(624,132506252443860),(627,102262836715574),(632,117661637386355),(635,131953878491194),(636,842266599142604915),(655,1121495274805854322),(658,13892796561),(660,69823841881953629843873906),(665,74357535124984718876623054),(667,118207097659506),(668,1121530463204868210),(670,8265073695707928616993),(671,1040449725315539094),(677,14429937839),(679,1843387),(682,4058639516323945988113),(686,8265109705263225643104),(687,968387179918213234),(688,96217804750987),(689,113262180819002),(695,16108011631),(698,126451823632439),(700,436897547668422673),(725,85769491177500),(734,16712081601),(768,869296444452053127),(777,1116998822540845208),(780,16712056955),(782,136902151200949),(783,12550840443),(788,1035908187906162790),(793,1080944184179867760),(794,1286294),(798,702641815480746012),(799,7932942210597533524001),(801,131954348826803),(808,118211661430963),(815,132502896451729),(830,16643973175),(846,842270998531358858),(850,113809789468807),(851,16712081633),(852,80273610948714),(853,1286279),(854,544971292731129894),(855,544988887064903712),(856,436896997308817433),(867,1187979),(874,702641815950508060),(922,609138438938087859467255660712),(940,119304998051895),(942,13825335343),(944,131956832059503),(945,14832836817),(949,131956831797359),(957,1121528813870317752),(962,116562259992721),(963,113809990819886),(966,4464621008333423632416),(969,1108003719524958361),(971,136354878636151),(974,16644751479),(975,16644882551),(979,1108003719860527254),(987,15101296794),(993,15973802199),(994,14429659278),(995,14429667481),(997,13892968602),(1000,123709622509772),(1004,113262248444051),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,837755852756664378),(1011,16711950543),(1013,4464621025927757422624),(1014,15101190297),(1015,123709890855112),(1016,15101305032),(1017,14765531309),(1018,9076766473647597731975),(1025,1843408),(1032,118211392782471),(1033,136904298930380),(1040,80273610948662),(1042,12953444525),(1045,1117015867252219958),(1048,113811198787734),(1049,13892821131),(1050,13893066891),(1052,132505044304011),(1055,864758206584176687),(1059,10537345171),(1060,12550611091),(1063,106115422896282),(1064,12550586510),(1068,1080987069696835665),(1073,136352327721024),(1074,136354475204704),(1075,16510476463),(1081,1008911879848673313),(1082,13892968595),(1088,123708951339183),(1089,132504104575133),(1090,16174817453),(1095,927847088032440384),(1097,927821796849270862),(1100,9113727496545490886798),(1104,16107552879),(1105,86321931640974),(1106,123152752181295),(1107,123156980162656),(1114,4464643554371925901368),(1116,517946946456313882),(1119,1532054),(1120,14429937817),(1122,115462546604170),(1123,8781487945385206186150),(1124,11476877451),(1127,14429937811),(1129,1466515),(1130,132504104665263),(1131,977398780709625990),(1132,120960038035644),(1139,1761427),(1145,106115355795602),(1146,1654941),(1149,12550815914),(1151,1008919573678522415),(1153,16040878255),(1155,828755250638954631),(1156,55616786497414924738887814),(1161,1116998267818156087),(1165,117657945956491),(1166,1286286),(1168,16107815023),(1172,508960090112655377),(1173,123155705282656),(1175,1117016417008984216),(1179,9113529338161618075786),(1184,113259899117592),(1185,132506252443793),(1192,14765670587),(1193,508960090113040416),(1195,132505379938511),(1206,126457662529583),(1208,1071952928111419431),(1216,123709890961623),(1218,616568497505045712391198146712),(1219,1810632),(1220,14094516424),(1228,463901001410535438),(1230,702645114417717281),(1232,9076793497994342793366),(1238,10537255051),(1241,1121531561642565801),(1242,1071960626908471438),(1244,932341341543014542),(1247,9113529338161618182286),(1248,1040449725382910157),(1252,10335953035),(1260,869297544030929050),(1263,15101296841),(1274,1108003719927636118),(1278,16711999663),(1292,13892763793),(1295,86321730297995),(1297,16643973226),(1299,13825335350),(1300,12953518237),(1305,13624361099),(1310,963853893275631759),(1311,1008923974476578905),(1321,9187564043226314031272),(1322,1040450275608019079),(1324,106115422691473),(1327,1121530463808970968),(1328,1044962122311327951),(1333,614090803336724210853124178064),(1334,106115422896285),(1335,134156258123976),(1339,1121528813870391501),(1346,132506252443863),(1347,14765629579),(1349,436896998114123801),(1350,12952510513),(1351,16510673103),(1352,16175079631),(1353,134156526518481),(1358,68010047157495888950247560),(1362,12550643862),(1366,941318849084194848),(1371,8855364955184449650720),(1374,16510755023),(1384,1261591),(1386,14429593735),(1389,16711999695),(1399,1121523315305357481),(1400,1108004270019068057),(1401,14832697501),(1404,12953452701),(1419,9076838533990616080519),(1425,14765605051),(1426,106115422830746),(1433,127008090284167),(1439,136903762043084),(1441,136903761952921),(1442,136902151110809),(1446,5050929127934815294000939356725422),(1452,75264413966151874183364782),(1456,16376365229),(1460,9187564042676491460815),(1462,1121523315305160857),(1467,136905641001160),(1470,508942495779250208),(1480,14094516411),(1481,106115422896298),(1482,16712057047),(1483,11745337483),(1488,114363102445743),(1490,98967590600758),(1493,132502896590993),(1495,10268860558),(1497,14765433011),(1498,14765670547),(1503,102814740168758),(1505,106114684625049),(1506,106114214731921),(1508,106115020071065),(1512,135803042070695),(1524,869296444452053046),(1528,869293696008708231),(1529,486447590205251631),(1543,98416425255046),(1544,69520872417653441661354118),(1546,8781487944834846253198),(1548,11745304711),(1554,11745280145),(1557,1253523),(1564,12617998506),(1573,7084391982655930638369),(1577,8486466157489234174016),(1579,14429692051),(1586,1008891537675518010),(1587,1121502422503882858),(1589,16510673071),(1595,102266125508763),(1605,16175194339),(1612,134156526256300),(1614,6789199049178161004692),(1617,131955220668463),(1619,123709286916241),(1628,1121528814205984944),(1631,1085491220020134100),(1632,16510754991),(1634,136905037152437),(1640,1085495067505451184),(1649,35667112144808293027143702),(1654,1080977166776803382),(1663,10268844167),(1664,1687699),(1665,6309281904905026920462),(1671,126456320352314),(1672,1433739),(1674,131951798304880),(1676,7600923328665922953231),(1689,15503909039),(1694,75264635327080758764904620),(1698,74960263297668294092652576),(1700,810742502202212376),(1703,98967590600810),(1705,927840490828922958),(1706,1035941169227751463),(1709,15435948079),(1710,481917598943272974),(1713,12483256435),(1717,517946396499173398),(1718,136905372475561),(1721,102258205646891),(1724,47153494062834282639663137),(1725,702645114417979425),(1726,517946396499173414),(1746,113812004118673),(1748,11745312913),(1749,10537279627),(1752,12953542813),(1757,1121530463808970936),(1758,116010960453811),(1765,4464575972337149952047),(1767,7600747692134249873486),(1779,4464580493531110973495),(1782,15436791927),(1784,1121530463137374361),(1789,707150363447312490),(1794,1085498367650832557),(1797,15436013683),(1803,106110926061674),(1807,136351925100664),(1811,12483256374),(1812,1080966172666880043),(1813,12953493657),(1819,1080995317645164591),(1823,12953428113),(1829,131953878589552),(1830,126456320450662),(1833,8855504605810728960144),(1839,355820107844632593),(1853,15101075629),(1855,1540283),(1856,15436726383),(1860,106114617516185),(1866,1532061),(1870,105565599522880),(1874,837749804301860987),(1878,126456723005504),(1881,6899865994574729134214),(1884,13825335399),(1894,932341339932147846),(1898,120960708993171),(1904,8265069192107898028065),(1906,14832787606),(1907,1008885488482263073),(1911,44131105699797613446176793),(1914,752164363649351735),(1918,136902151151773),(1921,118209513709706),(1922,113262583472192),(1925,4169428061659701846030),(1926,657605269786771562),(1927,15436013674),(1933,1085494517279613073),(1947,118210050629785),(1952,136353267253359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568376 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14444d68dcf026d 0x2482046c8a305ae 0x19e033808d014e 0x23644985030c65) (w 0x29c03880771856 0x2f240398d5280e3 0xb5c2888ca31106 0x19c4a0807180e2)) (q (w 0x8b201bc015006e 0x195c04385090782 0xc2c343406789fa 0x50c34780870a12) (w 0x86c17681bf00ce 0x35ec039826f034a 0x69c41c4067806e 0x31c0668d790132))) (q (q (w 0x36ec4848695017e 0x35ec343868d07b6 0x69412b82550442 0x21c10d85110a1e) (w 0x235417782eb05ae 0x35ec2fe807300ce 0x13fc32b4067806e 0x1a42039c0670cb2)) (q (w 0x19c03981430b56 0x30ac0074037806e 0x19e1938b970d56 0xf6c00780c70a79) (w 0x144432783271066 0x540cc806705ae 0xc9a033c471006e 0x2e5c44740738c6a)))) (q (q (q (w 0x32c06387dd1066 0xc9c033814d00e6 0x5423880370332 0x19e0cb8892806f) (w 0xa42053cded0359 0x6b206bc6ad12e2 0x1140ae4103802a 0x1aac6d884430406)) (q (w 0x239c0ca80fd123a 0x35ec56a86d4823b 0x4be09f88e7023a 0x5ee56a88e70da9) (w 0x5a432e41a79af6 0x6fc0b481cc837f 0x52400a80850016 0x4be09f81a7025e))) (q (q (w 0xbe20a4c407054d 0x21408e81a78b26 0x5ee09f817b002a 0xe7a0dfc5930239) (w 0x6fc08e823914da 0x5ec6bd8efd18ae 0x4760978015010a 0xdaa097c59303b9)) (q (w 0x19c208ec471023a 0x315c2ae417b8106 0xec1288008837f 0x28a4099813503a2) (w 0x2608e80fd058a 0x233c63289c90fbd 0x194a01dcad5050e 0x24345813b0366))))) (q (q (q (q (w 0x842004c11d02f6 0x6b20d9c33f1302 0xd6435441cd9946 0x57410181d18ba6) (w 0x2b5404288e702a6 0x1444097820283bb 0x1b40ae87e11126 0x774099813501a2)) (q (w 0x4ca097cad5010a 0x56408888fb1e06 0x4bc56a88cf03bb 0x4ec341412f8d8e) (w 0x19f40d641f18c92 0x8462c9838e841b 0x103433e845d0d1d 0x86e08d80ba842f))) (q (q (w 0x21416682170906 0x5ec09781f10012 0x86c2434217823a 0x117432b421b8906) (w 0x4ec10d840d0cfa 0x7c40048085042e 0x3fc08e817b025e 0xc540ee412f8012)) (q (w 0xdb408441dd8222 0x4d40ee8043008a 0x4be09788cf0222 0x77634a813b0cb9) (w 0x120c243802f0175 0x240f0802f8012 0xf94490816883c3 0x22040f083990a96)))) (q (q (q (w 0xbc20687d103ba 0x4740bd808501fe 0x6cc09782d70012 0x14c0d640098012) (w 0x121c05d8482805f 0xac003411d881e 0xfe2015c0cf0c02 0xf6c1b8800f04f6)) (q (w 0x4be0e480cd0f8a 0x18f20bdc53700fd 0x9ec3ef814308d2 0xdc409783f90f26) (w 0x1f1c3e2804107b6 0x3340e4811d0786 0x240c10141dd8012 0x1040ee817b0222))) (q (q (w 0xf0c00487c70f8a 0x79457c81a482f7 0x2f2070ce8901c2 0x1401586011452) (w 0x18a478586328057 0x1464097849108fa 0xb5c015807f157a 0x5ec3f9822701c2)) (q (w 0x72419883c3023a 0x10402d80cd010a 0xae00487c70f8a 0x1f844cc8a8d1171) (w 0x8e40c28b930c52 0x2f616b815d02b2 0x345e182751939 0xf6c05e400d813e)))))) (q (q (q (q (q (w 0x3c43e2804100b6 0x28a4483409f8f8e 0x27c03f8601000e 0x1f1402080cd001a) (w 0x27e3f980078f8e 0xbb44d08e5306bd 0xb0c442846908ce 0x1c219811b02ce)) (q (w 0x3343e38085013e 0x1e01580091c56 0x1c603e80710359 0x1c46bc82091255) (w 0x3a2460c847b001a 0x164c003854b104a 0x10406680850056 0x2471587c70f8a))) (q (q (w 0x8f40e8839c800f 0xb5c006815d0fc2 0x309456a8a591c7e 0x3340428e2b000e) (w 0x243e387c50082 0x262078a9c800f 0x19419380d30c69 0x24039400d800e)) (q (w 0x4cc0088065000e 0x103c006400981a6 0x44069800901da 0x19540a687388013) (w 0xc640d6400d8e06 0xae00580488023 0x260698009026d 0xb5c4c08a850399)))) (q (q (q (w 0x19403b80790382 0x1c0428593026e 0x1c60698b330012 0xac03880d30151) (w 0x3b94241402b81a6 0xbe2038c0d307e6 0x1dc16b807912da 0x74038840d08c6)) (q (w 0x1c00480650382 0x7606981370056 0x2a141d483430925 0x110405d81c90f4e) (w 0x2456a81c101a6 0x704166801d000e 0x26003800915aa 0x18f4042826d0405))) (q (q (w 0x3f425e815302ba 0x1c0ce80f1021e 0x21200ec8e70012 0x12f40a9863d04da) (w 0x1c078810f01fa 0x740ca88e70012 0x18f409e83508057 0x2672032c8e70012)) (q (w 0x19603287c70d8e 0x20c09d86c70c95 0x19434287dd0f8e 0x1964738009000e) (w 0x11444ef834f049d 0xebc01580650f8e 0x19c16b401d803a 0xfa42c98c250192))))) (q (q (q (q (w 0x52c1018085001e 0x1f7c3ee815d029a 0x744738009000e 0x3b842c981968057) (w 0x3342098a1f010a 0x2e5c16b83ef000e 0x69c00a88fe80cb 0xfbc5cb82d70332)) (q (w 0x1264197808e802b 0x1164579849107fe 0x541d1820308aa 0x704030804f010a) (w 0x74003802b00ca 0x18415d87de802b 0x87419380cd0262 0x239c0048007002a))) (q (q (w 0xaec4954015803a 0x54087802b81fa 0x2400388e7003a 0x13e1da82d6802b) (w 0x9fa032c9f50601 0xecc074802d02ca 0x329c08f83cb01ce 0x2400383950742)) (q (w 0x121c066840f06aa 0x2eac16b402d881e 0x224c0ac8511011a 0x1c628381ac80cf) (w 0x3f4005845b0745 0x54003801d043a 0x104c23a802a80e7 0x334004800711ce)))) (q (q (q (w 0x7400a800b00e6 0x5446781ec802b 0x43409a80450086 0x1f146a4401d802a) (w 0x5940b08163028e 0x1f742a5800f00fe 0x240038015119e 0xb422f863e801f)) (q (w 0x1c00a88cf0fba 0x3e00e800f0012 0x2a946d28eef07d1 0x233c00788350fba) (w 0x760048007002a 0x18fc31e802d00bd 0x3c41a87dd003a 0x544678009000e))) (q (q (w 0xec6258132801f 0x1c10e8327019a 0x2600780150012 0x7040df814b038d) (w 0x3c0048f370332 0x23ea003c007002a 0x34c46781591e06 0x18a2004cdab154a)) (q (w 0x61416b857504be 0x1f844108ea51d9a 0x80a007cad502ba 0x80a00ac15d0016) (w 0x6b40ae88210b26 0x36ac00a800f00ce 0x260048ad518ae 0xae2007c26704c1))))))) (q (q (q (q (q (q (w 0x766d880158d8e 0x1aa409980cb0ce9 0x1a3c00e8111027e 0x2c029823b1b62) (w 0xae46988f2803b 0xcaa00ec053003a 0x1aac146402d8682 0x1aac0e7403b9856)) (q (w 0x1a3c01d823b00bf 0x1c144398ee7028a 0x11c4029800b003a 0x4cc063805e803b) (w 0x3e407b86a88077 0xed201dc6ab0076 0xec347405f87de 0x1c144398ee7028a))) (q (q (w 0x64786403b88e2 0x1c84169874c80cf 0x353a039c78502e2 0xec15e82c1178a) (w 0x84c112810a8107 0x1446a7826f05ce 0xc1c00382b3003a 0x372028c03b0106)) (q (w 0x37ea033ca1900ce 0x1c82013c3d5004e 0x9c3b1806705a6 0x2d43a681210256) (w 0xf541738d4f044a 0xc1c00382b3003a 0x9e028803b0106 0x19e3b180e3012d)))) (q (q (q (w 0x24c06d80410d51 0x4ac2228067049a 0x1d441fe80510242 0x864003808b04f2) (w 0xc1c013826f1a9e 0x25a033c03b0106 0x19c05b80df00e6 0x9c1378d4f0432)) (q (w 0xc1c00382b3003a 0x9e028803b0106 0x9c05781010241 0x19d2013c08300a2) (w 0xacc00e80270206 0xdc0d64027800e 0x1c159801d004e 0x13a00ac015004f))) (q (q (w 0x1aa40638a19184a 0xacc00e8cff002a 0x195c09f8675000e 0x56013868f0286) (w 0x760298c2b11e5 0xf6c61583ef0d51 0x5411f83810e42 0x1c82013c20f0cae)) (q (w 0x95c6a740378af2 0xee17585cb1366 0xf6c3e5807d1821 0x13e6ad8e8105ae) (w 0x16942ce80570e5d 0x10405586a880a3 0x2bc43e38a550083 0xea02bc7c5019a))))) (q (q (q (q (w 0x9e45a282eb038a 0x1cbc1fe87510077 0x13c1fd805100ae 0x102013c287004e) (w 0x1f1457887c707ee 0xec3a883fd0e5e 0x9c0d6403b87f6 0x1aa200ec287003a)) (q (w 0x7140c88d4f120e 0x2d1430e81d905d6 0x9e6d8884904f2 0x1d441fe88c10e5d) (w 0x1bc2013c03b004e 0xee065801d117e 0x21243548835006d 0x7437880270076))) (q (q (w 0x761078657002a 0xacc511841500ad 0x7600e85851e1e 0x80a013ccc105ad) (w 0x240c78782f90a96 0x28fc5ca8d3309fa 0x19d4201875108e2 0x33043a64037803a)) (q (w 0x1c8401b801512a6 0x10600580f28077 0x1c82027c32100a5 0x27f428e874519c6) (w 0x3041598037051e 0x1b6c00e86750e5e 0xee433803a80a3 0x84c3a689290cad)))) (q (q (q (w 0x15ba02bc015042a 0xec2ce80410b7a 0x2ada01dc72f00a2 0x545ca8cc10a3a) (w 0xee01d80370b3e 0x6b47408aad19a1 0x15c3a282df0e9a 0xdc01d87511446)) (q (w 0x13042304051802a 0x1d44135874500a2 0xec36d801d0cea 0x19d2028cd33006e) (w 0x19e36d801d1516 0x5fc0888077137d 0xeb421e8bb50d52 0x1443978d1100ce))) (q (q (w 0xdc00a84b718d6 0xabc08284be80cf 0x5bc16c407389ae 0xcc039854305aa) (w 0xb7c061874d0e42 0x1cbc033874500ae 0x288c01b831100a2 0x7433a803b0ea2)) (q (w 0x30410340378db6 0x19d413580518e5e 0x14c11786db003a 0xd414b855e80af) (w 0x15c0ca83c30336 0x344430f81e917e2 0x14c01d8a230ea2 0x14201ac0370016)))))) (q (q (q (q (q (w 0x9ac51180350406 0x7433a803b0ea2 0x14c117800b0db6 0x2c0118491006e) (w 0xacc0d64035806e 0x16f44504037972a 0xde01a8619006e 0xdc28c8f0f0621)) (q (w 0x1cbc32887f48077 0x98c36d80bf0182 0x187c00583ef03d2 0x7433a860b00c6) (w 0xd416b874502ea 0xdc28c8f0f0db6 0xde01d8053045e 0x2e4435481111465))) (q (q (w 0xfec51f86510772 0x2c0bb861f00a6 0x319c2e6403b80c6 0x90c1fa89d9167e) (w 0x2c0ec811507e2 0x18c30f80530ca2 0x144088855e80a3 0x146031800b006e)) (q (w 0x214202bc1cb1189 0x9402b80451236 0xec028872f0222 0x1b6c00a847100c6) (w 0x9601b801d0cea 0x28fc4a985bd0e99 0x1c8400e801508e2 0x254c70b403b806e)))) (q (q (q (w 0xdc39085a9002a 0xc3417e849880a3 0xfc44ec4057967e 0x2bbc3548d4f0222) (w 0x164c78783b90956 0x1441fd81ad0db6 0xb5c01b875d0fb2 0x146012803b006a)) (q (w 0xd416b80370769 0x31424c4025804a 0x80c0a485930eb2 0x1bc401285931e1e) (w 0x1b6c01d859f00a2 0x22841658d5a804b 0xde16b81ad1ad6 0x1a3c00e80250c25))) (q (q (w 0x288c01a80368077 0x19d4012875104d6 0x6d201bc6db003a 0x1bc4083829f00be) (w 0x288c01a82d7006e 0xec15e816b004a 0x116c11340378d1e 0x2fc31a40518016)) (q (w 0x1a3c01d8051006e 0x13f43e18d5a806f 0x1d4401a816905ae 0x1b6c060872f004a) (w 0xf8201dc01d0cea 0x654248847d0222 0x2c02484130392 0x2fc060872f0076))))) (q (q (q (q (w 0xee00e86750db6 0x6b2024c26b009d 0x12e0258637091a 0x924025831f047d) (w 0x15b45b08d4f030e 0x100c135803505ae 0x1d44511803b0092 0x1b6c00e8675004a)) (q (w 0x11242238743002a 0x22d401b8445044e 0x1d44511840304d6 0x1b6c00e8675004a) (w 0x12e1818344806f 0x1d4420180370481 0x5400e8675004a 0x940eb8750806f))) (q (q (w 0x14600a801d0cea 0x5a40bc82291141 0x35ac37880331daa 0x12401b8051088a) (w 0x1d44511826b0076 0x7433a8035004a 0x7d4091401d8db6 0xb941be823509fa)) (q (w 0x54170874d047e 0x2c2c9801d0e0a 0x113c0c68eb8804b 0xde0d582d6806b) (w 0xee0dc81510941 0x1ac2028ce270359 0x387c0d6405f98a6 0x9ac02781ac80cf)))) (q (q (q (w 0xb0c0dd82ec809f 0x20e27b81ac80e7 0xb5a046c1b10131 0xbd4382408f83de) (w 0x25e65180b88127 0xff404fc0eb0001 0x81411a40a987f6 0x2be0c986d28157)) (q (w 0x1baa040c0810db9 0xb5a05ac6f709aa 0x24dc0a740b78a36 0x6b203dc07b02fe) (w 0x8c16b40b981b2 0x1e742c681828047 0x1bc54988028177 0xbe2037c44f03ee))) (q (q (w 0xf940d640bd8916 0x316005821e8187 0x1c636c80710db5 0x3261ef83ad0339) (w 0xde2069c51705ad 0xa2c19240db92ae 0x37e3cf81ac81bb 0x2d32070c063070d)) (q (w 0x34cc16b40e38822 0xbf4208849881cf 0xcb41b440e985f6 0x14e2076c195048a) (w 0x654122832d0a66 0x32e427a8ba481e7 0x1dec105841704e6 0x131c2ce809b0346)))))))) (q (q (q (q (q (q (q (w 0x3e627381ac81ef 0x16740ca830900ad 0x26c075837a80af 0x21c00a88a68203) (w 0x5600a873a8207 0x2d200ec01d0e75 0xf2460a40b5888a 0x14743e5807d10ea)) (q (w 0x13405688f2820b 0xac02940ad874e 0xcdc1a584928057 0x164c00082591382) (w 0x41e18c867d0b32 0x42e08280870039 0xac08381ad07de 0x4362488390820f))) (q (q (w 0xf1404d8591013d 0xac08581ad021a 0xbaa015c10707de 0x381419d8271072e) (w 0x27e2ce8d6d098e 0x2c2c9802b043d 0x2c2c981e6820f 0x16410a81408217)) (q (w 0x42c28981a7010e 0x21e083801d0056 0x832083c4910159 0x340447980531242) (w 0x42c039822a8217 0x6a40158d0111e6 0x1cc69e410b810e 0x2b41228107094e)))) (q (q (q (w 0x23cc0174073851e 0x3a042de867d1a02 0xac043810b0596 0x21e289809e805f) (w 0x3572028ca2700a1 0xbb416b81fd007a 0x38fc16188250c8e 0x122c15f8aef174a)) (q (w 0x1b3436e80511c16 0xbda01ec09b003a 0x289c713803d0b7a 0x201ec02b005e) (w 0x1cc37086af0306 0x14204fc6d719da 0x432028c02f0056 0x27c02880ad8596))) (q (q (w 0xae015802f007a 0xf61d38dbd0099 0xb5a008c0630021 0x1dc16b405182fe) (w 0x1fe0e9807e80ef 0xb5a04fc1d30369 0x74c3b5410783e6 0x1ae03582d68217)) (q (w 0x228203ec07d05ad 0x226416b410d83a6 0x47e48182d6823b 0xb5a090c9b505ad) (w 0x74c5ac41239372 0x4be0e9869c8257 0xb5a098c1d30309 0x20c416b413b9832))))) (q (q (q (q (w 0x4fe5d082d6827b 0x10e20a0c1d314a5 0x74c759414383a6 0xc601882d6828b) (w 0xb5a0a3c1d30939 0x36a416b414b9e36 0x5463e582d6829f 0xb5a0a9c1d30fb1)) (q (w 0x136416b415d876e 0x5960e9834c82c3 0xb5a0b4c1d30e69 0x2e5c16b41718cbe) (w 0x5ee0e9828482f3 0xa720bfc1d30379 0x74c265418583a6 0x63629f82d6830f))) (q (q (w 0xb5a023c04705ad 0x3b3416b40e581ca 0x64e2a582d68323 0xb5a0cbc56105ad) (w 0x305416b417d82fa 0x66e46382d68333 0x38a0d2c9fd05ad 0x74c08140e383a6)) (q (w 0x41608282d68207 0xb5a03dc07b05ad 0x344416b40f781ee 0x35e06b82d6834f) (w 0x412045c0070115 0x2ddc2e5410587de 0x28f409a41ab899a 0xaa0d8c0070266)))) (q (q (q (w 0x832015c02f010a 0x1ca017c02b07ca 0xbc01583e5061e 0x13dc017c02f0b7a) (w 0x2fc0b78346836b 0x137c09b81990132 0x24840f5807d02a2 0x6d427e8233021a)) (q (w 0x5520dac02f0ade 0x24820dcc56f09fa 0xac0dc81b50fce 0xbe01581f7005e) (w 0x1c63cf8e2700e1 0x5cc36641b5805e 0x1bc03941738db2 0x6d435381b50056))) (q (q (w 0x2fa411b41b58056 0x1edc5358ba5021e 0x60c4ef82990fe6 0x6a404a844f1a02) (w 0x1bc0da83c5060a 0x552087c02b005e 0xac087851300de 0x39ec5d2406f836a)) (q (w 0x25402a8aef057e 0x6d4037808700e6 0x262015c02b005e 0x3c409e402f9bce) (w 0x1566b580d7017e 0xc9a037c02b107d 0x1f41bb4073908e 0x1f8c0a740878726)))))) (q (q (q (q (q (w 0x45c0a6813b0c92 0xac37586e3055a 0x3c60fa836281af 0x1bea087c91b032d) (w 0x1fba09dc7070fd6 0x267449789430296 0x6ac2e6414b800e 0xcea0a6c59d1686)) (q (w 0x2d0c3bd8b6d04e6 0x3be17e80ee832f 0x6a66b1859303b5 0x702087c787021d) (w 0x1ae035817d00e6 0x54409b849b0331 0x248427b823300fa 0x6a42c980b70422))) (q (q (w 0x1ce2c98d630142 0x5f61d382890079 0x80c01741a980e6 0x1cc72684910986) (w 0x18c70f86f30dc6 0x1bac04180230056 0xb7c377402f80e6 0x20e1f286f70046)) (q (w 0x12440ff840d0119 0xf9404181ab8352 0x20e37984f700e6 0x166421280e70131) (w 0x3512017c083005e 0x1b8c379802f03f6 0x18c17940838056 0x3ae29480ea81cf)))) (q (q (q (w 0xdcc152849f077d 0x52407586e7036b 0x124407385990132 0x1cc04181d90352) (w 0xbc379802b0dc6 0x6ac37b40838dd6 0x13dc03983e50f1a 0xbc379802b0dc6)) (q (w 0x15c04c402f8106 0x166427b80c280af 0x49411e40838116 0x14c22d80fd0682) (w 0x1cc1568117035a 0xbc045859909ee 0x20c01740e78056 0x15bc106402f81ce))) (q (q (w 0xa8407e814e8107 0x2ac32b82cf0556 0x1754134801516fa 0x2ae74e8e1f1c96) (w 0x20e015802f0106 0x19f405080730045 0x5ac1a440838106 0xd040a78129047a)) (q (w 0x28622d80fd11ea 0xbc01580ab0105 0x6a40d284908107 0x1cc1e240ab8106) (w 0x39e04181a90922 0xbc207ec7590075 0xec47a844507f6 0x13b4277833505d2))))) (q (q (q (q (w 0x1d3439e8e2917e6 0xac07380fd05e6 0x12240398063005e 0x43404181a90922) (w 0x8c0ed40838156 0x20c1f280730cfa 0x6a401184908157 0x20a055c0730156)) (q (w 0x2ae055810d0186 0x16642ba80570cf9 0x20c01780730156 0x1f40cc813c805f) (w 0xbc74e80b880af 0x58478240738056 0x3a7403a802b00e6 0xbc06c802b0e0a))) (q (q (w 0x1d66b1820c80e7 0xfbc5d7807b0321 0x63203dc1eb00fa 0x3c40474047808e) (w 0x20e01780d3036e 0x1f403d866707de 0x35c03a8d0f0ac6 0x2ae039802f00b2)) (q (w 0x4fc333804b0131 0x158c1c987ed008e 0x1bdc05580751a1e 0x12e0f5802f00e6) (w 0x1f4134823300a9 0x34c03980f51d02 0x1d40258d63005e 0x16477a819a80ab)))) (q (q (q (w 0x9a4025802f01a6 0x1cc13483b100e6 0x20c08786948157 0x1ec118867b0972) (w 0x2ac7a0807d008e 0xbc02c802b00aa 0x1d402581eb00e6 0x5e40b88326808f)) (q (w 0x66400f815701aa 0x1ac09b81350146 0x34c0158047000e 0xe3407f401f805e) (w 0x106408d84e08097 0x5b4025814b083e 0x11c04381ad1d02 0x1cc06c8d63003e))) (q (q (w 0xd8200fc02f01a6 0xb8c1408105016a 0x36437b82e500a6 0xf0c04c802700e6) (w 0x11e01780d3003e 0x4fc06d84950651 0x23c091810717a2 0x8c02c807d097e)) (q (w 0xbc06983c3004e 0x6b405080528097 0x15600f802f01b2 0x83415082ab0525) (w 0x364023805500ce 0x12c740802f00e6 0x472023c01f0046 0x1ac09b813518ee))))))) (q (q (q (q (q (q (w 0x1640238023004e 0x9e00f802f0056 0x364011804b03cd 0xbc01383e5003e) (w 0xbc06c806e803f 0x116c0164027803e 0x372c726402d9ac6 0x14c117801f00e6)) (q (w 0x12e1498072808f 0xaa40fc89870655 0x1cc1d8802f048e 0x1cc134801f024e) (w 0x9c023804b054a 0x9e01780d900ce 0x1d44489802502a9 0x1d7445287510152))) (q (q (w 0x9c27e8d5b0a16 0x45a013c01f0056 0x54015802d0baa 0x3640138103035a) (w 0x2e200ac01f005e 0x9e017801507ca 0x7c0138a910eb9 0x4400ac02f002a)) (q (w 0x4418781548023 0xbc069801500c6 0x53459f8426803f 0x5ec27981a30316) (w 0x144c0d781650282 0xb240764027898e 0x6b42cc8099005b 0x7c008802703d6)))) (q (q (q (w 0x7e00a8063005e 0x15fc6be82651b75 0xc40d7833b02de 0x131c069805903d6) (w 0x5bc05f80568063 0x343c6ad8d7d1ad6 0x5427e828f1d02 0x10542788b42808f)) (q (w 0xa3c02382670cea 0x3a042868507007e 0xbc0158ead02be 0xfe00f84fd002a) (w 0xc437586b10ccd 0x33142798b3f0132 0x36ec1918273079a 0xc0c19d857f14be))) (q (q (w 0x7ac01384b502ba 0x54263859d00b2 0x13f40118031805e 0x8d2023c03f003e) (w 0x131c1e3826503aa 0x2cc139851e8097 0x974060822f0cea 0x12c132805904c2)) (q (w 0x264023850b0e0a 0x131c01883c7005a 0x7c27e85fd007e 0x7e00a802f0056) (w 0x57c7408b690069 0x7c00a802f0022 0xe9c5d9803c8023 0x65c129402d889e))))) (q (q (q (q (w 0x16742638a771026 0x164015801f0022 0x235a008c015005e 0x12d4548816d00a2) (w 0x7ac01881af004e 0x144c2ce8011000e 0xbc00a803f098e 0xbc01f851302aa)) (q (w 0x5612d843c8023 0x3ba00fc01102e5 0xd4c366402f85fe 0xc600886d90db6) (w 0x4436c850f01bd 0x447134035820a 0x142c0088101006a 0xbd40824035820a))) (q (q (w 0x389c36d80350176 0x38401ac0110dc2 0x4436e8505007b 0x14141bd403f820a) (w 0xfc0be8034808f 0x143c01e403f8922 0xa3c08280110db2 0xf601a803f0a2a)) (q (w 0x25434081fb0161 0x1b3c36686dd007f 0xf2025c0110056 0x38a01ac03515b6) (w 0x2bc1cd403d899a 0x3e2028c0350022 0x1560088035015e 0x14402a81a51c15)))) (q (q (q (w 0x15600886d680a3 0x155432380090809 0x1b4c3668ca31ae6 0x1b3c01a805103f6) (w 0x11c00886dd0056 0x14400886dd09ce 0x440c1800980aa 0x1460088182808f)) (q (w 0x389c0d680231bd9 0x2401a8011015e 0x6d44154055808e 0x1b3c3698ced047e) (w 0x2401a80110056 0x254a004c04700aa 0x1b72023c6d31056 0x4436b80110012))) (q (q (w 0xd43b0801e8013 0x1b4c1f2808080ab 0x15e00480350022 0x14602a80510f2e) (w 0xa3c08f802d0011 0x22016c05500a2 0xb6016804b8096 0xb402b848b0045)) (q (w 0x1b3c01f86cc80a3 0x14400480110056 0x201fc0110dba 0xfc02b85910716) (w 0x12c01140018012 0x440428001005a 0x4401580f68003 0x289c00b40098002)))))) (q (q (q (q (q (w 0x5e01a80110dc2 0xae01a8011144d 0x3a0400b8009003d 0x2600b80350012) (w 0x144c26381eb0255 0xc400080110136 0x1c2004c0170012 0x240aa40118022)) (q (w 0x4600080110a26 0xac03180ad0359 0x600080090022 0x2600083c30065) (w 0x2008c2b70001 0x454000401783d2 0xae0898000803f 0x2016c1110001))) (q (q (w 0xa6c000403181f6 0xfe14f8000806b 0x2025c2a30001 0xad40004037806e) (w 0x1565df800080a3 0x202bcb250001 0x30e40004059825e 0x19e21a800080c7)) (q (w 0x2035c1430001 0x92c000406f828a 0x1ce0a3800080e3 0x203ac9510001) (w 0x39fc000407b9646 0x20e2a780008103 0x2043c1530001 0x13e4000408f8636)))) (q (q (q (w 0x26e1b28000812b 0x2050c61f0001 0x213c00040398072 0xce01980008147) (w 0x2054c1770001 0x23ec00040ab9d2a 0x2be6258000815b 0x2058c1870001)) (q (w 0xa400040b38326 0x6e00d80008053 0x205ac8510001 0x23644c440018626) (w 0x1964fa8065130e 0x24aa023c0470db9 0xb40a840af815e 0x3a0405980a68173))) (q (q (w 0x69c00b40b98172 0x2e605c80530016 0x2e401680770269 0x56225801480ef) (w 0xfe03e8121007d 0x2dc01b80e502c5 0xae015801f00ee 0xfc04c85910189)) (q (w 0x2cc01480370056 0x1dc0118077016e 0xa401b809a8047 0x8c16580770166) (w 0x190c058402380ee 0x63c0b4402982d6 0x14642d284c514c2 0xde17a801c8057))))) (q (q (q (q (w 0x252008c0110841 0x6403f403f82b2 0x1ba03bc1350266 0x186011813500c2) (w 0x261c0378a870601 0xf40118087005e 0x26401181eb0b3a 0x1411c8058805f)) (q (w 0x44011802f0006 0x382c08c402f805a 0x104011800b005e 0x8e40b5809e805f) (w 0x1c1a01ec059012a 0x2a3c017401b8036 0x8c08683850b3a 0x1e3425e402f817a))) (q (q (w 0x15603880551a2a 0xbe011810d005d 0xfe04a88c9007d 0x19b2013c0270045) (w 0xfa007cd55001e 0xf201fc023010e 0xfc001c003000a 0x4c41c3403f8046)) (q (w 0x2c0f5803f0046 0xfbc6078058807f 0xfc1bf40598046 0xfe01180030016) (w 0xfa038c02705ed 0x8c3ae803f805a 0x7ac0988d5a80fb 0x1f603e803f0046)))) (q (q (q (w 0x244c3a883fd0049 0x356c45286db004e 0xbc03e809903d6 0xc011803f0a16) (w 0x252001c02d0046 0x211c16340258086 0x6403683270382 0x9e1f78133026a)) (q (w 0x8c01482390145 0x2c0f580710006 0x2c1c380230eba 0xdfc47380230eba) (w 0xb4011800b0eba 0x4c470582f48053 0x20440f5800b003a 0xb401480030046))) (q (q (w 0x2c01b80228053 0xc01480990b22 0x96012803c8007 0x1b3c3698e5f0c8d) (w 0x8c3ae82f90b26 0xc0d98095033e 0x8c3ae800b06fe 0xc473837e8007)) (q (w 0xe011875d0016 0x8c0f5802b0711 0xbd435440298006 0xa40208098805f) (w 0x195c13b86da8053 0xa428587050cea 0xa600185250046 0x2c00183ef005d))))))))) (q (q (q (q (q (q (w 0x33406580990b22 0x8c0148c2b0266 0x303c04f80ac8007 0x6401189c91c7e) (w 0x92005c133026a 0x4cc09a802301a2 0xa402c81848053 0x4d400c80230016)) (q (w 0x30ac012400b8266 0xc01181350016 0xe41d54003805a 0x9140ef89850017) (w 0xa61ba8000804b 0x14c32880f3085d 0x7242488067063a 0xb6c1d1402f8006))) (q (q (w 0xc0008007005a 0xc07686fb0073 0x1bec4a98000807b 0x1bfc3858403000e) (w 0x2fc024403f8cd2 0xfc1658093005e 0xc01e88630e16 0x1bfc36786690046)) (q (w 0x19a425d86fe805f 0x6c40028072807b 0x8740e080311392 0x17a002c0030046) (w 0x1401e81a10596 0xbc04c86cf0006 0x2662017c6690dfe 0x134a01ec0891a32)))) (q (q (q (w 0x13bc044864b0706 0x10743f88a6f0532 0x1bec122830503fe 0xc1478e370e0e) (w 0xfe01786a70046 0x10600d84bd0269 0x12601681950339 0xb4064405f8006)) (q (w 0x17c04c81e30802 0x1c2c431802f0cd2 0x111403d402f807e 0x12c02d8d02807f) (w 0x1b5a02dc0230272 0x8c01c867106ea 0xbc0018001000e 0xc00080070876))) (q (q (w 0x157a003c023005e 0xe601681091466 0x9f40b383a51931 0x914008802504ca) (w 0x1400181d9005e 0x13c3aa405f800e 0x2df436e86770386 0x1c04c879d000a)) (q (w 0x8c651805f0462 0xc01c4007805e 0xce41fd8366809f 0x94026827d075a) (w 0x23c645809903b2 0xb2c02781d90c1a 0x3a012c0070006 0x9433686d30182))))) (q (q (q (q (w 0x13c6f680990046 0x1c00182cb005e 0x18c1f8855e800f 0x176c03a400f805a) (w 0x28432883bb001e 0x960d6800f80a6 0xb3c027c2a50101 0x140038231005e)) (q (w 0x14353840b000b 0xed406e8012800f 0x113c034819d0132 0x8c00280030092) (w 0x4e003879d005a 0x4c04880290305 0x6c4002802f0006 0x4e0168023010e))) (q (q (w 0xcf448d80450169 0x1a465f842b05f6 0xb400a8049089e 0x1400380130006) (w 0x1e12283ba800b 0x4e00183c50009 0xb41f786a500dd 0x13403580210046)) (q (w 0x7642488023048a 0x5600280130006 0xb41f78811002d 0x4d2010c00300a6) (w 0xb41f7801700f2 0x16001800500a6 0x54002879f06dd 0xc32002c0230026)))) (q (q (q (w 0x76407481950486 0x8401c40138006 0x5600280330006 0x4a010c22f04c5) (w 0x142c009c08d005a 0x540118005003a 0xa424880068053 0x5401480a70006)) (q (w 0x8c002801d0a16 0x8c01b8004800f 0x1600a80070cfa 0x4d448d801900e5) (w 0x1e00180230266 0xc14784fd0025 0x4c1c580a68027 0x4e001828f09fa))) (q (q (w 0x19f400181c9062d 0xb400340138026 0x540028013000f 0x140018182800b) (w 0x115c0054005800e 0xec1228b431be2 0x1e00280030022 0xccc21184d10941)) (q (w 0x2e0028003009a 0x466aa86ad0e4d 0xd6c1588335007d 0x5606586a48027) (w 0x6600182cb000d 0x32c04c80590275 0x6c01680b5019a 0x2a400286ff0e16)))))) (q (q (q (q (q (w 0x7ec09680808037 0x138c14a401d8046 0x17dc009873b06b6 0x62411a401383f6) (w 0x4e0fd801300ba 0x6e00c801d0035 0x1b741ee8ad1040d 0x14c11785f50036)) (q (w 0xc165802d0032 0xfbc00a80728033 0x34544e48632802b 0xaa00dc0a519fe) (w 0x6423f401d81d6 0xa60118007021a 0x21943708ced012d 0xcc400e82f30cfa))) (q (q (w 0xc01180cd0002 0x2740038019000a 0x1c08680190052 0xb400a40018046) (w 0x1e00280030046 0x600182cb0001 0x5601383db015d 0xc9c67f80af00c1)) (q (w 0x140008c2b0156 0xa3c0038e368003 0x6600080030046 0x76367803d0e05) (w 0x16c02580c702b1 0x9e0018017000a 0x33fc615805500c1 0x42014c0050046)))) (q (q (q (w 0x5fc0c080470026 0x14c007822f0132 0xc42c801d02b6 0x6401480010922) (w 0x12007c0070046 0x1b1c01340118036 0x7ec0028cff005a 0x33fc61580110082)) (q (w 0x4011810b000a 0xd7401882008023 0x341938ee110b2 0x3c04580150022) (w 0x1ca007c001000a 0xc011802d0d8e 0x2a008c00519fe 0x2e000800f0922))) (q (q (w 0x8c4b680030049 0x4005879f0922 0x1bfc2358702801f 0x8c02782d08027) (w 0x2c00780990026 0x1c01180010022 0x10c010804a800f 0x4cc03b8135017e)) (q (w 0x542ca803102ea 0x34193808b010a 0x8c0008011000e 0xd2000c083000a) (w 0x1e0018159002e 0xc00f83f100ad 0x1a005c0010066 0x21c0ca800b162e))))) (q (q (w 0x182c02880050046 0x401980030012 0x1940678016800f 0x140ca800b073a) (w 0xc74004860b00a2 0x124400080330006 0x2002c0070003 0x18005078a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h125 h126 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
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
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568376 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1199,Z2233,(R u63 Z3243 63)⟩,⟨Z353,(R Z1443 u91 91),(R (R Z2482 u111 111) u128 128),(R Z3944 u91 91)⟩,⟨(R u109 Z651 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2811 63),Z4071⟩,⟨(R Z964 u91 91),Z2020,(R u126 Z3010 126),(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1226,Z2268,Z3325⟩,⟨(R u65 Z441 65),(R Z1498 u125 125),(R Z2616 u179 179),Z3994⟩,⟨(R Z718 u80 80),(R u98 Z1826 98),Z2859,(R Z4109 u117 117)⟩,⟨Z1025,Z2055,(R u127 Z3055 127),Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R Z1285 u91 91),(R (R u109 Z2327 109) u125 125),Z3896⟩,⟨Z522,Z1540,Z2647,Z4025⟩,⟨Z791,(R u34 Z1917 34),(R Z2906 u128 128),Z4139⟩,⟨(R u82 Z1108 82),(R Z2114 u97 97),Z3112,(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1366 u155 155),(R u126 Z2369 126),Z3921⟩,⟨Z607,(R Z1630 u160 160),Z2705,(R Z4048 u91 91)⟩,⟨(R u82 Z901 82),Z1985,Z2958,(R u82 Z901 82)⟩,⟨Z1159,(R Z2195 u171 171),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2253,(R (R u63 Z3247 63) u191 191)⟩,⟨Z386,Z1452,Z2488,Z3950⟩,⟨(R u79 Z656 79),Z1778,(R u63 Z2820 63),Z4076⟩,⟨(R u82 Z997 82),Z2040,(R u63 Z3023 63),(R u82 Z997 82)⟩⟩,⟨⟨Z173,Z1230,Z2272,Z3495⟩,⟨(R u65 Z449 65),Z1502,Z2623,Z4006⟩,⟨Z722,(R u98 Z1837 98),(R Z2883 u184 184),Z4115⟩,⟨Z1039,Z2060,Z3071,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2344,Z3902⟩,⟨Z542,(R u126 Z1546 126),Z2679,Z4031⟩,⟨Z795,(R u98 Z1938 98),(R Z2911 u128 128),Z4155⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),(R Z3119 u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨Z333,Z1401,(R u126 Z2375 126),Z3925⟩,⟨(R Z614 u80 80),(R (R Z1654 u95 95) u128 128),(R Z2722 u181 181),Z4054⟩,⟨(R u82 Z907 82),Z1994,(R Z2963 u125 125),(R u82 Z907 82)⟩,⟨Z1171,Z2210,(R (R u126 Z3229 126) u128 128),Z1171⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1215,Z2257,(R u63 Z3270 63)⟩,⟨Z402,(R Z1473 u157 157),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3957⟩,⟨(R u109 (R u79 Z660 79) 109),Z1789,(R u63 Z2826 63),Z4085⟩,⟨(R u82 Z1007 82),Z2044,(R u63 Z3030 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z187,Z1239,(R u109 Z2307 109),Z3756⟩,⟨Z491,Z1528,Z2639,Z4012⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1841 98),Z2889,Z4120⟩,⟨Z1063,Z2093,(R Z3094 u188 188),Z1063⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R u109 Z2359 109),Z3907⟩,⟨(R u79 Z551 79),(R u63 Z1562 63),Z2690,(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R Z2934 u185 185),(R Z4160 u117 117)⟩,⟨Z1126,(R u98 Z2158 98),(R u63 Z3135 63),Z1126⟩⟩,⟨⟨(R u79 Z340 79),Z1433,Z2435,Z3931⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R Z2779 u62 62),(R Z4060 u117 117)⟩,⟨Z922,Z2003,(R Z2991 u62 62),Z922⟩,⟨(R Z1180 u95 95),(R Z2217 u111 111),(R u63 Z3235 63),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1222,Z2262,(R u63 Z3274 63)⟩,⟨(R u1 Z420 1),(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3984 u91 91)⟩,⟨Z703,(R Z1794 u97 97),(R u127 Z2849 127),Z4099⟩,⟨(R u82 Z1011 82),Z2051,(R u63 Z3037 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z194,Z1268,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3817⟩,⟨(R Z506 u66 66),(R u126 Z1535 126),Z2643,Z4019⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u109 Z1887 109),Z2897,Z4135⟩,⟨(R Z1075 u117 117),(R u109 Z2102 109),Z3101,(R Z1075 u117 117)⟩⟩,⟨⟨(R Z299 u66 66),Z1337,(R u109 Z2364 109),Z3914⟩,⟨Z594,Z1606,(R Z2694 u114 114),(R Z4044 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u167 167),Z2941,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1153 u151 151),Z2170,(R u126 Z3221 126),(R Z1153 u151 151)⟩⟩,⟨⟨(R u79 Z344 79),Z1439,(R Z2459 u176 176),Z3937⟩,⟨(R u79 Z646 79),(R u34 (R Z1729 u2 2) 34),(R u126 Z2799 126),Z4065⟩,⟨Z949,(R Z2009 u111 111),(R u126 Z2997 126),Z949⟩,⟨Z1190,(R Z2222 u111 111),(R u63 Z3239 63),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1200,Z2242,(R u63 Z3244 63)⟩,⟨Z382,(R Z1444 u91 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3945⟩,⟨Z652,Z1746,(R u63 Z2814 63),Z4073⟩,⟨(R Z967 u91 91),Z2021,(R Z3015 u114 114),(R Z967 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2269,Z3328⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),(R Z2619 u179 179),Z3995⟩,⟨(R Z719 u80 80),(R u98 Z1827 98),Z2869,Z4110⟩,⟨Z1027,Z2056,(R u127 Z3056 127),Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3899⟩,⟨Z528,(R u126 Z1541 126),Z2652,Z4028⟩,⟨Z792,(R u98 Z1932 98),(R Z2907 u128 128),(R Z4143 u117 117)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3113,(R u82 Z1109 82)⟩⟩,⟨⟨Z330,(R Z1367 u155 155),Z2370,Z3922⟩,⟨Z611,(R Z1631 u160 160),Z2708,Z4050⟩,⟨(R u82 Z902 82),Z1987,(R Z2959 u125 125),(R u82 Z902 82)⟩,⟨Z1161,(R Z2196 u171 171),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,Z2254,(R u127 Z3257 127)⟩,⟨Z398,(R Z1469 u157 157),Z2499,Z3952⟩,⟨(R u109 (R u79 Z657 79) 109),Z1779,(R u63 Z2821 63),Z4077⟩,⟨(R u82 Z998 82),Z2041,(R u63 Z3024 63),(R u82 Z998 82)⟩⟩,⟨⟨Z175,Z1231,Z2273,Z3496⟩,⟨(R u65 Z450 65),Z1503,Z2629,(R Z4007 u117 117)⟩,⟨(R Z723 u80 80),(R u98 Z1838 98),(R Z2884 u184 184),Z4116⟩,⟨Z1051,Z2063,Z3079,Z1051⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R u109 Z2356 109),Z3903⟩,⟨(R u79 Z543 79),Z1547,Z2680,Z4032⟩,⟨Z796,(R u98 Z1942 98),Z2912,Z4156⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),(R Z3120 u128 128),(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1404,(R u63 Z2388 63),Z3926⟩,⟨Z615,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2724 u181 181),Z4056⟩,⟨(R u82 Z910 82),Z1996,(R Z2964 u125 125),(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2211,(R u63 Z3232 63),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1216,Z2258,(R u63 Z3271 63)⟩,⟨(R Z403 u80 80),Z1479,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3958⟩,⟨(R u109 Z663 109),Z1790,(R u127 Z2837 127),Z4091⟩,⟨(R u82 Z1008 82),Z2045,(R u63 Z3031 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1248,(R u109 Z2309 109),Z3765⟩,⟨Z495,Z1529,Z2640,Z4014⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1850,Z2891,Z4121⟩,⟨(R Z1071 u117 117),Z2094,(R Z3096 u188 188),(R Z1071 u117 117)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R u126 (R u109 Z2361 109) 126),Z3909⟩,⟨(R u79 Z556 79),(R u63 Z1566 63),Z2691,(R Z4038 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R Z2935 u185 185),Z4162⟩,⟨Z1129,(R u98 Z2160 98),(R u63 Z3137 63),Z1129⟩⟩,⟨⟨(R u79 Z341 79),Z1436,(R Z2456 u176 176),Z3934⟩,⟨Z624,(R u34 (R u1 Z1666 1) 34),(R u126 Z2793 126),Z4061⟩,⟨Z934,(R Z2005 u111 111),(R u126 Z2992 126),Z934⟩,⟨(R Z1181 u95 95),(R Z2218 u111 111),(R u63 Z3236 63),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1223,Z2265,Z3317⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨Z704,(R Z1795 u97 97),(R u127 Z2850 127),Z4103⟩,⟨(R u82 Z1012 82),Z2052,(R u127 Z3045 127),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1280,(R (R u109 Z2324 109) u111 111),Z3842⟩,⟨(R Z509 u66 66),(R u126 Z1536 126),Z2644,Z4020⟩,⟨Z788,(R u109 Z1893 109),Z2898,(R Z4136 u117 117)⟩,⟨(R u18 Z1087 18),(R u109 Z2103 109),Z3105,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,Z1356,(R u126 (R u109 Z2365 109) 126),Z3915⟩,⟨Z595,(R Z1627 u160 160),(R Z2696 u114 114),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u167 167),Z2942,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1154 u151 151),Z2183,(R u126 Z3222 126),(R Z1154 u151 151)⟩⟩,⟨⟨Z345,Z1440,(R Z2460 u176 176),Z3938⟩,⟨(R u79 Z647 79),(R u98 Z1735 98),(R (R Z2802 u114 114) u117 117),Z4067⟩,⟨Z950,(R Z2010 u111 111),(R u126 Z2998 126),Z950⟩,⟨Z1191,Z2223,(R u63 Z3240 63),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1202,Z2250,(R u63 Z3245 63)⟩,⟨Z383,(R Z1445 u91 91),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3946⟩,⟨(R u109 Z653 109),Z1763,(R u63 Z2815 63),(R Z4074 u117 117)⟩,⟨(R Z969 u91 91),Z2031,Z3018,(R Z969 u91 91)⟩⟩,⟨⟨Z139,Z1228,Z2270,Z3488⟩,⟨(R u65 Z446 65),Z1500,(R Z2620 u179 179),Z3996⟩,⟨(R Z720 u80 80),(R u98 Z1828 98),(R Z2880 u184 184),Z4111⟩,⟨Z1037,Z2057,(R u127 Z3061 127),Z1037⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),Z2329,Z3900⟩,⟨Z532,(R u126 Z1542 126),Z2670,(R Z4029 u117 117)⟩,⟨Z793,(R u98 Z1936 98),(R Z2909 u128 128),(R Z4153 u117 117)⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3117,(R u82 Z1113 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1394,(R u126 Z2371 126),(R Z3923 u91 91)⟩,⟨(R Z612 u80 80),Z1643,Z2709,Z4051⟩,⟨(R u82 Z903 82),Z1988,(R Z2960 u125 125),(R u82 Z903 82)⟩,⟨Z1165,Z2199,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z1165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2255,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨(R Z400 u80 80),(R Z1470 u157 157),Z2511,Z3955⟩,⟨(R u79 Z658 79),Z1780,(R u63 Z2823 63),Z4079⟩,⟨(R u82 Z999 82),Z2042,(R u63 Z3025 63),(R u82 Z999 82)⟩⟩,⟨⟨Z184,Z1234,Z2274,Z3559⟩,⟨(R u65 Z452 65),Z1512,Z2630,(R Z4008 u117 117)⟩,⟨(R u79 Z761 79),(R u98 Z1839 98),Z2886,Z4118⟩,⟨Z1052,Z2064,(R Z3092 u188 188),Z1052⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R u109 Z2357 109),Z3904⟩,⟨(R u79 Z545 79),(R u63 Z1557 63),Z2681,(R Z4034 u91 91)⟩,⟨Z797,(R u98 Z1943 98),Z2919,(R Z4158 u117 117)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),(R Z3122 u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1413,(R u63 Z2390 63),Z3928⟩,⟨(R Z616 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2726 u181 181),Z4057⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1997,Z2965,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R Z1177 u95 95),Z2212,(R u63 Z3233 63),(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1217,Z2259,(R u63 Z3272 63)⟩,⟨(R Z404 u80 80),Z1481,(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R u109 Z664 109),Z1791,(R u127 Z2840 127),(R Z4093 u117 117)⟩,⟨(R u82 Z1009 82),Z2046,(R u63 Z3035 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1260,(R u109 Z2311 109),Z3773⟩,⟨Z497,(R u126 Z1530 126),Z2641,(R Z4017 u91 91)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1852,Z2892,Z4122⟩,⟨(R Z1072 u117 117),(R u109 Z2096 109),Z3099,(R Z1072 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),(R u109 Z2362 109),Z3912⟩,⟨(R Z562 u91 91),(R u63 Z1568 63),Z2692,(R Z4039 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R Z2938 u185 185),Z4163⟩,⟨Z1136,(R u98 Z2161 98),(R u63 Z3139 63),Z1136⟩⟩,⟨⟨Z342,Z1437,(R Z2457 u176 176),(R Z3935 u117 117)⟩,⟨Z626,(R u34 (R u1 Z1668 1) 34),(R u126 Z2794 126),Z4062⟩,⟨Z935,(R Z2006 u111 111),Z2994,Z935⟩,⟨Z1182,(R Z2219 u111 111),(R u63 Z3237 63),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1224,Z2266,Z3318⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),Z2594,Z3986⟩,⟨Z705,(R Z1796 u97 97),(R u127 Z2852 127),Z4105⟩,⟨Z1021,Z2053,(R u127 Z3049 127),Z1021⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u91 91),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3866⟩,⟨(R Z510 u66 66),Z1538,Z2645,Z4022⟩,⟨Z789,(R (R Z1901 u97 97) u117 117),Z2901,Z4137⟩,⟨(R u82 Z1103 82),Z2106,Z3106,(R u82 Z1103 82)⟩⟩,⟨⟨Z310,(R Z1363 u155 155),(R u126 Z2367 126),Z3916⟩,⟨Z600,(R Z1628 u160 160),(R Z2697 u114 114),(R Z4046 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u167 167),Z2948,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1155 u151 151),(R Z2191 u171 171),(R u126 Z3223 126),(R Z1155 u151 151)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1441 u91 91),(R Z2461 u176 176),Z3942⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1736 98),Z2806,Z4068⟩,⟨Z953,Z2011,(R u126 Z3003 126),Z953⟩,⟨Z1192,Z2229,(R u63 Z3241 63),Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1210,Z2252,(R u63 Z3246 63)⟩,⟨Z385,Z1447,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3949⟩,⟨(R u109 Z654 109),Z1777,(R u63 Z2817 63),Z4075⟩,⟨Z970,Z2039,(R u63 Z3019 63),Z970⟩⟩,⟨⟨Z172,Z1229,Z2271,Z3493⟩,⟨(R u65 Z447 65),Z1501,Z2621,Z4000⟩,⟨(R Z721 u80 80),(R u98 Z1836 98),(R Z2881 u184 184),Z4112⟩,⟨Z1038,Z2059,(R Z3068 u91 91),Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2342,(R Z3901 u91 91)⟩,⟨(R u79 Z539 79),(R u126 Z1545 126),Z2678,Z4030⟩,⟨Z794,(R u98 Z1937 98),(R Z2910 u128 128),Z4154⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),(R Z3118 u128 128),(R u82 Z1114 82)⟩⟩,⟨⟨Z332,Z1400,(R u126 Z2374 126),Z3924⟩,⟨(R Z613 u80 80),(R (R Z1653 u80 80) u95 95),(R Z2721 u181 181),Z4053⟩,⟨(R u82 Z906 82),Z1991,(R Z2961 u125 125),(R u82 Z906 82)⟩,⟨Z1168,Z2200,(R u126 (R Z3228 u125 125) 126),Z1168⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1214,Z2256,(R u63 Z3269 63)⟩,⟨(R Z401 u80 80),(R Z1471 u157 157),Z2512,(R Z3956 u117 117)⟩,⟨(R u109 (R u79 Z659 79) 109),Z1781,(R u63 Z2824 63),Z4081⟩,⟨(R u82 Z1000 82),Z2043,(R u63 Z3029 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z186,Z1235,Z2275,Z3639⟩,⟨Z486,Z1527,Z2632,Z4010⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1840 98),Z2888,(R Z4119 u117 117)⟩,⟨Z1057,(R u109 Z2091 109),(R Z3093 u188 188),Z1057⟩⟩,⟨⟨Z275,(R u82 Z1325 82),(R u126 (R u109 Z2358 109) 126),Z3906⟩,⟨Z547,(R u63 Z1560 63),Z2682,(R Z4035 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R Z2933 u185 185),(R Z4159 u117 117)⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),(R Z3123 u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨Z336,Z1432,(R u63 Z2399 63),Z3929⟩,⟨(R Z617 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2753,Z4059⟩,⟨Z917,Z2000,Z2969,Z917⟩,⟨(R Z1179 u95 95),Z2216,(R u63 Z3234 63),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,Z2261,(R u63 Z3273 63)⟩,⟨(R Z405 u80 80),Z1490,(R u34 (R u18 Z2557 18) 34),Z3982⟩,⟨Z702,Z1792,(R u127 Z2841 127),Z4095⟩,⟨(R u82 Z1010 82),Z2047,(R u63 Z3036 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1267,(R u109 Z2320 109),Z3799⟩,⟨Z498,(R u126 Z1533 126),Z2642,Z4018⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u109 Z1880 109),Z2895,Z4133⟩,⟨(R Z1074 u117 117),(R u109 Z2097 109),Z3100,(R Z1074 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),(R u126 (R u109 Z2363 109) 126),(R Z3913 u117 117)⟩,⟨Z565,(R u63 Z1571 63),Z2693,(R Z4041 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z2940,Z4165⟩,⟨(R Z1151 u151 151),Z2166,(R u126 Z3220 126),(R Z1151 u151 151)⟩⟩,⟨⟨(R u79 Z343 79),Z1438,(R Z2458 u176 176),Z3936⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1669 1) 34),Z2795,Z4063⟩,⟨Z937,(R Z2008 u111 111),Z2995,Z937⟩,⟨Z1187,(R Z2221 u111 111),(R u63 Z3238 63),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1225,Z2267,Z3324⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R Z2615 u179 179),Z3988⟩,⟨Z716,(R u34 Z1811 34),(R Z2855 u117 117),Z4108⟩,⟨Z1023,Z2054,(R u127 Z3050 127),Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R Z1283 u91 91),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3895⟩,⟨Z512,(R u126 Z1539 126),Z2646,Z4023⟩,⟨Z790,Z1905,Z2904,Z4138⟩,⟨(R u82 Z1107 82),(R u109 Z2109 109),Z3111,(R u82 Z1107 82)⟩⟩,⟨⟨Z319,(R Z1364 u155 155),Z2368,Z3918⟩,⟨Z605,(R Z1629 u160 160),(R Z2699 u114 114),(R Z4047 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u167 167),Z2954,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,(R Z2193 u171 171),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1158⟩⟩,⟨⟨Z349,(R Z1442 u91 91),Z2472,Z3943⟩,⟨Z650,(R u98 Z1739 98),(R u63 Z2808 63),Z4070⟩,⟨Z962,Z2019,(R u126 Z3004 126),Z962⟩,⟨Z1197,Z2230,(R u63 Z3242 63),Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
