import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1864070 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1859779) (lf 3490145) (lf 9518817198302440800262)) (node (lf 1237015) (lf 16443482325) (lf 100066027552796) (lf 1237015)) (node (lf 1876137) (lf 8929260084949279064226) (lf 15369453626) (lf 1876137)) (node (lf 6863008549520194945170) (lf 1099011914909499570) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 11208351879) (lf 127008023044231) (lf 3482023) (lf 11208351879)) (node (lf 1253401) (lf 66526963769369) (lf 14631067738) (lf 1253401)) (node (lf 15637749927) (lf 66528037642343) (lf 16241942642) (lf 15637749927)) (node (lf 828762948696850582) (lf 1693419987324829752) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 13624270987) (lf 14832738507) (lf 3506557) (lf 13624270987)) (node (lf 14698127515) (lf 1558296054712582170) (lf 119858445107246) (lf 14698127515)) (node (lf 1417357) (lf 1062978719843958954) (lf 131956025983066) (lf 1417357)) (node (lf 16711622837) (lf 3293443) (lf 16711622837) (lf 16711622837))) (node (node (lf 96766755192972) (lf 102158438020455122562727954) (lf 133050571571216) (lf 96766755192972)) (node (lf 10335993998) (lf 139103053766861) (lf 123157516910646) (lf 10335993998)) (node (lf 16174686383) (lf 1892559) (lf 16913309820) (lf 16174686383)) (node (lf 2072757) (lf 3162451) (lf 2072757) (lf 2072757)))) (node (node (node (lf 1597575) (lf 1679561) (lf 3195235) (lf 1597575)) (node (lf 10268893331) (lf 1540279456911474710) (lf 123155772080156) (lf 10268893331)) (node (lf 1368103) (lf 1908965) (lf 133053390143546) (lf 1368103)) (node (lf 12416622771) (lf 68727597867123) (lf 12416622771) (lf 12416622771))) (node (node (lf 13356032135) (lf 14564270279) (lf 3424633) (lf 13356032135)) (node (lf 119309428007063) (lf 123709622509721) (lf 15704809578) (lf 119309428007063)) (node (lf 15637881001) (lf 136905372803241) (lf 15369617486) (lf 15637881001)) (node (lf 100617260679318) (lf 136905574121656) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 9731956875) (lf 1504245711217672206) (lf 85771570872336) (lf 9731956875)) (node (lf 14698111115) (lf 120960977617050) (lf 126455514972206) (lf 14698111115)) (node (lf 11879702699) (lf 68727060930637) (lf 15369764960) (lf 11879702699)) (node (lf 9150418326558640242840) (lf 3383707) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 10134659219) (lf 133605092909203) (lf 10939990040) (lf 10134659219)) (node (lf 53328528744465) (lf 9298154428528259072156) (lf 128655075131446) (lf 53328528744465)) (node (lf 16174686377) (lf 62129722695729) (lf 133057014022256) (lf 16174686377)) (node (lf 1135009372759752860) (lf 3473751) (lf 1135009372759752860) (lf 1135009372759752860)))) (node (node (node (lf 1597587) (lf 1876173) (lf 3506535) (lf 1597587)) (node (lf 12282159251) (lf 972895731106496662) (lf 11678277678) (lf 12282159251)) (node (lf 127005875364007) (lf 1612345848116297766) (lf 14362894422) (lf 127005875364007)) (node (lf 16443187381) (lf 136905641320661) (lf 16443187381) (lf 16443187381))) (node (node (lf 900812294115631238) (lf 50033081294923) (lf 3539321) (lf 900812294115631238)) (node (lf 972878684850667656) (lf 123709622395033) (lf 16644333688) (lf 972878684850667656)) (node (lf 129205167022219) (lf 1925227) (lf 123159664394326) (lf 129205167022219)) (node (lf 66524279021593) (lf 2072701) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 11745222795) (lf 6510206993) (lf 102264245534736) (lf 11745222795)) (node (lf 8043618171440365453450) (lf 68725987057755) (lf 136351119769646) (lf 8043618171440365453450)) (node (lf 11745419407) (lf 9298226494919463764140) (lf 133055940280416) (lf 11745419407)) (node (lf 12550758555) (lf 3309861) (lf 12550758555) (lf 12550758555))) (node (node (lf 14161207443) (lf 8929206032956583854226) (lf 13087473688) (lf 14161207443)) (node (lf 1400995) (lf 15101296856) (lf 138550679928886) (lf 1400995)) (node (lf 102816619602099) (lf 1666395641519816786) (lf 102816619602099) (lf 102816619602099)) (node (lf 1515697) (lf 3440987) (lf 1515697) (lf 1515697)))) (node (node (node (lf 9597689991) (lf 56630151028807) (lf 3375473) (lf 9597689991)) (node (lf 14429642887) (lf 1777753) (lf 12483584058) (lf 14429642887)) (node (lf 1384489) (lf 15504007335) (lf 15436636262) (lf 1384489)) (node (lf 3825655847) (lf 9298276040562678857908) (lf 3825655847) (lf 3825655847))) (node (node (lf 9597722763) (lf 129207314784459) (lf 3391869) (lf 9597722763)) (node (lf 50031738724379) (lf 9150593986187708924056) (lf 11677491246) (lf 50031738724379)) (node (lf 8633913991695749628042) (lf 15906726091) (lf 136353804124246) (lf 8633913991695749628042)) (node (lf 12416639129) (lf 208915598770268) (lf 12416639129) (lf 12416639129))) (node (node (lf 13892968591) (lf 1728595) (lf 123154966773776) (lf 13892968591)) (node (lf 10403111055) (lf 123709890977997) (lf 13087719478) (lf 10403111055)) (node (lf 62125695688721) (lf 1974447) (lf 15705350250) (lf 62125695688721)) (node (lf 1532077) (lf 3178821) (lf 1532077) (lf 1532077))) (node (node (lf 15944596496403) (lf 14295916693) (lf 131951596797976) (lf 15944596496403)) (node (lf 1417379) (lf 63229100089443) (lf 117660227125306) (lf 1417379)) (node (lf 102816619585683) (lf 133605898215603) (lf 102816619585683) (lf 102816619585683)) (node (lf 811075) (lf 3375457) (lf 811075) (lf 811075))))) (node (node (node (node (lf 1138823) (lf 11953940565911115726914) (lf 3514795) (lf 1138823)) (node (lf 47830433718279) (lf 14832803989) (lf 102265050841116) (lf 47830433718279)) (node (lf 1482925) (lf 827491) (lf 126456320278586) (lf 1482925)) (node (lf 8929043885775664726162) (lf 1099011914909499570) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 13355835527) (lf 8486430125394151096454) (lf 3359091) (lf 13355835527)) (node (lf 31338296188951) (lf 123709622509781) (lf 15033720928) (lf 31338296188951)) (node (lf 12416589993) (lf 66528037642281) (lf 16644595832) (lf 12416589993)) (node (lf 101167352135846) (lf 136905641107641) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 11476885643) (lf 15906611405) (lf 3539325) (lf 11476885643)) (node (lf 12550627475) (lf 121510733373595) (lf 123156980039726) (lf 12550627475)) (node (lf 1941677) (lf 1941613) (lf 133055537627226) (lf 1941677)) (node (lf 12416524441) (lf 3350935) (lf 12416524441) (lf 12416524441))) (node (node (lf 96766755176584) (lf 133605092925651) (lf 136349106503696) (lf 96766755176584)) (node (lf 18143888220177) (lf 139103322218709) (lf 12214640694) (lf 18143888220177)) (node (lf 11879686289) (lf 1892527) (lf 131956831289446) (lf 11879686289)) (node (lf 1417373) (lf 3359063) (lf 1417373) (lf 1417373)))) (node (node (node (lf 1204363) (lf 1745097) (lf 3342691) (lf 1204363)) (node (lf 10268893319) (lf 1540279456911376406) (lf 15369207836) (lf 10268893319)) (node (lf 100617059377319) (lf 1941733) (lf 136351925076026) (lf 100617059377319)) (node (lf 1482931) (lf 68727597867093) (lf 1482931) (lf 1482931))) (node (node (lf 13745036271623) (lf 15638143177) (lf 3449251) (lf 13745036271623)) (node (lf 828746454143238280) (lf 136904298930389) (lf 16107044899) (lf 828746454143238280)) (node (lf 15637749897) (lf 8855486620552901755048) (lf 126457662455886) (lf 15637749897)) (node (lf 1515577) (lf 136905573990584) (lf 1515577) (lf 1515577))) (node (node (lf 9731956871) (lf 113813011087502) (lf 10939924496) (lf 9731956871)) (node (lf 14698373275) (lf 120960977551514) (lf 128654538260526) (lf 14698373275)) (node (lf 97318524477583) (lf 68727060930605) (lf 126458870415456) (lf 97318524477583)) (node (lf 1531963) (lf 3211543) (lf 1531963) (lf 1531963))) (node (node (lf 10403094675) (lf 133605361344659) (lf 95667712540696) (lf 10403094675)) (node (lf 417827) (lf 1843297) (lf 131953610063926) (lf 417827)) (node (lf 16174686353) (lf 1657386792527921200) (lf 136355548954736) (lf 16174686353)) (node (lf 483383) (lf 3490135) (lf 483383) (lf 483383)))) (node (node (node (lf 873787397950750854) (lf 1876181) (lf 3359083) (lf 873787397950750854)) (node (lf 14429642899) (lf 118761685926038) (lf 12214255651) (lf 14429642899)) (node (lf 127005875298439) (lf 1612345848116068390) (lf 14631329882) (lf 127005875298439)) (node (lf 1482901) (lf 136905641320629) (lf 1482901) (lf 1482901))) (node (node (lf 900812294652502150) (lf 58829174317131) (lf 3187075) (lf 900812294652502150)) (node (lf 972878684850651272) (lf 136904298930329) (lf 16912769148) (lf 972878684850651272)) (node (lf 6862972516324592599178) (lf 1630362445917470794) (lf 15369683030) (lf 6862972516324592599178)) (node (lf 12416639157) (lf 1711436585663037532) (lf 12416639157) (lf 12416639157))) (node (node (lf 13892706443) (lf 7583948817) (lf 13087408144) (lf 13892706443)) (node (lf 10537361557) (lf 53332555816989) (lf 138550143057966) (lf 10537361557)) (node (lf 792729753094504590) (lf 1974507) (lf 136354475212896) (lf 792729753094504590)) (node (lf 102816351084699) (lf 3326245) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12013756563) (lf 14564368595) (lf 117657945423896) (lf 12013756563)) (node (lf 1466531) (lf 1843420) (lf 12482797626) (lf 1466531)) (node (lf 100617462112403) (lf 1666395090623021106) (lf 100617462112403) (lf 100617462112403)) (node (lf 1507504) (lf 3490139) (lf 1507504) (lf 1507504)))) (node (node (node (lf 10134560903) (lf 56630687948871) (lf 3408241) (lf 10134560903)) (node (lf 14429905047) (lf 66526963769431) (lf 1597603) (lf 14429905047)) (node (lf 3825606697) (lf 127008828350631) (lf 15705071722) (lf 3825606697)) (node (lf 3825655831) (lf 2039929) (lf 3825655831) (lf 3825655831))) (node (node (lf 10403029131) (lf 129207314768011) (lf 3416479) (lf 10403029131)) (node (lf 10537361555) (lf 1794139) (lf 13087653934) (lf 10537361555)) (node (lf 1417261) (lf 15772442827) (lf 138552827412566) (lf 1417261)) (node (lf 16711622839) (lf 16980549853) (lf 16711622839) (lf 16711622839))) (node (node (lf 7600842263877932630150) (lf 50033618231379) (lf 15369109520) (lf 7600842263877932630150)) (node (lf 1261718) (lf 139103322218715) (lf 113261912113206) (lf 1261718)) (node (lf 11879702701) (lf 1925351) (lf 16108003440) (lf 11879702701)) (node (lf 1532061) (lf 3293509) (lf 1532061) (lf 1532061))) (node (node (lf 46731190542357) (lf 14832836821) (lf 136349643374616) (lf 46731190542357)) (node (lf 1482915) (lf 106994141352965631956762658) (lf 119859250413626) (lf 1482915)) (node (lf 133603213631667) (lf 134156727894226) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630403) (lf 3408225) (lf 1630403) (lf 1630403))))) (node (node (node (node (lf 1204359) (lf 1646787) (lf 3539297) (lf 1204359)) (node (lf 47832447000599) (lf 16443416725) (lf 13087506460) (lf 47832447000599)) (node (lf 1876149) (lf 958565) (lf 128655343566906) (lf 1876149)) (node (lf 8929061900174174208146) (lf 133605831098546) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 11208417415) (lf 1646665) (lf 3375481) (lf 11208417415)) (node (lf 84628054252200188107210772) (lf 123709622509769) (lf 1876131) (lf 84628054252200188107210772)) (node (lf 11879653513) (lf 136905372803303) (lf 16913031292) (lf 11879653513)) (node (lf 101167352135830) (lf 136904835801273) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13624369291) (lf 14832738445) (lf 3383707) (lf 13624369291)) (node (lf 14698111123) (lf 120960977617098) (lf 11677769774) (lf 14698111123)) (node (lf 1433647) (lf 68727060930667) (lf 136354072559706) (lf 1433647)) (node (lf 16711622825) (lf 3449251) (lf 16711622825) (lf 16711622825))) (node (node (lf 1812127763) (lf 133605361361107) (lf 138548129792016) (lf 1812127763)) (node (lf 53328528777241) (lf 139103322218701) (lf 15369420854) (lf 53328528777241)) (node (lf 16174686381) (lf 1695919) (lf 131957099724906) (lf 16174686381)) (node (lf 2072749) (lf 3408215) (lf 2072749) (lf 2072749)))) (node (node (node (lf 1335435) (lf 1876169) (lf 3359079) (lf 1335435)) (node (lf 12282175639) (lf 119311441748119) (lf 138548935098396) (lf 12282175639)) (node (lf 127005875314855) (lf 2007269) (lf 138550948364346) (lf 127005875314855)) (node (lf 16443154611) (lf 68727597867061) (lf 16443154611) (lf 16443154611))) (node (node (lf 40133852274697) (lf 14564270217) (lf 3473785) (lf 40133852274697)) (node (lf 972861642219094152) (lf 123709622493337) (lf 16107462768) (lf 972861642219094152)) (node (lf 96218878664843) (lf 9150634525732254580904) (lf 131955220676686) (lf 96218878664843)) (node (lf 66524279136297) (lf 136904768684216) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 11745239183) (lf 7583948873) (lf 95667175669776) (lf 11745239183)) (node (lf 120409073868947) (lf 120410617757850) (lf 131953073193006) (lf 120409073868947)) (node (lf 11879702695) (lf 132507057873101) (lf 128657893703776) (lf 11879702695)) (node (lf 12550824107) (lf 3522841) (lf 12550824107) (lf 12550824107))) (node (node (lf 10403111059) (lf 8043744303020015894674) (lf 100065759117336) (lf 10403111059)) (node (lf 811043) (lf 1585320401323098144) (lf 133053121708086) (lf 811043)) (node (lf 8855234388183685070992) (lf 132506990739632) (lf 138554572243056) (lf 8855234388183685070992)) (node (lf 483375) (lf 3359067) (lf 483375) (lf 483375)))) (node (node (node (lf 1105927) (lf 1026937276964864194) (lf 3391851) (lf 1105927)) (node (lf 118209782145171) (lf 118761685827734) (lf 12215148598) (lf 118209782145171)) (node (lf 8486285992611741450374) (lf 15638257831) (lf 15033983072) (lf 8486285992611741450374)) (node (lf 2007221) (lf 139104664576213) (lf 2007221) (lf 2007221))) (node (node (lf 1138699) (lf 58829979639883) (lf 3219847) (lf 1138699)) (node (lf 1269787) (lf 8265118743802991411352) (lf 100067235512366) (lf 1269787)) (node (lf 8633859947400709554314) (lf 1630362445917470762) (lf 131955757547606) (lf 8633859947400709554314)) (node (lf 136901614297269) (lf 208915598835820) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 11745222791) (lf 7584096329) (lf 113259361976336) (lf 11745222791)) (node (lf 14832345237) (lf 68725718605853) (lf 102266795671606) (lf 14832345237)) (node (lf 1450033) (lf 1974503) (lf 138553498501216) (lf 1450033)) (node (lf 102816283967642) (lf 3309875) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 14832804051) (lf 123155503644696) (lf 14161240211)) (node (lf 1859747) (lf 1843416) (lf 13087752250) (lf 1859747)) (node (lf 133602945179827) (lf 134706483716307) (lf 133602945179827) (lf 133602945179827)) (node (lf 614467) (lf 3539291) (lf 614467) (lf 614467)))) (node (node (node (lf 11208302727) (lf 47834057990151) (lf 3441009) (lf 11208302727)) (node (lf 118209782145159) (lf 53332287348761) (lf 13825761358) (lf 118209782145159)) (node (lf 11879653543) (lf 15503777959) (lf 16107044931) (lf 11879653543)) (node (lf 101717107957911) (lf 1693419988130267224) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 10403045515) (lf 8634004080183119200394) (lf 3441021) (lf 10403045515)) (node (lf 10537361547) (lf 1558296054712647754) (lf 113261375242286) (lf 10537361547)) (node (lf 1417387) (lf 15772442795) (lf 123159932829786) (lf 1417387)) (node (lf 136901614297241) (lf 139104597410012) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 97316511015049) (lf 63228026216531) (lf 126453501706256) (lf 97316511015049)) (node (lf 1261710) (lf 123709890977949) (lf 117659958689846) (lf 1261710)) (node (lf 11879702697) (lf 1925327) (lf 16242221170) (lf 11879702697)) (node (lf 2072763) (lf 3342661) (lf 2072763) (lf 2072763))) (node (node (lf 954862087250813074) (lf 16443449557) (lf 10940022812) (lf 954862087250813074)) (node (lf 1417385) (lf 106994141370980030466244642) (lf 123157785346106) (lf 1417385)) (node (lf 133602945163411) (lf 134156727894194) (lf 133602945163411) (lf 133602945163411)) (node (lf 1663171) (lf 3440993) (lf 1663171) (lf 1663171))))) (node (node (node (node (lf 1335431) (lf 1745091) (lf 3162467) (lf 1335431)) (node (lf 10256632912558071889926) (lf 1540279456911474758) (lf 119857237147676) (lf 10256632912558071889926)) (node (lf 1026919682631073954) (lf 1876195) (lf 131953878499386) (lf 1026919682631073954)) (node (lf 7852171315) (lf 2007157) (lf 7852171315) (lf 7852171315))) (node (node (lf 13355901063) (lf 4899528713) (lf 3408249) (lf 13355901063)) (node (lf 84628054252200188107210760) (lf 136904298930391) (lf 15436374118) (lf 84628054252200188107210760)) (node (lf 15637815465) (lf 136904835915945) (lf 123159127523406) (lf 15637815465)) (node (lf 101167352037526) (lf 136905574121688) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1171471) (lf 1695823) (lf 83572547584016) (lf 1171471)) (node (lf 12550627467) (lf 990912328639266970) (lf 15369355310) (lf 12550627467)) (node (lf 3154468903) (lf 68726792478797) (lf 138553095848026) (lf 3154468903)) (node (lf 16711622809) (lf 3482023) (lf 16711622809) (lf 16711622809))) (node (node (lf 5570224147) (lf 133605361377491) (lf 85772107743256) (lf 5570224147)) (node (lf 53328528777233) (lf 123709890863261) (lf 126456051843126) (lf 53328528777233)) (node (lf 11879653521) (lf 1974385) (lf 133056611369066) (lf 11879653521)) (node (lf 2072733) (lf 3424599) (lf 2072733) (lf 2072733)))) (node (node (node (lf 1335443) (lf 1745101) (lf 3457383) (lf 1335443)) (node (lf 14429659287) (lf 118761685926086) (lf 11677319203) (lf 14429659287)) (node (lf 100617059360903) (lf 1612345848116297798) (lf 13826023502) (lf 100617059360903)) (node (lf 1515701) (lf 139104933028083) (lf 1515701) (lf 1515701))) (node (node (lf 92919001325703) (lf 15638012041) (lf 3506553) (lf 92919001325703)) (node (lf 972878684850667668) (lf 136904298930377) (lf 16241680498) (lf 972878684850667668)) (node (lf 102816082649227) (lf 9150666052578913616040) (lf 136353267253326) (lf 102816082649227)) (node (lf 66524279136281) (lf 1121530463204868280) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13892722831) (lf 7584096335) (lf 100065222246416) (lf 13892722831)) (node (lf 120409073868939) (lf 1810525) (lf 133052584837166) (lf 120409073868939)) (node (lf 11745452175) (lf 132507057873069) (lf 131956428636256) (lf 11745452175)) (node (lf 12550824091) (lf 3178789) (lf 12550824091) (lf 12550824091))) (node (node (lf 12013723795) (lf 8929188018558074372242) (lf 102264782405656) (lf 12013723795)) (node (lf 1368227) (lf 15101296856) (lf 136351656640566) (lf 1368227)) (node (lf 92484965266054652776169490) (lf 1990771) (lf 138554706460786) (lf 92484965266054652776169490)) (node (lf 450607) (lf 3391835) (lf 450607) (lf 450607)))) (node (node (node (lf 2617434119) (lf 1630279) (lf 3539307) (lf 2617434119)) (node (lf 12282159239) (lf 118211594469526) (lf 12482723875) (lf 12282159239)) (node (lf 8486322021408760414342) (lf 128108608413863) (lf 1876163) (lf 8486322021408760414342)) (node (lf 1499191) (lf 9298262528114529304756) (lf 1499191) (lf 1499191))) (node (node (lf 5033385995) (lf 50033081278475) (lf 3375485) (lf 5033385995)) (node (lf 50029725442059) (lf 9150562459341049888920) (lf 102266258800686) (lf 50029725442059)) (node (lf 8633913990596238000266) (lf 15906726115) (lf 133055269191766) (lf 8633913990596238000266)) (node (lf 12416639145) (lf 208915598835804) (lf 12416639145) (lf 12416639145))) (node (node (lf 13892706439) (lf 7584096273) (lf 119856431841296) (lf 13892706439)) (node (lf 990878240020267148) (lf 68725987057693) (lf 12214362166) (lf 990878240020267148)) (node (lf 62125695688745) (lf 1974479) (lf 15436914790) (lf 62125695688745)) (node (lf 1532085) (lf 3547567) (lf 1532085) (lf 1532085))) (node (node (lf 14161436819) (lf 16443416787) (lf 15369175064) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 1859683) (lf 113262180548666) (lf 10773348927599370633250)) (node (lf 133603213615283) (lf 134706483585203) (lf 133603213615283) (lf 133603213615283)) (node (lf 680003) (lf 3318163) (lf 680003) (lf 680003)))) (node (node (node (lf 10134610055) (lf 127008023109831) (lf 3457393) (lf 10134610055)) (node (lf 7896026202252887867526) (lf 66526426882073) (lf 14362632278) (lf 7896026202252887867526)) (node (lf 12416524455) (lf 1908841) (lf 16107724912) (lf 12416524455)) (node (lf 101717107859607) (lf 1693419988130136120) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11476787339) (lf 1679437) (lf 3473789) (lf 11476787339)) (node (lf 12550643867) (lf 1558296054712647706) (lf 117659421818926) (lf 12550643867)) (node (lf 1450157) (lf 129207851638955) (lf 15369715802) (lf 1450157)) (node (lf 12416622745) (lf 3162371) (lf 12416622745) (lf 12416622745))) (node (node (lf 79724123619464) (lf 50033618214931) (lf 131951059927056) (lf 79724123619464)) (node (lf 1228942) (lf 139103053766869) (lf 119858981978166) (lf 1228942)) (node (lf 11879702673) (lf 1925295) (lf 16644874360) (lf 11879702673)) (node (lf 1482909) (lf 3408207) (lf 1482909) (lf 1482909))) (node (node (lf 954862087519248530) (lf 14564368533) (lf 95667980976156) (lf 954862087519248530)) (node (lf 1482921) (lf 8634112179769926238370) (lf 12483076154) (lf 1482921)) (node (lf 133603213598867) (lf 134156727763122) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 3473761) (lf 1728707) (lf 1728707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c622c81590985 0x154a2b9c4450819 0x10a22bac54b0642 0x10ac20e45778856) (w 0x10ac1fe441d8852 0xe722bcc4290857 0x15cc212457b8642 0xc842bd830f0afb)) (q (w 0x158c12b845c8aff 0xf6c1fb83d088bb 0x118a1e8c20301ee 0x5fc00943db84ae) (w 0x6441cc458181e6 0xe8420e836a8323 0x60220ec3450642 0xb6c17941818312))) (q (q (w 0x16160df81068b07 0xfea158c2b105e9 0x36a2c3c4390876 0x4a2c4c4bf011e) (w 0x136a288c511093e 0x4a2c5c4b500b2 0x12d426c849500a2 0x100620184008b1b)) (q (w 0x157c0e382b3075d 0x7ca2c7c309061a 0x11141f6459182d2 0x4a2cac3f90b27) (w 0x10da250c5130942 0x149400945138b26 0x145400945258966 0x126400944a38946)))) (q (q (q (w 0x4fc0f4449989ea 0xb94179459783e6 0xb9417182148b33 0x16160e1858485c7) (w 0x4a252c4a50025 0xef22cdc0c50192 0xf8a2cec30b061a 0x1686212859f888a)) (q (w 0x168e26c84950025 0x16960dc808d0155 0x13ba170c2e10429 0x169e27084dd0536) (w 0x41a2d4c43b0871 0x57408345ab8242 0x14cc24f84bf03ae 0x3722d6c13f09f2))) (q (q (w 0x12cc2c245af80a6 0x16c60ec81dd0ac2 0x134c2d9c15b020d 0x16122dac5610966) (w 0x1354272849503b2 0x16d40ae84d2892b 0x14cc24f81068b0b 0x16d61ec8202893f)) (q (w 0x12ce2b084b3020d 0x16de27881ef0b09 0xf0e07b83c307a5 0x36a1e9c05101b9) (w 0x16ee06185b98112 0x16ca2dec38f0755 0xe4c2d545b382ba 0x3bc1d583ad061a))))) (q (q (q (q (w 0x14c02884bc8b57 0x3bc07981a88b7f 0x31c06184a08b83 0x14407045c38196) (w 0x7fc14b45c5818e 0x30c00945c783f6 0x1cc00945c9818e 0x37c06d81a5007a)) (q (w 0x10ec1f745cb8136 0xb8c17943ef87ca 0x65409381068b9b 0x173e09f83ab075a) (w 0x68a2e8c24105e5 0x173c2e9c0ef01e6 0x7cc1cd82b30b1e 0x35403f458f8372))) (q (q (w 0x68a06ac1930506 0x174c2d9814d0316 0xbc403480d4829b 0x1fa06ac0b30162) (w 0x9fc0c9806b01a6 0x2342d280d501b6 0x12ec00940d58372 0x170400942838922)) (q (w 0x127400945a58b8e 0xc341bd449d8a1e 0x3bc08a450f860e 0xc2418683a8822b) (w 0xf1e1e3841e8b67 0x107e25f829b09a1 0x12242aa82d50a79 0x104e22284128b83)))) (q (q (q (w 0x7a2211c4450845 0x10941d045c7831e 0xedc1e2843c8b9f 0x24c00943c58852) (w 0xc2c1a844298132 0xd462d484268617 0x11421dfc433077d 0x1fa2e9c4f7009e)) (q (w 0x2c40eb827f84fe 0x8b401845d58156 0x25c04880128baf 0x176e06080dc8bb3) (w 0x4e609c81d90269 0x128a2eec5a90835 0x3fc0f445df818a 0xe241db40fd81fa))) (q (q (w 0x3d418383008bc3 0x178e02b80de8603 0x14b22f2c2d70765 0x8bc1d745e784ae) (w 0xb1416f82e0875f 0xb862cd82cc85bf 0xb222cdc07101b5 0x10ec20a40cd819a)) (q (w 0x7f40ff82cc882b 0xf8621983e08bd3 0xa0a2f5c387073d 0x18a2f6c05700b2) (w 0xd141dc45ef845a 0x17ce01280de8be3 0xbba2fac09101b5 0x8542fbc27304ea)))))) (q (q (q (q (q (w 0x17ee13382cc8bf3 0xa5a2fec2d905dd 0x852014c0250052 0x10ec1f245ff855e) (w 0x180e03a80da8c03 0x6a4302c07301b5 0x182609e81528c0f 0xe9c1d581290655)) (q (w 0x92e027824a8c17 0x11a623884690025 0xee2306c18f03e5 0x17a1e4c3c9086e) (w 0x12403081670066 0x41df83d88c1f 0xb401583bf8406 0x294053807b00f2))) (q (q (w 0xd7c17f402b81c6 0x6541cc402d86c6 0x76c17440798776 0x4fc0f9407b83ba) (w 0x38e02480dc814b 0xbd21ecc17b0351 0x8241078611856e 0x37403680de8c27)) (q (w 0x185e0bd81d48c2b 0x1866052812702d9 0x27a17fc30705fd 0x17ee16685fb00e2) (w 0x1cc01e80210505 0xeaa30dc0db01be 0xb221d3c3a70252 0xe12120c2cd0482)))) (q (q (q (w 0x8dc1df42c982f6 0xf241f642318462 0x7521e4c2bd046f 0xfb606582cd067e) (w 0xefa30ec3450665 0x17fa1dfc25f04b6 0x6401942ab8556 0xa5a019c06300c2)) (q (w 0x1654176421f843e 0x95c2264595857e 0xd3e1a781068bff 0xf9e1f3842b05d9) (w 0x452215c1310c2d 0xf741014617823a 0x28c057846a8407 0xe7c176828b0356))) (q (q (w 0x10ec21383fb07ca 0x134c16883b30872 0xe1c13e8395050a 0x10e4300828a8147) (w 0xb4405183b30102 0x28e1c3839509a6 0x182a142c2ef0985 0xeaa1a7c3a7069e)) (q (w 0x5dc1a741818302 0x15f41d041778302 0x13242668321061e 0xcde19b837a8303) (w 0xe56147834f84fa 0xcda1d3c391066d 0x28e1a1821b0146 0xf7626884bf083e))))) (q (q (q (q (w 0x9f41f2c28105dd 0xf7426183370873 0x12ec1118395074e 0x1324260835d097a) (w 0xa641f28336872b 0x12441708394874f 0x12da170c3390976 0xe5625a81eb03ba)) (q (w 0xa4a1eec24f0979 0xd3c013c28f004e 0xf961ae84bc869f 0x28e1c884d10146) (w 0x132405184390985 0xb841a784bf066e 0x12440bb40a38982 0xeaa0bbc391098e))) (q (q (w 0x11ac1bf8177037a 0x1420f829d0722 0xa64170834f097e 0x5dc1d384c282ef) (w 0xa0419b40a38146 0x28e19c80a3058a 0x7ca0bbc1ab03e5 0xa6417741298252)) (q (w 0x28e1ad80a2837b 0xa3a162c35d07b9 0x1332013c0270446 0x8541a6828f858a) (w 0xb8626384bb0146 0x130a19bc2a70c15 0x85412182e105e6 0x28e05184c70976)))) (q (q (q (w 0x68c0d280250229 0xce616284c285c3 0xd3e1a9834d899a 0xbca1d3c0cb096d) (w 0x9dc30544398486 0x172221dc2150556 0x10e41a746018096 0x131c25d85f88873)) (q (w 0x28e051834f0872 0x68a21cc321061d 0x1c40d245f9836e 0x1886015844c8c3f) (w 0x1332311c38f0779 0x7ac1d343dd87ba 0x189614c82f4874f 0x37a313c2cf05e5))) (q (q (w 0x1722300c0db0c02 0x180406e805f0036 0x75419e83848037 0x7c06c80490b02) (w 0x113412286010036 0x12ec248825305e6 0x12d410a81eb096e 0xa3c261835d097a)) (q (w 0x6e26684c70976 0x134c31182e50671 0x486090832a85cb 0xe8c06385d90349) (w 0x5ec19e837f03aa 0x5d41bf42c98592 0x6ec2cb43398726 0x12ec24882f50592))))))) (q (q (q (q (q (q (w 0xbcc1d882e70672 0xa3c261801b042a 0x85417284c70976 0x28c26684c70976) (w 0xb2617b837a8037 0x6341cc42e5870e 0x69a19cc37b070a 0x12d42e5809b0052)) (q (w 0x12440c081ab035e 0xce417b84d10976 0x11fa014c4c70762 0x38c22681db0056) (w 0xf340f584b70b92 0x6bc1d0843107ae 0x10a404d8035096a 0x85c14b80810132))) (q (q (w 0x124424784b90052 0x134419084bb098a 0xaa423584c9099a 0xd341ae80270532) (w 0x131c25d8215047e 0x69c25a40278036 0x2040cd837f0c36 0x15fc14581ab070e)) (q (w 0xfa425f82990302 0xc84187840f0842 0xbd426484cd09a2 0x130c1ae84bd0436) (w 0xbdc26484cd058a 0x131c00d83b10672 0x37a013c027097e 0x26c14b82230046)))) (q (q (q (w 0x134c1ae84bb072a 0x8e416f4029804e 0x5c05080868337 0xc4c30983cb04be) (w 0x103421a82870516 0x65c222840907c6 0x15fc1ca842505fa 0x131424784b9073a)) (q (w 0x1344190833106de 0x86c1c381bd097e 0xd7417184bd077a 0xa425f828f0986) (w 0x9c269819b0982 0x12ec10a84c90146 0xd4c266801b098e 0xd741a983dc802f))) (q (q (w 0xaac1a9860a8037 0x83c25d84c7069e 0xb32013c0170722 0xd4c2664029819e) (w 0x6c1424087849e 0x6e00b828104fa 0x33e00b82a3069d 0xa2c040861b034d)) (q (w 0x10840d783e9096a 0x6ac156840f08d6 0xc840c084c3061e 0x12f4266821b010e) (w 0xdfc264835d06a6 0x12fc14c837b05ee 0x9c2688017019e 0x7ac25b40178036))))) (q (q (q (q (w 0x93c17a84c28037 0xd7425e8353099a 0x10e42664017802e 0x9ec17a40278992) (w 0x664188408785e6 0x33e208842f0742 0x4ca0c0c2e30779 0x5a099c1cd027a)) (q (w 0x6662fb801786b6 0x9b40cdc0710c05 0x12d210bc4bb039b 0x8420181a9019e) (w 0x2d415f80df07e6 0x124425d80130982 0xd4c266832101b6 0xa1605a80da819f))) (q (q (w 0xbd414c828d019d 0x9a416784c904b2 0x66410a82d9042e 0xbdc1bc84c70976) (w 0xf406f428f802e 0xa34156c0db0547 0x85c14782f505bf 0x66410a801705b2)) (q (w 0x33a147c4c70976 0x12dc0ed847f05aa 0x840d484b503d6 0x12ec00984c101be) (w 0xde417b82590922 0x28c1ba818109a6 0xa6413484c70976 0x13241788017051a)))) (q (q (q (w 0x5c0cc8217051e 0x33c16f82ee819f 0xa3c0cc8017042e 0xfa40de8286819f) (w 0x86c013840f0842 0xa3c0678267097e 0xd7425e84c904b2 0x9e1a9801705ee)) (q (w 0xe9c067c1bb0969 0xea410b82d90596 0x100c208830f063e 0x12fc10d828707d6) (w 0xcdc21d829904e6 0xcec01384d10c16 0x12ec26382f706ea 0x12f4264801704b2))) (q (q (w 0x732013c35306ba 0x60600b84bb0332 0x7520ccc5a1050d 0x17441a041bd816a) (w 0x98c10a80270146 0x131c25d80170302 0x36c0e980d0839b 0x9a417a828d055a)) (q (w 0x12ec131821505ce 0xa9c03c41d3898e 0x9c0e9837d05ea 0x131c00b818104c6) (w 0x4ca0c0c2f3039a 0x68a099c0430922 0x13441d181a5004a 0xf8c22284250af6)))))) (q (q (q (q (q (w 0x12d42fe8299050e 0xdf41c3821b074e 0xb2c02180130266 0x85411c82d90682) (w 0x99c132826b097e 0x12ec26384910302 0x132400b82590146 0xd4c266835d097a)) (q (w 0x6ec1d54017804e 0x28e1008300804f 0x612099c0f505fd 0x7fc136418181e6) (w 0x7361868396830b 0x9c20c1c0f30305 0x3c409b41d383fe 0x4d60788134826f))) (q (q (w 0x45a10bc1ff04dd 0x7ec111411781de 0x646186819083f7 0x8f2111c30d0731) (w 0xc2419541fd83fa 0x8f6184832e8473 0x17b2132c3090659 0x3d4016426b80a6)) (q (w 0x1e61408078805b 0x5ba136c1ef074d 0x7dc13040eb81d6 0x98607682fa82df) (w 0x1252137c0ed05f9 0x3c409c42718372 0x7d60fa82308273 0x20fbc1f7077d)))) (q (q (q (w 0xf3c07b40018782 0x8c61eb83cc81ef 0x2140c433080d 0x3bc009400187ee) (w 0x3ee07d801281df 0x4a07ac0f50025 0x3cc00940f181e2 0x3e607c801281e7)) (q (w 0x4a147c4a70025 0x12b400942df895e 0xbbe23e801285c7 0x4a17dc4b10025) (w 0x112c00942fd8952 0x1e00381068027 0x41a006c00d020d 0x126c083400f801e))) (q (q (w 0x9860fc8260820f 0x9820fcc1f904dd 0xc0c0fc42618606 0x9be28b84a483f3) (w 0xb217fc2010265 0xc3403c402d860e 0x3d610080f480f3 0xa3a083c517020d)) (q (w 0x148416f428f8a32 0xb8e28f82e285bf 0xbea177c48505dd 0x146c17e42fb8a46) (w 0x4e229801285fb 0x15ea0a6c1f10299 0xd6c00b41998332 0x8560438214802f))))) (q (q (q (q (w 0x33a180c4bb098e 0x26c25a40cf83d6 0x4cc1bd430383d6 0x34218fc0170976) (w 0x36c17982e7039e 0xbd4146837d055a 0x12ec099819b030a 0x5c180831f041e)) (q (w 0x3400380f2863f 0xdec0cd81848657 0x131c2cc83388337 0xc0410784bb0266) (w 0x7c04f432d802e 0x5fc0e780dd01b6 0xb9c05281e902f6 0xbcc15382b30746))) (q (q (w 0xe141c7839305ea 0x5c18084bb0266 0x185a159c31f065a 0x7cc0d281a3012e) (w 0xcb625b81eb096a 0x752197c07905e5 0xcb400580750272 0xcbc15383a3030a)) (q (w 0xc04107801705ea 0xace18f82b306ee 0xbca000c00107a9 0xacc18082d985b2) (w 0xdf413b83848567 0xc7e1b084bc84ef 0xee4196c5130581 0x35a198c2d50172)))) (q (q (q (w 0xcde05e80dd0072 0xeca164c2590591 0x10542d4861d05ca 0x8740fb42e5868a) (w 0xb941ef8249049a 0x2d405b80dd008e 0x131415e82c104b2 0x12fc11b8235091e)) (q (w 0x11fc1678345047e 0x8c4310404785ce 0xa0c20b81af01c6 0x26c049861d096a) (w 0x36c17b801f0102 0x2d405b833901ba 0x131c15e82c104b2 0x83c24784b9098a))) (q (q (w 0x8dc26883b1047e 0x11c15382a908d6 0xc0416782e708fe 0x13341a282f50532) (w 0xacc1b084bd046a 0x5e17980170996 0x35c034819300f9 0xfc09a404781b6)) (q (w 0x1a606e81d503b2 0xaca06bc5dd0769 0xa0a00bc01706aa 0x4d6006800f000e) (w 0x5c26985990601 0x7de12984bc802f 0x2440d2421d86c2 0xcc2124c17d046f)))))))) (q (q (q (q (q (q (q (w 0xb64260424d868a 0xa5a00bc301002e 0x144c15f42218442 0xafc1f78288854f) (w 0x7040e281348567 0xa9c1db42d9898e 0xc0c25b40b98172 0x33e06784b685cb)) (q (w 0xb9e04b80910505 0xe7a181c26b01b9 0x12c06f4331878a 0x4a609381288677) (w 0xf4205cc2d50171 0x5b21a6c34b0692 0x36a1a7c1f3027e 0xaa1b7c0b50102))) (q (q (w 0x4940b6402b8462 0x3540dc81f3027e 0xde6011829686eb 0x78409ac4c70269) (w 0xe561a283b28723 0xa1c145806702dd 0x7840b3813480cf 0x27604e822082df)) (q (w 0x8861db858705d9 0x6921cac3890729 0x7f4165439780e6 0xe8e0bd81a28733) (w 0x6a40d381890301 0xe9e04b81130313 0x28a1d9c1cd0755 0x5e40d443bd86b6)))) (q (q (q (w 0xefe0ca81cc82f3 0xf06105820f0601 0xeb21e2c4130c39 0x5ec17043cb8376) (w 0xf3e0938238879b 0xbb21b7c36f057d 0x58c0b743d18af2 0xe460f2839082df)) (q (w 0x25613480950525 0x7521eac3570979 0x9cc0e9417f82fe 0x1d4036821e87af) (w 0xa2612e828887bb 0x37a1efc2e905e5 0xabc2e643e384d6 0xc540d143e985ea))) (q (q (w 0x62c25b81eb096a 0x4fc11c813503ae 0xe9411581f3024e 0x8ac094823c87d7) (w 0x9f40e6412987d6 0x59c2ff423d8752 0xfbe0ca83a887d7 0x68c0d380910301)) (q (w 0xfae1f5813487e7 0xfbc26681f3027e 0x100e16b822087ef 0x88616b80e70441) (w 0x4a609483f70985 0xfde06781d905b1 0x23406f41298252 0x77c1f54407896a))))) (q (q (q (q (w 0xc7c2644409827e 0xdac190831f849e 0xb5c1dc843f078e 0x132c1a2840908fe) (w 0xb160f98155058a 0x86420581f9061d 0xb1426141f98786 0xc7a10cc4cd09a2)) (q (w 0x2a406f42c5883a 0x12f4226846b009e 0xbb4127825701ca 0xe84217830f8802) (w 0x132a18fc1ab0532 0xc84264835b058a 0x7ac0db84b4858b 0x76c0f184b7026a))) (q (q (w 0xe241984409831e 0xc7e16b831e881b 0xd141dc830f0881 0xc84264835b0996) (w 0x102423f82d7063e 0xe82187c4cd0532 0x86218fc3b906d2 0x134c09484d1061e)) (q (w 0xe2c1a641298986 0x16a42f04219871a 0x101c235430f87f6 0x6c40d6804f06d3) (w 0x95c1a684bd089a 0xdac1d0824f04aa 0x46c24784b9098a 0xe8208dc3230742)))) (q (q (q (w 0x8620d6c3230362 0xe341c582550236 0xee41c383ab09a2 0xf1c2d48577076e) (w 0x13141ff83fb07fa 0xda208dc48f0972 0x11fc0f5804f01ca 0x4d40eb81df096e)) (q (w 0x95c25e844d02ce 0x4fc08d82ed049e 0x9e4163411b83e6 0xa0c19b804100fa) (w 0x36c2fa808d003e 0x7ac2ed80c1096a 0x11fc0ed81df096e 0xb3c16882d70982))) (q (q (w 0xeac0ca83ea80fb 0xd3a0d8c1f3027e 0x2c406f812500ba 0xa84235808f04ab) (w 0x46c0d884d1083e 0x4a426681f300fa 0xe8208dc4d30986 0x6c61fe8577058a)) (q (w 0x6c42d48577063d 0x1820d8c3fb07fa 0x13c09a82c58282 0x113423584bd0386) (w 0xbb407380e5049e 0x11fc1fb84d10362 0x6ac0f8818f0812 0x1fa027c4cd00fa)))))) (q (q (q (q (q (w 0x6414880ad04f2 0x2fc06382830046 0x23c2c485bb01be 0x6e425a81eb096e) (w 0xa8414d846b037e 0x13c1fb84d1083e 0x134c26181290236 0x9403880ee809f)) (q (w 0x2b6129844e80fb 0x944270411b89b6 0x134128844e8253 0x136a0d8c4b50b16) (w 0x23c236427984a6 0xbac27785a70542 0x3c00685a2811f 0xdea148c00709ca))) (q (q (w 0x612163c27d04e6 0x4a4227431f84e6 0xc8e2cf85ce8253 0xcde06380c30b45) (w 0x7ca148c4e50521 0x15f4189434d8386 0x8bc01943138742 0x15ea031c0630256)) (q (w 0x17ac1be412b8aee 0x10341f884ed0aee 0x137c11a82d50582 0x136c03480b50196) (w 0xd5409984e906ae 0x774278835309b2 0x7cc0d581db0902 0x7640eb829102d2)))) (q (q (q (w 0xfd41a3802a845f 0xdec12c82bd0792 0x8d416a8331070e 0x10422785fb09be) (w 0x60c2c080350092 0x36c040806f003e 0x11b411781cf01ba 0x5a40f981ab0386)) (q (w 0x76c0eb84810522 0x136c274813309e2 0xd4c1aa81d903ba 0x124c26b84d906ae) (w 0xb2430e403589c6 0xd8426d82350792 0x15dc1d0832109ce 0x17c421b843d0826))) (q (q (w 0x7e410c422f868a 0x15cc2d483b90696 0xc841d08425084e 0xd6c1ae84e709b6) (w 0x13ac08c822f09d2 0x135413880350392 0x124c26b814503da 0xe24276838d09c6)) (q (w 0x13aa01ac18f09de 0xd7c1ac84e9045e 0xe242768035096a 0x75c148403589de) (w 0x2b4275411983b2 0x6fc0e18290815b 0x86604980da83f3 0x3ca117c3d70529))))) (q (q (q (q (w 0x8a40fd42c980de 0xd1e14b829303f7 0x37a1a5c25308b1 0x3242ef43698132) (w 0xf5e06480dc8793 0x3fc08f81810349 0x11421f5c189022a 0x16cc2af43f582b2)) (q (w 0xa4c01181fa87ff 0x840c441fb852e 0x95c17143eb87d6 0x102610b82cc880f) (w 0x103e04b80910a21 0xa410b82750595 0xc005809e8053 0x68c04b82c88597))) (q (q (w 0xd441da4411834e 0x25c07e811486a3 0x69207ec1a50346 0x114220ac0910c0a) (w 0x107e27b841784a6 0x136a210c34b0a4d 0x12f2094c1ef0252 0x7bc266442983de)) (q (w 0x10ce16b82ec8863 0x1574006800705bd 0x5740ad8006886b 0x4de09e81368877) (w 0x10fe00785bb0a01 0xbc416080a90509 0x84c245807b05aa 0xa160ed82bb0422)))) (q (q (q (w 0xbbc16a81bd0581 0x34195800701e2 0x16c40ed8285020e 0x12620dec1c3037e) (w 0xa16280800d000e 0xee417e834505c5 0xbbc16a835f06b2 0xe0a220c00d000e)) (q (w 0x2a42ae80db039e 0xbc42f082a9063e 0x157c245807b05aa 0xc1c18682110426) (w 0x6f42c984370882 0x7bc09a81c70576 0x10fc14281db0b62 0x70c0dc829103d6))) (q (q (w 0x14413740a9837e 0x32c06d80dd0116 0x32c0ea41bd8a7e 0xcac00380f10942) (w 0xa1405481bd001a 0x7bc0f58135087e 0x6fc0dc8291020e 0x7ac24c40a98386)) (q (w 0x22c028858d037b 0x71e0a280db01ba 0xaa6045805501bd 0x137a0dec1bd0b45) (w 0x6f2178c4fb03d6 0xc7e0e382a90192 0xc7c220c0c50b71 0x7bc00d44458372))))))) (q (q (q (q (q (q (w 0x9c40f684b48037 0x45a225c1b90036 0x93208bc15306c6 0xd6427484eb046a) (w 0x1204278858b06be 0x5140f281e304e2 0x70c09e82a9022e 0x9360ec844b0372)) (q (w 0x11441ac82530a0d 0x13412681eb09ee 0xbc4154811700b2 0x76409e844b088a) (w 0xbf2138c1c30372 0x11162ac82a9001a 0x4be0978051022d 0x12740ea82350b85))) (q (q (w 0x41c09780f101e6 0xd7c1b284450552 0x7ac09a843f050a 0x9c414880a903de) (w 0x2a60e181bf0372 0xd6424e824f05c5 0x3c4251811700b2 0x16ec154812f020e)) (q (w 0x9c614d8594825f 0x6fc0dc81d9025d 0x4d2097c0a90386 0x46608c81d903de) (w 0x70c0df81b9025e 0x45a21fc44b025f 0x13840a280050362 0xbc20d8c13d038e)))) (q (q (q (w 0x10fc0fc824d063e 0xbc218fc1b9025e 0x6c418f80c5049a 0x10fc05481c303f2) (w 0x11420d8c1b9025e 0x134126c4f704a2 0xc7e002811700b2 0xaa40de803d022d)) (q (w 0x16e40e3431f863e 0xa120e3c13d063e 0x13f40e3831f801e 0x10fc0d881eb0a02) (w 0x6fc0dc80a9025e 0x94c24e40a98386 0x7c4054412f80b2 0x8d419685f08153))) (q (q (w 0xdf413b81908363 0x70e01080de837f 0x22604480c301c1 0x452070c3d1073d) (w 0x37c2f181c780b2 0x71e01081c6865b 0x130a138c25d04e1 0x47c0a943d184a2)) (q (w 0x9442f3443f8246 0xb44169848c888b 0x114412b84fc85a7 0x30c251444b8a0e) (w 0x1142229c4fd018e 0xb8a23ec50704ae 0x2740fd448584a6 0x30c280800e813b))))) (q (q (q (q (w 0x124604d80de891b 0x11aa0e3c21f038d 0x120a10fc47f01ca 0x7ea249c46f01ca) (w 0x124408f81c7063a 0x1d414b80730352 0x26c151809b0b4a 0x47e12984f680e7)) (q (w 0x36a0e3c41f0a0d 0x1a039c09b00e6 0x2a415c820d03c6 0x7b40f1828483f7) (w 0x140fd82a5002e 0xa54133826301a2 0x36c02a8023013a 0xc0c485e301be))) (q (q (w 0x1cc0db81b3000a 0x1cc04d81c30136 0x1440de40738376 0x7ac14841c380aa) (w 0x7ac28041fb850a 0x9e2131c00f0522 0x57c275844f06ca 0x10c21f811702c2)) (q (w 0x3740498099037a 0x1cc0f684b501be 0xd8c1a341bd83d6 0x16404980db00ea) (w 0x12d40de80550b1a 0x6f60f5807303da 0x9e61e1840b04c1 0xd642838365023d)))) (q (q (q (w 0x6f403984d50036 0xa8e21f8116850b 0x24c04c84990086 0x57c02680df01ba) (w 0x135400d828508a2 0xa8a00dc073037a 0x4c0af81bd83a2 0x3740498099018e)) (q (w 0x862049c01b01be 0x14400942198186 0x24a142c055009a 0x86414280df0136) (w 0x93c22f40938036 0xb3412081fc8547 0x90604d85a483fb 0x1a1a3c2510a91))) (q (q (w 0x372205c1c1038a 0x125600d814f03a2 0x26404d81f1022d 0x45e24a80df087e) (w 0x24c21fc3590909 0x14402a8059093a 0x24e00d8219022e 0x169208bc1610909)) (q (w 0x12e04d80490096 0x15c011822f0139 0x27606380cb0b4a 0x6ec14881ef05b1) (w 0x764117c1c50382 0x137a16cc01b0126 0xf5224ac4c103de 0xf56226804f04a2)))))) (q (q (q (q (q (w 0x126e14181ef0b45 0x129626181ef09c1 0xb4c24382d70a8d 0xf6e1ed856a85a7) (w 0x1182243c3890acd 0x126a230c4650712 0x77400d42418482 0xd4c1aa82fe894f)) (q (w 0x13c15280168953 0xb5401a8330854b 0x7bc24084ef09e2 0x74c1be84a9054a) (w 0xa6413984950322 0x6ac14b82950352 0x133c16a840c83a7 0x9ce23f84d309a2))) (q (q (w 0x32c05f81cf03a5 0x37c06d80230042 0x86416c80930132 0x1292011c4a70036) (w 0x4a20e9c2f507aa 0x12402981d305ea 0x31c06d809b01ba 0xd2094c2190482)) (q (w 0x13c416a8331070e 0xd60d5848109de 0xa9425482c70671 0xa64146803503de) (w 0x4042fd84950252 0x7540ed81c90306 0x129c16c80a9031e 0x26c06e803f0082)))) (q (q (q (w 0x8c12080c701b6 0x8e00d82190126 0x13aa01fc33d0705 0x7bc25f41018862) (w 0xa64159412989ba 0x2fc23f82f505aa 0x12940c1c4d3016a 0xb5405a82b3053a)) (q (w 0x72605f847f09a6 0xa6414e82f50949 0x9061f3828883a7 0x102c277829f0069) (w 0x32c26f81dd03b2 0x8c0948337017e 0xa3627280a908da 0xa7c0ee81db0069))) (q (q (w 0x11b40ec822f09de 0xd601181290152 0xcfc206838309d9 0x75403482cf00f2) (w 0xd424a80cd059a 0x8bc03884ef053e 0x76404f82c909e2 0x374165801f03ba)) (q (w 0x4a40d5828d01b6 0x1364054846d0046 0x7741ab804e806b 0xb0411381f5097a) (w 0x167c2c980a70516 0x96c20283f90462 0x87c15982ed04be 0x13140d582eb053a))))) (q (q (q (q (w 0x2a42358085091e 0x2fc05a80230252 0xa0c00a826d092a 0x30c01a81ef018e) (w 0x1ee03d82f2802b 0xf0413680170412 0x60a053c03503de 0x29c267825d03ba)) (q (w 0x4a4054846b010a 0x9b424a81ef0046 0x5600a84a5006a 0x5416a81dd09a5) (w 0x9b405f849508fe 0x1a200ac03503de 0xcc40bf8387007e 0x1c414f82d504e6))) (q (q (w 0xb24268847f09a6 0xfdc0ed81dd013e 0x36c06e82cb003e 0x12ec01181290356) (w 0x2a401a81ef08d6 0xe0c267403f802a 0xfb41678079081a 0x1c4034829f019a)) (q (w 0x27c16484d109a6 0xb2c00f83f703ba 0xfc26080db01ba 0x7bc25d846b002a) (w 0x2a40118129006a 0xbd427040158356 0xfe0eb8118806b 0xfc0b3835d00b5)))) (q (q (q (w 0xb2400a806903e6 0x37406d849b0022 0x36c00f80dc80d3 0x29e08d810080e3) (w 0x5a40b380dd00a6 0x1a400a81f3007e 0x7dc22640cd80e2 0x14c066811983de)) (q (w 0x5a40b3810101ba 0x1c4034801503e6 0x4640534053807e 0x113a034c1010bc6) (w 0x402038c44d03de 0x59c038816904a6 0x1c601f801503e6 0x133a053c42909b5))) (q (q (w 0x11ac0e4801704ba 0x14c0658495009e 0xf0410483de819b 0x32c05f804f019a) (w 0xd8409940cd80a6 0x73c004835d070a 0x13b412c8071014e 0x120416a82b304ba)) (q (w 0x3340f781d30b6e 0x20404580990252 0x59c05a81d700d2 0x30c24d80cb092a) (w 0x5a402980bf018e 0x77401f801503e6 0x4a406681ef08da 0x1a404080990116))))))))) (q (q (q (q (q (q (q (q (w 0x540f9816902ce 0x77406380c30936 0x2aa00ac03f00a6 0x22c01780b104fe) (w 0xfe0e88152805f 0xfc029c1d70875 0xaa406f8477004a 0x1a600a805501ba)) (q (w 0x1272038c0c701b9 0xd7c1b282fd0362 0x7740eb858505aa 0x2d40b082e3028a) (w 0x1c40f980dd0b86 0x1c4177808b802a 0xa12044c0a90112 0x14402c849d022e))) (q (q (w 0x54054809983e6 0x752044c0890b76 0x36a053c0c3029e 0x11a406180a70592) (w 0x224238801500a2 0x30c06e40a780d2 0x2240388468817f 0x29c05f80a700d2)) (q (w 0x24c04c406983b6 0x5402a80db013e 0x22606e80690142 0x14e02a805302a5) (w 0x153a04cc149007d 0x1152053c5270696 0x29c066c4450546 0x14a403d8346814f)))) (q (q (q (w 0x14c108821308b6 0x9401f809902be 0x5402a836501be 0x22a01fc0890196) (w 0x5406c809f0126 0xfc17780690142 0x14e04480c703b6 0x4c171812f01bd)) (q (w 0xfc00a815f02c2 0x14e0298089018e 0x164142843f0939 0x6f40454069818e) (w 0xfc177805300d2 0x540ed8089018e 0x7f2029c0bf007f 0xba2005c00b0b36))) (q (q (w 0x36a034c2090416 0xb4c2e0407b80de 0x1a603482f28113 0x5600a814f00a5) (w 0x30c00a807b03a9 0x94c22d4015807e 0x7140f9403f8a52 0xeac115812080a7)) (q (w 0x4841d6407b8752 0x1ec0e6827d0416 0x24e190836a8117 0x2661b6835504c9) (w 0x2ba050c1bb0345 0xa7c23740bf8152 0x4fc14840d98a16 0xeb40f98195024e))))) (q (q (q (q (w 0xa7426e801b0756 0x72c14c82f509c2 0xa8401a401b83d6 0xa64236801b09de) (w 0x52c0f9401b83d6 0x26c03980df034e 0x7cc0cf8152806b 0x8340a64073825a)) (q (w 0x3140f280688203 0x8342fa800f0176 0x37c0ad8072822f 0x1042039c051001a) (w 0x34007811981de 0x65409f843b020e 0x6ec2d983ab03e6 0xa6c14f84748237))) (q (q (w 0x11ec14e85528253 0xd429c41298252 0x14c41508472825b 0x4a40968035025f) (w 0x72c14c86250236 0x6dc0f9411b8036 0x46c099c15d025b 0x244303411b8036)) (q (w 0xddc03b81808293 0x4bc29c4077831a 0x6340d141298252 0xa4c03b81a4825f) (w 0x12fc06780270136 0x130c150829d09a2 0x6c08d846b0c4a 0x6e0f681cb0532)))) (q (q (q (w 0x4fc0c981250269 0x23405f80b103e6 0x1de0548299096a 0x2cc04783af0061) (w 0xa440c98195017e 0x23e054829909c2 0x1ac069820b00fd 0x2c406d81930062)) (q (w 0xaa4047808d017e 0x7cc0ae815b02be 0x7ac0f6829900ee 0xa6417a801b0152) (w 0x1ae16e82f28037 0x1f2016c2010059 0xc24090407783fe 0x1fe04d840e80fb))) (q (q (w 0xcaa047c1b903f1 0x98c0fd40b3801e 0x33e2878338817f 0x1ea069c005074d) (w 0x3fc017407b8b66 0x2e062800a805f 0x2ca08dc0030c1d 0x1401740b3820e)) (q (w 0x3ac01b8000805f 0xaf40328083030e 0xa241b98371057e 0xc7a000c2f904ba) (w 0x88c1be40378a02 0x7c1bc406584ee 0x3ae09b81528107 0x27c165802506be)))))) (q (q (q (q (q (w 0x1b40f980a90046 0x2b2036c0df01ba 0x136c036815f02c2 0x72c0f684b506ca) (w 0xd64275406d83d6 0x162c026844f04a6 0x7ac0f684b500da 0x113417a83d080db)) (q (w 0xdb404c80630456 0x4d425e81410286 0x6dc0dd835906ae 0x7b40f9860d0152) (w 0x6cc09a406380da 0x7cc0f18099836e 0x6040028114813f 0x4860c581a4815b))) (q (q (w 0x7ca09bc01f034d 0x2ec2fa414f8376 0x5fe088807a8177 0x3ba0c0c14f00d9) (w 0x3c20c1c00d020e 0x93c2a540f18122 0x144304800c830f 0x6dc0c4809705c6)) (q (w 0x156c0f9860d0292 0x6f6031806d0396 0x37c156805505c5 0x6fc0f2800c8393) (w 0x72404b819d05c6 0x7cc3068149036e 0x18c036855b037a 0x54a0dec02d0302)))) (q (q (q (w 0x10e02880dd0086 0x86c19083230515 0x127417d828f0393 0x6c040809700fe) (w 0x6441bd41cd80da 0x2cc0ff820703ca 0x37c02a826f01e6 0x10c0e681a90312)) (q (w 0x18340a481ab036e 0x60403681cb03e6 0x6f4016836506c6 0xf420382848087) (w 0x18420c4c0db01be 0x128c0778205040e 0x62406d80df007a 0x118c02680de8313))) (q (q (w 0x6462b5852f04a6 0x4408b86130429 0x45e02682c48023 0x442a7825108be) (w 0x6a62ad852d001e 0x6f629480110a4d 0x86c29980110a61 0x45c00741bd837a)) (q (w 0x93c12b852908aa 0x6a41908313037a 0x43c084801b0312 0x64401181b30356) (w 0x67c088810b065a 0x604036804303e6 0x440c3410980c6 0x4240d485570a56))))) (q (q (q (q (w 0x8c19680a90312 0x18c0f981b3033e 0x444087810b0302 0x19a008c06d0086) (w 0xd741f084bd0436 0xe2c1a484cb0b6a 0x178419883b90be2 0x1a417982bb059e)) (q (w 0x12fc3098301044a 0x7cc04f80a90046 0xec425c84c500da 0x109c2d484250b3e) (w 0x18c26683210742 0x7b40c0801109a2 0x44031804f0036 0x13a021c3b103da))) (q (q (w 0x440f683b100c6 0x984119833280cf 0x3dc1e182810406 0x10f42098577035a) (w 0xd142f884bd086e 0xe2c1ad84cb06c2 0xb3c198840d071a 0x184c180822505e6)) (q (w 0x264011846b0276 0x132403381f30152 0x1334036801b0086 0x12e4262848f00c6) (w 0x7b40c0801109a2 0x7cc0f280988087 0x44036804309a6 0x13a008c17703da)))) (q (q (q (w 0xd9c12b844d02de 0x874226404385d6 0x7b4008839102ce 0x19e18c837c80c7) (w 0x59c09a818b0346 0xd8425e8253089a 0x5c15780790132 0x17a04fc2f305ea)) (q (w 0x8b402480e30076 0x23412982b7089a 0xd8415684bd05ca 0x34c1df82830752) (w 0xf0400882f5013e 0x26403181cb082a 0x46a02fc1ed00da 0x17c071822b0076))) (q (q (w 0xbd40d282e7011a 0x5b402184c30316 0x3fc0818355099a 0x27e03681ed0022) (w 0x4d403181690999 0x72c008813f03d2 0x1332031c09f03da 0x10e0f680110086)) (q (w 0x133204fc3250751 0x58c0b2844d043a 0x1b400880630132 0x10c261406383da) (w 0x17a07bc1ed0087 0x77c09f8135024e 0x3dc26680630022 0x77c09a405f83da))))))) (q (q (q (q (q (q (w 0x18c02f816502d2 0x3f202fc1ed0022 0x17c031c3910316 0x2640b4813503be) (w 0x72c036801102ca 0x77c03140f783da 0x7da031c0ff0366 0xeec0cd82ff06ba)) (q (w 0x113426683c105e6 0xfcc0d382e502ce 0x17c07b8063023a 0x72c0f6806d0022) (w 0x95c261801700d2 0x59c08e844d07e6 0x17c07b8063099a 0x7b40e5806d0022))) (q (q (w 0x5c09f8134802f 0x1b4008805f00c6 0x16fa00bc1cb03da 0x104405e80dd04a6) (w 0x4d40b3811d089a 0x133425d8017027e 0x4402f80f700c6 0x7c40e581ed00da)) (q (w 0x3dc02140178022 0xe402d404383da 0x17d4023826b026e 0xb7406085db01aa) (w 0x7a40b38125023a 0x160c031813f026a 0x94c1f284ca8073 0xbcc16d84d3083a)))) (q (q (q (w 0x2642688163089a 0xf0401c81ab0376 0x3dc26680170086 0x440aa806d0036) (w 0x7b402f84c90396 0x57c1b28454802f 0x5c0088257049e 0x185404b80128037)) (q (w 0x52c0a4403981be 0x127201cc039050a 0x15402c814b0292 0x185404b849c8087) (w 0x94c021836501be 0x5c008806d0072 0xe600b801102be 0x40411c83ef056d))) (q (q (w 0x10e13d815d0366 0xd8c021803f00e5 0xbcc01a808d06ca 0x1b40e580df05ea) (w 0x5740af805106ce 0xd600880170072 0x116412983650a4d 0x5c008815f006a)) (q (w 0x3c147401b8036 0x5740ad843b001a 0x3400782fa806b 0xe5a01cc55f000e) (w 0xa24298403f8122 0x14ea021c5510a7a 0x532023c5370712 0x6c008806d0ab6))))) (q (q (q (q (w 0x6fa008c01706b2 0x43417f401782f6 0xb5c070401b80ca 0x4741d1405f8542) (w 0xe242b04063879a 0x10d2036c55f0aba 0x3c17d85250712 0x1b60368007001a)) (q (w 0x1c006800f01e9 0x5c40594073860e 0x3d600780ee8183 0x3de2b683890ad1) (w 0x692080c3bd0681 0x960bd83a3004a 0x4da084c29f0511 0xa9c2f040218042))) (q (q (w 0x30208bc25d05aa 0x4960d281a7021a 0xca409bc23d0795 0x24404b84688297) (w 0x34007846882df 0x5de23b800708ee 0x3c006800705f9 0x1cc03241818ab2)) (q (w 0x12da0c3c1bb036e 0x4401b41898022 0x67e0f281dd0323 0x13520d4c38f0751) (w 0x128a0d6c01103de 0x6f6006800f000e 0x6fe17780e70025 0x736006800f000e)))) (q (q (q (w 0x39e07380e5088d 0xa3a0dec5490379 0x155c006800f000e 0x74e007843483a3) (w 0x8040ff8207019d 0x4400a84f683d7 0xe241c6827883db 0x13602680dc83eb)) (q (w 0x7de0be861f0709 0x100a071c0bd01c5 0x9dc0c241f981ca 0x189c2f84185870a) (w 0xe4c0e083aa83f7 0x80600884f883ff 0x2bc055801d0bad 0x178200ec18f0326))) (q (q (w 0x5d417040ab8c4e 0x1ec0c6808a815f 0x6a411583ce8327 0x63c0d142038b7a) (w 0x42c1f942078316 0x3fc00e81a08217 0x584170401d8316 0x15b20d0c1bb064a)) (q (w 0x15740e9420d84ae 0x15b4168854083a7 0x119416884568423 0x87608683f2842b) (w 0x141a060c0c105c1 0x3c177421f849e 0xb8a111c00d000e 0x8960068007001e)))))) (q (q (q (q (q (w 0x1ca113c3930751 0x5b2116c1e503c2 0x141a081c0ff0206 0x6b40c4416d87ea) (w 0x1282117c015035b 0x8c6007800d000e 0x8c2112c55b0449 0x3a422442318a7e)) (q (w 0x88a073c0e708ce 0x842074c17701ca 0x14a108c21504ae 0xe8c09b421582ce) (w 0x6dc07f811d024e 0x8f60db85908467 0x3a40bb80e50915 0x94610383f281d3))) (q (q (w 0x15142a3830f0a85 0x14e402383b684b7 0xffc05940478a76 0xf34254801684bf) (w 0xc641c2426186aa 0x99618e829684c7 0x61a131c2630345 0xe02135c1b30166)) (q (w 0x844176426d84fa 0x2940ef81828423 0x3fc00d85f88307 0x61e0d981868037) (w 0x6ec00b831905fd 0x9ce0bd81a507b2 0x87213cc0110a15 0x764060421d81fe)))) (q (q (q (w 0xeca060c1bb0b66 0x4dc11c820b0456 0x5c60dd82e102e2 0x117422f84610af5) (w 0x3fc0a5427b88c6 0x1c07a414b836e 0xae207ac00d020e 0x8a614982970452)) (q (w 0x2820a5c14b0181 0x4da077c00f01de 0x27e192809f032a 0x9f62d9808b07e5) (w 0x2940b380af03d1 0x2b41f940af83e6 0x4422840ad85c2 0xa06008850284ff))) (q (q (w 0x1da141c345090d 0x7640eb8263001a 0x4340bd81a507fe 0xc6403240778746) (w 0x98e0bd83a303ae 0x75c03281d900e5 0x1ce0bd835b0036 0xbbc17e82d70729)) (q (w 0xa1629282e305be 0x88a145c16300c1 0x5a40c842238916 0x441ab824c851b) (w 0xa46008847c849b 0xa42106c20d08c9 0x4741f9424d849a 0xa5610e834e8527))))) (q (q (q (q (w 0x46214ec3ef026d 0x36c06f80bd0042 0xa8404b81188543 0x59c08342a18492) (w 0x38c15081f303be 0x19c07e42a1814a 0x7a40ba8207032a 0xa840a281f302c6)) (q (w 0x1241eb42a3849a 0x4640898410854b 0xabe04b833a855b 0x38c159c0110931) (w 0xae612680bb055e 0x65407e83150751 0x58c0f4818b040e 0x45c27d40fd83e6))) (q (q (w 0x142428584f90906 0x37405a80110a1a 0x26c1598049054a 0x7cc0b181e90242) (w 0xae407e8415055e 0x3f60a2824d0546 0x9b2025c04b0921 0x45e14b82290636)) (q (w 0xf402d83dd0b49 0x1408a81488243 0x7ac07c826a800b 0x8a613781b70376) (w 0x9ae15780bb01c6 0x8a4136c0c50be9 0x38214bc2af054a 0x11bc285848301ca)))) (q (q (q (w 0x1d41bf83870022 0x6ac114817d0bea 0x9ac14b8089055e 0x6e41758129049a) (w 0x61a03ac0fd0376 0x3740ce803b0516 0x3f403a804901be 0x45c0a44075849a)) (q (w 0x12c0be8269012a 0x6e417580750136 0x1d612680fd0376 0xec03081630321) (w 0x14159804901ba 0x51412682af00ea 0xee07e81b70366 0x142c241838900bd))) (q (q (w 0x44237850d0a12 0x36c09080de80eb 0x78c0c840958136 0x141f580de81c3) (w 0x178c06641178136 0x124c03a40cd812e 0xec07080758022 0x6cc0dc81bb036e)) (q (w 0xdb201dc0fd0356 0x16ac15a82090616 0x76405080630652 0x26c04681bb0182) (w 0x12a4139806504ee 0x5ec1aa835303ae 0x1fc12084a08183 0x1fe048808105be)))))))) (q (q (q (q (q (q (q (w 0xd207ec08d02dd 0xca40d040358aae 0x17e072805e8243 0x72076c0ed03e9) (w 0x6ec09b401d831e 0x22e2d9808a826f 0x20b7c5b30325 0xc1407640018022)) (q (w 0x6ec04f814a81db 0xa60208028813f 0x100a0a5c24306d9 0xa6c110845b039a) (w 0xe40368223093e 0x75c0b4816b0966 0x5ae0ec81f303b6 0x76c11180e90865))) (q (q (w 0x4a41cf842f0802 0x23c259803900da 0x5ac0d581b70366 0xbac060809f032e) (w 0x23e01d81d9028a 0x86406d809d01bd 0x304047809b013b 0x23e01d82eb028a)) (q (w 0x1b411183450bc9 0x27e0c082250966 0x3da060c09701e1 0xf6c1db83b90506) (w 0x3de12b827a81e3 0x85c13a820f0731 0x754079805703fa 0x15e2f480290272)))) (q (q (q (w 0x159209cc1cf0349 0x12ac29a85630002 0x3dc2b484790a3a 0x167c2c984230aee) (w 0xbb41fc83fd04b6 0x617580890252 0x3c402382890add 0xfec12d859f0b52)) (q (w 0x234094821107f2 0xbac04480db0102 0x24142852281ef 0xfec2d48001055a) (w 0x23c0cb81290422 0x3c4106400185d6 0x8441fd85a9011e 0x261758089011e))) (q (q (w 0x6417d829b0a21 0x37c00482990162 0x31c0618001011a 0x6047803b01ee) (w 0x32c06e85f500ad 0x6fc00c85d48013 0x16ec06d80df018e 0x2400080e7011a)) (q (w 0x601d814503b6 0x15e14e861903e5 0x604781450002 0x124046812900fd) (w 0xabc17580dd01b6 0x144413882de8163 0x31c06185c305f6 0xabc05880f1816a))))) (q (q (q (q (w 0x3f407282ee8163 0x37406d85f50092 0x974153416b855e 0xbec28882df050a) (w 0x2d406380c30b86 0x2404480b102d6 0x2615782eb03b6 0x5c4083800d0559)) (q (w 0x10540f981d70466 0x40ec80090b66 0x6047803b028a 0xd0c12083b90add) (w 0x16a4080804704b6 0x1fc1fd81310082 0x204046812905da 0x22406e80db003e))) (q (q (w 0x25c09c400985d6 0x24175808901e2 0xd3a023c03b0002 0x3cc0ea402f805e) (w 0x17d400f80290182 0x32c2f480dd01b6 0x31c01781be8053 0x39c04685bb01b6)) (q (w 0xbc02b8046805f 0xa404781db028a 0x15ec147402f8076 0x3f41f881250aee) (w 0xe2412e80e5057e 0xb7c177826f0536 0xbec17185110a4a 0x2d406380c30b86)))) (q (q (q (w 0xbac04480b102d6 0x8cc0b84047855e 0x764023835b03e6 0x40ed8029005e) (w 0x6047803b028a 0xf34063842b0035 0x5ec0f580730232 0x7ca012c249004a)) (q (w 0x941cd807700c6 0x601d81450002 0x3dc017c0cd01e1 0x76c07382eb0112) (w 0x40dc81bb011e 0x11a2023c03b0052 0x31c06182ef01ca 0xbac04480b102d6))) (q (q (w 0x11c0ed82af0052 0x40dc81bb0076 0x2240178008808f 0x6e404781db01ce) (w 0xa400081bb05d6 0x3a2004c03b008e 0xbac04480b103b2 0x6e40dd81b3036e)) (q (w 0x2401d80290002 0x61a004c03b03b6 0x11e0bd802f83b2 0x601d80010012) (w 0x404d809d0075 0x5ec01781a48013 0xec000809b0012 0xa42004c1dd0003)))))) (q (q (q (q (q (w 0x6440f9800902ce 0x40f281e10012 0x4a40468254805f 0x64201dc1f30532) (w 0xbc0db81b303ca 0xa32017c0090002 0x15e0f281f303c2 0x6cc039c1b70321)) (q (w 0x4004802f00ae 0xea000c00103ca 0x4b2004c1290372 0x6dc20a402f82ce) (w 0x26c06f811707d6 0x105401085a48077 0x26c06d80df007a 0x99c0f380d080af))) (q (q (w 0x37c01e85a50106 0x153203bc09b01b6 0x149c049835d068a 0xe742168253078e) (w 0x1fe2a985750a96 0x116403f83610841 0x15541c481450ae2 0xb6c0cd407f8aa6)) (q (w 0xcd40a383108107 0x10642b9841305f2 0x114a044c3450126 0x10c04080db0bc6) (w 0x109410d859f0a4e 0x14f412e857b0332 0xa400485510a62 0x262a785530396)))) (q (q (q (w 0x24021c01109f9 0x154c2a885550712 0x403f854e8013 0x20620a82ac80ff) (w 0x20203fc12900fd 0x2340dc80db018e 0x152c2a8851500fe 0x10c00081450012)) (q (w 0x12425140098002 0x12615780dd0bea 0x122405d80e30945 0xf2429e825d0172) (w 0x126157804908a6 0x8f40ec81d70379 0x12400480010086 0x14c42a885550712))) (q (q (w 0x222004c0010aa6 0x21c15b40498642 0x226034807f85ea 0xdd4047c02903b6) (w 0xa4a04ec009028a 0x2740f9834f0206 0x440b640b1828a 0x2e60088506816b)) (q (w 0x22205dc0110a19 0x27400480e106ea 0x2c40d981b7028a 0x140c02485048183) (w 0x9e405a80bb0022 0x7c07c40498172 0x2d606c84f8803f 0x1406e801f01b5))))) (q (q (q (q (w 0x50c1a082c30476 0xbcc16e85c7027a 0x304024807f040a 0x2740a2800906ea) (w 0x7e05881b70146 0x27400f80110a11 0x82c0208408803f 0x3741b0807f00b6)) (q (w 0x324159404986ea 0x9b40a280d30092 0x1fc07080688093 0x6dc1ba804900b7) (w 0x7c0a282950366 0x2200fc009013a 0x1740f94049811e 0x2340dc80d501be))) (q (q (w 0x23e0ef808880bb 0x51408a82070159 0x174024802f055e 0x20204ec009003e) (w 0x28e0f4810701c6 0x2b627d82d50905 0xbc04e808f0145 0x4fc00f805d0092)) (q (w 0xaca04ec00903e6 0x274051c2a504da 0x7c02e8049055e 0x1a4019409d8012) (w 0x7c40c881e30282 0x124017809d0366 0x276004801f00ba 0x12404e82af0145)))) (q (q (q (w 0x7e004801f00ba 0x167c2c9836f0211 0xb5412e85e1086e 0x5dc01c8231093e) (w 0x75c11181d30966 0x174018404983b6 0xac406a80df0032 0x12200cc23d011a)) (q (w 0x6411e81d90052 0x4fc11e81908063 0x8406f404983e6 0x23c024405d812e) (w 0x2400f80310032 0x8f40d9805a8093 0x2400f80310032 0x10416640498092))) (q (q (w 0x81407d80c901ba 0x7a4043807f042e 0x7cc02e813f00d6 0x1fa020c26d0032) (w 0x50c17a836d0456 0x6cc0c8816500b7 0x6401880490082 0x26004801f047a)) (q (w 0x660ec81d70071 0x97c003800d01dd 0xe6c0eb8233020e 0x3609f81bb0b66) (w 0x7e07f8127026d 0xfcc003800f0305 0xc54103400783d2 0x62c17081950752))))))) (q (q (q (q (w 0x16cc09f800d000e 0x5140dd81f3003e 0x4841d440078012 0x260dd818b032a) (w 0x7740f0829303e5 0x7740f28191000e 0x67a00fc00703c2 0x1c0f0801f036e)) (q (w 0x7e1318062800f 0x106c018c5a903f5 0x143428283450126 0x9e40aa82810022) (w 0x1c0f8801f0086 0x47a020c001028a 0x9fc02083610022 0x1c0f8801f005e))) (q (q (w 0x7c400f80b9028a 0xb82020c145000e 0x5d40ca820700ce 0x7c400f813f006e) (w 0x1040088145000e 0xbc00881c68083 0x5140f8801f0093 0x176003804106ba)) (q (w 0x1741a782a1015d 0x7c400f804106b6 0x71a00fc007028a 0x10742818361052e) (w 0x427e81ab0112 0x1414283850d0a16 0x78c0dc84f901b2 0x11c30681b7006e)))) (q (q (q (w 0x106003801f03e6 0xa5c2d480ad0be1 0x14340d583a1084e 0x3b411a83c480bb) (w 0x17c419885d3086e 0xa5c27d80ad00c2 0x174190850d0356 0x1040b6815902ae)) (q (w 0x36409d81e30282 0x142c28380370a0a 0x6e40db860d09f2 0x1c00f81f3008e) (w 0xb1c17a40418022 0x10e412c82f7019e 0x10942cf8573050e 0x13dc190821b0742))) (w 0x13f428580d90a06 0x5d89f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12281716783),(2,1035928531287474323),(3,133055269756975),(4,1121528810648805553),(5,128657558978707),(6,1135044007845879985),(7,1026919682631073939),(8,59),(9,657604719695413264),(10,1532086),(11,76171477315281164759933111),(12,136351992578168),(13,76171477315285562537951401),(14,824258247879999632),(15,76171477301763768539553839),(16,101167351849095),(17,1761465),(18,76171477315259724081848494),(19,136905573990583),(20,1089991520709730487),(21,4828247463051697865716831886419456869456289802),(22,1859759),(23,12282306705),(24,1878124748061155435),(25,7379490355387416322188),(26,1035926882221416550),(27,837768498281513018),(28,1116991675178483832),(29,8929260077799701930158),(31,101167351947411),(32,76171477301774765736255535),(33,15033909344),(35,1135040709311013047),(36,1080977172750327977),(37,118209782104209),(38,11745312913),(39,1135039062526509102),(41,16711549097),(43,14429913271),(45,74962293160178112550772888),(46,2810231495502809942865519050341228939116494904),(47,37783396497493886268317721),(50,9298276039463032750258),(52,1135030815786868892),(54,76171477310752275358351477),(56,12550520971),(57,837771247798878380),(58,623996742129709652536212594744),(59,9335146994216467882130),(60,16645005533),(61,9187577558973266985127),(62,1080992019110232231),(64,1040438178900009098),(65,626471413319534468527132688596),(69,623997044361407791257462669479),(73,13577348635934797389872),(74,8523364136590689566854),(76,833266548055834670),(79,517271073432330506543137326257404762095713),(80,136901480038566),(82,1507501),(83,131956429406352),(84,1515673),(85,1711491561848512627),(86,8043618171438351753274),(89,1026919683100868776),(90,9150548933144977547322),(92,16107651184),(95,837769598330044584),(105,1089998115900416135),(107,202868284883052),(108,9150422813659485626426),(117,70729023428980979499384970),(122,1026919682631073959),(129,1080963428250927248),(133,73146875104243433854066857),(138,1035923583082487942),(141,900803498089742475),(148,1117015867252736089),(149,15532703509397612847192),(151,1103483076057931942),(153,12282355881),(154,810743601982406702),(164,12282282131),(165,1085495068377850032),(166,125356607938735),(167,16711606448),(183,623997044361407791257462661287),(187,810742502202212376),(188,842273746773524627),(191,75264635363083714307678375),(192,1053941280395296874),(194,8966135553199758000274),(196,12483674158),(200,102266662387880),(205,9003105606939157643476),(207,16980017320),(212,1139547611231748280),(214,12483739822),(216,37783101309053563839307802),(222,1008905284121591904),(225,837769597994287247),(228,299615645461891783585207615510),(232,1035926881885814886),(246,13825917006),(251,1094498966614499475),(252,4612208489316382646297),(255,136905506881717),(256,14362820694),(257,76473745663680668939780273),(259,12282405030),(266,16711491729),(268,14429937811),(270,8929264565456276480169),(271,1080966171660509242),(273,810742502202245148),(274,1080962878159519856),(275,1121529913448792245),(278,16980402344),(279,1491118),(283,101167352135827),(284,1080992019110232232),(286,16174735529),(293,113813011087505),(296,1089973376754573478),(303,6789212565475876470904),(304,623996742166850855707648311464),(306,1040449725516800150),(316,16644522104),(318,5111783787408652625982233968566452),(319,12483428368),(340,11745304711),(341,9187505493132019597506),(355,133605831155925),(368,8486331036855090659496),(369,1080944184179867760),(371,824254399454986286),(376,119859251167322),(383,15705358563),(384,1013422079767593006),(385,113809789435950),(407,16645005537),(421,1008885488952279119),(422,11812544665),(423,1080965077316993168),(424,207266331394156),(436,14429569159),(442,8855450565913735274640),(489,11745312907),(497,113809521000494),(500,1139547610225057986),(503,136904768422069),(505,8929061902373466046630),(511,15369437304),(520,873799495061913738),(523,837748703112060986),(527,927843787484307514),(541,1026919682966675591),(544,14698094739),(549,1080987068354658362),(553,1008891537675518010),(578,8855094756801476419601),(582,6641602578040726118458),(588,837749804301860922),(590,927821796849270862),(591,963869287847886934),(593,1008886590141939808),(596,1974499),(601,1135006073687965820),(658,1134987379708313724),(699,3449209),(701,13872496542763753201752),(705,16980386011),(706,1135006074023149614),(711,136904298651801),(715,1135009373028253852),(718,16980418780),(724,3416445),(726,963867632808181806),(727,13892796555),(737,102814740168794),(738,102816082477195),(759,977391631870337164),(760,1711436585461702748),(761,11208343687),(774,1482928),(777,1117016417008984216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1864070,get4 s1864070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1864070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xce17a85ef0065 0x6ac000801100b9 0x7c0f980470372 0x1c020835b06ba) (w 0x7c0f980470172 0xd54170401f800e 0x7cc09f803702ea 0x1c00f823d04c2)) (q (w 0x16c01b4041828a 0x1040d981b903e2 0x8f4130800109fa 0x440a28007003e) (w 0xb6c03c819a803f 0xbfc17a82c705e6 0x2e4017841e806f 0x774021803706c2))) (q (q (w 0x44003801f0002 0x106197837c806f 0x7c0f08037033d 0xd740ee8048806f) (w 0x61201bc01f006e 0x126059800f0b06 0xc3410980830b39 0x16c059804080b7)) (q (w 0xdc0f2822d037a 0x7c0f080070002 0x6f402d8048806f 0xdc0f2823d0952) (w 0x1c000801f03c2 0x7e1a8857a800f 0x12cc0bb805f0445 0x44225403780da)))) (q (q (q (w 0x12cc0fc81768083 0x7640de822300da 0x106020812903ae 0x10f42bb857b03a1) (w 0x5dc1a2829f076a 0x127c03684b3044a 0x1260eb81d90302 0xd1406c8389003d)) (q (w 0x143428485070a06 0x4d200fc50509f2 0x16e0c481d703b2 0x176008807509f9) (w 0x5741af80490031 0x6f401b803880bf 0x7cc0ec81ab036e 0x4aa01bc05f0c1a))) (q (q (w 0x1b401a843d0536 0x8940de809f0072 0x5740eb835f0b5a 0xdc0dc81f303b2) (w 0xd8c0ed81cb009e 0x10201bc007009e 0x72020c15f02ba 0x10400ec1e9011a)) (q (w 0x172020c15f02b6 0x1040f981ab0372 0x1760ef81908083 0x1860ad815d0082) (w 0x18340f981e300e5 0x13c01b804100c2 0xa40344037800e 0x184c00380298602))))) (q (q (q (q (w 0xa2020c05f006e 0x1c309804106c6 0xbc1ba4029806e 0x10601b800700b6) (w 0x6041a280d70125 0x8940aa803506be 0xd8c09f81d702ba 0x1040ae801900da)) (q (w 0xa409f81d70b0a 0x12200cc1db000e 0x26401c836306be 0x7cc0ec81b9036e) (w 0x6600380190c1a 0x15ec21385a90155 0x141c28180d90712 0x4427c850d0a12))) (q (q (w 0x640c48363006e 0xa600c8279000e 0x1740ad815f0039 0x640c4815b02ba) (w 0x7a00ec029000e 0x62413c801106be 0x7cc0dc80070032 0x640c48363003a)) (q (w 0xd6402d4019800e 0xd640c4401d847a 0x1c00e8018803f 0x7602380248033) (w 0x7401681d700c9 0xd9427b401d82f6 0x5340f94025849e 0xc421340298a02)))) (q (q (q (w 0xa2016c3210742 0x1434285802d0356 0xd7c28280b50a0e 0x13f2014c0110a06) (w 0x141c0c48029004a 0x1c00c801d0022 0x6400e818906c6 0x4140a64025800e)) (q (w 0x56c0c881b903e6 0x940dc81f302ba 0x64003801d0312 0xd6400d82e0803b) (w 0xd4c17f817b002e 0x6400e8007003e 0x15c00bc01d06aa 0x8c0f9401983e2))) (q (q (w 0x42a00bc019002e 0x6dc10e401981fe 0x4c242849c8037 0x7606980948027) (w 0x5a00cc1b70031 0xec003401f83ba 0x1a012c01f0312 0xa600f818900ae)) (q (w 0xa40db800500ed 0x9400f8189000e 0x4cc0c84005802e 0x1400f81e103ca) (w 0x442464005802e 0x7406d804b03ca 0x62400381e10136 0x774002801b002e)))))) (q (q (q (q (q (w 0x9940a4401d802e 0x7404d807704d2 0x140ee8189000e 0x160028363002e) (w 0x128a003c05100e1 0x87a00bc2e3049e 0x48c101401d86b2 0x960ba825e803f)) (q (w 0xa60da812f0755 0xfba016c1dd0019 0x7041134031831e 0xde00a8200806b) (w 0xe6008801509a9 0x7ca01dc05506d1 0x8e2006c1bb001a 0x77400640418456))) (q (q (w 0x47400f83f2801b 0x11e0af81f2803f 0x1261b2819703d9 0x7bc0248015096d) (w 0xf8a024c011032e 0x12d406380c305ce 0xc0a025c011096e 0x12c06d84b50122)) (q (w 0x1262025c049097a 0x44010803d039e 0x69406f81bb007e 0x92a01ec0050376) (w 0xc408a8103062e 0x165c07f82070012 0x12641f480bd008a 0x7cc01684f509ee)))) (q (q (q (w 0xfc01e809708a6 0x6ec1cd83ff0022 0x16bc24c402d800a 0x25c048800d09ee) (w 0x36c01680050022 0x12c01c8001005a 0x12401c402d8092 0xf61b2802c8073)) (q (w 0x1540a881790939 0xb400884f701be 0xb42e2803d0072 0xfe008803d09ee) (w 0x1274008800709ed 0xe401f80970122 0x942003c03d005a 0x7cc0b38163004a))) (q (q (w 0xb605081bb0736 0x1f201cc1bb0149 0x7fc01a80a10456 0x5840f9403582ea) (w 0xfe006802c807b 0x1a022c253000d 0xe400240498392 0x140dd801e8073)) (q (w 0xd2c003401f81fe 0xc9c0d4801a8097 0x68a00dc0050376 0xe6c1ff825f01ea) (w 0x7a02bc0050376 0x7cc0f080570036 0x6e0f280050376 0x20415582450235))))) (q (q (q (q (w 0xffc00884f505e6 0x8ac006858f0736 0x15c0ca80270062 0x140dd81f3027e) (w 0x65403d817f069e 0x7cc09f8057040e 0x105a00fc0050376 0x7c01780b90022)) (q (w 0x7e0028007001a 0x12013c14f0009 0x3400d402f801a 0x940b7401b800a) (w 0x140dd839b05c2 0x4740f940258036 0x140dd8039004a 0x145400281bb0822))) (q (q (w 0x6c00f804f0002 0x140dd8410804b 0x7c02780010a2a 0x29400740318036) (w 0x6ec1cd83ff02e6 0x44c2518237000a 0x40128031021a 0x7c00281bb009e)) (q (w 0x961af800f8036 0x63401480410751 0x6c0dd827d0032 0x34050800f06c6) (w 0x10ec0754019800a 0xe6c1ff8021004a 0x6401a800d0376 0x5c002800f06c6)))) (q (q (q (w 0x1c05081a700de 0x3600f80050376 0x5c00281bb03ed 0xbfc006810f000e) (w 0x5e007801f06c6 0x6c00b81950115 0x141b181bb00f6 0x3c1af800f001a)) (q (w 0x91c00f80a6801b 0x6ec023400f800e 0x1200bc00f000a 0x85408a4019805a) (w 0x3c01780170032 0xe0068003000a 0x153a006c03f0009 0x13c000800d0096))) (q (q (w 0xc1b1801f0036 0x13c0008042801b 0x7c001800d0222 0x15a000c02f0036) (w 0x40b281690012 0x54000c005004e 0x15424c400384fe 0x8ba002c0dd07a6)) (q (w 0x11422840098002 0x3e0af8507001b 0x110a00bc35f0011 0x6c42f880b70056) (w 0x52c01985070006 0x13cc27f8497000e 0x2140d580170a0a 0x2a42378023006e))))))) (q (q (q (q (w 0x504056848309aa 0xbd4155823f0532 0x70405f81e302b6 0xaec0048001038a) (w 0xbcc00884f50a02 0x5c1d282f4802f 0x661ac8506802f 0x13f4004801d000d)) (q (w 0xa00bc011002e 0x5c003804704a6 0x2400880190012 0x5e0af84168007) (w 0x44004815f0019 0xf4283400d83e6 0x360088009001a 0x6602483630a05))) (q (q (w 0x2d40d583590a0e 0xdc26a846f010a 0x24008850b0046 0x3400180010152) (w 0x6e00080150007 0x4417880030a19 0x16410c80128007 0xec06e804d00a2)) (q (w 0x774292401386b2 0xec06385c30036 0x140a009c0130186 0x1200dc01103ba) (w 0x32424c401d8882 0xd64117401f818a 0x4c00440218002 0x960ae80be8027)))) (q (q (q (w 0x7cc0108011001d 0x2600480130046 0x40d6815b0049 0x14c0f280be801f) (w 0x4e0ee800f0002 0x21402483630035 0xd3423780b5035e 0x4c28581e5017e)) (q (w 0x141c0d68037001e 0x240ee84d50042 0x5c30680010022 0x8428381ad000e) (w 0x4e00881dd0002 0x6b428580b50031 0x11bc04280210a0e 0x426a8009006e))) (q (q (w 0x26008800d0356 0x70c00f85f302a5 0x2fc09e800b000a 0x240e081c5001e) (w 0x440d68007048e 0x3400980010006 0x1600081ad06be 0x1400e82a9003d)) (w 0x400881ad0006 0x80150026 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864070 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1695 65) 98),Z3762,(R (R u1 Z18 1) u2 2)⟩,⟨Z512,(R u98 Z2160 98),Z3944,Z512⟩,⟨(R u82 Z909 82),Z2538,Z4058,(R u82 Z909 82)⟩,⟨Z1282,(R Z2962 u123 123),Z1282,Z1282⟩⟩,⟨⟨(R u65 Z126 65),Z1792,Z3830,(R u65 Z126 65)⟩,⟨Z565,Z2242,Z3998,Z565⟩,⟨(R u82 Z1000 82),Z2652,Z4098,(R u82 Z1000 82)⟩,⟨(R Z1388 u95 95),(R (R Z3096 u59 59) u64 64),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1936 98),Z3878,(R u65 Z233 65)⟩,⟨(R u79 Z648 79),(R (R Z2300 u47 47) u61 61),Z4024,(R u79 Z648 79)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2751 u125 125),Z4129,(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u96 Z1433 96),Z3325,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2089,Z3915,(R (R Z403 u80 80) u104 104)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2363,Z4041,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 Z1217 96),(R u127 (R u119 Z2849 119) 127),Z4152,(R u96 Z1217 96)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3697,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1735 98),Z3767,(R u65 Z27 65)⟩,⟨(R u79 Z539 79),(R (R Z2193 u47 47) u59 59),Z3952,(R u79 Z539 79)⟩,⟨Z917,(R u98 (R u82 Z2583 82) 98),Z4062,Z917⟩,⟨(R u82 Z1316 82),Z2966,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1827 98),Z3860,(R u65 Z130 65)⟩,⟨Z601,Z2256,Z4008,Z601⟩,⟨(R u82 Z1011 82),Z2691,Z4107,(R u82 Z1011 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1984 u47 47) u55 55),Z3896,(R u79 Z328 79)⟩,⟨(R u79 Z659 79),(R (R Z2325 u111 111) u125 125),Z4028,(R u79 Z659 79)⟩,⟨(R u119 Z1159 119),Z2767,Z4134,(R u119 Z1159 119)⟩,⟨Z1444,Z3341,Z1444,Z1444⟩⟩,⟨⟨(R u65 Z434 65),Z2106,Z3921,(R u65 Z434 65)⟩,⟨Z795,Z2380,Z4045,Z795⟩,⟨(R u96 Z1226 96),Z2872,Z4162,(R u96 Z1226 96)⟩,⟨(R u94 Z1551 94),Z3721,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1740 98),Z3791,(R u65 Z32 65)⟩,⟨(R u79 Z550 79),(R Z2218 u111 111),Z3982,(R u79 Z550 79)⟩,⟨Z961,(R (R Z2616 u55 55) u59 59),Z4082,Z961⟩,⟨(R u82 Z1329 82),Z2994,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1854,Z3864,(R Z190 u66 66)⟩,⟨(R Z616 u80 80),Z2267,Z4014,(R Z616 u80 80)⟩,⟨Z1069,Z2700,Z4115,Z1069⟩,⟨Z1414,Z3177,Z1414,Z1414⟩⟩,⟨⟨(R u79 Z340 79),(R u40 Z2020 40),Z3902,(R u79 Z340 79)⟩,⟨Z669,Z2332,Z4032,Z669⟩,⟨(R u119 Z1174 119),Z2804,Z4138,(R u119 Z1174 119)⟩,⟨(R u94 Z1481 94),Z3495,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨(R u65 Z447 65),Z2115,Z3927,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4049,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1262,(R (R Z2933 u59 59) u61 61),Z1262,Z1262⟩,⟨(R u96 (R u94 Z1643 94) 96),Z3737,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1752,Z3826,(R u65 Z115 65)⟩,⟨(R u79 Z556 79),Z2223,Z3986,(R u79 Z556 79)⟩,⟨Z970,(R u119 Z2633 119),Z4092,Z970⟩,⟨(R u31 Z1346 31),Z3017,(R u31 Z1346 31),(R u31 Z1346 31)⟩⟩,⟨⟨(R u65 Z221 65),Z1886,Z3874,(R u65 Z221 65)⟩,⟨Z628,Z2275,Z4020,Z628⟩,⟨Z1075,(R u119 Z2729 119),Z4122,Z1075⟩,⟨(R u96 Z1426 96),(R (R (R Z3201 u30 30) u61 61) u64 64),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u79 Z346 79),Z2064,Z3909,(R u79 Z346 79)⟩,⟨(R u79 Z761 79),Z2357,Z4037,(R u79 Z761 79)⟩,⟨Z1192,(R u127 (R u119 Z2841 119) 127),Z4144,Z1192⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3632,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨Z460,(R u98 Z2152 98),Z3936,Z460⟩,⟨(R u82 Z902 82),Z2499,Z4054,(R u82 Z902 82)⟩,⟨Z1273,Z2958,Z1273,Z1273⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3758,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R Z1729 u2 2) 34),Z3763,(R u65 Z24 65)⟩,⟨Z521,(R u98 Z2161 98),Z3945,Z521⟩,⟨(R u82 Z910 82),(R u34 (R u18 Z2551 18) 34),Z4059,(R u82 Z910 82)⟩,⟨Z1285,(R Z2963 u125 125),Z1285,Z1285⟩⟩,⟨⟨(R u65 Z127 65),Z1795,Z3833,(R u65 Z127 65)⟩,⟨Z571,Z2250,Z4000,Z571⟩,⟨(R u82 Z1007 82),Z2665,Z4100,(R u82 Z1007 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3113,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1948 98),Z3879,(R u65 Z237 65)⟩,⟨(R u79 Z656 79),Z2311,Z4025,(R u79 Z656 79)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2753,Z4130,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u96 Z1437 96),Z3328,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2093,Z3916,(R (R Z405 u80 80) u104 104)⟩,⟨Z788,Z2367,Z4042,Z788⟩,⟨(R u96 Z1222 96),(R u127 (R u119 Z2850 119) 127),Z4154,(R u96 Z1222 96)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3716,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),Z3774,(R u65 Z28 65)⟩,⟨(R u79 Z543 79),(R (R Z2195 u47 47) u59 59),Z3954,(R u79 Z543 79)⟩,⟨Z948,(R u98 (R u82 Z2586 82) 98),Z4063,Z948⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2977,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z146,(R u98 Z1839 98),Z3861,Z146⟩,⟨(R Z612 u80 80),Z2261,Z4009,(R Z612 u80 80)⟩,⟨(R u82 Z1012 82),Z2696,Z4108,(R u82 Z1012 82)⟩,⟨Z1394,(R (R Z3120 u123 123) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2006 u104 104) u111 111),Z3899,(R u79 Z331 79)⟩,⟨(R u79 Z660 79),(R (R Z2326 u111 111) u125 125),Z4029,(R u79 Z660 79)⟩,⟨Z1161,Z2768,Z4135,Z1161⟩,⟨Z1447,Z3424,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z437 65),Z2109,Z3922,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2435,Z4046,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1228 96),(R (R Z2881 u55 55) u64 64),Z4163,(R u96 Z1228 96)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3722,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1742 98),Z3801,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z551 79),(R (R Z2219 u111 111) u123 123),Z3983,(R u79 Z551 79)⟩,⟨Z963,(R (R Z2619 u55 55) u59 59),Z4084,Z963⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2995,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R Z191 u66 66),Z1855,Z3866,(R Z191 u66 66)⟩,⟨(R Z617 u80 80),Z2268,Z4016,(R Z617 u80 80)⟩,⟨Z1070,(R (R Z2721 u55 55) u61 61),Z4117,Z1070⟩,⟨(R u96 Z1421 96),(R (R Z3198 u61 61) u64 64),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u40 Z2021 40),Z3905,(R u79 Z341 79)⟩,⟨(R u94 Z703 94),Z2333,Z4033,(R u94 Z703 94)⟩,⟨(R Z1176 u95 95),(R u127 (R u119 Z2834 119) 127),Z4139,(R Z1176 u95 95)⟩,⟨Z1490,Z3496,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2145 98),Z3929,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z4051,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1264,(R (R Z2938 u59 59) u61 61),Z1264,Z1264⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3739,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1763,Z3827,(R u65 Z116 65)⟩,⟨(R u79 Z557 79),Z2229,Z3992,(R u79 Z557 79)⟩,⟨(R u18 Z981 18),Z2636,Z4094,(R u18 Z981 18)⟩,⟨(R u31 Z1347 31),Z3071,(R u31 Z1347 31),(R u31 Z1347 31)⟩⟩,⟨⟨(R u65 Z225 65),Z1898,Z3875,(R u65 Z225 65)⟩,⟨(R u79 Z645 79),Z2276,Z4021,(R u79 Z645 79)⟩,⟨Z1076,(R u119 Z2738 119),Z4123,Z1076⟩,⟨(R u96 Z1427 96),(R u94 Z3222 94),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z349,Z2065,Z3911,Z349⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2358,Z4038,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1210 96),(R u127 (R u119 Z2843 119) 127),Z4146,(R u96 Z1210 96)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3639,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨Z472,(R u98 Z2154 98),Z3938,Z472⟩,⟨(R u82 Z903 82),Z2512,Z4055,(R u82 Z903 82)⟩,⟨Z1274,(R (R Z2959 u123 123) u125 125),Z1274,Z1274⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3759,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1730 98),Z3764,(R u65 Z25 65)⟩,⟨Z522,(R u98 Z2163 98),Z3948,Z522⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2561 18) 34),Z4060,(R u82 Z914 82)⟩,⟨Z1286,(R (R Z2964 u123 123) u125 125),Z1286,Z1286⟩⟩,⟨⟨(R u65 Z128 65),Z1799,Z3858,(R u65 Z128 65)⟩,⟨Z588,Z2254,Z4004,Z588⟩,⟨(R u82 Z1008 82),Z2678,Z4102,(R u82 Z1008 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3117,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1949 98),Z3881,(R u65 Z238 65)⟩,⟨(R u79 Z657 79),(R (R Z2323 u111 111) u125 125),Z4026,(R u79 Z657 79)⟩,⟨Z1129,Z2755,Z4131,Z1129⟩,⟨(R u96 Z1438 96),Z3333,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u1 Z417 1),Z2096,Z3917,(R u1 Z417 1)⟩,⟨Z790,Z2369,Z4043,Z790⟩,⟨(R u96 Z1223 96),(R u127 (R u119 Z2852 119) 127),Z4158,(R u96 Z1223 96)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3718,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1737 98),Z3784,(R u65 Z29 65)⟩,⟨(R u79 Z544 79),Z2200,Z3960,(R u79 Z544 79)⟩,⟨Z952,(R u98 (R u82 Z2587 82) 98),Z4064,Z952⟩,⟨(R u82 Z1323 82),Z2978,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z159,(R u98 Z1840 98),Z3862,Z159⟩,⟨(R Z613 u80 80),Z2262,Z4010,(R Z613 u80 80)⟩,⟨Z1052,Z2697,Z4110,Z1052⟩,⟨Z1403,(R (R Z3122 u123 123) u128 128),Z1403,Z1403⟩⟩,⟨⟨(R u79 Z334 79),(R u40 Z2017 40),Z3900,(R u79 Z334 79)⟩,⟨Z663,(R (R Z2328 u111 111) u125 125),Z4030,Z663⟩,⟨(R u119 Z1162 119),Z2782,Z4136,(R u119 Z1162 119)⟩,⟨(R u94 Z1478 94),Z3439,(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩,⟨⟨(R u65 Z443 65),Z2112,Z3923,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2458 u47 47) u64 64),Z4047,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1231,(R (R Z2911 u104 104) u128 128),Z4164,Z1231⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3733,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R Z1745 u66 66) 98),Z3803,Z88⟩,⟨Z554,(R (R Z2221 u111 111) u123 123),Z3984,Z554⟩,⟨Z966,(R u119 Z2627 119),Z4086,Z966⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2997,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z194,Z1866,Z3868,Z194⟩,⟨Z618,Z2271,Z4017,Z618⟩,⟨Z1072,(R (R Z2722 u55 55) u61 61),Z4120,Z1072⟩,⟨Z1424,(R (R (R Z3199 u30 30) u61 61) u64 64),Z1424,Z1424⟩⟩,⟨⟨(R u79 Z343 79),(R u40 Z2028 40),Z3906,(R u79 Z343 79)⟩,⟨(R u94 Z716 94),Z2339,Z4034,(R u94 Z716 94)⟩,⟨Z1182,(R u127 (R u119 Z2837 119) 127),Z4140,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z3560,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2148 98),Z3931,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4052,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1265,Z2946,Z1265,Z1265⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3741,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1764,Z3828,(R u65 Z117 65)⟩,⟨Z558,Z2230,Z3994,Z558⟩,⟨(R u82 Z997 82),(R u119 Z2639 119),Z4095,(R u82 Z997 82)⟩,⟨Z1370,(R (R Z3092 u59 59) u64 64),Z1370,Z1370⟩⟩,⟨⟨(R u65 Z231 65),Z1901,Z3876,(R u65 Z231 65)⟩,⟨(R u79 Z646 79),(R (R Z2297 u47 47) u61 61),Z4022,(R u79 Z646 79)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u119 Z2739 119),Z4124,(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1430,(R (R Z3224 u125 125) u128 128),Z1430,Z1430⟩⟩,⟨⟨Z385,Z2076,Z3912,Z385⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2359,Z4039,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1213 96),(R u127 (R u119 Z2846 119) 127),Z4148,(R u96 Z1213 96)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3641,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z2157 98),Z3942,(R Z509 u66 66)⟩,⟨(R u82 Z906 82),Z2513,Z4056,(R u82 Z906 82)⟩,⟨Z1277,(R (R Z2960 u123 123) u125 125),Z1277,Z1277⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3760,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1732 98),Z3765,(R u65 Z26 65)⟩,⟨(R Z533 u15 15),(R (R Z2191 u47 47) u59 59),Z3951,(R Z533 u15 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2577 82) 98),Z4061,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1297 18),Z2965,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 Z1803 34),Z3859,(R u65 Z129 65)⟩,⟨Z590,Z2255,Z4006,Z590⟩,⟨(R u82 Z1009 82),Z2682,Z4105,(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z300,Z1958,Z3895,Z300⟩,⟨(R u79 Z658 79),(R Z2324 u111 111),Z4027,(R u79 Z658 79)⟩,⟨(R u31 Z1140 31),Z2761,Z4132,(R u31 Z1140 31)⟩,⟨(R u96 Z1439 96),Z3335,(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u1 Z421 1),Z2102,Z3918,(R u1 Z421 1)⟩,⟨Z792,Z2370,Z4044,Z792⟩,⟨(R u96 Z1225 96),Z2859,Z4159,(R u96 Z1225 96)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3719,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1739 98),Z3789,(R u65 Z31 65)⟩,⟨(R u79 Z545 79),(R (R Z2217 u111 111) u123 123),Z3981,(R u79 Z545 79)⟩,⟨Z960,(R (R Z2615 u55 55) u59 59),Z4080,Z960⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2992,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z175,(R u98 Z1841 98),Z3863,Z175⟩,⟨(R Z614 u80 80),Z2266,Z4012,(R Z614 u80 80)⟩,⟨Z1063,Z2699,Z4112,Z1063⟩,⟨Z1404,(R Z3123 u128 128),Z1404,Z1404⟩⟩,⟨⟨(R u79 Z335 79),(R u40 Z2019 40),Z3901,(R u79 Z335 79)⟩,⟨Z664,Z2329,Z4031,Z664⟩,⟨(R u119 Z1171 119),Z2783,Z4137,(R u119 Z1171 119)⟩,⟨(R u94 Z1479 94),Z3488,(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩,⟨⟨(R u65 Z446 65),Z2114,Z3924,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4048,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1256,Z2912,Z4166,Z1256⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3735,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1746,Z3809,(R u1 Z102 1)⟩,⟨(R u79 Z555 79),(R (R Z2222 u111 111) u123 123),Z3985,(R u79 Z555 79)⟩,⟨Z967,Z2630,Z4090,Z967⟩,⟨Z1341,Z3016,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z212 1),Z1867,Z3873,(R u1 Z212 1)⟩,⟨Z627,Z2273,Z4018,Z627⟩,⟨Z1074,(R u119 Z2727 119),Z4121,Z1074⟩,⟨(R u96 Z1425 96),(R (R (R Z3200 u30 30) u61 61) u64 64),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u79 Z344 79),(R u40 Z2031 40),Z3908,(R u79 Z344 79)⟩,⟨(R Z719 u80 80),Z2345,Z4036,(R Z719 u80 80)⟩,⟨Z1189,(R u127 (R u119 Z2840 119) 127),Z4142,Z1189⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3620,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2151 98),Z3933,(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2488,Z4053,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1268,Z2948,Z1268,Z1268⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3756,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1789,Z3829,(R u65 Z125 65)⟩,⟨Z562,Z2233,Z3996,Z562⟩,⟨(R u82 Z998 82),Z2647,Z4096,(R u82 Z998 82)⟩,⟨Z1375,(R (R Z3094 u59 59) u64 64),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z232 65),Z1905,Z3877,(R u65 Z232 65)⟩,⟨(R u79 Z647 79),(R (R Z2299 u47 47) u61 61),Z4023,(R u79 Z647 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2745,Z4126,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u96 Z1432 96),Z3317,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z2077,Z3914,(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2361,Z4040,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1216 96),(R u127 (R u119 Z2847 119) 127),Z4150,(R u96 Z1216 96)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3682,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2158 98),Z3943,(R Z510 u66 66)⟩,⟨(R u82 Z907 82),Z2537,Z4057,(R u82 Z907 82)⟩,⟨Z1280,(R (R Z2961 u123 123) u125 125),Z1280,Z1280⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3761,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
