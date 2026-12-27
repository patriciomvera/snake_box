import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602810945683) (lf 120410684874907) (lf 3285391)) (node (lf 12013707411) (lf 12685107371) (lf 1117024664621220008) (lf 1294366)) (node (lf 120409073885339) (lf 15638012041) (lf 2039929) (lf 120409073885339)) (node (lf 15637749897) (lf 63227757748243) (lf 3522871) (lf 15637749897))) (node (node (lf 11208417415) (lf 12416622741) (lf 121510263619740) (lf 3375485)) (node (lf 47830836371475) (lf 4094009373) (lf 7584194637) (lf 1523770)) (node (lf 1288081172555022350) (lf 129206509461643) (lf 208914457788476) (lf 1288081172555022350)) (node (lf 3288703019) (lf 1089990970954113170) (lf 3227973) (lf 3288703019))) (node (node (lf 11476885643) (lf 12416639143) (lf 16242262243) (lf 119856431841296)) (node (lf 118209782145159) (lf 1745101) (lf 1085497268139327664) (lf 131955757547606)) (node (lf 1482925) (lf 15906513101) (lf 3375385) (lf 1482925)) (node (lf 3288653839) (lf 12617996333166656897046) (lf 3424599) (lf 3288653839))) (node (node (lf 113809185431691) (lf 66524279021593) (lf 62129454243881) (lf 136349643374616)) (node (lf 17044376608779) (lf 963883583378350214) (lf 133605831098546) (lf 131957099724906)) (node (lf 126455112851590) (lf 62127843434573) (lf 3309863) (lf 126455112851590)) (node (lf 132503030833297) (lf 136903762043093) (lf 3359079) (lf 132503030833297)))) (node (node (node (lf 9799024774) (lf 1089971177462849682) (lf 120960977551514) (lf 3482023)) (node (lf 12013756563) (lf 846779546229620890) (lf 1630362445917274154) (lf 136350046027806)) (node (lf 120409073868939) (lf 58829174300683) (lf 1693419987324829752) (lf 120409073868939)) (node (lf 58827831877675) (lf 120410953392339) (lf 3473723) (lf 58827831877675))) (node (node (lf 84122371432583) (lf 9002857885867424759956) (lf 6376054863) (lf 3359103)) (node (lf 47832447049751) (lf 1532063) (lf 132507057873069) (lf 136351925076026)) (node (lf 10671579287) (lf 1053955576194228362) (lf 3195139) (lf 10671579287)) (node (lf 7315267629) (lf 7852433491) (lf 3293511) (lf 7315267629))) (node (node (lf 86321394720907) (lf 31339772813337) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 7896026205551489900678) (lf 56630687948871) (lf 63228563054643) (lf 126458467762266)) (node (lf 6912548903) (lf 44535523139655) (lf 3359007) (lf 6912548903)) (node (lf 166029477330958) (lf 119311441748119) (lf 3359067) (lf 166029477330958))) (node (node (lf 711647915559436422) (lf 136901614297241) (lf 13282196222757367775272) (lf 113260167282716)) (node (lf 32437673615379) (lf 7047028807) (lf 66528306159669) (lf 32437673615379)) (node (lf 3825541159) (lf 62127843385361) (lf 3359023) (lf 3825541159)) (node (lf 32439284441139) (lf 136903762043033) (lf 3539303) (lf 32439284441139)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 6241869901) (lf 3424627)) (node (lf 954862087519248530) (lf 4094124061) (lf 129758144512170) (lf 119858981978166)) (node (lf 14832345229) (lf 120410416455883) (lf 136905574121656) (lf 14832345229)) (node (lf 10994736881380184383498) (lf 133604958691475) (lf 3375425) (lf 10994736881380184383498))) (node (node (lf 2885804043) (lf 31339772698647) (lf 1859683) (lf 3473791)) (node (lf 118208171548823) (lf 21475328056) (lf 131957301805228) (lf 126457662455886)) (node (lf 10537345169) (lf 6241755211) (lf 3293443) (lf 10537345169)) (node (lf 15906218155) (lf 16443416787) (lf 3342667) (lf 15906218155))) (node (node (lf 5301739535) (lf 8120639543) (lf 128108608643271) (lf 100065759117336)) (node (lf 10330573028832560988168) (lf 118211393167559) (lf 1666395090623021106) (lf 1884262)) (node (lf 6912532487) (lf 12322848423038629232654) (lf 3490079) (lf 6912532487)) (node (lf 7583703085) (lf 118761685926038) (lf 3244381) (lf 7583703085))) (node (node (lf 1204243) (lf 1531963) (lf 132506789404841) (lf 128653330300956)) (node (lf 50031738740763) (lf 14027399367) (lf 8121131061) (lf 50031738740763)) (node (lf 7046832169) (lf 114912858284177) (lf 3522863) (lf 7046832169)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 3342697) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 4094074901) (lf 121510733389981) (lf 3424633)) (node (lf 30238650343447) (lf 4094124061) (lf 7584194667) (lf 131953610063926)) (node (lf 17044242358287) (lf 120410282221707) (lf 7852630077) (lf 17044242358287)) (node (lf 102266125508746) (lf 133605361344659) (lf 3506497) (lf 102266125508746))) (node (node (lf 11476770955) (lf 1396146674501730326) (lf 194621209395299) (lf 100065222246416)) (node (lf 118208171532435) (lf 696393) (lf 1657386792527724592) (lf 119861129461846)) (node (lf 368681) (lf 14832738507) (lf 3482023) (lf 368681)) (node (lf 15906218125) (lf 16443482325) (lf 3539279) (lf 15906218125))) (node (node (lf 2080497671) (lf 8120639541) (lf 127008761233574) (lf 1245208)) (node (lf 14563877013) (lf 127008023109831) (lf 134156727894226) (lf 2031736)) (node (lf 127005875314855) (lf 114363102478478) (lf 3227941) (lf 127005875314855)) (node (lf 925745) (lf 66526426882133) (lf 3514795) (lf 925745))) (node (node (lf 5570224147) (lf 1414163272303001642) (lf 136905372803241) (lf 102265185058846)) (node (lf 102814874558611) (lf 14564335817) (lf 134706483601589) (lf 102814874558611)) (node (lf 15637749927) (lf 941365585509941392) (lf 3359031) (lf 15637749927)) (node (lf 11289920813158069854226) (lf 12765570287955624935450) (lf 3457387) (lf 11289920813158069854226))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 120960977617098) (lf 3375473)) (node (lf 10403111059) (lf 12550824107) (lf 1925227) (lf 126454441230366)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 1693419988130267224) (lf 120407194820755)) (node (lf 1400875) (lf 12470404365078758055954) (lf 3211577) (lf 1400875))) (node (node (lf 13355901063) (lf 16443187381) (lf 6376087639) (lf 3391869)) (node (lf 47832446984211) (lf 103916399665309) (lf 7584194605) (lf 126456320278586)) (node (lf 1302683) (lf 129207314768011) (lf 3129438) (lf 1302683)) (node (lf 4094009387) (lf 1744981) (lf 3293509) (lf 4094009387))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 1892455) (lf 1179664)) (node (lf 6715326495144419672198) (lf 14228750536) (lf 132506990543024) (lf 133055269191766)) (node (lf 12081004712) (lf 15906611405) (lf 3522841) (lf 12081004712)) (node (lf 2886000655) (lf 12617996333166656798742) (lf 3490135) (lf 2886000655))) (node (node (lf 113809185431687) (lf 94300641405253634983526424) (lf 66527500755017) (lf 86871887822876)) (node (lf 32437673631771) (lf 1035941177416278150) (lf 2007157) (lf 136355146301546)) (node (lf 126456052375686) (lf 62127843434569) (lf 3162411) (lf 126456052375686)) (node (lf 132503030800529) (lf 119311441764505) (lf 3408231) (lf 132503030800529)))) (node (node (node (lf 1105927) (lf 1089973376486105234) (lf 120410617757850) (lf 3539313)) (node (lf 14161240211) (lf 1548349) (lf 1630361895557480490) (lf 102266795671606)) (node (lf 6862900449933387776138) (lf 12175256455500821782538) (lf 136905641238745) (lf 6862900449933387776138)) (node (lf 3959775243) (lf 133605092925651) (lf 3506491) (lf 3959775243))) (node (node (lf 900812294652502150) (lf 1499191) (lf 6376054815) (lf 3383707)) (node (lf 47832446984199) (lf 1499295) (lf 130307900154029) (lf 117661569302606)) (node (lf 10671595673) (lf 1053962173263995018) (lf 3227907) (lf 10671595673)) (node (lf 7315365933) (lf 7852499029) (lf 3342663) (lf 7315365933))) (node (node (lf 95118293082253) (lf 66524279136309) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 7896026205551422750854) (lf 56630687883271) (lf 1666395641519816786) (lf 128657491050586)) (node (lf 56628540153895) (lf 52232238784527) (lf 3408159) (lf 56628540153895)) (node (lf 166029074677774) (lf 119311441649815) (lf 3391835) (lf 166029074677774))) (node (node (lf 927828394321764490) (lf 136901614280857) (lf 13282196226605859799080) (lf 119857237147676)) (node (lf 50029859659795) (lf 5973352521) (lf 7852679253) (lf 50029859659795)) (node (lf 7046766631) (lf 132505178595533) (lf 3408175) (lf 7046766631)) (node (lf 63225610018867) (lf 136903762026649) (lf 3178857) (lf 63225610018867)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 6241869853) (lf 3309941)) (node (lf 1237015) (lf 499771) (lf 129758144315562) (lf 1490998)) (node (lf 14832607389) (lf 129206509478091) (lf 136905573990584) (lf 14832607389)) (node (lf 129205167038635) (lf 133605361377491) (lf 3408193) (lf 129205167038635))) (node (node (lf 5033287691) (lf 30239992635415) (lf 63229100089443) (lf 3506559)) (node (lf 100615582834823) (lf 21475328048) (lf 1974385) (lf 128656685744206)) (node (lf 10604478616) (lf 7315497035) (lf 3326211) (lf 10604478616)) (node (lf 12685025453) (lf 14295916693) (lf 3359055) (lf 12685025453))) (node (node (lf 2080497675) (lf 31339772715033) (lf 127558852821190) (lf 113259898847256)) (node (lf 101715094462613) (lf 127007486189767) (lf 134706483716307) (lf 1917034)) (node (lf 56628540137479) (lf 114912858267791) (lf 3522847) (lf 56628540137479)) (node (lf 401449) (lf 118761685827734) (lf 3293533) (lf 401449))) (node (node (lf 1812111379) (lf 33539064487979) (lf 136904835915977) (lf 131951865233436)) (node (lf 50031738707987) (lf 14564270279) (lf 13724918087124272185396) (lf 50031738707987)) (node (lf 7046897705) (lf 132505178595473) (lf 3162419) (lf 7046897705)) (node (lf 63225610002451) (lf 1794139) (lf 3359083) (lf 63225610002451)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 121510666338508) (lf 3449251)) (node (lf 47830836387863) (lf 499765) (lf 62129722712141) (lf 136351656640566)) (node (lf 10551960965571011592206) (lf 129206375243915) (lf 208914994790492) (lf 10551960965571011592206)) (node (lf 128655344107691) (lf 981902380739747986) (lf 3522881) (lf 128655344107691))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 133606435250403) (lf 102264245534736)) (node (lf 118209782145171) (lf 178126521466952) (lf 1657386792259289136) (lf 1753174)) (node (lf 160532187676712) (lf 15906480331) (lf 3514795) (lf 160532187676712)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3162451) (lf 8707709976289488486540))) (node (node (lf 43432789794823) (lf 3825541145) (lf 1908841) (lf 126454038577176)) (node (lf 14563877001) (lf 118211393151111) (lf 134156727894194) (lf 128658296356966)) (node (lf 127005875298439) (lf 114363102445710) (lf 3260709) (lf 127005875298439)) (node (lf 7583703057) (lf 66526426882121) (lf 3162467) (lf 7583703057))) (node (node (lf 3422773267) (lf 1414163272303001626) (lf 132506789159081) (lf 113260301500446)) (node (lf 120407060603027) (lf 15638077641) (lf 136905641074869) (lf 120407060603027)) (node (lf 12416589993) (lf 1080978823225868432) (lf 3424567) (lf 12416589993)) (node (lf 11289920815357093109778) (lf 12765561280206010400794) (lf 3539307) (lf 11289920815357093109778))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 990912328639266970) (lf 3408241)) (node (lf 12013723795) (lf 12550824091) (lf 1630362445917470794) (lf 128653464518686)) (node (lf 120407194820747) (lf 1663051) (lf 1693419988130267192) (lf 120407194820747)) (node (lf 3959791659) (lf 12470512451469814947858) (lf 3359035) (lf 3959791659))) (node (node (lf 13356032135) (lf 16443220149) (lf 6376087631) (lf 3416479)) (node (lf 30238650327047) (lf 103916399599773) (lf 13429734148749316948012) (lf 128655343566906)) (node (lf 1302679) (lf 1053962173398221003) (lf 3162371) (lf 1302679)) (node (lf 7315234859) (lf 5973385299) (lf 3342661) (lf 7315234859))) (node (node (lf 13624500363) (lf 1515577) (lf 57731273482279) (lf 126453501706256)) (node (lf 7895918115861830975622) (lf 1630279) (lf 132506722107568) (lf 136353804124246)) (node (lf 1368103) (lf 15906480269) (lf 3244315) (lf 1368103)) (node (lf 166029477363750) (lf 12617996332616565440534) (lf 3539287) (lf 166029477363750))) (node (node (lf 113810124955787) (lf 136901614297269) (lf 66527500754985) (lf 100066027552796)) (node (lf 50029859676187) (lf 1035945575462789254) (lf 8121131123) (lf 136355548954736)) (node (lf 1384489) (lf 62127843434513) (lf 3244331) (lf 1384489)) (node (lf 97318323159184) (lf 136903762043081) (lf 3424615) (lf 97318323159184)))) (node (node (node (lf 1006706695) (lf 1482805) (lf 1810525) (lf 3359091)) (node (lf 14161436819) (lf 4094124085) (lf 130307900137643) (lf 113261912113206)) (node (lf 10478164998020038606860) (lf 12175328513094859710474) (lf 136905641238713) (lf 10478164998020038606860)) (node (lf 7181131819) (lf 118211795902611) (lf 3522875) (lf 7181131819))) (node (node (lf 1138699) (lf 31339772796967) (lf 6375989279) (lf 3408255)) (node (lf 100615582834835) (lf 12483739806) (lf 132507057627309) (lf 119860592590926)) (node (lf 10671595665) (lf 1679437) (lf 3260675) (lf 10671595665)) (node (lf 7315234829) (lf 14564368595) (lf 3244363) (lf 7315234829))) (node (node (lf 1171471) (lf 3825655849) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 1253401) (lf 12027664488512367419398) (lf 1666395641519816754) (lf 131956025983066)) (node (lf 3691307015) (lf 12322848423588720623686) (lf 3440927) (lf 3691307015)) (node (lf 1450033) (lf 118211661586583) (lf 3473755) (lf 1450033))) (node (node (lf 927828394321764486) (lf 136901614182553) (lf 136905372803303) (lf 1277980)) (node (lf 32437673615371) (lf 7047094345) (lf 7852679221) (lf 32437673615371)) (node (lf 3825606697) (lf 114912858316945) (lf 3440943) (lf 3825606697)) (node (lf 63225878454323) (lf 136903761928345) (lf 3211625) (lf 63225878454323)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 12839352759550854397980) (lf 3252619)) (node (lf 17044108140563) (lf 4094124085) (lf 129207784521898) (lf 126456051843126)) (node (lf 8117414155484147122316) (lf 113813212455051) (lf 1121530463204868280) (lf 8117414155484147122316)) (node (lf 129204227498123) (lf 120410953375891) (lf 3440961) (lf 129204227498123))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 194620672491619) (lf 3539327)) (node (lf 118207768879239) (lf 21475295280) (lf 1657386792527921232) (lf 131955220676686)) (node (lf 10604478608) (lf 7315628109) (lf 3350935) (lf 10604478608)) (node (lf 15906250925) (lf 14832836821) (lf 3457359) (lf 15906250925))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 127558852821158) (lf 117657945423896)) (node (lf 12416393367) (lf 113812943986823) (lf 134706483716275) (lf 1966192)) (node (lf 10847144912192706764806) (lf 114363102478534) (lf 3178789) (lf 10847144912192706764806)) (node (lf 7583703081) (lf 118211594469526) (lf 3318163) (lf 7583703081))) (node (node (lf 1812127763) (lf 33539064487963) (lf 136904835915945) (lf 136349911810076)) (node (lf 50031738707979) (lf 15638012103) (lf 136905641320661) (lf 50031738707979)) (node (lf 11879653543) (lf 132505178579089) (lf 3277107) (lf 11879653543)) (node (lf 63225878437907) (lf 12765570287955625001034) (lf 3391851) (lf 63225878437907)))) (node (node (node (lf 11208351879) (lf 12148170901) (lf 121510666338460) (lf 3187075)) (node (lf 47832447000599) (lf 499757) (lf 62129722712109) (lf 113262180548666)) (node (lf 1288081172555055126) (lf 129207314800843) (lf 208914994790460) (lf 1288081172555055126)) (node (lf 128654404575370) (lf 1089988771796639890) (lf 3547567) (lf 128654404575370))) (node (node (lf 11476787339) (lf 12416639155) (lf 15705358563) (lf 113259361976336)) (node (lf 118208171532423) (lf 1679561) (lf 132506990739664) (lf 126458199326806)) (node (lf 1417385) (lf 13758980237) (lf 3547567) (lf 1417385)) (node (lf 3288686631) (lf 9003002018649834406036) (lf 3293523) (lf 3288686631))) (node (node (lf 5301723143) (lf 8120639529) (lf 66528037642343) (lf 128653061865496)) (node (lf 7969822186296669536392) (lf 127007486173319) (lf 134156727763122) (lf 131956831289446)) (node (lf 100066833784966) (lf 113813011087502) (lf 3309861) (lf 100066833784966)) (node (lf 7583703085) (lf 66526426882073) (lf 3309923) (lf 7583703085))) (node (node (lf 5570256915) (lf 1414163272302936090) (lf 1080992019110232232) (lf 117658348077086)) (node (lf 102814874558603) (lf 15638143177) (lf 134706416484532) (lf 102814874558603)) (node (lf 15637815465) (lf 1728595) (lf 3473719) (lf 15637815465)) (node (lf 133602945179827) (lf 12765570287405265141786) (lf 3244397) (lf 133602945179827))))) (node (node (node (node (lf 1204363) (lf 837769598330101906) (lf 120960977617050) (lf 3457393)) (node (lf 14161207443) (lf 12550758555) (lf 1630362445917470762) (lf 131951999451166)) (node (lf 120409073868947) (lf 58829979639883) (lf 1693419988130136120) (lf 120409073868947)) (node (lf 7181017131) (lf 12470512453668838203410) (lf 3391803) (lf 7181017131))) (node (node (lf 7305658333200028598407) (lf 16443154581) (lf 6376087583) (lf 3539325)) (node (lf 47830836371463) (lf 1532087) (lf 132507057873101) (lf 131953878499386)) (node (lf 1302671) (lf 981897982156300426) (lf 3187075) (lf 1302671)) (node (lf 4094042157) (lf 6241820755) (lf 3211591) (lf 4094042157))) (node (node (lf 7453250302387237781643) (lf 3825655861) (lf 56631493189671) (lf 128652524994576)) (node (lf 7896026205551489900690) (lf 56630151028807) (lf 1990771) (lf 1785946)) (node (lf 3691323431) (lf 1695823) (lf 3391773) (lf 3691323431)) (node (lf 166029477363726) (lf 119311441748167) (lf 3293529) (lf 166029477363726))) (node (node (lf 113810124955783) (lf 136901614297257) (lf 13282160193960348811304) (lf 102265050841116)) (node (lf 50031738724379) (lf 5973286983) (lf 66528306159701) (lf 50031738724379)) (node (lf 3288670247) (lf 62127843418129) (lf 3309867) (lf 3288670247)) (node (lf 1466419) (lf 119311441666201) (lf 3457383) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 3825639475) (lf 6241869909) (lf 3391859)) (node (lf 810733705035423890) (lf 4094124077) (lf 129758144512202) (lf 117659958689846)) (node (lf 14832345243) (lf 12175328519691929477130) (lf 136905574121688) (lf 14832345243)) (node (lf 7181000715) (lf 133605361361107) (lf 3350935) (lf 7181000715))) (node (node (lf 1812062219) (lf 31339772796951) (lf 12913148743045081579550) (lf 3441023)) (node (lf 118207768879251) (lf 175925887434800) (lf 130307833036972) (lf 1687630)) (node (lf 10671562897) (lf 5436448843) (lf 3285391) (lf 10671562897)) (node (lf 11879686315) (lf 14832804051) (lf 3293515) (lf 11879686315))) (node (node (lf 2080514063) (lf 3825655833) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 10330573028832560988180) (lf 12027736546106405347334) (lf 1666395641519685682) (lf 136354072559706)) (node (lf 6912663591) (lf 12322848423588720590862) (lf 3473695) (lf 6912663591)) (node (lf 401453) (lf 118761685926086) (lf 3490139) (lf 401453))) (node (node (lf 7674638247921714299016) (lf 833265998702641304) (lf 132506789404873) (lf 126454307012636)) (node (lf 50029859659787) (lf 7047159881) (lf 8121131093) (lf 50029859659787)) (node (lf 3288670217) (lf 132505178595529) (lf 3457327) (lf 3288670217)) (node (lf 32439284424723) (lf 977398781112287384) (lf 3309929) (lf 32439284424723)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 121510733455517) (lf 3375481)) (node (lf 30238247673875) (lf 4094124077) (lf 1941613) (lf 128655075131446)) (node (lf 1302559) (lf 129207314784459) (lf 136904768684216) (lf 1302559)) (node (lf 129205167022219) (lf 133605092909203) (lf 3473729) (lf 129205167022219))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 194621209362531) (lf 86871082516496)) (node (lf 118209782161559) (lf 630857) (lf 1657386792527921200) (lf 136353267253326)) (node (lf 10604445840) (lf 14027432139) (lf 3449251) (lf 10604445840)) (node (lf 15906349229) (lf 16443449557) (lf 3490127) (lf 15906349229))) (node (node (lf 5301723147) (lf 3825639449) (lf 127558852591782) (lf 119856968712216)) (node (lf 14563877015) (lf 127008023060679) (lf 133605898215603) (lf 1982578)) (node (lf 100616656707719) (lf 936862535504150670) (lf 3195173) (lf 100616656707719)) (node (lf 401425) (lf 1777753) (lf 3342687) (lf 401425))) (node (node (lf 3422740499) (lf 33539064422427) (lf 136905372803273) (lf 100066161770526)) (node (lf 85232590957988797898440714) (lf 13490512009) (lf 136905641320629) (lf 85232590957988797898440714)) (node (lf 12416524455) (lf 132505178546321) (lf 3309875) (lf 12416524455)) (node (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 3441003) (lf 11289668611578937106450)))) (node (node (node (lf 13355835527) (lf 16443154611) (lf 121510666272924) (lf 3219847)) (node (lf 30238650327059) (lf 499741) (lf 7315742765) (lf 119859250413626)) (node (lf 1288081172555055118) (lf 120410416439435) (lf 208914994659388) (lf 1288081172555055118)) (node (lf 1417261) (lf 1089990970819895442) (lf 3178821) (lf 1417261))) (node (node (lf 13624270987) (lf 101717107957911) (lf 16242229475) (lf 117657408552976)) (node (lf 118209782210711) (lf 1745097) (lf 132506990739632) (lf 128657222615126)) (node (lf 1482921) (lf 14832771277) (lf 3383707) (lf 1482921)) (node (lf 3288686607) (lf 1761367) (lf 3342675) (lf 3288686607))) (node (node (lf 5301854223) (lf 8120639513) (lf 62129454243913) (lf 131951596797976)) (node (lf 1269787) (lf 127008023044231) (lf 1099011914909499570) (lf 136354877866086)) (node (lf 126456052383911) (lf 1712209) (lf 3326245) (lf 126456052383911)) (node (lf 7583703081) (lf 12691900403601361141784) (lf 3342691) (lf 7583703081))) (node (node (lf 5570453523) (lf 1414162721943142426) (lf 1117020816129196200) (lf 119857371365406)) (node (lf 120407060603019) (lf 14564270217) (lf 136355885252788) (lf 120407060603019)) (node (lf 15637881001) (lf 63228026216531) (lf 3506487) (lf 15637881001)) (node (lf 133603213615283) (lf 121510733439179) (lf 3309933) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x190a373c393079d 0xbe416146e983b6 0xd7417883588dd7 0x1bbe16284488ddb) (w 0x1522378c62b0bc1 0x1bce2c885498c56 0x15b62f2861b0ad9 0x1a6c0a7844f038a)) (q (w 0x117436c46f58dbe 0x18ac2c846f78da2 0x1bee37982b28df3 0xd62034c03d00d1) (w 0x14f42cd46fd86da 0xad429d85988b37 0x186c30c45998aa2 0x3c435045958b2a))) (q (q (w 0x1bfe21d84528c33 0x15a21f3c3e70585 0x117428147018c56 0x18ce31985228e07) (w 0x484382c5510a76 0x14fc31485228e0f 0x185a384c6170c53 0x18ac2c2470b8c56)) (q (w 0x168c2ea855c8b0b 0x141a386c2bb0276 0x14e42f3470f8e12 0x1bd2389c44f0e23) (w 0x15a237ac6e503b2 0x1c5615a85698df2 0x100a385c70b0af1 0x5e42404717863a)))) (q (q (q (w 0x1c6e1c984028e33 0x1baa38ec01b06b5 0x1c861ad871f866e 0xb0a391c62b0c05) (w 0xb0a392c36d06e2 0x14f42a94315862a 0x1c9e0a781c48aa7 0xad2394c7010c05)) (q (w 0x18242a7472b83b2 0x1c540e2472d8ade 0x1cbe14886728e2b 0xf4a398c2c506b5) (w 0x108c3634733816a 0x3c408f47358d76 0x1c86390835c8e6f 0x1a0239cc03b0811))) (q (q (w 0x71a39dc6c7084e 0x1cfe33c873d831a 0x15ca3a0c2050011 0x7e42aa85738c3a) (w 0x94411a47438276 0x1d1e14982ae8e8b 0x1d2617882f907a5 0x12d42f0c7230bc1)) (q (w 0x1d361b582c28e97 0x47a3a7c2f105c6 0x86c10347518e5a 0x1d562c285908ea7) (w 0x1d5e29c856f0391 0x1c7a3acc1210a9e 0x18542d0475b875a 0x168620a82bb0ba2))))) (q (q (q (q (w 0x4822e8c3e90a2d 0x18823aec2b30de6 0x18242da475f8a7e 0x16de2ec85b68b6b) (w 0x164a29bc5370af5 0xacc2bdc6230c4a 0x1d8e211867e8ec3 0x1d9607d80ff0011)) (q (w 0x162a2e4c62b0b91 0x18942c3458b8a76 0x173a3b4c54b0ecf 0x1d9434f458b8b16) (w 0x3e407e80088ecb 0xb641aa47658eca 0x18be31785228ed7 0x15ba1f3c3e307cd))) (q (q (w 0x1d5c2cb476d8a72 0x1dbe21486ba8eaf 0x8e23b8c7010c41 0x10ac3554773848a) (w 0x10a433e46ab8cf6 0x15e2355c6ab085a 0x1c2c11c47758c56 0x1de63ba85908eef)) (q (w 0x79c13d477b8472 0x15fe29d857e8efb 0x17023bfc5510472 0x1e062a685c18c36) (w 0x182a2a6c5370a99 0x8ea3c1c4bb0a7a 0x16422bfc5510afe 0x1e1e15987858c52)))) (q (q (q (w 0x148c2b786090c61 0x15c23c4c1c90adf 0x944362478b8a7a 0x1e3631286228d8b) (w 0x144a29dc53b0aa1 0x94436c455187d2 0x155a3c8c6930f1f 0x160e09d85830c3e)) (q (w 0x156c0fd852f0ae9 0x156e2cf82ba8a5f 0x14d609d85350abd 0x101a2afc31f0811) (w 0x10ac3404793810e 0x1e5e21d84908f2b 0xd6a3ccc6250b95 0x16d42a7479b85a2))) (q (q (w 0x1b0423686bc8f3b 0x1d8e3b1867c8d7b 0x1d8c21584270d71 0x1d8e18f84028d73) (w 0x1e1a3cfc37f0d91 0x117422647a1853e 0x16662cc81208f47 0x98a2f0c5e10975)) (q (w 0x1e5435d42638b06 0x1e9621986848b07 0x1b5c3d3c4330da5 0x24610e80908f53) (w 0x87633680e50d8d 0xe361f1838d07a1 0x1eae0ba81790989 0x1eb617c82fd0989)))))) (q (q (q (q (q (w 0xd7417c833706f5 0x14e430347af86b6 0x19b420986c68f63 0x1ed61a084b08f67) (w 0xd6a3dbc62b0be5 0x63413e47b985ba 0x75c15a47bb8532 0x75c3ab82b48f7b)) (q (w 0x184630d86108eaf 0x17ca315c62b0c19 0x5dc0af45f38df2 0x1a440a786c882bf) (w 0x1d5e0a787568df3 0x183628f875f0c19 0x1d7e35784250d8d 0x15543dfc61d0a49))) (q (q (w 0x63c3e0c13b0002 0x139434447c3830e 0x183e312860e8f8b 0x1b523e3c62b0c2d) (w 0x6340e547c98986 0x1f3612886e28f97 0x15a60e385690565 0x23e7c1d70526)) (q (w 0xb92292c5270a4a 0x1e34302452785e2 0x1f4e011835a8fa3 0x14223eac1030011) (w 0xd623ebc2390e16 0x15aa293c35d0a4e 0x944330456b8c4a 0x1d5413e47d9849e)))) (q (q (q (w 0x1f6e1b782c28eab 0x148229ec53d0b19 0x139428f458d892e 0x1f7e12786548fbb) (w 0x18823f0c14f089d 0x14e42be47e38b0a 0x10402184948fcb 0x1fa618e835c8fcf)) (q (w 0x1fae01e803f0929 0x1dbc39a831d0d5d 0x1fbe12882b48fdb 0x165a2d9c7230b65) (w 0x10b434045398a72 0x1cec18e87238d5e 0x14e629c86068fe3 0x1aba303c1f109a1))) (q (q (w 0xe54205476f8ede 0x1de411b47f3820e 0x18742aa47f58562 0x101a3fbc13b0b76) (w 0x18242fc47f9820e 0x179a3fec5890ff7 0x1ff413e45e78fca 0x1ffe31285f48fcb)) (q (w 0x1ff613e87fd090d 0xd6a400c3b10739 0x4bc31f480386de 0x201629e82788c7f) (w 0x17d2394c729038d 0x15ae24581c70ad6 0x12f22fac14f0469 0x18742dd4807892e))))) (q (q (q (q (w 0x202618e840a8b77 0x1922405c45b0a11 0x1482406c1d903ae 0x126425c480f8932) (w 0xf4a409c6031023 0xe4c205481585a2 0x179630d85e4902f 0x15b60e2856d0899)) (q (w 0xd6230dc2d906b9 0x941ea48198076 0xed4161481b8042 0x207e1688354903b) (w 0x14fc30b84e50a0d 0xbcc1e8453f8af2 0x208619c84068af3 0x11fa3adc75b07a5))) (q (q (w 0x11fe25e84c302fa 0x101a411c2db07a9 0xb0a412c2c3076a 0x88c27e4827875e) (w 0x133a414c50f0a2e 0x18360f882990c1a 0x20ae122845b0a2d 0x11f2416c21b04dd)) (q (w 0x20be287851302fe 0x1482394c7290971 0x63424c81c70ee2 0x20c63b681c68ee3) (w 0x167a2b8c7830ae1 0x167e15d80010f7e 0x1e0e0f481ef0f81 0x11740a785e10895)))) (q (q (q (w 0x1efe0c687fc8bc3 0x14823fec14f0cb5 0x107a419c4990826 0xf4220ec41d0582) (w 0xf9c399441f8726 0x20de1dc84d8906b 0xd5241cc38f080e 0x5fc289483b863a)) (q (w 0x15e41ea417f8a1e 0x8dc3bc82b48af3 0x20f602786388ef3 0x102a297c52f0275) (w 0x26c08e48219042 0x18942a5483f8856 0x210e272870e9083 0x148c1fa87990c59))) (q (q (w 0xbec1788456908b 0x212621d84d8908f 0x101c20180430651 0x8dc2a681208653) (w 0x213614f82b09097 0x1212427c343095d 0x11b426248518932 0x172e42085ca90a7)) (q (w 0x213a318c6310a45 0x210626284bd036a 0xfd42fc86090b99 0x4722fcc3070916) (w 0xb641ea460981c6 0x20660218818909f 0x148a382c7050239 0x189431648558c5a))))))) (q (q (q (q (q (q (w 0x146c311c5230c46 0x16962d282ba8c5b 0x148242bc0d504dd 0x1d2c22448598af6) (w 0x216e05481208e97 0x18d22e1c5d90b85 0x9fe291827f0a7a 0xa6413d87e30a41)) (q (w 0x217e312885490bb 0x18d42c0c59d0b01 0xf42430c523046e 0xd52431c3cf0046) (w 0xd72432c359003e 0x219e41182db0036 0x21a643182e3079d 0x21ae1aa886505c9))) (q (q (w 0x145a436c0a90239 0x5de23a845502ee 0x21be23a815908a9 0x21c627b81fd09b5) (w 0x21ce22a802505c1 0xb7422c487588a6 0x114c38c845890ef 0x161e42f85868e33)) (q (w 0x11b4287485f84fa 0x21ee00e835a90f3 0x147a43ec31310d5 0x168c15d487f89c6) (w 0x168e21884d88577 0x1364270821f09fd 0x1c2638485089103 0x11aa441c25f0561)))) (q (q (q (w 0x5ae224844f02d6 0x173a442c3eb0a25 0x42420545cf8bb2 0x221e05482368bb3) (w 0xc9a2c3c58704f5 0x2226248848f008a 0x12f2445c2d9079d 0x204048488d88da)) (q (w 0x246057838c8103 0x21c6c5310001 0x14a400045318a66 0x14ae29580008a53) (w 0x4ea000c52d0001 0x155c09d452d8aaa 0x15562ac813a8a67 0x10ba09dc55d0275))) (q (q (w 0x18d4291442f8bae 0x151e31285468a47 0x176a2a1c59d0a85 0x18742b145578c3a) (w 0x14a630f85288ab3 0x14aa299c61f0a65 0x18542aa452b8c2a 0x630080008aab)) (q (w 0x16ba2aec5d50b51 0x17542de45638baa 0x16a62ea85c68b3b 0xe322d7c5d50ba5) (w 0x175415d438d8baa 0x14c62c785308577 0xaea2c7c42b10d9 0x1d4a1ecc3db07b2))))) (q (q (q (q (w 0xa44158423f847e 0x171e18388448b7b 0x174e1cd808d09b5 0x15da2eac3430985) (w 0x38c13d4577871a 0xc4443545d78522 0x18061d788368bb7 0x185626d83b109c1)) (q (w 0xd6c1aa803f0655 0x13140da84ae8c3b 0xa7429a461f897a 0x18d627a88788c4b) (w 0x20de14985390565 0xad22d1c37d0b45 0x2164159486d8f0a 0x224621884e0911f))) (q (q (w 0x1472449c5310bbd 0x165428447d18fa2 0x14c42df4595856a 0x22561be84dc8b7f) (w 0x22460f3837d1121 0x21023f1c7e304f9 0x734447489788da 0x11b425e84c5092e)) (q (w 0x204e3148812911f 0xac244cc2df07a9 0x6c4258489b8f0a 0x123c44fc495113b) (w 0x228e18e84089143 0x229625184a10e19 0x144a453c31d1141 0xa4c3c348a989c6)))) (q (q (q (w 0xa7c3b088329157 0x39420983f68ec3 0x22b600f83d49067 0xf42457c17308cd) (w 0x21c1cf48b18162 0x1292459c3d3079e 0x11bc22945fd8bfa 0xb5c22948b585ae)) (q (w 0x22e621d88b4916f 0x2202399c2df0e65 0x10ec24748bb8876 0x140c4578506917b) (w 0x132c03f8382915f 0xc5c24748bf899a 0xcc18748c1894e 0x22621a6c34f069a))) (q (q (w 0xcc424248998182 0x14d42f84331866a 0x231607f88169187 0x231e22c82f508a9) (w 0x2222112c22509fd 0x232621d88bd0672 0xad2465c2df07a5 0x9743a348cd8b22)) (q (w 0x73445548cf83be 0x9740ef82ae91a3 0x147c27884ef114a 0xb5c45942af8a42) (w 0x11bc30f48d3857e 0xdf426748d5857a 0x106420b82c291af 0x12541a1889c91b3)))))) (q (q (q (q (q (w 0x940ae489d891e 0x144a46dc45508a6 0x90446d48dd81aa 0x90622a81770a2e) (w 0x237e1c080a10789 0xb0a470c4a7091d 0xf8416148e388ee 0x11cc22948e587ca)) (q (w 0x22de23988b691cf 0x21d622982f310e9 0x23a61f683eb0585 0x21e4475c3b91051) (w 0xcfc37548ed88da 0x11dc41446eb876a 0xa4c15848ef857e 0x23ce07d840691e3))) (q (q (w 0x4ca47ac2930565 0x184426548f7816e 0x116c22648f98c5e 0x144a47ec50f11f7) (w 0x99c28b426584ca 0x23fe0d781e484cf 0x13f241bc8370975 0x1242480c47d027e)) (q (w 0x13dc13249038862 0x24161cc84e084cb 0x81a46ac2f911a9 0x86c044823d050a) (w 0xd0c19d8402847b 0x242619f82c2920f 0x242e27b81ff09b9 0x1362486c29b0561)))) (q (q (q (w 0x10ec45b45d38ba6 0x243e21d8240916f 0x114a488c4a70585 0xeb438b491385b2) (w 0x245e18982c2922b 0xf4a48cc1b10331 0xd7238ec2db0e3a 0xec438b491b80c2)) (q (w 0x2364204491d8772 0x13b40f584cc923f 0xafc16888b289db 0x248e01e83589243) (w 0x2452492c321092a 0xc4c4704915876a 0x11940a5844a91c3 0x249e10787428297))) (q (q (w 0x13ca494c01d02b9 0x207215dc2bb0c26 0xc841ac44f38672 0x24ae27a84d88c27) (w 0x41c205492d8716 0xc4c37e492f8732 0x24c619d84bc8dfb 0x24ce1b5846d0ed6)) (q (w 0x1f6a49ac31306a9 0x11dc30f47db86d6 0x207a49bc2c306de 0xe5c1e8481f86de) (w 0x243e236890e9273 0x131243ec2bd10f9 0xb4430e493b82f6 0x24c6498861e8c3b))))) (q (q (q (q (w 0x7da413c339104d 0x7c43fa493d8aea 0x21de0ad88768feb 0x115a479c39911e5) (w 0x213a49fc15b05ba 0x1c624a0c08b0106 0x145a4a1c45305fa 0x239a4a2c47504da)) (q (w 0xd0416148e785a6 0x25261bf83c0928f 0x252e16183430979 0x22924a6c3b709f9) (w 0x22277c4f109de 0xf4a452c021010e 0x97c34d494f85b6 0x254e14882b292a3))) (q (q (w 0x1c824aac43b0929 0x208c16d83d3075a 0x216642c88f492af 0x147a486c2591219) (w 0x256614d82b1042e 0x256e0e781d30a59 0x1d56149875511e9 0x257607580ef0719)) (q (w 0x257e14682570561 0x25860e781d30275 0x258e1db83ad09b1 0xeb41cd49658876) (w 0x25a61a0849292cf 0x100a4b5c8c11139 0xcaa4b6c4090116 0x11742ca496f866e)))) (q (q (q (w 0x10ec44f459583b2 0xbf4161489f917a 0x10ec4b2887512e3 0x7fc27b84da92e7) (w 0x168e2d1885092eb 0x19624bbc2d30585 0x25e6127879107d2 0x124c28f81830fc5)) (q (w 0x251a3f1c43d09c6 0x25ee41d848f0e92 0x53c4bec2a70d25 0x2606041800892ff) (w 0xa643df4983880a 0x73422d84c08f7f 0x1c443d481c70892 0x10f42c484e10eda))) (q (q (w 0x1b44241818d0f76 0xb6c031835a8983 0x2ec0608008930b 0x179422549878b06) (w 0x219c4c149898bee 0x260e39d87230b06 0xd74375803b0809 0x260a4c5c31f06aa)) (q (w 0x23ac28749838dd6 0x20a4480882e91d7 0x26361b783549203 0x24924c7c4e30a29) (w 0xb4400482c30682 0x1c8c247858305b6 0x207c16149918fe2 0x264441d83410f6a)))))))) (q (q (q (q (q (q (q (w 0x10fc24784950362 0x160c1ca83930712 0x264e3f8873b0e46 0x1c5c41d86eb079d) (w 0x265e2aa85ac932b 0x12744ccc30b0426 0x132c26881490936 0x18ac0e284870916)) (q (w 0x182c301878b0f6e 0x180c24b84b89337 0xf4a4cec7010926 0x7224cfc3cf114a) (w 0x5143eb499d933a 0x1f5e229845908b6 0x1dd422b86171015 0x21400482371036))) (q (q (w 0x1f5c22084dd03ce 0xf8432c86d904aa 0x24c4ca83e3076e 0x262c4c3869307ae) (w 0x213c39d82d91116 0x1dda11bc7230b06 0x115c12a8507028a 0xb0c47282fd0db2)) (q (w 0x205c26e831109c6 0x261c34983d70126 0x2bc32c80851282 0x8dc390801b0012) (w 0x1cec16c888b1316 0x1dde3918583109e 0xb0c18889830ed5 0x1ddc220845305fa)))) (q (q (q (w 0x222c4ca898b046e 0x1c8c2c182d9109e 0x260c1aa42378e76 0x160c1e7898b07aa) (w 0x8e23bbc7230e76 0x24c11b86d1029e 0x1a4c47286d904aa 0x19641ea898b130e)) (q (w 0x1c8c3bb831107ce 0x1f5e2c183cf0e76 0x9543eb83d70a7d 0x261c34988e50db2) (w 0xf9c32c83d51316 0x1b5c1e787770622 0x9562c187230e76 0x21429fc01b0011))) (q (q (w 0x9544b184e10e42 0xf3c1ea843d1316 0x1cec3918583132a 0xa643f14255846e) (w 0x22435084e109ba 0x20643368009020e 0x37c206833f11b2 0xc4441089070806)) (q (w 0x95416882db046e 0x1dde39d85830e46 0x124c350849710b9 0x79c00480410212) (w 0x137406f866d0106 0x205c206841707a2 0x1fc438b8915123a 0x1ddc161873b05b6))))) (q (q (q (q (w 0x160c391825505a2 0x2143b180088faf 0x258c30a860107a2 0x1ddc16187d7087a) (w 0xb4416d82370e76 0x1dde2c1872304aa 0x93c11c85e7089d 0x1a4c36887a9029e)) (q (w 0xed41e88093130e 0x196411b8777058a 0x95416d80090122 0x122a048c5830e46) (w 0x19b40c682910fca 0xc1435080df01f6 0x24420187f9080e 0x1ddc3d486d30e76))) (q (q (w 0xb6c00482370da2 0x246391858304aa 0x179e28a83b90ec5 0x147c3ebc2990cd9) (w 0x1d8c3f1c40d082e 0x1e3439d87230122 0x1ea422d84490bc6 0x1b4412a82c50eee)) (q (w 0x2442f388a9046e 0x160c1f0873b0e46 0x101420b866c8bcf 0x9f23f2c0df01c6) (w 0x17a429e84870a32 0x11240c685e30ffe 0x1d8a405c6d108b6 0x1c8c1f0877711d6)))) (q (q (q (w 0x206e048873b0b06 0x3fc11080d3011d 0x1e343f18405077a 0x143440584490bc6) (w 0x179c3f2881b08b6 0x1ddc3d486d3058a 0xc7c00382370da2 0x1cec39182550122)) (q (w 0x160c1f083d10d02 0x7b423287f6811f 0x9ec22488bf0312 0x14f4378862b04fa) (w 0x19b431386210532 0xfcc3ca84170fc6 0x1d8c27283a30e76 0x1a843f2808f0db2))) (q (q (w 0x1ea4048831f0bb2 0x8dc368873b0da6 0x1b5c3918255058a 0x2602047c6810eee) (w 0x125420583d10082 0x1cec04787f1122a 0x1c8c2c1825505b6 0x23e11b8777087e)) (q (w 0x246188896b0e2d 0x24436982c50981 0x241c11b8777087e 0x13446c866d01be) (w 0x41c350808906b2 0x100c19f88190012 0xb0c188840b05b6 0x1c8c12a82d1011e)))))) (q (q (q (q (q (w 0x1efa069c5830e76 0x1a8406986d50932 0x20643368009020e 0x100c06f833f11b2) (w 0x1ea436982db0816 0x23c16183110122 0x10fc2c1825505a2 0x1b443bb87230e76)) (q (w 0x184004408f846e 0x1c0c3e384ca8123 0x63c0c3899881a7 0x214426884cb0292) (w 0x1edc31581c9038e 0x204430586030f16 0x10fc4bd86d30f52 0xdf41f983470886))) (q (q (w 0x1341e483930dae 0xbe4161832d06be 0x18c374840106aa 0x1c841ca803b0012) (w 0x160c1e3873b0712 0x71a083c723011e 0x124c30581830f16 0x116422d84410976)) (q (w 0x1ba408386d108ae 0xb0c00e80630682 0xec1af82f90012 0x10043908355009a) (w 0xe241c983950e46 0x23c2c183c70e76 0x1cec3f88408820f 0x1ba42b881c88443)))) (q (q (q (w 0xc441aa836d06be 0x250c22d814511ca 0x1c84026845308b2 0xf1c39d83890e46) (w 0x8de259808f0b06 0x41c39d855f0e45 0xe2438f840884ab 0x41c2c1873b011e)) (q (w 0x1a842f0897c877b 0x15ac472818d0db2 0xef41aa83050622 0x1ea436983c70e46) (w 0xe4c22082370da2 0x8842c1873b011e 0x16521dec6e9020e 0x13a42d2853504c2))) (q (q (w 0x196436c80d309ce 0x15ac1f388e5030e 0xda41aa83050622 0x1ba41de835f06ce) (w 0x95400480630c86 0x1b5c1ca837d0e46 0x1ea436983c707ae 0xe4c22082370da2)) (q (w 0x8842c1873b011e 0x2622069c04d020e 0x12640138485028a 0x239400482ff0dee) (w 0xc14188831f0586 0x1b443d480d30812 0x8843698441046e 0xe4c1ca8723020e))))) (q (q (q (q (w 0xf241e3873b0712 0x1212069c08f0b06 0x13942654107900e 0x1b5c1be85f70c22) (w 0x1b443d488e50db2 0x1c8c18882c3116a 0x110406986d50712 0x160c39d808f0726)) (q (w 0x1b443d481070fe2 0x110416188b505fa 0x1fc4188871f0da6 0x34c36a8393060a) (w 0x160c391873b0712 0x207c3a64107811e 0x34c36a810706aa 0x23c1c48723078e))) (q (q (w 0x22069c73b0b06 0xd7400d81078e72 0x23c1ca822187a6 0x1c8c06985830e76) (w 0x116c41486f6846f 0xe4c1c484990e96 0x1b442c1873b011e 0x10fc4c886d30f52)) (q (w 0x8dc16282d90da2 0x1c8c1af836b0daa 0xb0c0698393072a 0x1cec2c1808f0712) (w 0x1c740838358846f 0x23c1ca8723046e 0x41e06985830e76 0x1c8c08382d10441)))) (q (q (q (w 0x1cec2c1808f072a 0x93c3ab410781a6 0xf4c4c38693009e 0x34c4cf88470da2) (w 0x20d432c83710c86 0xb441ca831f0012 0xc4404783890586 0x160c39d8723020e)) (q (w 0xc7c004871d0d02 0xe5439180d3020e 0x34e2c1873b011e 0x7240e686e90f91) (w 0x53c22785e90f16 0x13403082c30686 0xd6400482c505a2 0xe241ca886506aa))) (q (q (w 0xffc391876b0da2 0x160c39d808f01a6 0x1c8c0318090820f 0x160c39d808f072a) (w 0x1a840c687ce8123 0x1340488643054e 0x1ea408386930da6 0x1dac36883931326)) (q (w 0x23c06983ff0e46 0x1c8c1ac85830e76 0x1cec04780d307fe 0x11040a2899c8123) (w 0xbec1af8453108e 0x7244bf86a0820f 0x182c4cd878b031a 0x1b5c1be83f3068e))))))) (q (q (q (q (q (q (w 0x1b4c1ca8009005a 0x41c36889930f52 0x13c3a4801b00d2 0x1b541b886e90c86) (w 0xb0c39182d106de 0xffc0488389067e 0x1cec047839301a6 0x1b4c40886810b06)) (q (w 0x6c03481071326 0xb441af83ff0726 0xdbc36a86e90e92 0xb0c1b88643009e) (w 0x23c1c480d3067e 0x1c8c048873b0b06 0xb441ff835d0d02 0xe24069833f0586))) (q (q (w 0x24439d8583011e 0x6c425740698e46 0x2464108824811f 0x34e3af88d90fad) (w 0xad2083c24f0ef1 0x21400442218ef6 0x10241d78908846f 0x98617882558816)) (q (w 0x138426c821f040d 0xd9e4b7835a85ff 0x14721b4c75b06b5 0xbcc17143bd893e) (w 0x1382171c3d507a2 0x87c27043ff8726 0x1f02200c39309b2 0x81c27044658346)))) (q (q (q (w 0x882200c3930802 0x5e40ae4221849e 0xd62260c45308b2 0x139e3a7847f0676) (w 0x7c421cc8930871 0x6340c5800f00ee 0x72411c8235089e 0x1c043ba86f1038a)) (q (w 0x13a60a782b50b22 0x1a4a286c18d0389 0xeb41e9455f92f2 0x13a22b5c2db1046) (w 0x190a2b8c24f03ae 0x75c36a858386e6 0x4143ea45a583b2 0xb1427486d08bc3))) (q (q (w 0x4ec1ae843b049a 0xe3436b831d092a 0x7bc0f481f10da6 0x60c0c681850316) (w 0x1c042c281c504f6 0x181a0c2c2b30b22 0x125436b837d0862 0x178e3b788170816)) (q (w 0x178e2f1818d0da5 0x53c36882df08b1 0x246424745e7828a 0x15e404845e9892a) (w 0x75c083409187a2 0x17de16c8458820f 0x9861ae826106b1 0x1302303c2d70585))))) (q (q (q (q (w 0x5243e0460b85b2 0x48c034414982a2 0xc1424b84928def 0x1e340c183fb0a42) (w 0x16442c987550b92 0x1d8447a80e70da6 0x1a415486a10526 0x1ecc363866d03b2)) (q (w 0x49403443fb86fa 0x1a842af84e88e07 0xaac15482c50d26 0xfec38183d507a2) (w 0x24021fdc1d900d2 0xe4c2af83d305a2 0x1c8e37b80910712 0x116c27187d1096d))) (q (q (w 0x102a39cc5170a26 0xa8425187390792 0xc7c12982490a6a 0x2c405e80090cb2) (w 0x9143c787230172 0x10bc0ec84b30dee 0xd1c034811707e6 0xd62058c22b077e)) (q (w 0x1bdc1888409067e 0x23942ca86d8817b 0x13a205ec3d7017a 0x49435083d3058a) (w 0x2f4124c0690552 0x19b40ec84430162 0xb143d740b187f6 0x190c12785710492)))) (q (q (q (w 0x1a84095812d0cb2 0x76434982a90162 0x2c625980690556 0x88205ec5590a59) (w 0x183c267422183b2 0x94e3c581c48493 0x213a150c1f10469 0x186c1ad87030eb6)) (q (w 0x2c605886d105b2 0xb6430d8369109d 0xeb41e3872086d3 0x6340e6871487f7) (w 0x196436984c3049e 0xd641f483130676 0x1b54161874f09ce 0xaa435089570162))) (q (q (w 0x1a4c1b486d1029e 0xfec2bc83d50556 0x137c36b442f80d2 0x113c0f381f10862) (w 0x53c3ba86f1046a 0x133c2c888f0899f 0xf8c1f083b70fb2 0xfec1ea82c5085e)) (q (w 0xaa435082ab0d26 0xfee03483690da2 0x1a415482930d41 0x190c0978658885f) (w 0xacc15881d7049e 0x7c436b44cf80d2 0x116c287878f046a 0x16443ba86f1089a)))))) (q (q (q (q (q (w 0xe2c1d8842f099e 0x53c03482a90d42 0x73422d856c899f 0x1b4c26184bd031a) (w 0x1d3c1ac83130676 0xb1416884cf0586 0x53c1fd83d107a6 0x255c35083690da2)) (q (w 0x1a415586930552 0x1a409280b10daa 0xfee40a82c28163 0xf4a267c74904a9) (w 0x1b4a26fc2fd05ea 0x53c46087010a1a 0x23d4368843f0b22 0x139436c81cd111e))) (q (q (w 0x19b41a1860d0986 0x1d7c06988d90586 0x103436b82ab0d26 0x139e03482a90d42) (w 0x18ac0e281830bc5 0x1a4c091875f0e02 0x145a274c0690556 0x1a4c122878f0abe)) (q (w 0x1b42286c0690556 0x5140a7843108aa 0x18ac274856d89a2 0x73428682b50b22) (w 0x7c427384df098a 0xe2426786d50d42 0x102420586d706fa 0x48c154875f102e)))) (q (q (q (w 0x1a405882ab0d26 0x18ac2b68234899f 0x143415a85910eea 0x1a4c15486a103e2) (w 0x23d2273c0690556 0x6340e287010b22 0x2422086d30bce 0x137c1618319062e)) (q (w 0x1a841c4837d09ce 0x2441c986d70552 0xaac349875f0246 0x6f413c450d80d2) (w 0x16443ba8585046a 0x19b412782910562 0x190c097812d0cb2 0x1a840f8850d03ae))) (q (q (w 0x1b5c15586930552 0x1a409180910726 0x2c4267850d8ebe 0x13440a78434899f) (w 0x18ac27487710aae 0x16441a583630ab6 0xcb441b860d09d6 0x236416182b30cda)) (q (w 0x116c26f840d01a6 0x143427381f10812 0x133c0ec86a10d5e 0xdf41c983890dae) (w 0xaa409186930122 0x2c43af80690556 0x40c1ca809081a7 0x2c43af806901a6))))) (q (q (q (q (w 0x1a40938069024a 0x7400f84588163 0x34e2728504803f 0x1872081c2d707a5) (w 0x23d2196c2bd0e92 0xebc204434b83ae 0x982267c5d9073a 0x2c439a876f0fda)) (q (w 0x7a424e87c089cf 0x61224ec02f00f6 0x139c06f85e10016 0x7240c6804d0da6) (w 0x1cd43b78069038a 0xacc2c887010162 0x12220c2c29303b2 0x71c13c827d093a))) (q (q (w 0x63438085850f6e 0x1b4c2c8814d028e 0x139c1598185060a 0x1a4c093812304c2) (w 0x2c439a876f00d2 0x1a4155829303b2 0xe761d7839c830b 0x61424ec2a90d41)) (q (w 0x13a636a818580d2 0x12fa275c14f0da1 0x125c0e686c50d7a 0x122415982b10866) (w 0x16143fd85910916 0xa4c0f882790b12 0x18fc3ef450d8d86 0x1a3c15982b103ae)))) (q (q (q (w 0x156e05880690556 0x2416ac2d51005 0x138441c83990586 0x9e424581e70862) (w 0x156c2c885850f6e 0x139c35f818d0a1a 0x9841828311063e 0x1a84155868f024e)) (q (w 0x13a43b781230552 0x1a40588735030a 0x1a415486a10526 0x187c17a835a830b) (w 0x1e44158450d86de 0xee42fd88790b36 0x10f4203848b076a 0xb0c41c838f0862))) (q (q (w 0xc14155842f0a1a 0x1dbc27482610622 0x49c27386d3031a 0xaa435087350246) (w 0x130a217c0b100d2 0xacc24b81cd0b4a 0x16143fd85910912 0x98418282790b12)) (q (w 0x1b4c0c6876f09d2 0x1cd4091812709ce 0x1a8421786d703e2 0xaac34980b10552) (w 0x27408340b180d2 0x4ac09686590c86 0x7c405882910cda 0x614349842f0dae))))))))) (q (q (q (q (q (q (q (q (w 0x1a415582a90d42 0x2c63d6891080d3 0x12f2083c2f305c9 0x25c4288412388ee) (w 0x131425841278ea6 0x1444137813d02f6 0x23a4161871f05fa 0xa0c4ba8491092a)) (q (w 0x136c26c808d024e 0xcec24a412792c6 0xf1c170417b8922 0x61600189250982) (w 0xa0c10381410331 0x129c23e8185011a 0x81c09f82bd0682 0x616046817b0506))) (q (q (w 0x614247831b0331 0x81c3a981410a22 0x234093817b0506 0x18da093c4db09b2) (w 0x18f20c2c05100be 0x6160c2867b009e 0x72a217c2c9069d 0x17c38344898ade)) (q (w 0x13a60a7878889cf 0xf02275c4eb0d25 0xa7c336455b8152 0x15c6071866c8adb) (w 0x12422c4c0990b31 0x163c34345958952 0x8d22f0c6990d7a 0x153634c85e10a9a)))) (q (q (q (w 0x8d42be87b10969 0x19942098844896b 0x1ae425ac4b50d22 0x11641af81450a9a) (w 0x2400f82dd06b6 0xc1422d81e70642 0xb84260454d8886 0x19ca170c3270006)) (q (w 0x12d4366868701ca 0xc1422d81e70a9a 0x7c1ad835f0d72 0x2416e8459028a) (w 0xa1408a82e10642 0x18041c783b30552 0xdf441782c3125a 0x12540bd8595048a))) (q (q (w 0x12440dc81b7092e 0x86c0a187530326 0x49c287817f0a26 0xb8626d84d9011a) (w 0x203401380930b31 0x1aac122818500d6 0x1a6442d86c0864f 0x165c2a487b1096e)) (q (w 0x212a25ac2b50b22 0x76434c86c10152 0xc9c037804d096a 0x1a040af86ab048a) (w 0x229c19182a90012 0x2343a981e70ba6 0x57e24b84db09b2 0xbec0af885709bd))))) (q (q (q (q (w 0xafc23982f50602 0x12440dc81b505c2 0x165422d817b092a 0x86c0a187530326) (w 0x49c287817f0a26 0x49e26d84d9011a 0x198a0afc1d9096d 0x2014291421b909a)) (q (w 0x12ba193c29305c3 0x12fc26284af8682 0x137e16e8026896b 0x11522a6c43b08b1) (w 0x177c21b45e18876 0xe5c17144378a6a 0x177e219869485c7 0x22522c6c78d0b19))) (q (q (w 0x126434245e389c6 0xf4443180c28bcf 0x6c60d881428bf7 0x1eaa1bcc2c106f1) (w 0x11ec22a845305e2 0x7840f1814288a7 0x183623684be88f7 0x24ea307c0430215)) (q (w 0xc1c1fc461d88f2 0x18fe1bb82c28c57 0x1bfa355c18d090d 0x49a35cc2fd05e6) (w 0xd6235ec4db03fa 0x93c43646bf863a 0x10cc38986308d83 0x1a6c1ee86508d87)))) (q (q (q (w 0x1bc617d84808d8b 0x1aec36c83dd0cb1 0xf3c17a88688def 0x1c0e4cb830c8e03) (w 0x12d428883b70161 0xaf428640b18a2e 0x12d623c84b4876f 0x143615382ab0cf1)) (q (w 0x48a389c05f0d19 0x10ac2ad471586de 0x108e21189488ab7 0x1cda38fc4271065) (w 0x10ac46f4427884e 0x10ae215885a8e47 0x17e225ac13d0969 0xaf42ed45f9884a))) (q (q (w 0x1ac001806c8bb7 0x31c00280c880d7 0x31e1f2892080db 0x136a064c4250b8d) (w 0x22b227fc61509fe 0x10ec43945c78036 0x10cc22547358dfe 0x1ce618e82608e6f)) (q (w 0x1cee22a88c70901 0x1aba3a5c8c308d1 0x12c21b2c64306ca 0x1b8a3a6c49102f6) (w 0x149a3a9c6db08ba 0x1aea3aac0030642 0x108e36b86c70846 0x13f2015c3010055)))))) (q (q (q (q (q (w 0x139434d44fd8762 0x1b16362868e8eaf 0x218a3adc39309b1 0x404204475f8726) (w 0x1dbe19185d88ec3 0xf441ea82f31039 0xbec17c85168ee3 0x1dd60ed863685f7)) (q (w 0x147a3bbc6230fb9 0x18842f1c3f70bc6 0x1de631986290b9e 0x205a3bdc94d0a2d) (w 0x1a323c4c041008a 0x19aa3c7c6b1029e 0x47c213866b81c6 0x1ea623688da8f2b))) (q (q (w 0x1952335c0f10cd5 0x1a5a32ac0a90132 0x198a3d9c68b031a 0x1a3a331c0e701e2) (w 0x195632a86510136 0x1a3e0a780990cb5 0x13c0e3872d084d 0x94e12985228f7f)) (q (w 0x53c36f47c7829e 0x6343df47c98d36 0x1f3e1b984c48f7f 0x1b9a048c3930121) (w 0x1c0217ac2f505fa 0x11440428009063e 0x18043af86e709ba 0xbd416184f30772)))) (q (q (q (w 0x101c4108091102e 0x2a411c42f58726 0x714018846485fb 0x8dc1e844f38392) (w 0x1f460ec82b2846f 0x12c23eac1ef0475 0x2d40044345868a 0x1aba3eec0af0faf)) (q (w 0x17c09047df80be 0x75c02785988fc7 0x1a5c0a786da8fcb 0x81a3f6c1c90e7a) (w 0x94443647f1800e 0x200e04283d08fef 0x189e313859b11e9 0x1292402c1d904a5))) (q (q (w 0xa6c31244a58bfe 0x1896034889a8bff 0x7140e480310321 0x13942788436900f) (w 0x202e08088a2886f 0x1fe240ac04d06b5 0x18c3dc47f98732 0x206e3fd84868f73)) (q (w 0x229240ec31d12d9 0xc744324825863e 0x18418f83589053 0x20d607685249067) (w 0x17f241bc46d0a21 0xc4c24945558aaa 0xc5c24945fd894e 0x18541cd4845894e))))) (q (q (q (q (w 0x1e642f1484b89c2 0x29429245e38f1a 0x217627188d690b7 0x22aa439c1f10b0d) (w 0xba4235488f83b2 0xb0a449c44b089e 0x1eb626187ad0686 0x22560e581190475)) (q (w 0x14b441ac0e91069 0x216e04f885a9147 0xb82454c2130a3d 0x14c1c642e1831a) (w 0xbb423448ad80b2 0x69c0d584b9096e 0x11a632a867c8357 0x71a33ec3b50f59))) (q (q (w 0xa4c31247ad8e5a 0x1fac0208260917f 0x1a446848c3892a 0x6bc0da849291a3) (w 0x237e03488aa91af 0x130c26284ad11c5 0xdd61ba863e895b 0x63413c44ad895a)) (q (w 0x9e403d89268c7f 0x2b400448eb84fa 0x1e163c2872a815b 0xdde23783770989) (w 0xd5a480c1d90f0d 0x17c44494907860a 0x140a48cc5351213 0x2582224c44905ce)))) (q (q (q (w 0x80c4824503915a 0x2c605884be920b 0x7ea25fc2510cc9 0x75c3f741fb8aee) (w 0x1fbe29d858e8aef 0x3de295854501ed 0x1516090872d0395 0x7ea48ec38d12c1)) (q (w 0xb141ab41fb80f6 0x249e01c81149243 0x2582255c4ab0925 0xb243f0493b848e) (w 0x2526123852c9283 0x1ef2255c1930955 0x13123dec6290b22 0x78e1b9847903c6))) (q (q (w 0x1942389c7130ced 0x193a4a6c7d912a2 0x2761df8655013a 0x144a2cac1930b29) (w 0x245c247495184d6 0x75c028856892d7 0x192c128863880a3 0xacc15881d712df)) (q (w 0x226e128889a92e3 0x19ca040c3bb0101 0x226c3444979853e 0x79c2c3489b8cee) (w 0x25f60be81e492f7 0x217c29d81bf084d 0x3c414986331156 0x9de13b81c692ff))))))) (q (q (q (q (q (q (w 0x167a4c1c46d0a2d 0xb9c167498781d6 0x18c0ad84de9313 0x25e226fc0290166) (w 0xac24c8c2b10e56 0x7643fb493b9276 0x64c25481ba9327 0x13dc289404b8096)) (q (w 0x126435a41bb84d6 0x12fc33a49958d66 0x1a3412886b6897f 0x3cc07a838c932f) (w 0x2666026835681e7 0x266e0be81af0285 0x1cea4cec14f0e6d 0x1dd434349a182ba))) (q (q (w 0x1a9c0c686e08eeb 0x16362c684c29347 0x1ca60c184970e51 0x18aa4d2c9950a41) (w 0x17a24d3c11f0b96 0x135c44e49a9863a 0xf4a4d5c4090816 0xcfc20d49ad9286)) (q (w 0x1904078863a935f 0x26c6090811d009e 0x26b24d9c0ff0809 0xc8448d49ad85b2) (w 0x234c412876a9237 0x250c38c86f11116 0x1bc639d82d91226 0x125238cc2d907a5)))) (q (q (q (w 0xb643904825832e 0x199c072869e91a7 0x26d607d80089287 0x18b24dbc02502c1) (w 0x5f422a49b98932 0x1d440e3417d82b2 0x26ee40786cc8ea3 0xd12015c1810055)) (q (w 0x8ac04e43458372 0x10a6214842e813b 0x6aa025c1e10095 0x10b427341398272) (w 0x12e152804a8357 0x12b2152c4250c55 0xafc1bc442583c2 0x10b624c86d286f3))) (q (q (w 0x24f2217c1b70e99 0x16ac16644ad8002 0x26b40bc86f089cf 0x1a12315c9130bee) (w 0x7640e246f18e7e 0x197c14988828e7f 0xd7c49048838d4e 0x26f61dc84dc927b)) (q (w 0x184a4dfc0ff123d 0x4c432d461380c2 0x248e02289229383 0xd524e1c1310c79) (w 0x6843a149c58fb6 0x10c01d85268e87 0x22404584e08087 0x27261b98612938f))))) (q (q (q (q (w 0x20ca4e5c6010835 0x2ec048483386e6 0x17a416e843e939b 0x17a6001831d0fd2) (w 0x142b5839f1045 0x208e01f835a8ad7 0x80e101839709c1 0x133e0038109099d)) (q (w 0x72218cc3190805 0xc6419449cf83b2 0xb7c01084588633 0xc7c26749d19196) (w 0x27604e8468899f 0xc0c3d5801902b9 0x2272181c46f08ae 0x11a63008881104e))) (q (q (w 0xca23d5c14f0e89 0x1b72194c2c1071e 0x24e23d5c6990f56 0x181c37340b98172) (w 0x5fc41684da9273 0x1eec345417f8a26 0x21d2332c6970cca 0x5d425a482d88da)) (q (w 0x5d63d4846d08aa 0xbfa22ac2930fe9 0x123a25ac8690876 0xce419247a98682) (w 0x1b2e4dd86ca864b 0x1b623fac0691135 0x226e03486930fee 0xac40e6858d0b25)))) (q (q (q (w 0x1636149894d1136 0x18ca1bcc379135d 0x17c27449bb80d2 0x275614987f493a7) (w 0x1b2a4ebc12d0c85 0x25ec3bc46cb8526 0x39e073877980d2 0x1de24bdc06912fd)) (q (w 0x1df42f1497f8526 0xaf415f841a8bc7 0x147c0e686268efb 0x5fc1a184e30986) (w 0x225c1d7843d0836 0xaac092858d07a2 0xde40958293081a 0xfd20bfc41d025a))) (q (q (w 0x63431f848b1122 0x1edc2e48585060e 0x13dc43c458d80d2 0x12f40d7897c8c4f) (w 0x106c1a184930986 0x1ede3be83af104e 0x1eda05cc0b90969 0xebc20d833f025a)) (q (w 0x107413882ab0172 0x1de205cc17f0efa 0x53c244417f81e2 0xd0c4e5448980d2) (w 0x178a25ac8c90876 0x178e2c885930b0a 0x23c23dbc4a90285 0x5fc3404827848a)))))) (q (q (q (q (q (w 0x2e614980b9081a 0x1b1a0bfc33f0ba9 0x18d44d740b98172 0xd0c23f45d5912e) (w 0x11e41334891867e 0x25f614989a484cf 0x220a311c6230d95 0xdf434386e51162)) (q (w 0x148436980c90932 0x1e34078897d0526 0x148c42a897f0b36 0x188c206806904e2) (w 0x188e03480b9081a 0x178a073c29901cd 0x4ac44145e380d2 0x1e8a365c2710d0e))) (q (q (w 0xb1c079869302a6 0x1c0c36884ef0276 0xaac434837d07ea 0x128425184f101ea) (w 0x233c078868100d2 0x148428f80f10d96 0x1e64291859b0ef2 0x18bc2f288550f1a)) (q (w 0x12d436c829300d2 0x2e4206841d0efa 0xd3207ac6230906 0x4ec3648563058e) (w 0x125c25184f11192 0x148428f82b706c6 0x1e342db88cf055e 0x148c42a86330b36)))) (q (q (q (w 0xa4c3568483081a 0x188c36786cd00d2 0x144a05cc0f50172 0x166c28f84e3104e) (w 0x1a442a878d0a46 0x2e605c840d0526 0x3d6407858d0c41 0x13620a9c085047d)) (q (w 0x1a1a11fc50f08a2 0x8fc1e742af8bce 0x3c40958680856f 0xfc420e840d12fe) (w 0x1b1c05c877d076a 0xb1e21686d48257 0xa4c36a80f50da5 0x4ac44b86af0d8e))) (q (q (w 0x106c19f840d096a 0x18fa07ac0b9076a 0xdf40f383f50b16 0x147c27184d909b6) (w 0xa4c183858d0c42 0x10f435780690da6 0xd36363840d01ea 0x60c0e687c70d25)) (q (w 0x1a4249867d0556 0x23c412788ea885b 0x1d9c2cd81df03ba 0xa4c42a85231156) (w 0x131c249818300d2 0x10b436a83e90cb2 0x3d4095834d0da2 0x106c19f83430672))))) (q (q (q (q (w 0x1b5207ac0b9076a 0x73433e812b83b2 0xa4c07885e311ea 0xcfc20686c70d02) (w 0x2e407a83b50836 0x3d618388508173 0x13821a6c0690c51 0x10b61e882ff010a)) (q (w 0x128e395853902bd 0x1e1a277c94d0569 0x5fc0e684f180d2 0x1ffc27185a28a1f) (w 0xc1c42a89b90192 0x148c2cd84ee8a73 0x24022b1c06909df 0x1a429c458b80d2))) (q (q (w 0x163612786568a73 0x168e32f824f0d31 0x21522bdc57b0fa1 0x265428d45e380d2) (w 0x19140a786388a37 0xed444b83f08bcf 0x2e424e46238efa 0x18ce40185fa893b)) (q (w 0x23fc0bf808f0985 0x11c3998740811f 0x2104238808f0512 0xde409b806b0d42) (w 0x43c08983250172 0xde624e841d0222 0x13be03481cd09dd 0xb0c365c3af1379)))) (q (q (q (w 0x18ca277c4ef02fe 0x11ec0bf82c3075e 0xa9c09884ef03fe 0x1df405c83790d42) (w 0xde624e841d0baa 0x9a23dc0690add 0xa24023874105be 0x11c40e4808f028a)) (q (w 0x11ec33e8841039a 0x35c03581850d42 0xcfc311813101b6 0x2e41bc83b50836) (w 0x4440878113064a 0x269a013c49d083a 0x256448e406b80d2 0x164403e80a501de))) (q (q (w 0x3240d5806b0f1a 0x17c3fb88550c52 0x1b4c36c86810d26 0x1b4a035c0690d5e) (w 0xaa4035408f8192 0x32605c86a080d7 0x14dc2af81e70be9 0xdf4317886909c2)) (q (w 0x10f43688693011e 0x194a047c6af00d2 0x35e034868d0d82 0x1b4434989d30d01) (w 0x1034047410f80d2 0xa9c013808f8efa 0x1a32013c6c70192 0x1a435b86b51326)))))))) (q (q (q (q (q (q (q (w 0x1a84206806a8223 0x2e435082a70172 0x3e40ce828880d7 0x50c4a285fb000e) (w 0x67409e8856833b 0xaa415b851709aa 0xf441e782a708a2 0x2e420e86a11216)) (q (w 0x17cc395419d80d6 0x1b4c36a855f01ea 0x67421882a70d5e 0x3d605c80270d42) (w 0x12120cec5f90da5 0x1fec3698307058e 0x1a406f83f70b9a 0xa240c1819c856f))) (q (q (w 0xdf426b86af056e 0x9c21886a101ea 0x1074089840d0172 0x1e34271851a81eb) (w 0x57c12286050a26 0x2654120845b0946 0x15ec40741138d6a 0x44e2068112833b)) (q (w 0xb1425b85b306a1 0x17c12084c108b6 0x1a04163830703b2 0xaa403486d30daa) (w 0xa9c4e886a10226 0x17c2c441138d42 0x157c340865903b2 0x90603486930daa)))) (q (q (q (w 0xaa41f482a70d5e 0x1ac07a86a10226 0x1ae36380270172 0x1a74352840d0a71) (w 0x1ac04740f58d4e 0x2e401380f5054e 0x13a402f867e811f 0x1a415386910552)) (q (w 0x2e434f86ad03b2 0x1ac04786cd0d92 0xed44344027804e 0x224420d406b875e) (w 0x9c25a877d00d6 0x53c3478682811f 0x18bc29b8861046a 0x253434980f580d2))) (q (q (w 0xade2fa86d08227 0xc960fd829b1151 0x1a442a878d0226 0xc9601b83248227) (w 0x9441bcc0690f09 0x1bd419287ab083b 0x44c3ee83d3058a 0xfdc00480370016)) (q (w 0x21a41be839707ea 0x21543c68799098e 0x60c349862f0a6e 0x2c0fd411380d2) (w 0xfd41fb8009006e 0x84c26e837d072e 0xadc03484c709c6 0xf5c36c82510e1e))))) (q (q (q (q (w 0x10c40cb82830226 0x103434984690926 0x14dc42a87990552 0xd0c19c80690c5e) (w 0x32405c806b0836 0x23c01384b50efa 0x21b2047c0c9054e 0x35a05cc069048a)) (q (w 0x2e428983e9021e 0xaa423c814309ee 0x5fc25e84ab039a 0x106c19c8343067e) (w 0x1ad43c78804821f 0x53c34c411380d2 0x134c41742b78dba 0xfa4120432590d2))) (q (q (w 0x124c0c18113064a 0x23c08782a9091e 0x106c06483390686 0x9c3be84b500d6) (w 0x9c15380c8804f 0x1a431740278d8e 0x1a43bf87e280d7 0x32603487f6811f)) (q (w 0x1a436c89930da9 0x44e23c84bc821f 0x48208ec0690239 0x1a408f412180d2) (w 0x46e034811a823f 0xfd2120c06907f1 0x1a41e1432580d2 0xf1603483c48787)))) (q (q (q (w 0xff21e0c0690781 0x1a41a743f580d2 0xd460348350869f 0x1c1a1fbc0690eb9) (w 0x1a43ac43f980d2 0x106e034859887fb 0x210a234c0690f41 0x1a4304447b80d2)) (q (w 0x128e0348860893b 0x148a25ac0690e1d 0x1a431844d780d2 0x9fe034827e89df) (w 0xc9a28dc0690e09 0x1a4361432780d2 0x14e603488f88a47 0x18b22b7c0690d81))) (q (q (w 0x1a43ca457b80d2 0x166603487768b13 0xb822c3c0690b0d 0x1a440942e180d2) (w 0x1736034888e8b67 0x13a2129c06904a5 0x1a442f44e980d2 0x17ce03487e48bab)) (q (w 0x1d422fac06910e5 0x1a42a245f980d2 0x181603489b08a8b 0x1ef2304c0690e11) (w 0x1a43f1462380d2 0x20dc236877a80d3 0x18b62e183c28c53 0x27632a809d0ced)))))) (q (q (q (q (q (w 0x18be25488d70985 0x1daa318c7810789 0x88c27e46558622 0x47a33ec8791306) (w 0x19fe07189530de6 0x253a360c06106b5 0x17c1a746c38182 0x1bd6071811e869f)) (q (w 0x312381c7ad0241 0x167a382c003000e 0x11922cfc3a700fa 0x1d401a801502d2) (w 0x48408f81c9038e 0x119610a85530f16 0x214a383c395109d 0x1d2a0dac88d036a))) (q (q (w 0x1194159470982e6 0x472232c59b056a 0x1ce04a80cf00e6 0x120204ac55309ad) (w 0x63413f4481827e 0x1cce14f87d08e1f 0xbce17c82f31075 0x1b8a1b3c36706b9)) (q (w 0x172c1fa474b8866 0x1b4c3df86808b97 0x223443e47518c86 0x1c5638a87db0586) (w 0xf0230ec61d0a2d 0x7c411d47598f02 0x1dde23b84c48ebb 0x47a3bcc34d1199)))) (q (q (q (w 0x13a4345477b809e 0x19b23bec7ed0d46 0x22223bfc6a10b7a 0x13ba3c0c48f066e) (w 0x104c07347858f62 0x1e1e2e183c481cf 0x1e564dd853b023d 0x9242f1479980be)) (q (w 0x1e861b984c28493 0x135a379c6f30239 0x24ec1fb47a388ca 0x1eb609085490b22) (w 0x13ba3dec08b0011 0x70411c47bf8ff6 0x1f8e38884ee8f8f 0xc444bb47e58896))) (q (q (w 0x1fb6392835906b6 0x8443fbc0770a5d 0x160415882350472 0x135c0ef81dd0b36) (w 0x84429741dd8ef2 0x200e0eb84f08a5f 0x1d82402c8d91015 0x6243e04761862e)) (q (w 0x47c13e8031001e 0x1d9c4dd853b0a36 0xe4c104480b8bc6 0x18b44dd4813872a) (w 0x1f02413c2c90c5b 0x5bc00681a70432 0x34415a8073019e 0x183c203400d8242))))) (q (q (q (q (w 0x3415840738806 0x33e3df848a801b 0x34636680f10d4d 0x175a0b7c3350aa9) (w 0xbe41bd42198ed2 0xf141d2838685f3 0x129c38a437b8786 0x9ec146852c8807)) (q (w 0x2522146c11910b6 0xa3428d84a3106a 0xa3626b853d0f06 0x230a245c1a902dd) (w 0x20c3c94555863a 0x183e18e86ec8107 0x1c5612780990835 0xd42056c0b30159))) (q (q (w 0x13c1fe479380be 0x2a4318842a8f7f 0x1e9e3d386d09083 0x1a04421c1ab0d5d) (w 0x20460ec881090ab 0x12ea42bc33712d1 0x23a406244bb8f0a 0xec41cf478591ca)) (q (w 0x217e4bc82b2873f 0x1a1a430c1d90d69 0x1e743c9486d8b16 0x17c341479d80d2) (w 0xd961b286d490e7 0x1efa43ec51b0d01 0x1b1a441c6430dd2 0x9ba3a8c6a10ea2)))) (q (q (q (w 0x13d431a883707d6 0x9be09e8141084a 0xfe2176c2ed0e11 0x83c0b6813b115a) (w 0x221f5c1cf0136 0xc02140898112 0xd7419b835a8087 0x1ba41fe86808e13)) (q (w 0x86424e46e98daa 0x5844db887a8433 0x22361be884090f7 0xa603780290265) (w 0x18a2099c7630631 0x1bec08f43198282 0x1d7a314c04f03ae 0x9bc25746fb87d2))) (q (q (w 0x19da137c60d10a6 0x1c944c244af84a2 0xc469899e8ec7 0x182c2fb801f05b2) (w 0x1bb44a38358911f 0x134e26983ce9123 0x195a14bc2970779 0xfc12a409b8136)) (q (w 0x170c211403f8076 0x54c26e43bd9376 0x8fe27a823e82a7 0x12f2211c4b11111) (w 0x129c3c084c31336 0x1fc40cc465782f6 0x16244a1811e8f03 0xe5c10284e08b13))))))) (q (q (q (q (q (q (w 0x225e10781fa8fe3 0x1a22454c23b0472 0x94437248ab895e 0x20342fc48c38d32) (w 0x94447845f9830a 0x1f7e3ef86809193 0x2336343805f0d69 0x233e149829f0ccd)) (q (w 0x102a469c0610269 0x21621cec409073a 0x6c424a48598526 0xc7c4df48d7891e) (w 0xed4375894a91f3 0xf7e1d283de876b 0x235a462c3231189 0x1af247fc43b02ee))) (q (q (w 0x260420344f789ee 0xe4c431832307a2 0x13dc46b46bd8e36 0x25640d4852c90c7) (w 0xacc158816d0a42 0x1f6c411881e8353 0x10dc243482385a2 0x11b41da88ec886f)) (q (w 0x3943318666876b 0x1752331c66b0d3e 0x1f444614667831a 0x205c013466b8562) (w 0xb8e00282e2804f 0x122234fc4c711dd 0x1f52476c18b00ae 0x5a422547d58146)))) (q (q (q (w 0xd04429416982e6 0xb04201460d8c1a 0xb0c3ed87768807 0x137411e85128eef) (w 0x95427a838f122a 0x8f618e836f0fb6 0x23be1c583e307a1 0xe2c30a8963046d)) (q (w 0x24063ec82b0846f 0x1d1a32bc8c10cad 0xb841298591045a 0x1d1e149818d069a) (w 0xb0a2efc5df0d2d 0x11aa179c91505e6 0x159c0c8446b8be2 0x1e5606f87949217))) (q (q (w 0x12522e3c3930b8d 0xb0a247c48f0e52 0x1bba24ac9650d72 0x13c23246b988b6) (w 0xa7c33746ef83ae 0x192402786868e53 0x24ee4068778923b 0x37409880810a25)) (q (w 0x20dc40687509287 0xaac2e9843d09be 0xc4416082a704d2 0x237c35044df8626) (w 0x18c09880288ba7 0x12f42e981cd101a 0xcec19e84df0a16 0xa615382ab10ca))))) (q (q (q (q (w 0x203419ec2a70ba5 0xb04014836d0fb6 0x137e40685d28053 0x60406e80810262) (w 0x7342e9408188fa 0x20604085d38986 0x18ec377c6ef09ad 0xcec19b80808ea3)) (q (w 0x12ec3534081857a 0xdb43ed880d11be 0x21dc040886506be 0x145c289845b09aa) (w 0x9a405982430052 0x174a014c2c1054e 0x11f41b588650676 0xa9c15e844110ee))) (q (q (w 0xc4c42b88648103 0x87c0cc85110102 0xa4105813f0282 0x2cc1218003000a) (w 0x137a014c2a704d2 0xb0c18084771286 0x144c10f820b09ea 0x1401488e90a2e)) (q (w 0xa9c13480b30486 0x144c1dd82c28053 0x1c2447480dd05f6 0x7413480b310f6) (w 0x64012815702b6 0x173436a40198052 0xa9c350401d8d42 0x257c451883e804b)))) (q (q (q (w 0x197c34381d3039e 0x135c2cd858b09e2 0x2c01282ab0526 0x26ec29d80190d76) (w 0x96236893e8033 0x166c12288f10d41 0x24ea014c2a709ae 0x76419e4081848a)) (q (w 0x9601280b38daa 0x1f4a06ec5db126d 0x25ec36441578036 0x20d42c3420b8d06) (w 0x1a0410b81e70a5a 0x125c43d851d0486 0x73c26284c308f2 0x189431081cd03a6))) (q (q (w 0x1a84149834d09e2 0xa9c155802902ae 0x200a012c0250016 0x169446f40298526) (w 0x9601282a70d42 0x85e03180c112ad 0x1b0c16d80250f5d 0x1bbc340421f842e)) (q (w 0x85c321821f00ce 0x124a00cc0250032 0x55a012c3211246 0x10bc248406786e6) (w 0xbc426988b4842f 0xb0c45b861f0586 0x1834472863510f2 0x844ab421f88da)))))) (q (q (q (q (q (w 0x9a62fb860b1252 0x144a180c3e91161 0xe2c27a83d102a6 0xc4c317819882a7) (w 0x18720ccc36b0bfa 0xe2c434433788f2 0xf3a19ec2bf07c2 0xdb647282c3047e)) (q (w 0xeee1e784510859 0x1374228808507a9 0x11443f8442d89b2 0x10b428583cf0776) (w 0x10b62aa89a88777 0x96e0e9825b0ef1 0x3ac28d807907e9 0x1bd2217c9bb0b9e))) (q (q (w 0x9ac11444518ed2 0x11f6169898c8453 0x146c31282750945 0xf761ee862c89a7) (w 0x208a26ac29d09e1 0x1ccc32644d9857e 0x10ec460897289bf 0x15362a686d68ba7)) (q (w 0x176e47281530585 0x106420b88e51271 0xffe1ff86d68bfb 0x241a30ec4950d79) (w 0x138436b462d858a 0xdf421884c909c3 0xb8e17186d68c9b 0x13c2399c0a907f1)))) (q (q (q (w 0x50a3b4c6a70e5e 0x1a720dac1b50c4e 0x1212313c6ad12f6 0x1d4c370469d8a32) (w 0x1044250857a8ea7 0x22ec27c88488943 0xc7c46c89b289f3 0x1e5e3cb86d68af7)) (q (w 0x145a3d7c43b09ed 0xe4c36b47d391f6 0x7f60fe86d68727 0x1b5a0ffc1ff0dad) (w 0x136c36b42018402 0x137626e86d689b7 0x1b5a21dc43b0dad 0x131c22047418e82))) (q (q (w 0x82626382088883 0x1b5a1c5c38b0dad 0xe4436b438f871e 0xe8626383a08723) (w 0x1b5a1ccc3990dad 0x13d436b4397872e 0x81610286d689eb 0x2002401c8170dad)) (q (w 0x131c21f4801898e 0x205e41c86d6887f 0x1b5a411c8810dad 0x131c45948399176) (w 0x18d631a86d6907f 0x1b5a424c8b90dad 0x180436b46ff8dfe 0x185630a86d68c03))))) (q (q (q (q (w 0x1b5a42bc92d0dad 0x243c36b487b916e 0x228e45e86d69103 0x1b5a373c6e70dad) (w 0x24bc36b426584ca 0x22ce4b186d69163 0x1b5a063c4c7018d 0x100436b48b591e6)) (q (w 0x49e09386d68803 0x1b5a44fc89f0dad 0x13fc36b48b792ea 0x1cd639a86d689ff) (w 0x1b5a3afc75f0dad 0xbfc36b475b8eb6 0x1e263c486d685ff 0x1b5a17ac2f50dad))) (q (q (w 0x21c436b40918122 0x212e42586d690e3 0x1b5a45cc9550dad 0x131c31547f98ff2) (w 0x22ee4d586d68c57 0x1b5a101c2030dad 0x131c2b548bd920a 0x17a626385e88ad7)) (q (w 0x133a479c9cd0dad 0x271c36b44cf898e 0xca619486d6920b 0x1b5a38dc71b0dad) (w 0x39c36b49079272 0x19f6263867c81cf 0x13f218cc4c70631 0x178436b44fd898e)))) (q (q (q (w 0x9be13786d68bc3 0xe7a37dc6fb0dad 0x8fc36b439f898e 0x243e49586d6847f) (w 0x1b5a1cec4c70739 0x9c36b46bd8d7a 0x23fe47f86d6804f 0x1b5a27bc4f70dad)) (q (w 0x8f436b48c5918a 0x1fc63f886d6847b 0xed2431c8630dad 0x125436b43b5898e) (w 0xdb61b686d6892b 0x1b5a0a9c1530dad 0x107c36b4237846e 0x23be47786d6883f))) (q (q (w 0x1b5a10fc21f0dad 0x131c1de433d867a 0xeee1dd86d6877b 0x1b5a263c5c70dad) (w 0x174c36b45c78d96 0x176e2ed86d68ba7 0x1b5a2fec5fd0dad 0x6d436b461d8c3a)) (q (w 0x6ee0dd86d6836b 0x1b5a27cc4f90dad 0x1cbc35346cb8f5e 0x1cbe12786248daf) (w 0x206a3d7c041124d 0x46a40dc4ef0866 0x117439b411b8afe 0x12e417684b688bb)))))))))) (q (q (q (q (q (w 0x1a8c4ce868a85db 0x7c438744b78d4a 0x248e0f384dc8aff 0x19da493c04d07f1) (w 0x2162494c6390dde 0xac2495c1cd092e 0x13c274492d84a2 0x24e60e98918925f)) (q (w 0x2423acc7590241 0x10041ff8905010a 0x10062718922810b 0x26ea05cc1cd0171) (w 0x163411c47878f0e 0x126440d458d8d22 0x248e0d28190920b 0x27120edc1db125d))) (q (q (w 0x1b0218ac4d9062a 0x1c941ab44d98e4a 0x249c1ae492f80c2 0x1a0404983f8924f) (w 0x13c1fc493f809a 0x24fe49f835c9287 0x18ec30280f10b95 0x2418f82a70c82)) (q (w 0x3c61be8943060a 0x24fa2e5c25f0c49 0x1a041e486c301e2 0x2ca078c093010e) (w 0x3c4030835b06e6 0x3c6331851a8167 0x2240ac81507f1 0x21c1e486c30166)))) (q (q (q (w 0x170437b83c08167 0x31400c86bb00d6 0x2cc043837d0126 0xe3c16140ad815a) (w 0x55c3848441108e 0x31600d84590fd2 0x3c409880950c09 0x2b43828093054e)) (q (w 0x24fa059c6810166 0x2b605680b3063e 0x1aec162837d0f0d 0x2b605683cd0126) (w 0x18e4322899d0c8d 0x23a446e806c8167 0x6c384880100da 0x2b404380cb0046))) (q (q (w 0x4842d9891c81e3 0x76c3704095812a 0x25434b86470db6 0xbea04ac80d0d02) (w 0xe3c161806d01aa 0x8c0ab870901e2 0x2b404380cb0036 0x1f6c049809480db)) (q (w 0x1fa40ab835f071e 0x21c065801b0046 0x16444b84095815a 0x1a7429c40f1869a) (w 0x178c3ff86d10866 0xc141be809501e2 0x32c00d802306ba 0x1b4c03680ad010e))))) (q (q (w 0x32c00d80230fd2 0x2142036c0ad010e 0x1b5436986d10866 0x1c941c785e30ffe) (w 0x55c3f4806d06e6 0x6c011835d060a 0x31405680870196 0x21c06580230042)) (w 0x6d815a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,6491079259499060025380001061978122),(12,136903090692231),(14,1966266),(15,127008760782983),(18,1062978718636040331),(19,8154429267762761384050),(20,483345),(21,128103306305670),(31,986403230782185611),(33,1035945575932190859),(37,8892389092256384262289),(40,43434736173073),(51,1085481319784390791),(52,157235464626198),(53,420),(54,8080637790617410453655),(57,66499000698567076326113426),(64,16107643024),(65,120960977133715),(66,8338914727845095194738),(68,98416693690502),(71,2914837795464362057750),(72,986406526230118514),(77,8043465012764586795031),(78,963870386419859479),(86,950373333110866071),(88,9187564043773251289260),(89,886435798775101740845624000528),(92,1515697),(94,164380478373928),(99,9187460451637516640371),(100,8120623152),(103,58830449360938),(104,8855419042361449373723),(105,1693419988063158328),(107,927841588997636144),(110,5050916749138848424991060429242575),(115,62678270173213),(121,1824007880823758854),(122,8486213926214160539698),(123,27202970889757340920266758),(129,1040450275608436886),(131,1035947225669755014),(135,16644964407),(136,1117024662809133134),(137,1121528814205796521),(141,16624574865262352122691598),(142,157232243359766),(143,157232243359758),(144,157232243326990),(145,1121528814205796553),(147,9187577556224219463794),(149,1966129),(153,1053963273782313099),(156,111234457600773039487164461),(157,222104838832168),(164,3800263490556664102922),(165,13208413748962376736809),(169,9187451444438664429682),(175,202317723697256),(180,1612345298024603689),(181,891425031574052344718489616454),(183,33853944816850376856010792),(186,9187564044875917443254),(187,1121523315976634537),(189,129207784546474),(190,1040455771018895529),(191,132505983885488),(194,113260302041103),(204,8892389103253648261258),(206,62129588371516),(212,1747605584104620092),(213,5301854230),(216,130304208887976),(218,75264524642104469267742834),(221,1121515066619011186),(237,508963386432938001),(238,4206366587453266386982),(241,1121528812259319953),(253,34456525915544701768908806),(254,100617462112370),(255,102816485367922),(256,99517816004722),(257,1017931725567844466),(258,102816350888050),(260,819754100241612915),(261,1035947771666677819),(267,1080993118353334442),(268,265739867886166038),(269,1441238752646594590),(270,119857236664347),(271,9187564043225575850098),(272,508936997012971542),(274,136355885252797),(276,75264635128894884081246356),(283,8338896712343852466290),(286,75264524660120517112094834),(287,75264155639667351533183090),(288,1558296054712582170),(292,63779392602162),(297,3221569574),(298,986403230916870298),(301,335897),(304,986402131404865678),(305,36269877760486248263516184),(306,1121515066753458290),(307,1121528812863414441),(308,8523413693780991590568),(311,616566985978867816384903127154),(315,11142108172536653242382),(319,32438948806682),(326,146093548989188213104221175814),(331,1711431637256331309),(336,11437499272096421175334),(338,12765628834750780792858),(343,1080992564033462302),(347,1080990366620844071),(349,36272091640008665385730100),(355,16108044397),(362,1085481323139809415),(368,58827899101234),(369,8486470661086043594866),(374,7464223873909382567510261274902572),(377,1058466323519627468),(378,1049459124130234482),(380,1080983221607956624),(382,11437373169657520111647),(383,8338874179505261527154),(384,1121514518809403545),(385,72846304000435343800713398),(394,8892299034010014236811),(396,9187564043223495450739),(402,1558296054712647754),(403,3959832618),(404,8634067138824910782578),(406,8634058129426230091926),(408,1630361895557636173),(411,1121528812863619241),(414,9187514494833447780466),(418,16108069005),(421,21475319825),(422,413),(423,1504246261309030431),(424,1504245711217672206),(434,131955220938833),(435,8634058125027579117706),(436,1040449725315334286),(438,75264155635162102235725938),(442,132505379938449),(443,1085494517279621265),(444,925752),(445,846853145309220564801958363154),(453,118211795902578),(454,222652312666118),(455,120410819158130),(456,117112149532786),(457,120410953375858),(459,118211661160562),(460,120410684416114),(462,8080637785666051260531),(463,1103501769634365555),(464,981902380672106611),(474,9187564043225978699891),(475,1085496166949920910),(477,616564568016476080483823935602),(478,981902374229180438),(480,1540279456911474710),(481,1540279456911376406),(482,1540278906820018198),(492,1824024375511933004),(494,544983388365463574),(495,12691900403601294032920),(499,119311441690777),(501,26296239735153108550098962),(506,1558295504352788506),(507,270242368001851406),(508,2080555022),(509,7969961830324536705174),(510,216193674915266574),(511,1017933926738837618),(512,115456573587507),(513,9187564045424532250829),(525,252227969492369422),(526,8121098295),(527,986407080079573106),(529,72544220164525770350887084),(530,1121528812594897041),(531,1288079525166702606),(532,12322888959833724805134),(533,1288077325875011598),(534,1058470171944542394),(535,50032745373715),(539,7342531893376476957884493351698472),(540,4206335084793312657414),(541,129208120270962),(543,15436898419),(544,15705333875),(548,931039112868096016611281748041),(552,1418666320295337998),(553,1085494518957547689),(554,517946396499173398),(558,108203325485551235583762470),(562,238047488892942),(564,393245),(565,15053083657681976754216),(573,66528171720760),(574,1085494517682487497),(575,9150670557827942711496),(576,1117024664621220021),(580,56628540162062),(581,33853944816850376856051752),(583,71032730740470033236230158),(586,1058472920589369458),(590,1288061931101593622),(592,63779258458189),(593,30790016974870),(594,14905473674646081077292),(597,1058458625931436205),(598,17531416866987303042629638),(599,819742001720664094),(602,66528238829624),(603,886435798775119776134854410298),(605,62129386946608),(607,1116992773615460380),(608,1040455772025569414),(611,986406525491798130),(615,8080637788417044865139),(617,265743168031678486),(618,393261),(619,432),(620,954876933744763019),(621,134155586650226),(622,134154512908402),(623,1441237652866998296),(624,124258908258418),(627,15052930516600733884422),(628,56628540211214),(629,15436529703),(630,1666395090622799925),(631,424),(632,491568),(633,747734221765796387574675292166),(634,136905641074802),(635,1121525514999603314),(636,9150643533480057020530),(638,134704335847539),(639,1117016964482875506),(641,234214120738668559),(646,12281397278),(647,132505983885372),(653,2080587798),(657,517972787932479526),(658,213856219643910),(659,8486466158039661658246),(660,216055242899462),(661,218254266155014),(662,213308745809960),(663,34456636623030742931537938),(664,224851335921670),(665,216057524879400),(666,224853617901608),(667,3449143),(668,63779392733266),(669,3514655),(670,3547451),(671,83022926962826),(673,3547417),(674,189172077151043598),(675,3416349),(676,3383583),(678,1058472919313989746),(680,1121530462063755417),(681,3547423),(682,1058470171944542347),(683,3187043),(684,3186987),(685,12617969311018801094687),(686,3318087),(687,119311441510457),(689,136351656902704),(692,32988570402830),(693,8043748803866770071667),(694,1278013),(695,3691380761),(696,85765866643483),(697,3186995),(699,175929981067281),(700,118211594494102),(701,8080619774019407945867),(703,517972784979566618),(704,3547447),(705,132505178595344),(706,3383611),(707,32989308665882),(708,10552519497145680912398),(709,925756),(710,93699794620288599509483542),(711,1288077325875011610),(714,1085496717980688557),(716,66528171753532),(717,3547457),(718,3318099),(719,28110587807869520008265734),(720,3431499767861029175324),(721,1080963976328511545),(722,14027448369),(724,3318105),(727,3318109),(730,3481935),(731,3514703),(733,3187027),(734,175925820325917),(735,186368428949510),(737,3514711),(739,121510330515570),(740,3383643),(741,8120664089),(742,925755),(743,3514715),(744,1121523864993988761),(745,596758131850837821648973447282),(746,32989308600346),(747,1414162721943052317),(748,986403780672577675),(749,9187446934790850691186),(751,8634112154473641828406),(752,1058473471284396146),(753,416),(754,3449191),(755,1035927979517337616),(756,71032472508611135775236211),(761,30788406132753),(762,517946946456313882),(763,1040455773166624934),(764,72543149947084027598200858),(765,65289927304997658451706002),(766,75264155662188648540119154),(767,27448025128),(768,124259646742642),(771,1040449725651321031),(772,66527433523256),(773,8523413693780991590534),(774,1121528813870227632),(775,1058466322848489614),(776,3449203),(777,1058460275534078091),(778,124259109585010),(780,102260688543771),(781,1040449725315760270),(782,71032915289033846801662066),(783,1085496168627699916),(785,458769),(786,491576),(787,981897980947316767),(788,32987429421073),(789,74962256293718162583183475),(790,936862531476611143),(791,1085496716772851885),(792,1292580927314640918),(793,65289927304997659861041304),(794,9187564043225643262066),(799,1414189110893436978),(806,97863179329587),(810,8523382168583667310797),(811,8892389113699075989684),(817,8043618172539943247899),(818,94909310753744483003056154),(819,58827899101210),(821,1441288236308021308),(830,9187564043225643245683),(831,265738768374538254),(839,8486186851288941322263),(847,1121528812863561843),(853,1630362445917470779),(860,1612416773058781282),(862,8670960626972531286130),(863,1058466322915647630),(864,936862535235281035),(866,9150548930945954291766),(869,1121525515335147634),(875,1080966175620202557),(883,986407080079966322),(884,8855148803289096830990),(885,14832836817),(886,113813011112078),(887,253969),(888,91282533294887394091450382),(889,176473696845846),(890,1288061931101593614),(891,136353804386393),(892,1035947773277192231),(893,9187464955233519591538),(894,1058459725644046478),(895,1058473471284658290),(896,8597218685024632193230),(897,216195873938522126),(899,8523382168583599734931),(900,113813212414094),(901,3088695),(902,3099395317540793450536),(903,58827831918618),(904,3481959),(905,927841589400092687),(906,247724369865023502),(907,1058466873409683663),(908,1040450275608486038),(909,990912328974811250),(910,972895730972352647),(911,1558295504352436253),(912,977397681265098894),(913,12618090908207934595091),(914,116562259992721),(915,1360143716006101034),(916,126454307012669),(917,21475762232),(918,2482463),(919,4026982425),(920,114363101986887),(921,47832447049742),(922,71032952232058840738758770),(923,13208386729564038815782),(924,1058466322848104590),(925,9150666051479267508390),(926,1360145915297792014),(927,166033839439910),(928,842271545871089778),(929,282266651374322594358569009170),(930,1396182408629731366),(931,58827831959600),(932,118211527385238),(933,9150638968851158327395),(934,1080993118353195178),(935,8892366588004559020166),(936,102264245534751),(937,9150666053128802877545),(938,8671005660219421343883),(939,1116992770998689846),(940,3247018815222519611406),(941,1099002568590942322),(942,11437499272096353927190),(943,986407080079450226),(944,8670960626971792859293),(945,968390482009923719),(946,707150362641645626),(947,3416379),(948,1080966175620202544),(949,1040449725382910154),(950,3481903),(951,1058466323049701515),(952,995413729243398294),(953,1396217593001721878),(954,1080950781651591198),(955,9187564032779678744752),(956,458800),(957,157232243359761),(958,91282533493061179851276302),(959,175934343970872),(960,6863008549520195027115),(961,17833685210871661313736710),(962,75263639076759851607670918),(963,47834259308566),(964,986406527370879090),(965,3547439),(966,3416445),(967,1035941176207327271),(968,16644489273),(969,1504245711217672223),(970,10402127886),(971,1062978720179241074),(972,5301854234),(973,968388282987126926),(974,355825057190371350),(975,8486484121853924925523),(976,1085497266461343889),(977,3221479438),(978,8633787858466026315806),(979,128658296430691),(980,1058470171273437386),(981,93700606493217119598936114),(982,14905239457773610254350),(983,8117414163180929843339),(984,3481969),(985,1053944579600334891),(986,131957301846188),(987,1085497818096238760),(988,1040445877024596103),(989,1414189110826082330),(990,116008879734918),(991,216193674915266577),(992,1918659564040838266886),(993,3947837442596651810822),(994,1116979576859156510),(995,11437233557518913028111),(996,1117019163639873575),(997,1360145915297710094),(998,1117021357562339383),(999,1085495067438088337),(1000,21475762236),(1001,108208048306936699987476518),(1002,11437373171306787553299),(1003,968358042658816138),(1004,136349642858551),(1005,132505379938511),(1006,118207768879242),(1007,13825720335),(1008,1612345298024710199),(1009,359),(1010,57181517660198),(1011,129207784136843),(1012,1058466322848465038),(1013,129207784038539),(1014,8523382166934332252302),(1015,1932092072588992538),(1016,1017931725836279922),(1017,986406529451647123),(1018,1116992773749702686),(1019,34456525915544702910005271),(1020,990912327095312498),(1021,3481963),(1022,1035911480870232088),(1023,3416427),(1025,986406529451376754),(1026,8670956116774760177821),(1027,91284894117785883143143462),(1028,1058466323049865370),(1029,264937304471315608136696676370),(1030,16107307057),(1031,1711429987989159996),(1032,202317723689040),(1033,8080642294215360282803),(1034,936862535234347030),(1035,1017933926604423282),(1036,114363102093451),(1037,517973337956999210),(1038,1058466873409659027),(1039,1085485721589465289),(1040,120410617782426),(1041,1117016966630621298),(1042,1058470170803527819),(1043,463919145969901590),(1044,1058466322915647623),(1045,136903694032953),(1046,75264524642109967430238414),(1047,9187577558973267247304),(1048,233649442471950),(1049,1085487920612253835),(1050,1751932692720738310),(1051,1121530463808970936),(1052,9150643533480191475826),(1053,1058466322915647686),(1054,819734300642762767),(1055,8043753311868605218931),(1056,3210102802481504575502),(1057,13824679958),(1058,1085496717511073962),(1059,127007620407462),(1060,8892389116448459006066),(1061,8338910223695174844530),(1062,21475295261),(1063,1040449725517127830),(1064,1630365194696540234),(1065,1121528813870252208),(1066,13825720342),(1067,1121520566459342962),(1068,59379802398768),(1069,1751930493697449994),(1070,1666466566462398514),(1071,1441283832623792176),(1072,131955220398129),(1073,9187537018878160076914),(1074,114363102478471),(1075,968389382498762887),(1076,8486475169637500305608),(1077,8486466158589753508040),(1078,131951999025182),(1079,1121523315976364201),(1080,1121520564311597170),(1081,1035914782559559695),(1082,8560329705974532849870),(1083,1040455772629557383),(1084,1121530463808970968),(1085,9187537021627811831922),(1086,10603413526),(1087,208923651702844),(1088,9187564045425673175154),(1089,648580471298711574),(1090,1121530461929537689),(1091,11437373169657520209951),(1092,8707921672962785788108),(1093,1040450275608510671),(1094,7784917850759610228750),(1095,8523413693781327339702),(1096,1067469673812541582),(1097,891425031574052344718489354278),(1098,767614100285683726121861111835),(1099,34456525938062699905761286),(1100,1040449725516931207),(1101,16644489264),(1102,1080993118353596618),(1103,8855495628300301713522),(1104,1080993118353457354),(1105,1062978720179503218),(1106,116009685147786),(1107,8855495625552529318092),(1108,6287829244992428595538186706436102),(1109,1116992773749678110),(1110,222653185146895),(1111,931039717331005828323848421448),(1112,986399381619105906),(1113,124259378307186),(1114,990912325082046578),(1115,1121520564580032626),(1116,1058472919582457970),(1117,72544220132991775053922418),(1118,1017933924591100018),(1119,483384),(1120,1085496717980950733),(1121,1117024661197946937),(1122,8670956121169920614514),(1123,127008761258150),(1124,175929981100087),(1125,1040450275608019079),(1126,1080977170870697999),(1127,12483526717),(1128,1450043),(1129,932331994754441355),(1130,1085496168560664777),(1131,1058470170803470504),(1132,121510733349021),(1133,1044962122311057576),(1135,483376),(1136,1085496717980852429),(1137,1121528814004502732),(1138,136903762043084),(1139,1121523315976560841),(1140,136903761952921),(1141,6368958884011645846577117779017768),(1142,463914196288331787),(1143,968391028141899890),(1144,21475319864),(1145,8080642278820318175346),(1146,21475319856),(1147,968374535803076759),(1148,986402131270672523),(1149,1612416766616059942),(1150,108208048433055081739894822),(1151,75264303281175584350568562),(1152,1441288230401441847),(1153,129758144053347),(1154,517976086736068650),(1155,69823546729544850863652978),(1156,1010267275345448851108805279782),(1157,14905446625006609326090),(1158,21475827765),(1159,1121520566325100658),(1160,1085497818096500936),(1161,1044962122311327951),(1162,1058466323519676623),(1163,1058462474557808840),(1164,7261399777570449922909246547361830),(1165,1058459725174284427),(1166,1080950781652107279),(1167,986399382491603098),(1168,936862535503691847),(1169,10994750418568285085706),(1170,1058470171206344843),(1171,932356186827907094),(1172,100066162507830),(1173,130304006914107),(1174,175929981108279),(1175,7822351843439678726283),(1176,1085496168627699915),(1177,9187564043225576104141),(1178,1058460275534569670),(1179,9187564044874642219212),(1180,7261399777570449922909246882938918),(1181,16107307064),(1182,932356183070220359),(1183,932356186828947607),(1184,13208332681419566997559),(1185,2080555025),(1186,1121523315305160857),(1190,136351656902713),(1192,1121530462130839705),(1195,968387729405624455),(1197,26038665265),(1198,1824007878944710662),(1200,27112407089),(1203,981904030141407378),(1205,8707921672962383143112),(1206,120960977551507),(1207,1116992772810154000),(1208,1441288232415395900),(1211,1040448076048335047),(1213,6107389983),(1217,1121528813870317752),(1218,968388282986668167),(1219,225330477396380492665574211590),(1220,12027736552154121953286),(1221,8080651300866537078923),(1223,1121523865061097589),(1224,175937967849528),(1226,1080992567254687822),(1227,1117005969499996217),(1228,936862535504150543),(1230,13208386729564038815799),(1232,74962256293718160368271494),(1233,1080992565912535083),(1238,74962256293718162583183510),(1242,986374640459923590),(1245,428),(1248,1035914235689615384),(1249,927827845169397776),(1250,1085484072322023622),(1252,1085496716705276043),(1255,166033839407118),(1258,1116992773749694494),(1259,10671595536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2561fc804f0c85 0x261a062c6810126 0xfd41ed841101de 0x170c2e783c1064a) (w 0x24c36386d91376 0x1534340882f0d76 0xdf41ae83050656 0x8c010800b0006)) (q (w 0xb0415f83a10036 0x19c1cd83b10746 0x32c03680c512ce 0x22011c0ad010e) (w 0x21c39287630d82 0x19e011838b079a 0x1b60e484b9056d 0x1e2c03683f90ee9))) (q (q (w 0x125c1a684d70c06 0xf41aa835f0926 0xe2c0048321062a 0x10ec260406d809a) (w 0x21c049806c818b 0xf3405a80c500ce 0x22036c0ad0046 0x2d4036835d0642)) (q (w 0x1b601183cd010e 0x1a0436a84eb1105 0x842a680670126 0x1c741c583cd0fb6) (w 0x21c056806d0186 0x249a033c0230792 0x2d434080090642 0xf340438093026e)))) (q (q (q (w 0x21c3eb406d8046 0x45433140c58046 0x82428d80df0512 0x1d3410b83450282) (w 0x1632065c43f0922 0x3be26b85810df2 0x7540e881eb0275 0x13ac393895d112a)) (q (w 0x160407786930daa 0x24c26b851b0f16 0x32c0c186d10016 0x20fc1d783b30126) (w 0x1b44c283730792 0x3140618681079a 0x8c0338087015a 0x1b542d284ba8017))) (q (q (w 0x2c22b845b06be 0x1b44c28373114a 0x21c05680c50186 0x1b448d8023079a) (w 0x1ba2005c023079a 0xfc21f8847028a 0x20ec3f4804d0aaa 0x6c4e287250012)) (q (w 0xe243f4831d1076 0x21c049800b0726 0x14fa005c023079a 0xf341ae8067810e) (w 0x263c325406d8046 0x10cc22e845b0a72 0x17940ed86470166 0x482062c14f00d6))))) (q (q (q (q (w 0x1dcc06240cb923a 0x3be26b8581029e 0xfe2078c9430c89 0x32c07880ef107a) (w 0x26ec29d86810197 0x1b4001892f0c16 0x2b41be8093138a 0x11041c483cd0792)) (q (w 0x1b600580230726 0xf241be80930195 0x22942fb89bb0a76 0x2c220806d063e) (w 0x32e0118393015a 0x24c06587db1029 0x32e0118389079a 0x32c392806706b5))) (q (q (w 0x1b418f8389079a 0xabc24240678046 0x6c3d287ff05aa 0x1a1400486830bc6) (w 0xb0c45285f700ce 0x1b41828311063e 0x21c1c983890882 0x134a00dc00b0046)) (q (w 0x182c0b1406784a2 0x2c22080ad0042 0xcac49f406d8046 0xf241e6883f0582) (w 0x32e005801b0046 0x25ba077c21d0a35 0x35411c845b0a2a 0x4c441e85e70166)))) (q (q (q (w 0x17941fc804f01de 0x30c26b806b0b02 0x1b42fb80cb0006 0x21c049839f0882) (w 0x8c00d83c9015a 0x252036c6810016 0x30c34080930262 0x21e04380ad0006)) (q (w 0xe2c04384d90269 0x1b601183cd00da 0x24c1fc804d06cd 0x1a04005801b079a) (w 0xde2005c02300da 0x2a00dc6871156 0x53c110400b824a 0xf2c1f187208047))) (q (q (w 0x21e23c85d080db 0xe1a04ac8e10cad 0x1e1c1d2807d0b7e 0xbc02d82c9104e) (w 0x221a02dc3f90a36 0xf1c083407d8f22 0x32e11887788167 0x356445800b0e31)) (q (w 0x3c649980ef91ca 0x1252083c0a90f0d 0x271208ac43b11c2 0xee430e4125922a) (w 0x2124460875b0586 0xb6409241358876 0x10b2092c31d01aa 0x22cc44741378876)))))) (q (q (q (q (q (w 0x50a0abc43b01aa 0x58e317826704ca 0x74644081150ba5 0x76e06a86eb0ed5) (w 0x10ec09f81fd11b5 0x235c0ac8206842f 0x56621d85e1042e 0xb0a10bc3750985)) (q (w 0x1ea4414421d89f6 0xb0a110c8a7063a 0xe241614265862e 0x10244b6810a84cf) (w 0xb56439878e8217 0x261217dc8e50a2d 0x99c3b8432586e6 0xbf4017889684cf))) (q (q (w 0x16042c7842b0476 0x13d41f743458aa6 0xe1e05d870686cf 0x40e16184950205) (w 0x116c3c886090db1 0x142c093439b8dfe 0x1bfc2a6815b0736 0x10ec46582df07ae)) (q (w 0xe5c11b88388737 0x56211bc43b000e 0x26821cfc2070902 0xcec1cf84ff027e) (w 0xbfc1c58103057a 0xe7e1cd82370876 0x1254081838b07a1 0xcec412839e8207)))) (q (q (q (w 0x40c21d84a70012 0x3421cfc39b046e 0x20342fc8185091e 0x5f40c0806f06ca) (w 0x1fac27f814302b2 0x1622068c6810876 0x1abc02f81cb0e5a 0x51411282270f5e)) (q (w 0x4fc0fe873b09b6 0xe7c155868101a2 0x249401c8027094e 0x6540cb88a30682) (w 0x8dc0048041008a 0x5ec0c182c10736 0x50a013c43b0206 0xe621d886f10e2))) (q (q (w 0xbfc1e384f711fd 0x6540cb80390982 0x5ec1cd80070636 0xe6013843b0206) (w 0x8040ae813d0f01 0x80c1dd84e10bc2 0xe400483970fe2 0x40c0bd839b004e)) (q (w 0x2241ff40278876 0x5ec01387890122 0x9e21d839b0206 0xe61a685910cd5) (w 0x11626b805f08c9 0x1492044c79106f1 0x216a02bc05d00ae 0x1a1a02ec799006a))))) (q (q (q (q (w 0x9cc353805d0552 0x8444ad80570396 0x8e411a80c900ee 0x1a6415b86e51186) (w 0x1ac29b81110112 0x17601c84ef0eda 0x24ec09682a90dad 0x47a068c0391186)) (q (w 0x216c45681cb006a 0x256c4b080d10036 0x1eac11c80770422 0x32429b876d0a76) (w 0x1ac27789bb0072 0x230c3728699056e 0x24d4220839681a3 0x18403187250012))) (q (q (w 0xda416c83ad07ce 0x213c4d6865f0e32 0x10ac04980990d76 0x26ec29d869907f2) (w 0x216c108852c80c7 0x7040298239046a 0x73c40681d300c6 0x1ac01c80c90a6e)) (q (w 0x34446186e50d32 0x1aec049836880c7 0x1640e0834481a3 0x2a41fc84d70ef2) (w 0x4fe23184488207 0x1dfa0acc4f509b9 0x1c94309415d84be 0x60616f854c82fb)))) (q (q (q (w 0xd541e7806105f1 0x840c0419586ba 0xe3425240218736 0x3c1998033035a) (w 0x904086852100f2 0x151c3c6811d0e3e 0x16442c985490b92 0x6fc37a410d8826)) (q (w 0x1da42ea853b0303 0x19cc35386871376 0x6b606f81978dae 0xacc158816d11d5) (w 0x13720fec59b0a7a 0x152c0f3878d10fe 0xa64054849d0432 0x80e2f884668403))) (q (q (w 0x20d2112c29305c1 0x140c1294227814e 0x8de277876d0f96 0x13c2120c4330dc1) (w 0xf4212fc5d5037e 0xb143ce4273815e 0x12d420084a28533 0x37c07f819685bf)) (q (w 0xaac153831f0816 0x6b4467858a85f3 0x6b615382ab01fe 0xec0d687db06b1) (w 0x190a0d6c38f063e 0xa433c42ff83ae 0x9dc15943338c6e 0x166c3c5811f04ef))))))) (q (q (q (q (q (q (w 0xd164dd84d70a76 0xa9c19982ff0ea2 0xaac4198261009a 0x6bc0cd42ff863e) (w 0x12417b804700de 0x184392817d125e 0xc7c1304047863e 0xb1c42c86a08093)) (q (w 0x90a0bec80d054e 0x12c409e81610102 0x5f4249889f1176 0xc0238049007a) (w 0xbfc20680ad054e 0xc7c204840b071e 0x122023c2bd0556 0x11e155804711a6))) (q (q (w 0x15a44d1819d0da5 0x10340268061101a 0x94130831f0812 0x23e416188cf0686) (w 0xbfc153804704aa 0xc7c204840b071e 0xec18f86ec808f 0x6743524081808e)) (q (w 0xcfc40c40ad8d4e 0x6b4155800700e6 0x4f602380ff054e 0x10f43aa88f70ee1) (w 0xec09e82c30c02 0x1c07f80730102 0xaac1538047035a 0x16142c887d0827b)))) (q (q (q (w 0x37c17c80ad04f6 0x10445c88cf081a 0xb0c1dc84dd03ce 0xec09e8359067e) (w 0x3fc0398081063e 0x6b415582a7000e 0x18a432340ad808e 0x1c3c350417d8d0a)) (q (w 0x79c056883302fa 0xcfc16183b909ba 0x233c09e88b906b2 0xec0d680730102) (w 0x11c06f804101fe 0xc7c00382a70556 0x18ec377850c808f 0x20cc32180291066))) (q (q (w 0xc541d6898a8053 0xa2039c2d901aa 0xa60238073099e 0x1c1df80430739) (w 0x1bc2040c047063e 0x99a056c63703ae 0x23e420488cf0a1e 0x1e2c05681210126)) (q (w 0x1944dd84d70a76 0x207c419804d0076 0xc7c01480810d76 0x1b640ae8658815b) (w 0x1a8209ec8e507c6 0x2fc340887d0ae2 0x166c09e83d10126 0xe242bd838909ae))))) (q (q (q (q (w 0x207c1ac87db06d6 0xc7c01480810d76 0x1a02014c2a7015a 0x233c040c6430c52) (w 0x133c1ce80df01fe 0x1554155843f00e6 0xc7c00388330052 0x162c0cb4029808e)) (q (w 0x233c08280df0052 0x2b6467886c80e7 0x162c353867f0ce5 0x184032880d015a) (w 0x2b64678029009a 0x12205fc0e30ba9 0x652039c073015a 0xc7c2bd82bd05a2))) (q (q (w 0xb443a48354815b 0xc7c056800b11f2 0x11c18f8007073a 0xa6014807301fe) (w 0xa2023c6ef0d0d 0x18c42c74029854e 0x157c06240738152 0x24ec34086d1048a)) (q (w 0x1b8a023c0470d26 0x2b634b86a51192 0x2c1aa8749007d 0x273a01fc049063e) (w 0x2034023885f0bce 0x13426b878b0b36 0x1554024806500c2 0xa418f8803087e)))) (q (q (q (w 0x1df40e6817e808f 0xa22062c4d70f16 0x7940a081b31026 0x31423f817f066e) (w 0x23e41618343008e 0xfc1a982d10166 0x10240ed843f0aaa 0x18402680290006)) (q (w 0xc7c4018049007a 0xc7c205838906fa 0x1343998692807b 0xa401e86bb0092) (w 0xfe4208692807b 0x124032803d0d01 0x13ac027811a807b 0x1ed441986810c86))) (q (q (w 0x79c10380930282 0x1c6c1c985c70ee2 0x10fc44883410d26 0x155424986bf0eaa) (w 0x37c014831f000e 0x414084803b0082 0x148c3224047807a 0x1a043bd86470bce)) (q (w 0xb1404289bb0a76 0xc419835d0a4e 0xec06f8029063e 0x10f401e81050212) (w 0x20f408f4003808e 0x10a024c53b0152 0x424023843d010a 0xc2a021c029007a)))))) (q (q (q (q (q (w 0x1aac06785b10936 0x1a643d9868b0a62 0x2a405085df0d2e 0x1992030c5e30ffe) (w 0x135c29e80ff01be 0x11c014803d0212 0x117c273852280cb 0x1a8c25b814f0a62)) (q (w 0x17d2059c57f0d4e 0x2cc35286710522 0x3c0308065013e 0x146c29d85e5023e) (w 0xd1c02189bb00d6 0x3fc06f802d07e6 0xf408480470006 0x3c1bd40438052))) (q (q (w 0x14b43c185bb0596 0x69c2e181d50d76 0x94c042821103de 0x9fc33389bb0912) (w 0x1a1c0c6814f0afe 0x19dc34286830cf2 0x8ea030c43d07e6 0x10c030406583e6)) (q (w 0xa401680470006 0xf4082810901be 0xf408286808007 0x26ec024851a805b) (w 0x186c35d80df0fda 0xf401d831f0006 0x19c2021c02d0052 0x1a8438786970402)))) (q (q (q (w 0x10341dc84dd03ce 0x37c021838f0266 0x186c35d810901fe 0x22e401680290076) (w 0xc01e8041063e 0x1a840f882188083 0x42407f80a90cda 0x186c35d8041005a)) (q (w 0xc01e803b063e 0x22001c0290d26 0x101a014c003103a 0x1f8c39b402d8726) (w 0x129c01281988077 0x974296402586d6 0x24342788779053a 0x9ea01ec34d0b22))) (q (q (w 0x146a020c279006a 0xa2021c587045e 0x239443c40479052 0xc6405840498c1a) (w 0x23944c1406188da 0x88c02440b18c1a 0xf840a940b18162 0x316456813a8167)) (q (w 0x169a07fc43b11b5 0x1b406a41058a52 0x10f4411406d86d2 0x4f62bc82c28237) (w 0xf3a0a9c38b02b1 0x2bc171415d8016 0x5f61048288815f 0xc3a0bfc1d90f45))))) (q (q (q (q (w 0x1f4a0cac52b0b5a 0x8e41e78245058a 0x146a005c0930016 0x4c29140eb81d6) (w 0xdc06741978022 0x25744b04199806a 0x676149872e8337 0x250411d81e70c99)) (q (w 0xe3c48741a7829e 0x6be1c68560835b 0xa820d9c6190d8d 0x75622d85090e16) (w 0x19e20edc0a90eb9 0x73c0fe41e593aa 0x237c0c684d70403 0x9d40fd42078526))) (q (q (w 0x24344ad41fb8422 0x86646486928413 0x6ce31381b30f31 0xab2111c97b0d41) (w 0x10342cc422f822e 0x88e11186c684cf 0x244c1eb814503a9 0x10ba0eac0d50bee)) (q (w 0x1e643574275861a 0x9fe42d852c84f7 0x1e640d5811902fd 0xb2e2e686a08543) (w 0x16441a820911bd 0x16640b7851c8413 0x73c14984e5121a 0x166c104827703a6)))) (q (q (q (w 0xd3431084d70f16 0x47c149825e82df 0x154c35086d902de 0x97e259848309ae) (w 0x1e6217bc38d0acd 0xa8436a416f82de 0x97c17fc6af05f3 0x20d412c895a84bf)) (q (w 0x1e641a28625014e 0xc2e149805f0356 0x97c11181350d76 0x1abc17c86d90d42) (w 0x45c133810a84bf 0x202085c6a10526 0x247c02380df06e6 0x1a84149810b11b2))) (q (q (w 0xc7408b86d908fa 0x11e12f82230006 0x9842f489b50cd9 0x5fc2c5804d0522) (w 0xc7402386a10daa 0x11e111825f0006 0x4da085c0a908a9 0x11e111825f008e)) (q (w 0x552033c0a900cd 0x1cf40b38015035e 0x6ac3e580ed01d2 0x110c0b7879900be) (w 0x4de26b878b0456 0x8dc00ac01507f1 0x256c0fa8209106a 0x237c48683270baa)))))))) (q (q (q (q (q (q (q (w 0x4dc359818d0526 0x12cc36c834d0b22 0x89209bc0470d42 0x2b4354869b03e2) (w 0x4dc023834d0b22 0x2b410c86a0815b 0xbfc09b834d0b22 0x42e3c8810a815b)) (q (w 0x73c0f683eb04c5 0x237c478816d05c2 0x1aec1a685910526 0x21dc0048071070e) (w 0x88c00184410456 0x4de02386e30d52 0x556489847104d1 0xa34147818904f1))) (q (q (w 0x221c0768011049a 0x1aec0ed858f0856 0x14ec29b853d02aa 0x26ec03584d703e2) (w 0x1aa437181370d36 0x22008c0470882 0x4de43b8003070e 0x38c20a82b9115d)) (q (w 0x202c2d783d90bda 0x97419a813b0a66 0x24342cc82970a3a 0x1c414984e511e2) (w 0x4dc35d86d30012 0xfcc22188770d42 0x12cc11180030882 0x188430b84d70b36)))) (q (q (q (w 0x11c0568011069a 0x1a4c12881d4826f 0x1aec085869282ab 0x4409b86a102aa) (w 0x7405680470882 0xb14026888c8023 0x10644e28359080a 0x2b6160831106d6)) (q (w 0x38c14880430b79 0x22085c34d0b22 0x4de45a81338266 0x38c3ef84510f75) (w 0x15120aac1170cda 0x15e422b8093028a 0x1f7c0c6846f05ae 0x1b4c0aa813711b2))) (q (q (w 0x11c08b83931132 0x4de35080110446 0x4dc35d830b0d5d 0x8bc17f86a10db2) (w 0x59e0c681fc826f 0x11c369822b040d 0xb7a023c0110d42 0xf5c128884f0126)) (q (w 0x5be06a86930726 0x6be169836f0605 0x1a4c0b780670d75 0x1b6402381370d42) (w 0x256a008c2230022 0x11e08f8277106a 0x122a033c291017d 0x243428f851d04ba))))) (q (q (q (q (w 0x139414988f111be 0x164431086a10db2 0x742598483069a 0x62424f8486817f) (w 0xcc41d3870c826f 0x243409f829702da 0x17943ff86250b32 0x14e42c886170c42)) (q (w 0x1ac2f1829311be 0x1b6436884e5069a 0x2fc3d386d30d42 0x60403340bf8022) (w 0x202a033c9bb0a76 0x146c2c3807703da 0x6263ed835a8303 0x1e4434980a909a5))) (q (q (w 0x1c943cd82c283ab 0x7d6098867483b7 0xe12103c9c10cdd 0x10bc1fa840f0b7e) (w 0x173c02a8307054a 0x26ec29d811f001e 0x258401e40558a36 0x243402988ad0a4a)) (q (w 0xaca01ec34d0b22 0xdc0ca420992c2 0x6562148351065e 0x2420b83230235) (w 0x172c32c411b8cea 0xb405b80c10236 0xe4c47980911006 0x16c36840b781be)))) (q (q (q (w 0xc9c0d0813a8237 0x41c6857503f2 0x237c0b6811b014e 0x1abc149862504b2) (w 0x89c0d440018456 0x1024026840d0242 0xfcc000831d0e72 0x3a407680df0526)) (q (w 0x14ec1a686210b22 0x4c01e40019376 0x11a009c3f90f0e 0xdf40098119014e) (w 0x421e88171046 0x164435d80e901be 0x1e2c4dd853b069a 0x189436c825909ae))) (q (q (w 0x4414980e3016e 0x63508223017e 0x5b412c80770e85 0x189428d85870baa) (w 0xa4c11586d911be 0x605f86a10002 0x242009c2990dcd 0x12fc06f88c50fba)) (q (w 0x2140858043087a 0x10e14986250d26 0x253402181d50d75 0x435082930c4a) (w 0x605f82230022 0xfea008c2d1122d 0x5dc3db404387ce 0x10ec04a84951112)))))) (q (q (q (q (q (w 0xcdc0da40b78d96 0x9340ef82b4817f 0x129c23b85da81c7 0x522085c4c3098a) (w 0xb8a074c0ed01d2 0x13f41e840bb8176 0x126306804911ca 0x23c40e6824500c1)) (q (w 0x1861a6859111ea 0xaf415f83e5120d 0xb0c1c7823e81db 0x240ad854d118e) (w 0x235c18b8323092a 0x10ec43788bd10e2 0xe241f088688237 0x6a61f2869e82b7))) (q (q (w 0x3a63e581ed01d1 0x24c06087850025 0x102c0488821060a 0x1312009c393022e) (w 0x236423b81231256 0x18417c40c1881a 0x48e35786a10002 0x4dc3ef80e90c7d)) (q (w 0x230436987a70302 0x23c40ad816d0586 0x45c0d4829311be 0x1a841a68591087e) (w 0x1b4426b853d0f16 0x1ffc35781b305f2 0x3a600081230bc6 0x11c0ca81ed0c7d)))) (q (q (q (w 0x1f7c42a8799014e 0x16441f981170526 0x16dc29d86a1069a 0x1c8c26b853d0f16) (w 0x1aec16489bb0b86 0x48c07486d10d5e 0x236419440478366 0x190c429837706ea)) (q (w 0x6342b48051039a 0x45c14981550fbe 0x14608d86d30d5e 0xaec2d082130bad) (w 0x20441d5836306c2 0x1e343d8880f0a3a 0x16442c985970b0a 0x1b5416382930fa2))) (q (q (w 0x140408d86d300a2 0x14635786a107e6 0x6340e6810b0da5 0x1d9c2c8827d11ea) (w 0x2042a5854906ea 0xcf400980df023e 0x45c3ef86af0176 0x6cc02380510526)) (q (w 0x652009c6a10002 0x28405381cf02ce 0x16c46f87990b6e 0x1aec16489bb09ae) (w 0x45c3ef82930026 0x1abc350822b07e6 0x6cc02380510da2 0x4e35782f90002))))) (q (q (q (q (w 0xb0a023c4e30aa1 0x4c117405188e6 0xf4c1c4860680b7 0x13d4442408187a2) (w 0x11bc22980fe8143 0x2ee1f38080814f 0xed4179867d0e2d 0xc74092847d0806)) (q (w 0x29e21d80a681d3 0x134426683a90705 0x7b414a82e08217 0x46e23b8910822f) (w 0x29404f81050599 0x7ac3e141238152 0xfe411d805903e6 0x22a2092c06b0a6e))) (q (q (w 0xbe017814f00b2 0xd40d0838d1215 0x29408c848909d2 0x5740214137813e) (w 0x10e16182d107ce 0x160408e802f0241 0xee426e402f8aa6 0xc4419f871a82ab)) (q (w 0xe54139415d8caa 0x2ac0d3878682cf 0x250447687d50872 0x1604241814f0592) (w 0x5b603585e509ae 0x7920c0c8d5035d 0xe320cac0010456 0x23bc02141a78156)))) (q (q (q (w 0x189409688ce8353 0x65445f86230c76 0x4bc4b8412d84a2 0xd342c882930456) (w 0xa4c1a685911202 0x4b60ca812d0d52 0x145c289885d0e01 0x53c3f2419587d2)) (q (w 0x92422d898e835f 0xf44162837d089a 0x160411d809307a6 0x6ce03585e509ae) (w 0xc74110889d0051 0x1b442af81b28053 0x1d429280ab0d76 0x1040de852d0476))) (q (q (w 0x74c12282470bea 0x23c41498327039e 0x8ac35081f111be 0x14f42c0834d0b22) (w 0x6ba020c12d09ae 0x144432d845b0862 0x1ddc27a80a1024e 0x237c47881cd048a)) (q (w 0x10401286a1033a 0x74115834d0b22 0x238c28b41af825a 0xb0a0dac8e90142) (w 0x56e472869f02b6 0x25843ea81a70475 0x237c123818b037a 0x16440f888f1064e))))))) (q (q (q (q (q (q (w 0x1a8426b8581069a 0x4b4460815b0d76 0x56e00e843f035e 0x65407980ab0d75) (w 0x91412385f512c2 0xa4c46f823b0cb2 0x13ac0f8819d11e2 0x8ac0ad86a10d8e)) (q (w 0x135c2c0834d0b22 0x4b40d7806b0c22 0x239409488208157 0x1f8416286e707aa) (w 0x179404283930862 0x21611582ad00d6 0x1a8c0ce83010cb5 0x8ac1568393010a))) (q (q (w 0xd2c4eb866c810b 0x21436386a101ce 0x2ac156834d0b22 0x85a042c22b025a) (w 0x18f40da80a1094e 0x5b436840a18ca6 0x237c12281cd0142 0x1a840ce88f10696)) (q (w 0x6bc1a68591003a 0x21435d80ab025a 0x85c08d84c4810b 0x21d40bb40a186ea) (w 0x23a44a840ab88ea 0x1a044bd86c681cf 0x21403086a081e7 0xbb208dc01d025a)))) (q (q (q (w 0xbc405f4129892e 0x25427a84950586 0x11b436581270dfe 0x4b408d843b003a) (w 0x59a042c22b010a 0x90436e40bf87d2 0x126414e82ec8237 0xb6438480ee82b7)) (q (w 0xa7430182ec81df 0xde42c5834d048e 0x1a1a0b6c41d03b2 0x7bc1168237025e) (w 0xc9c312865f03d2 0x1d1c4068293033a 0x1a8416586e11346 0x15c3e5412f810a))) (q (q (w 0xb844ad81ef045a 0x91c26b878b09e2 0x61c0e7872682ef 0x1de414d89388317) (w 0x17941a685910562 0x93448c41a780d6 0xa6c0e987f6835f 0xac43bc82350472)) (q (w 0x135c2c0834d0b22 0xb1447d893083ab 0x6263ed818906b2 0xcec28e804710d5) (w 0xaf41b584c3092e 0x1f6c06e4047836a 0x1b4c0bb86ae81bb 0xa4c023865882ef))))) (q (q (q (q (w 0x237c0e6819d0c42 0xd342c888f1048a 0x4b414988f102ee 0xd342c88041025e) (w 0x80a020c6a1010a 0x234430640478bfe 0x20dc46a84f50586 0x1a8445f82451306)) (q (w 0x10409781750882 0x106042812d0456 0x21609084270135 0x18b204dc39102b1) (w 0x4340412186be 0x10434940018556 0x56a000c001025b 0x3cc350412f842a))) (q (q (w 0x56621f842d01e7 0x20c121808d080d 0x19c40b080c101f6 0x19c122837303c6) (w 0x1bbc46f88f10c8e 0x7415680190012 0x41a685910006 0x20e24b87a080cf)) (q (w 0x199c45680151069 0xa4c4b0823712b6 0x24038811711be 0x643508067031a) (w 0xc0ac8001055a 0x7340418640802b 0x237c4bd834b1036 0x1a84369818d0416)))) (q (q (q (w 0x5400e834d0b22 0x134232401582b2 0x1f3c49881cd06b2 0x135c377863b06e6) (w 0x3a4000846d00c2 0x3cc000801d002a 0xbcc18e8162802b 0x741568001047a)) (q (w 0x6fc04286ba8033 0x1ddc0fe81b50166 0x23c40e681cf048a 0x14ec2c8829311be) (w 0x1044dd834d09ae 0x643508001003a 0x600a801d004a 0x634149820111bd))) (q (q (w 0x402084d70da6 0x2202000c6a1002a 0x24c41ac4015822a 0xaac00086808033) (w 0xd9c41b4001825a 0x1694429401d9306 0x16c33b4025839a 0x1a02020c0010082)) (q (w 0x600080410026 0x7641bc882b0975 0x10625384c28027 0x600082ab0259) (w 0x241436f405b84e2 0x1d4c3e680d280c3 0xd3430b86970dc6 0x18603086e480cf)))))) (q (q (q (q (q (w 0x2041c1ff0001 0x64c00040858546 0x2ce3a08000811b 0x2060c1090001) (w 0x3f400040d38202 0x3ce07c800081d3 0x64207cc2890001 0x16c0fb40fb80b6)) (q (w 0x406153800081fb 0x2084c2a90001 0xa1400041158506 0x4b61438000822f) (w 0x20acc2810001 0x16c3b2415b840a 0x58e458800082c3 0x20bbc5d90001))) (q (q (w 0x1dbc000418d916e 0x64e02d88068323 0x20cec7f90001 0x16c07b41df8956) (w 0x12e025800081ef 0x20f2c8250001 0x16c0ee41e9900a 0x7b62ca800083bb)) (q (w 0x12b20f7c7f10001 0x16c49141f180b6 0x7e63b0800083ef 0x40a0fec7f30001) (w 0x5f4000410380b6 0x4de02d81368003 0xba0bec05b0a5d 0x16c0ea402f80b6)))) (q (q (q (w 0x1e42ef84d080b7 0x132a03bc09f00ee 0x1b7a0eac5df0eae 0x241434a41ff8e96) (w 0x80e06486768403 0x216c09185eb02d5 0x3a4079800882d7 0x6435c835a81d3)) (q (w 0x1a12102c43301e7 0x1a22105c683120a 0x80434c42138406 0x82c34342018d2e) (w 0x1a24257821a8417 0x86627a882e842f 0x14ec08f800f0a35 0x304004400f9376))) (q (q (w 0x1a4c1bf81068183 0x1a4a083c6bb0d8e 0x1fbc349407d80fa 0x17210dc6bb1376) (w 0x1c9c16a422180c6 0x88e0ec873f038e 0x89621f802900b9 0x16c445684a104e9)) (q (w 0x14d409d805309ca 0xa6c0e387c90df2 0xe40ec873f053a 0xd1c03184ef0eda) (w 0x594112801b00ba 0x60c241808d0286 0x17420e8062838f 0x19c030820b0402))))) (q (q (q (q (w 0x1860c181c700bb 0x4de1fc8137023d 0x4ec0afc17302bd 0x12443a6819f092e) (w 0x12640af87c2833f 0x22b40cf806700ba 0x1194000805900e2 0xde40ec828b042a)) (q (w 0x135c00d86030072 0x884030843f069a 0x79c07c401b8036 0x1c427940618516) (w 0x57e0c181c30002 0x68c0cfc0bd0325 0x69405e81f6838f 0x69627984f0817b))) (q (q (w 0x7de364895d0275 0x32c014851b053a 0x162c12987270446 0xde4123859101c6) (w 0xd340ec817f00b2 0x57c105c4ef0eda 0xa2c123817f00b2 0x7642c5837901c6)) (q (w 0x1db41a68591087e 0x3ea0afc69309de 0x14b401882218ab2 0x1cfc0e4829d0536) (w 0x53c0ec858b01c6 0x1db40af86830cee 0x120c1a684ef0b22 0x88e09786da82bf)))) (q (q (q (w 0x13cc0c180710001 0x164111814f0e4e 0x38c232828b048e 0x135c0ec858b06f2) (w 0x1db41a686030b22 0x484389422589de 0x21440e18523009a 0x80434b817f1022)) (q (w 0x1ffc11286950bbe 0x4861a686030bc6 0x72418289990cf5 0x2144162835f0692) (w 0x1e94291881103b2 0x1a0c33b8685029e 0x1ffc301876d0242 0x57c2f1834d09de))) (q (q (w 0x91c11a41218a02 0xa740c9415f83d6 0x22b42b2896109e2 0x2284182842f0a56) (w 0x14c01486fd0d9a 0x4dc02688cd00b2 0x1a1c37786490906 0x69a112c4ef0eda)) (q (w 0x46c370818b035e 0x14dc0af8225034f 0x1ac29d876d0e22 0x1b7415b89bb09de) (w 0x140421f81210d32 0x74c3e1401b8036 0x13a409b8077014a 0x18444dd853b07f2))))))))) (q (q (q (q (q (q (q (q (w 0x486035853702be 0x6be0e181bd08c9 0x21a113c37306b5 0x196c35d808784da) (w 0x26ec29d81368457 0x16404f803c826f 0x120c09b82510472 0x8be0358537029e)) (q (w 0x3244ad885b0471 0x1ac29b899702be 0x135211bc05300be 0x10bc45687c112c2) (w 0xdcc3678359060a 0x192c0af81650e72 0x13c11781430d6e 0x13402c805f00a6))) (q (q (w 0x7b4241814f026e 0x1ac29b801b087e 0x8fe1778046845f 0x24b40b2847b0a0a) (w 0x1b7c0a184e504a2 0xd342c88617045e 0x10fc00d81ed0966 0x141411f8506845f)) (q (w 0x9442c88617125a 0x1f3c02b867a847f 0x3e607c81830912 0x1d1422d81e703e6) (w 0x185c29b852d0a0a 0x73c31b828b0536 0x5941a6806b039a 0x53c10186230c4a)))) (q (q (q (w 0x1f1434484af0286 0x6c0f6822f0d06 0x20244cb422f887e 0xdc28286910f26) (w 0x524222844712ba 0x3ea01bc69b02a2 0xdf401b81cb006a 0x15cc07e8249099a)) (q (w 0x73c4b0895b0ab2 0xfe408f846500ea 0x16dc29d84d70906 0x1db41a686171376) (w 0xde035861109de 0x1a441ac8305085d 0x1c4c01e873906e6 0x243401b804d00b2))) (q (q (w 0xd3437785910c72 0x1a5433b869b0eae 0x8d201bc01b045e 0x4ea03ac1eb0496) (w 0x61c219838d0296 0x4dc03b80a5031e 0x13bc38883f90912 0x14dc0a780750c22)) (q (w 0x14c4484407580d6 0x1dc0528171031e 0x18441fc84e90912 0x1c440a7844b00d6) (w 0x1dc01e40fd89de 0x1d402c806b0c22 0x8be1b987308297 0x14dc128814b0471))))) (q (q (q (q (w 0x1ada0a5c14f00d6 0xb14026805f044e 0x1bbc3f080fd0c96 0x12cc0a581ff0dc6) (w 0x8fa0a5c4ef0e22 0x1b7c27280c903a6 0x7fe1a684b30296 0x65c24f80330f81)) (q (w 0xce244881b019e 0x167a067c1ff0d01 0x8442cc851d066a 0x148a03fc07f03e2) (w 0x66403f8151002e 0x26ec29d83f9023e 0x1ac30884cd0c42 0x185c2778711027e))) (q (q (w 0x33c349407f869a 0x6ca01bc01b006e 0x91405486bb11ca 0x14dc0a782350476) (w 0x5cc17e413f80d6 0x112c44982e9059a 0x23f20a8c14f0fc2 0xf441e984fd058a)) (q (w 0x24c05486bb11ca 0xbec35d4173829e 0x1c44226878708b6 0x160c1ad41b389de) (w 0x256c0d241f1809a 0x14c02c8525049a 0x7cc24181370eda 0x5cc11c813f03d6)))) (q (q (q (w 0x1ac29b84ef0e22 0x26411541a5829e 0x26ec29d83f90856 0x1ac40f1864483d7) (w 0x7ac0ffc05f009e 0x2540f681a50286 0x1a0421f801b006e 0x4dc21980fc812b)) (q (w 0x191c11781b281fb 0x16ac0a884330992 0x91445685310bde 0x5cc09f823903e6) (w 0x140425981890582 0x1ac29b84ef0e22 0x17c02c804d029e 0xca09fc04f00a6))) (q (q (w 0x1ec10781690f86 0x5ac28d82390476 0x10cc4ce852305d2 0x17c029813f0d66) (w 0x12cc0a780fd00b2 0x14dc27787110a02 0x4c4394403380d6 0x91437786250c8a)) (q (w 0xfa41e884fd0a26 0x24c04c86bb0cb6 0x26ec29d83f90856 0x59c195407b8066) (w 0x1c01580db05ca 0x6e4000806f000a 0x130c16081b70362 0x10941ac835b0032)))))) (q (q (q (q (q (w 0x50c1db837303c2 0x13c0ff86b10c8a 0xcc03d804d00be 0x6c01b80950d02) (w 0x5c4298846a8003 0xec0e4801705d2 0xdcc10240078a46 0x5e0268713107a)) (q (w 0x1d32000c0010d25 0x10fc105401b8282 0x14ec0a782248057 0x60c01586dd1376) (w 0x4106843f0036 0xde110852c8057 0x1cac12681c70e7d 0x53c01dc1d90b16))) (q (q (w 0x83401586830d0e 0x1db41a685910002 0x522015c48309de 0x60c182873f085e) (w 0x1a4400d88a1053a 0x1c4c41e87390dfa 0x162c0bf804d00a6 0xac34a86770d32)) (q (w 0x1db4000820d087e 0xba4091401b89de 0xa8409181248057 0x2674174818f08c2) (w 0x53c29184ef0e22 0x1d4031823680df 0x19c02e806f0dca 0x14c01b405d829e)))) (q (q (q (w 0x1cfc09081a300de 0x16442c5872b049a 0x53c277876d069a 0x17428081a7006f) (w 0x1c443b6820d029e 0x944111405d89de 0x1b740ec858b0e56 0xd34301859100ba)) (q (w 0x8ec03c84d080bb 0x13a40cb87c303e6 0x267423081d90e7e 0x1a1c34287a5029e) (w 0x1db4106805d0d06 0x184429b84ef0e22 0x2484291405d80d6 0x21440d7835f060a))) (q (q (w 0x13438982011022 0x1a642ef869702fe 0x6c02e86950cee 0x13bc26b86030ff6) (w 0x94a00dc001069a 0x20c4277405d829e 0x1be34f821c80cf 0x1ac408e873903ed)) (q (w 0x51c065804d053a 0x13c4022853b029a 0x8344dd825300ce 0x42a03ac6830002) (w 0x47c04f823312ba 0x5340e083f90856 0x18444dd853b0b3a 0x216c032407980d6))))) (q (q (q (q (w 0x1e40e58053115a 0x13bc035876d0a6e 0x25844ad8557086a 0x120c000820d00ea) (w 0x1bc07340758d06 0x6fc1fc406f91d2 0x1bc32d80990ade 0x10fc03a818302f6)) (q (w 0x1d6341801b0002 0xd601a82f701f5 0x1e603a80c90dbd 0x1e40e9834d047d) (w 0x1b7c00d84b309ca 0xa740cf407580ea 0x53c3bc84f1049a 0x1e624184ef0eda))) (q (q (w 0x1f04032c09f00c9 0x14c03c81d3039e 0x4106813700b2 0x1ac29b814f0906) (w 0x1bc327407980ea 0x1de40c1824f02f6 0x18407a407b80ba 0x1bc327824f0e5e)) (q (w 0xd62030c43f02f6 0x2563d08373091a 0x91435d81950c9d 0x8ec11a80a3012e) (w 0x25433d805703e6 0x1840c18489009a 0x7340eb895b0c6e 0x4106843f00f6)))) (q (q (q (w 0x184429b814f0036 0x15e03c807500d6 0x7cc31b845b01f1 0x14140e6895b03ce) (w 0x84c3a28577010a 0x1a2445582170f8a 0x4106807900ae 0x185c2c8814f0036)) (q (w 0x1d40358537069a 0x1862b3819280af 0x9fa02bc0570d25 0xfe40c3818f028e) (w 0x13bc3b680670392 0x11a4127820680eb 0x1d402786450ef2 0x4c43374075841a))) (q (q (w 0x26442d865b01c2 0x26ec29d83f9023e 0x70403288ac80f3 0x25844ad864500f2) (w 0x410680750dde 0x1b6c341806b0a6e 0x68c159407580ae 0x17c40a8843301f6)) (q (w 0x14ac29885650b56 0x12cc032805900be 0xc60188501029e 0x164402e84e90d02) (w 0x14dc2778711069a 0x15c067807500d6 0x140c07e40798036 0x14dc259820d00ca))))))) (q (q (q (q (q (q (w 0x2462032c14f00d6 0x1943d281d3039e 0x834067850100f2 0x1c4400d84b30002) (w 0x1d40a7805709de 0x61c03b814880eb 0x19c0e483f9031e 0x1ac30884ef0eda)) (q (w 0x13bc388801680f3 0x52200bc6970cee 0x8342808007039e 0x1d5c03f40078966) (w 0x664003869b03aa 0xfe408f807900ee 0x26ec29d820d002e 0x1ac30884ef0eda))) (q (q (w 0x1a5c2ef86770d2a 0x400d805700ea 0x1ca003c7950003 0x43410440178f3e) (w 0x1c43378729115a 0x1aec192800901d2 0xd6c36482c5002e 0x13c32283730d7e)) (q (w 0x120c1068007009a 0x1ac421f87e70966 0x1e00080df0f32 0xd3400bc4e5047d) (w 0x5943ca81ff0dbe 0x7b425980070286 0xf42003c001087e 0x6e47289570f7a)))) (q (q (q (w 0x15e027803d0c95 0xf44ad84690ce9 0x15c19280e910b6 0x3c3f388e10036) (w 0x120c09b8053009a 0x37c28d809f0126 0x4b40bd401b841a 0x194c01e86b700de)) (q (w 0x120c09b87990036 0x146c04f8099001e 0x256c44d401b81be 0x23840b9815f10b6) (w 0x120c09b8053029e 0x1ac29b84ef0e22 0x21c35b40578a36 0x15c3298143007a))) (q (q (w 0x26404f86bb0036 0x4dc28d800f0152 0x406f8799000e 0x1a0421f81ed0906) (w 0xa6c05e40078d26 0x162c0b6820b01c6 0xd342c884830dba 0xc4c448896a8037)) (q (w 0x22c1e888e507c2 0xa4063856b0012 0x76403040578fce 0xe403188ad053a) (w 0x13bc3b6848300ae 0x13428d809f0126 0x14ec2c786bb023e 0xe60a780df1376))))) (q (q (q (q (w 0x1f440ec80e309e5 0x53c01c88cd02be 0x47c04f80530036 0x37c21f851b001e) (w 0x16444dd853b0002 0x14dc277876d069a 0xea007c00700d6 0x1a0c343814f02be)) (q (w 0xd342c88483001e 0x1ac29b84ef0eda 0x13ca003c693000e 0x3e07182470462) (w 0x46c3f0802b0895 0x6e0a784ef0e22 0xcc032803100b9 0xd342c8814b0a02))) (q (q (w 0x47c29b84ef0e22 0x37c4dd853b0da2 0xae000800700d6 0xac00d815f006d) (w 0x47c02986d1029e 0x406f87990a36 0x1ac29b89bb0a76 0x113a00dc681000e)) (q (w 0x6fc25c8305127a 0x80424c88510386 0x17941a686030d32 0x177c2f187ff00d6) (w 0xae02686970d2a 0x134015837301e5 0x1e6408f86390d1a 0x177c33b86950ef6)))) (q (q (q (w 0x1ac2a985e50036 0x400380df09ae 0x1cac007858a8003 0x1aec1b486b510c2) (w 0x146c2c78093013e 0x164402f8059009a 0x135c3c58553069a 0x3e077862a800f)) (q (w 0x6e2f781390275 0x9343e189610389 0x342015c23902be 0x135c2a9851b0b1e) (w 0x8dc0e080c88063 0x182a019c05f0d6e 0x722007c00f003e 0x1ccc35d401f8196))) (q (q (w 0x1c8c4c4855a806f 0x6c2ae88ad0702 0x93412385c30c06 0xde42c589bb069a) (w 0x1f1a00dc41d00b2 0x135c2b180398b02 0x4ac00f40578fb2 0x17626b83f90f16)) (q (w 0x17744b0843509d9 0x5c372406192ba 0xd3402281d903a6 0x240c26640638222) (w 0x19c0e4822d0306 0xde42c584970a32 0x135c3c5816d03b2 0x174343806b0c22)))))) (q (q (q (q (q (w 0x12202ec0010886 0x24c00f81cd0162 0xdc26b83f90f16 0x72c0d080348093) (w 0x8cc26840358392 0x10c40c1837d0396 0x1e2c46088451042 0x196035861109ae)) (q (w 0xf5c3ec847b0cc1 0x24c03280810176 0x5c03086ce80cb 0x7c06f806503a6) (w 0x14ec3c58611023e 0xd340358099014a 0x110c1fc89bb09ae 0x12401b84b30906))) (q (q (w 0x1860e980168093 0x12602e80490001 0x184109405d8d02 0x172030c689069a) (w 0x91c426405d8fbe 0x216c07b806592b6 0xb143c98309060e 0x1b8432f83e907a6)) (q (w 0x27c049801f03b2 0x166c2db80a50132 0x14ec21586bb023e 0x135c3c583f91376) (w 0x5fc35a406780ba 0x26540b6406780ce 0x110c033805f119a 0x18a033c05d0002)))) (q (q (q (w 0x18e00080670886 0x135c2cd884d03e9 0x8c43e181ca80cf 0x192c033806f848e) (w 0x26404f86e30cc2 0x7c0e981d7014a 0x5c26b878b07f2 0xd34221801f03a6)) (q (w 0x12cc26b878b07f2 0x5d4019844102ea 0x174220800100c6 0x1a1c157816c802f) (w 0x5c02e80010886 0x12cc0ba8060803f 0x11040008443003e 0xd200bc01700ba))) (q (q (w 0x10c41be84d10466 0x47c35d800f109e 0x24c04f80a9014a 0xfe429d878b0c22) (w 0x120c4dd84d700d6 0x11040078036803f 0x1b402b400f803e 0x134000801701de)) (q (w 0x1b541a3801a803f 0x1c08c801f0d76 0x400b800f0886 0x3ac08282ce800f) (w 0xef408386c705ce 0x14940328468801f 0x1c8c1e2837f01ee 0x7c400f82c50d76))))) (q (q (q (q (w 0xc42e1859b0232 0x5c00389bb09ae 0x164029804d0002 0x1ee200dc049009e) (w 0x7e325800906e6 0x17dc489817904d1 0xac0e084688067 0x7c038838d01ee)) (q (w 0xf2015c00307e6 0x1b4c015807d03e6 0x135c018878b0b02 0x13c02c8053009a) (w 0xcc35d80a907f2 0xae22081750882 0x1aec0548347001d 0xfe4015805900a6))) (q (q (w 0x1aec05480070886 0x5c00d84410066 0x634986810002 0x4ba003c90d0335) (w 0xd341bc858b0c06 0x5e2c18018801f 0x200cc32103c9 0x197a000c1090202)) (q (w 0x6e4c8824f09be 0x30a015c31d03f9 0x8421d802703de 0x7643ef841a8063) (w 0x1e5a01ac6d5013a 0x68c10a87b10252 0x1c0c1fb854f0306 0x110c000805f00d2)))) (q (q (q (w 0x93c346403783b2 0xdc2d1403d8ca6 0x2743408035007a 0x220201bc0010062) (w 0x10ec2808037105a 0x1cd201bc0010062 0x13e415f814308e2 0x12621d81ed1046)) (q (w 0x154c2a1800d0ca5 0x1714029805f0b36 0x1241be83c10eb2 0xdc4a686f7006a) (w 0xc404e86bb0d02 0x11cc13240318002 0xd605580ff10c6 0xde34081ab0221))) (q (q (w 0x19da024c3790da9 0x23a02bc64f049e 0x196a02ec69309d6 0x1a4c04c8061826e) (w 0x18e202ec05d00be 0x18e0e681d70142 0x135a02ec48300b9 0x1ac404c8065805e)) (q (w 0x402e86530d1a 0x4b4422405d8d02 0x19e1c98091027a 0x120c349824f00c1) (w 0x17401e805700be 0x73c02d40318062 0x53c02ec77900af 0x40401840618d06)))))))) (q (q (q (q (q (w 0x1a604486d48063 0x6ac346803d0205 0x1c602280d680db 0x1a4c039c0990cb1) (w 0x7041fc40758356 0x194c346809900b6 0x1b5410f894d00ea 0x1c40e681d9039e)) (q (w 0x403640718002 0x1b603886bb013a 0x73c0e9806f00b5 0x197426b80450f16) (w 0x27c04c80a50d1e 0x1a4c02f80010356 0x1cbc14e805a808b 0x1a343c7803d00b7))) (q (q (w 0xc400080450ca6 0x424080868100da 0xaf423a87348063 0x63404684230286) (w 0x93c1bc403d8876 0x76400786d2808b 0x13ac127805a801f 0x17e00086590d26)) (q (w 0x461ac801106b5 0x126080894d0091 0x3c4080816f0db1 0x4081406d8002) (w 0x13438a865880e3 0x1a04080869301de 0x1d601886d503b2 0x1b52014c43b0051)))) (q (q (q (w 0x93c081400f801e 0x196403cc00100ef 0x1ee08086930d76 0x193c33b80450d0d) (w 0x40403a807b00fb 0x197c24c816c80eb 0x20f203cc0790cba 0xfe408181cd0f9e)) (q (w 0x91400081010ef2 0x3c435d846d003a 0x5408081810002 0x734137401d8002) (w 0x93c31187790c6e 0x27400e864f0cee 0x40403a801501e2 0x219a00ec0010062))) (q (q (w 0x37c37940758726 0x20a40f482550036 0x418e81630012 0x1c543fe401b8006) (w 0xdc4026880d07fa 0x24414801b0c1e 0xc000831d02c6 0x1d404e86930062)) (q (w 0xc7400181630012 0xc400e80010202 0x1a1c01186828037 0x27400d864f0cee) (w 0xc740b1800900ea 0xc400180010202 0x1bac38d401b803a 0xb6c263831106ae))))) (q (q (q (q (w 0xffc2fd80b311ca 0x4080839303de 0x19403c40238006 0x27403e86930002) (w 0x6c21e80230d76 0x6e00e80310202 0x8f40b188290011 0x1e60008003063a)) (q (w 0x10f40d6802301b9 0xc4000801b00f2 0x19432d401b803a 0x1ee00080450047) (w 0x95c14e814909e5 0x3ac3c5805900a6 0xfe412d83790b16 0x194434a869109ae))) (q (q (w 0x54a03dc1d900f6 0x23940ed838b0c66 0x404026883d0dfa 0x11433b407d8002) (w 0x93427940458c9e 0x1a4c10a868f013e 0x162c3d1878b00b2 0x40403d84d706f2)) (q (w 0x40436a804503b2 0x7ea00dc01b003a 0x146c251805900a6 0x4127872f07f2) (w 0x11603980010046 0x1ba02cc4250285 0x215c02c406f849a 0x18a039c001031a)))) (q (q (q (w 0x119400480b30136 0x1cc21e807d1392 0x1bbc31c832503c6 0x4080804509ae) (w 0x6e018801d0036 0x1a0c127814f00b5 0x6c3278677008b 0x6e0008101003a)) (q (w 0x1aec03b80010045 0x11432740238002 0x4080809d0046 0x40400e801b0d26) (w 0x6c03680488037 0xba4023401d8062 0xde412d83dd0c4a 0x194434d86c50c12))) (w 0x7435d809d00e2 0x110c080801b129a 0x3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115),(1,14698537099),(3,96718530091090677894176774),(5,59489240974911546821687636308655530022),(6,6491079259499060025380001061978122),(7,131957099790438),(8,8670938105125566800014),(9,136903694098512),(10,9187564045425673101426),(11,8892384613398050095120),(12,129207784562827),(13,16711401624),(14,1040451921050271775),(15,614091105789508485208031035408),(16,1058472920454586482),(18,1121528813870243889),(19,1058472920454709362),(20,8855495628301308387442),(21,1058466323385409683),(22,990912328974418034),(23,15975393834818532007958),(24,1687704),(25,1040455773166624950),(26,41376988307058975225972327074143584370),(27,9150666037732419289110),(28,15975132599651462725647),(29,96725207911555890246221862),(30,5050914273561038198118715313447026),(31,6715006701082532634638),(32,1085496716772876464),(33,968390482010407065),(37,1085496714423672977),(40,1121524415823773900),(42,34458333872123555715735578),(43,513441147537203238),(44,9187564032777866510481),(46,62675921330214),(47,15436529816),(48,8486213905323439611934),(50,513466986060308502),(51,72846451587902581387739250),(52,16644964534),(53,420),(55,747748124597220912397480476678),(58,8080642292017678835826),(60,1121528814138777807),(65,12148170866),(67,1121528812796190873),(71,2914837795464362057750),(72,986406526230118514),(78,963870386419859479),(83,8892389116447519326322),(85,9187519004480456212649),(86,4888602994786734606008783814975519),(87,8486470661086244921458),(89,98415552807026),(91,75264524660127114785833074),(92,1515697),(95,1121516718168154259),(96,120406926311558),(98,1918659564041710747663),(100,8120623152),(105,14698127515),(106,127008090284239),(110,616566985978863333128791556303),(118,9187519000632232583282),(127,8671014676762847412338),(128,183),(129,513458190034591775),(132,159),(135,16644964407),(137,1121528814205796521),(138,1466539),(139,1466523),(147,9187577556224219463794),(150,1400987),(153,8634067138824708964486),(154,8892389116448727556210),(155,477438189041344526),(170,995412629731557490),(171,8671010164368804855922),(172,1548459),(173,12013690994),(174,8523382168583600185458),(176,86322065752154),(177,120410080436338),(182,62129655562295),(187,120410617757835),(189,129207784546474),(190,4206132396423546994706),(191,7583555598),(194,113260302041103),(197,1360145918250639405),(200,129207314825355),(206,120960977100914),(212,7933032308978427805810),(213,5301854230),(214,1121520566727778418),(218,9187564028380088311922),(221,1121515066619011186),(232,75264524660127114853007474),(238,513472483685752870),(239,129206375235757),(242,129207784521867),(246,132506923581613),(247,124259243548786),(248,1085481322937450511),(252,1058466873409642653),(257,819742001720590366),(268,75264487744112722557075570),(269,117659958239258),(271,9187564043225575850098),(276,75264635128894884081246356),(287,124523824054851778977914920),(298,986403230916870298),(317,13824679962),(347,1080990366620844071),(355,16108044397),(378,1049459124130234482),(383,16107814943),(394,8892299034010014236811),(402,1085485721588998279),(406,8634058129426230091926),(414,9187514494833447780466),(422,413),(423,1504246261309030431),(438,75264155635162102235725938),(444,925752),(453,118211795902578),(457,120410953375858),(459,118211661160562),(460,120410684416114),(481,1540279456911376406),(495,12691900403601294032920),(499,119311441690777),(508,2080555022),(510,216193674915266574),(511,1017933926738837618),(513,9187564045424532250829),(527,986407080079573106),(539,7342531893376476957884493351698472),(541,129208120270962),(605,62129386946608),(608,1040455772025569414),(619,432),(624,124258908258418),(629,15436529703),(631,424),(632,491568),(634,136905641074802),(636,9150643533480057020530),(667,3449143),(678,1058472919313989746),(681,3547423),(694,1278013),(705,132505178595344),(724,3318105),(730,3481935),(744,1121523864993988761),(752,1058473471284396146),(753,416),(754,3449191),(755,1035927979517337616),(761,30788406132753),(766,75264155662188648540119154),(778,124259109585010),(783,1085496168627699916),(785,458769),(786,491576),(794,9187564043225643262066),(862,8670960626972531286130),(866,9150548930945954291766),(883,986407080079966322),(887,253969),(893,9187464955233519591538),(895,1058473471284658290),(905,927841589400092687),(914,116562259992721),(916,126454307012669),(930,1396182408629731366),(935,8892366588004559020166),(943,986407080079450226),(950,3481903),(956,458800),(968,16644489273),(969,1504245711217672223),(976,1085497266461343889),(977,3221479438),(982,14905239457773610254350),(991,216193674915266577),(995,11437233557518913028111),(1000,21475762236),(1006,118207768879242),(1007,13825720335),(1014,8523382166934332252302),(1018,1116992773749702686),(1023,3416427),(1030,16107307057),(1035,1017933926604423282),(1040,120410617782426),(1056,3210102802481504575502),(1057,13824679958),(1058,1085496717511073962),(1061,8338910223695174844530),(1063,1040449725517127830),(1073,9187537018878160076914),(1074,114363102478471),(1085,9187537021627811831922),(1096,1067469673812541582),(1102,1080993118353596618),(1109,1116992773749678110),(1120,1085496717980950733),(1136,1085496717980852429),(1139,1121523315976560841),(1140,136903761952921),(1143,968391028141899890),(1155,69823546729544850863652978),(1172,100066162507830),(1174,175929981108279),(1179,9187564044874642219212),(1186,1121523315305160857),(1190,136351656902713),(1205,8707921672962383143112),(1211,1040448076048335047),(1227,1117005969499996217),(1249,927827845169397776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x213c196838b07e1 0x1b540f883f90126 0x35416c83790c46 0x8e000810102ae) (w 0x2cc260861512ed 0x50a022c0010202 0x1bfc2a6808302f2 0x11400282dd1096)) (q (w 0x154c029800c800b 0x194436285910a82 0x40c1a684d707f2 0x7401186bb013a) (w 0xc4080801b129a 0x22006c6810002 0xc18e802b00ea 0xe41fc401b8002))) (q (q (w 0x17a00ec4d70ef2 0x80a006c00d0202 0x8e33b800100ae 0xae3418689029e) (w 0x1ac2006c1090019 0x426b81ab005e 0xe600080648063 0x3b41c9882106d9)) (q (w 0xce444e40458002 0xfa435e8135120e 0x421d81ad001a 0x7440148034808f) (w 0x10ec08081ad008e 0x64405940358002 0x10ec1c983ff0042 0x45c30a40478002)))) (q (q (q (w 0x2a43494049902e 0x43408029006e 0xb0a014c0470d76 0x10ec02488c1014e) (w 0x40401a80290002 0x107c0c887dc8053 0x400683e90726 0xde15f8218806b)) (q (w 0x1f7c36a81d907f9 0x1a02023c68109d6 0xd435d80470152 0x1c4c0bf40478052) (w 0x11e02386770d32 0x4a024c41903f1 0xc004886506be 0x11c18e800102c6))) (q (q (w 0x95409684928027 0x3447483ed0682 0x192405487be80a7 0x1aec0098687056e) (w 0xdc392880d006a 0x24432802900a6 0xc7400081630006 0xdc3928929008e)) (q (w 0x58c004886500a6 0x4023831d0006 0x12c0a140138052 0x23c4e140478bce) (w 0x91413685f3008e 0x340008049036a 0xd435d80a900f2 0x16a417583de808f))))) (q (q (q (q (w 0x171442083c3069e 0xbc16487ad0b72 0x1b443ef86af053e 0x405480470cda) (w 0x1e4280800d019a 0x6ec34080350d76 0x404009800d0002 0x364114402f8052)) (q (w 0x44c25e81430a16 0x77c029811502b2 0x23a42538317108a 0xbc3494035801a) (w 0x4e0808013006a 0x1db42c882470075 0x1e440ee86d4805f 0xa4349800109d6))) (q (q (w 0xf8c03340358026 0x644004875f016a 0x340008393015e 0x11e05480308077) (w 0xd401d80498d76 0x22ac030403b8052 0xa400980010076 0x160c432403b8d26)) (q (w 0x2a43c880090be6 0x418e81630006 0xaa00dc01b0d76 0xec014801b1156) (w 0x4043498013006a 0x2418d88628027 0x840f789450586 0x10ec00683e910f6)))) (q (q (q (w 0x14407f401b8002 0x6c01e80ab02f6 0x421d812709ea 0x13841be803e8053) (w 0xd5408a804d058a 0xcec1a0817b1122 0xa4473896b0586 0x49c27a801b0d76)) (q (w 0x400986810876 0xa617f86808037 0x1e8c1af804d0021 0x116c36a81d90976) (w 0x77c0a1826d0ba2 0xdc02183130376 0x34014800107d2 0xe2014c6810036))) (q (q (w 0x1aec34986d10152 0xde40a7802e8057 0x1a0c343834d09de 0x6c014802b0cee) (w 0x6e08080690906 0x560008015016d 0xa624181370da1 0x6ec01480590309)) (q (w 0x341f48087067a 0x4c00d80150002 0x4c00d80150092 0x7843d040298d26) (w 0x1bbc2548645005f 0x23bc00840358286 0x2c026804f0b06 0x179401a814f026e)))))) (q (q (q (q (q (w 0x54241806b0a6e 0x341f481bb010e 0x2e009801b0002 0x12a401780390c89) (w 0x9b413585f30286 0x100c05481b5048a 0xa4006800b0d76 0x4c000801b002a)) (q (w 0x1aba005c6810d26 0x8ec2be85b50f26 0x79c23885e1028a 0x13e427083050286) (w 0x2416283cd03ca 0x840f780930982 0x421d81ed004e 0x1aec05488428023))) (q (q (w 0x1a4c005801b0022 0x238400c80048023 0x10ec0f680110066 0x1600d80130002) (w 0x460a7817d0e89 0x27c0e781d30da2 0xc406486250a6e 0x436c825100d6)) (q (w 0x4e00580050d26 0x24c0d4836b0081 0x944064801d039a 0x1a4c000800d0db2) (w 0x2e009800b0036 0xaa009c0390da1 0x40434080050016 0x2fc0608044800b)))) (q (q (q (w 0x2e000800d0df6 0x34c00085fd0059 0x2a404886ba802b 0x5b436a40198126) (w 0x76221801b858e 0x862b6802509e1 0x1aec05481ab0d5e 0x3a005c01d0016)) (q (w 0x24da007c4430a02 0x405688e90c6a 0x6ac35780d3001a 0x5400c86bb001e) (w 0x2e000800b01a6 0x4cc0bb83390841 0xe4c05f83ff0166 0x40d6800d0df6))) (q (q (w 0x1b7439487d0801f 0x2a41a680390b22 0x2c21e800f0d76 0x34c00c8012802b) (w 0x4e0058001002a 0x20843a782f50c3d 0xe4c373800f02c2 0xfcc00686fb07d2)) (q (w 0x3e000843d035a 0x3c35d80dd008d 0x2c21e81ad0026 0x32005c0050002) (w 0x2c349400f8262 0x110c002801a8017 0x87c05c85d08027 0x562368001001a))))) (q (q (q (q (w 0x19a435680e50435 0x1aec05481ab0042 0x2e0058013002a 0x13402780170309) (w 0x2a4005800f07f2 0x4c23680150d76 0x314037400b800a 0x27c052824d048e)) (q (w 0x13ac01c818b00ba 0x13bc3b686d30da2 0x1a4c00580050002 0x1a4c087800b8d02) (w 0x265c3e380c8801f 0x14dc0d583f90d6e 0x37c13d401380d6 0x2c00080130032))) (q (q (w 0x3540ae83e6802b 0x560068001002a 0x56c1cc81550339 0x4325801f0fda) (w 0x94408140038006 0x13402780130006 0x5435d80a907f2 0x1a4c007800b0002)) (q (w 0x1abc00380548007 0x1b6406486d30d8e 0xd342c88013014a 0x1400180010016) (w 0x1bbc3214003877e 0x213c1cb8009064a 0xb641f183150fba 0x4006800301aa)))) (q (q (q (w 0x1e440814003801e 0x2c00080030d76 0x1f1c1fc40038d26 0x14dc0008010800f) (w 0x74c003809f0da2 0x944064892d039e 0x14dc1a685910db2 0x1a4c005800300d6)) (q (w 0x8fc28c84368003 0x53c0de81cf0ffe 0x178c1a68379028e 0x19dc01182030fea) (w 0x1434286891156 0x424080800b0002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h32 h48 h55 h59 h61 h62 h80 h95 h97 h112 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1271,Z2320,Z3823⟩,⟨(R u65 Z440 65),(R u95 Z1475 95),(R Z2699 u114 114),(R (R Z3972 u48 48) u112 112)⟩,⟨Z654,(R u98 Z1841 98),Z3071,Z654⟩,⟨(R u82 Z1012 82),Z2080,Z3579,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1328 82),(R (R Z2381 u112 112) u126 126),Z3873⟩,⟨Z525,(R u62 Z1520 62),(R u62 Z2767 62),(R (R Z4056 u48 48) u112 112)⟩,⟨(R (R Z749 u16 16) u31 31),Z1894,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z749 u16 16) u31 31)⟩,⟨(R u18 Z1077 18),(R Z2116 u97 97),Z3635,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1372 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3908⟩,⟨Z558,(R u98 Z1739 98),(R Z2908 u119 119),Z4120⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3432,(R u82 Z910 82)⟩,⟨(R u23 Z1135 23),(R Z2193 u59 59),Z3719,(R u23 Z1135 23)⟩⟩,⟨⟨Z330,Z1414,Z2654,Z3938⟩,⟨Z620,(R Z1794 u97 97),(R (R Z2964 u123 123) u125 125),Z4158⟩,⟨(R (R Z966 u81 81) u87 87),Z2014,Z3505,(R (R Z966 u81 81) u87 87)⟩,⟨Z1224,Z2252,Z3784,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1285 u81 81),(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨(R u65 Z449 65),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z3979⟩,⟨Z664,Z1868,(R (R Z3096 u59 59) u64 64),Z664⟩,⟨Z1032,Z2091,Z3594,Z1032⟩⟩,⟨⟨Z172,Z1337,(R u63 Z2399 63),Z3880⟩,⟨Z531,(R u127 (R u95 Z1595 95) 127),Z2783,Z4063⟩,⟨(R u95 Z762 95),(R Z1901 u97 97),Z3319,(R u95 Z762 95)⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3649,(R u18 Z1089 18)⟩⟩,⟨⟨Z275,Z1397,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z563,Z1763,Z2932,Z4127⟩,⟨(R u23 Z924 23),Z1959,Z3460,(R u23 Z924 23)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2200,Z3733,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z347 u87 87),Z1430,(R Z2671 u50 50),Z3949⟩,⟨Z630,(R u34 Z1802 34),Z2969,Z630⟩,⟨(R u18 Z972 18),Z2030,Z3536,(R u18 Z972 18)⟩,⟨Z1236,Z2259,Z3792,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),(R u62 Z2337 62),Z3837⟩,⟨(R Z510 u66 66),(R u32 Z1503 32),(R (R Z2748 u119 119) u125 125),Z4040⟩,⟨(R u80 Z712 80),Z1880,(R (R Z3119 u123 123) u128 128),(R u80 Z712 80)⟩,⟨(R Z1048 u17 17),Z2100,Z3614,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),Z1349,Z2488,Z3884⟩,⟨Z545,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2805 u114 114) u126 126),Z4108⟩,⟨(R u80 Z814 80),(R u34 Z1910 34),Z3325,(R u80 Z814 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3670,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z310 23),(R u32 Z1401 32),Z2623,Z3923⟩,⟨(R Z590 u16 16),Z1777,(R (R Z2938 u59 59) u61 61),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u23 Z936 23),(R Z1984 u55 55),Z3465,(R u23 Z936 23)⟩,⟨(R u23 Z1186 23),(R (R Z2219 u111 111) u123 123),Z3745,(R u23 Z1186 23)⟩⟩,⟨⟨Z406,Z1447,Z2680,Z3956⟩,⟨Z634,(R u98 Z1826 98),(R u62 Z2978 62),Z634⟩,⟨(R u18 Z983 18),Z2044,Z3543,(R u18 Z983 18)⟩,⟨Z1248,(R Z2275 u112 112),Z3800,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1305 18),Z2364,Z3860⟩,⟨Z518,(R u62 Z1510 62),(R u62 Z2755 62),Z4046⟩,⟨Z735,Z1887,(R u62 Z3195 62),Z735⟩,⟨(R (R Z1070 u81 81) u87 87),Z2109,Z3618,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3901⟩,⟨Z551,(R u34 Z1720 34),(R (R Z2883 u55 55) u64 64),Z4114⟩,⟨(R u18 Z890 18),(R u98 Z1936 98),Z3335,(R u18 Z890 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3688,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1407 32),(R (R Z2646 u119 119) u123 123),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u80 Z604 80),Z1789,(R (R Z2959 u123 123) u125 125),(R (R Z4139 u48 48) u112 112)⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z3491,Z952⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2226,Z3763,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),Z2691,Z3965⟩,⟨Z650,(R u98 Z1836 98),Z3001,Z650⟩,⟨(R u82 Z1000 82),(R Z2059 u112 112),Z3572,(R u82 Z1000 82)⟩,⟨(R Z1259 u17 17),(R Z2300 u61 61),Z3806,(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨(R u65 Z443 65),(R u95 Z1484 95),Z2700,Z3975⟩,⟨Z657,Z1850,(R (R Z3092 u59 59) u64 64),Z657⟩,⟨Z1023,(R Z2086 u33 33),Z3582,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),(R u63 Z2394 63),Z3874⟩,⟨Z528,Z1532,(R u62 Z2768 62),Z4059⟩,⟨(R u95 (R u80 Z753 80) 95),Z1898,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u95 (R u80 Z753 80) 95)⟩,⟨(R u18 Z1081 18),Z2117,Z3639,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1391 u123 123),Z2594,(R (R Z3909 u48 48) u112 112)⟩,⟨Z559,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2909 u119 119) u128 128),Z4121⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1948 98),Z3439,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u23 Z1141 23),(R Z2195 u59 59),Z3722,(R u23 Z1141 23)⟩⟩,⟨⟨Z333,Z1418,Z2655,Z3940⟩,⟨Z621,(R Z1795 u97 97),Z2965,Z4160⟩,⟨(R (R Z969 u81 81) u87 87),Z2017,Z3517,(R (R Z969 u81 81) u87 87)⟩,⟨Z1227,Z2253,Z3786,Z1227⟩⟩⟩,⟨⟨⟨Z88,(R Z1286 u81 81),(R (R Z2328 u111 111) u125 125),Z3832⟩,⟨(R u65 Z450 65),Z1500,(R (R Z2726 u55 55) u61 61),Z4034⟩,⟨Z665,(R Z1874 u33 33),Z3111,Z665⟩,⟨(R u23 Z1037 23),Z2093,Z3595,(R u23 Z1037 23)⟩⟩,⟨⟨(R Z191 u66 66),Z1341,(R u63 Z2401 63),Z3881⟩,⟨Z532,(R u127 (R u95 Z1598 95) 127),Z2789,Z4103⟩,⟨(R u80 Z804 80),(R Z1903 u97 97),Z3321,(R u80 Z804 80)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3651,(R u18 Z1094 18)⟩⟩,⟨⟨Z287,Z1398,(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨Z564,Z1766,(R (R Z2933 u59 59) u61 61),Z4128⟩,⟨Z926,Z1967,Z3462,Z926⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2205,Z3735,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z350 u87 87),Z1436,(R Z2673 u50 50),Z3951⟩,⟨Z631,(R u34 Z1810 34),(R u62 Z2971 62),Z631⟩,⟨(R u18 Z974 18),Z2040,Z3538,(R u18 Z974 18)⟩,⟨Z1239,Z2265,Z3793,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),(R u62 Z2339 62),Z3848⟩,⟨Z512,(R u62 (R u32 Z1504 32) 62),(R (R Z2750 u119 119) u125 125),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u80 Z713 80),Z1881,(R (R Z3120 u123 123) u128 128),(R u80 Z713 80)⟩,⟨Z1058,Z2102,Z3615,Z1058⟩⟩,⟨⟨(R u1 Z207 1),Z1355,Z2499,Z3885⟩,⟨Z546,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2859,Z4109⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u34 Z1911 34),Z3327,(R (R (R u80 Z826 80) u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3680,(R u82 Z1113 82)⟩⟩,⟨⟨(R u23 Z314 23),Z1402,(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z594,Z1778,Z2946,(R (R Z4136 u48 48) u112 112)⟩,⟨Z937,Z1991,Z3467,Z937⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z2221 u111 111) u123 123),Z3747,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u1 Z411 1),Z1452,Z2681,Z3957⟩,⟨Z637,(R u98 Z1827 98),(R Z2989 u50 50),Z637⟩,⟨(R u18 Z985 18),Z2047,Z3553,(R u18 Z985 18)⟩,⟨Z1251,Z2276,Z3801,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R (R Z2376 u112 112) u126 126),Z3861⟩,⟨Z519,(R u62 (R u32 Z1513 32) 62),Z2756,Z4048⟩,⟨(R Z746 u16 16),Z1888,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z746 u16 16)⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z2112 u97 97),Z3619,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),Z2525,Z3902⟩,⟨Z554,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2884 u55 55) u64 64),(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),Z3337,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1126,(R u98 Z2163 98),Z3697,Z1126⟩⟩,⟨⟨Z318,(R u32 Z1411 32),Z2647,Z3934⟩,⟨(R u80 Z609 80),Z1790,(R (R Z2960 u123 123) u125 125),Z4153⟩,⟨Z963,(R (R Z2009 u111 111) u119 119),Z3493,Z963⟩,⟨(R u23 Z1192 23),Z2231,Z3765,(R u23 Z1192 23)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),Z2692,Z3969⟩,⟨Z651,(R u98 Z1837 98),Z3007,Z651⟩,⟨(R u82 Z1007 82),(R Z2063 u112 112),Z3575,(R u82 Z1007 82)⟩,⟨(R Z1260 u17 17),(R Z2301 u61 61),Z3809,(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,(R Z2324 u111 111),Z3827⟩,⟨(R u65 Z446 65),(R u95 Z1485 95),(R (R Z2721 u55 55) u61 61),Z3976⟩,⟨Z659,Z1852,(R (R Z3093 u59 59) u64 64),Z659⟩,⟨(R u23 Z1025 23),(R Z2088 u33 33),Z3589,(R u23 Z1025 23)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R u63 Z2396 63),Z3875⟩,⟨Z529,Z1534,(R Z2776 u50 50),Z4060⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1899 u97 97),Z3317,(R u95 (R u80 Z756 80) 95)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3641,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2598,Z3912⟩,⟨Z560,Z1746,(R (R Z2910 u119 119) u128 128),Z4122⟩,⟨Z917,(R u98 Z1950 98),Z3445,Z917⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2196 u59 59),Z3724,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z341,Z1424,Z2656,Z3944⟩,⟨Z622,(R Z1796 u97 97),(R u62 Z2966 62),Z4163⟩,⟨Z970,Z2021,Z3521,Z970⟩,⟨(R (R Z1229 u87 87) u96 96),Z2257,Z3787,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1288,Z2329,Z3833⟩,⟨(R u65 Z452 65),(R u32 Z1501 32),Z2736,Z4038⟩,⟨(R Z695 u16 16),(R Z1875 u33 33),Z3112,(R Z695 u16 16)⟩,⟨(R u23 Z1038 23),Z2094,Z3596,(R u23 Z1038 23)⟩⟩,⟨⟨Z194,Z1343,(R u63 Z2402 63),Z3882⟩,⟨Z541,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2795,Z4104⟩,⟨(R u80 Z805 80),Z1905,Z3323,(R u80 Z805 80)⟩,⟨(R u18 Z1095 18),(R u98 Z2145 98),Z3665,(R u18 Z1095 18)⟩⟩,⟨⟨Z300,(R u32 Z1399 32),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z565,(R Z1768 u33 33),(R (R Z2934 u59 59) u61 61),Z4129⟩,⟨(R u23 Z934 23),(R Z1979 u55 55),Z3463,(R u23 Z934 23)⟩,⟨Z1182,Z2211,Z3738,Z1182⟩⟩,⟨⟨(R Z351 u87 87),Z1440,Z2678,(R (R Z3952 u48 48) u112 112)⟩,⟨Z632,(R u34 Z1811 34),(R u62 Z2972 62),Z632⟩,⟨(R u18 Z981 18),Z2041,Z3539,(R u18 Z981 18)⟩,⟨Z1242,Z2269,Z3794,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R Z2351 u48 48),Z3854⟩,⟨Z513,(R u62 Z1507 62),(R (R Z2752 u119 119) u125 125),Z4044⟩,⟨Z722,Z1882,(R Z3121 u123 123),Z722⟩,⟨Z1059,Z2103,Z3616,Z1059⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3886⟩,⟨Z547,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2880 u55 55) u64 64),Z4110⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u34 Z1922 34),Z3328,(R (R (R u80 Z827 80) u96 96) u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3684,(R u82 Z1115 82)⟩⟩,⟨⟨Z315,Z1404,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨(R u80 Z597 80),Z1779,Z2947,(R (R Z4137 u48 48) u112 112)⟩,⟨(R Z941 u17 17),(R (R Z2005 u111 111) u119 119),Z3488,(R Z941 u17 17)⟩,⟨(R u23 Z1189 23),(R (R Z2222 u111 111) u123 123),Z3756,(R u23 Z1189 23)⟩⟩,⟨⟨(R u1 Z417 1),Z1453,Z2682,Z3959⟩,⟨Z638,(R u98 Z1828 98),Z2994,Z638⟩,⟨(R u82 Z997 82),Z2053,Z3559,(R u82 Z997 82)⟩,⟨Z1254,(R Z2297 u61 61),Z3803,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1322 82),(R (R Z2378 u112 112) u126 126),Z3866⟩,⟨Z522,(R u62 (R u32 Z1515 32) 62),Z2757,Z4053⟩,⟨(R (R Z747 u16 16) u31 31),Z1892,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2114 u97 97),Z3620,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1368 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3906⟩,⟨Z556,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4118⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3339,(R u82 Z906 82)⟩,⟨(R u23 Z1130 23),Z2166,Z3704,(R u23 Z1130 23)⟩⟩,⟨⟨(R u23 Z319 23),(R u32 Z1412 32),Z2652,Z3935⟩,⟨Z615,Z1791,(R (R Z2961 u123 123) u125 125),Z4154⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z2010 u111 111) u119 119),Z3495,(R (R Z964 u81 81) u87 87)⟩,⟨(R u32 Z1197 32),Z2233,Z3773,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),(R Z2696 u114 114),Z3970⟩,⟨Z652,(R u98 Z1839 98),(R (R Z3016 u114 114) u126 126),Z652⟩,⟨(R u82 Z1009 82),Z2064,Z3577,(R u82 Z1009 82)⟩,⟨Z1265,(R Z2302 u61 61),Z3813,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1282 u81 81),(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨(R u65 Z447 65),(R u95 Z1487 95),(R (R Z2722 u55 55) u61 61),Z3977⟩,⟨Z663,Z1866,(R (R Z3094 u59 59) u64 64),Z663⟩,⟨(R u23 Z1027 23),(R Z2089 u33 33),Z3591,(R u23 Z1027 23)⟩⟩,⟨⟨Z139,(R u82 Z1334 82),(R u63 Z2398 63),Z3879⟩,⟨Z530,(R u127 (R u95 Z1592 95) 127),Z2782,Z4061⟩,⟨(R u95 (R u80 Z758 80) 95),(R Z1900 u97 97),Z3318,(R u95 (R u80 Z758 80) 95)⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3644,(R u18 Z1087 18)⟩⟩,⟨⟨Z244,(R u32 Z1395 32),Z2610,Z3913⟩,⟨Z561,Z1752,Z2912,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u23 Z922 23),Z1958,Z3452,(R u23 Z922 23)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2198,Z3730,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z344,Z1429,(R Z2670 u50 50),Z3945⟩,⟨Z628,(R u34 Z1801 34),Z2968,Z628⟩,⟨(R u18 Z971 18),Z2027,Z3524,(R u18 Z971 18)⟩,⟨Z1235,Z2258,Z3789,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),(R u62 Z2335 62),Z3835⟩,⟨(R Z506 u66 66),(R u32 Z1502 32),(R (R Z2747 u119 119) u125 125),Z4039⟩,⟨(R u80 Z701 80),(R Z1877 u33 33),(R (R Z3118 u123 123) u128 128),(R u80 Z701 80)⟩,⟨(R u23 Z1039 23),Z2096,Z3613,(R u23 Z1039 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1344,(R Z2404 u48 48),Z3883⟩,⟨Z542,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2804 u114 114) u126 126),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u80 Z808 80),(R u34 Z1906 34),Z3324,(R u80 Z808 80)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3668,(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 Z308 23),(R u32 Z1400 32),(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R Z588 u16 16),(R Z1769 u33 33),(R (R Z2935 u59 59) u61 61),Z4131⟩,⟨(R u23 Z935 23),(R Z1983 u55 55),Z3464,(R u23 Z935 23)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z2217 u111 111) u123 123),Z3739,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨Z402,(R Z1441 u96 96),Z2679,Z3955⟩,⟨Z633,(R u34 Z1813 34),(R u62 Z2977 62),Z633⟩,⟨(R u18 Z982 18),Z2043,Z3540,(R u18 Z982 18)⟩,⟨Z1247,(R Z2271 u112 112),Z3799,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),Z2362,Z3858⟩,⟨Z515,(R u62 Z1509 62),Z2753,Z4045⟩,⟨Z724,Z1886,(R (R Z3122 u123 123) u128 128),Z724⟩,⟨Z1069,Z2106,Z3617,Z1069⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3897⟩,⟨Z548,(R u34 Z1719 34),(R (R Z2881 u55 55) u64 64),Z4112⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R u98 Z1932 98),Z3333,(R (R (R u80 Z828 80) u96 96) u112 112)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3686,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1406 32),(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨(R u80 Z598 80),Z1780,Z2958,(R (R Z4138 u48 48) u112 112)⟩,⟨Z951,(R Z2006 u111 111),Z3489,Z951⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2223,Z3757,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨(R u1 Z420 1),Z1455,Z2690,Z3964⟩,⟨Z643,(R u98 Z1829 98),Z2995,Z643⟩,⟨(R u82 Z998 82),Z2056,Z3560,(R u82 Z998 82)⟩,⟨(R Z1256 u17 17),(R Z2299 u61 61),Z3805,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R (R Z2379 u112 112) u126 126),Z3868⟩,⟨Z524,(R u62 (R u32 Z1516 32) 62),(R u62 Z2762 62),Z4055⟩,⟨(R (R Z748 u16 16) u31 31),Z1893,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z748 u16 16) u31 31)⟩,⟨Z1076,(R Z2115 u97 97),Z3632,Z1076⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3907⟩,⟨Z557,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4119⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3341,(R u82 Z907 82)⟩,⟨(R u23 Z1132 23),Z2170,Z3706,(R u23 Z1132 23)⟩⟩,⟨⟨(R u23 Z320 23),(R u32 Z1413 32),Z2653,Z3936⟩,⟨Z618,Z1792,(R Z2963 u125 125),Z4156⟩,⟨(R (R Z965 u81 81) u87 87),Z2011,Z3496,(R (R Z965 u81 81) u87 87)⟩,⟨(R u32 Z1200 32),(R Z2249 u48 48),Z3774,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1473 u31 31) u61 61),(R Z2697 u114 114),Z3971⟩,⟨Z653,(R u98 Z1840 98),(R (R Z3017 u114 114) u126 126),Z653⟩,⟨(R u82 Z1011 82),Z2076,Z3578,(R u82 Z1011 82)⟩,⟨Z1268,Z2307,Z3816,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
