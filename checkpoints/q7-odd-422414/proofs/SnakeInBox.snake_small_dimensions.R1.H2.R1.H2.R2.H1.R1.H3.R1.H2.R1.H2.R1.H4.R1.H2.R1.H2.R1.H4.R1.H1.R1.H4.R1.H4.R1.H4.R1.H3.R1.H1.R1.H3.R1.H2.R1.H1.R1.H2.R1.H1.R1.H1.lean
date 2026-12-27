import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617260679318) (lf 1121530463204868280) (lf 141838208024582)) (node (lf 99516339658901) (lf 7047028807) (lf 3318163) (lf 99516339658901)) (node (lf 86871888822416) (lf 14228807826) (lf 136350046027806) (lf 86871888822416)) (node (lf 1360113478899417126) (lf 15571148966) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 900812294652502150) (lf 136901614280857) (lf 3547567) (lf 900812294652502150)) (node (lf 118207768879251) (lf 7315529805) (lf 3457393) (lf 118207768879251)) (node (lf 127005875314855) (lf 119311441649815) (lf 1687630) (lf 127005875314855)) (node (lf 7583703081) (lf 1117024664621465768) (lf 7583703081) (lf 7583703081))) (node (node (lf 918828891648401546) (lf 12685058205) (lf 3162419) (lf 918828891648401546)) (node (lf 7896026205551489900678) (lf 114363102478534) (lf 3383707) (lf 7896026205551489900678)) (node (lf 12416589993) (lf 136903762043081) (lf 12416589993) (lf 12416589993)) (node (lf 12282405043) (lf 13577380161132188991536) (lf 12282405043) (lf 12282405043))) (node (node (lf 1812127763) (lf 12027664488512367419398) (lf 3293511) (lf 1812127763)) (node (lf 711654513434574986) (lf 16174948559) (lf 86871619387416) (lf 711654513434574986)) (node (lf 7315234859) (lf 778271) (lf 7315234859) (lf 7315234859)) (node (lf 16443220149) (lf 1675405039931916340) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 9799024774) (lf 3825655849) (lf 1056889) (lf 9799024774)) (node (lf 47830433718291) (lf 15638012103) (lf 3424615) (lf 47830433718291)) (node (lf 1482921) (lf 14832804051) (lf 131953073193006) (lf 1482921)) (node (lf 97318524510375) (lf 62129454243881) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 5033287691) (lf 1116994424628641944) (lf 3473695) (lf 5033287691)) (node (lf 118209782161559) (lf 14832771277) (lf 3424627) (lf 118209782161559)) (node (lf 127005875298439) (lf 118761685827734) (lf 1753174) (lf 127005875298439)) (node (lf 97318524493969) (lf 7315677227) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 43432789811215) (lf 175930450870320) (lf 3473719) (lf 43432789811215)) (node (lf 12416393367) (lf 13893189830) (lf 3506559) (lf 12416393367)) (node (lf 15637749897) (lf 16711885001) (lf 15637749897) (lf 15637749897)) (node (lf 100067639189650) (lf 132506789224625) (lf 100067639189650) (lf 100067639189650))) (node (node (lf 10134659219) (lf 127007486189767) (lf 3440975) (lf 10134659219)) (node (lf 1288081172555055118) (lf 132505178579089) (lf 126454038577176) (lf 1288081172555055118)) (node (lf 11879686315) (lf 1810649) (lf 11879686315) (lf 11879686315)) (node (lf 31339772698647) (lf 2039929) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 4764852231) (lf 8120639541) (lf 3195139) (lf 4764852231)) (node (lf 30238650327059) (lf 15638143177) (lf 3342697) (lf 30238650327059)) (node (lf 56628003282983) (lf 16443416725) (lf 126456051843126) (lf 56628003282983)) (node (lf 11812593830) (lf 136905372803303) (lf 11812593830) (lf 11812593830))) (node (node (lf 11476885643) (lf 12013887643) (lf 3260709) (lf 11476885643)) (node (lf 100615985488007) (lf 15906480269) (lf 3375481) (lf 100615985488007)) (node (lf 1035927981531652230) (lf 66526426882121) (lf 136355548954736) (lf 1035927981531652230)) (node (lf 132503030800529) (lf 199018181902378) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 25840603750407) (lf 1745097) (lf 3375425) (lf 25840603750407)) (node (lf 7969822186296669536392) (lf 62127843385361) (lf 95667175669776) (lf 7969822186296669536392)) (node (lf 1342097980676988938) (lf 1558297154291384394) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 4094107701) (lf 132506722107568) (lf 4094107701) (lf 4094107701))) (node (node (lf 12013723795) (lf 118211393151111) (lf 3359063) (lf 12013723795)) (node (lf 1302685) (lf 8855378520966094717072) (lf 126454307012636) (lf 1302685)) (node (lf 11879686285) (lf 1892455) (lf 11879686285) (lf 11879686285)) (node (lf 101717107957927) (lf 13872528070709319761976) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208417415) (lf 101717107974297) (lf 3350935) (lf 11208417415)) (node (lf 47832447049751) (lf 113813212455051) (lf 3244397) (lf 47832447049751)) (node (lf 56628540137479) (lf 12617996333166656798742) (lf 117661569302606) (lf 56628540137479)) (node (lf 3288719401) (lf 136905372803273) (lf 3288719401) (lf 3288719401))) (node (node (lf 95117487743115) (lf 103366039781530) (lf 3309867) (lf 95117487743115)) (node (lf 6715326495144419672198) (lf 12322848423588720623630) (lf 3187075) (lf 6715326495144419672198)) (node (lf 7046897705) (lf 136903762043093) (lf 7046897705) (lf 7046897705)) (node (lf 3691421747) (lf 16108069036) (lf 3691421747) (lf 3691421747))) (node (node (lf 11879456909) (lf 56630687899719) (lf 3547567) (lf 11879456909)) (node (lf 2080595987) (lf 114912858316945) (lf 126453501706256) (lf 2080595987)) (node (lf 11745452171) (lf 14832738461) (lf 11745452171) (lf 11745452171)) (node (lf 16443154611) (lf 203416228479026) (lf 16443154611) (lf 16443154611))) (node (node (lf 7748434236364146507923) (lf 1035941177416278150) (lf 3490135) (lf 7748434236364146507923)) (node (lf 10537345169) (lf 5839151123) (lf 113260301500446) (lf 10537345169)) (node (lf 26941189349415) (lf 1612345848116068390) (lf 26941189349415) (lf 26941189349415)) (node (lf 828762948696850582) (lf 136905574121656) (lf 828762948696850582) (lf 828762948696850582))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 1056863) (lf 1138823)) (node (lf 954848893111279762) (lf 7047094345) (lf 3514795) (lf 954848893111279762)) (node (lf 368681) (lf 14363025554) (lf 1294366) (lf 368681)) (node (lf 1360113478899417102) (lf 15503769766) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 1138699) (lf 136901614182553) (lf 3383707) (lf 1138699)) (node (lf 118208171548823) (lf 14027432139) (lf 3482023) (lf 118208171548823)) (node (lf 100617059360903) (lf 118211661586583) (lf 126458199326806) (lf 100617059360903)) (node (lf 7583703057) (lf 1080992019110232232) (lf 7583703057) (lf 7583703057))) (node (node (lf 918828892453707914) (lf 12684992669) (lf 3277107) (lf 918828892453707914)) (node (lf 7896026205551422750854) (lf 114363102478534) (lf 3408255) (lf 7896026205551422750854)) (node (lf 15637815465) (lf 136903762043033) (lf 15637815465) (lf 15637815465)) (node (lf 100617462112403) (lf 13577380161132188794928) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 3422740499) (lf 12027736546106405347334) (lf 3342663) (lf 3422740499)) (node (lf 8117414155484147122316) (lf 14027448465) (lf 100065759117336) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 6376054863) (lf 4094042157) (lf 4094042157)) (node (lf 16443154581) (lf 136905641074869) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 1105927) (lf 3825655833) (lf 1056881) (lf 1105927)) (node (lf 30238650343447) (lf 13490512009) (lf 3457383) (lf 30238650343447)) (node (lf 1482925) (lf 16443416787) (lf 1425454) (lf 1482925)) (node (lf 96768768688294) (lf 66527500754985) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 2885902347) (lf 1116994424494424216) (lf 3490079) (lf 2885902347)) (node (lf 100615985488019) (lf 15906513101) (lf 3506547) (lf 100615985488019)) (node (lf 819750800968704134) (lf 118211594469526) (lf 131956831289446) (lf 819750800968704134)) (node (lf 132503030849705) (lf 199018853187658) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 43433863553039) (lf 175930450837552) (lf 3522871) (lf 43433863553039)) (node (lf 14563877015) (lf 1712209) (lf 3539327) (lf 14563877015)) (node (lf 1400875) (lf 16711884953) (lf 1400875) (lf 1400875)) (node (lf 1482805) (lf 132506990739664) (lf 1482805) (lf 1482805))) (node (node (lf 12013707411) (lf 113812943986823) (lf 3457359) (lf 12013707411)) (node (lf 1288081172555022350) (lf 16174948553) (lf 131951596797976) (lf 1288081172555022350)) (node (lf 12684992683) (lf 1777873) (lf 12684992683) (lf 12684992683)) (node (lf 1396146674501828646) (lf 66528305946681) (lf 1396146674501828646) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 3825541145) (lf 3260675) (lf 2617434119)) (node (lf 47830836371475) (lf 14564270217) (lf 3391851) (lf 47830836371475)) (node (lf 56628540153895) (lf 1761367) (lf 131953610063926) (lf 56628540153895)) (node (lf 11745444006) (lf 132506789404873) (lf 11745444006) (lf 11745444006))) (node (node (lf 13624369291) (lf 1466539) (lf 3309861) (lf 13624369291)) (node (lf 118208171532423) (lf 8707854109071898132620) (lf 3424633) (lf 118208171532423)) (node (lf 1384489) (lf 66526426882073) (lf 1966192) (lf 1384489)) (node (lf 797232803100295312) (lf 1941613) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 43432789794823) (lf 1745101) (lf 3440961) (lf 43432789794823)) (node (lf 1269787) (lf 12396576851988690042896) (lf 100065222246416) (lf 1269787)) (node (lf 11745468587) (lf 1558297153620230170) (lf 11745468587) (lf 11745468587)) (node (lf 7852236853) (lf 203417436569682) (lf 7852236853) (lf 7852236853))) (node (node (lf 14161207443) (lf 127007486173319) (lf 3408215) (lf 14161207443)) (node (lf 10671562897) (lf 1728595) (lf 131951865233436) (lf 10671562897)) (node (lf 15906250925) (lf 56631493189671) (lf 15906250925) (lf 15906250925)) (node (lf 101717107957911) (lf 136905641238745) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 13355901063) (lf 136901614297269) (lf 3449251) (lf 13355901063)) (node (lf 84023517546404981246148614) (lf 13691871370) (lf 3342701) (lf 84023517546404981246148614)) (node (lf 100617059377319) (lf 12617996332616565440534) (lf 126457662455886) (lf 100617059377319)) (node (lf 3288719377) (lf 136905372803241) (lf 3288719377) (lf 3288719377))) (node (node (lf 112709673787531) (lf 1548349) (lf 3457327) (lf 112709673787531)) (node (lf 7895918115861830975622) (lf 12322848423588720590862) (lf 3219847) (lf 7895918115861830975622)) (node (lf 11879653543) (lf 14564384969) (lf 11879653543) (lf 11879653543)) (node (lf 3557187603) (lf 15906472108) (lf 3557187603) (lf 3557187603))) (node (node (lf 14027202705) (lf 56630687948871) (lf 3195205) (lf 14027202705)) (node (lf 2080595979) (lf 14027448521) (lf 131951059927056) (lf 2080595979)) (node (lf 95669055742090) (lf 121510263619740) (lf 95669055742090) (lf 95669055742090)) (node (lf 12685090997) (lf 2007157) (lf 12685090997) (lf 12685090997))) (node (node (lf 99516071190675) (lf 1035945575462789254) (lf 3539287) (lf 99516071190675)) (node (lf 1286297) (lf 118211795902611) (lf 117658348077086) (lf 1286297)) (node (lf 26941189349391) (lf 1612345298024710182) (lf 26941189349391) (lf 26941189349391)) (node (lf 101167352135846) (lf 136905573990584) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 3825655861) (lf 25636634718) (lf 1204359)) (node (lf 954862087519248530) (lf 14027399367) (lf 3359079) (lf 954862087519248530)) (node (lf 160532187676712) (lf 7852433491) (lf 117659421818926) (lf 160532187676712)) (node (lf 1360113478899384334) (lf 1908841) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 1812062219) (lf 833265998702641304) (lf 3211543) (lf 1812062219)) (node (lf 100615582834823) (lf 14832738507) (lf 3359091) (lf 100615582834823)) (node (lf 127005875364007) (lf 118761685926086) (lf 131955757547606) (lf 127005875364007)) (node (lf 97318524526737) (lf 1117020816129196200) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 918828892453732493) (lf 103915929829532) (lf 3359031) (lf 918828892453732493)) (node (lf 1253401) (lf 13960339658) (lf 3441023) (lf 1253401)) (node (lf 12416524425) (lf 16711885013) (lf 12416524425) (lf 12416524425)) (node (lf 12148170899) (lf 13577380161131920359472) (lf 12148170899) (lf 12148170899))) (node (node (lf 5570224147) (lf 12027736550504451858438) (lf 3359055) (lf 5570224147)) (node (lf 17044242358287) (lf 132505178595473) (lf 113259898847256) (lf 17044242358287)) (node (lf 7315267629) (lf 6376054815) (lf 7315267629) (lf 7315267629)) (node (lf 9002857885867424759956) (lf 16645005524) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1543626759) (lf 8120639543) (lf 3162371) (lf 1543626759)) (node (lf 47830836387863) (lf 14564335817) (lf 3506535) (lf 47830836387863)) (node (lf 12081004712) (lf 16443449557) (lf 113261912113206) (lf 12081004712)) (node (lf 96768768688294) (lf 13282196222757367775272) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 5033385995) (lf 1548467) (lf 3522847) (lf 5033385995)) (node (lf 118208171532435) (lf 15906611405) (lf 3309941) (lf 118208171532435)) (node (lf 1035923583082487942) (lf 1777753) (lf 136354877866086) (lf 1035923583082487942)) (node (lf 132503030849681) (lf 199018853187626) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 25840603750411) (lf 178126521466952) (lf 3277117) (lf 25840603750411)) (node (lf 14563877013) (lf 62127843434513) (lf 83572547584016) (lf 14563877013)) (node (lf 3154485291) (lf 136903761928345) (lf 3154485291) (lf 3154485291)) (node (lf 4094074931) (lf 132506990739632) (lf 4094074931) (lf 4094074931))) (node (node (lf 14161191059) (lf 127008023060679) (lf 3490127) (lf 14161191059)) (node (lf 10671571094) (lf 132505178546321) (lf 136349643374616) (lf 10671571094)) (node (lf 15906218155) (lf 14765719760) (lf 15906218155) (lf 15906218155)) (node (lf 1396146674501730326) (lf 13872528070710125199448) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 4764917767) (lf 8120639529) (lf 3293443) (lf 4764917767)) (node (lf 30238650327047) (lf 1663051) (lf 3457387) (lf 30238650327047)) (node (lf 56628540203047) (lf 12617996333166656897094) (lf 136351656640566) (lf 56628540203047)) (node (lf 1450033) (lf 132506789404841) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 1466523) (lf 3326245) (lf 13624500363)) (node (lf 118209782210711) (lf 1695823) (lf 3449251) (lf 118209782210711)) (node (lf 3825541159) (lf 66526426865689) (lf 2031736) (lf 3825541159)) (node (lf 1080961228892078224) (lf 1639371844329504812) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 43433863667727) (lf 14228750536) (lf 3473729) (lf 43433863667727)) (node (lf 17044376608787) (lf 14027448525) (lf 113259361976336) (lf 17044376608787)) (node (lf 96218878664843) (lf 1810525) (lf 96218878664843) (lf 96218878664843)) (node (lf 12416622771) (lf 203417436569650) (lf 12416622771) (lf 12416622771))) (node (node (lf 14161240211) (lf 127008023044231) (lf 3424599) (lf 14161240211)) (node (lf 1302681) (lf 5704933395) (lf 1277980) (lf 1302681)) (node (lf 15906349229) (lf 1612345848116297798) (lf 15906349229) (lf 15906349229)) (node (lf 101717107859607) (lf 136904835801273) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 13356032135) (lf 136901614297257) (lf 3482023) (lf 13356032135)) (node (lf 87421443301523) (lf 1679437) (lf 3285391) (lf 87421443301523)) (node (lf 127005338443943) (lf 119311441748167) (lf 131955220676686) (lf 127005338443943)) (node (lf 7583703087) (lf 136904835670185) (lf 7583703087) (lf 7583703087))) (node (node (lf 95118293049483) (lf 4094074909) (lf 3506479) (lf 95118293049483)) (node (lf 7896026205551489900690) (lf 12322848423038629232654) (lf 3416479) (lf 7896026205551489900690)) (node (lf 12416524455) (lf 16711885015) (lf 12416524455) (lf 12416524455)) (node (lf 3691405331) (lf 1974385) (lf 3691405331) (lf 3691405331))) (node (node (lf 936845489248239752) (lf 47834057990151) (lf 3227973) (lf 936845489248239752)) (node (lf 10671579283) (lf 132505178595529) (lf 136349106503696) (lf 10671579283)) (node (lf 1417261) (lf 778327) (lf 1417261) (lf 1417261)) (node (lf 12416622741) (lf 8121131093) (lf 12416622741) (lf 12416622741))) (node (node (lf 117108257235091) (lf 5436416071) (lf 3391835) (lf 117108257235091)) (node (lf 1286289) (lf 14363033811) (lf 126454441230366) (lf 1286289)) (node (lf 26941189316623) (lf 128108608413863) (lf 26941189316623) (lf 26941189316623)) (node (lf 101167352135830) (lf 1121530463204868280) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1204363) (lf 66524279136309) (lf 8658034801) (lf 1204363)) (node (lf 1237015) (lf 14564270279) (lf 3408231) (lf 1237015)) (node (lf 1417385) (lf 14564368595) (lf 126455514972206) (lf 1417385)) (node (lf 1360112928808026126) (lf 66528037642343) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 2885804043) (lf 1116994424628740248) (lf 3440927) (lf 2885804043)) (node (lf 118207768879239) (lf 15906480331) (lf 3391859) (lf 118207768879239)) (node (lf 127005338427527) (lf 118761685926038) (lf 136353804124246) (lf 127005338427527)) (node (lf 132503030849709) (lf 1117024664621220008) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 25840603766799) (lf 175930450870328) (lf 3424567) (lf 25840603766799)) (node (lf 48932092846103) (lf 13960339654) (lf 3473791) (lf 48932092846103)) (node (lf 15637881001) (lf 136903762026649) (lf 15637881001) (lf 15637881001)) (node (lf 12282388627) (lf 132507057856689) (lf 12282388627) (lf 12282388627))) (node (node (lf 3422773267) (lf 118211393167559) (lf 3408207) (lf 3422773267)) (node (lf 1288081172555055126) (lf 16174948557) (lf 117657945423896) (lf 1288081172555055126)) (node (lf 7315365933) (lf 6375989279) (lf 7315365933) (lf 7315365933)) (node (lf 1499191) (lf 16443408564) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 3825639449) (lf 3187075) (lf 2617368583)) (node (lf 47832447000599) (lf 15638077641) (lf 3309929) (lf 47832447000599)) (node (lf 1368103) (lf 16443482325) (lf 117659958689846) (lf 1368103)) (node (lf 11812593834) (lf 13282196226605859799080) (lf 11812593834) (lf 11812593834))) (node (node (lf 11476770955) (lf 1548459) (lf 3178789) (lf 11476770955)) (node (lf 118209782145171) (lf 14832738445) (lf 3252619) (lf 118209782145171)) (node (lf 1035927981128999046) (lf 66526426882133) (lf 1884262) (lf 1035927981128999046)) (node (lf 132503030833297) (lf 199018852991018) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 43432789794827) (lf 1679561) (lf 3350935) (lf 43432789794827)) (node (lf 14564139161) (lf 62127843418129) (lf 86871082516496) (lf 14564139161)) (node (lf 3154468875) (lf 9150562459341049888920) (lf 3154468875) (lf 3154468875)) (node (lf 7852171315) (lf 132506990543024) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403111059) (lf 127008023109831) (lf 3244369) (lf 10403111059)) (node (lf 10671595673) (lf 16174948497) (lf 1245208) (lf 10671595673)) (node (lf 12685025453) (lf 843875) (lf 12685025453) (lf 12685025453)) (node (lf 1396146124410372118) (lf 13872528070710125199416) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 13355786375) (lf 8120639513) (lf 3326211) (lf 13355786375)) (node (lf 47830836371463) (lf 647243) (lf 3178861) (lf 47830836371463)) (node (lf 56628003266567) (lf 12617996333166656897046) (lf 1490998) (lf 56628003266567)) (node (lf 3288719405) (lf 136904835915945) (lf 3288719405) (lf 3288719405))) (node (node (lf 909820593553113227) (lf 1400987) (lf 3162411) (lf 909820593553113227)) (node (lf 118209782145159) (lf 12322848423588720623686) (lf 3539321) (lf 118209782145159)) (node (lf 7046832169) (lf 14564384981) (lf 7046832169) (lf 7046832169)) (node (lf 1466419) (lf 132507057627309) (lf 1466419) (lf 1466419))) (node (node (lf 1187857) (lf 1630279) (lf 3522881) (lf 1187857)) (node (lf 2080612379) (lf 132505178595533) (lf 117657408552976) (lf 2080612379)) (node (lf 11611234443) (lf 14832803997) (lf 11611234443) (lf 11611234443)) (node (lf 12148170901) (lf 203417436438578) (lf 12148170901) (lf 12148170901))) (node (node (lf 14161436819) (lf 963883583378350214) (lf 3473751) (lf 14161436819)) (node (lf 1302673) (lf 712787) (lf 100066161770526) (lf 1302673)) (node (lf 1433647) (lf 1612345848116297766) (lf 1433647) (lf 1433647)) (node (lf 100617327796375) (lf 136905574121688) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 84122371432583) (lf 136901614297241) (lf 3514795) (lf 84122371432583)) (node (lf 100615582834835) (lf 7315497035) (lf 3375473) (lf 100615582834835)) (node (lf 100616656707719) (lf 119311441748119) (lf 136353267253326) (lf 100616656707719)) (node (lf 7583703085) (lf 1117024664621465800) (lf 7583703085) (lf 7583703085))) (node (node (lf 774704907479523466) (lf 1423171020843745308) (lf 3522863) (lf 774704907479523466)) (node (lf 7896026202252887867526) (lf 114912858300615) (lf 3359103) (lf 7896026202252887867526)) (node (lf 15637749927) (lf 14564384921) (lf 15637749927) (lf 15637749927)) (node (lf 1378131176279400466) (lf 62129722695729) (lf 1378131176279400466) (lf 1378131176279400466))) (node (node (lf 1204243) (lf 56630151012359) (lf 3211591) (lf 1204243)) (node (lf 10671579275) (lf 114912858284177) (lf 1179664) (lf 10671579275)) (node (lf 4094009387) (lf 778319) (lf 4094009387) (lf 4094009387)) (node (lf 16443187381) (lf 8121131061) (lf 16443187381) (lf 16443187381))) (node (node (lf 99516339626131) (lf 5973286983) (lf 3490139) (lf 99516339626131)) (node (lf 1253521) (lf 117661972979858) (lf 131951999451166) (lf 1253521)) (node (lf 25841409253391) (lf 15571148998) (lf 25841409253391) (lf 25841409253391)) (node (lf 101167352037526) (lf 136904768684216) (lf 101167352037526) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13460d1819d09a1 0xb1229bc28d04a9 0xdd229cc2c9050a 0x1304242453b84ae) (w 0x114229ec451090b 0x108422b453f8982 0x12ce25a84b288af 0x68c125454188a6)) (q (w 0xfb61c383ec8a87 0x108e21184bf0809 0xdec2a2c41d0915 0x152609f83a68a8f) (w 0xb1c29bc2a30a6d 0x12fc260849e8a97 0xb6416f82548a9b 0x153e210842c85bf))) (q (q (w 0x92a2a8c1150301 0x13242024553833a 0x101421084ca8993 0x128c214442d885a) (w 0x152c16445558876 0x155e17182c68a97 0x3b2220c4b90881 0xe441e64559816a)) (q (w 0x1576257845c8ab7 0x11aa2afc34307fd 0x120c236446b8946 0x106e20d844688db) (w 0x1012223c35d0a51 0x107421d44c5898a 0x158e16a82548ac3 0x7b422884c10889)))) (q (q (q (w 0x11d625a8474888b 0x159618c8427884e 0x131a238c4c108e1 0x10ee202843b0946) (w 0x108421f4567830a 0x107e20f842a8843 0x10d2215c34307f5 0x3b220cc1050832)) (q (w 0x1304232443581be 0x119625e847c887f 0xe44299447388e6 0xb84299447d8a5e) (w 0x15ae23584288ad3 0x15b629283910a45 0xde42b7c54508ed 0x15962b280ea8ae3))) (q (q (w 0x13ea2b9c4b508d1 0x64a2bac36106ba 0x9ec01a8577824a 0x12fa2bcc2c7058a) (w 0x12fe20282490a7e 0x63a042c1d70109 0x155407541d782b2 0xbec193453f830a)) (q (w 0xf3414783a48aab 0x10b4075457b879e 0x15fe0e381fc8afb 0xb1a2c0c41d0941) (w 0x424113458384e6 0x66c12542278452 0x12a625a84a88453 0x6ca252c4c10949))))) (q (q (q (q (w 0x12c41f844c18282 0x10bc25c840c8b0b 0x53c2c3c1050002 0x12f42534589829a) (w 0x103c2068000894f 0x103e142827a881b 0xb122c5c01b058d 0x13b2207c2c9081e)) (q (w 0x9522c6c20b041a 0x21c076458f85ba 0x164e08a837a8b23 0xfc2224c41d0891) (w 0x107422a4595870e 0x128c24a441d8942 0x5ac0b7818e88ab 0x125609d818e82d7))) (q (q (w 0x124a224c4490915 0xb74163448b897a 0x12861c283748927 0x150a251c2e106d9) (w 0x66c26d44bd8806 0x5dc0ce85098a12 0x134626885088a87 0x127a284c4030b29)) (q (w 0xcdc12a447188e2 0x1656195832704ce 0x165e19d82670651 0xc241b682bf0651) (w 0x165c2ca8255060e 0x12d625a84888b33 0xcaa2cdc26f0591 0xb1a2cec019003a)))) (q (q (q (w 0x42c0da459f85b6 0xf3c0a183a48b43 0x9c419545a38796 0xd261a482548b4b) (w 0xf9a2d3c30904a9 0x16a61fb83ff03be 0x11261bc844903d9 0xfdc1fd81470745)) (q (w 0x5040a183fe8b57 0x6440c98155036a 0x16be22a83ae8b5b 0xb022b1c2db0ac5) (w 0xbac12a45b185c2 0xd7c1ae85188b67 0x16de1ae85228b6b 0x14922dcc35d09cd))) (q (q (w 0xa1c13b45bb86ba 0xfdc0a383fa8b7b 0xaa4157805c8b7f 0xd9404680e68553) (w 0x170619e8326855f 0x822e1c2ad0775 0x51400bc0170516 0xa2e1c883d0828b)) (q (w 0xb4c126855d08dd 0x6541c283d085a7 0x11be10b824b07e2 0x16ca1a4c3450691) (w 0x5cc2e1455d85ce 0xcaa2d9c3d10796 0x12540c945c584de 0x171e01982c4892b)))))) (q (q (q (q (q (w 0x172609083950701 0x11e2261c4c30809 0x3d405f44798906 0x112e22c844a8b97) (w 0x1166192801b064d 0x7ba2e6c2e10589 0xcb41ff45cf8896 0x116413c83248ba3)) (q (w 0x175619e85aa8ba7 0x4b22ebc33d06d9 0x17660fd81fd0032 0x10122edc09901cd) (w 0xe1c1ba454d8a9a 0xe0409e83fe8bbb 0x117412645df872e 0xe0400e827688bb))) (q (q (w 0x9cc1c145e186fe 0xdfc2a483828bc7 0x17961c883f68a93 0x174a2f3c13f0745) (w 0x120c23f45e9867a 0x120e02080e288ff 0x12222f5c3370ba5 0x9bc19244898ae6)) (q (w 0x17b61c883ca8ae7 0x2122f7c04901d1 0x101c1f6406b80d6 0xfb620a8000810b) (w 0x220ac4170001 0x104c00044118822 0x104e21781048003 0x41220bc4310209)))) (q (q (q (w 0x116c12641058866 0x10be2658404849b 0x10da202c4c70809 0x12ec20844318972) (w 0x93625d824c8823 0x2219c4af08b9 0x127420b4001893a 0x10de2408460882f)) (q (w 0x10521f6c48107d9 0xd942ed4415889e 0x116e0018578889f 0xf4222ec56f06e9) (w 0xeec0b98107074a 0x1142240c5a308c3 0x35c227449d8846 0xf440b983ba895f))) (q (q (w 0x127412544b98796 0x92c2a083f08977 0x10b621680e6898f 0x132e1e984a908d1) (w 0xdd41a8847f0919 0xf3a1a8c29704b6 0x9ec16345418766 0x15e614d80030adf)) (q (w 0xc541d5845508ed 0xbdc14b825b06de 0x17c61c885e08bb7 0x1076125841d0789) (w 0x126a2f9c25b06e9 0x1cc180449b8832 0x17de19483250beb 0xf2a1c9c39306fd))))) (q (q (q (q (w 0xaf22fcc289050a 0x3612e8319001a 0xe0212ec4190921 0x92a2fdc3830512) (w 0xa142fb45fd88a2 0x9b42fb45ff84a2 0x2cc194426d84a2 0xdfc00e812a8c03)) (q (w 0xc1c29b46038702 0xbe4049831a8a6f 0x181e1cc82548c0b 0xce61a0833904a9) (w 0x18261bf82870bc1 0xd361a6834704a9 0x1794305c30f0b51 0xe642d4460d8722))) (q (q (w 0x10c40a8460f84a2 0x71c10044318826 0x184e1c283788c23 0x185615182a50bad) (w 0x185e1d1810907cd 0xb1a30cc3e307f5 0xc2c12a461b84e2 0xe6c1c8812c8c3b)) (q (w 0x94413385f68c3f 0x1f603e80788c43 0xdda126c24d08bd 0x3aa089c38b0226) (w 0xa24160438b8132 0x188e15383ca8583 0xb1a2c7c2d70b1d 0x99c163462584de)))) (q (q (q (w 0x118615384608c4f 0x168a311c6230971 0xa2425c446188c2 0xb7616e824f058e) (w 0x6fa2d3c2a50b4d 0xc1c18046298886 0x1d403785c48c57 0xdfc14885488c5b)) (q (w 0x12ae23c84aa8c5f 0xc5a318c3db07ad 0xbdc18a463385ee 0x18de1c8837e8c6b) (w 0xfe231cc30d07cd 0x8b40fd463b83c2 0x640398008845b 0x18fe13883288c7b))) (q (q (w 0xa6a320c2170a29 0x152a16cc2c905b2 0x16941388329060e 0x65c0cc84128b4b) (w 0x36406d83ec8c87 0xd641ab82548c8b 0x63a1acc36d06af 0x4bc0c94647834e)) (q (w 0x2342b24649892a 0x192e08e83808acb 0xc52326c2a30535 0xdda239c35308e6) (w 0xe1c263453d8a7a 0x4fc09744c7833a 0x194608e818c8c9f 0xfda074c36101d1))))))) (q (q (q (q (q (q (w 0x185c2d5460b8c16 0xf6c1fe46178b52 0x194e0ec81c887fb 0x18f6192863d0651) (w 0x92a32ac3c9031d 0x18ac1944445888a 0x196603880088caf 0x1936164864d058d)) (q (w 0x14de16385370651 0xcac193828704f1 0x19760af85868cb7 0x4f401a859b025d) (w 0x192209ec191031e 0xb1c162826f006a 0x111610584448cbf 0xdfc1c1813f0255))) (q (q (w 0x198e15382c48cc3 0x1982332c26f0705 0x4442c3466784de 0xa541614111822e) (w 0x93612682608587 0x6022c3c4a707ad 0x14dc2e246698842 0x152a29bc26f0b36)) (q (w 0xb122cdc307063a 0x2ac004466b8532 0x1c05f466d8162 0x19b4076466f8006) (w 0x7ec05886588ce3 0x9ac249465983fe 0x19ce1c883808927 0xa6a33ac66d0ae9)))) (q (q (q (w 0xa2413d4677854a 0xdac33583488cf3 0xa1e143827a8cf7 0xf5233ec2370325) (w 0x154267467f86de 0x11c26a46818096 0xf1226ac68109f2 0x1542be4681859a)) (q (w 0xc5e04c83168d07 0x10e2342c40b0a65 0x8e20a8c15107da 0xc2418044398392) (w 0x1a2609181928d0f 0xf341e882ab0775 0x27406e80ec8d17 0x1a362fd8276813b))) (q (q (w 0xf42347c2570705 0xa5c15b46918aba 0x167400e8656856f 0x1a4e05680ec8caf) (w 0x80234ac0b301d9 0xbec12a46978246 0x1a6e1be83f68d33 0x10e234ec2330401)) (q (w 0x144234fc23900e2 0x9441ad46a186de 0x49c0c8435b849e 0x1a9600c81908d47) (w 0xfe41fd82910bcd 0x9442f383fe8d4f 0x1aa635383e7061a 0x1aae0ce83870781))))) (q (q (q (q (w 0xa5c264846d0571 0x15741b646ad86be 0xbb617682548d5f 0x9e2244c48906e9) (w 0x1ac618085f7000a 0xfd40a38291074d 0x1ad61cb83808d67 0x9de13b800505fd)) (q (w 0x151e1b785470809 0xe9a35bc01d0c79 0x7dc0c946b9851e 0xa3c32a83a28d77) (w 0x94412982f08cab 0xbbc26a46bd86da 0x12ac1ec46bf85c2 0x642255c2f70c66))) (q (q (w 0x22360c143027e 0x1b1606f86c381ba 0x195416346c78ab2 0xa6c29c46558cf2) (w 0xe6c3454539849e 0x2ae055857e8d93 0xc5a2bfc0750d0d 0xd74319431786ca)) (q (w 0x1a1e05b86968c67 0x17fa2f7c3670bdd 0xd04136428d851a 0x18161b286048bff) (w 0x1aaa1c5c3650715 0xc09e4697880e 0x197e001865e827b 0x32355c1070d91)))) (q (q (q (w 0xd74239400d86c6 0xd961b2856488e7 0x11ba1a8c36306a1 0x14060446f8812) (w 0xd7431a40bd817a 0x15961a086208183 0x131a1b1c3630bb5 0x125432a44c78816)) (q (w 0x18d61b783768bb7 0x193e00e837d0c9d 0x14ba32ac24f0775 0xca2364c52104b6) (w 0x19541d2427984f2 0x193429c827a8cab 0xe042fd83a68d97 0x14bc1c38534874f))) (q (q (w 0xc24178836c8d9b 0xe32178c25104a6 0xe441fc425d84ba 0x196409180088d9f) (w 0xfe40ec81fc8da3 0x1a3634683828da7 0x38236ac2970761 0x2a40fe406f80de)) (q (w 0x93619a824c81c3 0x43219ac125074d 0xc2c1f346d78382 0x105e20b844c8db3) (w 0x18ca041c08303c9 0xdbc2ee444d811a 0x1b7618786168db7 0xb022f9c36f0be5)))))) (q (q (q (q (q (w 0x7fa160c3a3051e 0x1b5c0fe46df8036 0x18ca370c019023e 0x5640c946e38666) (w 0x1b9e0e083e68dcb 0x7f232ac6550d15 0xd416246e9815e 0x1bb612d84f88dd7)) (q (w 0xfe4377c63907fd 0xf9c18584588de3 0x11b415e43e78c72 0x95c16344598992) (w 0x180e1c886028de7 0x1bd604c808b09cd 0x1ada224c1150891 0xd8427c46b78006))) (q (q (w 0x23428746f786be 0x10ba287c6f509c6 0x2640f646698cd2 0x604013865c8deb) (w 0x85c26346f9830a 0x2840538008898f 0x88410d80b8814f 0x3aa37dc0070006)) (q (w 0xc341f246fd80aa 0x12ee10684ba8dff 0x178a380c04709f5 0x1b041d34703824e) (w 0x11541d647058702 0x1c1e1a583fa875b 0x1a2a35ac11d0d69 0xf3a384c55b02da)))) (q (q (q (w 0x68c340470b85de 0x1c3e04a840c8e1b 0xf82388c56306d9 0xa041c74305860a) (w 0x1c3a1bdc37706f6 0xc141ec43e18122 0x1341f6430587aa 0xa0c1c6470f80a2)) (q (w 0x58c0b383c30782 0xe3628784fa82cf 0x181a389c2e107a1 0x181e1e783d1076e) (w 0xba630382e905d9 0x1aa2176c1250321 0xf62303c6a703b2 0x126c1da471586de))) (q (q (w 0x130c24583b08937 0x12441bd471786de 0xe2a38dc4190e33 0x1504298471d8092) (w 0x1c7e0c8850a8a83 0x1c860ca810f02fa 0x156a11fc417047d 0x79220bc17502de)) (q (w 0xc3c3734723819a 0x134c10584cc8e4b 0x54c0d2818e8e4f 0x163432084e28e53) (w 0x143c04784e089c7 0x46c0c8408f8626 0x12fa395c1a90c83 0x109c319472d833a))))) (q (q (q (q (w 0x15362a683c4884f 0x4322b3c1150acd 0x134a0d8c1af0362 0x1aa397c4dd041a) (w 0x35c279406b8622 0x1cc6206849689e7 0x92c087820303fd 0xe441ff4733830a)) (q (w 0x98e13f82628e6b 0x14ca13fc49d0aa5 0x109404d47378aa6 0x10240ce84ba8137) (w 0x1cb6205872c884b 0xffa39cc6e707f5 0x83428f44a18942 0x5d4345473b8a1a))) (q (q (w 0x43c34743cd879a 0x1cfe08a86348e7b 0x152201cc03900b9 0x9b6137862f04da) (w 0x9bc2b9830b0bed 0x1d0613783288c5f 0x152a2c2c4230b09 0xe54345474384de)) (q (w 0x6c19085bc8e8b 0x15361c3854c8b7b 0x1d1e09081430701 0x196600481290cb1) (w 0xada047c1e7011d 0x102c38642b786be 0x1b4e10d86d28e1b 0xbc2205c40b0aa5)))) (q (q (q (w 0x40c0b342f1860e 0x59e1b386828207 0x12aa1b3c35f08b1 0x102425d445986ba) (w 0xba60d782e88957 0x12ee05a86570d8d 0x13f22a9c16d0219 0xdbc22c46838dda)) (q (w 0x1bb60e3800888b3 0x15ea314c0010c51 0x1241b246558caa 0x137c27785210d92) (w 0x19521b2c5290a06 0x1ba20bac57b02ea 0x54c086457b838e 0x1d2e06f80088e93))) (q (q (w 0x8a23a6c31101c5 0xc1c13c449d893a 0x11213cc30104a2 0xbdc38a404585ae) (w 0x9e613c865a8e2b 0x63232dc1ab0c81 0x103a3a7c1ab0236 0xdbc36a47518066)) (q (w 0x1d5617282c68ea7 0x8043abc01d0c99 0xc2da8675046a 0x1d6e11a82008eb3) (w 0x2dc19e8329003a 0x2c407647598eb2 0xc33885748ebb 0x19c437b475f8eb2)))))))) (q (q (q (q (q (q (q (w 0x2dc19e832904e2 0x1d6600187590ebe 0x1d223afc1410369 0x5060c881930282) (w 0x12cc1ba824d07e1 0xb442288453090a 0x68c20e84bd059e 0x93610b8403070e)) (q (w 0x173424982e108c1 0x16dc1b7824d0b76 0x1d64293835f0016 0x3d42dc80f709ae) (w 0xb3e1ae85750b6a 0x19c416781290eb5 0xb3e00186750aea 0x1692168c3610a05))) (q (q (w 0x1bdc1678361816e 0x156425d875a87e3 0xfc416780b7000a 0x165c34c8594859f) (w 0x114e19d862087e3 0xb4416786c7088d 0x168c1568480859f 0xb12133c2c704ce)) (q (w 0x6bc01c446188c2 0x18541624039821a 0x15d62d382c48903 0xd7c2904595864e) (w 0x9bc31e866486bf 0x16de10b840a8b2f 0x145a047c08f0719 0x1894133438d859e)))) (q (q (q (w 0x16e636e85aa84cf 0x934242811906ed 0x12f4366836f08a2 0x145c26f85330a5e) (w 0xad413384ef04da 0x3d427180f70626 0xd7a08cc2cf05a2 0x12f426f424d88c2)) (q (w 0x14cc28484b708ae 0xcdc3a1852f049a 0x138c08c836d065a 0xb4416780f501ee) (w 0xfc208cc53506be 0x111a126c2d1015a 0x19bc07641198232 0xb44167829b0b8e))) (q (q (w 0xdb4078835a84cf 0x4642da833b05a2 0x46622381190c4e 0x9c616882710c01) (w 0xa6a189c3910c11 0xb3c162865f0c2a 0x14f4114433b8232 0x14bc285836f022a)) (q (w 0xe1407b840309be 0x464168860b0c1a 0xd6e167851706d2 0xd6c1f8c20b0a2d) (w 0x3d41af84ef0676 0x16e219dc2cf05a2 0xd7c2b2833b0c4a 0x99a19dc11906d2))))) (q (q (q (q (w 0xb4407a82c5054a 0x111a133c33b06be 0x46608c82670bae 0xe441c0813b0d55) (w 0x3d416842678c06 0xf8c11283fe8677 0xd6e2f285df0722 0xda608c856906bd)) (q (w 0x137c0d186cd0839 0xb3c20184e306d2 0x4641af82e30596 0xd7c170826d018a) (w 0x3d427740c58232 0x31622380c505a2 0xe1410181950839 0x199c1bf83fb027a))) (q (q (w 0x100c13785970c5e 0x46413882cb059e 0xda4062833d06be 0x142a167c52f027b) (w 0x111408781150b5a 0x68c201800909de 0xb54126827105c6 0xc9c04383690676)) (q (w 0xb6c09e85ab0616 0x31419e856305c2 0x137c167811906be 0x31608c835f05c6) (w 0xe3208cc1590c91 0xa6c16440c5818a 0xd740628528827b 0x9361428324818b)))) (q (q (q (w 0x137a138c0ff09dd 0x10ec0c342cf8092 0x382168c0c5022a 0x138c12542d5843e) (w 0xd7606284be8677 0x17aa1afc4090a69 0x45426943698612 0x41c3a2438d89b2)) (q (w 0x9d40938382820f 0x100e0ac800884eb 0x144a13fc0c504fd 0x1ac2204c52b022a) (w 0x221b4c5d306d2 0x10761008687015e 0x3aa073c0c501cd 0x31418a40eb818a))) (q (q (w 0xc660628318862b 0xd4a18dc0c50635 0x31415c4353818a 0xaee06282ba8573) (w 0x15f215ec0c50579 0x31429f443b818a 0x108e0628422888f 0x1312217c0c5085d)) (q (w 0x3142614485818a 0x12f606284c8896f 0x10b2202c0c50809 0x3142a3442d818a) (w 0x12ae06284aa897f 0x19a2261c0c50e2d 0x3142b344c5818a 0x109606284248993)))))) (q (q (q (q (q (w 0x1612284c0c50e59 0x31424e453d818a 0x14fe062854c893b 0x1bba062c0c50df9) (w 0x15e22a3c6cf0722 0xb841e782c5054e 0x159e0c7850a8a9b 0x11e418c45698096)) (q (w 0x143c04784f68633 0x14bc22e8314811f 0x15c418a445d8d92 0x143e16384d4862b) (w 0x137a2b8c01d0dbd 0xaf22bcc5210096 0x19da244c25b0912 0x15be2b782c50006))) (q (q (w 0x15f62d885a70649 0x135a097c12f0321 0x12407545858e02 0x1cd40ef86d88b4f) (w 0x77c11245ad8bca 0x165605a85948b63 0x1a322dac2ed0a15 0x49417681690d12)) (q (w 0x16ee09485e285db 0x15520e1c1c30dd1 0x2dc31f4555815e 0xfec1cc861c8bc7) (w 0x15415d45eb87fe 0x180e19083fe8c03 0x197215dc56b0575 0x1840158013026a)))) (q (q (q (w 0x3ac07481850306 0x4e0e8854f0842 0x4d62f681730515 0x9220b9c13904b9) (w 0x4e22b824b0026 0x60e22b84210e65 0x10ba12ec44b0de9 0xa4c010461588ae)) (q (w 0xb1402280368527 0x187607b81b4808b 0xe0a310c0f50cdd 0x19f40764625824a) (w 0x18be17081348c4f 0x2cc06e84bb03fd 0x180612b86008977 0xd4231fc2f706a5))) (q (q (w 0x3fc26f435186de 0x23421382ae8cbb 0x109e196834b09de 0xcf4196831306c9) (w 0x151429d43658696 0x18cc1b784770a96 0xb14311838508fa 0x3c4281808d06ca)) (q (w 0xd1419683bd01fa 0xd2c277833d0a52 0x1a141af834905ce 0x14a406b842686cb) (w 0xd7c1b284f5067a 0x3b400d8678884f 0x140c1a280d30a96 0x188c15385ed084e))))) (q (q (q (q (w 0x1a1419e834905ce 0x1bcc239434586be 0xcb414a82f7068a 0xd24173833d0a52) (w 0xb9c162868506be 0xd16342835f0692 0x14bc1c2836f08b9 0xab42f683cb05ee)) (q (w 0xb9c19e8529065a 0xd14342835f0692 0x43c17b8314855b 0xfc0d9802f0326) (w 0xe141cd817100b2 0xcb41e583cf0566 0xd24173833d0a52 0xd8a01fc68506be))) (q (q (w 0x14a4364803f0766 0xab4297835f067a 0xd941a28521065a 0xd7c19e86850626) (w 0x1cc41da403f868a 0xec40b0802700b3 0x11e4245800d0756 0xbe4246848708da)) (q (w 0xe1422e83750912 0xcb41de836f0796 0x14bc14a8521053a 0xfc15385ed0d92) (w 0x14a4342834905ce 0x361a2835f067a 0x1a14006860b0945 0xb842b7403f86be)))) (q (q (q (w 0xd7c01f83990c1a 0xfe00686850946 0x16cc1c282f706a1 0xd5401f85210a52) (w 0x341b6860d0a5e 0x14ba14ec35f0d0a 0x1a1412b825b0c6e 0xfc290852906be)) (q (w 0xbdc26582b6855b 0x14a400683f707b6 0xdbc15682cb0a42 0xa7417585f10a5e) (w 0xace1af8685007e 0xdd4246846d056d 0xb2c29082b3070a 0x17c4297836f055a))) (q (q (w 0x1a1401f829d05d6 0x1adc201403f86be 0x15e428581910ad2 0xb8429082ef09be) (w 0xc2c1fb83c905f6 0x341af803f0aba 0x4440a8429d8d0a 0x58403381cf04be)) (q (w 0xf641ba83770056 0xd4c36a83ab07a6 0x119424584a7096a 0xa5c1b7846708d2) (w 0x44414e82b88223 0x14bc29082cb052e 0xc2c1fb838505e6 0x1574170860f0bd2))))))) (q (q (q (q (q (q (w 0x341af803f0d0a 0x12415d85a68223 0x140c05a835a839f 0x21c0648257039e) (w 0x16b439a8327064a 0xd7c006803f0222 0xbbc26f855d0596 0x44634282e10a42)) (q (w 0x1124004865f0a15 0x14bc2ca80ad0a2e 0x95c30d860b070a 0x183c30683690afa) (w 0xc2419380870d0a 0xdb418783fb0406 0x341af803f0222 0xda430d8008839f))) (q (q (w 0x1a14307836d0c1a 0x44401f835f001a 0xe6c2aa821b0072 0xda42be81450c16) (w 0x3240e781010c1a 0xc3c1fd8309064e 0x183c088835906da 0x1a141af800d007e)) (q (w 0x10c0d6805c8073 0x112408586fb0a16 0x40401c8517044a 0x3241018145039e) (w 0xc3c19383fb010e 0x14bc1ac82530612 0x95c305839b070a 0x183c30683690afa)))) (q (q (q (w 0xdb4342835f007e 0x95201cc00d0222 0x18341b480390902 0xfc307811106da) (w 0x36342835f001a 0x43201cc299006d 0x142a01fc2230442 0x8842004043831a)) (q (w 0x51635882fc8223 0x73e15c856b0bdd 0x80c111c4230bf9 0xa7602380e8844b) (w 0x128a112c1950449 0x3411142ad8ade 0xade17b831a8567 0x4f215dc615048d))) (q (q (w 0x187c00e813d8006 0xbbe254848485d7 0xa162f0828506fd 0x12f4187c41f01d1) (w 0x161c25b431580aa 0xd4617283ce868b 0x14921aac5af0809 0x76c31d435f8816)) (q (w 0xfdc2d883fe83b7 0xd9622a840486c7 0x23a1bac0770391 0x3421143d381fe) (w 0x109e09381928803 0xd52224c6230589 0xa5c1a94355852e 0x119e27c845d85ee))))) (q (q (q (q (w 0x11ba0e7c049039d 0x12f2234c4510962 0x11be12d83198632 0xda62eb833d06d1) (w 0x1282239c00d0859 0x121423784b5065a 0x12da237c25b06de 0xd941d84477801a)) (q (w 0x6060ce818086cb 0x111a1d8c0550579 0x82c0f64447808e 0xcf438380ba88fb) (w 0x94414887388903 0xa460e086f10746 0x634243c1a70219 0x1b9a0c6c1c10e9e))) (q (q (w 0xcf41fd87250d7a 0x704086829105da 0x7dc0ac81f3031a 0x122624083fa85db) (w 0x13f2246c2330325 0x59c00684fb08de 0x1c5428c44a1801a 0x12a432684cb8a36)) (q (w 0x341c184a1090a 0x96e12d82b68943 0x6dc24684a10a15 0x6c05b81f7010e) (w 0x2de37680b103e6 0x2ea246c1590319 0x13c21a6c339069a 0x10b4253867f01ae)))) (q (q (q (w 0xfec1ed800d08ee 0x151c2818087036e 0x1202250c1f30382 0x71c25084818c72) (w 0x7040f980b70006 0x10ec01c84d48943 0xfec1a6825305d2 0xe60068003010e)) (q (w 0xe4392874d0dcd 0x8d411684a1007a 0xe6c08681570a16 0x7040e385030de2) (w 0x7dc05b81f3091a 0x141422c85068073 0x8b63198528807b 0xcb4006848508ea))) (q (q (w 0xba601c80b5010e 0x15b21ebc2f707ad 0x121425483d70cfe 0x3417483fb07b6) (w 0xef40e081b70de2 0xe601c80b503e6 0xc143836b058d 0xffa174c0b5016e)) (q (w 0xf14299436b8cf2 0x150c1ff8385091b 0xdac16380f70596 0x7cc0068423093e) (w 0xba401c836b8006 0x2dc37280b5007a 0xf60db808703ee 0x2da174c00d0979)))))) (q (q (q (q (q (w 0xcb405a803906d6 0x2dc372850b007a 0x127c246403d83ee 0x150c165800d0846) (w 0xfec392850b06da 0x19ec1c2803903e6 0xf41c086e501ee 0x1c3201ec0b703ee)) (q (w 0x146c26c863308e2 0x18c222cc45906d7 0xcb424f83fb094a 0x136417b836b0e1a) (w 0xbb21b5c52b0a36 0x7dc0ac818b0286 0xf5a0c5c0b701ee 0x341ed82ed85de))) (q (q (w 0xcb422c42ef836e 0x1bc41c282ef07f6 0x7cc01e80f70382 0x1472177c1b7010e) (w 0xdac00682ef08de 0x3dc0e086f1070a 0x21c0f98039007a 0x13441ae42ef836e)) (q (w 0x1a34177436b801a 0x2dc05a803d0006 0x62c28242ef83ee 0x127c21f82b90096) (w 0x135c14b870d059a 0xe1417785250a32 0x70401e80f70de2 0xf605a803903e6)))) (q (q (q (w 0x12e05b81590d75 0x142a0c5c30b0601 0x31429042ef8096 0x175c32e80ba87af) (w 0x14cc34083c50596 0xf5c21485810a42 0x14ca1e2c003010e 0xb2c30043d7833a)) (q (w 0x2ea21fc5d7064a 0x10a4235843f01fe 0x3162a18087018a 0x314214c19d0a39) (w 0x1b643788385078a 0x140c001848107f6 0xfec392803905de 0x2dc001803d0902))) (q (q (w 0x340f981c70382 0x18ac0c583fa818b 0xf1621d850285df 0xaa6154834d0b71) (w 0xdb21a6c0030901 0xc154834d05c6 0x140c02384de8553 0xe740a482a9078a)) (q (w 0x21c0e382910286 0x7cc378800d016e 0x31401e850b0382 0x161201cc0390096) (w 0xba41e28479056e 0x2ec12b80ff001a 0x71c01c86650706 0x2dc00181f7010e))))) (q (q (q (q (w 0xf4025850b018a 0x102c07384fe8073 0x5ca01ec4570a9e 0xc342ae404b8506) (w 0x2de36787350516 0x1d4205dc22f031d 0xa1a062c0310aee 0x190408640e78642)) (q (w 0xb2415182c68293 0x7ce127829a82e7 0x7fa141c5e70582 0xf42143c1fb0072) (w 0x87414342918736 0x101c29f411f823e 0x92600682488547 0x312073c01b01cd))) (q (q (w 0x83427b40c58006 0xb060ca81908553 0x41a167c2cf0a05 0x1942083c12b0276) (w 0x140209dc64b0286 0x68c26742a98552 0x15428e430d89fe 0x28403c432189fe)) (q (w 0xd360d584868143 0x5e02e80f9002d 0xa421cec0cb01d9 0x85c28042918356) (w 0x163c16343c589c2 0xb5616a8100880f 0xbdc06080c70635 0xcee006833a818f)))) (q (q (q (w 0x134a1a5c34b0e69 0x26420f850d0bde 0x11a221fc42d097a 0x150c00944598666) (w 0x1c542954469801a 0x54c323446b8a4a 0x156c155828a88df 0xe3e248838e88e3)) (q (w 0x120617182e10a85 0x14ea243c6d70401 0x11c009448d870a 0xa3c16344a18336) (w 0xa3e1d1826b84d6 0xa3c17083990559 0xa3e2dd814707ea 0xe841d281f30b99))) (q (q (w 0x51c2dd8003051e 0xf3c1db829a83e7 0xa1a147c003058a 0xa0e001811f0506) (w 0x9ae141826b073d 0x48c00e817305d5 0x128426c4173850e 0xe940a1854c8507)) (q (w 0x16ec13581730a72 0x88a0b9c1f30006 0x7ce101800d0a86 0x64c0c881530ebd) (w 0x7ce0f9850b0246 0xbb429a83eb0181 0x9ae00684bd08f2 0x9ac29186db0a4d))))))))) (q (q (q (q (q (q (q (q (w 0x15140fc81b70446 0x65420282570036 0x14cc0c882870c9a 0x16ec001800d0246) (w 0x1c5427e41f983e6 0x9ac38a828284d7 0xfe429a426b801a 0xa5416282cb0546)) (q (w 0x1d74069863f0a5e 0x14a417683db04d6 0x134428581f302e6 0x11ac25e847f085e) (w 0x340fc84b7094e 0x640fd41f98b76 0x7cc0fc81b703fa 0x136c02384fe83e7))) (q (q (w 0x9ae17081f283f3 0xf2c141c2a70535 0x5cc001826b058a 0x51c36b417383e6) (w 0x5ca0a3c1ff0402 0x16dc27441f385c6 0x14ca135c52d0a56 0x10bc22b826b098e)) (q (w 0x113428042a7801a 0xb4a156c52709da 0x21412c82a107ba 0x3040ce82a30d2e) (w 0xab415384e709d6 0x127c174847900ae 0x5cc07b84230962 0x34217845704d6)))) (q (q (q (w 0xa841694085856a 0xcbc0ce82a30d2e 0x96627384eb0662 0x964199821706bd) (w 0x18a41b983d884b3 0x31c01280d90df2 0xabc00981d10426 0xbdc0ce85090816)) (q (w 0x149c27685310a02 0x79c135808504b2 0x11e420f80570016 0x10bc210845705d2) (w 0x12dc2538423093e 0x5cc07b800d056a 0xa0c2d140578a16 0x15c00185cd0926))) (q (q (w 0x15e0b980ff03e6 0x15e02b81f30b05 0x1cac171858b090d 0x15c0b987290246) (w 0x3e403583fa80af 0xd1c2a5406b81a2 0x7f40b9801f00d6 0x15c10f8571014a)) (q (w 0xb940d8828e803f 0x1b840e0860700d7 0x47c0b982870bb2 0x102c235408580ae) (w 0x129c2178457036e 0x1ac285800d096e 0x86c086820302e6 0x1ae02b811f010a))))) (q (q (q (q (w 0x31e17281af051d 0xf4068c0b10401 0xdec0338089021e 0x10642208491037e) (w 0x11ac0e6836f0c86 0x151421782bb03ce 0x12dc2538199080a 0x88c0ce85250a56)) (q (w 0x88c0ce84eb001a 0x4340ae806b018e 0x3404282030436 0x7c285811f07d2) (w 0x7e2dd817300ae 0x48c0c88225050d 0x7e0068057003e 0x193201ec4a1085d))) (q (q (w 0xcf42f1405784e6 0x342174067803e 0x216001811880d7 0xa6401d86eb006d) (w 0x4242d0403b8b8e 0x31e09387048113 0x199433380190b49 0x3e612685d28033)) (q (w 0xe0c346801b0d39 0x1a3400d86268233 0xd8a0b9c1250c4a 0x84c11141b18b7a) (w 0x1941a941f38332 0x12f423f80d9085a 0x4740d581908427 0x88e12b864c843f)))) (q (q (q (w 0xa12112c1890d15 0x193209ac1350722 0x1c22126c2c9006a 0x49430842598722) (w 0x64432782c684d7 0x1c4c142428387a2 0xf62147c3910516 0x103421981bb05ea)) (q (w 0xed424d84970932 0x440b28137077e 0x61c26282810052 0x151421784210c6a) (w 0xa7c25b84a7080a 0x1332014c36f06ca 0x12428641658346 0x22c27741bb89a6))) (q (q (w 0xa9e04c85288543 0x8b6196833d0459 0xdfc16383c90d71 0xabe00686ac855b) (w 0xd5416582cd0a81 0x10ea169c00d055e 0xc3415942eb801a 0x1bfc0f242ed8552)) (q (w 0x3418a42f5819e 0x8841f18706862b 0x92e006824a865f 0xf0a198c00d07dd) (w 0x341e04333801a 0x91e0068246868f 0x10121a9c00d0909 0x34222435f801a)))))) (q (q (q (q (q (w 0xe7e00684be86e7 0xd721b3c00d06cd 0x34081435d801a 0xe8600684c28207) (w 0x8a21d2c00d0989 0x342644229801a 0x59e0068166876b 0x12721dbc00d0a79)) (q (w 0x3416843bf801a 0x4e006801285a3 0xd920c1c00d0305 0x341aa4365801a) (w 0xc66006831886ab 0x1cda1a2c00d0689 0x3421f43c1801a 0xaee00682ba8787))) (q (q (w 0xf20f9c00d03e5 0x3413f403d801a 0x84e006821284ff 0xaca006c00d0051) (w 0x106c1a940298346 0x1432b86268347 0xbc418043cb8166 0x3741e5874a85e3)) (q (w 0x1a4c1e580088603 0xdcc28b43cb8602 0x10d4051808709de 0xc042ac81d7032a) (w 0xf2c0ac8193021e 0x68e0d181ec8603 0x4621b9c4e30565 0xdbc1d64119824a)))) (q (q (q (w 0xf2e28d83ad86be 0xf2c0a583b306a9 0x174a1aac3b30296 0x107408c4145828a) (w 0x1fc0714119824a 0x19cc0c482588797 0x896112838084b3 0xf4600b80f109a9)) (q (w 0x20a1eec33f06d9 0x20e1f283dd044e 0xedc28f82d309b9 0xf44271836d065a) (w 0x20c0718081002e 0xe541e385530a16 0x19841c0868d070a 0xd540a58267020e))) (q (q (w 0xbc01880070006 0x170c0ac8233045e 0xee41dd82ab04a6 0x43c1d2401782da) (w 0x1740ca83c70702 0x52c36381010a16 0xdb41498159005e 0x5c2e485c30556)) (q (w 0xeec00183b906aa 0x17c41a7408382da 0x93c1dc83550106 0xeec155836d04a6) (w 0xbd2041c16d0b86 0x20c10c834b019a 0x170c119822f06da 0x17242a983bb0556))))) (q (q (q (q (w 0x5b41dc8355002e 0xdf4078850e8107 0x1084345805d030e 0x43c1d2806b032a) (w 0x77401081fb0a16 0x154c04180e30102 0x93c15580170b92 0x5642e183bb0772)) (q (w 0xc4017822f0466 0xd540b6814b0006 0x1740768100802f 0x89c01081e500d2) (w 0x8bc1e586a30466 0xbd41b64021846e 0xaac127802100f6 0x46412c825307ca))) (q (q (w 0xf1c35180090466 0x56c11283950aa6 0xeec15883b906aa 0x5b400b822f0b86) (w 0xeec16b8662802f 0x5b41dc801702da 0x861c38634802f 0xbe199804b068d)) (q (w 0xd4a018c33f09c5 0x176319804b88ea 0x512040c20d048d 0x17e41c94083851a) (w 0x38e17b8344819b 0x432078c155031d 0xc1c17e41198d82 0x5b610b83be82b7)))) (q (q (q (w 0x43210cc0870305 0x69c39a85e503be 0x15c36242258356 0x11ec22b833a80af) (w 0xbdc201831b013a 0x21c326825704e6 0x18741c8805701da 0x6441c081950286)) (q (w 0xc6202bc6e50326 0x21c08e8363065a 0x95c06e809d01da 0x3241ff411d86fa) (w 0x10d406f866f073a 0xdf429a811d0012 0x22202bc0570e06 0xb1c0eb83c900b6))) (q (q (w 0x15c1bf81190c9a 0x19b4135840280af 0x49400f85770dca 0x46612983e480b7) (w 0x95c025c04b056d 0x1c043864d023b 0x50e29480dd01da 0xa6415f837d0971)) (q (w 0x3bc0da8045055a 0x37c24a866f01e6 0x100c37281d7086a 0xfa40a187030012) (w 0x11602d852900ae 0x2202bc6c301d9 0xd7202dc4e3013a 0x8ec05d80ef832a))))))) (q (q (q (q (q (q (w 0xcc40f685148177 0xe141a984b30836 0xf6c1f282510bc2 0x714034822703ca) (w 0x16c0438009013a 0x16e093810f00ae 0x16e02d86210869 0xd4c23a868f056d)) (q (w 0xa5c29041438a52 0x3b4069824f8c7e 0x50a12cc47708ca 0x16c2948259010e) (w 0x434360864a80b7 0x16e02280bb00b6 0x1ad40c886730c39 0x49c21a80568177))) (q (q (w 0x145c23e84ee80af 0x32c39a81b48287 0x75c337822101e6 0x17c4189860e81e7) (w 0x2404e81428323 0x3cc08783530836 0x2ec0938057010e 0x5cc02d86b5021a)) (q (w 0xc0a022c50b008a 0x12241e2405780e6 0xb8c18682b30406 0xc2c18484a306da) (w 0xc7c2f180a90bea 0xbaa02dc07300ae 0x83c125409d808e 0x144228858902f6)))) (q (q (q (w 0x10040f9821306ca 0x133426c836f05d6 0x111a04ec09d052a 0x85c15d40bb8336) (w 0x8e411d82ef09ba 0x7dc05d81f5099a 0xd40198665021e 0x2a4164809d0b2e)) (q (w 0x21c039805b063e 0xd7411d823880b7 0x6540c981f7013b 0x2401a8033031e) (w 0x142c039831f0bc6 0xc0c2ab82c900b6 0xc8c02b403380e6 0x1cbc15940338066))) (q (q (w 0xd61718481008e 0xcc061801b0279 0x16e03982ff04a6 0x2ee02d83230c99) (w 0x142c176803505d5 0x21c16382e105c6 0xd602d80330646 0xbba061c323058d)) (q (w 0xc05c80350192 0xd603980330176 0x324215826d0109 0xb1c2b182e10616) (w 0x2ec00180b9006a 0x1cc019805b0646 0x1cc18183010067 0x199c2d58372806b))))) (q (q (q (q (w 0x15a02dc073017e 0x3d402d80330166 0x120418582e105b6 0x142c0198563060e) (w 0x1cc2e54035806a 0x16e01a80c280af 0xcc02d858b00ad 0x2d41814035806a)) (q (w 0xce0198073006a 0x42c10d86e1050d 0x15cc0198740806b 0x92a02dc33d00af) (w 0x152a039c4570582 0x2d61378057066e 0x2ee01a811f0219 0x3a2061c31d04ed))) (q (q (w 0x6d2027c04f01b6 0xbec03e40db82de 0x3ce07f84e280fb 0x38a08fc08d02cd) (w 0x142a071c1cd03a6 0xd0c136413d8602 0x82c114414380ae 0x5ce19f832682df)) (q (w 0x144c28584090345 0x41e0838130831f 0x1712098c2030495 0x180a02bc0570c56) (w 0xda0d1c6d30436 0x136201bc15502e2 0x7ba0aac38d073e 0x21c0754171837a)))) (q (q (q (w 0xeac0b0815083a7 0xd7a0a8c2970daa 0x1aa0b0c6350a8a 0x47c27741f38026) (w 0x14d208fc5210a06 0x1e2114c4ef042e 0x341d6425982b6 0x9ae2af84e0801b)) (q (w 0x9de23883390bc9 0xa4e23883390e69 0x77e14981df04ed 0x6fc10781cd048d) (w 0x14c12f82bc837f 0x26e208809a839b 0x117a107c5cf00d5 0x43c0f742478822))) (q (q (w 0xaae0ca80428527 0x142a110c2210855 0x6740f942ad835a 0x160c13982d88563) (w 0x36423942738006 0x3c008839e81b3 0xac0168364801f 0xae04c81ee8023)) (q (w 0x142a016c1a70a15 0x31c285415382a6 0x69e323850a818f 0x1362148c2910a15) (w 0x142a15ec5110e3a 0xd5a15fc06b08d2 0x541b342c18732 0xb4e1f084128593)))))) (q (q (q (q (q (w 0x142a16cc0550561 0x25407542db8c4a 0x64e0c9850a81d7 0xbbe17082dd08c1) (w 0x13020d6c1ad06a1 0xc4c1458735044a 0x4d61c88285026a 0x68610481a10495)) (q (w 0x70a075c05301d5 0x5c1e741c38436 0xce436c8326850b 0x183a13bc47104ee) (w 0xb94141428b8682 0x24412382608507 0x1622172c099012a 0x7bc02881bd0372))) (q (q (w 0xbd61a9841b05d6 0x4aa08dc11b0a15 0x48c285412b82ee 0x49e093850a8247) (w 0x6ca0d5c1ab0a15 0x56428541b382ee 0x496092850a82b3 0x142a0d4c1a90a15)) (q (w 0x62428541a5834a 0x75e0eb850a8313 0x142a096c1770259 0x5ac28542ff88b6) (w 0xc0624a850a82d7 0x1982181c6490a15 0x5dc333430782ee 0xc3633e850a8613)))) (q (q (q (w 0x187a189c6d10a15 0x1a94285431982ee 0xc8e2bb850a863f 0x142a198c5db0a15) (w 0xcd428543338e52 0xcde3a7850a866b 0x99a19fc65b0a15 0x1ad4285426782ee)) (q (w 0x9d613a850a8683 0x142a1a1c41d0a15 0x109c285412f825e 0x316062850a868f) (w 0x142a0a4c1490a15 0x5dc1b5418d831a 0x41e0bb81068697 0x142a1a6c34d0a15))) (q (q (w 0x5dc00c413b8276 0x87e10f850a8033 0x142a042c0850a15 0x89428543518806) (w 0xd56381850a844b 0x142a1b3c46f0a15 0x1cc28540f181e2 0x63e0bb818e80e7)) (q (w 0xafa01bc0370a15 0x504285417782ee 0xa0e141850a8283 0x1c7a0d6c1ad0a15) (w 0xe141fe42bf832a 0x95c1798379068a 0x7bc0438329064e 0xd4c25a806b0896))))) (q (q (q (q (w 0xdae105807285e7 0xd8a141c2ad0505 0x177a160c1010582 0x14aa1bcc3970c12) (w 0xa5c0e7438786de 0x73e281852109be 0x159a134c26904a9 0x184c3114285850a)) (q (w 0x163c20382c504ae 0xd6c0648276871b 0x2dc348833d03be 0x1122064c391051e) (w 0x89406441df8722 0x522064c191067a 0x155430b40f181e2 0x159a0a4c33d0aca))) (q (q (w 0x186412a40ef81de 0x3c2112c28b0672 0xb619f810d005a 0xc12078c59f0a91) (w 0x1343878629095a 0xec134425580a2 0x169201dc2df058e 0x48c0ff40b38166)) (q (w 0x96c27440a5814a 0x1b241cf41ff89ca 0xc0408642698a5e 0x19435083d88517) (w 0x7a16fc09100c6 0x46c143401f86c2 0xdbc2964301843a 0x18f4315859c860b)))) (q (q (q (w 0xcfe002871f003a 0xa5c1b7821302a1 0x13c1af84550a5e 0x76a109c06b0a9e) (w 0x56406282390662 0xccc08686cb0dae 0x159a062c0670602 0x6b615681ad002e)) (q (w 0x86c11282d70cd5 0x69e18081a7021a 0xdbc224848d058d 0x54c05d835083b7) (w 0xdbc0e681508177 0x7360278151852e 0x7400d830d01d9 0x76042864d0d96))) (q (q (w 0x3b4326801b0d95 0x1bb2163c13d010a 0x19c2186c039086a 0x2ac189433182b2) (w 0xe40ca809c8157 0x1c4204ec43503ae 0xbec2cd85630aea 0x1514010852e8627)) (q (w 0xafc255435b86be 0x145c29a835b021e 0x23c15b42bf8a66 0x12ac28b435b8a52) (w 0xafe17782be86c3 0x1c7a1c9c7530a5d 0x4fe3458655027e 0x7140f2807d07c9)))))))) (q (q (q (q (q (q (q (w 0x29c03d82030476 0xcec125835d021a 0x5640a981950356 0xcfa03ec40108a2) (w 0xe4c29040a782b2 0xd7c22a833b8296 0x1d5c0c942bf857e 0x159c0ca8360867f)) (q (w 0x145a15fc2bf0a6a 0xba420f85290716 0x1d603a818a86c3 0xcfe042833f0605) (w 0x14a41e183d308e5 0x88e111831a8727 0xbac0dd82930085 0xa840ddc06b0896))) (q (q (w 0x82c12542a18a2e 0xbdc04c82228637 0xba423c85030a2e 0x402111c529010a) (w 0xd4405082e30906 0xf9c129830b0bae 0x185c2dc83e30622 0x88c19e85650baa)) (q (w 0x2140a98233045e 0x1752080c33f057e 0xa3407c80830616 0xa242fb4083867a) (w 0xda42eb82510c16 0x14ba041c33d0106 0x26407cc52104b6 0x14a417484790a2e)))) (q (q (q (w 0x140c15f81010106 0x14a41c984668203 0xa2611b833e84b7 0x34c144808304b5) (w 0xafc23b84650202 0x1ec18980a08107 0xcfc08683510466 0x15fc03785c08143)) (q (w 0x186c16083590142 0xd9c19e85650bae 0xb841488283010a 0x1be1118083057e) (w 0xf242b380a7025d 0x51418583f70b7e 0xcf430783690bd2 0xf8c08881fe810b))) (q (q (w 0xf240c4810d06d6 0xcbc1b140a18356 0x159c0d583c9021a 0x82c37a40a786ce) (w 0x1c7c197810f03fe 0x29c05086ab021a 0xba423c83670aba 0x174196806b0896)) (q (w 0xe142f982bc8143 0xa1430582ad0a42 0xba420f80a106da 0xcb428b835f0a8a) (w 0xd841c980e500ba 0x20c04285290a06 0x7202ec06f057e 0xb1c02e401d827a))))) (q (q (q (q (w 0x4f4337843480df 0x65418d85168107 0x24043831f03fe 0xba423c852901da) (w 0x4f4037806b08ae 0x17407a805d0106 0x115419d83028107 0x1bc041800506be)) (q (w 0x7600e805c800b 0x14a4174847f049d 0x4f4002801d01a6 0x1bb40fd400580ba) (w 0x65408681d70236 0x90c15d835d0406 0x7600f823b0482 0x8ac189807f00f1))) (q (q (w 0x15ec05784530236 0xd440ac80fb0686 0x8cc3658005003e 0x176002801f02b2) (w 0x654125821709dd 0x14d411c86ed03ae 0x7c00e80fb00ba 0x76002806b08ae)) (q (w 0x46c03c81dd0219 0x21c1a1857b0626 0x35c23986cb0a72 0x56411983510a06) (w 0x7427a801f02a6 0x384277401d800a 0x8ec15d8203042e 0xa642cc405d8472)))) (q (q (q (w 0x75c0fb828b006e 0x1740e086ed0326 0xde29a8005003e 0x8e4037c23b01dd) (w 0x85421883a08107 0x57414a81d10a5e 0xa2c207835d0496 0x1bb401181d7032a)) (q (w 0x14d401b80830382 0x7c0358457003a 0x524365401d800a 0x1400f815906a2) (w 0x17040fa81408047 0x185c0c583ff07c6 0x5242b285d50746 0x1b2a01bc301067a))) (q (q (w 0x7401b8085803e 0x36c0eb40a1800a 0x8c18082390142 0x1400e8037018a) (w 0x64c0f88606806f 0x7401180370143 0x70c365401d800a 0x54c0ac8351021a)) (q (w 0x8e0028301003e 0x69c1ac86ed05a9 0xb8400f833d0aca 0x8e0028023035a) (w 0xbfa01bc0850009 0xbbc011803705ba 0x76002801d05c2 0x2e281800b0425)))))) (q (q (q (q (q (w 0xd4402f81510a5d 0x11b422a804f0016 0x1484174835f083e 0xaba005c01d0a06) (w 0x1ca011c049059a 0x2201bc1fb0406 0x2a413c40498246 0x80c10b84ef014a)) (q (w 0x48c0fb827880e7 0x1cc15981950086 0x17629a805d038e 0x1ce0d481a50dad) (w 0x75c02181230dd9 0x132c01184df00e6 0x1742818083036e 0x7400583530952))) (q (q (w 0x148a005c0050a66 0x11e422a80f9039a 0xd7c043841f08da 0x7f4281852105d2) (w 0x1b5c02f821b0386 0xc040a980bb021a 0x7843544023800a 0xaec01b82030d4e)) (q (w 0x17611c823b00d6 0xaca039c607050d 0x28402e40858556 0x74002800b0046) (w 0x46c0c486548017 0xdc035401d82a6 0x7041a6813e8047 0x2c0a9801d0046)))) (q (q (q (w 0x6540ba401d800a 0x159a011c23b06ba 0x8e401bc1c1069a 0x2c00e83370046) (w 0xf8c2ae401d800a 0x62403483cf03ca 0x8bc10d828703fa 0x2ec08680170466)) (q (w 0x176002830102a6 0xdc005801d0106 0x14005801d00ba 0x760ca81308017) (w 0x159a01bc2370015 0x11cc04381fd003a 0xdc00580d30a06 0x8d4002806b08ae))) (q (q (w 0xcc4002400b8016 0x85c0b2401d8016 0x8e411d82bb0492 0x115c07b80f50a66) (w 0x7429a800b00d6 0x10d40fb8192806f 0x1d7400e80370dda 0x80201bc00b000a)) (q (w 0x37402482310cda 0x2c01b805d81be 0x3740248193000a 0x2c002803701be) (w 0xcdc0118238806f 0x760028037003a 0x740e0802d0dd9 0xdc00580050eba))))) (q (q (q (q (w 0x14005805d003b 0x63406880088047 0x37c06e80490046 0x2c0028037003a) (w 0x27410180aa803b 0xcc411c823b0576 0x8e0058005003a 0x74005830d0009)) (q (w 0x14005875d0046 0x12410180848047 0x37c06e80ab0176 0x14005801d0046) (w 0x140c2578516800b 0x1cf40f6400b89ea 0x3ec04784e306b6 0x11e4225800b0a2e))) (q (q (w 0x14a4174806b083e 0xd42005c00504da 0x14d200ec005018e 0x8e03584570102) (w 0x3ac082804f07d9 0x3f427a8521047a 0x12ac014816309be 0x684174841f041a)) (q (w 0x8c29a806b08ae 0x2c29985030a2e 0x2e041801d00be 0x3fc1ad401d8466) (w 0x152412b82e908f2 0x75c044803b04a2 0x1413680090392 0xbb404c820e8047)))) (q (q (q (w 0xccc28b826d0a52 0x43c01181c5021a 0x141a3813b074e 0x8e00e800b036e) (w 0xa628b80f303d5 0xbc4150808702e5 0xa404482ed0376 0x1ac22581b70392)) (q (w 0xa600283a7021e 0xc9c28b803103d5 0x6dc014807700e2 0xe9c087806b0896) (w 0x2641544029800a 0x14a428b81eb03de 0x141d3810f0052 0x112c00e800b036e))) (q (q (w 0x1409d802300d6 0x9bc126400b803a 0x1c7c1be824c803b 0xa60a9868b0047) (w 0x1abc1a780cf0e45 0xa6c12982a507ca 0x6241c083c9058a 0x8bc066801d0052)) (q (w 0x87c0868159002e 0x714002800b02a6 0x87c086835506a2 0xb60a9800b000a) (w 0xf2c0f281190081 0x3f407d8357044e 0x87c086815900fe 0x5c066822f02a6))))))) (q (q (q (q (q (q (w 0x1413a83510016 0xb2c06b81ce8063 0xf3c385850309ea 0x9d41a8801700fa) (w 0xb4002800b0062 0x1bd439083608017 0x1ac255844b0a06 0x14a429a8517041a)) (q (w 0x20c005c2330016 0x7ac0878042802f 0x1ac255844b032a 0x6dc28b8535041a) (w 0x2e11b800b002e 0x5e035836b0a2d 0x145c125820d0a69 0x115c0058567032a))) (q (q (w 0xd1c004400b80d6 0xcd43a385b4805b 0x1aba018c0050016 0xa6c12982a5069e) (w 0x27c01483c9058a 0x6c00483430d1a 0xb6c2fd86d7028e 0x54c0ac85c90702)) (q (w 0x140058031024a 0x2e002800b0646 0x56c03c80cb0179 0x7141fc83ff03c6) (w 0x2f412c83628053 0x8c014803f03ba 0x54c1a0810d038a 0x76002800b003a)))) (q (q (q (w 0x79403c83e305f9 0x1b40f24023838a 0x714194832b07e6 0xfec23c822c8053) (w 0x1ec0f182e9011e 0x4341bf80290046 0x2c11781530682 0xc7403c4023800a)) (q (w 0xfe41ff81e30c12 0x4340e2802306fa 0x54c002800b0682 0x40c0cf835c8047) (w 0x10541f68491020a 0x3ec279852100a6 0x127c01281ed0412 0x145c23982eb0896))) (q (q (w 0x2f4281806b0802 0xdc41bf83f30bee 0x7402f81cb07d2 0xd0408683e3010e) (w 0x960058153000a 0x941be85bd07fd 0x714011806903ca 0x141a0810d045e)) (q (w 0x43c00e800b02a6 0x1ac12e85168047 0x1acc19440258a06 0x30c2d4402986fe) (w 0x1e417d802906fa 0x1acc31e40298bfe 0xdf40d8403186fe 0x9429480290062))))) (q (q (q (q (w 0x8c101803f03ba 0x4340e28159021e 0x2c0a980050682 0x761a8871f003a) (w 0x624044801704e1 0x2c1a0810d003a 0x12a00bc153000a 0x95c28185170132)) (q (w 0x49c13a83830a52 0x5e11b8017000a 0x7602b81430171 0x4ec21c816b0219) (w 0x1a6a011c005002e 0x94c1f185570692 0x75c0c981b50076 0x4ec011810b0012))) (q (q (w 0x8e00b80050016 0x96002805b0015 0x11e410185d10181 0x95c1be82e90566) (w 0x159c0ca81930c9a 0x1400580250a52 0x8e0118007002e 0x145a012c5c10015)) (q (w 0x112c014c5030056 0x14a4346810f00d6 0x1a7c0db8375004a 0x4ec08682430472) (w 0x960118017000a 0x1702015c16b0489 0xac11c869f06ea 0x9601280170016)))) (q (q (q (w 0x4ec086816b0471 0xa2015c017000a 0x1a34087802b036e 0x1ac012844b0a52) (w 0xa4a012c023000a 0xcf4383868d011e 0x6dc0ec81d507f6 0x1ac225806f0472)) (q (w 0x2c01180250a2e 0x72011c017000a 0x113c28b401d8c5a 0x14a4174841f0a06) (w 0x8c0698005003a 0xccc1678520803b 0x140c174841f01d2 0x34c002813b021a))) (q (q (w 0x7600b8023003a 0x170427780750441 0x34c23980870116 0x107c281844f0a52) (w 0x74069851705d2 0x5c1a3800b0046 0xb840ef4017800a 0x1400580170192)) (q (w 0xa1c10d8140802f 0x140058017024a 0x3b40b5869e8017 0x140a9802c802f) (w 0x5c00580dd01be 0x4f4022810b02a6 0xc8a00bc0050016 0x2c09e804502a6)))))) (q (q (q (q (q (w 0x10e2002c005002e 0x154437c814b00be 0x814028852f022a 0x9fc0d080130476) (w 0x1144035819d0a12 0x145c1af85610802 0x8140f5400b8a06 0x2c29940178372)) (q (w 0x6fc1ea400b800a 0x404d83df0886 0xa7c02c40018b12 0x61c1d68365022e) (w 0x7b200ec35f0ac2 0x5c255864307c2 0x1541a9841b0e76 0x81c0f54017809a))) (q (q (w 0xb4c17a40238372 0x44c006814f029a 0xd7c2a2836f073e 0xd4c20d81150046) (w 0x53c20a8718801b 0xb4416f8095026e 0xd4c25482eb076a 0xd7c2a2811506ee)) (q (w 0x1543aa851e8047 0x164c01184dd04ae 0xef40068305007a 0x14bc006c35f0a8a) (w 0xf3411c4025800a 0x9601285028053 0xbca015c00b0a2e 0x80c04c85290672)))) (q (q (q (w 0x106c08a81eb03de 0x1bd2016c00506a6 0xdec14082610272 0xc608a859306ee) (w 0xc2011c36f0045 0x123c231803186de 0xb40de870f082a 0xfa41de838d04a6)) (q (w 0xd4c20d835f0a8a 0x13402a8051022a 0x8c02a8521000a 0x8e00283e9077a) (w 0x1afc0ed402d8a5e 0x13f4002835f0a8a 0xac0168502806f 0x10541c7400b8016))) (q (q (w 0x61400a8281026e 0x145a00ac39f02c2 0xa04172400b8016 0xb6417282f48057) (w 0x1cfc140814f0712 0x4541cf835f0a8a 0x4541af85610302 0xee2978533005b)) (q (w 0x6f40f7806507b1 0x6041da800f0b12 0x45439f8389033a 0xec27e84ff06de) (w 0xd7c2a285610396 0x3e1a984a90836 0x95c16582c306c9 0x842ee82a302fe))))) (q (q (q (q (w 0x145a010c35f0a8a 0x3e0058005001e 0x5c201dc1150749 0x1244018403f8122) (w 0x14402a841508c6 0xfa408a83bd007e 0x82c1354027804e 0x1a0c29482b30406)) (q (w 0x1cfc1cf8385006e 0x151401d83b5004e 0x4541a9841b06be 0x3c01280050a5e) (w 0x6640cb871a804f 0x941f4802706de 0x3c1de800b0396 0x14bc08a835f0a8a))) (q (q (w 0x1be2005c517000a 0x3e0d0820503d2 0xe1c2c9802b06ed 0x9608a835f0a8a) (w 0xa7426c80ff09d1 0x22c174841f000a 0x32013c0d308e6 0x2c00280270046)) (q (w 0x340168024801b 0x11cc074804d004e 0x107c00580d3062a 0x145c281800505d2) (w 0x102c00785088017 0x14a429b851d0852 0x11cc22780870122 0x1004228805500a2)))) (w 0x3603584210a9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33800793647221845260266376651955508348863872319494),(2,46),(5,15436529822),(6,72544071820363624404434959),(8,6576889867),(9,1950085030084861966),(10,50180791007362712776514940834519564298),(11,5030547668012388994067462497755151),(12,1040449725315596335),(14,2271884920877496648501539398336522),(15,13893034119),(16,512543750439618861640041488399),(20,8892375576509901258906),(23,7464223873909382567510261274902572),(25,14161666199),(26,136901480063111),(28,136901480046743),(30,3154370577),(39,157235464626187),(45,136904701567183),(51,136903090692231),(53,432),(57,9187559539074112348339),(89,118211392823431),(90,15503909071),(91,1121528813870055600),(108,2080555027),(113,5838970933),(115,126458401448087),(116,157232243359758),(120,1117024664487059654),(129,111234457600773039487164461),(130,222104838832168),(131,1085467576962695215),(142,13355376662),(143,927828394858176559),(149,819747502366441519),(150,1035920284480225327),(154,9187564043225508987024),(170,8486322008208110379024),(176,6980165670),(179,43433863667734),(182,66523607801873),(183,1441182120482643985),(187,1080943078560489486),(192,1360149213027319846),(193,15975704609030874193934),(199,72544035498868365467181078),(200,1121528813870301390),(209,9187523502031762809013),(217,797231703320035375),(233,157240296464398),(249,26391433437198),(252,8855148803294063091727),(255,103371644007149792791822358),(268,15975704552955713871886),(274,9187564034428744695989),(276,16644243513),(287,274748167525040156),(291,179771359182854),(298,7504788688581221611257855404556303),(305,12027736552154121953286),(307,1121528813870039087),(308,126457662332966),(310,1117024664487125199),(312,1187864),(313,127007485730951),(315,75264524642103917632946326),(319,7583760431),(323,136901547188390),(327,1121528813870301360),(339,117651435413527),(344,62125561339918),(345,458800),(347,188022327394326),(348,1504246261309063182),(349,491576),(356,355825054036115463),(366,16174932169),(372,428),(373,2080555022),(375,136355616964815),(387,1040440377788645423),(388,8523364149785365889071),(391,235847324745742),(394,43433863667738),(395,12617969311018801094687),(396,9187564044321865908271),(400,8855364983772758269967),(418,7785300018),(421,131951059501103),(425,420),(430,491568),(436,9187514494833112236232),(441,136351656902704),(444,1121523315171246249),(453,1288077325875011598),(463,6912786470),(466,26391433527334),(472,12322780866295170981919),(479,3758481425),(480,175937967030319),(491,16106528815),(504,12214280217),(512,413),(523,1121528813870096557),(527,3514655),(528,3547439),(530,66528037232687),(539,3318087),(548,132506722107599),(549,3547447),(555,3547457),(556,15201202598604196995097),(558,190221350723610),(566,3514703),(569,2080587798),(571,416),(572,3514711),(575,3514715),(581,3416427),(596,3449203),(597,8120623152),(605,7932928714642528886919),(613,13651626560120932646962),(618,927828394320977935),(625,136351656902713),(633,1080949679992332315),(644,7583793199),(673,131951059410991),(679,3547423),(684,118209782210714),(705,127007553347719),(710,136349642858551),(712,10671570967),(740,132506654793897),(742,16174932170),(745,8486475169637500305608),(757,9187564034978970435768),(770,1540278906014392339),(775,136905372664009),(791,1121528813870244013),(795,136905372786886),(799,190221350682650),(802,222653185220614),(806,13893157002),(809,134702389682322),(812,8523224525001234464906),(825,136905372786854),(838,1040449175492542598),(841,118208171557011),(842,118208171556999),(851,9187577558973266985127),(863,1085482419764977679),(866,10671579270),(881,1540297598852866070),(885,114363102224523),(888,136904768422068),(892,6125438744705404038538038238920710),(903,1823983689688825871),(915,819738704729284624),(942,100615985512583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x412007c05b04d9 0x12aa011c48f0206 0x15428f801702fa 0x960be81ec802f) (w 0xbe43028263062d 0x127c01184370e1e 0x1004104820508f2 0x14413f850905d2)) (q (w 0x112c0124023884a 0x962c6806b06e6 0x9e00282b10a65 0x1401380550a41) (w 0x9f412382648057 0xa5c1d882b9009e 0xe2c2368371005b 0xbac04a8091000a))) (q (q (w 0x5c29082e9083e 0x14005802b04ce 0xa9c17540178a06 0xad4011402b801e) (w 0x4741834023800a 0x39401181f904e6 0xac007800d0a52 0x2c00b8371000a)) (q (w 0x137c07f8024801b 0x1b8c277400f800a 0x11c00740238a6a 0x264006826705d6) (w 0x2c00b80190a52 0x2e28b8503000a 0x3610e8121050d 0x154035821902cd)))) (q (q (q (w 0x60a00bc19d001f 0x2a012c54f03a6 0x5e2908005002e 0x5dc18a80fd09e5) (w 0x1400b83210a3a 0xc3c21e40178a06 0x135411c818501a6 0x9dc0ca81af02d2)) (q (w 0x1bc420b81f503e2 0x64408781a3021a 0xe44339800d0c6e 0x3600280170016) (w 0x4400e81790029 0x1ac210806106de 0xae0cb852f002b 0xfa40b38315001e))) (q (q (w 0x148400283bd00aa 0x3600b800b001a 0x15414b82c90059 0xb407f811e805b) (w 0x11b420f837109be 0x59c18a806105d2 0x2c002800f0336 0x18c0328344801f)) (q (w 0x3e0078520805b 0x14b400981970029 0x1ac02a831502ce 0x9a412f80008063) (w 0x4400e8179073e 0x4c1b781970332 0xc5403080310a5e 0xef40f3805502ce))))) (q (q (q (q (w 0xd4c254806b08ae 0x5c0058521000a 0x6281800d001e 0x65c0ce80150a55) (w 0xfa417580e9004a 0x36174841f00d6 0x8fc06a802d08e5 0xf6c099815f0df2)) (q (w 0x43c353812d0302 0x67410181d1050e 0x1ac210827f0a12 0x95404980d8801f) (w 0x6040a6802f0752 0x80c0e88287021e 0xf5c294827f0a12 0x127c1f481e70a66))) (q (q (w 0x10841a984a90802 0x14013805b00d6 0x7c4014401186e2 0x34c0ca814b016e) (w 0x10840748025030e 0x4e339810f0722 0xe4400986bf0891 0x107c03580050022)) (q (w 0x46005800105d2 0x34028800f0a65 0x92006c00500ce 0x1417580e90056) (w 0x1ac174841f07d2 0xecc1d7400f877a 0xacc0ca817b079e 0xc6414a82870406)))) (q (q (q (w 0x3c35f8449058a 0x11dc2458011001a 0x2c0008067000a 0x4b408486f08017) (w 0xaea006c2870632 0x1914082821101c6 0x14940cb8199012e 0x3a415881f30a62)) (q (w 0x14174841f05d6 0xadc04684ee801f 0x3c412b84df01fe 0x11c29482e908f2) (w 0x4002826d001e 0xdbc010400f8016 0xac40ce852f0a6a 0x2c0078533000a))) (q (q (w 0x1164138400f8002 0xf4170852909be 0x1420080b50a6a 0x46000800f0016) (w 0x2c00882ef001d 0x4aa000c5030002 0x13ba005c68d06f2 0x1932007c3c10416)) (q (w 0x63a008c0ed0036 0x28c271830904fe 0x1a32009c0ed010e 0xb5c1124015820e) (w 0x8e40ab86eb021a 0xfec1ff86530736 0xefc1ae82030476 0x39c00481550336)))))) (q (q (q (q (q (w 0x2b4002830904ae 0x9ec32640098002 0x1a54000401785ba 0x7607b80008037) (w 0x1ac28b8457001d 0x137a012c0050043 0xa61018027877e 0xda42e982e70bd6)) (q (w 0x9408386730c1e 0x9600e8005067a 0x94015c4e3004d 0x145a012c005003a) (w 0x2fc076400f801e 0x960008025005b 0x11e40ff83f1004d 0xf02017c52905d2))) (q (q (w 0xbc00a800b09c6 0x115c00e80ed010e 0x4012869300d6 0x5b4273400b800a) (w 0x8e200ac52709ae 0xe940a580ed0072 0x8ec1018287021e 0x962a1834b0566)) (q (w 0x644006c0290019 0xc60028001004a 0xc401bc229004d 0x4005855901ee) (w 0x24010400b800a 0x407b833d064a 0x260058033000a 0x3b400482ef0025)))) (q (q (q (w 0x400580050032 0x4e000802d0013 0x140078267002d 0x115c00980070016) (w 0x14015800900d6 0x2003c00101ee 0x17240d940098ab2 0x94006828f0c5e)) (q (w 0x36000800501ee 0xba423c80230029 0x2400680ed010e 0x400580f7000e) (w 0x2600d8007800a 0x8409a8591005d 0x3dc00180050022 0xe0048001000e))) (q (q (w 0xc27180f7004d 0x1c3ae8001000a 0xe00080f50002 0x13ba003c07303f9) (w 0x9c393851702de 0x74002806b08ae 0x37c32c80068013 0xa4000800301ba)) (q (w 0x400186c50162 0x1b140014007800a 0x4a4339400b8002 0x11740b08522801b) (w 0x43c0db83850996 0xa1c25d81fd0de2 0x9c23f84a90406 0xd405882e906a6))))) (q (q (w 0x1c005800d01a6 0x4001801d0012 0x7401b4007800a 0x407a8005000e) (w 0x2600f800a800f 0x1401080670d89 0x2e0008003000e 0x14a4174847f0c7d)) (q (w 0x1b142e680b3052a 0x2c000800301a6 0x24010400b800e 0xbba002c007000a) (w 0x1436282e10b06 0x2c00380010006 0x101ea 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h32 h55 h59 h62 h71 h80 h96 h112 h117 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u93 := (R (R (R Z4064 u29 29) u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u53 := (R (R (R Z4161 u62 62) u117 117) u126 126)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u57 := (R (R (R Z4166 u62 62) u121 121) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1393 u95 95) u123 123),(R Z3123 u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z497,(R u34 Z1802 34),Z3756,Z497⟩,⟨(R (R u80 Z824 80) u96 96),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3979,(R (R u80 Z824 80) u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1436,Z3339,(R Z191 u66 66)⟩,⟨Z542,(R u34 Z1917 34),Z3829,Z542⟩,⟨Z952,Z2205,(R (R Z4113 u62 62) u126 126),Z952⟩,⟨(R u32 Z1200 32),(R Z2695 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R Z296 u66 66),(R u93 Z1532 93),Z3553,(R Z296 u66 66)⟩,⟨Z563,(R (R Z2005 u111 111) u119 119),Z3881,Z563⟩,⟨(R u82 Z1007 82),Z2257,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u93 Z1262 93),(R Z2881 u55 55),(R u93 Z1262 93),(R u93 Z1262 93)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1768 u33 33),Z3649,(R u1 Z417 1)⟩,⟨(R Z666 u109 109),(R u112 Z2045 112),Z3919,(R Z666 u109 109)⟩,⟨(R u18 Z1083 18),(R u63 (R u45 Z2398 45) 63),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),(R (R Z2991 u50 50) u62 62),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1399 32),(R u63 (R u32 Z3271 32) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z516,(R u98 Z1828 98),Z3787,Z516⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z4030,(R u82 Z907 82)⟩,⟨Z1156,Z2654,Z1156,Z1156⟩⟩,⟨⟨(R u1 Z207 1),(R Z1445 u96 96),Z3464,(R u1 Z207 1)⟩,⟨Z548,(R u98 Z1942 98),Z3837,Z548⟩,⟨Z963,(R (R Z2221 u111 111) u123 123),(R (R Z4123 u62 62) u126 126),Z963⟩,⟨Z1214,(R u53 Z2707 53),Z1214,Z1214⟩⟩,⟨⟨Z309,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3577,Z309⟩,⟨(R u80 Z597 80),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3885,(R u80 Z597 80)⟩,⟨(R u82 Z1012 82),(R u112 Z2266 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1285 u81 81) u121 121),Z2904,(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1778,Z3683,(R u65 Z434 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z2053,Z3934,(R (R Z748 u16 16) u31 31)⟩,⟨(R u82 Z1103 82),(R u112 (R u80 Z2474 80) 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1349,Z3071,Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1407 32),Z3319,(R u1 Z101 1)⟩,⟨Z524,(R u98 Z1839 98),Z3800,Z524⟩,⟨Z924,(R u98 Z2163 98),Z4044,Z924⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2678,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u93 Z1490 93),Z3493,(R u65 Z237 65)⟩,⟨Z555,(R u98 Z1950 98),Z3858,Z555⟩,⟨(R Z969 u81 81),Z2231,Z4163,(R Z969 u81 81)⟩,⟨Z1227,(R (R (R u53 Z2726 53) u55 55) u61 61),Z1227,Z1227⟩⟩,⟨⟨Z317,(R u98 Z1736 98),Z3614,Z317⟩,⟨Z615,Z2030,Z3900,Z615⟩,⟨(R (R Z1044 u17 17) u29 29),(R (R u45 Z2297 45) u61 61),(R (R Z1044 u17 17) u29 29),(R (R Z1044 u17 17) u29 29)⟩,⟨(R u18 Z1299 18),(R (R Z2910 u119 119) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z446 65),Z1790,Z3716,(R u65 Z446 65)⟩,⟨(R u112 (R u80 Z807 80) 112),Z2060,Z3955,(R u112 (R u80 Z807 80) 112)⟩,⟨(R u82 Z1114 82),Z2594,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1369,(R Z3096 u59 59),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1423,Z3328,(R u65 Z128 65)⟩,⟨Z531,Z1882,Z3813,Z531⟩,⟨Z937,(R Z2195 u59 59),Z4103,Z937⟩,⟨(R u32 Z1187 32),Z2690,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z276,(R (R u93 Z1494 93) u95 95),Z3524,Z276⟩,⟨Z559,(R Z1982 u55 55),Z3866,Z559⟩,⟨(R u18 Z985 18),Z2252,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u57 Z1239 57),(R (R (R Z2801 u114 114) u117 117) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u80 Z393 80),Z1754,Z3620,(R u80 Z393 80)⟩,⟨(R u45 Z631 45),Z2041,Z3912,(R u45 Z631 45)⟩,⟨(R u93 Z1063 93),(R u112 Z2370 112),(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨(R u82 Z1323 82),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z455,(R Z1795 u97 97),Z3722,Z455⟩,⟨(R u80 Z814 80),(R u57 Z2080 57),Z3969,(R u80 Z814 80)⟩,⟨Z1130,(R (R Z2619 u55 55) u59 59),Z1130,Z1130⟩,⟨(R Z1388 u95 95),(R (R Z3119 u123 123) u128 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R u63 Z3235 63),(R u65 Z24 65)⟩,⟨(R Z507 u66 66),(R u34 Z1811 34),Z3763,(R Z507 u66 66)⟩,⟨(R u18 Z890 18),(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3980 u62 62) u126 126),(R u18 Z890 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1440,Z3341,Z194⟩,⟨Z545,(R u98 Z1932 98),Z3830,Z545⟩,⟨Z960,Z2211,Z4118,Z960⟩,⟨(R u32 Z1202 32),(R Z2696 u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R Z298 u66 66),(R u93 Z1534 93),Z3559,(R Z298 u66 66)⟩,⟨Z564,(R (R Z2006 u71 71) u111 111),Z3882,Z564⟩,⟨(R u82 Z1009 82),Z2259,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1264,(R Z2883 u55 55),Z1264,Z1264⟩⟩,⟨⟨(R u1 Z420 1),(R Z1769 u33 33),Z3651,(R u1 Z420 1)⟩,⟨Z722,(R u112 Z2046 112),Z3923,Z722⟩,⟨(R u18 Z1087 18),(R u63 Z2399 63),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u82 Z1334 82),Z3007,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1400 32),(R u63 (R u32 Z3273 32) 63),Z88⟩,⟨Z518,(R u98 Z1829 98),Z3789,Z518⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),(R (R Z4033 u62 62) u126 126),(R u82 Z910 82)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2656,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1446 u96 96),Z3465,(R u1 Z211 1)⟩,⟨Z550,(R u98 Z1943 98),Z3840,Z550⟩,⟨(R Z964 u81 81),(R (R Z2222 u111 111) u123 123),Z4154,(R Z964 u81 81)⟩,⟨Z1215,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1215,Z1215⟩⟩,⟨⟨Z310,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3579,Z310⟩,⟨(R u80 Z598 80),Z2011,Z3886,(R u80 Z598 80)⟩,⟨Z1023,(R u112 Z2268 112),Z1023,Z1023⟩,⟨Z1288,(R (R Z2906 u119 119) u128 128),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z440 65),Z1779,Z3684,(R u65 Z440 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R u112 Z2054 112),Z3936,(R (R Z749 u16 16) u31 31)⟩,⟨(R u82 Z1107 82),(R u112 (R u80 Z2479 80) 112),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3087,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1411 32),Z3323,(R u1 Z102 1)⟩,⟨Z525,(R u98 Z1840 98),Z3803,Z525⟩,⟨Z926,Z2170,Z4046,Z926⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2679,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u125 (R u93 Z1491 93) 125),Z3495,(R u65 Z238 65)⟩,⟨Z556,Z1955,Z3860,Z556⟩,⟨Z970,Z2233,(R (R Z4164 u62 62) u126 126),Z970⟩,⟨(R Z1229 u96 96),Z2753,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z318,(R u98 Z1739 98),Z3616,Z318⟩,⟨Z618,(R Z2033 u48 48),Z3901,Z618⟩,⟨(R u93 Z1051 93),(R (R u45 Z2302 45) u61 61),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u18 Z1306 18),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z447 65),Z1791,Z3718,(R u65 Z447 65)⟩,⟨(R u80 Z808 80),Z2064,Z3957,(R u80 Z808 80)⟩,⟨(R u82 Z1115 82),Z2610,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1370,Z3111,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1424,Z3333,(R u65 Z129 65)⟩,⟨Z536,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3817,Z536⟩,⟨Z948,(R Z2196 u59 59),Z4108,Z948⟩,⟨(R u32 Z1190 32),Z2691,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z277,Z1500,Z3540,Z277⟩,⟨Z560,(R Z1983 u55 55),Z3868,Z560⟩,⟨(R u82 Z997 82),(R u112 Z2254 112),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u57 Z1245 57),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u80 Z399 80),Z1763,Z3633,(R u80 Z399 80)⟩,⟨(R u45 Z633 45),(R u112 Z2042 112),Z3914,(R u45 Z633 45)⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R Z2380 u109 109) u126 126),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨(R u82 Z1325 82),Z2965,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z488,(R Z1796 u97 97),Z3724,Z488⟩,⟨(R u112 (R u80 Z816 80) 112),Z2094,Z3970,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1132,(R (R Z2620 u55 55) u59 59),Z1132,Z1132⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1395 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z25 65)⟩,⟨(R Z510 u66 66),(R u98 Z1826 98),Z3784,(R Z510 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2125 34),Z4023,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2647,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1441 u96 96),Z3424,(R u1 Z205 1)⟩,⟨Z546,(R u98 Z1936 98),Z3833,Z546⟩,⟨Z961,(R (R Z2217 u111 111) u123 123),Z4120,Z961⟩,⟨Z1211,(R Z2697 u114 114),Z1211,Z1211⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1552 u96 96) u126 126),Z3572,(R Z299 u66 66)⟩,⟨Z565,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3883,Z565⟩,⟨(R u82 Z1010 82),(R u112 Z2261 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u93 Z1267 93),(R Z2884 u55 55),(R u93 Z1267 93),(R u93 Z1267 93)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1770 u33 33),Z3680,(R u1 Z421 1)⟩,⟨Z735,Z2047,Z3928,Z735⟩,⟨(R u18 Z1089 18),(R u63 Z2401 63),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1337,(R (R (R Z3012 u114 114) u121 121) u126 126),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1401 32),Z3317,(R u1 Z99 1)⟩,⟨Z519,(R u98 Z1836 98),Z3791,Z519⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),Z4038,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2671 u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u125 (R u93 Z1480 93) 125),Z3467,(R u1 Z212 1)⟩,⟨Z551,(R u98 Z1948 98),Z3848,Z551⟩,⟨(R Z966 u81 81),Z2223,Z4156,(R Z966 u81 81)⟩,⟨Z1218,(R (R (R u53 Z2722 53) u55 55) u61 61),Z1218,Z1218⟩⟩,⟨⟨Z314,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3602,Z314⟩,⟨(R u80 Z604 80),Z2021,Z3895,(R u80 Z604 80)⟩,⟨(R u53 Z1027 53),Z2269,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u18 Z1293 18),(R (R Z2907 u119 119) u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z441 65),Z1780,Z3686,(R u65 Z441 65)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2056,Z3938,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z3092 u59 59),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1412 32),Z3325,(R u1 Z103 1)⟩,⟨Z529,Z1852,Z3806,Z529⟩,⟨Z935,(R Z2191 u59 59),Z4048,Z935⟩,⟨Z1182,Z2680,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u125 (R u93 Z1492 93) 125),Z3496,(R u65 Z239 65)⟩,⟨Z557,Z1958,Z3861,Z557⟩,⟨(R u18 Z972 18),Z2239,(R (R Z4167 u62 62) u126 126),(R u18 Z972 18)⟩,⟨(R Z1234 u96 96),(R (R Z2779 u50 50) u62 62),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z320,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3617,Z320⟩,⟨Z619,(R u112 Z2039 112),Z3906,Z619⟩,⟨Z1052,Z2329,Z1052,Z1052⟩,⟨(R u82 Z1316 82),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1792,Z3719,(R u65 Z450 65)⟩,⟨(R u112 (R u80 Z810 80) 112),(R u57 Z2074 57),(R (R Z3960 u62 62) u126 126),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u82 Z1120 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1375,Z3117,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1429,Z3335,(R u65 Z130 65)⟩,⟨Z539,Z1905,Z3823,Z539⟩,⟨Z950,Z2198,Z4110,Z950⟩,⟨(R u32 Z1191 32),Z2693,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z281,(R u32 Z1512 32),Z3542,Z281⟩,⟨Z561,(R Z1984 u55 55),Z3875,Z561⟩,⟨(R u82 Z998 82),(R u112 Z2255 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u57 Z1251 57),Z2859,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z402 u71 71),Z1764,Z3635,(R Z402 u71 71)⟩,⟨(R u93 Z656 93),Z2043,Z3916,(R u93 Z656 93)⟩,⟨Z1076,(R u63 (R u45 Z2394 45) 63),Z1076,Z1076⟩,⟨(R u82 Z1328 82),(R u57 Z2968 57),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z489,(R u34 Z1800 34),Z3735,Z489⟩,⟨(R u112 (R u80 Z818 80) 112),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3975,(R u112 (R u80 Z818 80) 112)⟩,⟨Z1135,Z2630,Z1135,Z1135⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3121 u123 123),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1398,(R u63 Z3269 63),(R u65 Z28 65)⟩,⟨Z512,(R u98 Z1827 98),Z3786,Z512⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z4028,(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2652,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1443 u96 96),Z3463,(R u1 Z206 1)⟩,⟨Z547,(R u98 Z1937 98),Z3835,Z547⟩,⟨Z962,(R (R Z2219 u111 111) u123 123),Z4122,Z962⟩,⟨Z1212,(R Z2699 u114 114),Z1212,Z1212⟩⟩,⟨⟨Z308,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3575,Z308⟩,⟨Z575,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3884,Z575⟩,⟨(R u82 Z1011 82),Z2265,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u93 Z1273 93),Z2898,(R u93 Z1273 93),(R u93 Z1273 93)⟩⟩,⟨⟨(R u1 Z423 1),Z1777,Z3682,(R u1 Z423 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R u112 Z2051 112),Z3929,(R (R Z747 u16 16) u31 31)⟩,⟨(R u18 Z1094 18),(R u63 Z2402 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1341,(R (R (R Z3016 u114 114) u121 121) u126 126),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1406 32),Z3318,(R u1 Z100 1)⟩,⟨Z522,(R u98 Z1837 98),Z3799,Z522⟩,⟨Z917,(R u98 Z2160 98),Z4039,Z917⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2673 u50 50),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R u125 (R u93 Z1482 93) 125),Z3488,(R u65 Z226 65)⟩,⟨Z554,(R u98 Z1949 98),Z3854,Z554⟩,⟨(R Z967 u81 81),Z2226,(R (R Z4157 u62 62) u126 126),(R Z967 u81 81)⟩,⟨Z1224,(R (R (R u53 Z2724 53) u55 55) u61 61),Z1224,Z1224⟩⟩,⟨⟨Z315,(R u98 Z1735 98),Z3613,Z315⟩,⟨(R u80 Z610 80),Z2027,Z3897,(R u80 Z610 80)⟩,⟨(R u53 Z1039 53),Z2273,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u18 Z1297 18),(R (R Z2909 u119 119) u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z443 65),Z1789,Z3691,(R u65 Z443 65)⟩,⟨(R u80 Z804 80),(R u112 Z2057 112),(R (R Z3939 u62 62) u126 126),(R u80 Z804 80)⟩,⟨(R u82 Z1113 82),(R u57 (R u53 Z2499 53) 57),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3093 u59 59),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1413 32),Z3327,(R u65 Z118 65)⟩,⟨Z530,(R u53 (R u45 Z1866 45) 53),Z3810,Z530⟩,⟨Z936,(R Z2193 u59 59),(R (R Z4049 u62 62) u126 126),Z936⟩,⟨(R u32 Z1184 32),Z2682,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R Z244 u71 71),(R u125 (R u93 Z1493 93) 125),Z3517,(R Z244 u71 71)⟩,⟨Z558,(R Z1979 u55 55),Z3864,Z558⟩,⟨(R u18 Z983 18),(R u112 Z2250 112),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1235,Z2795,Z1235,Z1235⟩⟩,⟨⟨Z353,Z1746,Z3619,Z353⟩,⟨(R u45 Z622 45),Z2040,Z3907,(R u45 Z622 45)⟩,⟨(R u93 Z1057 93),(R u112 Z2368 112),(R u93 Z1057 93),(R u93 Z1057 93)⟩,⟨(R u82 Z1322 82),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1794 u97 97),Z3721,(R u65 Z452 65)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u57 (R u45 Z2076 45) 57),Z3964,(R u112 (R u80 Z812 80) 112)⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z1129,Z1129⟩,⟨Z1381,(R (R Z3118 u123 123) u128 128),Z1381,Z1381⟩⟩⟩,⟨⟨⟨Z172,Z1430,Z3337,Z172⟩,⟨Z541,(R u34 Z1911 34),Z3826,Z541⟩,⟨Z951,Z2200,Z4112,Z951⟩,⟨(R u32 Z1197 32),(R Z2694 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1525 u29 29) u62 62),Z3543,(R Z294 u66 66)⟩,⟨Z562,Z1985,Z3880,Z562⟩,⟨(R u82 Z1000 82),(R u112 Z2256 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1256 u17 17) u29 29),Z2872,(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨Z406,Z1765,Z3644,Z406⟩,⟨(R u93 Z658 93),Z2044,(R (R Z3917 u62 62) u126 126),(R u93 Z658 93)⟩,⟨(R u18 Z1081 18),(R u63 (R u45 Z2396 45) 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1329 82),(R u57 Z2969 57),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z491,(R u34 Z1801 34),Z3739,Z491⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R Z2112 u97 97) u109 109),Z3977,(R u112 (R u80 Z821 80) 112)⟩,⟨Z1141,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1141,Z1141⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
