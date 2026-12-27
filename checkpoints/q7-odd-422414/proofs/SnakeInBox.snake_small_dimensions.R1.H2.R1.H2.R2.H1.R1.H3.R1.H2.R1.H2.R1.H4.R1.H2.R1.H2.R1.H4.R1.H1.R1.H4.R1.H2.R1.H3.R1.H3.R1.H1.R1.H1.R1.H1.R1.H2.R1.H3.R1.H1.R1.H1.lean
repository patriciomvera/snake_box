import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136353267253326) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 14027432077) (lf 139104933028083)) (node (lf 113811198697607) (lf 102816619602099) (lf 16443416787) (lf 3277083)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1135028616763703452) (lf 3440987)) (node (lf 12081004712) (lf 1630279) (lf 1062978719843958954) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 1982578) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 114912858267791) (lf 1693419987324829752)) (node (lf 3422773267) (lf 4094107701) (lf 12617996333166656897046) (lf 3359023)) (node (lf 14698111123) (lf 103916399583387) (lf 57731273482279) (lf 3391851)) (node (lf 100617059360903) (lf 1035941177416278150) (lf 132507057873101) (lf 138548666662936))) (node (node (lf 10403045515) (lf 3288719405) (lf 132505178546321) (lf 16980549853)) (node (lf 954862087250813074) (lf 31339772796951) (lf 12691900403601361141784) (lf 3391803)) (node (lf 121508719763613) (lf 8389107757) (lf 66528037642343) (lf 3473779)) (node (lf 15637749927) (lf 1663051) (lf 132507057660081) (lf 1425454))) (node (node (lf 43433863536651) (lf 132503030800529) (lf 133605361377491) (lf 3195139)) (node (lf 14429642899) (lf 1515577) (lf 120960977617050) (lf 3162439)) (node (lf 10335993998) (lf 4228309039) (lf 1117024664621465800) (lf 3416479)) (node (lf 10994520702001000833034) (lf 129207314768011) (lf 134706483585203) (lf 113262180548666)))) (node (node (node (node (lf 9799024774) (lf 126458199326806) (lf 9799024774) (lf 9799024774)) (lf 4094042157) (lf 1695823) (lf 139104664576181)) (node (lf 44532435656719) (lf 133603213615283) (lf 14564368533) (lf 3244321)) (node (lf 1269787) (lf 1116994424628740248) (lf 6376087631) (lf 3514795)) (node (lf 30239724199943) (lf 12027736546106405347334) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112670088899674150) (lf 114363102478478) (lf 136905641107641)) (node (lf 10403111059) (lf 12416622771) (lf 119311441748167) (lf 3506479)) (node (lf 120409073868947) (lf 103366643826842) (lf 1612345848116068390) (lf 3178861)) (node (lf 819750800968704134) (lf 5973352521) (lf 130307900154029) (lf 113260167282716))) (node (node (lf 13624369291) (lf 7583703087) (lf 50033618231379) (lf 16980353213)) (node (lf 47832446984211) (lf 11437260579666835849238) (lf 119311441666201) (lf 3522875)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 66527500754985) (lf 3309941)) (node (lf 12416524425) (lf 50033081278475) (lf 16174948529) (lf 133052584837166))) (node (node (lf 96216999387275) (lf 1080961228892078224) (lf 981902380739747986) (lf 3326211)) (node (lf 14429905047) (lf 3825655833) (lf 1810525) (lf 3440975)) (node (lf 2214797329) (lf 3825606689) (lf 1117024664621220008) (lf 3441023)) (node (lf 96218878664843) (lf 1053962173263995018) (lf 134156727763122) (lf 128655343566906)))) (node (node (node (node (lf 4764852231) (lf 126458467762266) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 52232104534031) (lf 1135041812513849524)) (node (lf 114910844690577) (lf 133603213598867) (lf 52232775721043) (lf 3260709)) (node (lf 10537361547) (lf 33539064487979) (lf 194620672491619) (lf 3408231)) (node (lf 10847144907794660253702) (lf 113812943986823) (lf 68726792478797) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 62127843434573) (lf 1121530463204868280)) (node (lf 14161240211) (lf 12685090997) (lf 118761685926086) (lf 3309875)) (node (lf 51131384569883) (lf 1548349) (lf 128108608413863) (lf 3375473)) (node (lf 3288670247) (lf 14564270279) (lf 62129722695729) (lf 128653330300956))) (node (node (lf 95118293049483) (lf 3288670225) (lf 50033618214931) (lf 778303)) (node (lf 118207768879251) (lf 101717107859607) (lf 1794139) (lf 3440961)) (node (lf 10805797007) (lf 139100905906333) (lf 13282196222757367775272) (lf 3408249)) (node (lf 1400875) (lf 129206509478091) (lf 64329148424243) (lf 113261912113206))) (node (node (lf 11745239183) (lf 63225878454323) (lf 1744981) (lf 3482023)) (node (lf 31337759301653) (lf 66524279136281) (lf 121510733455517) (lf 3408215)) (node (lf 10805780625) (lf 1441185969645944864) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 102816082649227) (lf 7315529805) (lf 66528306159669) (lf 138550948364346)))) (node (node (node (node (lf 10134560903) (lf 138553095848026) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 12322848423588720590862) (lf 66528306077753)) (node (lf 3422724115) (lf 1089973376620322962) (lf 52232641470487) (lf 3309863)) (node (lf 120407060603027) (lf 11584834534455803985946) (lf 15705358563) (lf 3228009)) (node (lf 127005338443943) (lf 118211393151111) (lf 13429734148749316948012) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 114912858316945) (lf 1711436585663037500)) (node (lf 29139004497941) (lf 16443220149) (lf 1777753) (lf 3473719)) (node (lf 121506572230797) (lf 8389107771) (lf 1044962122311188646) (lf 3539313)) (node (lf 7046897705) (lf 15638077641) (lf 1657386792527724592) (lf 100067235512366))) (node (node (lf 918828892453732493) (lf 132503030849709) (lf 118211795902611) (lf 2040049)) (node (lf 100615582834823) (lf 101167352135830) (lf 12765570287955624935450) (lf 3178821)) (node (lf 87971266216078) (lf 516151) (lf 132506789404841) (lf 3187075)) (node (lf 32438747488267) (lf 129206375243915) (lf 1666395641519685682) (lf 128655075131446))) (node (node (lf 13892706443) (lf 63225610002451) (lf 7852499029) (lf 3211529)) (node (lf 101715631349911) (lf 101717107974297) (lf 139103053717661) (lf 3539287)) (node (lf 160532187676712) (lf 1679561) (lf 130307900137643) (lf 113259361976336)) (node (lf 837765199746654346) (lf 15906480331) (lf 68727597867061) (lf 126457662455886))))) (node (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 15906611405) (lf 136905641320661)) (node (lf 13892968591) (lf 100617462112403) (lf 14295916693) (lf 3391773)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 1135028616763637916) (lf 3473755)) (node (lf 1368103) (lf 56630151028807) (lf 129758144315562) (lf 128652524994576))) (node (node (node (lf 11208417415) (lf 2031736) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 113813078204559) (lf 16712114409)) (node (lf 10134659219) (lf 3825639445) (lf 12617969311018801217558) (lf 3408175)) (node (lf 12550627467) (lf 102816351084699) (lf 57731273252903) (lf 3441003)) (node (lf 127005875364007) (lf 1035945575462789254) (lf 132507057873069) (lf 95667980976156))) (node (node (lf 11476787339) (lf 62125695688749) (lf 941365585509941392) (lf 16980549821)) (node (lf 954862087519273109) (lf 30239992635415) (lf 136903762043093) (lf 3440955)) (node (lf 6936696433977169445004) (lf 8389107741) (lf 62129454243913) (lf 3506547)) (node (lf 12416589993) (lf 50033081294923) (lf 16175145169) (lf 126455514972206))) (node (node (lf 43433863536647) (lf 1080961229026328744) (lf 120410953375891) (lf 3260675)) (node (lf 118209782145171) (lf 3825655861) (lf 120960977551514) (lf 3342663)) (node (lf 1318945) (lf 4094107697) (lf 1117024664621465768) (lf 3359103)) (node (lf 10994736874783114616842) (lf 1053962173398221003) (lf 133605898215603) (lf 119859250413626)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 44535523106831) (lf 134706483601589)) (node (lf 44533509398543) (lf 102816619585683) (lf 16443482325) (lf 3178789)) (node (lf 50031738724379) (lf 1116994424628641944) (lf 6376054863) (lf 3162467)) (node (lf 56628540203047) (lf 12027736550504451858438) (lf 68727060930667) (lf 85772107743256))) (node (node (node (lf 9740205152083120300038) (lf 133056342933606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11142112670088899674126) (lf 114363102445710) (lf 16712016089)) (node (lf 12013723795) (lf 12685058227) (lf 119311441748119) (lf 3522863)) (node (lf 120409073868939) (lf 103366643761306) (lf 1612345298024710182) (lf 3244397)) (node (lf 1035923583082487942) (lf 7047094345) (lf 1135037413930401964) (lf 119857237147676))) (node (node (lf 13624500363) (lf 62125695688721) (lf 63227757764691) (lf 139104664395965)) (node (lf 47832446984199) (lf 11437260579116744491030) (lf 136903762043033) (lf 3350935)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 66528037642313) (lf 3342709)) (node (lf 15637881001) (lf 58829174300683) (lf 1085497268139327664) (lf 136351119769646))) (node (node (lf 9731956871) (lf 1466419) (lf 1089988771796639890) (lf 3350935)) (node (lf 118209782145159) (lf 8120639543) (lf 68725718605853) (lf 3457359)) (node (lf 1297054836503805968) (lf 11806195463340117327904) (lf 1925227) (lf 3473791)) (node (lf 129204361732267) (lf 6241755211) (lf 133605831098546) (lf 131953878499386)))) (node (node (node (node (lf 2617434119) (lf 128657491050586) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 52232104501263) (lf 1135043461982617780)) (node (lf 7674566190327676371080) (lf 837769598330101906) (lf 52232775721031) (lf 3309861)) (node (lf 12550643867) (lf 32439015923739) (lf 194621209362531) (lf 3424615)) (node (lf 10847144912192706764806) (lf 127008023060679) (lf 68726792478765) (lf 117657945423896))) (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 62127843434569) (lf 2072701)) (node (lf 14161436819) (lf 12416622741) (lf 118761685926038) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 127008828350631) (lf 3441009)) (node (lf 3825541159) (lf 15638012103) (lf 62129454063665) (lf 131951865233436))) (node (node (lf 112711552966797) (lf 7583703081) (lf 63227757748243) (lf 25636356158)) (node (lf 10268893319) (lf 100617327796375) (lf 12765570287955625001034) (lf 3473729)) (node (lf 10805764239) (lf 1135011022429913260) (lf 13282196226605859799080) (lf 3424633)) (node (lf 32438747504683) (lf 113813212455051) (lf 63228563054643) (lf 119858981978166))) (node (node (lf 13892722831) (lf 63225475784723) (lf 6241820755) (lf 3514795)) (node (lf 48932092911641) (lf 8120639541) (lf 139103053766861) (lf 3424599)) (node (lf 88521223381137) (lf 1441185969377509408) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 129205167055019) (lf 7315628109) (lf 68727329415253) (lf 117661569302606)))) (node (node (node (node (lf 11208302727) (lf 1884262) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 12322848423038629232654) (lf 1693419988130267224)) (node (lf 5570207763) (lf 3825639475) (lf 47834326425623) (lf 3162411)) (node (lf 102814874558603) (lf 11584834533905444192282) (lf 16242229475) (lf 3309929)) (node (lf 100616656707719) (lf 127007486173319) (lf 13429788191944845393964) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 132505178595529) (lf 1711436585662906428)) (node (lf 10182981059645553156114) (lf 9002857885867424759956) (lf 66526426882133) (lf 3506487)) (node (lf 121508719730843) (lf 68723570860085) (lf 127558852591782) (lf 3359091)) (node (lf 11879653543) (lf 15638143177) (lf 1657386792259289136) (lf 102266258800686))) (node (node (lf 1171471) (lf 97318524493969) (lf 133605361361107) (lf 16913465584)) (node (lf 118207768879239) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3227973)) (node (lf 10738679958) (lf 516143) (lf 136904835915977) (lf 3219847)) (node (lf 58827831894059) (lf 129207314800843) (lf 1666395090623021106) (lf 131953610063926))) (node (node (lf 113811198697611) (lf 11289668611578937106450) (lf 7852433429) (lf 3211535)) (node (lf 119307817394325) (lf 136901614297269) (lf 139103053652125) (lf 3178841)) (node (lf 1417385) (lf 1745097) (lf 129207851638955) (lf 117657408552976)) (node (lf 1053944579064430763) (lf 13758980237) (lf 13724918087124272185396) (lf 128656685744206))))) (node (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 14832738445) (lf 136905641320629)) (node (lf 7600842263877932630150) (lf 133602945179827) (lf 14832836821) (lf 3490077)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 1135028616360984732) (lf 3490139)) (node (lf 30239724216359) (lf 56630687948871) (lf 1062978719843958954) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 2064508) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 114363102478534) (lf 16712114393)) (node (lf 12013707411) (lf 7852204085) (lf 12617996333166656798742) (lf 3440943)) (node (lf 14698111115) (lf 846779546229620890) (lf 1612345848116297798) (lf 3457387)) (node (lf 127005338427527) (lf 5973286983) (lf 139104127639757) (lf 100066027552796))) (node (node (lf 13624270987) (lf 3288719401) (lf 1080978823225868432) (lf 16980484317)) (node (lf 1237015) (lf 11437260579666835947558) (lf 119311441764505) (lf 3473723)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 62129454243881) (lf 3539315)) (node (lf 11879653513) (lf 58829174317131) (lf 16175145137) (lf 128654538260526))) (node (node (lf 9961593089371192508422) (lf 1080961229026328720) (lf 133605092909203) (lf 3285391)) (node (lf 12282159239) (lf 66524279136309) (lf 990912328639266970) (lf 3244363)) (node (lf 2214830105) (lf 4094107681) (lf 1080992019110232232) (lf 3383707)) (node (lf 10994736881380184383498) (lf 981897982156300426) (lf 134156727894226) (lf 1523770)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 52232104534087) (lf 1135043461982863572)) (node (lf 97317584773257) (lf 133603213631667) (lf 14832803989) (lf 3195173)) (node (lf 10404368996933625331722) (lf 1116994424494424216) (lf 1859683) (lf 3342691)) (node (lf 56628003266567) (lf 118211393167559) (lf 62129722712141) (lf 95667712540696))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 11142112670088899641358) (lf 113813011087502) (lf 16712016057)) (node (lf 14161207443) (lf 12148170901) (lf 119311441649815) (lf 3162419)) (node (lf 8043618171440365453450) (lf 846779546229620890) (lf 128108608643271) (lf 3342701)) (node (lf 1035927981128999046) (lf 7047028745) (lf 1135039063399170220) (lf 1277980))) (node (node (lf 7453250302387237781643) (lf 3288702993) (lf 63227623530515) (lf 139104127525053)) (node (lf 10268893331) (lf 101717107957927) (lf 1117012018962530504) (lf 3375425)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 66528037642281) (lf 3252619)) (node (lf 15637749897) (lf 12175256455500821782538) (lf 1990771) (lf 138550143057966))) (node (node (lf 96216999387271) (lf 32439284441139) (lf 1089990970819895442) (lf 3416479)) (node (lf 7896026202252887867526) (lf 31339772715033) (lf 68725718491165) (lf 3490127)) (node (lf 10805813401) (lf 1441185969646010416) (lf 59930564976683) (lf 3506559)) (node (lf 102815948431499) (lf 7315497035) (lf 2007157) (lf 133053390143546)))) (node (node (node (node (lf 4764917767) (lf 131956025983066) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 12322848423588720623686) (lf 2039929)) (node (lf 7674638247921714299016) (lf 1089971177462849682) (lf 52232775720983) (lf 3326245)) (node (lf 14698127515) (lf 11584834534455804051498) (lf 194621209395299) (lf 3457383)) (node (lf 100617059377319) (lf 118210990497927) (lf 68727060930637) (lf 119856968712216))) (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 62127843434513) (lf 68727329366077)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 118761685827734) (lf 3408183)) (node (lf 121506840682651) (lf 4094124077) (lf 127558852821190) (lf 3457393)) (node (lf 3825606697) (lf 13490512009) (lf 1657386792527921232) (lf 136349911810076))) (node (node (lf 918828891648401546) (lf 7583703057) (lf 120410953392339) (lf 2072825)) (node (lf 12282175639) (lf 828762948696850582) (lf 104575551798932480008470554) (lf 3522881)) (node (lf 10403111055) (lf 1135011022027194524) (lf 136905372803303) (lf 3449251)) (node (lf 58827026571307) (lf 129207314784459) (lf 1666395641519816786) (lf 1490998))) (node (node (lf 113811198713999) (lf 32439284424723) (lf 7852433491) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 8120639529) (lf 121510733389981) (lf 3473751)) (node (lf 88521156264080) (lf 1441184869865881632) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 129204361715851) (lf 14027432139) (lf 68727329415221) (lf 119860592590926)))) (node (node (node (node (lf 10134610055) (lf 1917034) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 114912858300615) (lf 1693419988130267192)) (node (lf 3422740499) (lf 4094074931) (lf 52232641372183) (lf 3244331)) (node (lf 120409073885339) (lf 103916399648939) (lf 16242262243) (lf 3342697)) (node (lf 127005875314855) (lf 127008023044231) (lf 13429788193594314162220) (lf 131951596797976))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 114912858284177) (lf 1711436585126035516)) (node (lf 99516339626131) (lf 1499191) (lf 66526426882121) (lf 3522871)) (node (lf 103914654638229) (lf 68723570860061) (lf 127008761233574) (lf 3391859)) (node (lf 12416524455) (lf 14564270217) (lf 16175177937) (lf 117659421818926))) (node (node (lf 25839664226311) (lf 132503030849705) (lf 120410819158163) (lf 3162371)) (node (lf 118209782161559) (lf 101167352037526) (lf 120410684874907) (lf 3293509)) (node (lf 10738679950) (lf 4228341815) (lf 136904835915945) (lf 3375485)) (node (lf 58827026554891) (lf 120410416439435) (lf 134706483716307) (lf 136351656640566))) (node (node (lf 11745222791) (lf 11289920813158069854226) (lf 14564368595) (lf 3277077)) (node (lf 119309428007061) (lf 101717107875993) (lf 1135028616763703500) (lf 3359067)) (node (lf 1482921) (lf 1745101) (lf 129758144512202) (lf 119856431841296)) (node (lf 1053937981860438154) (lf 14832771277) (lf 13724936101522781667380) (lf 131955220676686))))) (node (node (node (node (node (lf 1204363) (lf 1753174) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 15906480269) (lf 139104664576213)) (node (lf 1187857) (lf 102816485367955) (lf 16443449557) (lf 3178785)) (node (lf 7969822190145161576584) (lf 1116994424628740264) (lf 6376087639) (lf 3318163)) (node (lf 56628003282983) (lf 56630687883271) (lf 129207784521898) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 25841409253391) (lf 936862535504150670) (lf 16712114361)) (node (lf 14161191059) (lf 7852236853) (lf 12617996332616565440534) (lf 3457327)) (node (lf 14698373275) (lf 103366643826858) (lf 1612345848116297766) (lf 3539307)) (node (lf 127005875298439) (lf 7047028807) (lf 139104127639725) (lf 102265050841116))) (node (node (lf 11476885643) (lf 3288719377) (lf 1728595) (lf 16980484285)) (node (lf 47832447000599) (lf 11437260579666835947542) (lf 136903762043081) (lf 3506491)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 66527500755017) (lf 3277173)) (node (lf 15637815465) (lf 58829979639883) (lf 132506789224625) (lf 131953073193006))) (node (node (lf 9731956875) (lf 1080961229026295952) (lf 133605361344659) (lf 3293443)) (node (lf 14429642887) (lf 3825655849) (lf 120410617757850) (lf 3359055)) (node (lf 2214830097) (lf 4094042145) (lf 1117020816129196200) (lf 3408255)) (node (lf 102816082665643) (lf 1053955576194228362) (lf 134156727894194) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 1785946) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 43435743043599) (lf 1117027414004367540)) (node (lf 114910844559497) (lf 133602945163411) (lf 1761367) (lf 3227941)) (node (lf 10537361555) (lf 1531963) (lf 63229100089443) (lf 3359079)) (node (lf 56628540137479) (lf 127007486189767) (lf 62129722712109) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 138553901154406) (lf 900812294652502150) (lf 900812294652502150)) (lf 11142112669538808283150) (lf 1712209) (lf 16711884985)) (node (lf 12013756563) (lf 16443154611) (lf 118211661586583) (lf 3277107)) (node (lf 1286173) (lf 102816283967642) (lf 128108608643239) (lf 3285391)) (node (lf 1035927981531652230) (lf 14027399367) (lf 1974385) (lf 126454307012636))) (node (node (lf 95117487743115) (lf 7583703085) (lf 63228026216531) (lf 1139544861982818492)) (node (lf 100615582834835) (lf 101717107957911) (lf 1117012018828214424) (lf 3408193)) (node (lf 10805797015) (lf 139100905971869) (lf 13282160193960348811304) (lf 3375481)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 64329148555315) (lf 102266795671606))) (node (node (lf 113809185431687) (lf 63225610018867) (lf 1089990970954113170) (lf 3449251)) (node (lf 1253401) (lf 66524279136297) (lf 139103053766869) (lf 3359063)) (node (lf 10805813393) (lf 1441185969646010400) (lf 1630362445917470794) (lf 3539327)) (node (lf 129205167038635) (lf 6241787981) (lf 68727597867123) (lf 136351925076026)))) (node (node (node (node (lf 9597689991) (lf 136354072559706) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 12322848423588720623630) (lf 66528306077785)) (node (lf 1204243) (lf 1089973376486105234) (lf 48934106488855) (lf 3162407)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 133606435250403) (lf 3539303)) (node (lf 96218610196615) (lf 127008023109831) (lf 68727060930605) (lf 1245208))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 132505178595533) (lf 1711436585663037532)) (node (lf 15944596496403) (lf 12685058197) (lf 118211594469526) (lf 3424567)) (node (lf 121506572230805) (lf 4094124061) (lf 127558852821158) (lf 3482023)) (node (lf 7046832169) (lf 14564335817) (lf 1657386792527921200) (lf 138548935098396))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 133605092925651) (lf 2072817)) (node (lf 14429659287) (lf 101167352135846) (lf 12765570287955625000986) (lf 3547567)) (node (lf 87971266216078) (lf 516155) (lf 132506789404873) (lf 3473785)) (node (lf 58827831877675) (lf 120410282221707) (lf 1666395641519816754) (lf 126456051843126))) (node (node (lf 11745222795) (lf 63225878470707) (lf 7852466261) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 8120639513) (lf 139103053766813) (lf 3490135)) (node (lf 434217) (lf 178126521466952) (lf 130307900334251) (lf 102264245534736)) (node (lf 129205167022219) (lf 14832738507) (lf 68727597867093) (lf 1687630)))) (node (node (node (node (lf 11208351879) (lf 1966192) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 114912858300559) (lf 1693419988130136120)) (node (lf 5570224147) (lf 7852171315) (lf 12617996333166656897094) (lf 3309867)) (node (lf 12550627475) (lf 103916399648923) (lf 1892455) (lf 3359083)) (node (lf 127004935774343) (lf 963883583378350214) (lf 139104396091627) (lf 136349643374616))) (node (node (lf 13624254603) (lf 1450033) (lf 132505178595473) (lf 16980549869)) (node (lf 99516339658901) (lf 31339772796967) (lf 66526426882073) (lf 3359035)) (node (lf 121506840682637) (lf 8389107765) (lf 1908841) (lf 3424627)) (node (lf 11342766217) (lf 15638012041) (lf 16175177905) (lf 119858445107246))) (node (node (lf 43433863553039) (lf 132503030849681) (lf 133604958691475) (lf 3187075)) (node (lf 12282159251) (lf 100617260679318) (lf 120960977617098) (lf 3342661)) (node (lf 10738647182) (lf 4228341807) (lf 128108608430249) (lf 3391869)) (node (lf 58827831861259) (lf 129206509461643) (lf 134706483716275) (lf 138550679928886))) (node (node (lf 13892706439) (lf 11289920815357093109778) (lf 14832804051) (lf 3522841)) (node (lf 119309428072601) (lf 136901614297257) (lf 995415378645057692) (lf 3391835)) (node (lf 1482925) (lf 14228750536) (lf 129758144512170) (lf 1179664)) (node (lf 1053944578930204810) (lf 15906513101) (lf 13724936103172250435636) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0241fc4610961 0xdfa420c77f0496 0x10ac1e88843876e 0xebc2144845885a) (w 0x36c0044847885a 0xe3425884b508ca 0x21261ef83d106fe 0x1b34425c7650e1d)) (q (w 0x1d54352484d8a56 0x214606b84b2909f 0xdfc1e8857d0bba 0x12e431f8607071a) (w 0x52c21c817490a7 0xf4060842902ba 0x21560038043008e 0x215e40d85411045))) (q (q (w 0x2242cc7650d99 0xca242ac0e110aa 0x10e4214485b8152 0x19c43ab485d80ea) (w 0x149417587150c3a 0x1d5e40d88230faa 0x215236ac6750da9 0x15f42ee84b310a6)) (q (w 0xe641bf83d10b06 0x190c320863f071a 0x214e25c86090c0e 0x1b4442ac7550ea5) (w 0x2186073800890bf 0x11942ee857d07be 0x12e442984b1096a 0x9541b948538c7e)))) (q (q (q (w 0x2196070800890c7 0x12c4433c3b7099d 0x19542be84250bba 0x14d2434c6070c7e) (w 0x14fc42b886b8a2e 0x21b632b881f0caa 0xd5c3e081f30fc9 0x10c2c1486f86b6)) (q (w 0x36c1bf800907a2 0x12dc264884501a2 0x13241bf48718962 0x15f41e8884910e7) (w 0x181c31f88710bba 0x21c63b286a09093 0x21d61ad83590f71 0x186a43bc07f1089))) (q (q (w 0x39c25a48798a82 0x1194004887710f7 0x212443483df0c0e 0x2ac00e800890ef) (w 0x12dc2f5884510fb 0xf7c30388770962 0x194a43bc84910d2 0x2206339887f8eda)) (q (w 0x220e33b87630ca5 0x1d943a748858e9e 0x211400e8864910f 0x21dc2ee84b1096e) (w 0x181c424886907be 0x212617b861e908b 0x1494434c84b0e9d 0x1afa43bc54110f2))))) (q (q (q (q (w 0x1c1c34948898eca 0x222e1bb81790dba 0x1c52446c8850c3d 0x2246295888f8ce2) (w 0xb62449c11f0011 0x7ac0d54895837a 0xb7c16c81bd0302 0x208c43b881a912f)) (q (w 0xf442be850d103e 0xe041cb838d06fe 0x19542f68853108a 0x2116303863f0cae) (w 0x7c0d4828f0011 0xee40c0842b03d6 0xe3c29e85350382 0x21de442887890a7))) (q (q (w 0xdcc350c8590d41 0x1aca44cc249045e 0x35416c4887910e 0x211642288069137) (w 0x2244ec1c10ad1 0xfd4421489f808a 0x10aa450c42b1087 0x1d9439848a380fe)) (q (w 0x16ec453c763114b 0x2072454c5410ca6 0xd6c1164845908a 0x22b621e837e9157) (w 0xf4c1bf48af8872 0x22ce05785ea9163 0xe8a45ac12109c1 0x145c45bc42d108e)))) (q (q (q (w 0xf7c2c1857d0086 0x215c3ab48b98006 0x14342ef82df103e 0x941bf83d10afa) (w 0xe041cd8391004e 0x181c32b86550bda 0x18fc24788b90012 0x10ac1e888ac8eaf)) (q (w 0x1caa456c06f085a 0x5e42cd868f0e9a 0x22f60f9823c9177 0x208a45fc18b0451) (w 0x17742be48c18caa 0x190431f83db09be 0x16ec21788a29187 0x9543a9866f0e66))) (q (q (w 0x8a443887308e67 0xd6c21781d10b76 0x177c3e0842b0afe 0xb640c181a1003e) (w 0x1e5c3ea80d905ba 0x187425f82e105d6 0x206c12a873310f2 0x195c2f6881f10da)) (q (w 0x18fc24788b90012 0xa3419347338eae 0x2304399877e90db 0x22e40048757115a) (w 0x207431f8845091e 0x214c2b447338c0e 0x14f42bf85eb0382 0x11a439985170a6a)))))) (q (q (q (q (q (w 0x181c32b86550eae 0x207445c88c30c12 0x1cce31f8845091e 0x1f043abc24906e5) (w 0x19bc368881f10de 0x22623a9c61d0ea6 0x20e43f787cb06ae 0xc3408181630ea6)) (q (w 0x16c0d482d905c2 0x604215832903d6 0x60c05680a70162 0x7041dc83bf0776) (w 0x14d429e85eb0a7e 0xf441bf838f10a6 0x19542f685170afa 0x182430386430cae))) (q (q (w 0x1431f848f1172 0x37c44b40a783a2 0xa3c44b4753851e 0x29c40d4853819e) (w 0x194c33a876e912f 0x228e08f83289133 0x10aa456c3370f65 0x2a40ae48b98702)) (q (w 0x228a463c15f118b 0x214c3ea48a38522 0x187425f82eb0f2e 0x1d8c33b874f10f2) (w 0x1430485ed0ca6 0x207c32a88571046 0x230c40785070cae 0x1f3a429c897014e)))) (q (q (q (w 0xd5c1ac88a30ea6 0x182432180a710a6 0xb5c3ea40a7800a 0x149c17082eb0306) (w 0x19bc3a787130c3a 0x194c3b187690cee 0x206c42b880f0a0e 0x1f941ab881f1046)) (q (w 0x143432b86550bda 0x190c193863f0afe 0x29c2bf85170bbe 0x230c31f88450e66) (w 0x36c25a40a7903a 0xd5c1ac87ce81b7 0x201c283880e8c7f 0x1d4e450842c8e67))) (q (q (w 0x67429d81cb05ad 0x214e0ed822a908b 0x1eee1ad83570f75 0x2243cc1a50a75) (w 0x1d6435648978522 0x1ab60bc827d0d16 0xb12450c0e902c1 0x121c2f248c385d6)) (q (w 0xdb2464c4570966 0xad430948cb8672 0x6e00d802e919b 0x233e1d783b70969) (w 0x16d4387c8a50e1d 0xe8421b837e91a3 0xaa414948d3875e 0x235e44486cc91ab))))) (q (q (q (q (w 0x14da421c47d1085 0x20c0ae48d98346 0x1ee403b800891b7 0x23761ab83708f73) (w 0x1bb246fc7370dd5 0x1aa635486ed8e12 0x1b3a470c66f0d6d 0x1bf2471c75f0ec2)) (q (w 0x19cc36346fd8eca 0x23963b086c08ce7 0x2092339c6730e09 0x1d72473c7e5069a) (w 0x44400448e98dfa 0x194a476c10f11d7 0x226435e47698ed2 0x13cc1e784e29133))) (q (q (w 0x21ce262887291df 0x8b4478c6710d4d 0x1e43fb48f38da6 0x142c40348f58012) (w 0x1f0247cc8f511ef 0x23f63fb88fb8106 0x1fdc00483dd0099 0x2406092800891ff)) (q (w 0x1d9435949038242 0x241642f861e8d67 0xb24483c6b30d99 0x1bce3aa86f29213) (w 0x1d3c377c7650ddd 0x1a9c39b876a9217 0x243611686a78ca6 0x1ba2355c6750d55)))) (q (q (q (w 0x68c16f46e98de6 0x2446279837e921f 0x208a489c7610ebd 0x245e3ea891585d6) (w 0x57248cc30105b1 0x2476091891b80f2 0x2248fc0830471 0x199435749218246)) (q (w 0x1a52332c69104fe 0x8f2335c1790cd6 0x2bc16680090082 0x1a560f3832b064e) (w 0x56a491c07702b9 0x249e08f8925819a 0x24a61948047064d 0x582495c043065d))) (q (q (w 0x7c4004492d824e 0x224a498c7c1125f 0x1dc0b048938246 0x160a49ac1231267) (w 0xd643ea493783e6 0x24ee04181609273 0xc5c49ec8e50d69 0x18042f3493f8596)) (q (w 0x250e28b857e9283 0x1bfa4a2c12102b5 0x251e37886ff8ec2 0x14a24a4c5170bd5) (w 0x14ea4a5c66f0e26 0x1bd24a6c1990ab2 0x1bd62528529111e 0xdae3ea890906d5))))))) (q (q (q (q (q (q (w 0x8f235bc84f0d6d 0xe8c025884f8346 0x253e03d842b0852 0x20ae415844f1021) (w 0x1ede19c83370f6d 0x194c1b888590ec5 0x8f24a8c3430ec7 0xd0c3e6495383e2)) (q (w 0xd0c41a47cd8f46 0x150429447b18f62 0x255e287881c92ab 0x1ec4acc1f10471) (w 0x7ac2d4858092b7 0x1164259458187a2 0x1c243b6495d898a 0x257e14582d88edb))) (q (q (w 0xfd42224961819e 0xede215842d076e 0x203a39ac6710e69 0x258e3d6882509d6) (w 0x2596108821b0b05 0x11124b3c3ff0b59 0x187a4b4c37b06fa 0x1d9438f496b8bde)) (q (w 0x25be1cd842a92db 0x25c619e81db0631 0xc26185817d0611 0xdca185c24706e5) (w 0x23ce328824711e6 0xf044b9c44709cd 0x1cfe3aa873e92eb 0x1c7a4bbc3f507d1)))) (q (q (q (w 0x1d9439d4979914a 0x25ee0b6815a8ecb 0x216438f497d81ae 0x5ec0bf83068e3f) (w 0x139c1fb83e6860f 0x19d43a2485989c2 0x26061cc802892ff 0xdba4c1c14106a9)) (q (w 0x23ca4c2c63b11c6 0x25b43ae49878316 0x1ad24c5c56f1313 0x18824c6c73d0ec2) (w 0xac4194498f8e9e 0x244c3a849918552 0x264e366836e8ea3 0xdbc4cac8d7062d))) (q (q (w 0x26660e18180932f 0x266e3fb8509101d 0x1a2c4cec7590cb9 0x7744cfc1790002) (w 0x1fc47a49a183aa 0x26963b0873c9347 0x1d3a4d3c8870589 0x125416349a98eca)) (q (w 0x19b43a786b50c3e 0x194439d873d0cee 0xb1c443861e8e77 0x1cec2ec84990922) (w 0x1d8438844918ca2 0x12742ed852b0e7a 0x1a841b844998932 0x91c19c849d8456))))) (q (q (q (q (w 0x9ac16a473b8ca2 0x197c32e80008e7b 0x197e47287108cbb 0x17624d5c0250855) (w 0x24f416549ad8bde 0x208413b8315135f 0xb2444386209363 0x26ce10781fe910f)) (q (w 0x26d636087610d45 0x14124dbc1410a09 0xbac3cf49b988fe 0x235c18c49bb85d2) (w 0x5d24dfc36f137b 0x162c40f49c18122 0x27160c582c89387 0xc6a4e3c43b06fd))) (q (q (w 0x8ba4e4c65104ee 0x19d436449cb8316 0x1b262f7863a8ceb 0x14aa4e6c07f11f1) (w 0x22243ae49cf8316 0x57a4e9c31713a3 0x19c435c49d580fe 0x9dc19787e493af)) (q (w 0x1242c349d984d6 0x274c31d49db808e 0x43c4b187ad067a 0x224c3f282770012) (w 0x274e08488250ca2 0x17624eec3db0859 0x161a4c6c2c5131a 0x12424efc043008a)))) (q (q (q (w 0xf6c3fb44918bde 0xdca4f0c8f70e66 0x15044c749e385d6 0x279e2a0862093cb) (w 0x1b9a2cfc59f0afd 0x8f2373c5bb114a 0xcdc4cb48a583a2 0x1b044e449978ca2)) (q (w 0x1ad411c866d03a2 0x6ec0e2898093d3 0x24f649e82c4838b 0x8aa4f5c277132d) (w 0x13bc48849ed80b6 0x1fda488c4df09df 0x19444e549ef91ee 0x27c6056815a9397))) (q (q (w 0xb1a4f9c4870c1d 0x27de1b789f5920e 0x1c924fcc12909c1 0x85411c49fb8e6e) (w 0x6ec11c49fd8422 0x1c564eb871493ff 0x275e328852b058a 0x76c295865f1391)) (q (w 0xc5a32fc50f0316 0x76c2b94a0184ee 0x28163b087209407 0x5d2503c43b0855) (w 0x19d418a4a0989ee 0x283627784e29417 0x266c507c4091345 0x284e0c582c49423)))))) (q (q (q (q (q (w 0x1e5a50ac11f0fc9 0x19444314a17818e 0x1f1c123878490c7 0x286610f82490f8f) (w 0x18f23e3c8410f8d 0x8c0b04a1b8b16 0xec41d04a1d80fe 0x288625b84b3143f)) (q (w 0x14aa511c2b50619 0x1c843898575081a 0x1a8c352866d0cde 0x194428781db045e) (w 0x19be23084e6881b 0x1c4a390c58b0b71 0x22540d547138eaa 0x22561cb842c8eab))) (q (q (w 0x28960118027096d 0x10a2513c48506fd 0x25fc2ed4a298106 0x25fe165850f0d7a) (w 0x12d2515c38d0849 0xfdc2704a2d804e 0x28c60908160945f 0x12d2519c17f04d1)) (q (w 0xe6425b48439086 0x28de13582de946b 0x176251cc17b0619 0x28ee2f7861f1352) (w 0x15c251ec47f06fd 0x1c942db82290a42 0x19b433887310d46 0x1afc36086c50cee)))) (q (q (q (w 0x194419e858b0632 0x12fc30f452183b6 0x5ec132466d8bde 0x1acc398426584ce) (w 0x16ec387852884cf 0x19de0fa823c8ce3 0x15ca35fc98b0c79 0x20c216498b93f6)) (q (w 0x29060de81aa947f 0x2bc521c75505bd 0x1b62522c0df02b6 0x1b661bb8001133a) (w 0x26761368275133d 0x572523c2b90c25 0x14342f34a4980ce 0x293614682de9497))) (q (q (w 0xd52527c28d065d 0xe7a528c64b0572 0xdf42814a538762 0x118425945018a02) (w 0x13cc1ea84e28a07 0x36e43980da94ab 0x138452bc48b0bc9 0x265446e4a5988b6)) (q (w 0xf6c2124995866e 0xb1c483837294b7 0x19963328178920f 0x17aa517ca2f09cd) (w 0x14cc28d4a5d851a 0x29862f7888c94bf 0x134c531c6ff0ecd 0xf2436c4a658ca6))))) (q (q (q (q (w 0xebc29d43c38786 0x145c2f243c98772 0x29a61a1836e94cf 0x183e15785e10c1d) (w 0xca2482c90506dd 0xc4c2ed4a6b824e 0x162c2b74a6d8aea 0x114422486d894df)) (q (w 0x1c9439b87028893 0x602228c57509a6 0x6940cc800903d2 0xabc15c83268db3) (w 0x29c646088248e4b 0x12da539c16f118d 0x29c2f44a75872e 0x27fe4ff823c94ef))) (q (q (w 0x29e602480410851 0x1c123b3c7670ca5 0x16942be48819102 0x10aa53ec3d114f7) (w 0x5c40af4a7f80e6 0x2a0e14685e69503 0x17a2542c11502b9 0x22641634a8784d6)) (q (w 0x55a544c26b1133 0x194a545c06702e2 0x1bac39b876b8ed6 0x17b454346eb8836) (w 0x2a1e0fb8a4e8e6f 0x2a360ce85590a6d 0x1db6329876d0ded 0x1d7c547c7610ecd)))) (q (q (q (w 0x66c17e82dc8ebf 0x1b7e36f83769523 0x1492549c07902c1 0x56a468c54111a2) (w 0x1c2437b4a9582c6 0xc6c33a876e8def 0x274431e4a978ca6 0x2a660b1815c93a3)) (q (w 0x226235ec6d70d79 0x57a54dc0c705e2 0x942594a9d82c6 0x842124a9f8962) (w 0xcf418b4aa18852 0x2a9601281609547 0x2a9e54f83a10961 0xb64554c0230355))) (q (q (w 0x5f45544aab85ae 0x194a554c2d705b2 0x150429248a7914e 0x2abe0e182dc955b) (w 0xb7a558c0ad05b1 0x67429b4ab3804a 0x179a55bc55d156b 0xdda55cc605050a)) (q (w 0x9c1cf46db8db6 0x2af629a8abb8a6e 0x14f255fc39b0a79 0x1b0244ec535113a) (w 0x2a3e18c86c1951e 0x10aa560c2b90651 0x18a416c4ac3803e 0x2b1e0e08564958b)))))))) (q (q (q (q (q (q (q (w 0x2b2630282850bd1 0x12c425b80dd099d 0xdde36e83769597 0x17942f582af0c25) (w 0x1c1638487048dbb 0xc5a566c12b09cd 0x12c1f246c18d82 0x135a567c57f0afa)) (q (w 0x42c531c65314c6 0xc7410881f895a3 0x2b561cb84b095a7 0xcba56bc10902b5) (w 0x1040af4ad98246 0x2140b04adb82b6 0x2b7e17b890495bb 0xdca570c02705bd))) (q (q (w 0x6fc00d4ae385d2 0x346068895c8037 0x2a4233bc0770ced 0xd5c46540d981b2) (w 0x230e1ac88c29197 0xdaa49fc35d127d 0x199c000436b9272 0x19a633480008ccf)) (q (w 0x2330c6610001 0x1a2c0bc40018cc6 0x1a2e34681788cc7 0x5e2346c68f02f1) (w 0x1a4c0bc468f8d22 0x194e3b7865282f3 0x1a12341c7610d05 0x1b5c33f46858e12)))) (q (q (q (w 0x1a463ac870a8cff 0x1a5a349c7590dc1 0x1d6434d46978eb2 0x19863ad86608d37) (w 0x1c62345c75b0d15 0x1d3434646d78e9a 0x1b6e3a686da8d1b 0x1a3a000c72f0001)) (q (w 0x1c1c333468f8e5e 0xdde38383768ccf 0x183a334c6cb0cd1 0x23dc47e460f8902) (w 0xd7e1af89708d97 0xdda370c003129d 0x22383c4bd0976 0x42c5514709804e))) (q (q (w 0x1c6616788d48e17 0xdba397c01f05bd 0x2cc2f3474d866e 0x1524445475988d2) (w 0x7407645498a8e 0x140568a428eb7 0x1dbe10883548ec3 0xca44a7c21103f9)) (q (w 0x1c058895d865e 0x2a4644186cc92e3 0x1282551c8a70b71 0x106a485c61f1216) (w 0x11fc52b46e98dd2 0x179c24085ea94af 0x2b9612a85b88903 0x10ac212804507d1))))) (q (q (q (q (w 0x2ba6089832895cf 0x22575c02502bd 0x2bbe0728aed81be 0x16e2453c8a70b69) (w 0x2a441b94af18e6a 0x2bd6056846895e7 0x1c3257bc50d0bd5 0x10c0fe46698cd2)) (q (w 0xdcc42f862095f3 0x2bee22385e890bf 0x4b257ec2f50d59 0x111c57b4aff800a) (w 0x75c4454af784d6 0x292e1358a4a9603 0x2c0e14780df05b1 0x12da551c58b1545))) (q (q (w 0x2c1e0738b05873a 0xdba584c9130e21 0x23a426b4b0b8daa 0x242e063890a91d3) (w 0xcf408588e90c75 0x1c2c2e884d691d3 0x84c2d64b0d8c76 0x2c462be8587161f)) (q (w 0x242a589c01f0011 0x1ac0af490b85e2 0x2c5e09384e2962b 0x23a258cc0e502bd) (w 0x3140af48e989d6 0x165c2ca888a9637 0x222e1ed8b108b2f 0x2c32588c3390ec5)))) (q (q (q (w 0x1492586c4eb0216 0x2cc3b04b1d870a 0x2c7e01084b68ec3 0xdfa532c3c714c9) (w 0x1cb2590c4f909f6 0x1cac2cc4b238cd6 0x2c9606b84b48b33 0x15f2593c5170db9)) (q (w 0x115c2f24b298a2e 0x37425a4b2b8c0e 0x2cbe30485e6965b 0x2cc62d083d50af9) (w 0x12d2582c0eb1609 0xfac2b74b338702 0x19ac38e43eb87e6 0x2cd61c984b08adf))) (q (q (w 0x14da59bc3e109c5 0xca259cc53d0766 0x2aa259dc5e90c96 0x2b3a554c613119a) (w 0x2cf628b8b2907ee 0xa5259fc39d0969 0xcbc5a0c32b0556 0x2d1613582c69687)) (q (w 0x7dc5a3c11b0655 0x138c058846a9693 0x2d3605782d89697 0xe1424f4b4f8152) (w 0x25c6059897096a3 0x10c621885950b69 0x138a2cac3c109c5 0xa3416b45b587ce)))))) (q (q (q (q (q (w 0x2d561a5818096a7 0xdfa5abc2e106dd 0x2c3a5acc4f509e2 0x2c3e2be85870806) (w 0x78e346869d03c5 0x57234ec0e7167d 0x9c0d44b5b80b6 0xa5a5aec5370a6a)) (q (w 0x2d7e16f82dd0552 0x15f25b0c0e5034e 0x130c1bf4b638b42 0x11c0fc4b65898e) (w 0x2d9e2be85870b52 0x137a5b4c55b0a69 0xce41b74b4b9696 0x46608c84e096d7))) (q (q (w 0x1cf25b6c33911b9 0xf5453d473d85c2 0xcac057829494f7 0x1a6c0f04b6f864e) (w 0x1cfc2ea41e18cc6 0xa2c16f4b718ed2 0x2dd615c861096e7 0x2d425bbc28b0011)) (q (w 0x1db63b68b51889e 0xc9a562cac50bcd 0x17aa5bcc28d03de 0xff41bf4b7b88ce) (w 0x2dfe146832896fb 0x2e0630282890bd1 0x2c323acc7590bc9 0x5bc0ae4b0d867a)))) (q (q (q (w 0xe5c29a4b8380e6 0x2e1e10981f8970b 0x2e262f682e10c61 0x2d8a5c5c0430851) (w 0xdec27f4b6387a2 0x93c129866a971b 0xa6e14d86ac971f 0x1ab61bb87490bf5)) (q (w 0x10a25c8c53f0a75 0x38c2594b9387be 0x180c2f24b9588ca 0x119c09484e6972f) (w 0x2e6e1e884249733 0x28aa21bc437138d 0x119425949c78876 0xde41be84cc9457))) (q (q (w 0x10b4024815c899b 0x2e7e1c68ae6973b 0xcba5d0c3c10859 0xfdc51e4ba38522) (w 0x22164428620947b 0x1d2213dc6af04f5 0xe6c216474986ee 0x77e0ef8574974b)) (q (w 0x14ea08cc4670231 0x2ea60d38ba78736 0x2b525d5c47d08d9 0x2eb61cb84b5015a) (w 0x2ebe05880a914e9 0x2ec629a83bb1139 0x2da25d9c6f70e85 0x113c2504bb5871e))))) (q (q (q (q (w 0x2c964398b24976f 0x113c24f4bb9872e 0x2ef62f789049777 0x56a5dfc8970651) (w 0x220c4f24bc181be 0x134c4a384a693cb 0x10941e8851c928f 0xc625e1c379113a)) (q (w 0x12fc3e546738ce6 0x2f1e06a815e978b 0x135a5e4c3fb00a9 0x145c44e4bcb8216) (w 0x2f3e48b861c979b 0x2b40044bd19046 0x14625eac02317a7 0x2f5e0f9823b034a))) (q (q (w 0x12d25ecc0e702c1 0x1a6c0f24bdb8732 0x27040ae469b8cc6 0xcaa4e0c0d3024e) (w 0x7c41954bdd8c92 0x12dc21184e697bf 0xbdc3ee4be188c6 0x2f960f9832e97c7)) (q (w 0x225f3c33711b9 0x145c2c34be9808e 0x10b421c83e897d7 0x2fb60e882388873) (w 0xe6425a847d0ea5 0x7dc1974bef946a 0x2fce03d842897e3 0x2fd6179833f06dd)))) (q (q (q (w 0x2fde12082450cc5 0x2fe619c89bd16d9 0x2fee120824502f1 0x139a42ec3d110b9) (w 0xaac1974bfd824e 0x1792600c32b17ff 0x8ea601c48708fa 0x7cc1954c0580da)) (q (w 0x302628b8c02980f 0x8e25d0c05b1741 0x3340b04c0b84b2 0x11f42344c0d8242) (w 0x27fc0d6823c981f 0x8ec4d9823c9823 0x138c05884de9367 0x304e0cc853689bf))) (q (q (w 0x2bd260ac0830855 0x1bbc4c74af588fa 0xe143748b50931f 0x15fc1fc83e48dd3) (w 0xca260bc58716a3 0x45c0a34c198522 0x150442f4147817a 0x21a4294485f8492)) (q (w 0x21a617b85410c42 0x306e14486050bcd 0x30760af80210969 0xc9a60fc199046d) (w 0xd7a610c32b015e 0x18bc25a435f8216 0x132c3cb4c2385ba 0x10aa612c2e9122e))))))) (q (q (q (q (q (q (w 0x1382613c39900de 0x12142704c2989de 0x1092616c37f1857 0x17b43184c2f8876) (w 0x1b9634686e49863 0x25e62ba89790b75 0x30ce2588bd50969 0x12ca61ac6571049)) (q (w 0x30ae05580af1856 0x207a38ac7150a55 0x187c4f385ef186a 0x60c295884b0e9e) (w 0x208c16c82df05c2 0x18ec19e87ac986f 0x8f2278c4e909e2 0x17bc4114c398306))) (q (q (w 0x26a64d485d49877 0x209261ec6ab0455 0x4842734c3f94de 0x266c03b800908c6) (w 0x1f410f86cb0106 0x30b41fb88b49883 0x38425984b70762 0x1f400484630242)) (q (w 0x20c4cd821f0d96 0x28c2365cc4100ee 0x13745124a3181c2 0x39c0b081271366) (w 0x28c41eb83d50012 0x2fe21ebc99b13de 0x8ec11e823f03a2 0x19444888a25104a)))) (q (q (q (w 0x58c09387e50212 0x49400480e702be 0x1b2c4f7899b1462 0x310e4de88dc9883) (w 0x8f411f81d1066e 0x31160b186510476 0x58c328823f1329 0x311e1748796932b)) (q (w 0x238416289150996 0x8e40e889c90d86 0x12d43ea8277132a 0x31140c180270342) (w 0x57c62084611042 0x1f943d6800901ce 0x4240938115024a 0x266c4f78a310ca2))) (q (q (w 0x13bc3db4c418d96 0x138c624c99b16b2 0xba44fb4c4b9336 0x9dc62589f78ca2) (w 0x20840ae8163018a 0x3a43ea899b0cde 0x31040b080d70f2e 0x312e4f786cb07ae)) (q (w 0x24c427184050099 0x39c0048c4b0fca 0x87c1eb8c4102c2 0x1b2c4cd89ef1462) (w 0x3106155835487af 0xcbc5ac8c4b842a 0x24c427082390656 0x11546148a31043e))))) (q (q (q (q (w 0x39c4cd83d706fe 0x31364f786cb02c2 0x8fc0c182e906d5 0x12c6248239047a) (w 0xdfc22a84e709c2 0x5740b180c507ae 0x39c00480e90faa 0x35c3cb899b1462)) (q (w 0x1f944f786cb02c2 0x31140af4c4d989a 0x1eb400480e7144a 0x49c08a81250fca) (w 0xdfc22a8c4d0212 0x266c4f78a3107ae 0x26544f443d78d96 0x1f5448a8277058a))) (q (q (w 0x208401481830342 0x12d423084c7077a 0x39c1ca815f096e 0x4943f287ad0012) (w 0x19440848127022a 0x1b2c4cd89ef1462 0x2fb44e4439587ae 0x27da1dec277132a)) (q (w 0x3141ebc7ad066e 0x3a43ea815d02c6 0xe540b080d70f2e 0x207a263c9ef0d96) (w 0x2094366865710c6 0x27dc16383390d66 0x131c0b7877f05d2 0x5740b180c50ca2)))) (q (q (q (w 0x35c3cb80e90faa 0x27bc365839502c2 0xba419c8984898f 0x17b432084e9104a) (w 0x208423085e909c2 0x1944263826b04ee 0x3a43ea815d02c6 0x58406b87971336)) (q (w 0x131e4f786cb072a 0xcc44c2c26b13ed 0x24c44f4c32b065e 0x1f543cb84c70fca) (w 0x3a407380d702c6 0xe540b0815d018a 0x87c4cd89ef1462 0x172422243958d96))) (q (q (w 0x23fc51488470802 0x2449883dd12b6 0x87c0b880cd01a6 0x207a200c1270812) (w 0x20940ba858b04be 0xf0432481410ae6 0x239a263c4e709c2 0x27042e485731386)) (q (w 0x9451f842b0782 0x8ec26380ad1262 0x74440e82c90306 0xca45f286b312da) (w 0xdbc13586cd065e 0x87c32882e913ee 0x10043cb80c502c6 0xe543f2812702c2)))))) (q (q (q (q (q (w 0xb4c19744c78d96 0x394498823d11ff 0x58426387d501be 0x1f94365821f024e) (w 0x1e5c4c2832e898f 0x35c07087d51262 0x3140a780e901ce 0x24824adc163043e)) (q (w 0x26165f78161142a 0x1b2c263873312b6 0x1f92263c7e5072a 0x24c4195495b930a) (w 0x256c0a780e701c2 0x1f941ca86cb043e 0x241e174890692b7 0x39411d87d5047e))) (q (q (w 0x2ac3cb8009143a 0x31420081f104d6 0x49c0b0832b0652 0x131c198895b0e66) (w 0x1f941ca86cb0ca2 0x24241b9440182c6 0x256e5d584b4898f 0x285409188610e65)) (q (w 0x1f940af815d024e 0x27060558008930b 0x100636584011309 0x139c271847f16f9) (w 0x28a41d7c3af16fb 0x241ee8125147e 0x27844d94bed872a 0x39c0128023147e)))) (q (q (q (w 0x17244b44c4d8006 0x10ac628c091189f 0x17a419e89b098a7 0x13845ac848b0f5a) (w 0x2094629823903a2 0x314328837b1852 0x2a40ae80ad0156 0x26cc0c180df0faa)) (q (w 0x2fb400380e113c2 0xe54200830f189a 0x5ec0ff49b18d96 0x314e4d98c11035a) (w 0x20942c583390d7d 0x138427485e90c82 0x207c29a850d0a3a 0x26c41bf83b90876))) (q (q (w 0x2a405680ab0856 0x314c40e83cf0782 0x1c06f80e113c2 0x10041878c4d17da) (w 0x13c24d8c6cb072a 0x209445a86591876 0x8e411f8b6c89e3 0x207c2c5857303a2)) (q (w 0x27ec48986cd09e2 0xb2c35c86b50d66 0x2964412882104ee 0xe3c2998c2906fe) (w 0x26cc0c18c531362 0xf044f083cf103a 0x38400380c50ca2 0x58c06f87d5015a))))) (q (q (q (q (w 0x31345f680a902ba 0x1b2c1ca8401061e 0x2fb405480ad09ce 0xc3c1ca86cb189a) (w 0x12644d744f18802 0x194413b850f077a 0x17941578292877b 0x26be41084998bd6)) (q (w 0x14645128807077a 0x28fc1ed84dd103a 0x684013881b0faa 0x246228183034a) (w 0x45409281210f5a 0x13c40b0815f0212 0x100418783950d96 0x30440238c52877b))) (q (q (w 0x5d448c885689e3 0x265440f867104d6 0xe04469823f0122 0x11c2178a3f0472) (w 0x57c2008a790092 0x1ccc5f781610212 0x206c3d686cb072a 0x11944594995877a)) (q (w 0x232427889950012 0x584200830f0a32 0xef43998bef0306 0x4b2459c6cb072a) (w 0x232644a8baf0092 0x18bc1c084b9186d 0x2c416c84b70966 0x314411c49b1815e)))) (q (q (q (w 0x4b453c8047132a 0x22cc410850f1362 0xc3c464881b09e2 0x20740af81610802) (w 0xef43998bef0306 0x2fbc47686cb072a 0x5841de8733072a 0x25dc21544f18d96)) (q (w 0x11c4d948b3947e 0xc3c27888c9847a 0x13c636581610802 0x6b42e489691329) (w 0x27fc0c183970122 0x11c33b8a3f0472 0xc0888a790092 0x5841de8733072a))) (q (q (w 0x25de27886cb02be 0x207c5b288691045 0x1e5c0ba825f10ba 0x12cc1c084b901fe) (w 0x206c60882d9096e 0x2ebc08780af0162 0xef439983950012 0x25dc278815f02c2)) (q (w 0x265636582390306 0x28fc4d8c8430855 0x207a5f6c399146a 0x208c0ba843f10d2) (w 0x60c06884c30f2e 0x19c2434c4b90702 0x5d412a84cb10ae 0xdfc40f885d0efe))))))))) (q (q (q (q (q (q (q (q (w 0x57c217886911a6 0x206c087818309e2 0xe341c084b3175e 0x2fb400480b1096e) (w 0xe54365816112ee 0x5d2338c3bd0e66 0x21cc02b801b012a 0xe34338842907a2)) (q (w 0x8c40f584b70966 0x244ca810f0162 0x25dc278815f02c2 0xe541de873317da) (w 0x31143d644f18d96 0x2fb42788009021e 0x5840af810912ee 0x1ccc20083950d96))) (q (q (w 0x17ac41044f1877a 0xb1c13582770ce3 0xba41b986cd0d66 0x58c1cb84af0a32) (w 0x11c025815d147e 0x8ec11e8677047e 0x35c3cb80c50ca2 0x38400480e90faa)) (q (w 0x13c462683bd0e66 0x1b2c1ca8401061e 0x207c19c8c3490bb 0x1b34431836f10d3) (w 0x1dfc17482c90d66 0x4440ae8b8302c6 0x35c3cb80c50ca2 0x38400480e90faa)))) (q (q (q (w 0x13c462683bd0e66 0x1b2c1ca8401061e 0xdba431c85d0306 0xcdc17489099212) (w 0x3140b189778ca2 0x3a43ea80d70f2e 0x21740c1873309e2 0x10041de88630f5a)) (q (w 0x28fc1cb8c1090bb 0x21740ae8049008e 0x313407480e10012 0xc3c1de873309e2) (w 0xe5636583950802 0x57c0ae80e71201 0xef64f7899b1462 0x2882200c0e11289))) (q (q (w 0x11842f544f188c6 0x1b2e13582771042 0x11842f282af0bd5 0x218e102899e90bb) (w 0x118442e82930bd5 0x9ac170899690bb 0x2d0a480c2df05ba 0x1944483494583e2)) (q (w 0x28bc1d88c2c920f 0x266a4cac4b70966 0x28bc61649979206 0x208c48a896a97db) (w 0x30b60d182dc92d7 0x242632889bb1211 0x10a41cb804b1821 0xba42634c378856))))) (q (q (q (q (w 0x143c38a82ca9877 0x2e7603c8b9c8e2b 0x2842622c0e710c9 0x31140af815b175e) (w 0x1ccc4cd8397173a 0x14f40e081a8989b 0x19a428a4c518a6a 0x3404e82770cd3)) (q (w 0xb1429581db03b2 0x212c114822d0592 0xdcc36688710d66 0x2072425c18b0ca2) (w 0x39c0af4c5383b6 0x5944bb4c558012 0x4440c587ad12ef 0x3a400487970faa))) (q (q (w 0x261406280e701ae 0x1ccc508815f02ba 0x313440d83950f82 0x316616f87d498af) (w 0x21c411681830316 0x59c19b88dd0d9a 0x2bc3bf87ad048e 0x16c0398a15021e)) (q (w 0x315c070815f02b6 0x266c3288c4d1036 0x31361ca87c10e66 0x315e19b816711b9) (w 0x22612cc250fa9 0x1dfc21f8c2714f2 0x309e1248247103e 0xe6451a847d0969)))) (q (q (q (w 0x207c21f877e98b7 0x25e262ec249048e 0x10fc216881f0782 0x15d24bcc42f00e6) (w 0x21c44b6822b1742 0x1dfc0b483730d9a 0x14ec286853f12f2 0x1f0462e86510a7a)) (q (w 0x23140764ba1872a 0x23161cd83970842 0xf6c5be81550859 0x31344628ba1103a) (w 0x2e92462c0ef0792 0x494090800900fe 0x5625d2c3db16fa 0x2e841cd84211206))) (q (q (w 0xf245d2881d118a 0x240c0ae48c5989a 0x1086626839b0842 0x56406980cd0011) (w 0x31345be83dd083e 0xcdc4de8c569743 0x49c08a87e50f5a 0x23124dec6510212)) (q (w 0x26f45d0879705d2 0x143429f89790efe 0x2074210853d0a76 0x62c40d83c9174a) (w 0x31740c18c4d057a 0x572210c3950f82 0x23162048bc11346 0x240c4bcc07f1631)))))) (q (q (q (q (q (w 0x2612462cc4d118a 0x1f940938b7d083e 0xf245d2881d03b6 0x206c0c18c4d0842) (w 0x1f0446287d50316 0x314c3f24421872a 0x744273832f07b6 0xdcc36688710456)) (q (w 0x2b43cb82e902d2 0x19440ad80cd0156 0x16c46287d5189a 0x91c204807f11ea) (w 0xe543e080730efe 0x117622e837e930b 0x138c273838f0806 0x20741ed8a5b0b06))) (q (q (w 0x5724d1c1d103b6 0x1fc4b74985930a 0x10844c28903137b 0x1f04626818b1036) (w 0x108646287d5072a 0x31406989770f2d 0xe04425881a92ef 0x5e4216851705ce)) (q (w 0x199c41083db0b0e 0x9d41368277103a 0x7440ed81d303b2 0x21c44448229062e) (w 0x1f0432883710d9a 0x25dc0af4b19872a 0x240c3f287ad00fe 0x1f546268127022a)))) (q (q (q (w 0x10864c28421118a 0xc645fd81d90ccd 0x9b436a867506da 0x14ac4eb871704ea) (w 0xc5a462c18b0ca2 0x231428686cb127a 0xe74612881b0316 0x194425b84b30702)) (q (w 0x1f544f783950f82 0x9dc62c46cb8016 0x222418b893d84d6 0x118462b88210d9a) (w 0xcdc3bf84b7048e 0x1eb4035801f0042 0x4544cb81550fca 0x1f043288109024e))) (q (q (w 0x241a0aac9ef072a 0x91c0b4882113b2 0x114021877f0cde 0x1f543cb800900ce) (w 0x3a407380d701c2 0xef40aa815b018a 0x1f04626842113de 0x26d418a4155872a)) (q (w 0x161c5c3857c877b 0x25de070815a8843 0x206a4c2c3970a79 0x14341c0839d118a) (w 0x2084230885d096e 0xcdc3ea800b13d6 0x76c19b89be918b 0x194408481270fca))))) (q (q (q (q (w 0x10b41d78428936b 0x26fe092815c875f 0xb624ebc39718a1 0x6ac0be81bd052e) (w 0x256c25b49d996be 0x2e861248228970f 0x2f9a480c1631201 0xc6c44486cd184e)) (q (w 0x58c3288a4304d6 0x147c08887ad0212 0x48c3f287c103b6 0xe540aa814f0012) (w 0xe5412487c0974b 0x245442b861c97cf 0x179c2f686011046 0x27244108521104a))) (q (q (w 0x239442a831b04d6 0x62c11486a30d4a 0x76c28c8ba50faa 0x1f0408486510ad6) (w 0x48c3f281110f5a 0x207c5f383950012 0x213446e45218a3e 0x58c0c585870a1a)) (q (w 0x2f9c1ca87c102aa 0x2bc43624601867a 0x9ac2c1870b0b12 0x209430087d51486) (w 0x5540a783950ca2 0x1eb44078049008e 0x2f9c09187e50222 0x2453c842f0a3e)))) (q (q (q (w 0x16244688a708c03 0x18cc2c385830a1a 0x10b421783810c02 0x11c290881d14f2) (w 0x207c48180090092 0x18062de85828a43 0x2453c8049008e 0x13ac19e89d0909b)) (q (w 0x197c3ea48d186be 0x53c084882113b2 0x1f941ca87c102aa 0x6340c3899e9393) (w 0x2dc2a48529030f 0x223c34281330172 0x164c2c888230f2e 0x130c26286c50d8e))) (q (q (w 0x12cc1af833d11a2 0x2cac22b882512c6 0x213440e85191392 0x10b4469838108e2) (w 0x225440d852114f2 0x1f0440787ad0fca 0xc408880490246 0x240c08481630012)) (q (w 0x2de1ca8155029e 0x15ac32f85190ce1 0x2e61ca87c11036 0x17b42958b090c75) (w 0x6362f585e90a1a 0x1e5c09980f10589 0x1b0c265868511c2 0x1c2c49f88230d8e))))))) (q (q (q (q (q (q (w 0x20844e982770bde 0x18cc275833d031a 0x12cc08481630ca2 0x5540a784b70702) (w 0xe543e0818b101e 0x245c4f5882081e3 0x3c4412865514ee 0x58c3d687d50172)) (q (w 0xe54521881b0212 0x5540a784b70702 0x285408780af0162 0x240c05b8007175e) (w 0x2e617b885e816f 0x2da078c24b0eed 0x2de0aa814f17de 0x6361e085890b05))) (q (q (w 0x5540b18651098d 0x22843ea818b17ce 0x3141ca87c1016e 0x1f5406b879705d2) (w 0x2dc0b080b71142 0x11c6097817486bf 0x1762263c3fd0889 0x1aac1144521934a)) (q (w 0x197e13b82c48b23 0x27a2342c3dd0011 0x92457146c782c6 0x15d439386d50e17) (w 0x194436387e503b6 0x2ee43cb83c102c6 0x554062842b07ea 0xf7c40e850d0096)))) (q (q (q (w 0x39c62880e10012 0xe541cb80b71142 0x21361af881b112a 0x29d2468c3950f81) (w 0x1f54468884d1086 0x206c1cb88950856 0xd7e05b88a106be 0xe5c44a89b114e9)) (q (w 0x11f425487529087 0x1a8635082288953 0x14ea426c0b702c1 0x60c0c5881b072e) (w 0x91c61d489591a2 0x10fc2e1877f112a 0x23440aa81630ca2 0x234e19587e4912b))) (q (q (w 0x62c48483310672 0x10a41cb804b1036 0x196441288950856 0x39c00487970cae) (w 0x213406280e101ae 0x58c3ea88d1103e 0xd7c05b88a102aa 0xeec1d984b4816f)) (q (w 0x208423086ca86bf 0x1b34444831704ee 0x58c328833706e2 0x1f944cb810902aa) (w 0x266c08a87ad024e 0x9b44cf46cb857a 0x5845f386ca909b 0x91c3e046cb816e))))) (q (q (q (q (w 0x24544624895872a 0xaf4365881f0cb2 0xe543e0815502c6 0x49c3f289970212) (w 0x266c0b081150f5a 0x5c43cb46cb816e 0x231612382f70efe 0x14ac2ba8a050e21)) (q (w 0x103428784130822 0x60c51284611042 0x10361ca87c11336 0x8b2208c90102a9) (w 0xe54210441380be 0x69c51284610a36 0x1c464cd87e50822 0x1c4440e81db0819))) (q (q (w 0x69c512881b09ba 0x1eb436587d50822 0xe543e087e50fee 0x45409389970212) (w 0x2dc4cd8161024a 0x24544d389e6881b 0x1032208c6511046 0x103605b899b1462)) (q (w 0xdfc25c8393107d 0x17a42f6848b0c3e 0x208c48a82c704d6 0x3a43ea80c50ca2) (w 0x2dc4cd8a2f09c2 0x1b2e0aa840d029e 0x122c2f488d50c61 0x20fc296839306fe)))) (q (q (q (w 0x1af442a86cb16ca 0x14642ba87270e46 0x1384074885d0a1a 0x76c18783c1145e) (w 0xf8440e83950f82 0x240aa814f09ce 0x266c20680e101ce 0xcf43d946cb816e)) (q (w 0x23942b983150b16 0xb1c35c86b513f6 0x2d64412865905d2 0x266c32883931852) (w 0x1e5c0aa814f018a 0xe543e081db01ae 0x3a43ea882104ee 0x2dc5b284b1081a))) (q (q (w 0x206c0c587148e23 0x2d9425883810e22 0x3141ca87c10ca2 0x3a43ea882104ee) (w 0xe4c6284711881a 0xc54287881b1892 0x1ad44fd88e50aea 0x1c4448a82c70d72)) (q (w 0x1b2c410851d04ee 0xe543e0865103b6 0x138407487d5018a 0xf8440e83c1145e) (w 0x240aa814f09ce 0x266c20680e101ce 0x1b1c3f246cb816e 0x266c273804b0d96)))))) (q (q (q (q (q (w 0x1f540aa814f018a 0x384073800901d2 0x2dc20680d70f2e 0x19440c5897e8d97) (w 0x1c56628881a8e23 0x1c4640e851d0e22 0xa54155832b03ee 0x3141ca87c104d6)) (q (w 0x3a43ea8155029e 0x111c07080e70012 0x1184410840d095e 0x1c8e05b899b0d96) (w 0x58c32886b31325 0x60241fc33102aa 0x217627783470abe 0x17bc36487510c39))) (q (q (w 0x14e429f885d104a 0x245441f82c90306 0xcc44cd86511046 0x192c5ba475189d2) (w 0x21760c5881a8c97 0x1d4441f89c51035 0xe543e08651122a 0xac42b286308ea3)) (q (w 0x1964628835502fa 0x192428283790ea2 0x147427181410c96 0xca40fb804b03da) (w 0x3141ca8723065e 0x3a43ea8155029e 0x12ac07080e70012 0x208422a840d095e)))) (q (q (q (w 0x2dc4cd86cb08c2 0x138c1f087108c97 0x53c06283950f82 0x384073800902aa) (w 0x1f9413b84af088e 0x1b2c23088210c96 0x103407487d51336 0x58c1eb4711816e)) (q (w 0x209427b80d70f2e 0x1ad44d285d90bde 0x3140aa8915058e 0x1f9413b84470ca2) (w 0x103407487d50c96 0x1b2c23088211046 0xf5e38880b71336 0x27da35ac9571035))) (q (q (w 0x58c32a88250672 0x1f9413b83d702aa 0x1b2c23088210c96 0x3a43ea80c51336) (w 0x2dc20680d70f2e 0x12cc3178822816f 0x60c22385ef05ba 0x1cfc11785db0bae)) (q (w 0xc5436286c311e2 0x2dc0a9805b0ca2 0xe543e081db02aa 0x7c52143d78672) (w 0xe541eb826b127a 0x143c0aa80b702a6 0x9dc1de43d79036 0xce41eb87d51396))))) (q (q (q (q (w 0x2dc02d865103b6 0xf5e40d83950f82 0x26942ba89750bb5 0x143c4e586a3140a) (w 0x30ac51789b6881b 0xaac14a846313f2 0x10340e8832f0656 0x2dc0a8805b0faa)) (q (w 0x20841ca87c102aa 0x8450f464b9336 0x5d2361c4b70966 0x208c1d084b50996) (w 0x50428286c906f2 0x19c02284e309d2 0x1b0c22a81510012 0x209405b815502a6))) (q (q (w 0xb72362c3311336 0xcc4362801f16ae 0x1944197832b0516 0x1f94325815102c6) (w 0x1d1436a882507ae 0x111c2ed87650eba 0x2dc0aa81530d86 0x1b16410881b0a1e)) (q (w 0x5540b1865106dd 0x308c41146cb85c2 0x12e436586350c3e 0x8416e84b505c2) (w 0x8bc2b880090306 0x1d3c36281d10086 0x1d9436a86ab13f6 0x192c2ed87450e82)))) (q (q (q (w 0xe543e0805b0ca2 0x54c3618463088e 0x206c28780b702aa 0x209441083d70fca) (w 0x10c4a746359336 0x18d4135832f0652 0xe5441083d70fca 0x20940aa80b702a2)) (q (w 0x1c2c3cb43d78ad6 0x25ac32c84cb103e 0x1a9443888550d9a 0x12d43ea84b91396) (w 0x2400f802105be 0x9ac19781d10086 0x54402d81630ca2 0x118c40d83950f82))) (q (q (w 0x1b0c23088251042 0x266c05b815502a6 0x14a41c187f68c6b 0x13a431e85970a86) (w 0x207c3cb84e305da 0x2d9432c84cb07aa 0x25ac16285f30bea 0x215447087130bb2)) (q (w 0x1a8c35289a51226 0xcc43ea818b1396 0x16c328832905be 0x206c1ca87c102a2) (w 0x20744128821088e 0x74431a846107ae 0x8425a84b9003e 0x1b0c23180430012)))))))) (q (q (q (q (q (q (q (w 0x55405b81531336 0xe0e58784e285db 0x25ac5b2865907aa 0x1f544e586a510aa) (w 0xe543e0815100b6 0x209428d88211036 0x1b0c23083d7103a 0x266c05b815502a6)) (q (w 0x28ec41145438972 0xa04170818105fe 0x12e4176854305ba 0x2400f8021096a) (w 0x111c0e8804303de 0x2074412882108c6 0x54c361846107ae 0x18d44cd80b702aa))) (q (q (w 0x18e42c4857e85db 0x17bc2ec87650eba 0x209428d8821088e 0xbb419583310c6a) (w 0x1b0c23083d7103a 0x2dc0a8899b02a6 0x100c2c2454382aa 0x16b22c2c3d509c6)) (q (w 0x16142bf85f38436 0xcac2a188230cb2 0x207428d815105da 0x54c361846107ae) (w 0xbb64cd80b702aa 0x12d4010889f0b0d 0x20742c2846316ca 0x544230851b07ae)))) (q (q (q (w 0x2dc0a9899b0d86 0x24544c643d782aa 0x1f04328818b04ee 0x7c5af4543872a) (w 0x17bc2a1458593b2 0xef411745439046 0x9dc2a183d703a2 0xce42c287d50316)) (q (w 0x194441282ed0fca 0x206c1ca87c100b6 0x11844108463088e 0x2dc0aa81530d86) (w 0x12e459942ed9336 0x15042088529077b 0x1ae44478657103e 0x19444118915058a))) (q (q (w 0x1f0440d818b05da 0x118c2c287d504ee 0x1b0c2308821072a 0x266c05b815502a6) (w 0xf5e17686550fca 0xbb2208c2470efd 0xb743ea45438caa 0x133c42f80ff122a)) (q (w 0x7c01084b50972 0x138c40f80450012 0x19441bc84f30cae 0xe543e0815102c6) (w 0x1b0c23184551036 0xbb405b815502a6 0x17d62a188231336 0xf9c5928a0909c5))))) (q (q (q (q (w 0x544001806b0042 0x266c1768155016e 0x2f7427143e78bea 0xf9c00480450086) (w 0x54c361846302a2 0x266c17680b702aa 0x2e43cb43d787ae 0x8425a8b250972)) (q (w 0x58c32889df0012 0x118c40d83950f82 0x54c36184610a36 0x208c4cd80b702aa) (w 0xf5c40f85f50a86 0x2e632880b887af 0xbb6176865707ad 0xf5e00f80210a79))) (q (q (w 0xdc41988b6d11a5 0x5540a881630ca2 0x19c3bf82470086 0x26b21f3c3950f82) (w 0xcbc411844704d6 0x14dc3f28555159a 0x8b4115818303b6 0xf9c36688710eca)) (q (w 0x208428e877f048e 0x19c02280430cde 0x1f040a8805b0ca2 0xbb432b8825072a) (w 0x20740aa80b71336 0x12dc230851c8a87 0x2fb22fac02107ae 0x18d625b84b30726)))) (q (q (q (w 0x17d4004864b88c6 0xbb40a981510a86 0x150e0aa80b71336 0x143429f89a90c35) (w 0x2cfc1eb853b0972 0x242f7801f0042 0x111c23084631042 0x20940a981510c6a)) (q (w 0x196441182ed0cae 0x1a960aa80b71336 0x162448985ef0c6d 0x160c367882109d2) (w 0x10c1f3866f09c6 0x196441186a5008a 0x54432b88250a86 0x150e4cd8155016e))) (q (q (w 0x162c29b853f0b6d 0x12d231bc81d0a3a 0xdfc5b286a58726 0x60c31b85830806) (w 0x1b4c4388735045a 0x18cc32d83e70d9a 0xbb40a9805b0ca2 0x1dfc125866f0086)) (q (w 0x1f042a1881f00ce 0x139c22a84e3072a 0x2dc4cd804502a2 0x2c940ba43e782aa) (w 0x13bc27984f70726 0x19c17683e7104a 0x266c0aa815109c6 0x196a1f3c0b7008a)))))) (q (q (q (q (q (w 0x7c2a1853b0c56 0x118c0048b3f0042 0xf9c4cd81510c6a 0x55405b815305da) (w 0x14ec1af837e89e7 0x8427985f514aa 0x11542318009003e 0x266c17683e70c6a)) (q (w 0x55405b815302a2 0x744198849c85db 0xff42c1864f07cf 0x2f0c1e885a513e6) (w 0x15a41bf817d11a2 0x14ec23e851706be 0xe5c53a84b50a7a 0x54c02d81630ca2))) (q (q (w 0xe5403987c70caa 0x55405b82ed0cae 0x12dc23e837e89e7 0x55405b8153096a) (w 0x2844232851a8a87 0x2dc0a888ef14fa 0x206a2fac2ed02aa 0x234440f88230172)) (q (w 0x17d42a184c90f2e 0x58c25b84b50972 0x55405b865702a6 0x12e405c45438caa) (w 0x116406884b30f2e 0x23440aa815302c6 0x1c5a05cc0b71422 0x160c29281d1187a)))) (q (q (q (w 0xdfc53e85a50a1a 0x208c40d85410172 0x16c32888d1103e 0xe5403987c70caa) (w 0x108c1c683810cae 0x2dc17684f30a86 0x150c1c68423141a 0xbb40aa815109e6)) (q (w 0x1e400440b9816e 0x2dc50782ec88b3 0x150e232851c89e7 0x17d61cb8a75113a) (w 0x16c0b18915130d 0x1cc3bf88d102aa 0x217a31ac0b705da 0x2cc17084b30972))) (q (q (w 0x18d43ea8a4305ba 0x207c41185f51036 0x195c32a84f311a2 0x54c0b183950ca2) (w 0x2dc176807f02aa 0x2f8427945f58172 0xde4467838d15ce 0x54c0a880b90bea)) (q (w 0x2e61768155016e 0x54c0a88be1141d 0x13ce05b82ed02aa 0xca426580b30965) (w 0xba43f283310f2e 0x18d44c38b6d06e2 0x62c11688710d9a 0x54402d81630ca2))))) (q (q (q (q (w 0x2844468815502a6 0xbb4039877f112a 0x10822fac4f3016e 0x2cc28d84b70846) (w 0x1f54521828b051e 0x54c1ca881b0bea 0xbb403f807902aa 0x18d605b84f31422)) (q (w 0xdfc5cd85c30cb5 0x14ec23e835f0c56 0x18d41cb8a75175a 0x2844176815502a6) (w 0x2e42798825016e 0x29d42a1853c8c6b 0x76c39d4543872e 0x1f54521828b0fca))) (q (q (w 0x20742a1881b0bea 0x28443bf88250c6a 0x58c1ca84f311a2 0x1cc0aa815300b6) (w 0x2e405b82ed00fe 0xde44678b9e8173 0x91c19c837089e7 0x1cc44a877e8a87)) (q (w 0xca22fac2ed016e 0x9dc3f2832f07ce 0xaf4628850d0bb6 0xe5c0a88163072a) (w 0x119441080b3088e 0x1fc03c800914ea 0x26940aa815305da 0x60c2fa822d0d46)))) (q (q (q (w 0x16c32888d10172 0xb8447943e7816e 0x2cc1f387d505b2 0x60c02d816314ea) (w 0x1fc03c80b90012 0x1dfc468815502a6 0xf9e05b82ed00e6 0x14ac28784211039)) (q (w 0x146c145881b0306 0x108c1c0828f1042 0x6bc52180b3096e 0x2e4004839507ce) (w 0x5540a9807f00f2 0x8b20d7c0b705da 0x6bc38b86ab112a 0x16c32888d10efe))) (q (q (w 0xbb405c818300e6 0x13dc27140b7816e 0x9429e40b9822a 0xb840c188f2835f) (w 0x139c05982d905be 0x27841d742ed82c6 0x74424e43e793de 0x11ac23f84e28beb)) (q (w 0x1c0764635959a 0xf9c39946378006 0x21c23843e7816e 0x19ec3408065021a) (w 0x436330800101aa 0x19441b982f714e1 0x11c65f3815502c6 0x29c42f684bf1091))))))) (q (q (q (q (w 0x21542b985890c9e 0x11c436686d112da 0xf041ed881d03b6 0x5b427b80b90f2e) (w 0xcdc19c87ad104a 0x234439989ef02aa 0x11c619880b7100e 0x10b41d7839b1205)) (q (w 0x19be05b873313de 0xe042f484470945 0x17b429f88210a76 0x60c13582771036) (w 0x241c42f89050c42 0x3bc06384bf1212 0x2dc40388d10ca2 0x1b4442a86cd0dde))) (q (q (w 0x11c40b18be711ba 0x128e0aa89151046 0x240c0ed85950ae9 0xe3c1cd881d09de) (w 0x14dc29d850d0a2e 0x2dc39989ef11a2 0x174064884c89df 0xb2416281d303b2)) (q (w 0x1656328822911e6 0x207432d89e11419 0x234405b873303b6 0xf741d746818b5e) (w 0x16c60680090d73 0xe6c48186810456 0x16540c1853b071e 0x188440d853f0a9a)))) (q (w 0x1ccc4f7865110be 0x21c405b880711a2 0x1b4442a86cd0d66 0x11c40b18be711ba) (w 0x5c43bf89151046 0x128e0aa84a30f2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,109962371203209),(83,1139545412208287850),(91,1761375),(92,139102919409821),(104,118211795427475),(108,100616656593031),(109,968386083359498375),(120,6862837375892594237487),(134,30409356245411234084552696772576755718),(140,1094495670428213395),(163,66497856896848966259548307),(170,1310815),(188,222104838832168),(195,31131758528153741401669642),(198,129204025663563),(215,1040455769877831815),(226,64987400553562886739443847),(239,13355924648406880313355),(240,17531343052985563827470346),(241,32038452888361113923944458),(306,131953275027600),(307,3023159),(317,14757656497436332810258),(333,34456489031063754745643026),(374,298120920141715283829791297736076806987790),(387,136351858475181),(388,136351858475160),(389,11806195461140489961489),(431,128107534688406),(437,55008338653982442557538326),(443,222656742391880),(449,76171182131347190535766170),(458,1433695),(471,986402131404865678),(475,8855414550312466382990),(478,118207567044679),(481,27506161805062804009533446),(484,127007620407462),(491,127008760782983),(499,129202952192095),(501,1630361895557636173),(512,120410952958099),(518,298112943394403008346163708705078174367758),(520,9664077871),(521,91276814245717717129936913),(528,8670987639222433071242),(536,13577366650333038239821),(539,132505379938511),(540,579421832554398342737652990090),(548,27506272503542194532073478),(552,264948790558054204299589271594),(556,113809252540550),(558,986404330562715795),(568,62128782811195),(576,133605831123122),(584,309521584070567438007627341874),(588,8966135548799832473746),(590,18740564029514220810010638),(593,9150094019550538850359),(596,977399330801049742),(611,1080985420631179408),(614,136354006221005),(623,120960977551507),(631,896345061966868526263392002107),(632,69521315270132641979064454),(633,8634058129426230091926),(640,138553297944732),(641,1094495120471548054),(656,1878064824006098994),(673,96718677534444377008766993),(676,36573880323514957748928556),(695,198465338834984),(704,8670987641972487217325),(706,599232499111764944048062873743),(712,15975159617400802197542),(715,37783101318056363772248104),(716,14610325769466728251436),(719,1139543212648317098),(730,70730278001249820706291850),(761,1135039063399170237),(762,51683866455032906278764558),(768,1085496716839960746),(775,136355885244595),(794,599229175598864247485581377675),(795,963870386017198219),(799,12483739711),(805,8523382168580042965139),(809,28991799358),(814,213856219643910),(815,93695994050526330485137446),(816,216055242899462),(817,213308745809960),(818,34456525915544702910005266),(819,222652312666118),(820,4206335084793312657414),(821,224853617901608),(822,113643639274792352479641625),(823,127007150162015),(824,124258908258418),(825,12802319643320634392602),(826,3547451),(827,129204361674891),(831,3547417),(833,3416349),(834,986402131471908998),(837,216057524879400),(838,218256548134952),(839,220455571390504),(840,3187043),(841,3187015),(842,56826413437437686706446470),(843,3186983),(845,32038674276311596202786826),(846,127008090284167),(848,11843088944889862635558),(850,1040450275608436886),(851,20334755902),(852,2744623),(853,3547439),(854,36272091640008665385730100),(857,3383607),(858,128658296430691),(859,2548015),(860,986402128183541899),(862,3547447),(863,37782916841616125345742908),(864,3468267142023601340442),(865,8486470663288824971407),(867,463040959980611042859781660694),(868,14020088512500852293692),(874,3547457),(875,3252585),(876,8523206506205483950226),(877,218258695880776),(878,9298276039463033012434),(879,224306009833544),(880,64685206127272410331078795),(882,181972664418344),(883,1508768004556062768),(884,2332732148481149351820365128089614),(885,3468343710914586329102),(886,3514703),(887,3383639),(889,3449175),(890,257522661479598424338324570134),(891,3514711),(894,3383643),(895,3416411),(898,3514715),(899,1824024375511933004),(900,109412615340170),(901,96718234812584408956272665),(903,3023207),(905,3449191),(906,8338820134110172856422),(908,837771247530205330),(911,2974017),(912,13577366650333239574576),(914,134702725243050),(919,824256598411174023),(921,14631485535),(922,3481969),(923,133604756594739),(926,824250001340702771),(927,3449203),(932,205064556347464),(934,11806195462790361382941),(937,977397681265098894),(938,69519986937908557633470598),(939,11806425148020624842784),(940,9003105606939157643476),(941,7896026202252887867535),(943,25569247294),(944,1035943925054292115),(945,423372453860212768),(946,3383667),(947,27918057534),(948,28186492990),(949,28454928446),(950,284757342343890301735884415038),(951,1135011022027186332),(984,1135035759427665981),(987,138548934582331),(988,6715272446999947296814),(989,12483674175),(995,131953073455153),(998,1135002774078464046),(1045,8929260079443331440723),(1056,95667176218673),(1057,1040449725315334286),(1058,1040440377856114857),(1059,113813011112078),(1061,2089323418941965087207324924633120),(1063,1040432130981970062),(1064,118761685926041),(1065,91277847263391892245962766),(1066,3449209),(1067,136354877808745),(1068,8634062630277010899082),(1069,846779546229465235),(1070,126447528566823),(1071,299615645461891769839768690720),(1072,118207634620554),(1073,18438037404183536125165574),(1074,118207634555014),(1075,1117012018828288152),(1076,7516692539),(1077,1094503917638443206),(1078,1094478076094898346),(1079,15771983935),(1080,3383599),(1081,119311441690777),(1082,12215238719),(1083,36574286196931022201487422),(1084,1044962120431952007),(1085,118761685827719),(1086,98416425296010),(1087,28723363902),(1088,23287545918),(1089,27716730942),(1090,4464580491881910616120),(1091,299612924825278217823925354518),(1092,3383611),(1093,76171182131347190535807180),(1094,4464634535077439062072),(1095,3481959),(1096,1914086473058533414),(1097,12550627462),(1099,1094477525801844870),(1100,3468267139824309649430),(1101,101167352135833),(1104,118209782169742),(1105,133603280773267),(1106,96218408665131),(1107,4169450606599028211774),(1108,36574175471425634928410672),(1109,1360113478899384334),(1110,1080949679992578107),(1111,116562259992721),(1112,954876934080757899),(1113,70730204160225930346872970),(1114,120960977617043),(1115,8486466158039661658246),(1116,114363101986887),(1117,37480722275684918531293224),(1118,1058448728514674830),(1119,91277699689437103546294314),(1120,2072696),(1121,1396182408629731366),(1122,725146064285737007),(1123,10738622606),(1124,8633913992245169840270),(1125,1441220604195176496),(1126,1135043461982617785),(1128,778286),(1131,2629947),(1132,1044962122311065775),(1133,113811198836890),(1134,1441184870067208224),(1135,3481935),(1136,3449143),(1137,3121473),(1138,3416379),(1139,103914385932346),(1140,37783211930970660580843549),(1141,86322065850502),(1142,10537361542),(1144,3481903),(1146,80273946493006),(1147,14362075215),(1148,963850594203779167),(1149,13892706350),(1150,9597206574),(1151,6899906535768877908119),(1153,14698111110),(1155,28714017582901922745229334),(1157,299616551824215101230518034457),(1158,3468267135425726169102),(1159,1040432131183337622),(1160,1139531116342493384),(1161,3416445),(1162,16643465271),(1163,16644489273),(1164,1121496924475826326),(1165,113810192154763),(1166,113812004143243),(1167,113811266068650),(1168,102814740267142),(1169,96218006110347),(1170,87971266240659),(1171,102815075868819),(1172,103366643826827),(1173,842270997189091467),(1174,120409073827982),(1175,842269349062525062),(1176,842267148361449518),(1177,96217603424395),(1178,102816082477195),(1179,1062978718233223343),(1180,1491007),(1181,113811198787734),(1184,1139547611231699122),(1185,1094504467595583658),(1186,73146911988719982226849931),(1187,232760536037201907819716591638),(1188,1094503917571162290),(1189,1896072624640409638),(1190,1085494517078286505),(1192,4612109390880442679325),(1193,842269348726947979),(1194,13208413754460270542886),(1196,842269899086741643),(1197,73148055835491134084399250),(1198,8633918497494601515146),(1199,842274297670189203),(1200,842274297670213779),(1201,138553096110173),(1202,129206173802669),(1203,1135039063399211180),(1204,131955691233424),(1206,3383659),(1207,1040445877024571527),(1208,1053958323832209555),(1209,120410080493651),(1211,118208238665875),(1212,113811735707783),(1213,86321998798998),(1214,118208037339289),(1216,64987400504012844940984455),(1217,9298154412583192723617),(1218,1040455773166624934),(1220,3121515),(1221,1914089222441615402),(1223,1544801199621603384),(1224,102816753819802),(1226,986406529988247702),(1228,101716906614956),(1230,17833685210871661313736710),(1231,1918659564040838266886),(1232,32340684347767820887670790),(1233,4685778899052523130134614382075947),(1234,3416435),(1237,936862532081139847),(1238,13651153631026661179442),(1239,8338874179505261527154),(1241,8633913992245169733770),(1242,542264587030537731814260473885),(1244,1135028616293875868),(1245,136349642858551),(1246,127007553347719),(1247,120407261823115),(1248,98416425255046),(1249,131949784834155),(1251,1085485721589465289),(1254,963884129509826655),(1255,13208332681418425950255),(1258,113810192121991),(1259,69823804979453883109982342),(1261,129207784136843),(1262,1058466322848465038),(1263,129207784038539),(1264,129206979223647),(1265,11806461176817576706080),(1266,36574175471425635465281592),(1270,11142477469355365228586),(1271,14362984543),(1272,116009215410323),(1274,11843088949288446083094),(1277,3481963),(1278,103915594293390),(1279,96218677321870),(1280,94904919870141509616984090),(1281,13355929156954310008879),(1282,3416427),(1283,1085481323140268174),(1285,15975159623998677336106),(1289,93695551328666912121307183),(1291,83568722632727),(1292,131951059410991),(1293,14020088508102268911676),(1294,113810661916807),(1296,8486470663288824971398),(1297,1117027410178801816),(1298,118211594215559),(1299,121510599164104),(1300,114363102478511),(1301,1094493471136465043),(1302,972895728220422279),(1305,1080963428250878096),(1306,968389382498336903),(1307,100616455241779),(1308,1116994424494465176),(1310,121510196502728),(1311,113813011087535),(1312,1035929630799093894),(1313,8486326530506415587462),(1314,8486326528306452783238),(1315,1135043461982617789),(1316,87971266175115),(1317,134156726853683),(1318,1094477526070509718),(1319,1094477526070542490),(1320,1103503417425625244),(1321,977398780709625990),(1323,133605831188693),(1324,1094498968963555482),(1325,1058466322915647686),(1326,1094498968359362743),(1327,133056142303399),(1328,37783396492988639521259576),(1329,3468402267056396288026),(1330,32342234076958386819817534),(1331,1099011915513651410),(1332,11806479191216153165853),(1333,120409141239986),(1334,7505387856700126030729720984199195),(1335,13356005721448725102666),(1336,1015928),(1337,86321528971406),(1338,1040449725517127830),(1339,9335146991469098057834),(1340,114363102093451),(1341,1139539913509396685),(1342,1139539913509298381),(1343,114363102445713),(1344,84122707042446),(1345,1099011914909311159),(1346,120407261945998),(1347,8966176068551893532811),(1348,6604357750841611313174),(1349,693638465322098827),(1350,1085494518957400233),(1351,3468267142023601274906),(1352,21542715454),(1353,113809789468811),(1354,10335993889),(1355,3468267141473241481242),(1356,10335928353),(1357,36573474423075646063656985),(1358,10067492897),(1359,118761685926023),(1360,114363102478471),(1361,37783101309054662612598832),(1362,109411742892167),(1363,8486475169637500305608),(1364,623996742240588306150480822446),(1365,8486331036855090659496),(1366,13208413754460270772294),(1367,824256049930616982),(1368,950360688727310483),(1369,896316943107408007),(1370,1044962122311065769),(1371,1121523315976364201),(1372,1121529913046130869),(1373,70126220951341723301773511),(1374,8560329705974331457736),(1375,1040455772629418119),(1376,1103484725191131290),(1377,936862535235461255),(1378,75264598406563314047271062),(1379,1080992019110232231),(1380,1121529911972389045),(1381,74961333870937287085834423),(1382,986403780672577675),(1383,8707921672962785788108),(1384,28413151371725998391779357),(1385,851278747542053002),(1386,1040450275608510671),(1387,10738647067),(1388,102816283967627),(1389,10738647179),(1390,62266099870727869073277062),(1391,36574286084318489246695449),(1392,896316943107276935),(1394,1657386792527724561),(1395,8634058125577939419334),(1396,103366643826845),(1397,109412145545351),(1398,100615448510598),(1399,12282159242),(1401,423372453591777312),(1402,981904030141407383),(1403,133597307232307),(1404,1053937981860438159),(1405,134156727500883),(1406,299615945996093090830559313938),(1407,8043618171440365387911),(1408,264944558653512676857186967592),(1409,133603012305043),(1410,1040449725516931207),(1411,127008023134343),(1413,1950092727538876448),(1414,63145348290970495287153816260730904605),(1415,9298240006267967611082),(1416,4612109390881181007904),(1417,91819019985034),(1418,87970997739655),(1419,120960977551547),(1420,2442213376634637673711150877205789949087137798),(1421,10738581527),(1422,13208337187768711700559),(1423,968389378673074311),(1424,139103053611165),(1425,200664362090536),(1427,76171477315286115515269330),(1428,1094504467595583690),(1429,1139544311555875029),(1430,972895730301067417),(1431,1139544311555596466),(1432,1085496717980950733),(1434,1040450275608510665),(1435,1058466873409224843),(1436,127008761258150),(1437,76473524203656097062863002),(1438,73450951463264434129682638),(1439,1040450275608019079),(1440,73146911988722182323912850),(1441,8929066404872709161106),(1442,11437787504121840328726),(1443,846779545692643467),(1444,1058449279075721355),(1445,8929215044004330766538),(1446,828762947153215635),(1447,101167351947411),(1448,71032730812578762820239498),(1449,1094477526137757862),(1450,1139514622124392616),(1452,121510733349021),(1453,10738679823),(1454,8560329705972183711912),(1455,8929061901822569136274),(1456,8929264565456209068167),(1457,1085496717980852429),(1458,136903762043084),(1459,71032730754029767500349595),(1460,1121523315976511686),(1461,11806479191216354689056),(1462,1441220604195110944),(1463,8929070911221921120426),(1464,4280162592940142247998),(1465,842273746773524627),(1467,842273747645841542),(1468,8966176069101918019757),(1469,1094498968963268755),(1470,986403230916870298),(1471,1094478076094898330),(1472,1121529911972421813),(1473,113809990828177),(1474,1044962122311327951),(1475,8929206034604978520210),(1476,1121523865060548665),(1477,936862535503929483),(1478,995415378108162204),(1479,224857711607857),(1480,127006881923177),(1481,1058460275534053515),(1482,1094493471136735379),(1483,1121529913046376658),(1484,1094495119531794579),(1485,1058460275534569670),(1486,113812742340747),(1488,11142342361366476963878),(1489,1094477525197996179),(1491,1044962121035858055),(1492,1044962121035997319),(1493,1089990971155439762),(1494,1040450275608486035),(1496,9150666051479267909830),(1497,3039575),(1498,1121523315976560841),(1499,103367400751576146292432918),(1501,103367400751576146292432966),(1502,309521584070535899066608844832),(1503,8965964399367460831366),(1504,100616052621459),(1506,9150368735829206351897),(1507,100616052613262),(1508,914325292021031050),(1509,104575551798932480008347677),(1510,74962367014719950362837190),(1511,13873068536200849948776),(1512,1693489811547914344),(1513,116008611299462),(1514,116009685147786),(1515,68613440138143526198296711),(1516,118207835914375),(1517,972895730904776839),(1519,846779546028163211),(1521,1116992766971658265),(1522,1058448728716075162),(1523,7584079921),(1524,94018647244934),(1525,1094503917571096746),(1527,968387729405624455),(1528,1058448728715903115),(1529,936862535503962251),(1530,11806479223652149010464),(1531,213308745850927),(1532,37781219524961070806728730),(1533,222104838873135),(1534,120410617757883),(1535,851283146058317978),(1536,102816485294234),(1537,133605831155925),(1538,792729752825897095),(1539,1058449279075868826),(1540,1094503917571219669),(1541,1085463729074946190),(1542,120406792102030),(1543,981904030141407378),(1544,8486322025257252274310),(1545,1044962122311000233),(1546,114363102445743),(1547,8670987648019868237962),(1548,1094478076094660755),(1549,1121529913046163637),(1550,972895727750660231),(1551,1040428282691272873),(1552,103366643761299),(1554,119311441510457),(1558,1040432681274695830),(1559,1085481323207401670),(1560,1121523865061097589),(1561,972895730300936330),(1562,1974396),(1563,532377088673105276788441964678),(1564,96218677100583),(1565,18740379562068535241023510),(1567,13356577678601401155658),(1568,1135011021960085660),(1569,18740564079054366466899994),(1570,14429642890),(1571,10201014327),(1573,1135011021960126620),(1575,117112015560848),(1576,8523413684433464967302),(1578,968361890613936266),(1581,968391031765778567),(1582,114912857038895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec2fe83f10e91 0x13bc29f8bd10b6e 0x9b4410865b0c66 0xb1c40d818304ee) (w 0x124c24a884b06d6 0x245425184bb097a 0x16bc46886511046 0x25b435980b7100e)) (q (w 0x1cd436888550d9a 0x2f9c3ea88dd0da6 0xdae238815502c6 0x160c33781d113d9) (w 0x16242c5881d13c2 0x2f9c46880b70ca2 0x61432f86ac8927 0x1c6c2a8817705ce))) (q (q (w 0x11e41f783ab06ee 0x18f431c85b90b6e 0x2344328851f0926 0x244c36686b310e2) (w 0x237436987350d9e 0x11c40aa816317ce 0x2c58c449394e2 0x20741f381091206)) (q (w 0x8a411681db00b6 0x2dc39989ef0ca2 0x2374366887111a2 0x11c40aa816317ce) (w 0x62c249881a892b 0xdac30a88d1092a 0x4340b0436b8faa 0xcc00781090142)))) (q (q (q (w 0xc54114831900b6 0x134447b86510456 0xdac46880b70e66 0x2374366888910e2) (w 0x11c40aa816317ce 0x23e4176877e821b 0x16c0a8815300e6 0x16e421784291542)) (q (w 0x20744f085830b12 0x1cd408681d103b6 0x5540b188dd0da6 0x234405b873313de) (w 0x4361b5847117ce 0xb7416b80e51381 0x2405982d885db 0xf741768a1d17aa))) (q (q (w 0x49c4f784e309c2 0x2dc399810d0fca 0xcbc169816086d7 0x8a411681d100b6) (w 0x11fc23544718306 0xa341ee8acd0927 0xb7416b82ed01be 0x5540b18370892b)) (q (w 0x125423888710d9a 0x1ccc09389ef06d6 0x2f9c05b810d0fca 0x582238c65111a2) (w 0xca414582d311ea 0x125450e84710662 0x49c4f788f706d6 0x2dc399810d0fca))))) (q (q (q (q (w 0xb3c4e6816086d7 0x1ccc09389ef0516 0x1ae40fe4471816e 0x127402d83e7092b) (w 0xcbc19881d10422 0x19441b584710652 0x27bc0aa8163072a 0x1f940938be711a2)) (q (w 0xdae05b8733021a 0x207428e840d0e29 0x208427383db0846 0x9ac44b80b303a2) (w 0x23441ca83290656 0x1ccc08687e5024e 0x1e402d836b0faa 0x23dc4f7807f11ea))) (q (q (w 0x162c35f440d816e 0x192440d88250a1e 0x13a440e851d18a2 0x13841e083db0846) (w 0x225c059882109ce 0x4343f28127072a 0x23d403c836b0e66 0x2dc47b89ef00fe)) (q (w 0xcba238c40d0662 0x103419884710bea 0x5540b1865100b6 0x1f940938be711a2) (w 0x103605b8733021a 0x49c19782110929 0x101410c805888e3 0x134271816d02e2)))) (q (q (q (w 0x1e5a02cc3dd0c6e 0x1644e080d30d8e 0x5541ca8471063a 0xf9c1b587d513de) (w 0x49c2068161018a 0x2dc399810d0fca 0x34c483879680b3 0x9ac1d783dd1382)) (q (w 0x58406280590652 0x49c1b587d5081a 0x58c5f3810d0fca 0x2dc39989ef02aa) (w 0x241c62e842a80b3 0x27bc0aa81630f2e 0x207a086c8d1016e 0x4343ea405980b2))) (q (q (w 0x270407280d3004a 0x4360b080c504d6 0x14ec10cc85d1875 0x9421585c318ba) (w 0x5540b186510046 0x2dc4f7805911a2 0x2d640ba436b818a 0x27bc0aa843b087e)) (q (w 0xe5602c80b70e66 0x2d64123838f0431 0x58c32881750efe 0x2dc39989ef02aa) (w 0x208210cc79711a2 0x122c5de83e78bd2 0x5bc3d685050686 0x13841ca842b0432)))))) (q (q (q (q (q (w 0x12fc1b58009015a 0x5540b186510f2e 0x3144118657104a 0xf7408683cf02c2) (w 0x245c3ea8733075e 0x16405b89ef0cb2 0x8660698008821b 0xdae05b8733181a)) (q (w 0xf741b58aef0219 0x27bc3998161075e 0x268c28c410d816e 0x17943f2839507b6) (w 0x119c5d1811909ce 0x7442f685ef1042 0x21c442a822b0c3e 0x12fc1b986cd0da2))) (q (q (w 0x19443cb817505ee 0x195c412815502c6 0x16c32c88230e66 0x91c47b807f11ea) (w 0x16408680730efe 0x46646880b713de 0x20843ea89170921 0xcbc5d1826b0516)) (q (w 0x1fc47a86591046 0xd0c24e81d111ee 0x209408c816d0f5a 0x1dfc123805b0cae) (w 0x27bc02c810d00e6 0x58c4688651016e 0x100c4dc436b82aa 0x27842c184e309ce)))) (q (q (q (w 0xdac3f281db103a 0x1eb41a1849d03a2 0x1dfc123811902da 0x1944086805b00e6) (w 0x2094468815502c6 0x27bc02c87330cae 0x1804214410d816e 0x2dc4f7805913c2)) (q (w 0x26d44628bf88233 0x5540b1865103b6 0x49c3f2810911a2 0x2dc39981150f5a) (w 0x74462e8bf886d7 0x20744f081190852 0x54409387e506d6 0x2094411810d0212))) (q (q (w 0x23440aa81630ca2 0x27bc32c87330cae 0x17a202cc059016e 0x164403410d815a) (w 0xe445034059816e 0x4662aa8536816f 0xd74136833b0629 0xd761d983a282ab)) (q (w 0xb7a1b5c3b10745 0xece11e83958646 0x10362bf83f90b0d 0x16ea21dc3850831) (w 0x1a9c1174471886a 0x125642e87d48923 0x2094251c3430f59 0x13be02d8a988977))))) (q (q (q (q (w 0x15fa2a6ca130f81 0x9242db45958b46 0x187e093832a8beb 0x10342bf85f30655) (w 0x19be50586528be7 0x49c19746818672 0x1afe03e815e8d4f 0x48449246c581a6)) (q (w 0x8dc0208b128d8f 0x48c19546cb8472 0xcac61086ca8da7 0x1c5610a86948e23) (w 0x1c5e2f384811199 0x1c6e066811f02c1 0x1dc391c07d0011 0x1cee05782de8e67))) (q (q (w 0x8dc11d81e90e45 0x3fc0af474184b2 0xca23a8c8510e93 0x139a41fc32f0422) (w 0x2ce41cf48498166 0x213628b853c9097 0xc9a44ac5170a6d 0x6f411b489d8562)) (q (w 0x5c458a489f8386 0x233e1c0853c918b 0x1f92468c34b16dd 0x7ac4d948d386ae) (w 0xa2c46948d5847a 0x20fc0c048ef85be 0xb3417e82f90f76 0x8cc38d48f391de)))) (q (q (q (w 0x169c2bf48f7865e 0x234a480c1eb11f3 0x23bc16688f311ee 0x23ce03e816091df) (w 0x23de0f389fd0655 0x23be477873302c1 0x23bc482c35b0f81 0x572477c3590faa)) (q (w 0x34c06680f90f72 0xd641ad88ef01aa 0x2276154889c81f3 0x23be0e181bd0469) (w 0x241e49c81a10479 0x241c484c8930fc9 0x2422483c0f906ae 0xd5c07c890700fa))) (q (q (w 0x3543a840f9920a 0x6040f389048ea3 0x24e417c82fd01f2 0x21207cc3570fca) (w 0x2422483c6c30346 0xd7c2b3493d86ae 0x253e07c8174927f 0x25da4abc3c70829)) (q (w 0x1194510496b821e 0x574073889292eb 0x261e469897f82be 0x261a4bbc11f12ed) (w 0x261e46989770e66 0xc1415482b10649 0x240f8830591de 0x3e407380e9029e))))))) (q (q (q (q (q (q (w 0x53e399898711a6 0x2636512802712b5 0x5d44c9c2570301 0xaa419188ef046a) (w 0x24e400481a105be 0x53c0b081230226 0x261c46980f90e66 0xb7c119832e829f)) (q (w 0xd643ba48ef8516 0x3840b0807111de 0x23be469814f023e 0x253a4c3c0e711e5) (w 0xb7a4a7c8ef010e 0x21940b049978342 0x245b989389337 0x261c4cd81530466))) (q (q (w 0x234c0f8894f0226 0x1f41ac87b8929f 0x1ee64bb897f043e 0x1ee4074872302bd) (w 0x234c0f8894f12ee 0x1dc45083048f73 0xd643e943058246 0x144838b72929f)) (q (w 0xc1447780871272 0x47c0b080830f72 0x3e40a780e111a6 0xc14059832e860b) (w 0x234c3dc814f023e 0x1ac004414f920a 0x26440c0430580ce 0x574021832a8f73)))) (q (q (q (w 0x21f419448ef8246 0xc9a43ec8ef02ba 0x7cc60b48ef868e 0x266e01188bc92ff) (w 0x6024d1c5ed15f5 0xd643ef49a7913e 0x1c4f888589353 0x26d60d2823a9363)) (q (w 0x8c11d49b787ae 0x7ac2ca49c5803a 0x15fc025857c9393 0x110e1be84429397) (w 0x273611d804303fd 0x70c0de817b113e 0x274e2a085b693a3 0x1362349c6930cc5))) (q (q (w 0x162c45349d9878e 0x64c0bb827c914f 0x28433386990d62 0x8ac18a8319001e) (w 0x1b3443888890452 0xc620bbc1db06da 0x21c4444822b0066 0x76c1b681770d9a)) (q (w 0x9f60ed857082ef 0x1a661dd83b110d5 0x8ea358c55d0a6d 0x27860cc8537038e) (w 0x242a4f3c6a90459 0x18b416e490b897e 0x27ae1ed842893d3 0x224628788910ed5))))) (q (q (q (q (w 0x15a24a3c44f128d 0x12fc3cb49ed8772 0x2f024f8c82313df 0xa5a4f9c0df0e76) (w 0xabe15785e10166 0xee42b285c70471 0x27e64f8880693ef 0x8da503c5190bd5)) (q (w 0x2ac14b4a098086 0x30da14bc2dd05ae 0x282411d4a0b80f6 0x2edc5d985da9413) (w 0x70411d4a0d889e 0x224c4504a0f838e 0xd744fb842a9423 0x11c2e4823886bb))) (q (q (w 0xfa442349f794f2 0x37c4af4a1386f2 0x256603b895892bf 0x58250ac2870651) (w 0x7c44e04a1f9126 0x258a517c3290656 0x2bd2518c4e909c2 0xfc5e444ab8956)) (q (w 0x27be4f788069477 0x2eda0a3c345028d 0x34c4624a558a0e 0x2b8e0f58c0a918b) (w 0x2d824cbc0eb132d 0x14243b64af1800a 0x282e0018a0a8edb 0x1c2a2a1c35b0a85)))) (q (q (q (w 0x4844d8470b86b2 0x12761ad849c9363 0x30ea57ac3571621 0xd5c3404afb86b2) (w 0x217e1ad885e8d03 0x2eea483c01f120d 0x1c4a24b098a0e 0x29962848a64928b)) (q (w 0x22ca374c50b0dd1 0x141c4a34b118106 0xd764ff835c928f 0x184e24086130bcd) (w 0x2d7a589c01d163d 0x8c0af4b198342 0x21ac28b8aba963f 0x2c9628785269577))) (q (q (w 0xb6257fc00315fd 0xe8425a4b338556 0x2d860878bc096af 0xb7a5bac0b10bd5) (w 0xe8a5cfc0df051e 0x2ebe5888ba59426 0x1b2a5d9c04b116d 0x194437a4bb7808e)) (q (w 0x14dc59c85688deb 0x57c56d87229773 0x15044c784a495b7 0x2f02328c651070a) (w 0x146a5a6c0df169a 0x3540ad4bbb8bc6 0x15f402581f89787 0x15bc2a841f98afe)))))) (q (q (q (q (q (w 0x2f2607280088aa3 0x2f4617681a10011 0x2f763bf84350fed 0x2f862bf840d0b59) (w 0x2f9e0d080e505a9 0x22da425c84b0a79 0x24ea5f6c00307be 0x2fe65e88aef169e)) (q (w 0x2f42606c0df02c1 0x29544034c17800a 0x309e4108c23901e 0xb62614c3c70ae9) (w 0x7ac11b4c2b829e 0x30ee1df802e986f 0xb6203ac0750129 0xa3438b4c3d81ba))) (q (q (w 0x31365bb82d89893 0x314e11a82cd064d 0x78262bc2810301 0x212419441e1840a) (w 0x7cc38848498252 0x317e1f08acc98b3 0x318662b83490655 0xcba631c25f0471)) (q (w 0x45c1924c6198c2 0x319e01282dc98cb 0xa345a9802305b1 0x66c62b82d898d3) (w 0xec45134c6b8046 0x14ea513c4b3096e 0xb72636c519073a 0x27f2637c01f003a)))) (q (q (q (w 0x31c6193832f0082 0xa2c19280a905b1 0x2f8410b857e98e7 0x31de1e084e698eb) (w 0xb5a63cc0e305b1 0x67462b4c7b8346 0x212a63ec2d905ba 0x1d7c3644c7f833a)) (q (w 0x135c4d1863a8ebf 0x220c382875d1347 0x4a43654c8190fe 0x12fc06388869907) (w 0x3a4616488785e2 0x321e13b82c6990b 0x6024d3c89d134d 0xca2644c2fb05fe))) (q (q (w 0x2b045414c8b868e 0x32364b885e89583 0xac4647c1bd0301 0xb5a648c2df05b2) (w 0xf1c40742838506 0xd5c32f4c938fee 0x8ac35484168cbf 0x16462c886528d53)) (q (w 0x1daa4cac4611329 0xd44314c9586ae 0x1b02431c22d0452 0x270425946c186ae) (w 0x161c5dd832e992f 0x2b36566812b03ee 0x292a5ddc07d0479 0x187446185270bda))))) (q (q (q (q (w 0x292e42a88e10e26 0x23e264cc289165d 0x25843cb48f983de 0xcbc2bd8a5c92c3) (w 0x2e660948b9908ce 0x326e62486271505 0x56a64ec4871199 0x32860ae8c9f803a)) (q (w 0x31d2651c24906e1 0xb7263ac57f0b7e 0x9d41654ca598d6 0x4364e0810c84eb) (w 0x209a203c4070b59 0x106420b8385078e 0x2bce1758af2994f 0x1c2a654c28d0bd1))) (q (q (w 0x2f424fac2e913ea 0x1c46314cab92be 0x28e60bf8a3898c7 0x8ea339c67309b1) (w 0x1644414cad832e 0x56a658c6cd195f 0x32ce089887d90fa 0x70c5e84cb582c6)) (q (w 0x32e65c7874a996f 0x17ea65dc29116f5 0x161a152c2a51972 0x173414b4cbd87c2) (w 0x33060d28abe997f 0x8a4115800f0325 0x330e2ac8c128327 0x64250ac1171429)))) (q (q (q (w 0x283c5dc40138026 0xb9433541918a6e 0x22942b842e585de 0x22960f88c7085df) (w 0x30b416b80211381 0x71c0e58a0f1412 0x23640d1853d1772 0x3316089832a98e3)) (q (w 0x18e244dc26b1135 0xca2663c5b70c32 0x2ce41bf4cc9822e 0x333608789249997) (w 0x64e33186970325 0xd1e1a583470301 0x30b2667c1eb1911 0x1bc4b74cd181aa))) (q (q (w 0x3356038815c99a7 0x8e266bc0710475 0x336e4ef8cd983ea 0x8e266ec9fb0ae1) (w 0x33860fa8cdf80f6 0x212a671c3db09bd 0xf845664ce587ae 0x339e0d0823a959b)) (q (w 0x31bc6734ce98102 0x33ae0888a4899cf 0x22550c3db1541 0xc32676caef16e6) (w 0x287a44fc89f113a 0x6643584cef8466 0x1662678c5170d63 0x9640c045998d1a)))))))) (q (q (q (q (q (q (q (w 0x2c4267ac25d19e7 0x8f46088003004e 0x11c612a847099ef 0x18e467cccaf0eb9) (w 0x17ac240846899f7 0x244c37f89a299fb 0x33fe1ab87629347 0x198a23ac4750bfd)) (q (w 0xd5c65745ff8d2e 0x340602c86528d2f 0x33fa681ccb106e5 0xd5c5004cff866e) (w 0x341602c86c09403 0x1b02683ccb106dd 0x131c2144d0984ee 0x92457a44c7908e))) (q (q (w 0x14ac1d385529a17 0x76c337452b8a4e 0x11d42ed466f86ae 0x1d2c28884758bae) (w 0x3436331866b0d22 0x8a22c7c58f04f9 0x31454a4d0f83a6 0x332a689c1091a23)) (q (w 0xb62303c5170c0e 0x145c4254ccb8e2e 0x277c02383ae9a2b 0x85c2c14d178b0e) (w 0x76c18a4d19841e 0x347602c8af49a37 0xc6418a80a10535 0x27144e040a186ae)))) (q (q (q (w 0x68c61682d71412 0x347e28785da8537 0xb6a55ac1cb1569 0xa1459742db8306) (w 0x181a691c5171a43 0x11dc2fe46078b4a 0x167223bc61d0c42 0xf0421345fd9646)) (q (w 0x42451b831a9647 0x8a402d818302ae 0x19d40ed835710a6 0x28142ba41578d56) (w 0xb5a18dc50f0ece 0x280a155c2ab0562 0x65414b4a03878e 0x349617587a4946f))) (q (q (w 0x26b2693cc4b0655 0x91c4f149ad889e 0x2d1e0f88b469a53 0xcba695c11b18c1) (w 0x32a23b7c3290ede 0x26443b74d2d888e 0x34c6040823a9a5f 0x160a4dac0811369)) (q (w 0xd0c3d445a98b52 0x34d61c289ce9a67 0x7cc1958c41065d 0x16a60f785a89883) (w 0x14ea69bc0810479 0x1b341854d398aba 0x95c11c430b9106 0x1e3a69ec1e71a77))))) (q (q (q (q (w 0x16525f1c9bb17c6 0x65411d459583de 0x9243b14d3f84b6 0x24360c5890c9a83) (w 0x12726a1c19f1671 0x1dd26a2c24700be 0x91c6a3c78705d6 0x20ea6a4c37106de)) (q (w 0x10ea6a5c7b30686 0x1b024f3c18b13ce 0x67414b4d4d84d6 0x60c17082dc852f) (w 0x354611683731a9f 0x354e1b787571a95 0x322a6aac1ef0afd 0x4026abc18118ae))) (q (q (w 0xa1461e4101817e 0xeac3564d5985f2 0x356e1248af28d5b 0x22626aec0c51511) (w 0x69c0044d5f818a 0x162c3fe4d618a32 0xd140c04d638ff6 0x349669287b49acb)) (q (w 0x20063e882eb1001 0x30a26b3c2eb1079 0x113c2ed4d6983b6 0x111c2724d6b84ee) (w 0x35b6107818089cb 0x20ca6b7c18b1649 0x2ee26b8c7ef03b6 0x76c4184d738352)))) (q (q (q (w 0x3c43f54d758fd6 0x35de1f0800881e3 0x35e65f582131651 0x35ee4018d630c79) (w 0x50c0a4848d0181 0x123600e8a4c8287 0xb7425b80271441 0x35fe0378bee9afb)) (q (w 0x10aa6c0c37d099d 0x5f414b4d8393da 0x36161cb84b4852f 0x133a6c3c1f70b0d) (w 0x362625984b70762 0x6aa3a9c3970ea5 0x2c3c5a54d8b804e 0x226c6c37d07aa))) (q (q (w 0x44448d4d8f83ee 0x364663780089237 0x364e0ad815f0222 0x26fa5e4cb031792) (w 0x69c17649bf80ce 0x39458a4d958012 0xc14074815e9b2f 0x366603c8842860b)) (q (w 0x30ea6cdc1211781 0x8742034c3b839a 0x30ae0748c2a880f 0x333250ac3451429) (w 0xd5c18b4d9d82da 0xc661ab8318862f 0x214a18ac3570629 0x142c21d485386ae)))))) (q (q (q (q (q (w 0x142e28489568877 0x216a4abc16f19d5 0xa04560485b8156 0x2e661488b989583) (w 0x2cca086c0050219 0x8446484b338562 0x19ce1ab86729923 0x3232675c35706d9)) (q (w 0xd6c6944c8d8522 0x24361b0890c9a53 0x2a5a6adc3611ab5 0xd844fa4a9786ae) (w 0x329e2838ca693eb 0x2a3a579c35915e5 0xd5c5864a8f86ae 0x1bae28486ea961b))) (q (q (w 0x27da0bbc35b02ed 0xd5c64349f780f6 0x1d5e1ad8756990f 0x346a284c50913b1) (w 0x141c50649d986ae 0x279e1b089e68a0f 0x18d2506cb311b19 0xdec2214d1b808a)) (q (w 0x11fc1be85b48887 0x2842235c85908d6 0x3a40a88127131a 0x2c4c010895a82a3) (w 0x256e4e988148b6b 0x3642109c2130301 0x56c0af8041169a 0x324c374498d81d2)))) (q (q (q (w 0x346a374c7f7101e 0x92c3c14d8d800e 0x3652125c1db1aea 0x255c0044d91969a) (w 0x368628785069b3f 0x368e3f184eb0f4d 0x208441289630ebd 0xe144084da59046)) (q (w 0x36a621a843a9b4f 0x9ea6d5c1a31771 0x1ec5f640018002 0x68403b8a1084f7) (w 0x53c14582dd17a2 0x28da6d6c0e91856 0x1aac4294a3782fa 0x2cd659a837e9b5f))) (q (q (w 0x2046408895b102d 0x14224adc9cd046d 0xa2c63c49cd8216 0x36ce0f381809b63) (w 0x31e26dac1951411 0x1a466c4c79851e 0x217e17b885e80d3 0x1d5614687551499)) (q (w 0x290a6dbc16f1781 0x259a6dcc28b01c6 0x8e42c18429042e 0x10a60fa83df00f6) (w 0x2a024b3c171124d 0x2cc5af4a8180e2 0x1cc5e34dbb85be 0xcac1a58d569b7b))))) (q (q (q (q (w 0x370603881749b7f 0x355e6df81ed1aad 0xca26dfc34d1965 0x1a841b84dc396ee) (w 0x37161ed84208d43 0x32f265cccb908ed 0xa2c1974cbd83ea 0x13dc2704dc783e6)) (q (w 0x372603b88a089ef 0x2f0a5bdc28f16f5 0xd6c1854dcb82da 0xdec23e8b568617) (w 0x12c5c54b5788da 0x347e2278d1e9717 0x28826e6cdc70011 0x17042c14b5796ae))) (q (q (w 0x7d41ef8ce117e6 0x2fce12e8db48b83 0x31d60fa8c7519b5 0x338612e8195046d) (w 0x18d26dac2f905b1 0x187c6e1804b000e 0x2f7e5ef8dc29b9f 0x2ac26e8c0431141)) (q (w 0xed40824ab18166 0x122c46641058762 0xec61478b030bd2 0x22da1dac4370849) (w 0x2dd2212c0490082 0x295c27e4b75815e 0xb6e17082da9ba7 0x37466e78dd10c3d)))) (q (q (q (w 0x296a6eac26b13b1 0xc6252dc3db16fa 0xf6c1d748d791ae 0x2afe0d38abe875f) (w 0x26ca5becc4918d1 0x36ca624c1a10102 0x375e11d823d0386 0x28d26ecc33106d9)) (q (w 0x28d60028c5b08da 0x2a4a2dac0050b69 0x7c41974c5b824a 0x3776022842a9bb7) (w 0x18d26efc0c10295 0x2d2a31ac0070256 0x13c26f0c37d07f2 0x1e45c944f181c6))) (q (q (w 0xa34091892a9bc7 0x2ad414b492b9422 0x28466cd8008852f 0x286a31ac3dd0c69) (w 0x59c3b84de58686 0x2c560738b149bcf 0x1dca6f4c0d71501 0x28aa6f5c16502d2)) (q (w 0x379c3c54a2b81c2 0x37b606989d49bcf 0x2cda6f7c4671169 0x11c43ed4b37824a) (w 0x30426f8c7d10eea 0x277c0ae4df383e2 0x37de03f81609beb 0x379a1ffc3ff0af9))))))) (q (q (q (q (q (q (w 0x5943d34de79bd6 0xfdc1f14deb8f22 0x8400e84b487c7 0x228425a83a11bf3) (w 0xd5c5b54dfb81d2 0x37f60b7877e96d7 0x30926ffca9116d5 0x2202700c2e1131a)) (q (w 0x19ca440c50900b2 0xf1c02c810b067a 0x381602f86a89c07 0x1641ab8d4d1901) (w 0x380a703c10b1a9b 0xdec27e4e0383b6 0x2bdc2694e0986f2 0xf1c0ed89d90aea))) (q (q (w 0x1644b686fd1112 0x2bde6fc808493b3 0x255c6228c1d0011 0xd5c5f18dfe9c17) (w 0x1ccc4504dff80b2 0x383609a816d1bfe 0x35c36288eb02b5 0x2b6a475ca2b0a02)) (q (w 0x38344758dff01d2 0x23aa56dca2b0a02 0x2b6a475c50102da 0x35c5f14adb8cb2) (w 0x1b340848b6b02b6 0xf1c0ed89d90ce6 0xc1440e80590672 0x3474123877f02de)))) (q (q (q (w 0x14042748adb0f82 0x203c32c87f71456 0x1e5c0b4877e8ce7 0x1c44ab8c5482d3) (w 0x28ac28088eb02d2 0x44457b49d982c6 0x2b6e06b815b02be 0x2257bc16302d2)) (q (w 0x203a706c1631942 0x255c70681091a9a 0xce433989d915ee 0x19ce515850109d2) (w 0x15f41d085e3132d 0x13f420183f7167a 0x3a425984b508fe 0x23ae4758dff1c12))) (q (q (w 0x2b8256dc16d15b5 0x2cf42be83a10bc6 0x11fc27e840307ee 0x382407484b3096a) (w 0x23ac56d8dfe95c3 0x382a475cae10a02 0x140432c88eb02de 0x2bda339c6731456)) (q (w 0x19cc0b189d91c16 0x19ce4128a2b0a02 0x124602c818b0921 0x2cf428b84031ba5) (w 0x276619c8d7a91d7 0x1e0a56dc3391a99 0x270c40e4ae184aa 0x244c19c863d1387))))) (q (q (q (q (w 0x353602c83570ece 0xe861d081351839 0x19cc60ec4e91a99 0x35ee19e8e069a9b) (w 0x35326e9c0670011 0x299440e4d4d91d6 0x17b42f284471bff 0x14644ec83390c76)) (q (w 0x35343b3891309d2 0x19ce02c83570ce6 0x58c0b68c4716d5 0x1641ab86530daa) (w 0x574021800893b3 0x1f542c189d91942 0x4246fd84d30782 0x1bfc553844709ae))) (q (q (w 0x100c02c83570ece 0x28ac553847f09fa 0x3824280867309d2 0x2ac38c44d79a9a) (w 0x37ec1d084b48ce7 0xc0461e43a181d2 0x209426b880e8e33 0x35c56b8ada89af)) (q (w 0x133c28084e902da 0x203c26b8e09090a 0x276432c8c1c93b3 0x2dac17480a095af) (w 0x239436a8253049e 0xd5c3b3865315ea 0x160c0e880590672 0x2b6e26587970b9a)))) (q (q (q (w 0x1c44ab88c718a9 0x2bd65b08304918f 0x9247008a9119d5 0x58c0b488c70f82) (w 0xce432c881f15b6 0x140402c84cb06ae 0x100c1fb89d915ae 0x135e26b848509fa)) (q (w 0x29ba4ecc58b1405 0x135c4124a03878e 0x12cc074849889af 0x13a46ff44999456) (w 0x2b5e3fb880f1523 0x27343d64adb888e 0x1d9c37f881d139b 0x203c3fb805906ae))) (q (q (w 0x315608587ac983b 0x2a4260ec4e91839 0x13ec27c8b35088e 0x307440783570fee) (w 0xd5c56b44f989ae 0x13e428c8499088e 0x97c11d4499861e 0x2a463228b3c89f3)) (q (w 0xa8c04d82eb15f9 0x80c0998bcb06de 0x1d8c34186ff0daa 0x1d9c32986c1151e) (w 0x208c3d6810b066e 0x1641ab85cd09d2 0x207c42b8cb88137 0xdbc1b983330cae)))))) (q (q (q (q (q (w 0x4ce411863306ae 0x3a43cb816d1b25 0x4cc170891705ee 0x194c44186d50e9e) (w 0xd5c2e68a2b1522 0x16426b88230932 0x2cac27f409b8136 0x4ce59e85170806)) (q (w 0x2e3204dc09b101d 0x2a4426b42a386f2 0xd5c56887ac8d07 0x2a9c2238a9180b2) (w 0x135c09982a309d2 0x102c4aa4ad18932 0x924486818b1152 0x231c18287c10faa))) (q (q (w 0xd5c3b487131456 0x215c238877f00b2 0x220c3988657103e 0x1fdc41186831036) (w 0x126426b835715a2 0x203c02c809b02c6 0xc16124836c8137 0x26e26b86550135)) (q (w 0x1fda205c65709ad 0x1d9c37f881d139a 0x126602c835709d2 0x111c43b87370d81) (w 0x2a4440d810b066e 0xd5c41187ad103e 0x13a424c813300b2 0x26c26b840b0972)))) (q (q (q (w 0x22643ea4499901e 0x17a406280e904d6 0x223422385ed144e 0x1fdc1ab84e914ca) (w 0x1e5c17b8059103a 0x279440d46839046 0x1e5c17b86830d32 0x208c40f8b2110e6)) (q (w 0x102c04d84b906ae 0x16426b849909f6 0x2f8c1b9409b901e 0x135c32a809a8817) (w 0x126602c87628137 0x2aa226bc7bb14c9 0x200a341ca83051a 0x28b43aa46c19a66))) (q (q (w 0xd6c6514737949a 0x21de174879490e7 0x21ca441c92b0011 0x62c3ba48c791c6) (w 0x1dc02647758f02 0x1f92471c0090f03 0x238e471800903e2 0x26ec0218d5f02c1)) (q (w 0x1f5443a800904d6 0x220c32c832b0652 0x28ac34e88e30fca 0x196426748e380b2) (w 0x5b44718e09090a 0x4d40a083e30136 0x36ca09fc501027e 0x271459f48e38512))))) (q (q (q (q (w 0x28b65a38bbe939b 0x22548c09b0fc9 0x25dc6508aa99246 0x238c1944ad18226) (w 0x69460248e38656 0x4fc5688a9095af 0x2a241974afd8a02 0x1f5443a89bb15f2)) (q (w 0x220c06280d70692 0x5740ad887d1942 0x196402c811312ee 0x4fc280809b0fca) (w 0x225c4ae413f95fa 0x69c0758a4c9107 0x2bf608b80089513 0x2cd64368b7f008e))) (q (q (w 0x238c03e825d1959 0x44c5688141145a 0x2b4604d85010fca 0x135e3f084d70fd1) (w 0x135c341887515b5 0x13a436e844715a2 0x4fc28c8a570136 0x3a4562413f8cb2)) (q (w 0x15321d0c3a1051a 0x17ac4708c2504d6 0x37fc2238769154e 0x16428c881b0faa) (w 0x15362558ac489af 0x203a341c11312f9 0x1a74554413f827e 0x2bf4516497d8226)))) (q (q (q (w 0x4fc32d4a2d968e 0x2b1634184ce9553 0x1a744be81411459 0x262450d469d9456) (w 0x209440e881f1406 0x157415d818092fb 0x21e409b81e70c5a 0x28b41948327073a)) (q (w 0x2209bc5dd0bc6 0x7c436c855d18da 0xd141a4832f0302 0x11942f181370276) (w 0x177634e87e4826f 0x1e0234ec39d10f1 0x2418e86d98226 0x17a4148869d145a))) (q (q (w 0x2d94312862b080a 0x4de3f281370bba 0x200c3fd8d630ae1 0x1e060cc8d388bbb) (w 0x26261ce81a50a79 0x28b41a486b10301 0x1f9409b8c1b1312 0x140455483e30136)) (q (w 0xcac08d8896826f 0x17c3bf4ad1864e 0xdcc36688710456 0x50c4ab81631432) (w 0x177c31882e10606 0x7f408d8929007a 0x12cc5c0818110b6 0xc0e0e888750f82))))))))) (q (q (q (q (q (q (q (q (w 0x7b444b8cc90011 0x2a7c59a8ad10606 0x1f94258852d0fee 0x26c09f8501026e) (w 0x1c7c3ab43039552 0x207440f8c251406 0x46c0a18163104a 0x30622efc50d0012)) (q (w 0x1f043fb85df022e 0x10142658b81166a 0x1f941818b0716ca 0x4fc2808aa9026e) (w 0x270c41241178136 0x45c2f18ae88607 0x45e04d85010fca 0x13a43fb850d12f9))) (q (q (w 0x45e09f81170662 0x2cd22efc8c71435 0x2f7470248c79512 0x207440f877f078e) (w 0xcac50c81d100b2 0x44c43e897d82de 0x1f94501c7f70f82 0x231e3f288c710ea)) (q (w 0x207440f8af70bbd 0xcbc44b8957104a 0xcc43e0815d15f2 0x157429c45df8692) (w 0xc1ce81811866 0x4ec1a481410bbe 0x13a43f28c1b118e 0x2cd443a8a028bbf)))) (q (q (q (w 0x44c4be8142918f 0x2a2443a87c10fee 0x306c20288c7000a 0x18ec41241438996) (w 0x60c11686a31226 0x28642ae85ed0a72 0x12ac4ab81810bca 0x56c441805b095a)) (q (w 0x21d43e08c1b02ba 0xa342a68a5c8957 0x15740cf8538895b 0x12b4255839d0302) (w 0xcc409d83490282 0x1f9460d85df0286 0x4dc08b8a5709fa 0x140404d84e91552))) (q (q (w 0x2f6208bc80f027e 0x44c4c341378226 0x4fe0f886d88277 0x4fc0a089770011) (w 0x10141f1813b145a 0x1f9428c8a5709fa 0x4fe28081170136 0x1fdc09f887509ad)) (q (w 0xe8408b8e0909d2 0x26c2808aa90fca 0x203c08b85191c12 0x8fc1988710822f) (w 0xbac579813f86de 0xfdc49b414380b2 0x121455343a18806 0xbac52543e388fe))))) (q (q (q (q (w 0x246fc8136880b 0x2b14255caa708ca 0xfdc2c181f707c6 0x14041f184fd0806) (w 0x45c4758e091522 0x11fc2458ca8895b 0x1f1c0b487628917 0x56c073800912ae)) (q (w 0xcac5d183310282 0x216a26bc0590226 0x5740b080090282 0x1f6a09bc113026e) (w 0x92429cc8290316 0x4dc02d822f0456 0x1f0426b81d103ee 0x21d402c86530d56))) (q (q (w 0x7dc25544d78996 0xe8432c858309ae 0x100c25685011522 0x23ac1f184fd07ee) (w 0x363a255ce09022e 0x16a46448c691b62 0x100c1fb85831522 0x382425683e309fa)) (q (w 0x45e255811711d6 0x2d12255c0590ed1 0x289c2f586bd018a 0x13a453284470ca6) (w 0x16457944ad80b2 0x140632b811689af 0x1642a6cd5b103d 0x50c0e88c288b53)))) (q (q (q (w 0x179436a89fb0a1a 0x299422386530ed6 0x1f04320881d00b2 0x56a0a1c4e90b52) (w 0x14240848b3b1aba 0x299422387670dfe 0x58c40e805909d2 0x208c40782eb0286)) (q (w 0x140454887f7022e 0x45a0a1c9390faa 0x62c20245018266 0x1d5c40d88570da2) (w 0x1f5440f882305d6 0x4fe09f8372880b 0x35c462890902b5 0x5940b387970efe))) (q (q (w 0x26c20281630f5a 0x13fc1d087c10cae 0x45c28082a307c6 0x208a04dca910286) (w 0x20720a1c0590a9a 0x14644dd880f095a 0x50e0a187c087c7 0x4d409c809304d1)) (q (w 0x2734471823d041e 0xeec2af83bf1bf2 0x28b40d2869d0792 0x195c1a68b210286) (w 0x26c54887d5022e 0x1fdc34183e28127 0x26c08b84fb0126 0x29943ec41359522)))))) (q (q (q (q (q (w 0x111c3fb81350fa6 0x190427485190bca 0x1b0a09ac093022e 0x4dc19481530bc6) (w 0x2d2456781131966 0xd3427d8093026a 0x45c322809b1522 0x26c548834d196a)) (q (w 0x4ec5164093822e 0x26c1a6809310ea 0x298a049ca91022e 0x37040b0409b80b2) (w 0x195408b413582b6 0x11c43640938126 0x2a24004413796fe 0x2a0c654851908ca))) (q (q (w 0xa3432486411252 0x4e604981171522 0xb6400f8749099d 0x3a452687550e6e) (w 0xd2c5bc4143851a 0x13fc1d0814282a7 0x45c24582a30266 0x4ce0498a910272)) (q (w 0x4cc1a6811316fd 0x195408b80931522 0x16424f4093822e 0x4ce02c84d8822f) (w 0x134a09cc05909a9 0x164252414380b2 0xa8e02c84a6841f 0x136a1a5c0590941)))) (q (q (q (w 0x16420b43a180b2 0xf8e02c84188777 0x106a202c0590829 0x1644a8441580b2) (w 0x106602c8a60882f 0x2a6a20dc0591131 0x164474448b80b2 0x128602c888c893f)) (q (w 0x21fa252c0590ecd 0x1643b544a780b2 0x134e02c890a895b 0x2c3226ac059152d) (w 0x16422844d980b2 0x136e02c868088a3 0x224227dc059114d 0x1645b844ff80b2))) (q (q (w 0x142602c8cfe8a03 0x1d7a2a6c0590d51 0x164640455f80b2 0x192602c8c948bbf) (w 0x2a8a329c0590cdd 0x164685466f80b2 0x1a7602c89a28d03 0x164218dc0590635)) (q (w 0x164486459180b2 0x1aa602c89e68d47 0x356a368c059151d 0x1646a046d980b2) (w 0x1cde02c8d088e23 0x36923a4c05913c9 0x164442475f80b2 0xc2e02c830a8ec7))))) (q (q (q (q (w 0x1f0202cc0591151 0x1bdc10747678472 0x1dae0138c668ed3 0x21d63ac86050301) (w 0x202a43fc23b0f81 0x50a405c3c7194e 0x742da48858782 0x8fc14d87c08b6b)) (q (w 0xdc4439836f05c2 0x22460758bda911b 0x319244cc4e91435 0x47463048a78516) (w 0x22a60e18a36823b 0x28820d9c1b30451 0x166a3b0c0050ec2 0x15422cdc1db16da))) (q (q (w 0x6cc0c945518372 0x1b543558d508367 0xb8c199836c918f 0x74c0ec866702f2) (w 0x8b411581850312 0x23a61ac86d50d56 0x2fc2475c0771815 0x32c41b6490b8246)) (q (w 0x24de0038bb6921b 0x15a24a8c1d10649 0xd6c388497d82fa 0xab407d80c08e23) (w 0xf40a581490912 0x46c003832b0652 0xab60ed84d48293 0x290a4d1c34310e5)))) (q (q (q (w 0x31a40a8472f8e5e 0x27360d088bc82a3 0x2dda44cc3311131 0x279616e82d90342) (w 0x8d2453c349114d 0x1bbc10749e79896 0x23dc4ff81808ddf 0xbfc16c49ff83e2)) (q (w 0x292e0d1853c9407 0x111252bc1a5143d 0x54416e4a618122 0x17ca0a8c0e7023e) (w 0x26a531c57f0b46 0x113c1d04a89889e 0x2a465718180951f 0x7fc001807b1765))) (q (q (w 0xc5d941fb83f6 0x1faa54bc1fd15f2 0x3a44034a9b864e 0x153602f854c953f) (w 0x1972551ccf50f81 0x48c6ab4aa98066 0x1fb44a387e2958b 0x2b4622782a28fc7)) (q (w 0x1eb256dc2e11a05 0x1cc2571c7e50e9a 0x129a574c5bb195e 0x13ac6bd4af38dee) (w 0x2fc1a782ba95ef 0xd3e275869c817f 0xa8a57ec1eb1a75 0x9246814b078dee))))))) (q (q (q (q (q (q (w 0x202e40583ba961b 0x12b2290c5210949 0xf6c2734b2191be 0x262e4c584ac966b) (w 0x98a59dc3491ac9 0x12b2131c17d02fe 0x162c67d4b3d93f6 0x86c10b8c58968b)) (q (w 0x2486490815c968f 0xa525b8c3310e21 0x2743324b8d8166 0x2ece0d28d368ccb) (w 0xe824c5c3c71315 0x1f443ec844f078e 0x33e431e47d18fa6 0x8bc12580f0976f))) (q (q (w 0x8c4e040f1845a 0x1b42116c8bd17ca 0x127a085c10b066e 0x1da4253424b8bde) (w 0x2eda3b4c385093f 0x112408b4bb78672 0x11260d08892822f 0x213a5dfcb730e45)) (q (w 0x2cf42ba4bcb87ae 0x143c358881a967b 0x4340a388210302 0x17b42748a310a1a) (w 0x7445a28a1b0ae2 0xcbc4ae83310422 0x2a405580070652 0x27ec40f8655015a)))) (q (q (q (w 0x20742528913095a 0x196430a8a711386 0x270e0668796828f 0x20846438bd985d2) (w 0xce45a285ed021a 0x1af440f8007018a 0x207415e89391a02 0x2f6e32c861514e2)) (q (w 0xba43bf81730f2d 0x286c1b782551462 0x51c198816306e2 0x20745ed87e50652) (w 0x195405680a90156 0x196440f861514e2 0x12944898d010daa 0x8aa0a3c2bd1272))) (q (q (w 0x92438886ab09de 0x74443787c11a02 0xca41978be50662 0x196440f80a90156) (w 0x13be66a87c082e7 0x58c12a82490efe 0x2a45ec836f1196 0x29c419c8659103e)) (q (w 0xd5c68086d50c2a 0x1f520b9c1730fca 0x5ce0b9886f81be 0x51e0b9814710dd) (w 0xb8417b8961122d 0x33540b441739046 0x5cc1b78163019a 0xcc4003895d028e))))) (q (q (q (q (w 0x1b5405580a90652 0x2bbc49c486f9a02 0x5cc5854961800e 0xca419881471a02) (w 0x2c2e4b080ab0152 0x18e41f9c3f30b31 0x20842f7855f04de 0x62c120881b1292)) (q (w 0x15ac5f285af0f82 0x2b4319886f0cb6 0x106c25289131046 0x31435e82c90362) (w 0x5cc1b680df0faa 0x340436a8331028e 0x258405580a90652 0x1eb40b289c2828f))) (q (q (w 0xca4585814711ce 0x5ce05580a90fca 0x21be48581f71681 0x235a473c5ef0bad) (w 0x135246bcae3066e 0x11e42fd44d584ee 0x1d7419c8bb70c72 0x7d42c345fb995e)) (q (w 0xf6c68b496187be 0x4a44b888589387 0xf6c4234b0b800e 0x8e40dd88bc908f) (w 0xd346624b4183e6 0x2f6e06389f497b3 0xb62369c1f70da5 0x21fa5f8c2f90502)))) (q (q (q (w 0x139a602c23f0492 0x8da4dcc4e31372 0x302e1408ce119e6 0x1fec3fc8d1f0fe5) (w 0x203a3f9c7f50ffe 0x1fd641088070a0e 0x2b42390c2490e41 0x7bc2c147f9870a)) (q (w 0x1ffe0728b768ff7 0x2b4625586f3184d 0x1f143e18da10f7d 0x2b423dfc7c90f7a) (w 0x1ad43fa47c386b6 0x1e44a947f59042 0x3a43e187be92a7 0x31416987ff12a6))) (q (q (w 0x129a3dfc26b051a 0xc0c2fa47c386b6 0x143c4154ad1903e 0x201c41085d70bb2) (w 0x20741ad84ab0e7e 0x195429f8ad08bb3 0x12e42ec85ed0c62 0xd6c2ecccaf0e62)) (q (w 0x3a432c82cf04d6 0x254c3e087bf051a 0x5d23dfc2d30ffe 0x252027c051009e) (w 0x30ec0ae81751a4e 0x34aa028c1230006 0x13420e805103da 0x2b140c081ed009e)))))) (q (q (q (q (q (w 0x1efc29e8537156e 0xb4c140807902ba 0x14743ff812301aa 0x17643e0404d851a) (w 0x147442587f5120a 0x1340748003018a 0xb3c16987ff0cb2 0x8f2026c26b051a)) (q (w 0xb4c02681f100ee 0x5a4388404d8ffe 0x2922027c6d30662 0x1f04027871102c6) (w 0x207c36983310246 0x1964169804d0cee 0x207a026c7ff01aa 0x373c027c3310e22))) (q (q (w 0x346c0ae81630006 0xa3402686590516 0x1463ff812301d2 0x14420ec23d0f81) (w 0x1346e7831d1a36 0xa2c14680e90246 0x1363ff800305a6 0x207a028cd4b06e1)) (q (w 0x276c2f9431d97ba 0xd0c3b945d983ee 0x1efe0f9857e8ee7 0x1eb23ffc2851b69) (w 0x207441287f71c06 0x20ae4b187e5101e 0x21d22a8c3ab0aa1 0x2b455888cd1406)))) (q (q (q (w 0x2a0c52e8cfd0902 0x6f43dc48cd851a 0x2b46063820e8f73 0x20c46d80a902bd) (w 0x2f165e2850697bb 0x2bbc13d81f5109d 0x254a13dc08301d2 0x2bbc09181f111fe)) (q (w 0xd5c3f289051272 0x30960018424983b 0x34dc07c832317cd 0x44c00481750342) (w 0x57c4698935023e 0x20c49c8c1d1276 0x213c2124be7920a 0x24411d4c1d808e))) (q (q (w 0x309e42781a31716 0x201c51887250fc5 0xd5c55c86550c62 0x207c42b86f48e4b) (w 0x1c944fc88071036 0xdac1bd84690302 0xb4460a86e10702 0x318c12b80910306)) (q (w 0xf7448f823d06ba 0x146445b83c10096 0x255c60e88db184e 0x3a406a8aef04f6) (w 0x34fc06280e501be 0x24453c435d8106 0x684484436b926e 0x1cec00446f586ae))))) (q (q (q (q (w 0x7ec1ed812c8e4b 0x1c94002823d072a 0xe64041893b0dea 0xe5649d86f50e4a) (w 0x26f448780af0011 0x2445148c15072a 0x57c1b5816f04ae 0x95e1ae893b0106)) (q (w 0x24ec12b86f50475 0x24140418be706ba 0x256a12bc7f71272 0x10aa1aec181032a) (w 0x2b0a1cac42d07ea 0xb720d5c1ab1b16 0x39452643f5809a 0x1c9628b88cc8deb))) (q (q (w 0xe5c23280e3096d 0x259420f85ca8e77 0x1a544fe82590b46 0x290c28c893f0302) (w 0x30f406e861305fa 0x27f220fc28d1ab2 0x6f40c086950106 0xb7c16c875517e2)) (q (w 0x7c454b4695851a 0x10945278a8703da 0x107c34a80cf0012 0x107e3cb86570cb2) (w 0x10965c58a79065d 0x1a5614681ed15b1 0x60434a890912b9 0xb7c5f88517033a)))) (q (q (q (w 0x107c06a890f1996 0xa3432b830f0f2e 0x674511441f8cb2 0xb7c16c87551952) (w 0x2a614680a90162 0x1c9234ac1470ea9 0x8445cc86950e76 0x2a45278b7f1106)) (q (w 0x243a054c009104a 0x227a34ac28d01be 0x332c16c851903e6 0x240548695028e) (w 0x2a641280ef051a 0xcc421f81691a0d 0xbdc0548137084a 0x196432b828d1046))) (q (q (w 0x25ba054c41f01de 0x293429d801d0b86 0x2932077c1a70736 0x37620a3c027004a) (w 0x15ec657886d0d9a 0x6ac3e0842d18ba 0xb840cd81a1003e 0x107e0a3851918d2)) (q (w 0x1bd2212c30b0efd 0x2a45be80ef083e 0x95c32b86590fee 0x13743218b7e8153) (w 0x146452e85e71936 0x31a4001828d07d2 0x1bf409c880e81df 0x58c6a984470d9a)))))))) (q (q (q (q (q (q (q (w 0x258c31389d51952 0x6040a983490cb6 0x21b4197889d0212 0x66c63482e10af6) (w 0x27741e081a10f82 0x51c14682df003e 0x179c0538c9a8273 0x10b4077856b0272)) (q (w 0xb7c00f81a7072a 0x51c634828d01ca 0x4e600f848c81df 0x2a412b80ef0fed) (w 0x3be08f88828153 0x341a20fc85b0011 0x4dc170848d8662 0xc840218a9916a6))) (q (q (w 0x1a561468ad9026e 0x22dc28c84af14b9 0x2b040c046f5885a 0x10b437a819d0a66) (w 0x2a1c10880430096 0x4dc34a8123149e 0x293c10887b88d2b 0x179c3218c9a8deb)) (q (w 0x229452046fd851a 0x10b437e85330302 0xac437a80490082 0x1a5416f82d9037a) (w 0x1bd2158c28d026e 0xb641588009023e 0x24451828d05be 0x1fdc1588aed0562)))) (q (q (q (w 0x2dfa054c2570152 0xa3416c82df0dea 0x1a560bf88d08563 0x5821fac3f505ad) (w 0x49c37ac07d01ca 0x66c17f83f48dfb 0x1d5642d81608e4b 0x4323dcc2491ae9)) (q (w 0x146dc410d800e 0x21b60878db68fc7 0x23aa278c00509e1 0xd8445f489f83d2) (w 0x107e09b841e9147 0x24aa452c4031bc1 0xd5c3a648bf8006 0x23361ad8ba08e9b))) (q (q (w 0x95a468cb470f7d 0x29ec50646518ca2 0x24ae0028a4491d7 0x307249fc357176d) (w 0x20c5d7495b8082 0x1a861ad86a0941b 0x27fa518c1231ba1 0xd6c6a449ff8246)) (q (w 0x21be003886e9483 0x166a522c35b1aa5 0xd6c4634207840e 0x231e0f982388b37) (w 0x2632248c3610921 0xc4ad415182a2 0x29e60958d8c92b7 0x27fa071c0e30ec1))))) (q (q (q (q (w 0x7cc531476180ee 0x86e10d85aa93ff 0x23ca531c019039d 0x4544bd48f381a6) (w 0x2a5e48f87c092f7 0xdcc3ab8ac3847e 0x71c0408d8295b3 0x21e61cd8879136a)) (q (w 0x20121c4c5230711 0x201640583e31b4e 0x104a3c2c05f0f09 0x1eb2209c77f1082) (w 0x20943f2880f15ee 0x2bb65908da89017 0x1fba5a3c5ad159d 0x12825bec79105ee))) (q (q (w 0xd345164b9985e2 0x304c0e38c1e869b 0x119414885ea945b 0x2abe0dd8aae8bd7) (w 0x1fdc40e83031315 0x215c5e74ba1901e 0x20e25d7c81f1046 0x2daa5dbc7db05d6)) (q (w 0xd0c3f84bcf85d6 0x365a3dbc7b70f4e 0x124c2734be782de 0x84c2c3449389c6) (w 0x9ac48742138afa 0x1734286851b0bb6 0x22f408f870897e3 0x1eb40b3877e8e13)))) (q (q (q (w 0x307e3e38498983b 0xc5401c820303c5 0x3a416c4203862e 0x37744e34c2785c2) (w 0x106a4e3c38d086e 0x2ac14c4c3b818a 0x29565798a548533 0xa3c232873b140d)) (q (w 0x1504373843a940f 0x1f644f188328dcf 0x30f61e383ba93c7 0x312e1c2850f1559) (w 0x40e08382b30205 0x1b42159c3370f51 0x21cc5db47a983b6 0x10d45724c5986de))) (q (q (w 0x20c468f882895cb 0x31864068837102a 0x25d2632c2490b71 0x343c3314975800a) (w 0x319e17182e717ee 0x31b60ec80610921 0x2dd213ac0c904e9 0x2ad45dc4c818a2e)) (q (w 0x1a646198b38992b 0x325a64dc5170726 0x300e22b84811806 0x164436682bf1195) (w 0xce40ed8caf0ca6 0x1e5c0b287ac992f 0x1fa428787e69947 0x32b60418cf6994f)))))) (q (q (q (q (q (w 0x2fa265ac1db1145 0x335463186c5019a 0x1bb420a4be99502 0x331644b8be49973) (w 0xb943b184970591 0x223c29385150e1a 0xb9668086bd095a 0x125e604869906fd)) (q (w 0x1a6608a8c9f1509 0x37da604c16312f1 0x2044e64c9f81ca 0x33260938c9e939b) (w 0xf32665c4090151 0xf361f6820d0dca 0xb40e482810619 0xb601482df05ba))) (q (q (w 0x207c40e86b5187d 0x20bc1a187ae8393 0x1ebe31683f48dcb 0x20e406284bf0a0d) (w 0x1e741358837102a 0x3644228ae918fa 0x27b450c817b0396 0x1ebc29f842f0b86)) (q (w 0x1f0440389bd034e 0x2afc286851d139a 0x2a412b839b1752 0x315a283ccc90812) (w 0x743978ae70b2a 0xde405b83910102 0x18b42b185670b86 0x72c20480a90a36)))) (q (q (q (w 0x159205bc5071992 0x21c8c5610e4a 0x1e22000c29f013a 0x15863be8787135a) (w 0x2a3c40c84170f55 0xee42e183908ac7 0x2dc637876b0856 0x184431840b78a0e)) (q (w 0x2aac1db89690502 0x102405487250caa 0x196c637876b0856 0xe541f489cd016e) (w 0x31bc3b5842d1992 0x315a1c8c5070006 0x146c555839111f2 0x273420480a90a0e))) (q (q (w 0x10b4664839507d2 0xe460018c6f0ed6 0x5ec0cd8a631949 0x273405b82650722) (w 0x10b4664839507d2 0x9960018c6f0ed6 0x6416b81cf18ad 0x17242ca8ca518d6)) (q (w 0x10ac21683e904ca 0xc637876b072a 0x2a4283851b1992 0x2aca00cc0b70812) (w 0x27346eb88b30502 0x2de00180810342 0x2dc3e08c090849 0x66664801905c2))))) (q (q (q (q (w 0xcac1e08109151d 0x1f1c68140b78b0e 0x99642f8796839f 0x27e440f881b1046) (w 0x6421f8c090723 0x22e458443b98f82 0x2084204825715e6 0x1bc4fc880f100e)) (q (w 0x332c1dc8cc90032 0xb21dcc019118a 0xee40d3839b01ca 0x2f42016c01900de) (w 0x146048d0305c2 0x68411d823f0006 0x95c00c806f005a 0x319440f402d8812))) (q (q (w 0x32bc6aa87310b12 0xe54216842f07d2 0x146c63586590356 0xc63483f50ed6) (w 0x1c9400c806f1992 0x102412b87c1005a 0x2de0f780b68357 0x20dc40688150662)) (q (w 0x9ac3ab8d0718c2 0x1b543e187050a36 0x95c25289a51a02 0x19643e0828d0812) (w 0x6041708c091992 0xb439281ab05f6 0x60c07282de8773 0x143c335871d0a56)))) (q (q (q (w 0x341c6308831053a 0x269412284ad111e 0x92441b8829094a 0x203440a80b71a06) (w 0x1c141988249106e 0x146c3e18d071a06 0x8041dc86590152 0x6ac17082fb0302)) (q (w 0x1f0439286151992 0xb4604840904ae 0x69c3d78ba8816f 0x2b6a05bc02d016e) (w 0x8ec1fa823f1812 0x1bc01680b70342 0x6620482570032 0xc00c88d50301))) (q (q (w 0x15f2016c0810342 0xb205bca3b080e 0x8ec0018005196e 0x305a016c0810342) (w 0xb6001802d05f6 0x20920d5c3d10841 0xee63f2881f0d02 0xb43e083d18caa)) (q (w 0x1bdc1a5402d8032 0x141e0028b18880f 0x35fa295c01d1355 0x19641db456581d6) (w 0x1fc2b288910732 0xb66048659005a 0x193a080c2f90201 0x8761a8814d043a))))))) (q (q (q (q (q (q (w 0xac217cc0031891 0x297467e80b1015a 0x27bc56f4351851a 0xc03d8df28733) (w 0x31e43178b94876f 0x8fc12487668acb 0x18b60be8a328acf 0x2fac32380490655)) (q (w 0x4dc3db462f9286 0x171429b471d8662 0x6941eb823b0e5f 0x138432086dc8f0f) (w 0x2dd42338a590bca 0x6be01181ae8bcb 0x19061eb81a50321 0x1b760d38c9505b9))) (q (q (w 0x72e29b81cb1771 0x7361df81cd0ad1 0x1f40d083b302c1 0x15a64688be0877f) (w 0x2ffa3d7c0731085 0x1f1e517876103e2 0xdfa312c62514cd 0x132c428480d872a)) (q (w 0x130c22b8aa6906f 0xf7c004484386f6 0x11940708a74908b 0x1d4c03f80790012) (w 0x255c432815e8ea7 0x203242fc07102de 0xefc578480d872e 0x68c525884b004a)))) (q (q (q (w 0x2df432c87ea9123 0x1b543ae83751bca 0x37ac614872712da 0x7c43f487a71b46) (w 0x1c7411f884f03a2 0x3540048a0900ee 0x95c1ab84d101ca 0x68c28e8b9f0a1a)) (q (w 0x2934405471d8c66 0x18cc268851d0e3a 0x1c544d3471d8346 0x22f40f9807d046e) (w 0x145c33b87ed05da 0x24e41ab81a30e3a 0x48c155876e8e2b 0x29340728aef083e))) (q (q (w 0x114238ec7bb051a 0x1dbc0e882b91a5a 0xa3409b8123149e 0x22228c257078e) (w 0x1c740d3845101de 0x1f2427585170f8a 0x143438a87a30f76 0x3be49c835b0c66)) (q (w 0x1f241468c2b06a1 0x3212228c35b0f76 0xaa46b64715829e 0x2ad411d890f0e3b) (w 0x1dac5e58021004a 0x68c52587151096 0x134449c80ef08a2 0x2242077c2570812))))) (q (q (q (q (w 0x114612b84090e2a 0x242c004811f1a5d 0x1dae5778c4c8e4f 0x3bc2e684511209) (w 0xb7452f8b868f8b 0x1f260a780e91b62 0x1d0c4b287051109 0x9ac3b585db0da6)) (q (w 0xb7416c8c7d034e 0x69c16687268ed7 0x1fec64447278f76 0x18f41e087cb0b12) (w 0x1d3c3ae81430cda 0x176c3a187650e0a 0x1e3439382df04d6 0x14343b582e101f2))) (q (q (w 0x14743d184eb0f9a 0x1eec3e487bd089e 0x134431985cd0f8a 0x2f12393c0ef06b6) (w 0x1e34485826b009a 0x1c9c06280d515de 0x13443dd87c90f7a 0x1f1428e850d06b6)) (q (w 0x8da393c0ef0b9a 0x19b411f87ef199e 0x1d9436a874f06ea 0x1e442278bf10e8a) (w 0xd5c3db88071bd6 0x19dc57780f905c2 0x3e631985cd0a3a 0x2bbc07c8bbf1179)))) (q (q (q (w 0x68c38a867705da 0x17343e2851d0e4e 0x1142077c93901de 0x1c8c45e40f98a3a) (w 0x2bba176cdc70cee 0x3e452680e50f8e 0x1f940d1811305da 0xd5c0778939120a)) (q (w 0xb7c557871c81df 0x27e43fa445197a2 0x9ac169804d05da 0x372c499832f018a) (w 0x36b408981f1149e 0x8cc45381808cdb 0x2dcc4fc8a0305f6 0x2084374828b12be))) (q (q (w 0x16c004881d100e 0x58428d897f00fa 0x36b412b84090562 0x372c26880ef0cda) (w 0x19b457788d30226 0x134626880ef11a6 0x206a336ccef065d 0x3be49c84d101de)) (q (w 0x279a224c44905bd 0x48c5ef832f05a6 0x2bbc072807703e2 0xca2077c0ef0c66) (w 0x13465bb832f1922 0x3bc2688b770891 0x1f40d083b289a3 0x1f40b080ef09a2)))))) (q (q (q (q (q (w 0x3bc49a80ef09a2 0xa1467e40ef9272 0x3be07788d28767 0x2412228c23108a1) (w 0x16c1f140ef81de 0x32044ed812c89a3 0x221c41146e98a2e 0x1fda38ac7d50f2e)) (q (w 0x17ea38ec81d1102 0x2e3c2e785fb8e96 0x162c0aa857109b6 0x340433a864913f6) (w 0x1c8e1ab8339168a 0x17ee1ab8b8f0bf5 0x1c8c2e786ad0b6d 0x1cd40aa857109b6))) (q (q (w 0x340433a864913f6 0xd5c19c8b4508f2 0x173e2c5893f07de 0xfbc2e783ab1601) (w 0x232c33785b705ce 0x340436a86490e6a 0xd5c19c8b4508f2 0x15a21d5c58b127e)) (q (w 0x6945dd43ef83e6 0xbdc25f86508ad3 0x19264e18dc48b9f 0x248a328c3f11175) (w 0x1f44cd466f8222 0x1c8e17882c88d5b 0x2b42393c2f716d5 0xaa44874743897e)))) (q (q (q (w 0x10b402588b28e8b 0x22dc0258a128ecb 0x68c5b943a38746 0x28fc52f85868ed7) (w 0x1e8e1c78c2e8f1b 0x6ee0e381bb0a75 0x142a3ddc0910c59 0x297c11b450b9642)) (q (w 0x212a3dec3ef03e6 0x33c51c47c58106 0x33d23e4c1ff0012 0x1f2e63d829b050a) (w 0x17a62f486271445 0xcaa313ca1910a5 0xf040e884e31132 0x1f362c58a6f0ae2))) (q (q (w 0x1b6c139844d0bb5 0x17f4394872b0cba 0x82c0db85b10b3a 0x16441d380370022) (w 0x34043558b25045e 0x12944d284ad111e 0x9ce2878b3d07da 0x271a19ec33d0abd)) (q (w 0x2eb43f143ed86f6 0x11366fc8009010a 0x222cec84d1041 0x1b6e4ab8b1512d6) (w 0x22bc1bf838d14fd 0x197c11083148e53 0x324c2a6422184ee 0x1dfc40f87f71082))))) (q (q (w 0x15363e0831d103a 0x206c40f85410e29 0x1f5238ac823092a 0x2124249472b942e) (w 0x1b0c0b047ed824e 0x16ae2d585ca8feb 0xc523fdc3811645 0x174c3384841933a)) (q (w 0x34322e9c4470a1a 0x49449148498e7e 0x221635e8d00909b 0x2d5419548878596) (w 0x8999802 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35363220289262872636243974),(9,10847144907794660253719),(12,963884132261617799),(13,109962371203209),(22,136903090692231),(38,1121499123834839191),(39,131954079293472),(40,792357796324418876072712863776),(44,4464621029225822404656),(52,1058442681200550027),(58,62871780364736984255660168),(73,1094496220117393614),(77,414381199000584218),(80,6368958884011645846577117779017768),(83,1139545412208287850),(84,133603213631566),(91,76171182131347187381174413),(92,139102919409821),(95,76473560930495114746503321),(104,118211795427475),(108,100616656593031),(109,968386083359498375),(113,8486470661088258408595),(119,8389353535),(120,6125881982250684735367682497757198),(124,8929278100994103042111),(128,55315034689386229911437448),(129,7969808679346279465096),(130,7416487435122425118868),(133,50031738830877),(134,134156727279763),(139,6936809416135599331503817682403334),(140,1121528813870399654),(142,8080516178031825715357),(153,1558296054712582170),(154,788215707032813718),(155,1094478076094898315),(156,1094477526070321287),(157,968376735967191175),(159,96720965439677298788204576),(161,1558296054712647754),(163,1094484123408851079),(164,8117544776917985763467),(167,14429921343),(168,7932942225992777425031),(169,9335147005211651268781),(170,11585118260682304167978),(171,1072111388281020389706378379311),(180,10201727009),(185,10134642746),(187,2312459644814519774913872125100079),(188,222104838832168),(195,31131758528153741401669642),(198,129204025663563),(200,74962256293718159898493070),(201,50180425800181033961131493015947657256),(213,71032730763038616022532234),(215,127008760848519),(217,50180425800181940729301195231133532202),(221,127006882013353),(226,64987400553562886739443847),(228,109417084915129658790273098),(229,9150666051479267647654),(230,136355549880457),(231,8855220860884745650208),(239,13355924648406880313355),(240,18438258805648117498970122),(241,32038452888361113923944458),(252,8707921672960638042284),(253,70730646913613845308473515),(257,6368939076971017257972522568499240),(259,7383589410300383433029353218596896),(263,1540279456911376406),(265,1058470170803470504),(268,84122774159498),(269,1135037413930401981),(270,76473561092620302077370516),(272,6369444173129812637842476311650351),(278,71031291772857638706069642),(293,37783396492986989851140125),(299,639039),(305,131953543487662),(306,45943645766385134997987360),(307,3023159),(313,20605366681673887102344423472401563686),(314,93694961032858202682998803),(317,1058459724167897239),(318,13355929156955920621615),(321,828762948898177171),(331,8929264587446643253417),(332,1089973376620322967),(333,1040432681274704047),(337,1540278906820018198),(338,36272091640024608841080881),(341,103916131229862),(342,481917599077490714),(343,134704335896755),(344,1094477526070411414),(345,927827290380279867),(365,824256598410469415),(370,164715609238867092015760521618361269190694),(374,8670811988390866895002),(375,109414243783225349371682914),(380,8634008573885799587975),(385,138554573144173),(386,11806425148020893351983),(387,136351858475181),(388,136351858475160),(389,30789479956497),(394,1414163272303001642),(395,1414163272303001626),(396,1414163272302936090),(397,4243233078743140909098),(398,131955220938833),(414,37783396492987538264776733),(419,139100906021032),(421,1540279456911474710),(422,9335146978822566682758),(423,1032515441575152628214060523546),(424,8966135553199758074039),(430,70729023460508926341406892),(431,128107534688406),(437,7637740264971633303691),(443,222656742391880),(449,76171182131347190535766170),(452,98531328466168114862940166),(456,74962256289207961656877088),(458,113813212414094),(460,529884280459922631048837726233),(464,1558295504352788506),(465,4746653365566915461945483857084550),(469,309521281765379585857793982512),(471,1058466322848104590),(472,76171477315278417524351123),(473,73450582451812417874075794),(474,1085484072322023622),(475,8486434621845811880075),(476,1135039059975331872),(477,1504246261309063182),(478,118207567044679),(479,842273747377504391),(481,27506161805062804009533446),(484,127007620407462),(486,269898132273184108093777444874),(488,1121528261093220384),(491,127008760782983),(497,1504246261309030414),(499,134154512908402),(501,1630361895557636173),(502,1085485721589457035),(503,9298240006267967332527),(505,33853944816850376856010792),(506,1121499123901980838),(511,1058470171273437386),(512,120410952958099),(514,1504246261309063238),(515,1932092624492707862),(517,96723215973969593140379680),(518,129207784546474),(520,9664077871),(521,747768377314694165829284913190),(522,1504245711217672206),(523,562984041503260701),(524,4612231017210124419128),(525,279253966913945622),(526,93469629595694),(527,8965964399369407094918),(528,8670987639222433071242),(530,79168595681312),(532,9298240006266692165771),(536,13577366650333038239821),(539,132505379938511),(540,579421832554398342737652990090),(541,12322888959833724805134),(545,117112015798416),(548,6899906540167461298326),(550,534855083633995103040919691402),(552,55314887182995331025617034),(556,113809252540550),(558,986404330562715795),(565,599233709255209296722970951818),(568,1657386792259280913),(570,921139219441970303187357696050),(571,931043344219167655751412285492),(576,133605831123122),(581,4464503913093844582425),(582,103908010033184),(584,463901001343385614),(585,8929210537655118545042),(586,126456051392551),(587,1094503917571219660),(588,34088887386144),(590,2213825487468602064910),(591,396364600662540310),(592,544999332492329016),(593,10470006845),(594,3407934),(595,3506238),(596,977399330801049742),(597,3440702),(598,3473470),(605,16912711741),(611,8855432564711244300430),(614,136354006221005),(616,1504280895992488006),(617,4464634531228745654297),(618,517946396431958042),(619,66524144861216),(620,940939013525403965817992208413),(621,68723436568618),(623,120960977551507),(626,990912328102002771),(631,87971266175022),(632,8486488680436113793171),(633,8634058129426230091926),(635,1139531116342124698),(636,1085463728604979342),(637,4612194984016132833342),(639,4243233078742872473638),(640,522480785270915134),(641,1094495120471548054),(643,8929061901823173116039),(644,32438814507037),(645,3948013103325702045758),(656,522480784197009458),(661,114363102060679),(668,8855473083357954695207),(673,11806479189566281744401),(676,36573880323514957748928556),(678,594281949061138241086078566442),(680,36271648864106050285371436),(687,4612231017210392854588),(688,7505115550092362133623752429551632),(689,470992670922397623931455498364110084767770),(690,1121529912307933331),(691,93468018745393),(692,127005338452103),(695,198465338834984),(704,8670987641972487217325),(706,599232499111764944048062873743),(711,109411956121223638827786285),(712,279249568330498086),(714,1085496717980688557),(715,37783101318056363772248104),(716,33853944816841031007174696),(717,130872972157180921396854798),(718,1058472919313989746),(719,1139543212648317098),(724,1080930434713772064),(725,623994626214584615929455706284),(730,1089990971020664967),(736,1085496716705521803),(743,36574175471421785496559638),(745,97863179329587),(748,9298240006267967332491),(750,896344759624742151614636867626),(751,601692660903768064224295092250),(754,1117026313419055251),(756,8966063477461362213016),(757,1094498968694907027),(761,76171182131347188388020378),(762,1657386792527921199),(765,309521281802300122541280624689),(766,37480832969660159670714408),(767,162181455118376),(768,1085496716839960746),(771,76473598089726430331855014),(775,136355885244595),(777,9298276039463032750258),(783,120409141239978),(786,9187573052624927924434),(787,91282754466637057448337422),(790,131953543487632),(791,76473524266718036718076043),(794,8929210537655454359691),(795,963870386017198219),(799,12483739711),(800,9150666051479267565703),(804,8670987648569691291822),(805,8523382168580042965139),(808,37480722275687667310362664),(809,481918149437308975),(814,213856219643910),(815,11437499272096421175334),(816,216055242899462),(817,213308745809960),(818,34456525915544702910005271),(819,222652312666118),(820,4206335084793312657414),(821,224853617901608),(822,56523849896095908864639110),(823,96218006134923),(824,124258908258418),(825,102266997989527),(826,3547451),(827,129204361674891),(831,3547417),(832,563012079788089376),(833,118210050629785),(834,986402131471908998),(837,216057524879400),(838,218256548134952),(839,220455571390504),(840,3187043),(841,179773641162792),(842,9335142475223409205418),(843,3383355),(844,120407261945991),(845,32038674276311596202786826),(846,1032515441575152628765896966170),(848,2213825487468602114080),(849,463901001410535438),(850,1040450275608436886),(851,120409074057386),(852,255041945181199821217651351566),(853,3547439),(854,1058448728514551943),(856,1121523315976298665),(857,3383607),(858,128658296430691),(859,2548015),(860,986402128183541899),(862,3547447),(863,96218006077575),(864,1135020366264647741),(865,8486470663288824971407),(866,96218006102151),(867,120407261913235),(868,14020088512500852293692),(869,792729753094414482),(872,32989308600346),(873,129205234262155),(874,3547457),(875,3252585),(876,544997681010171936),(877,118208238690449),(878,74962256293718160435232903),(879,224306009833544),(880,64685206127272410331078795),(882,1135033560404377661),(883,299615645461887276137289482254),(884,73450914551754739026198683),(885,3357663246472329019406),(886,3514703),(887,1860035030454681622),(889,3449175),(890,100617059254407),(891,3514711),(894,986391135013691527),(895,3416411),(898,3514715),(899,1824024375511933004),(900,71031734548770148404281482),(901,11806425144171730042905),(903,3023207),(904,62126433886240),(905,3449191),(906,614090803521047506707745849391),(907,9298276039463032791218),(908,1121514516997619865),(909,102814606057614),(910,8634004018602950770714),(911,2974017),(912,13577366650333239574575),(913,93696215411453014768295958),(914,1121499123834757255),(915,11806479223651947511833),(916,968390482010407057),(917,100065759387671),(919,1085494518957351078),(921,11745247375),(922,3481969),(923,517946946456313882),(925,8966158069548157690003),(926,824250001340702771),(927,3449203),(928,1085463729074913426),(929,12618117929805699014681),(930,8523229028602338467990),(932,4464621029226359275576),(934,1441184320109936669),(936,7933045809333962743950),(937,8966158070648206426319),(938,846779544618819726),(939,1441214006924009504),(940,9003105606939157643476),(941,7896026202252887867535),(943,76171477310773165004668988),(944,102816418226315),(945,544992735422562360),(946,70730204160225930347110542),(947,96768432914478),(948,3800425643785434152982),(949,8523238035801190350995),(950,34760417753075723381891134),(951,9298001285247925452954),(953,702640715096104976),(954,8486322008206566809616),(960,1121523314097250473),(962,8855085735304879267855),(963,1085494518957334663),(966,73148682988755893844525223),(977,1085494517682487497),(980,481918149437284378),(983,1040449725315334289),(984,1135035759427665981),(987,138550948626493),(988,8855491099951259574315),(989,1080978821682176161),(990,623994928667413954321202938031),(991,1062978719843836079),(993,3506223),(994,69823804974932690222571654),(995,6899870498174692057222),(996,5030616993865876554747850454548614),(997,8966203114338980913327),(998,7708211984171665776226566818062434),(1000,7018293144695921571928420030791706),(1009,8486470650642897944723),(1014,8929210537655118823611),(1017,7505090787060779112545627602010162),(1018,8486470663288825004182),(1020,103367400792108542871592982),(1021,936862531476611143),(1023,1094475326912929942),(1024,1117005969499996217),(1026,827014676889565655717609332750),(1029,1135040711391395996),(1030,8523364152535823220878),(1032,911198831170329092483483123760),(1045,76170960693846115024601135),(1051,136903627784345),(1055,102816283992218),(1056,6368825186185023938097789209231366),(1057,9187573049875075080398),(1058,1058459725509836934),(1059,1058466322848489614),(1060,69953138594112420575669741950050074664),(1061,8523413693231168536710),(1062,120408268603531),(1063,1040432130981970062),(1064,118761685926041),(1065,11142315338119512449038),(1066,3449209),(1067,136354877808745),(1068,8634062630277010899082),(1069,103366643605651),(1070,126447528566823),(1071,968370137689366662),(1072,118207634620554),(1073,50179614501320403205255507223513284614),(1074,118207634555014),(1075,1117012018828288152),(1076,7516692539),(1077,1094503917638443206),(1078,100615851237521),(1079,8929282580404407320715),(1080,3383599),(1081,1441214007192444960),(1082,616567590146571189319584022696),(1083,981868287690743863),(1084,9150666051477992497287),(1085,118761685827719),(1086,103366643679386),(1087,96768164479022),(1088,3948017612972643303450),(1089,73450877460084016599351430),(1090,2547774),(1091,279253416822489110),(1092,3383611),(1093,76171182131347190535807180),(1094,96722588789153246166351904),(1095,3481959),(1096,73148535500378296238399663),(1097,12550627462),(1098,1094503917638443174),(1099,1094477525801844870),(1100,1139513521471815834),(1101,101167351930931),(1102,102816753819818),(1103,132502896615563),(1104,118209782169742),(1105,11142297321521979711530),(1106,1090001416650145997),(1108,8929061901823307538601),(1109,1360113478899384334),(1110,1080949679992578107),(1112,954876934080757899),(1113,70730204160225930346872970),(1114,120960977617043),(1115,8486466158039661658246),(1118,1058448728514674830),(1119,1094492919501873291),(1120,2072696),(1121,1396182408629731366),(1122,10268844167),(1123,1058448728581857422),(1124,8633913992245169840270),(1125,1441220604195176496),(1126,1360149213027319846),(1127,127008760971335),(1129,1523775),(1130,6862977020473640075402),(1131,3772914442311994909552078225645594),(1132,1044962122311065775),(1133,113811198836890),(1134,1441184870067208224),(1135,3481935),(1136,3449143),(1137,8965964399368870363290),(1138,3416379),(1139,13651153631026661310514),(1140,130868396936808676827742222),(1141,8929282601847367581901),(1142,10537361542),(1143,1139513522210095274),(1144,3481903),(1145,96217603448967),(1146,80273946493006),(1147,842269349196808334),(1148,1139539913509134509),(1149,13892706350),(1150,9597206574),(1151,6899906535768877908119),(1152,1139539913509036205),(1153,14698111110),(1154,1425471),(1155,4361238061868040971532107659731082),(1156,10402971706),(1157,129205167079563),(1158,34088887451696),(1159,1040432131183337622),(1160,1139531116342493384),(1161,3416445),(1162,16643465271),(1163,16644489273),(1164,1121496924475826326),(1165,113810192179339),(1166,113812004143243),(1167,113811266068650),(1168,842261101047562374),(1169,96218006110347),(1170,87971266240659),(1171,102815075868819),(1172,103366643826827),(1173,1035928531287408787),(1174,120409073827982),(1175,842269349062525062),(1176,842267148361449518),(1177,96217603424395),(1178,102816082477195),(1179,96768768565387),(1180,1491007),(1181,113811198787734),(1182,10402971711),(1183,68726725247035),(1184,1139547611231699122),(1185,1094504467595583658),(1186,8929066404873044705419),(1187,34760011924705551143452694),(1188,1094503917571162290),(1189,1896072624640409638),(1190,1085494517078286505),(1191,119858981978175),(1192,846779546229489707),(1193,932347938948300939),(1194,13208413754460270542886),(1195,10537279627),(1196,102816149790859),(1197,7896138809287613046923),(1198,8633918497494601515146),(1199,102816686727315),(1200,1058470171138973835),(1201,138553096110173),(1202,129206173802669),(1203,102814606057617),(1204,131955691233424),(1205,118208238690451),(1207,1040445877024571527),(1208,1053958323832209555),(1209,120410080493651),(1210,8966153565948462940307),(1211,118210050654355),(1212,113811735707783),(1213,120407060586646),(1214,1117024664621220021),(1215,71032730812578761746538634),(1216,64987400504012844940984455),(1217,9298154412583192723617),(1218,1040455773166624934),(1219,118209245298823),(1220,1040455773166362759),(1221,3984978655114472964138),(1222,118209849516192),(1223,1544801199621603384),(1224,102816753819802),(1225,810745251451175057),(1226,1094495120403939478),(1227,968374537145409671),(1228,101716906614956),(1230,17833685210871661313736710),(1231,1918659564040838266886),(1232,32340684347767820887670790),(1233,11806479219253095694365),(1235,842274846889312426),(1236,138550679928895),(1239,8338874179505261527154),(1240,1053962723153674387),(1241,8633913992245169733770),(1242,1040445325188653191),(1243,1040455770549117063),(1244,9298145413631751454874),(1245,136349642858551),(1246,127007553347719),(1247,120407261847691),(1248,98416425255046),(1250,96768768532615),(1252,1085496717980590253),(1253,129758144512139),(1255,13208332681418425950255),(1256,1053944579802652841),(1257,13577348635934797389872),(1258,113810192121991),(1259,69823804979453883109982342),(1260,896306371543924372040243961903),(1261,129207784136843),(1262,1058466322848465038),(1263,129207784038539),(1264,1040455770481959054),(1265,792356587177355422850800287776),(1266,6899911046515867697290),(1268,1121524412602171542),(1269,1058466322915647630),(1270,1117024664621293736),(1271,117657945710681),(1272,136349643120727),(1273,100616455323795),(1274,34154183771167204275593238),(1275,1085481321395085451),(1276,136353804386393),(1277,3481963),(1278,103915594293390),(1279,76170997623352613364146330),(1280,11585073225236054728730),(1282,3416427),(1283,8966171580347039801491),(1284,96768768655499),(1285,7933036814229268979851),(1286,579425459663930110099156189318),(1287,128104850071694),(1288,986388934446628998),(1290,102816485187731),(1291,83568722632727),(1292,131951059410991),(1293,14020088508102268911676),(1294,113810661916807),(1295,102814404690054),(1296,8486470663288824971398),(1298,118211594215559),(1299,995413729243398294),(1300,114363102478511),(1301,133605160050835),(1302,1040455770481967273),(1303,6936818041062713122950),(1304,73148092607368896418242694),(1306,8929206034605582499975),(1307,8929061902373466005673),(1308,136351858401432),(1310,121510196502728),(1311,113813011087535),(1312,96723215973965194959642656),(1313,8486326530506415587462),(1314,96723363809133159824875552),(1315,1135043461982617789),(1316,87971266175115),(1317,1040455772025577647),(1318,1094477526070509718),(1319,1094477526070542490),(1320,1103503417425625244),(1321,977398780709625990),(1322,4243161012903638188054),(1323,8523238031402606968974),(1324,1094498968963555482),(1325,8670956116774760267930),(1328,8855378519866314465441),(1330,3948017612972844769342),(1331,1099011915513651410),(1332,11806479191216153165853),(1333,120409141239986),(1334,7505387856700126030729720984199195),(1335,13356005721448725102666),(1336,1015928),(1337,86321528971406),(1338,1040449725517127830),(1339,9335146991469098057834),(1340,8929210537654111821963),(1341,1139539913509396685),(1342,1139539913509298381),(1343,114363102445713),(1344,96217536315537),(1345,1099011914909311159),(1346,120407261945998),(1347,8966176068551893532811),(1348,4243165518152533000218),(1349,693638465322098827),(1350,1085494518957400233),(1351,12765664862997775466522),(1352,8892389088408227872910),(1353,113809789468811),(1354,10335993889),(1355,113811266027566),(1356,10335928353),(1357,8855283929978474725434),(1358,10067492897),(1359,12282159190),(1360,1058466322915647623),(1361,132503232192558),(1362,109411742892167),(1364,1751915099662180358),(1366,13208413754460270772294),(1367,100617193595030),(1368,116010826260627),(1371,1121523315976364201),(1372,1121529913046130869),(1373,73450914556265487358607560),(1374,8560329705974331457736),(1375,1040455772629557383),(1376,8966135536155247419546),(1377,113810862383150),(1378,1139513522344231051),(1379,1080992019110232231),(1380,1121529911972389045),(1381,74961333870937287085834423),(1382,1058472370967634059),(1383,8707921672962785788108),(1385,851278747542053002),(1386,1040450275608510671),(1387,1040428282691068039),(1388,96721703286890912952025120),(1390,62266099870727869073277062),(1392,1053921485226065969),(1393,11806753962470872121376),(1394,1657386792527716369),(1395,8634058125577939419334),(1396,508963937866727472),(1397,109412145545351),(1398,34155954825249060804501518),(1399,12282159242),(1400,1089998115900416135),(1401,2809918),(1402,968374535937302673),(1403,1094443435035156509),(1404,1053937981860438159),(1405,2029358041783033077782),(1406,1058442131310518414),(1407,981886983818403975),(1409,133603012305043),(1410,1040449725516931207),(1411,1932092074401251350),(1413,8634062628076712738963),(1414,508940846511808544),(1415,9298240006267967611082),(1416,8634058125027579388042),(1417,118211594018951),(1418,118208238592135),(1419,120960977551547),(1421,10738581527),(1422,13208337187768711700559),(1423,91819959500935),(1426,13208386729564038815782),(1427,76171477315286115515269330),(1428,1094504467595583690),(1429,1139544311555875029),(1430,972895730301067417),(1431,1139544311555596466),(1432,1085496717980950733),(1433,103916131229846),(1434,1058466323049865370),(1435,129207382007947),(1436,127008761258150),(1437,103916399558813),(1438,481939041164967978),(1439,1040450275608019079),(1440,1058448728514699406),(1441,8929066404872709161106),(1442,4612208498113751007292),(1443,623994324019996184319509495980),(1444,1058449279075721355),(1445,8929215044004330766538),(1446,101167351988371),(1447,101167351947411),(1448,71032730812578762820239498),(1449,1094477526137757862),(1451,599232500292500697545736077446),(1452,121510733349021),(1453,10738679823),(1454,8560329705972183711912),(1455,8929061901822569136274),(1456,100616052646035),(1457,1085496717980852429),(1458,136903762043084),(1459,71032730754029767500349595),(1460,1121523315976511686),(1461,1441220604195176480),(1462,1441220604195110944),(1463,8929070911221921120426),(1464,103911432511520),(1465,842273746773524627),(1466,133605830647955),(1467,842273747645841542),(1468,8966176069101918019757),(1469,1094498968963309715),(1470,1116994972370288697),(1471,1094478076094898330),(1472,1121529911972421813),(1473,113809990828177),(1474,1044962122311327951),(1476,1121523865060548665),(1477,114363102224523),(1478,1089987120515678387),(1479,224857711607857),(1480,127006881923177),(1481,1058460275534053515),(1483,1121529913046376658),(1484,4464634531777159290905),(1485,1058460275534569670),(1486,113812742340747),(1487,133602945056915),(1488,76171182126839191988322346),(1489,1094477525197996179),(1490,4746653365566915461945481910894726),(1491,1044962121035858055),(1493,1089990971155439762),(1495,13873068568094002561140),(1496,9150666051479267909830),(1497,1040445325121503367),(1498,1121523315976560841),(1499,1117024661197946937),(1500,9150666051479267508390),(1502,309521584070535899066608844832),(1504,100616052621459),(1505,100616052621465),(1507,100616052613262),(1508,8965946382770330902666),(1510,74962367014719950362837190),(1511,11806479223651947700256),(1512,828762948495360138),(1513,116008611299462),(1514,116009685147786),(1515,68613440138143526198296711),(1516,139100771664029),(1517,34155364385307570097881113),(1518,113811198836883),(1519,6936818045462168944774),(1520,9298240006267967209642),(1521,136351656902713),(1522,1058448728716075162),(1523,100615851221127),(1524,1085463728202391697),(1525,1094503917571096746),(1526,8671005660219421343883),(1527,968387729405624455),(1528,111834013960417611940257874),(1529,1085468127255666827),(1530,11806479223652149010464),(1531,213308745850927),(1532,932346290217803914),(1533,222104838873135),(1534,120410617757883),(1536,102816485294234),(1537,8966135551550423122054),(1538,91268995489841),(1539,1058449279075868826),(1541,72844680538322124993282214),(1542,100615649910926),(1543,981904030141407378),(1544,8486322025257252274310),(1545,1044962122311000233),(1546,114363102445743),(1548,1094478076094660755),(1549,1121529913046163637),(1550,10470162465),(1551,8855220860884745682976),(1552,103366643761299),(1553,12618554848791562485782),(1554,1035945575932190859),(1555,118209782366265),(1556,13355924648408021327914),(1558,1040432681274695830),(1560,1121523865061097589),(1561,972895730300936330),(1562,1974396),(1563,1058442681200779430),(1564,96218677100583),(1565,680077632351952946),(1566,12322906976431257542670),(1568,76170997447705630625464474),(1569,18740564079054366466899994),(1570,14429642890),(1571,10201014327),(1573,886401642377635721902182555727),(1575,117112015560848),(1576,8523413684433464967302),(1577,465521978879489530049099808910),(1578,85768014356507),(1579,842273747646120104),(1580,792356587398716327545924870176),(1581,120410416005259),(1582,114912857038895),(1583,1058466323049701515),(1585,132502896590993),(1587,960732746672498006682182737958),(1588,1094477526137757831),(1589,6899911046515666509959),(1590,3800385095994014294027),(1591,101167351849095),(1592,9150666051479267631279),(1593,6936818046012461760659),(1594,1135036313881665675),(1595,120410617364555),(1597,1040432681274720431),(1599,69823804974949733793865862),(1600,1094503917570711699),(1601,8080516174183870578843),(1602,1040449723772100783),(1603,11437499272096421175318),(1604,136901614297260),(1605,1139513522210095258),(1606,9003105611335123452051),(1607,101716906573991),(1609,119860592730187),(1611,37782879745444551734984751),(1612,1139544311555645621),(1613,8966176092743297212554),(1614,1135043461982658745),(1615,113811735658631),(1616,10738679943),(1617,10470228001),(1619,8634112156672665083962),(1620,1099011913835569335),(1621,842274297670393994),(1622,70730646931628243549544618),(1623,3383358),(1624,2629694),(1625,103366643679389),(1626,91277847448039477437923375),(1628,1932087675817869326),(1629,1094498968963342483),(1630,1058470171944280203),(1631,6863017558368784269427),(1632,1040455772629491847),(1633,1085494518957334697),(1634,73450914353572713774268550),(1635,7708226811039945284971416212938800),(1638,87971467567251),(1640,1040432681274695833),(1641,1040445877024596103),(1642,96218006110353),(1643,96768768655505),(1644,1058442681200525451),(1645,1058470169058599051),(1646,1914089222441812010),(1647,932341891634380939),(1648,1085468127255675049),(1649,1058466873409659027),(1650,8523413693231168536719),(1651,828762948562706567),(1652,932345739992227975),(1654,842273746773426310),(1656,9187573052624927580329),(1658,132503232192687),(1660,3121214),(1662,8966135553199758000274),(1664,3539006),(1665,34088618950688),(1666,32989308665882),(1667,34088887451680),(1670,61479310120983581885907971940762877992),(1672,10335035415),(1673,2214813719),(1674,73450914551752541345202310),(1676,129206173704365),(1678,68723436552224),(1679,111829881547431942942285874),(1680,1139544311555612853),(1681,9335147005214604058805),(1682,1116992773615460380),(1684,11806461172968749006865),(1688,932341891634348167),(1690,108202661326189092844003375),(1691,932341341542989959),(1694,842269349196734606),(1695,824254950418817166),(1697,1040455772226789511),(1698,2914855805465093472273),(1699,1116992772810154000),(1701,1135039057962598461),(1703,100615380738087),(1708,1094492919233421465),(1712,8634098644228005576842),(1714,851283145454321821),(1715,1135043453861175351),(1716,109411734719758510718410799),(1717,111829881506892948957519927),(1718,98967926169768),(1719,108203104088588605979025455),(1720,9150639005135377129515),(1721,614090803558139169737283010694),(1722,8855491099955487432747),(1723,1058466322579603590),(1724,1094503917571096749),(1726,69521167673662056447795350),(1728,1117012018358452376),(1730,1040450275608486038),(1731,1058470170803527819),(1732,9150553451042148909206),(1736,1040432681274572938),(1738,1040432681274458250),(1739,100616052547719),(1740,1040449725315334283),(1741,120408805474451),(1742,10537345171),(1743,86321461862534),(1749,74962256293718160435437736),(1750,968376736504209471),(1751,15975362285431414972430),(1752,968376736571383955),(1757,8929174493463661822102),(1758,932345738918305937),(1759,139100771582109),(1761,6936818045460759527558),(1764,968374536943911051),(1765,100615851294873),(1766,71031291808897980798419078),(1769,80274080784518),(1770,11585361481450796834863),(1773,842270998598467723),(1775,4462655056206179551408873255616652),(1777,129206576603275),(1779,85772108693537),(1780,118209245290641),(1781,837755302798901281),(1782,113810192146567),(1783,133605428519059),(1784,111230030769542853118722102),(1786,1058470167984685195),(1787,113809789468807),(1788,118761685377159),(1790,10805813264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x602453c07102c1 0x7cc6008b4111ee 0x22e65d18820915f 0x291a45dc9751041) (w 0x179c2408c190c86 0x1d8a468c29116ea 0x152c21985bb06d2 0x331a219ccaf0e62)) (q (w 0xdb417982f50b2e 0x299a1b6c6df171e 0x80a2cbcb270c16 0x182e0da827705c6) (w 0x1ff236fc259186d 0x250c41047858f0a 0x1186230882091ef 0x2082142c2851041))) (q (q (w 0x181441042898512 0x182630488208c0b 0x20822f3c5e71041 0x173430645178a2e) (w 0x18462e686108c1b 0x147244bc8971041 0x178c410451d8b9a 0xa562e682948bc7)) (q (w 0x2082236c5cd08d9 0x115c41040a7814e 0x116e22d882088af 0x11ba22fc45f1041) (w 0x119c410446f8b9a 0x1196232882088cf 0x20822f0c5e11041 0x180c410428d851a)))) (q (q (q (w 0xa4614888208c07 0x146a147c28f1041 0x2964410451b8b9a 0x25b654388209287) (w 0x20824baca4d1041 0x29dc410499b9592 0x26ae5938820934b 0x20824d6cb2b1041)) (q (w 0x2c0c410486b90d6 0x120624088209387 0x2bc24e3cb291041 0x17345a549cd8b9a) (w 0x1d663ac882093cf 0x2d7a501cbcd1041 0x306c4104a138b9a 0x25162e689449447))) (q (q (w 0x20822c2c5cd0b09 0x1c5c4104a339832 0x25064a088208e2f 0x2082309c6131041) (w 0x31a44104a3b9576 0x29365418820948f 0x208252ccb531041 0x32a44104a5d965e)) (q (w 0x298e5c0882094bf 0x20822efc5df1041 0x2de44104a779582 0x26564ca88209507) (w 0x2082543cc991041 0x32ec4104aa7991a 0x43608688209557 0x2082559cab91041))))) (q (q (q (q (w 0x34844104ab59a46 0x2aee67e88209573 0x208234ec69d1041 0x33c44104ac197d6) (w 0x181e30388209593 0x2dba568cd591041 0x35e44104adb8b9a 0x1d7e2e6875e95bf)) (q (w 0x2082533ca671041 0x17344754af19792 0x28de2e68a3691d7 0x208253cc5cd14f1) (w 0x2dec41043b18762 0x22962e688a49603 0x36ea2dac5cd0b69 0x173451a4b038b9a))) (q (q (w 0x2c262e68b56946b 0xa5a518c5cd1461 0x22fc41042978b9a 0x18d62e68634917f) (w 0x208258ccb751041 0x4dc41040938126 0x238e4718820826f 0x20820a9c1531041)) (q (w 0x2bdc4104a2b9456 0x220e441882095ef 0x2082590cdef1041 0x17344544a4f949e) (w 0x11ae2e6846a9153 0x208243ac8751041 0x225441049499292 0x2c8e5bf8820912b)))) (q (q (q (w 0x2082437c5cd10dd 0x17343f940a98152 0xd3e1a788208fe7 0x2082158c2b11041) (w 0x17345a1441f883e 0x2ca62e68baa964f 0x2082405c80b1041 0x1cec41041398272)) (q (w 0x51e0a388208e77 0x208234ac5cd0d29 0x17342494b2b972e 0xd361a688208927) (w 0x208214cc5cd0531 0x17ac4104a07940e 0x18be31788208bd7 0x2082597cc9b1041))) (q (q (w 0x320441043b38766 0x125e24b88209687 0x2082374c6e91041 0x173407c47538ea6) (w 0x141e2e6850681f3 0x2082448c5cd1121 0x300c4104b4b998a 0x140e281882096a7)) (q (w 0x20825aac5cd1719 0x210c41045658aca 0xd461a888209087 0x20822f2c5e51041) (w 0x2e7c41046258c4a 0x1e362e6878c96af 0x20823dec5cd0f79 0x345441047cb8f96)))))) (q (q (q (q (q (w 0x17a62f4882096bf 0x20822e6c5cd0fd9 0x1ffc41047ed91a2 0x165e2cb88208fff) (w 0x1faa410c44f101d 0x215c23848ad915a 0x2bb432c881e91a3 0x1f944838357100e)) (q (w 0x257c16e8ab11036 0x20c02d877f185a 0x2406f821f11fa 0x1f9247ec07d00ee) (w 0x37c0028357143e 0x287e0b18d02920f 0xb8448380df02be 0x2bb606f8161169e))) (q (q (w 0x74417088d70f59 0x47c5a78909021e 0x58411c81630212 0x14576823f02be) (w 0x20fa46bc90701be 0x143f289090516 0x341c12a8868907f 0xd5c170877f1a06)) (q (w 0xbec0b48181107e 0x1c447e830105fe 0x43c60e483f91ae 0x57c0ad807310d3) (w 0x136440548d782c6 0x1bfc47287e5025e 0x203c07784a51226 0x3bc4d444d9904a)))) (q (q (q (w 0x3bc412480b929e 0x17b45d748fd901e 0x244e4058ba0920f 0x2e824a7c0e7077d) (w 0x202c134808d1302 0x7145d0408d83a2 0x22f40e881e7011a 0x39c0af823d0476)) (q (w 0x1f432a880b0cb2 0x2364c38127129e 0x202c04dc09b101d 0x258c0468a25088e) (w 0x49c084813b0caa 0x602046c94f130e 0x1b2c28c81e7150e 0xd1c19341c5918e))) (q (q (w 0x111c1ac809a9303 0x28944a787d50212 0x193a04dc987024e 0xa243078181042e) (w 0x7141188981063e 0x2ca404d84e912c6 0x9c0cb8c33144a 0x4ec0028003034a)) (q (w 0x23403e8987024e 0x4ee26b88228137 0x23404d823b047e 0x39c0af81630faa) (w 0x1d7a046c94f00fa 0x24bc195409b91fa 0x3bc3ef41979466 0x324c0e441c58fa6))))) (q (q (q (q (w 0x3bc27588808463 0xc7e046800881df 0x1ef2275c11f0246 0x208c32c84b70caa) (w 0x341c1b882eb047e 0x58c1ac8caf0d9a 0x308419880e112ee 0xaf41978b55063e)) (q (w 0x1e6a307c4eb1802 0xbac1748833106e 0xcc45aa860f1a0e 0xaf46108c01065e) (w 0x25dc0b184eb06b2 0x7cc40e460f863e 0x3ec0ba460f8c1e 0x119405a813d0966))) (q (q (w 0x25dc30782911466 0xc7c070816100e2 0xadc061460f89d6 0x2d407d8489027a) (w 0x30f440a40b58966 0xc7441284fb0ffa 0x3ee1748d068187 0x208c32c86551741)) (q (w 0x7441988d0705d6 0x118c059832f0652 0xca209ec56b06b2 0x2cec0ba42b7816a) (w 0x1b3409f44898996 0x208c46182eb0d66 0x60c1198c210912 0xa4428e85371826)))) (q (q (q (w 0x1b0c25982b704d6 0x58c49d8359027a 0x183c2b5807112ee 0x13ac18f80e102c2) (w 0xd641758d06827b 0x129c37680c2827f 0x4fc41186590caa 0x118c05983290662)) (q (w 0x25dc0b1893b06b2 0x3840b0807100b6 0x1d8a061c53f09d6 0x12e4315882305d6) (w 0x30c29f83590966 0xc7c070860f027a 0x28cc23280b48187 0x2d607089770522))) (q (q (w 0xb84119848d0649 0x36c46d6828b16e6 0x25dc0b081630faa 0x234061800901c2) (w 0x1b541ba40c389d6 0x24e4683413d8e72 0x2343e3429197c6 0x236061893509d6)) (q (w 0x192a061c25b1325 0x7d460842b78242 0x24ca18fc00300ee 0x196448b43758222) (w 0x1226442865e88c7 0x12364c389330011 0x24cc06288850591 0xd64681823f126e))))))) (q (q (q (q (q (q (w 0x12246f544eb8306 0x58c0af866f01ae 0xd6403b808d09d6 0x287c49144898306) (w 0x282411e823f008e 0x12261ac80770912 0x1e92275cbe31a05 0x1f3c6f8850910be)) (q (w 0x58c6e48003011a 0x340c3988c471246 0x2346e4863f195e 0x24cc06b892302c6) (w 0x9dc443460f8a7e 0xd6406280d70f22 0x78c28587aa8c97 0xd6426a82b3066e))) (q (q (w 0x9a410084990fca 0x87c3cb8de9063a 0x8fc0b18359011a 0x424092893708c6) (w 0x192c0b0815f06ea 0xb8c17383810306 0x304c29b8b8505d2 0x1dc01884890a6a)) (q (w 0x183a0f1c08d057a 0x8f44c2823f008e 0x221416581831412 0x1dc0f182770aaa) (w 0xba45f180090f22 0x35c07080c51312 0x78e04680e90c7e 0x26240f184890011)))) (q (q (q (w 0x143c66e41e381c2 0x2f40a542b3895a 0x1fa427f87e6817b 0x12262a08b2488c7) (w 0x15462dc85510b6d 0x1fa43f38d6f0f9d 0x11d63a384748aab 0x36022dcc2770559)) (q (w 0x96c66b460f86f2 0x8541a9425b8332 0xfbe28b83ee86a7 0x162c65787310b6d) (w 0xbba31fc7df0fb2 0x1b432081a50a1a 0xbbe088815a80db 0x106a325c44f0a41))) (q (q (w 0x1b0e13b864f86b2 0x2b8a39cc1e919bd 0x4fc4114747922e 0x1e4662a880e8ebf) (w 0x4e16380130589 0x5f40d4873319b1 0x231448441a98012 0x58c0ad8113183a)) (q (w 0x112c23c85008f4b 0x1ef650781808897 0xd940e88c390589 0x12ac4708a0109aa) (w 0x1f4e13b84a511ca 0x2e8226cc4d90f59 0xd840e2483791fa 0x205c1788418838b))))) (q (q (q (q (w 0xd860638a551032 0x17bc20c82c10a41 0x1e843cf844f14aa 0x1472160c78f0f2a) (w 0xc8c427478f83e6 0x48c4a2479f921e 0x6040d2874090bf 0x22f428e4741800a)) (q (w 0x221619a8d0c9103 0xc2a47ec2f70615 0x1e5c3ea877f05d2 0x1474425493782d2) (w 0x260650b841a929f 0x19dc4d3811f17a1 0x31c428e81f305da 0xbb632b81a30caa))) (q (q (w 0x7cc4c3c5690011 0x147432080089327 0x1f140c849a99326 0xe7c4d381048f8b) (w 0x2941a381bb026a 0x8dc5ec80831382 0x7cc45e8be5180e 0x1408f87c50a3a)) (q (w 0x195c176885f1352 0x2262082c7c10caa 0xd1c3aa4135823e 0x2408f81350466) (w 0x217c0828199034a 0x1d52082c7c105da 0x4d608f8c210466 0xdba176c3bb0fed)))) (q (q (q (w 0x21dc31f489985d6 0x29ac4b18d03128e 0xf0424c83311a96 0x9a45c180911452) (w 0x58c11f840904ae 0xa1c0b080c50b8a 0xe0408f871b17ba 0x2429f87bd038e)) (q (w 0x254c11d85370a7a 0x14de28e8cc10106 0xae431884b9093d 0x4d459d876f1322) (w 0x129a2e2c11f0332 0x27042e2463f960e 0x1c08f8161018a 0x330420482570106))) (q (q (w 0x14c629883810a3a 0x14c42e2c85f0011 0x14dc28e8cc11046 0x2e742e387ba8a63) (w 0x58229bcc1512b2 0x14dc004811f02e6 0x330429885350f7a 0x14c6041830f0a3a)) (q (w 0x240c0811f1801 0x7cc5a0885f0ad2 0x24ba298c0830a62 0x213c4a98aef0ed6) (w 0x14d604181a30032 0x20c11d872f0321 0x1b3444c41918a3a 0x1d5416483310d66)))))) (q (q (q (q (q (w 0x95c0c881830faa 0x185438d8be30812 0x8b40628bdd02c6 0x20c08f8161000e) (w 0x64629a88070a62 0x17145d9878f1981 0x253a0c8c5350322 0x1844318422d83e6)) (q (w 0x294c1cf865b06f6 0x60467a81c70376 0x2408f89a71802 0x8dc03b807d0322) (w 0x4140c8822d020a 0x224c60041c780fa 0x71c0cc82330302 0x1c6c00441c780fa))) (q (q (w 0x202c683822d97c6 0x2f540ae885902c6 0x8e40d28a570642 0xcc411d8959118e) (w 0x1c6c06989208473 0x12645f181630f4a 0x261a298c30f121a 0xc8608f81230642)) (q (w 0xcc411c823f0a61 0x341a11cc1911272 0x69411688931532 0x14c411f823b12b2) (w 0x4d44c345319272 0x4d60f988bd0da6 0x238430e82c90fb9 0x2af429f84ab10aa)))) (q (q (q (w 0xaec2f6860d06f6 0x1c6c14380a30612 0x295c11680c50012 0x60c09a851d1272) (w 0xb2c3ea40a3834a 0x31413584ab11c2 0x7c449a8123064a 0x28e49c81830146)) (q (w 0x127a10cc71b0431 0x201c10c89f9119e 0x7c409a851d1272 0xf1c40b4219847a) (w 0x278c26b85630d82 0x49c08981630fa2 0x1bfc0b0815f0212 0x8b668086d5094a))) (q (q (w 0x201c11680c50431 0x8ec11f81351272 0x27840c040a38146 0x4d428e85310146) (w 0x4140e381910472 0x5840938ba08147 0x212c29e81d1004a 0x24e40c8823d0232)) (q (w 0x196413441198a3a 0x48c491863702e2 0x744489421992b2 0x216432c88931802) (w 0x295c10c889317aa 0x1ac40c08119034a 0x300208cc1910a3a 0x2d0409a81810642))))) (q (q (q (q (w 0x414051811903e6 0x22044484119838e 0x6440e381190346 0x286a082c7c1020a) (w 0x162c159411999f2 0x58c170898c826b 0x32c41248499060a 0x71e07585068323)) (q (w 0x11ba10cc0eb1469 0x8b620480a90c6a 0xd2a11ccaf30695 0x22c41da4287931e) (w 0x2c343f542bb87da 0xf2422d837e8613 0x277429583950a3a 0x512190c01d0a7a))) (q (q (w 0x2aea0a2c03f0092 0x95c31f432585a6 0x1d9411e43b58812 0x127e1c0863e87db) (w 0x3284073812708dd 0x68c0fd4531815a 0x20c48f823b0e72 0x14d635c846883f7)) (q (w 0xdec1be8a610dc1 0x256c0ae81fb0a6a 0x20c004827b045a 0x7ee07480e5015a) (w 0x1eb43f28c5d0a11 0x2b4074822d0f82 0x7ec06a89571946 0x11a4092853483f7)))) (q (q (q (w 0x3a405681fb12d2 0x10aa0fdcaef00f2 0x2a7c22380c5093e 0x7ec204825700f2) (w 0x3141da41fb95de 0xe0454f83b5888e 0x1be436a8b6a8a6b 0x27c4411834b05ee)) (q (w 0x58c32b88250cb2 0x8b43f28535173a 0x2a7c0fd87970012 0x31406a80e501d2) (w 0x14c20fdc0ad088e 0x21c571827f02ea 0x2ec015812f066e 0x1a2c33e86af0cf2))) (q (q (w 0xeb423d80990d1e 0xb1c0db8209054e 0x102c44c80f701ea 0x1be436a867f0d7a) (w 0x208c1a584d3050e 0xba422380c513e2 0x3b400587d50f2e 0x29c2015c0ad091e)) (q (w 0x301468140998c2a 0x1fc0158659103e 0x95c24780ed0046 0x1f5417480ad0812) (w 0x2b62015c79703f6 0x2ee20482571962 0xc442f8825103c1 0x14042758d070836)))))))) (q (q (q (q (q (q (q (w 0xba435a830b167a 0x208c3ea881d0f2e 0x3d40f18c5081eb 0x10fc28e877f0cb2) (w 0x207c15d842b08ae 0xc41ef804b0176 0x39c2578c4511ea 0x1e5c174802b100e)) (q (w 0x31420482570faa 0xf040fd80ad088e 0xdf41e784688057 0x34c05688448063) (w 0x245c21240bb8056 0x50c09883a081eb 0x1f0c12387050932 0x95c407877f0f5a))) (q (q (w 0x313c48f40f78812 0x3dc1c087c115ce 0x111c20482570c7e 0x3140ae817102da) (w 0x1e423488070782 0xc41f4804b0092 0x2ec056802b01ae 0xac05680d30d0a)) (q (w 0x12bc15188068057 0xc622380c50702 0xed205dc16d0cdd 0x3de25788070702) (w 0x2b4216801d08b1 0xc2015c02b01ee 0x145c1f440318dee 0x2b4190853d08de)))) (q (q (q (w 0xe5421680e717aa 0x3de5e9807f004a 0xe8416480f30f29 0x1bdc38288e10696) (w 0x206c0c584a70956 0x102412b815d0212 0x277411e87c102c6 0xf0422385190af6)) (q (w 0x3cc61d4131885a 0x95c240879704d6 0x7ec01587d50812 0x102412b823901a6) (w 0x11bc4038447018a 0x3ce05680e708d2 0x4c407984dd02b9 0x34c216880701ee))) (q (q (w 0x2f4c03f802501ce 0x1f540b180c517aa 0x512079c1fb0056 0x10f43948a3d0906) (w 0x10ac1ca81691946 0x7ec31b84af085a 0x3cc03c802b02c6 0x127c0b18b9c81ef)) (q (w 0x111c062840904ae 0x3dc06b880701e6 0x11b4049402b8056 0x1f52079c37d09ea) (w 0x3de0e282c106c2 0x4c61be83d513cd 0xa920a1c0c70e45 0x464683849908f2))))) (q (q (q (q (w 0x28fc3e04119968a 0xbec63583f4828b 0xac6c241e182fe 0x7ee5b281e395aa) (w 0x2044da85c912dd 0x2dac3058b6c8413 0x81434d422d8672 0x94628b86488473)) (q (w 0x60213fc8471221 0x7cc54388f9145a 0x2522143c51707de 0x258449d802b1382) (w 0x8ea152c5171982 0x24d44f242bb84ba 0xb1e5a48dc28583 0x32f46e681290011))) (q (q (w 0x1c940c043218342 0x11a44d541e183c2 0xa145ae436186f6 0xa4a142c51702fa) (w 0x22541428213033a 0x66415d42858a2e 0xdee6b288e28577 0x222c1ed83ff1541)) (q (w 0xeb60358160872b 0x2d040d643b581ce 0x119400443cf917a 0xfbe0b78af487d3) (w 0xffe27e847f144d 0x82c12482450bf9 0x144368adc8417 0x106e06f810f000e)))) (q (q (q (w 0x1d3221ec5170c25 0x2f9c6cf446d82ca 0x29ec24b447990da 0x1a9223dc5170a06) (w 0xfa223fc37f092e 0x208a1f4c4b3167e 0x14fc0e289170ec6 0x280c32b87c110d6)) (q (w 0x12dc0d384610c56 0x2cbc25c886b0b3a 0xc59f839d1312 0x42c3f241c58a2e) (w 0x190c0a587ad101e 0x17ac3388a67014a 0xfdc0048b1908ca 0x7444e383fb07b2))) (q (q (w 0x11ec23f840d0b4a 0x2960e28517135a 0x1c2328b531355 0x25f414243d98a2e) (w 0x5f46b942858526 0xfe40fa82850c26 0x115c23f8379081a 0xf640048517135e)) (q (w 0x115c2594285838a 0xa121fbc49708fe 0x168400483f91b0e 0x7141ec83f70a2e) (w 0x12c4e389df1142 0x7141ec8009008e 0xa1628b83f7081a 0x277c1ecc9db02c1)))))) (q (q (q (q (q (w 0x119431243f78a2e 0xa141fb800907d2 0x3162052c0a5038a 0xa161ad8caf0d9a) (w 0xfa63fe88011619 0x19721fbc9171619 0x2a6a031c06300c2 0x18c11781d10622)) (q (w 0x9ac04e829d17ee 0x2edc16482c509ae 0xfdc3ed85391072 0x23c425588e107d2) (w 0x18e1428331095a 0x151c29283a50c35 0xe9663d87c0853b 0xfa6469835b051a))) (q (q (w 0x28c410a829b1209 0xc1f4810508de 0x234c1ad8ab11b2a 0x3e433b8992842b) (w 0x234c482895f0346 0x23fc0f6818081f3 0x2420f81230572 0x270c52382d9033a)) (q (w 0x3e452f828d14b2 0x1f0207cc8d3042a 0xd6c07c8215811a 0x23448240f991a6) (w 0xb04482429b91a6 0x32ac48242c191a6 0x234c6ed835b91a6 0xfa616082d3120a)))) (q (q (q (w 0x257c1f4812317a1 0x224a1f4c8d3120a 0x234c16083f781ca 0x11c43878c4a87f3) (w 0x15042e787710f36 0x11c21fdc81b04ae 0x1dec2a082f7027a 0xcc41fd88090f26)) (q (w 0x30c40f8163145e 0x302c411815d047e 0x7c403b8677046a 0xb5c14083f906b6) (w 0x95c1f483f514b2 0x241414d80f911a6 0xb0406a80e5018a 0x4f61fb88d281f3))) (q (q (w 0x10542ea80350001 0xf1c2878c291a3e 0x95c1c2835906ae 0x237c4fd873f089e) (w 0xf1c54787030e02 0x2c084881d04ae 0x147c28d897f127a 0x102446981270246)) (q (w 0xf1c40e400184ae 0x1fe437886ff0742 0x25fc084844f0002 0x49c091851f0a36) (w 0x203c12b840911a6 0x1122000c8d3024e 0x234c09e8001051a 0x1e7c40d4001920a))))) (q (q (q (q (w 0x24f446980e500fa 0x53c4038001120a 0x4f637a800181f2 0x241446981f119da) (w 0xb3c49a8b76829f 0x234c0a780f9065e 0x53e482813d0002 0xb44166813d0cd9)) (q (w 0x446980f9029e 0x299a000c939120a 0x179a07cc5970c12 0xdca09ec26b0bda) (w 0x142c20a80890116 0x1b5425688df078e 0x1bea044c0011a02 0x130420a83a11552))) (q (q (w 0x4253408b8786 0x8d60008d00829f 0x32fa12bc001195d 0x315c47742838506) (w 0xe742ce429b8302 0x2ec20e2c1c50046 0x1242f942c1872e 0xb360fb8ac10a2e)) (q (w 0xb3e00088ad1a0d 0x23741b781b50141 0x28600086d50cea 0xa8a0dac93b0f81) (w 0xa8e00084ff0586 0x3ea161c0010949 0x4c422e40fb8002 0x2a22098cb5909c2)))) (q (q (q (w 0x68c5ab42d18002 0xd6607080a486af 0x32721adc16f19a9 0xf9c2b58565134a) (w 0x28ac4e1828f140e 0x58c4b5439d88ca 0xf0e02d859a8743 0xf1e4a08a5d0619)) (q (w 0x1aac1988951045d 0xfa60008d011a0e 0x24621fbc0010941 0x8aa1fcc0cf051e) (w 0x4114422b8002 0x8be000822e8453 0xdc21b9c00106e5 0x416443718002))) (q (q (w 0xdbe000836e8593 0xb2a162c0010589 0x420b42cb8002 0x105e0008a6887f7) (w 0x122a20cc0010831 0x425544498002 0x117600084ac88af 0x1db2232c00114c9)) (q (w 0x45fa446f8002 0x11ee0008bbc88e3 0x13fa23fc00109f5 0x428044838002) (w 0x127e00088628917 0x177a250c0010abd 0x437544a58002 0x12660008498894f))))))) (q (q (q (q (q (q (w 0x164218dc0010635 0x43a444ab8002 0x64e0008192895b 0x162260c0010ec5) (w 0x420540598002 0x6ce00081b28817 0x340a269c0011119 0x457144dd8002)) (q (w 0x3c600080f089eb 0x2d1227dc0010ed1 0x459e44ff8002 0x140e000898a8a03) (w 0x1482209c0010825 0x402845218002 0x14c60008c1e80a3 0x2e6229ac0011a0d))) (q (q (w 0x413a45378002 0x151e00089e284eb 0x1c722afc00118cd 0x458645638002) (w 0x73e00081ce8acb 0xe622c8c00115d1 0x464b43998002 0xb9600082e48b2f)) (q (w 0x15322d0c0011885 0x4139454d8002 0xdb6000836c84e7 0x142a2d2c0010e29) (w 0x4182450b8002 0x10ce0008432860b 0x642275c00109d5 0x444c41918002)))) (q (q (q (w 0x4d600081348b8b 0x18fa19ec0010679 0x452a45c98002 0x177e00087d28b9f) (w 0x118a159c0010565 0x444344638002 0x17c6000890c8bd7 0x112a009c0010025)) (q (w 0x4184444b8002 0x50e00081428613 0x1d1a08cc0010231 0x44c045fd8002) (w 0x18e00080628c13 0x1f1a000c0010c95 0x1af4164460d8246 0x1f6c3e08539046a))) (q (q (w 0x18460898a4e8a73 0xefa30dc11f1465 0x7dc31743bf81ca 0x4de51881368c4b) (w 0x22ba315c90113fd 0xc306462f8e12 0x23604680a28c1b 0x28e0f18b2914e9)) (q (w 0x139a31ac1a71425 0xf740928c5b0056 0x190e1238d1c8c7f 0x6b2325c8a904d1) (w 0x9546a341ad82f6 0x8d436a849906de 0x1fa45e788328cdb 0x8d233cc8350fb2))))) (q (q (q (q (w 0x338c004467d8d56 0xef44aa467f8c7e 0x17c11543bd895a 0xcc429a4685848e) (w 0x1a6e17085348d17 0xa34523841f05b1 0x53c2e884068d4b 0xbc406385370c9e)) (q (w 0xd2c37b814e880f 0x14de11f84dc8697 0xc5a2e8cb6b0f11 0xb72357c36f0e7a) (w 0x2fba359c23b1332 0xf2c0ef40eb81d6 0xc5401c831683bf 0x1ae658f80088797))) (q (q (w 0x246c6f68bdd0011 0x1bae28b89ae8d83 0x19d464383650629 0x9dc22b823511c2) (w 0x140e2c585028de3 0x26ca139c2730565 0x53a0d6c1ff035a 0xada0ffc3851972)) (q (w 0xb8426e42b381c2 0x1bd63a28c2c856f 0xf9a37ccafd0f81 0x1f02154c2b50552) (w 0x292400442b590f2 0xc3c4bb89090df7 0x7644cf46ff962a 0x7644ce470183a6)))) (q (q (q (w 0x19d418b86d103a6 0x12541644317846a 0x1ade35b82c88e07 0x2072384c51716b9) (w 0x314164470f8f52 0x1c7624a84aa8e2b 0x8d21c9c39306fd 0x1c8e40e87e51b5e)) (q (w 0x3f40c085e10439 0x17862658df8843b 0xa9c10286930715 0x13041fb85f1074e) (w 0x22ac11582eb030a 0x8d437686ab07c6 0x16c00586a30f86 0xb7c10e82dc854f))) (q (q (w 0xa9c3ea80d90202 0x58c32b8a19063a 0x30743fb801f002e 0x17c210ec4b91046) (w 0x14c0a683310822 0xb740c082e101fa 0x5c0b180d90202 0x8460e80db003e)) (q (w 0xd9c18b8776802f 0x1f9a029c247048a 0x14ec02986a31196 0x1b3417584c10a7e) (w 0x209400b87d504ae 0x25ec34185b5043a 0x307441184b901e6 0x42443d80db1626)))))) (q (q (q (q (q (w 0x2c002848f02b6 0x58c36287c101ce 0x8400f806b00b6 0x12da005c5e100fe) (w 0x57a00bc4b51652 0x2e07381630016 0x2c54e806b02d1 0x26cc3e0400b81ce)) (q (w 0x8f40e18d6c80a7 0x35c4bd406b8476 0x1004005800881b7 0x26fc0b440f382c6) (w 0x36e07980db02c6 0x307406b8dd302b1 0x100400580db1946 0x36e005890302c6))) (q (q (w 0x2a72079c7b70e6d 0x2d0c38740fd81ae 0x207a080c1091176 0x74440e85330b3e) (w 0x27cc4958acb0322 0x26c3ea810b0f52 0x131426481010e6e 0x3f403988510996)) (q (w 0x2c440787ad066e 0x36c0b18109025a 0x307454087c10fca 0x58c0ad8ca301ae) (w 0x57a06dcca301ae 0x35c60e80db00ce 0x1b6a06dc1631946 0x2207ec0db02c6)))) (q (q (q (w 0x58c177800b0742 0x36c07e816901ae 0x36e63187c08017 0x17c207ec2490b2d) (w 0x1b0a080c3390492 0x18e2096c73706ca 0x1f020a6c5ef0672 0x1bfc60e419184be)) (q (w 0x5a20e1c00b02c6 0x2c0e186830db6 0x5bc36d400b82c6 0x87617482c88387) (w 0x8ee25a84a9096d 0x8f6172894b08ad 0xc669839b0871 0xb965ee87c0854f))) (q (q (w 0xbbe041802b02bd 0x3e00780110905 0xe601c803b0a01 0x1f0201dc2590f81) (w 0x2d043e041e783ce 0xe2e3c087c084b3 0x34d4165826b0ba5 0xce423d43a18316)) (q (w 0x6ce19a81b287c7 0x1f02200c6410f81 0xd244714439915e 0x148c40d437b86f6) (w 0xa1e14387c088f7 0x206a247c1830591 0xd8c30544a989f6 0xa5e14b8daa896f))))) (q (q (q (q (w 0x1392262c88506e1 0x1b3411644c989d2 0x8b616188e504ae 0x91c45544e58d02) (w 0x92e227824a8a47 0x46229dc06b1859 0x209440e859f8672 0xde41cf45b5903e)) (q (w 0x17861808cd08ba7 0x182e40d8b1d0fed 0x209440f84a31435 0x1f24147890e8c83) (w 0xeae2fd83aa8d27 0x282009c5ff0025 0x1ee445545ff8482 0xce43d4422f845e))) (q (q (w 0x68c37a853a8d87 0x11b617b846c8a77 0xb8436dc7b70a69 0x29433987168e4b) (w 0x1e1c1cf46738a2e 0x1f2c5258b390ce6 0x2802339c5170346 0x1ca63ee883d0672)) (q (w 0x8dc33986930011 0x1f2c32b8a0915ae 0x60211bc25f0346 0x1c1ef83b315be) (w 0x155c435425f8a2e 0xa3c240837f071e 0x125c0f1825f0012 0x145c5468abf16c6)))) (q (q (q (w 0x1ec3b2884e84bf 0xe5c39d82f90012 0xe3e19c853480f7 0x12063e0851718e1) (w 0x243a160c2c103c5 0x169c47b40cf819e 0x674466818103a2 0x1a7a339cab50306)) (q (w 0xa5c3e046938cce 0xccc1298012852f 0x2d0c375469f866a 0x1cbe28b894308b6) (w 0x26ca39dc4af1605 0x171239ec84f0096 0xa0c004469f8d3e 0x33c2f442838346))) (q (q (w 0x244e88467051e 0x33e31f82f90f96 0x17fa11bc2370f81 0x35d4147cd1d0672) (w 0x17a611a87eb1076 0x2a3a2b1c563101d 0x1f022ffc80f1926 0xb841de45078a0e)) (q (w 0x2c245818ab10306 0x1f021dec1c71442 0x1b6434f43ed87da 0x1f5c13b84d705d6) (w 0x238412b86cd1052 0x164c2b8469f88ae 0x83432841d783ae 0xbd41b189d30b76))))))))) (q (q (q (q (q (q (q (q (w 0x1594106c54105e6 0x13dc3d645bb8e22 0x19ac3a5847689ef 0x2bf469f81808ca3) (w 0x1d1e0e885668e8b 0x1f0217cc2f90f81 0x63431e474999d2 0x12f421941338266)) (q (w 0xdca0c6c00b100e 0x2e22219c2e704a6 0x11fc27f8b6b0a7e 0x944f4447f8672) (w 0x240d388950b3a 0x2c04559821307c2 0x28da27fc517156e 0x8b441a463d85fe))) (q (q (w 0x1da626d882e8ec7 0x12cc25a84550725 0x1dae2f280088727 0x130e0f184c31019) (w 0x1db60c18b910981 0x19c224bc4cd092d 0xdfa266c02b1382 0x1dc628b872f1662)) (q (w 0x9c6138833b0ca5 0x268219dc13504e5 0x9e4137833b070e 0x155416584630a8a) (w 0x1fa43e787e70316 0xcee22b871311c2 0x19ea1c3c98f0e85 0x9fa032c0650cc2)))) (q (q (q (w 0x9fe1ed82ef0106 0x20c5ee86b91191 0x32b402382ef91b6 0xc7c004404791b6) (w 0x276c6fa446397ba 0x4941f084928cc3 0xe842e4467b800e 0x31b413a86690196)) (q (w 0x15ac0c583851a6a 0x115c38982350d7a 0x6bc1eb815e8743 0x28a442384448cd3) (w 0x206a041c3db0106 0x1f02222c4b903c6 0x14442ed46b99452 0x111c63b85008ef7))) (q (q (w 0x1e0622b873f0bb6 0x179a222c44513f1 0x12fc203478f8526 0x1b1c3628008880f) (w 0x6543e04793909a 0x7d60fa87c0832b 0x1f020f5c1eb0f81 0x6843e041f383e6)) (q (w 0x20604087c08343 0x1f020d2c1a50f81 0x87c042407d80fa 0x97612e87c0810b) (w 0x1f020fec21f03f9 0x68c3e041f183e2 0x1de03b87c08347 0x1f02038c0710f81))))) (q (q (q (q (w 0x6643e042338466 0x7a60f487c08333 0x1f02370c6e10f81 0x27f43e045818b02) (w 0x19de33b87c08f2b 0x25c23cfc21f15a5 0x87c5ae47a5843e 0x1eee10f8b668f73)) (q (w 0x1f023e3c94d0f81 0x87c21047c997ae 0x1f3e10f8a428843 0x1f023e8ca0b0f81) (w 0x25143e047d39622 0x1fe610f8c508fbb 0x275a2c2c21f0b09 0x1b143e047fd843e))) (q (q (w 0x200646a87c08d8b 0x1f02365c6cb0f81 0x27243e0480992fe 0x20364cb87c09017) (w 0x1f02399c7330f81 0x28bc3e048179412 0x211e5e887c0908b 0x1f02428cbf90f81)) (q (w 0x27143e0485593ee 0x21de60a87c090c7 0x1f0203ac0750f81 0x28343e0484f909e) (w 0x21ee46c87c090f3 0x2a9a440cc850f81 0x330c3e04885843e 0x222e64187c0910f)))) (q (q (q (w 0x1f02446cce70f81 0x87c0fc489999b6 0x22a656487c083f3 0x1f02456cd370f81) (w 0x314c3e048af9a7a 0x22f610f8af89163 0x24aa3f1c21f0fc5 0x87c32448c7843e)) (q (w 0x233e67087c08c93 0x1f02214c4290f81 0x24cc3e048d39246 0x23665ef87c091ab) (w 0x1f022e0c5c10f81 0x31d43e048df97e6 0x1a603487c091c3 0x1f02471c8e30f81))) (q (q (w 0x87c4ae46b18d62 0x220e10f888291cb 0x1f02477c9890f81 0x2a443e048f995ae) (w 0x38e10f80e2920b 0x1f02484cc070f81 0x22cc3e0490d97ca 0x18ae31587c09167)) (q (w 0x1f023b0c7610f81 0x236c3e0489f913e 0x1efe3df87c091b7 0x1f02480c9010f81) (w 0x87c585490f92c2 0x98e10f82629223 0x1f02489cde90f81 0x1bf43e0436b86d6)))))) (q (q (q (q (q (w 0xd761ae87c08dfb 0x104a48ccc0b0f81 0x2a043e04413843e 0x23ce47987c0923f) (w 0x14c213dc27b0f81 0x2fc43e04531843e 0x18be31787c09243 0x1f020e7c21f039d)) (q (w 0x32b43e04923936e 0x114622887c09257 0x1f02448c8910f81 0x13e43e0492f97d2) (w 0x24ce60887c089f3 0x1f0249acb4b0f81 0x18343e043b7876e 0x19be33787c08c1b))) (q (q (w 0x1f020d5c21f0355 0xefc3e049399882 0x1e1e3c387c0877f 0x1f0249dcd310f81) (w 0x87c2a646ad8d5a 0x1d963b287c08a9b 0x1f023c6c78d0f81 0x229c3e047cb8f96)) (q (w 0xd361a687c0914f 0x113236fc6df0f81 0x1f143e0444d843e 0x1b603687c08f8b) (w 0x1f0205dc0bb0f81 0x177c3e0448d891a 0x1ef63de87c08bbf 0x1f0249eccc10f81)))) (q (q (q (w 0x30c3e0425b84b6 0x1ce639c87c08187 0x1f020cbc1970f81 0x1d043e0431f863e) (w 0x15a62b487c08e83 0x1f0241fc83f0f81 0x217c3e0408d811a 0xdd61ba87c090bf)) (q (w 0x1f02464c8c90f81 0xa943e042098412 0xc8619087c0854b 0x1f0215dc2bb0f81) (w 0xf3c3e0437b86f6 0x106e10f841a879f 0x1f021abc3570f81 0x192c3e0435b86b6))) (q (q (w 0x14e610f85388c97 0x1f022f0c5e10f81 0x1ac3e046b38d66 0x6b60d687c080d7) (w 0x1f0235fc6bf0f81 0x87c38446f58dea 0x1b0636087c08e13 0x94213fc27f0f81)) (q (w 0x1d143e0421f843e 0x18f631e87c084a3 0x1f021dec3bd0f81 0x14ec3e0473d8e7a) (w 0xa0e14187c08a77 0x1f02177c2ef0f81 0x11c3e0446388c6 0x1ee03d87c0808f))))) (q (q (q (q (w 0x1f02067c0cf0f81 0x21343e041c7838e 0x20e04187c08e8b 0x201a3c9c7930f81) (w 0x1e45f647c18016 0x11c31f82ee909b 0x56c3ad815c808f 0x145a3adc00b02c6)) (q (w 0xf924a0c50d1ad6 0x174e21087f90ba6 0xc523b6c3810ed9 0x9c49d47018e02) (w 0x191413f867f0122 0x20c35c857d028a 0x146c53e83db0c92 0x62c47d887e8107))) (q (q (w 0x1af411f88c30306 0xaf411a84d70d3e 0x204213fc7e504ee 0x161c2c483c1151e) (w 0x28040e883670afe 0x31454a810909aa 0x193c39887050cea 0x146c34b814f046a)) (q (w 0x15fe13b87c105d6 0x20e041827f0fca 0x13740c1823f10fd 0x9fe11a86bd0cbe) (w 0x208a322c16d0d81 0x9543bf40838106 0x135c13f8071103e 0x1ae617582bd00c6)))) (q (q (q (w 0x58c35f86c70011 0x1f0450b867b10ba 0x193c06286b90016 0x8d435e88c305d6) (w 0x15fc35c46c184ee 0x208c04187e50d82 0x90c11440838cae 0x8d411e86ab03a6)) (q (w 0x1942114c18b0a82 0x1d3c129824f0666 0xbac12b84d70a6a 0x18cc40f823d90ae) (w 0x207a121c7e50106 0x1b144fc881b095a 0x90c0b1800b08c6 0x2c6a129c2eb057a))) (q (q (w 0xb3c29c807302de 0xbac15e86d9039e 0x8a440f42cf84a6 0xb3c3e084ad9036) (w 0x1f94041856b04a6 0xcdc3d642539046 0x1e5c4fc8386859f 0x247c4344387900e)) (q (w 0x1b1400480cd02b6 0x1fdc42b8385070e 0x1f04175881b103e 0x94c12181630016) (w 0x90e41182bd063e 0x90c12982bd00c5 0x1f0425687e484a7 0x90c041856b04a6))))))) (q (q (q (q (q (q (w 0x74456140839046 0x20e32b80828487 0x2092129c3310931 0xe1e17587e5071e) (w 0xce4412438f8106 0x83c23d84c0895b 0x1b1406289ef0592 0xaf447d846302be)) (q (w 0xbac3e0800b02c6 0x53c37b82350d7a 0x125432f8228841f 0x1af4107881b103e) (w 0x1f042b582bd046a 0x83e1c787e505d6 0xce42fb85f906d9 0x20945d7818d0862))) (q (q (w 0x1d7440f87f710ae 0x95c36687310e9e 0x20c1c782bd0fca 0x273a0c6c823041e) (w 0x16c248420f8a2a 0xc5c084831302b2 0xb2406280cb02b3 0x8d435e818b1186)) (q (w 0x8a617585f1048a 0x24189cccd1839 0xc5e0b186c5125e 0x23b421f802714fd) (w 0x1c427787f710fe 0x328c4f784fb0322 0xc7c18b8a1702d2 0x1f040058163057a)))) (q (q (q (w 0x209419c82291036 0x58c3e087e51036 0x20e0c68083071e 0x27ac1ed85bd0af9) (w 0x9140ac418d91f6 0x17c416280c50196 0x56611a86bd0592 0xb12041c0831045)) (q (w 0x1b14004413d827a 0xe3e32a808286db 0xb2c13a80cb093d 0xd411c44318316) (w 0x8e63f386a31146 0x9dc19a84311a19 0x10cc2b282a10472 0x95c36682490e22))) (q (q (w 0x1cfc11a86bd0d56 0x274349423988ae 0xd4006820503ca 0x228c32f82c50592) (w 0x343201ac18b0d46 0xcd432f8333030a 0xc1401a87e704ee 0xd4182409d8492)) (q (w 0x3432e40358492 0x62c35182750596 0xc540e98d0d0cc6 0xd9417382e30796) (w 0x9dc3e08249013a 0x148429f8c30801b 0x12cc1c084470a52 0x1af416580c5096a))))) (q (q (q (q (w 0x79622b8713046a 0xf6c1ca8b0f0cfd 0x126432287b6872b 0x8b425b82e90f42) (w 0x2092218c8fb04fe 0xe3c2b5847b845a 0x132c0f2449f8fca 0x1e840c581e5900e)) (q (w 0x1c2c170882f0472 0x1b3430a85650d02 0x127a25ac27704ae 0x177a24fc38f0772) (w 0x58c47d88db0212 0x5a406687328a43 0x14a6277815b02ba 0x209419c87370212))) (q (q (w 0x127c0b1838f0fca 0x1b34006883a8a73 0x19d435e86ab04ae 0x15fe22b873f046a) (w 0x197438684530ef5 0x6242dec66b0cc6 0xb2c17382e30316 0x74c0848d110c9e)) (q (w 0xce426d87370796 0x1cfc3f282770afe 0x8d422b86bd0cea 0x15ac24f87c10a72) (w 0x127e1c780830c2a 0x9d406583cb0cb9 0xdb229cc55f0596 0x206a1b6cd9d02da)))) (q (q (q (w 0x16c438685150a4e 0x115c38985fb171e 0x80c15f881f1a3a 0x34745b582e705c6) (w 0x19d43f288250672 0x15ac12b82350d9a 0x127c041838f0c2a 0x2a1215fc38f0772)) (q (w 0x1e4c0b48ca300e2 0x60c602451582c6 0xba403888cb0592 0xdb43cb8a1702d2) (w 0x1454412881f09b2 0xaf41c7831f0fca 0x95c36682bf0f82 0x83a1b6c2350d7a))) (q (q (w 0x157c03286910022 0xda445186a303b2 0x58c0c5827502b2 0x8d435e86ab0f82) (w 0x1972008c4570e26 0x22ac2af805d03b2 0x9241828275119a 0x206c40f84950022)) (q (w 0x10243f288250672 0x127c15e838f0ad6 0x95c36682bf0f82 0xdb411a86bd0d56) (w 0x206c1d087f68023 0x127c1b680110fca 0x10c2008c2bf0f82 0x14da02ec2350cea)))))) (q (q (q (q (q (w 0x2bfc6fb406585d2 0x8b440141d98a56 0x9d60b8892e841f 0x4600886590105) (w 0x1372041c30b0ba1 0xdb63bf82bf84aa 0x70c1c7c917103e 0x1a5c36685fd057a)) (q (w 0xe3a1d0c2bd0fca 0x4541ad838f857a 0x1a5c36685fc8863 0x10c424fc2bd0fca) (w 0xa6405f87288863 0x60417089bb05d6 0x1be413f815f0212 0x1c40b7835b0bda))) (q (q (w 0xe3c000867504b6 0x10c44078277046a 0xaf400887e5100e 0x4a000c3a1093e) (w 0x197c19a83330362 0x8d435e853509ba 0x12dc262401384ee 0x4c17582e705c6)) (q (w 0x1b3433a873f045a 0x9dc34b823508ae 0x247c4348008817f 0x31468886c50cee) (w 0x230c32787970306 0x1f040b182eb0892 0x208c13b82350d7a 0x7d43c686768363)))) (q (q (q (w 0x6c43f240498092 0x249400440018002 0x5b405d86c511da 0x15ac05f87e48177) (w 0x23b205fc0110a3e 0x5a40c884ef11f2 0x6c60b1866f062e 0x9d660e82751945)) (q (w 0x400880bf0362 0x1fbc36c87ea8003 0x16a400041b18002 0xb8c19a884884ff) (w 0x1a04388845705ce 0x15ac13f88390aca 0x9dc00080110a3e 0x89c47441b18362))) (q (q (w 0x42468284d506ce 0x314064865f152a 0x1f0411a864f0d7a 0x43f2822784ee) (w 0x232a13fc2eb0362 0x1b5435e86750442 0x114c2ed42218672 0x1a440c485110cce)) (q (w 0x34440bc86630596 0xc541e5810903a6 0x1af433a873f1a0a 0x115c1b282e705c6) (w 0x9dc14cc227046a 0x6c43e0827f0fde 0x4008851f0ad6 0x195c5e788248363))))) (q (q (q (q (w 0x208c3f286970d9a 0x10fc53f427f8362 0x32c0c482ca862f 0x6c632b81b0871f) (w 0x16f21d0c2eb044d 0xb9c17183cb03a6 0x20f4113833909b6 0x19d439f838f0742)) (q (w 0x15ac11a84570d7a 0x1f940d882770f82 0x9fc00080110a3e 0xb2413385b68003) (w 0x8fc2c4853f103e 0x22644e5886b0306 0x245f184af0cee 0xd6406280d70dd6))) (q (q (w 0x145c20082bd014a 0x18da0d8c0110002 0x9a446a81d382e2 0x240d489db0cc2) (w 0x60407c8a5d0166 0x100448087c50332 0x195c0d885170cae 0x2ce00082bd0022)) (q (w 0x16a20d4c565103d 0x6c641180b30cae 0x8cc133cb511581 0x3e44258bd502c2) (w 0x2d0c2f28181054a 0x1e1c443800906b2 0x238432d85171016 0xa4c21e40f98a2e)))) (q (q (q (w 0x155c23387b902fa 0x145c39787711356 0x6c41c3423381f2 0x1af409e41b19046) (w 0x225209ec23507ee 0x4f426081830a7e 0x6fc3dc413d8a2e 0x6fe28b81cd112a)) (q (w 0x41c0818307191d 0x1fe401886ba8207 0x33406982c90dd6 0x58c0c18103018a) (w 0x145c32b81bf0362 0xaf400880010166 0x334303878e8063 0x5f40bd810703f2))) (q (q (w 0x58c0188bb90396 0x145c32b81bf0362 0xaf400880010166 0xc44fc813c8063) (w 0x6c4005849705d6 0xc641180010022 0x1f944128101103d 0x401880f905d6)) (q (w 0x1872059c8230022 0x1b5c346854f0bf2 0x904122816b0d12 0x2bdc2f8874f048e) (w 0x12fc25e833904ae 0x1f942d7851f0f82 0xbac412880f027a 0x2cc11981b101f2)))))))) (q (q (q (q (q (q (q (w 0xc415e80110002 0xc632a80019046 0x2d9447788650725 0xe045b481308167) (w 0xc7449184050012 0x4243db835b04d2 0x9dc26a820f062a 0x7441ca856b0fca)) (q (w 0x4432c8be10d62 0x1bb411a86750062 0xf0428a8001029e 0x7e44e580b30afa) (w 0x401886590b5a 0x23bc00440b38022 0x2c3c26f89db0f76 0x2cc41ea88eb0706))) (q (q (w 0x2ce01880110166 0x13542ed810912e5 0x40622b873f04ee 0x111c318852d0961) (w 0x175c2ed82e10bda 0x1af42868277190e 0x40e22b873f046a 0xe4c06280b30fca)) (q (w 0x41e008800116ca 0x14340e8857b0201 0x145423d87e48203 0x1c0209ec0310ad6) (w 0x89c1b282e305ce 0xee413b82350cea 0x9dc1c785db08a6 0x1af439f813d0fca)))) (q (q (q (w 0x1434018823508ae 0x6d209ec8070166 0x41c09e41b18242 0x1f92083c0010cb2) (w 0xf5405985830202 0x15a44814101820e 0x100c2bb84e30022 0x41c1ea80b30202)) (q (w 0x229400583b88167 0x41c01880b30202 0x172059c0010cb2 0x1f9429080310ad6) (w 0x40c06284b280bb 0x14342ed844716ca 0x40622b873f04ee 0x201c227822d1031))) (q (q (w 0x15ac28685db0202 0x115c39f80310022 0xc45a3800104ee 0x40602e80b30fca) (w 0x445678941101d 0x2cc22b873f0f82 0x4043f280310b5a 0x744206410180ba)) (q (w 0x203c4a0882509b6 0x9dc3e084570e7e 0x40405f87e50207 0x2ce05980310022) (w 0x1f0205fc0310771 0x4063f282770532 0x147c2b580bf817e 0x2fc05941078022))))) (q (q (q (q (w 0x1964008851f0ad6 0x139440f40b38002 0xc42b587e5104a 0x16f205fc0010cb2) (w 0xb8c173838f0796 0x1af433a873f06ca 0x145411a8457044e 0x1f9413b87c10ad6)) (q (w 0x2fc05982010a3e 0x1964083413d8022 0x161a02ec00100ba 0x19bc39f83e51282) (w 0x203c26c84570206 0xc400881eb0fca 0x2fc3e081630166 0x15ac080805d027a))) (q (q (w 0xc605f80110a3e 0xdfa02ec45f1655 0x29402e88750b02 0x24f44878009099a) (w 0x145c5da83951152 0x9ac23386708167 0xb9c49182030012 0x34745b5823f05c6)) (q (w 0x23842b588250672 0x95c36686550a2e 0x23da05fc2350cea 0x17ec43a858903d6) (w 0x241ac881f00ba 0x2dac11f82e31246 0x1b3405f88251a3a 0x2384454861504ae)))) (q (q (q (w 0x43f286550a2e 0x19541dc80310022 0x6ac1bf40bf8002 0x7e202ec00700ba) (w 0x5fc1be81018b5a 0x1bac55d829308d2 0xe545da80b300ba 0x5a202ec5170caa)) (q (w 0x2d0c277815b019a 0x195447086690012 0xc400880010a2e 0xe0a081c0bf02c6) (w 0x402083c3e1024a 0xdfc2ad870902f6 0x1cbc083842107aa 0x2d1a080c5170caa))) (q (q (w 0x11a4149837d02fe 0x41e28b86eb1576 0x41c00280070ba5 0x17408181010a2e) (w 0x432a80bf0016 0x196401882bd0022 0xb3c39b40018002 0x3140da8109022a)) (q (w 0x18fc02981830596 0x9dc00082350d7a 0x19545f1401191f6 0x9464383a301ae) (w 0x135408481b5018a 0x4449581d10eca 0x8d435e82bd11f6 0x1a7c41640118002)))))) (q (q (q (q (q (w 0x93c199899e8063 0x137429a818f013e 0x8d435e865f190e 0x77c12b86cd0866) (w 0x176c48b881f0fee 0xaf440e80310a1e 0xb0c50284570e7e 0x4008865504ee)) (q (w 0x45407940118fca 0xf04264405d8212 0x1ad40e4893f0bb6 0x1cfc02e8303104a) (w 0x41618a0508ae 0x17600887e504ee 0x131c0a5862d0181 0x12c01e887f12d2))) (q (q (w 0x6b40c180e10fa2 0x31401282cb0746 0x1edc0da864506b6 0x135418a81090662) (w 0x23ec49581d10eca 0x8d433a86bd057a 0x443f282770002 0x8c43b1409f80ba)) (q (w 0x1f94008805d013e 0x4600082c3140a 0x17608480c50259 0x26c4399846b02be) (w 0x27e00581630e8a 0x58c0af805d02b9 0x1c418e880480bb 0x1bb43f9805d00b6)))) (q (q (q (w 0x2c22b873f029e 0x1f94023809f04ee 0x415e801102c6 0x11e17487988023) (w 0x2684347827908e9 0x2334102800f013f 0x151443982e3045e 0x1fac184818b0a82)) (q (w 0x1f9c65385550fd2 0x1aac12b86cd057a 0x115c39f8713046a 0x79205fc0110002) (w 0x1e6c11c818b05c2 0x1b344188827013a 0x1cfc13b86bd04ae 0x1aac22b8011017e))) (q (q (w 0x20cc30a8001046a 0x1b3441886d90e16 0x276000801104ae 0x62c65a83630cbd) (w 0xc2079c2770ca6 0x2fc04e80f30caa 0x8d435e86ab057a 0x122a018c6330022)) (q (w 0x126c4d085db053e 0x151406580c9119a 0x1fac19d818b139e 0x1f9c65385550fd2) (w 0x1c4c11a86ab057a 0x4400084570e7e 0x341758034813b 0x95c3668831104e))))) (q (q (q (q (w 0x8d433a86bd0d56 0x4400084570e7e 0xc43e0809d0c66 0x16e468986f0801b) (w 0x3405fc1db006b 0x4401887c1013a 0x16c21387e0801b 0xe041e0840f085e)) (q (w 0x273c5378721045e 0x1fa43f587f10316 0x95c39887e7194e 0x115c38982350d56) (w 0x4400082c3140a 0x12d433c4031801a 0x95c36682bd1062 0xc400680110002))) (q (q (w 0x76c0798768813b 0x14e43e040f384ee 0x27411083390316 0x9dc0798835104e) (w 0x19d4008800d0062 0x411a86ab0d7a 0xcdc05d87b4801b 0x4c175875f1376)) (q (w 0x247c3bf40118a3e 0x1f9432a80108027 0xc4c0b4400d801a 0x4603881630e66) (w 0x34018c7e500ba 0x1d9c038877e801b 0x136c11f825503a2 0x207c13b88251a3a)))) (q (q (q (w 0x3601887e5001a 0xc62c583410aa1 0x17641882490a8d 0x349402d816d02b9) (w 0x9243ab88530816 0x8d435582570d9a 0x27615e8285066e 0x42404e85a91071)) (q (w 0x1b3415e805d0b72 0x4006865504ae 0x17600683b90fca 0xcd40648185133d) (w 0xcc37888cd0666 0x1c8c0ed85b90ca6 0x9dc1c786ab103a 0x1f0400082350d7a))) (q (q (w 0x35d401a40338492 0x343f280331062 0x78a006c05d0002 0xdf43a940338ea6) (w 0x232201ac1fb03c6 0xeea02ec0c5091e 0x2b9402f84350ada 0x8f4411409d8d0a)) (q (w 0x207c00686330fca 0x9ac48385e68177 0x146400682eb0c9e 0x31400082570e9e) (w 0xaf40b1801102be 0x1c72079c0bb1046 0x3cc0ed82bd0492 0x406000881d0fca))))))) (q (q (q (q (q (w 0x20e411483671969 0x207407981011052 0x1aac05d81630f82 0x2ee00087e5046a) (w 0x23e44ab8a730011 0x9543d6877f00e2 0xbac26b874d047e 0x1f9441182570d9a)) (q (w 0x1b6441140f38176 0xb22079c81f01e6 0x3144648183122e 0xaf4008815f02ba) (w 0x3cc11a86bd02c6 0x144c2c741018002 0x1a1c34486910d1a 0x1c1c08b83cc8207))) (q (q (w 0x152c1c4858d006e 0x144c23b827d0aea 0x5e438686e30e96 0x53c37b874f0cd6) (w 0x92442982c3140a 0x76c4668189030a 0xcd419982350d56 0x95c36682eb060a)) (q (w 0x2674224816a806f 0xdc04e80610206 0x62419b8333066a 0x23341828853030a) (w 0x147c31982eb0492 0x95c39886cd0f82 0x53c37682350d56 0x20740ed82c3140a)))) (q (q (q (w 0x2ec3f281011046 0x207c00080f3001a 0x18632d80378caa 0x440af805d02b9) (w 0x209202ec1630002 0x16d205dc81f01fa 0x401b87e5001a 0x4a079c0610c2a)) (q (w 0x193c3048255018a 0xeac171826d1196 0x1b3440f8303104a 0x4e3e0881d04ae) (w 0x4a07ec1890591 0x1854079881d0176 0x34000803700c2 0x1db43a1400d8fca))) (q (q (w 0xde223834a8027 0x3f2030c3310a61 0x23240da40bb8196 0x195c00640f391f6) (w 0x4062b7855281fb 0x3f43f284ad0ebd 0x40c32c800c8207 0xcfc1228664820f)) (q (w 0xdbc26e82c50592 0x8d435e82570d9a 0x1af448a805c822f 0x58c0c58158825b) (w 0x165c1b4881b0f82 0x744499413d8672 0x42446480230632 0x1740ae815f06ca))))) (q (q (q (w 0x19d435e82bd0022 0x41c0008163046a 0xda40ac40238fca 0x20bc65a818b06ce) (w 0x8c09e87c102c6 0x8d4355881d0fca 0x8e083800101fa 0x17611a812d0205)) (q (w 0x1af417880130285 0x4e0a786f7046a 0x144c01c80bb1081 0x1ea4335870d0073) (w 0xce40aa8241048a 0x76c11388250b2e 0x8c28f82eb0fca 0x3f411a86750d7a))) (q (q (w 0x440e805d0f82 0x1a4401c40bb8206 0xda412082450f52 0xce40aa80bf17ee) (w 0x1fbc41e8d710b2e 0x8c28f881d0176 0x3f411a86750d7a 0x17408187c10002)) (q (w 0x2e9a000c00d0cb2 0xb3c29a400d834a 0x2417087e5021e 0x9ec0da850710a2) (w 0x146c000890f0faa 0x47 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(5,1761313),(6,1044962121035604014),(7,517972787932028935),(8,9596944417),(9,8522940745993075220505),(11,8043748798918967836787),(12,963884132261617799),(13,109962371203209),(17,71032878336980755572703264),(21,14161666199),(22,136903090692231),(24,61147023404446352143336129904047980592),(25,1040449725651345522),(26,1121523315238363250),(27,116004383023126),(29,132503030833198),(35,1035911484024496183),(36,8670902044987835179054),(38,1121499123834839191),(39,131954079293472),(40,96723363809133163582980128),(41,8633913987295756763182),(44,544997684231667760),(48,1080967824081805344),(49,74962256289203565623631904),(50,97310470307865),(52,1058442679187234862),(53,833264898251276334),(54,7342846367325462467821229478600750),(56,9731956782),(58,62871780364720491245666350),(59,9597706286),(61,4746655841447030926187035053932590),(62,9597673518),(64,113809051148334),(65,96723363376734269283360800),(66,7600707155339020124207),(68,3948013102775342137361),(69,31608697295079588116064290290408068527680766754822),(70,74961924054142260064706606),(73,995415378846400626),(76,2039932),(77,9298276025714439249980),(78,911224825362320089969479507985),(79,33798608172834084827045338062267115496124772057094),(80,1072090530620873365907048841248),(81,69823509831548701609443443),(82,1058472920454709362),(83,1139545409791606890),(84,102816619053134),(89,623997044287598297515786387502),(90,968376734557823090),(91,76171182131347187381174413),(92,139102919409821),(94,66497856869814173953056908),(97,98967925956654),(103,4888640140241984819136449701888046),(104,118211795427475),(108,100616656593031),(109,132502560841774),(113,8486470661088258187311),(117,968387731620216967),(119,4612167953620597448730),(120,747788327911460538984306098190),(121,8634008573884658532398),(122,1116992772810072096),(123,5111781304272878963901548773171247),(124,9298276035065321242670),(125,32989040082969),(128,36271907132028932963270696),(130,8523359635189950996526),(133,50031738830877),(134,134150553231474),(139,2535583468316906537168282895826976),(140,37783359595007339110301728),(142,8080516178031825715357),(152,581898015048859899945064489075),(153,7708172374925484602595248007774234),(154,4612203994514123972650),(155,8080520683831348519046),(156,842273745229897842),(157,136343133224992),(159,66524480462880),(162,113813011087406),(163,896319142465953906),(164,8117544776917985763467),(166,14020088512500852424763),(167,428),(168,7932942225992777425031),(169,9335110950026084720754),(171,1072111388281020389706378379311),(180,10201727009),(185,10134642746),(187,2312459644814519774913872125100079),(195,31131758528153741401669642),(198,8892389113699948421166),(200,132503030603822),(201,6125540256393235927987932551790632),(202,100616656707630),(203,6936818029516498550830),(204,127004935774254),(208,100616522227758),(209,127005875298350),(210,127004801294382),(212,131945153814560),(215,127008760848519),(216,986402127915147310),(217,50180425797706665224329715836525076522),(218,113809789468718),(221,127006882013353),(225,14429692049),(226,1058472920454586482),(227,7932937721840172687406),(228,109417084915129658790273098),(231,1080943079164600352),(233,7896026207200690184331),(235,13356005718149585920045),(236,8043717278671794569351),(240,1121499123834781831),(241,127008090284239),(243,102815948431406),(244,95119232557102),(248,102815813951534),(249,129205167022126),(250,129204093018158),(253,1121523315238363340),(254,1053936882281431087),(255,463918595677175822),(259,7383589410300383433029353218596896),(260,1085494517681938478),(261,4575283464424284102703),(262,911161350079068966706804662329),(265,1058470170803470504),(266,14429937710),(268,8043748803868984664179),(269,1135037413930401981),(270,1396146123604959254),(271,71032915284523648157630511),(277,1360113478899417102),(282,432),(283,5030634338627616797504768607928366),(285,968387732626915470),(289,113802742186027),(293,37783396492986990186684445),(296,8670793972341076508718),(297,12683968544),(299,413),(300,1058448728111824942),(301,127004935594030),(302,132503030800430),(303,72846451641947425848352882),(305,131953543487535),(306,45943645766385134997987360),(307,581901642269121693334019063922),(312,4612203991212367454255),(313,307043890308155370335036063782),(314,132501620506657),(317,1058459724167700526),(318,13355929156955920621615),(321,571984519989683820992238870574),(323,8855495628299160141870),(324,102816485367922),(326,102816619585650),(327,1072093857159125666098112184352),(328,1116992773347049504),(330,819754100241612915),(331,614090803558139171936909811758),(333,9334894775044209459368),(334,113652235457531251960594505),(337,6936868843000473018281953585455155),(339,70730683825116388485349511),(340,115461137539186),(341,103916131229862),(342,481917599077490714),(343,134704335896755),(344,842273745968218226),(345,127008291610771),(346,9150666051477992169518),(347,12415533088),(349,1085494515131858990),(351,62126165327889),(352,9150666051479267893455),(353,416),(354,1396146674501828646),(355,71031328720404924974973062),(356,1396146674501730326),(358,76171182131349937166835826),(360,517964540790104090),(365,824256598410469415),(370,113810192097326),(374,1504315530608721934),(375,8634008573884255780910),(380,8634008573885799260206),(385,138554573144173),(389,30789479956497),(394,1414163272303001642),(395,132505044304017),(397,517972787932512298),(398,131955220938833),(399,1058472368484212782),(400,71032730817071915744944174),(402,559614792110191595643278082162),(414,4612231017210392829981),(419,139100906021032),(422,9334894760748007702574),(423,1032495794575179479080858001434),(424,8338910223695779127410),(425,1135011022429913265),(427,1040432129102463022),(428,1058472920454684786),(429,86321998733358),(430,70729023460508926341382190),(431,128107534688406),(432,5111781309412621775474955117543538),(437,7637677211277644095534),(438,79172420960288),(440,175925887369248),(441,175925618933792),(442,86321730248750),(443,222656742391880),(445,6899838974626769027118),(449,76171182131347190535766170),(453,1121523314097201198),(456,74962256289207961656877088),(460,64683139704580399163506713),(462,968387731620257906),(466,1040432681274720302),(470,84672462856327),(471,1058466322848104590),(472,76171477216193176596013170),(473,68312352552513623454531698),(474,118207835938951),(475,8486434621845811585070),(476,1135039059975331872),(478,32703664017738734952550731854524219007199855042606),(479,102816619225134),(481,130872972157233148266405920),(483,76472896852210410891444338),(484,127007620407462),(487,71032878246906565814698030),(488,1121528261093220384),(491,127008760782983),(492,1058470167313498251),(497,37783396492985339040170016),(499,134154512908402),(500,463043377573554475933295181838),(501,1630361895557636173),(502,70730204160225929742893102),(503,118209782194321),(505,33853944816850376856010792),(506,1121499123901980838),(508,1121496922798055538),(509,68722698223645),(511,9298154428528460398742),(512,9150666051479267237934),(515,544998782669348889),(517,11807033199947459985440),(520,9664077871),(521,11142482000994619482150),(522,1504245711217672206),(523,1441220603993653277),(524,563016481593032760),(525,927842139089559599),(526,93469629595694),(527,6936818045460558168178),(528,8670987639222432776239),(530,79168595681312),(532,9298240006266691870766),(539,132505379938511),(540,1058448727105191982),(541,12322888959833724805134),(545,117112015798416),(546,1117006517242740825),(549,517967839459205205),(550,534855083633995086548178124847),(552,55314887164969387375542318),(555,420),(556,113809252540550),(557,120410819158130),(558,424),(559,117112149532786),(560,120410953375858),(561,71032878336978559570067502),(562,481935743771099215),(563,120410684416114),(565,579422134970316159343226077299),(566,1441218405171699737),(567,4243215057748501389391),(568,1441220608355901472),(572,12282208401),(575,6490987632594705109214010131570720),(576,74962256311735307723489326),(577,517972787932479526),(580,108203325485551235583762470),(581,63779392733266),(582,968358592347521070),(584,463901001343385614),(585,8080637785666051260531),(586,126456051392551),(588,4026925088),(590,2213825487468602064910),(592,563016481593065532),(593,10470006845),(594,53801811172330366824841242),(595,409871001766641678),(596,1035876298645954582),(597,26391433527334),(605,16912711741),(608,66527433523256),(609,9187518998432672448654),(611,8855432564711244300430),(616,1504280895992488006),(617,11806956639300933353504),(619,66524144861216),(622,3758489632),(629,1116992773346951200),(631,87971266175022),(632,8486488680436113793171),(633,8634058129426230091926),(634,1441254145809383456),(635,1139531116342099996),(636,1085458779393343534),(637,463919145969901590),(639,9187537021628080119922),(640,58830449360938),(641,4612194984015260409898),(644,32438814507037),(645,481935193277063238),(651,129208120270962),(653,15436898419),(654,15705333875),(657,1360112928539418638),(660,87971265364001),(664,1080943079433035808),(666,4026990624),(669,1040432129304018990),(673,11806479189566281744401),(675,96723216208173269390852128),(676,36573880323514957748928556),(678,72544183235002224681017386),(688,7505115550092362133623752429551632),(689,1053962173397303322),(690,62126165450784),(691,93468018745393),(692,127005002620974),(706,569508639874070957905968783407),(712,62129386946608),(714,1085496717980688557),(716,33853944816841031007174696),(717,130872972157180921396854798),(718,1058472919313989746),(719,37783359595007339110293536),(720,2213875027614258954266),(722,74962256289190369471160367),(725,623994626214584615929455706284),(733,911161350079068966706804547616),(736,1085496716705226798),(738,1441218405239021600),(740,47834259308566),(742,8080637785668333297779),(743,517963990832963606),(748,9298240006267967332491),(750,896344759624742151614636867626),(752,1121523313090437166),(753,124808731189362),(755,134155586650226),(756,5111761502068101079089819372871712),(757,30239925518358),(761,76171182131347188388020378),(762,1657386792527921199),(767,104580127104886313314869274),(768,1085496716839960746),(769,136905641074802),(770,136905640812658),(772,684594975874670642),(773,13208904697947011956823),(774,102814471774254),(775,136354006147224),(776,842273747042017394),(777,9298276030114096889970),(781,103366643572850),(783,120409141239978),(786,9335110974215608688754),(787,91282754466637057448337422),(789,8670987630975223283758),(790,131953543487632),(791,8670866033783203774510),(794,69822329095781459772366963),(795,963870386017198219),(798,9187316318854703898670),(799,14698537099),(800,14020660535077221785692),(801,562982392168710161),(802,113809990819886),(804,8670987648569691291695),(805,594267440659900174887608541230),(807,30790016974870),(816,129207784177803),(819,222652312666118),(820,127008760922247),(821,224853617901608),(822,9150404794864540024864),(823,87971467452462),(824,124258908258418),(825,6125914168995597992823235353124911),(826,3547451),(827,129203757473838),(829,1058466323317743731),(830,303),(832,563012079788089376),(833,118210050629785),(834,1360130521329647633),(837,12684034080),(842,9334894774494520754291),(843,3383355),(844,120407261945991),(845,12415631392),(846,1032495794575179479632694444058),(848,2213825487468602114080),(849,463901001410535438),(850,846779546632380530),(851,120409074057386),(852,255041945181199821217651351566),(853,3547439),(854,1058448726903808046),(855,6491148554827686996450446789574682),(856,1121523315976249390),(857,55314997849946225621712942),(858,128658296430691),(859,1364621477110136854),(862,3547447),(863,87970997657646),(865,563008781253206042),(866,87971198984238),(868,14020088512500852293692),(869,792727003308638254),(872,32989308600346),(873,129205234262155),(874,3547457),(876,544997681010171936),(877,1135009371148189728),(878,74962256293718160435232903),(879,1085496714423746606),(880,64685206127272410330783790),(882,1135033560404377661),(883,299615645461887276137289482254),(884,71032915280008501645238386),(886,3514703),(887,1860035030454681622),(889,3449175),(890,1040432131384459310),(891,3514711),(893,720660612573700230),(894,986391135013363758),(895,118210050654353),(897,93700237342093589631852566),(898,3514715),(900,71032952232041246001872943),(901,11806425144171730042905),(903,1053875302113337370),(904,62126433886240),(905,3449191),(906,1396198901371297830),(907,9298276030114432434290),(908,1121514516997619865),(909,102814606057614),(910,1035927973074952234),(911,2974017),(912,13577366650333239574575),(913,1053944570607689742),(914,1135009373095165984),(915,11806479223651947511833),(917,100065759387671),(921,9799065646),(922,3481969),(924,932341891499909166),(925,64987548226604016281632883),(926,579425761341856577560853463086),(927,3449203),(928,8892371074009248358446),(929,12618117929805699014681),(930,120407261798446),(931,78072909275179),(932,932345739991900206),(936,7933045809333962743950),(938,846779544618819726),(939,1441214006924009504),(940,9003029041347177382002),(941,819739804778512417),(944,102816417931310),(949,9150602994481508696178),(951,9298001285247925452954),(953,702640715096104976),(954,8486322008206566809616),(960,66194370739048437453832234),(962,8855364976076176875535),(968,119857236893723),(970,103915459821614),(975,851278747340455983),(977,1085494517682487497),(978,1053958323831988271),(980,481918149437284378),(983,1040449725315334289),(984,1135035759427665981),(987,138550948626493),(990,1049437680767713326),(991,1062978719843835950),(992,704545),(993,3506223),(995,1085494517078237230),(996,68613440138141325228826670),(997,8892371076209278074926),(998,7708211984171665776226566818062434),(999,8486326530504804843567),(1001,8634058125027579084846),(1006,6899902023371278147630),(1009,8486470650642897723439),(1014,1117016964952383602),(1018,8486470663288825004182),(1020,8523413684433464639535),(1021,936862531476611143),(1022,69823804979453883109654575),(1023,824258247879999602),(1024,6862968009424483991598),(1028,71032730812578761746235438),(1030,968374537145081902),(1035,96768164454446),(1040,119854485659731),(1045,76170960693846115024601135),(1051,9298240005717674803242),(1055,136901479784494),(1057,9187514494833447780466),(1058,6936818029517639565358),(1059,828762946549137454),(1061,8523413693231168536710),(1062,1058472370632253579),(1063,1040432130646196270),(1064,932346290217500718),(1065,11142315338119512449038),(1066,1085481320052777006),(1067,136354877808745),(1068,8634062630277010899082),(1069,103366643605651),(1071,842273195205484590),(1072,118207634620554),(1073,96767157788718),(1075,1117012018828288152),(1077,1058473471284658290),(1078,100615851237521),(1079,8670811987839701573747),(1080,3383599),(1081,1441214007192444960),(1083,114363102445614),(1084,579425459663930110096673128494),(1085,1044962122311065646),(1086,103366643679386),(1087,96768164479022),(1088,1040449723772100654),(1089,70729060223369592003510319),(1090,9003065053097269018671),(1092,3383611),(1093,8080516174183534911534),(1094,828762948562378798),(1095,3481959),(1096,69823804974949733793423406),(1097,12550627462),(1098,1058473471284396146),(1099,842271545871089778),(1101,101167351930931),(1102,102816753819818),(1103,132502762119214),(1104,118209782169742),(1107,84672462856238),(1109,1360113478899384334),(1110,932338592495231022),(1111,842268247806033966),(1112,465521978879489530048764035118),(1113,70730204160225928132247598),(1114,120960977617043),(1115,8486466158039661658246),(1116,842266599142613106),(1117,8486470661086043594866),(1118,1053936882281472047),(1119,968376736503914610),(1120,2072696),(1121,1396182408629731366),(1122,10268844167),(1123,1035928530347778095),(1124,8633913987296629211182),(1126,1360149213027319846),(1127,1085468126920122414),(1128,13577920657409239015441),(1129,87971266125870),(1130,84672462807086),(1131,113809521008673),(1132,6936818045460759494702),(1133,113810192154670),(1134,1441184870067208224),(1135,1085468126852767790),(1137,6936818037214422122542),(1138,8633918497493259206703),(1139,13651153631026661310514),(1142,10537361542),(1144,3481903),(1145,84672664100910),(1146,80273946493006),(1148,1040428280677720110),(1149,13892706350),(1150,544961395582771217),(1151,6899906535768877908119),(1153,14698111110),(1154,8892389088407757897774),(1156,1058449279075696686),(1157,129205167079563),(1158,1058448728715903022),(1160,8634062628076712517679),(1161,118207768829998),(1163,16644489273),(1164,72844680538322124657705006),(1165,113810192179339),(1166,113812004143243),(1167,84122707042350),(1168,111834013960403865695830062),(1171,102815075868819),(1172,103366643826827),(1173,70730646931628243549503534),(1174,120409073827982),(1176,842267148361449518),(1178,71031291678273249297186862),(1179,100065759854639),(1180,76170997447703980284264494),(1181,932341891030114350),(1185,1017933926604423282),(1195,10537279627),(1199,102816686727315),(1201,138553096110173),(1202,129206173802669),(1203,102814606057617),(1204,131955691233424),(1206,8670811988389457387634),(1207,1040445877024571527),(1210,842273746773524594),(1212,113811735707783),(1213,120407060586646),(1217,9298154412583192723617),(1218,1040455773166624934),(1222,118209849516192),(1224,102816753819802),(1226,986406526230118514),(1229,1121511768218574962),(1233,11806479219253095694365),(1240,1053962723153674387),(1244,9298145413631751454874),(1246,127007553347719),(1248,98416425255046),(1249,101167351881842),(1253,129758144512139),(1254,1040433780785995891),(1258,113810192121991),(1260,896306371543924372040243961903),(1261,129207784136843),(1263,129207784038539),(1268,1121524412602171542),(1270,1117024664621293736),(1271,117657945710681),(1272,136349643120727),(1273,100616455323795),(1274,34154183771167204275593238),(1276,136353804386393),(1277,3481963),(1282,3416427),(1283,8634044614227690414194),(1288,986388934446628998),(1289,6863013045421294633075),(1290,102816485187731),(1291,83568722632727),(1292,131951059410991),(1294,113810661916807),(1297,1121520564580032626),(1306,8043748803866770071667),(1308,136351858401432),(1309,71032952232058840738758770),(1312,96723215973965194959642656),(1314,96723363809133159824875552),(1318,1099002566443196530),(1319,842273747041992818),(1320,1103503417425625244),(1324,842274297670320242),(1325,8670956116774760267930),(1327,1098993770350174322),(1329,1121511768487010418),(1331,1099007517198532722),(1333,120409141239986),(1334,7505387856700126030729720984199195),(1336,1015928),(1338,1040449725517127830),(1339,8338770595064497520754),(1340,8080637777418975797363),(1345,8670816494190054449266),(1349,693638465322098827),(1350,1085494518957400233),(1351,12765664862997775466522),(1353,113809789468811),(1355,113811266027566),(1360,1058466322915647623),(1361,132503232192558),(1362,109411742892167),(1365,1017933924859535474),(1366,13208413754460270772294),(1367,100617193595030),(1368,116010826260627),(1369,1121520564311597170),(1370,9335110974215340597362),(1371,1121523315976364201),(1372,1139534962821079154),(1373,8338910223695174844530),(1375,1040455772629557383),(1378,1139513522344231051),(1379,1080992019110232231),(1382,1058472370967634059),(1384,968374537346556018),(1389,6936818044912748806259),(1392,1053921485226065969),(1397,109412145545351),(1399,12282159242),(1400,6789226065828391239794),(1405,2029358041783033077782),(1407,981886983818403975),(1409,7785363769252576936051),(1410,1040449725516931207),(1412,569518312461471699435135221875),(1419,120960977551547),(1424,120960977100914),(1425,846779546565034098),(1427,6899902032168378056819),(1430,972895730301067417),(1432,1085496717980950733),(1433,103916131229846),(1434,1058466323049865370),(1435,129207382007947),(1436,127008761258150),(1437,103916399558813),(1443,623994324019996184319509495980),(1446,101167351988371),(1447,101167351947411),(1448,71032730812578762820239498),(1450,950359589014364275),(1451,100616455217266),(1453,10738679823),(1455,71032915262005098922950770),(1456,100616052646035),(1461,1441220604195176480),(1462,1441220604195110944),(1464,103911432511520),(1467,842273747645841542),(1470,1116994972370288697),(1477,114363102224523),(1481,1058460275534053515),(1485,1058460275534569670),(1490,4746653365566915461945481910894726),(1504,100616052621459),(1505,100616052621465),(1507,100616052613262),(1517,34155364385307570097881113),(1520,9298240006267967209642),(1521,136351656902713),(1523,100615851221127),(1527,968387729405624455),(1533,222104838873135),(1534,120410617757883),(1536,102816485294234),(1542,100615649910926),(1543,981904030141407378),(1550,10470162465),(1553,12618554848791562485782),(1554,1035945575932190859),(1555,118209782366265),(1556,13355924648408021327914),(1561,972895730300936330),(1562,1974396),(1570,14429642890),(1579,842273747646120104),(1582,114912857038895),(1583,1058466323049701515),(1591,101167351849095),(1593,6936818046012461760659),(1599,69823804974949733793865862),(1604,136901614297260),(1605,1139513522210095258),(1609,119860592730187),(1615,113811735658631),(1617,10470228001),(1625,103366643679389),(1650,8523413693231168536719),(1666,32989308665882),(1676,129206173704365),(1678,68723436552224),(1679,111829881547431942942285874),(1684,11806461172968749006865),(1697,1040455772226789511),(1698,2914855805465093472273),(1701,1135039057962598461),(1703,100615380738087),(1712,8634098644228005576842),(1715,1135043453861175351),(1716,109411734719758510718410799),(1718,98967926169768),(1719,108203104088588605979025455),(1720,9150639005135377129515),(1723,1058466322579603590),(1726,69521167673662056447795350),(1731,1058470170803527819),(1732,9150553451042148909206),(1736,1040432681274572938),(1738,1040432681274458250),(1739,100616052547719),(1740,1040449725315334283),(1741,120408805474451),(1742,10537345171),(1743,86321461862534),(1752,968376736571383955),(1758,932345738918305937),(1759,139100771582109),(1761,6936818045460759527558),(1765,100615851294873),(1770,11585361481450796834863),(1775,4462655056206179551408873255616652),(1777,129206576603275),(1779,85772108693537),(1781,837755302798901281),(1782,113810192146567),(1787,113809789468807),(1790,10805813264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca01cc0010fa9 0x6843a488010c5a 0x57c0b7810f0012 0xfb202ec1b511f6) (w 0x2ee029814507ba 0x122429281830702 0x208c35a881d10ae 0x1c4c47d881f1036)) (q (w 0x22b2011c02308ae 0x140d0874908a2 0xdd402e40bf8006 0x42c3a3849880bb) (w 0x17407ec7ad066e 0x1f9440f8903101e 0x1f5413d81b5017e 0x1daa081c00111f6))) (q (q (w 0x27bc26041078c7e 0x1743cb80e905ee 0x3f4407412d8c8a 0x208c42b812d020e) (w 0xe417c87e5103e 0x8c081851911f6 0xe413d853a8047 0x41e01180fd91f6)) (q (w 0x41c28e82970fa9 0x1f52083c0230002 0xc543f2412d8902 0xcc41b886cd1112) (w 0x3041d2814b04d6 0x131c316896900d6 0x236c11f809102ea 0x3540e8803d1716)))) (q (q (q (w 0x14c464873d10fe 0x68c1ab853b109e 0x41c09688fb0072 0x2a3a011c0010046) (w 0x1cfc0a7870514da 0x113c1618a0508ae 0x126412186d080d7 0x228402e81090f6e)) (q (w 0x22083c8fb01d2 0x4b631f8aef0362 0x41c45b83c10391 0x23ec16187e5140a) (w 0x8c01681030caa 0x1ce41ae41038072 0x2b1c1578630820f 0x37426582dd0966))) (q (q (w 0x5d206ec7190602 0xb9402e82fb04a2 0x2413d83f910a2 0xb432a88fb0852) (w 0xdac06e8174827b 0x240af805d09e6 0x23ec1ce80e91142 0x17609e802d025a)) (q (w 0x5d430184fd1bbd 0xac06a82d307ce 0x6d41a980c3083a 0x41c025803f07a6) (w 0x21e40038c2511a6 0x1464559805d116e 0xb432a812d027a 0x8c08188fb0072))))) (q (q (q (q (w 0x35b417d8282807f 0x18f4427887f03ea 0x244325405d8346 0x14c0f488db1716) (w 0x213c02e88c910fe 0x23ec01c802d0346 0x130a02ec023007e 0x52a061c1fb06f2)) (q (w 0x131c0ba80c106a6 0xf404889690c5a 0x14c39e88db1716 0xd5c464841d10fe) (w 0x195405988fb0bc2 0xfc02e80390346 0x9ec0af40238046 0x1760b18011007f))) (q (q (w 0x2ce00080230faa 0x58c1778c2511a5 0x8c05980dd8016 0x40e46488da8167) (w 0x2cc0d1805d0022 0x401181630faa 0x1ddc5be82be8047 0x23ec01f40b38fd6)) (q (w 0x4f65d288b2807f 0x40a0a1c51d052d 0x1ac40e410391f6 0xf043f286b5101e) (w 0x1ae17c8807116e 0x8a0a2c6570045 0x10fc03a4155831a 0x28e40ba80570322)))) (q (q (q (w 0x34408782df0036 0xfc4288009015e 0x8ec1c6837f036a 0x12410c88fb04f6) (w 0x1eb201fc27b036a 0x208c412880f0496 0x124004810f00af 0x1f94403827b036a)) (q (w 0xe40a2851b02aa 0x1d601c827b017e 0xdf43a884cf0965 0xfc428838d0162) (w 0x1d410c823b0012 0x146c0aa88fb0046 0xe413d81b50092 0x21440878724807f))) (q (q (w 0x1ac45088550012 0x51401f82f9025a 0x196447d80390046 0xec083403f8046) (w 0x12601188df0302 0x1ae09e8a070011 0x2d5c15481951209 0x2fc00488510162)) (q (w 0x23ec13d85c1036a 0xdd41b5817480eb 0x3a44508ad102be 0x1c02483b311f6) (w 0xbe428c812d00d6 0xfc47d802300ea 0x12607e803f8072 0x1ae40b85c70dc1)))))) (q (q (q (q (q (w 0x2ce403588fb00a5 0x12428e887b130a 0xe401f81a30046 0xdcc37786cc8093) (w 0x35411f838113f2 0x3cc43f80bb018a 0x33c03d880711f6 0x1f2c17081a300ea)) (q (w 0xe4011803f0092 0x37201fc0230cb2 0x401f87d500ba 0x2ce403582ee8093) (w 0x68c02e851d10f6 0x2c0b180230092 0x14e000803f0faa 0x12403a81a30205))) (q (q (w 0xfc3ea81630046 0x2bfa011c0530002 0xfe07283ad17ce 0x206c024c6810b75) (w 0x95c39887e5103e 0x208c011856b00a7 0x1ae04b818680bb 0x213446389790011)) (q (w 0xe402e81630016 0x10bc3fd405d8046 0x16455681db0636 0x206c35a881d0492) (w 0x1743f2881f1046 0x1d601184570e26 0x1fa44188049104d 0x22024c2570e62)))) (q (q (q (w 0x214c0ee87e700d6 0x14c402482a1040a 0x28641158d71039e 0x16c039807901e2) (w 0x8d4355805d00ea 0xb6c466406b8046 0x1fc03a407b8aca 0x9ac156406b80d6)) (q (w 0x228403ac7cf0212 0x1d40b0409781d2 0x16c039862680eb 0x1260248832815f) (w 0x207c40d89f904c9 0x1d406a80970177 0x8c02e80490fca 0x166a03ac8230072))) (q (q (w 0x2bc50c80b301aa 0x1aac03a805b00e6 0x17401c8049046a 0x2ae418640758046) (w 0x1ecc2f4819b02da 0xcdc03d82df05b2 0x76c15687a904d6 0x411a86ab0fca)) (q (w 0x42407280490a32 0x1d40728df713aa 0xe402e802300d6 0x1ae4768dea8093) (w 0x5a400489570f59 0x1ac3d4833700eb 0x2f1c0ae80df0212 0x8c40e816302be))))) (q (q (q (q (w 0x1ae02e80390092 0x240b38b610f4d 0x1cc03c80af0eee 0x1aac0b1881d00d6) (w 0x17401c8049046a 0x1240b189790046 0x9041f940498072 0x11c40a684a105ea)) (q (w 0x209419c8b6b16da 0x15ac2d7865700bb 0x2e4c004406b9046 0x2db41708c5d1386) (w 0x1ac32b882516d6 0x95c3ae86cd0046 0x1ee01c87e50092 0x2412380df0b35))) (q (q (w 0x16c03980790efe 0x8c01c823500f6 0xce42c980a080f7 0x15cc18d8657104a) (w 0x76c04b88b70782 0x281411a881d1036 0x1f9402480010586 0x25e011803900f6)) (q (w 0x1cc050c4110e45 0x8c03d809700b6 0x1e2447e87a080f7 0x2f9c0b68339107a) (w 0x195c01381d90d5e 0x1fc011842b1542 0x37dc3f2810913aa 0x1b34024807b01ca)))) (q (q (q (w 0xe411a867504ae 0x317468e8c34812f 0x1243f28023012e 0x12632b8048812f) (w 0x12441286c31039 0x3946fb81090fca 0x1ec01c8023012e 0x2406f88d68093)) (q (w 0x57203dc16312f2 0x1f5403d8079184a 0x402481630016 0x16441f882068093) (w 0x14442eb86190bea 0x19ac188870d0e5a 0x1cc4355873f0326 0xccc19a82f50d9a))) (q (q (w 0x159412b823508ae 0x6ca03cc2490e22 0x1c442b286ab0666 0x207a03dc249046a) (w 0x147c011800100f2 0x25e3f2856b0092 0x117c00489db1525 0x29c53387590056)) (q (w 0x87c32d8abf0582 0x1242b580230a2e 0x29c04b8822814f 0x14cc58140978072) (w 0x1e8c0908a5b166a 0x18fc1ed8aef0012 0x1244e680230c92 0x15459980bc814f))))))) (q (q (q (q (q (q (w 0xffc0ba8a39061a 0x6740ad8b9b01fe 0x2c0c55880b1086e 0x11f46cc87af0146) (w 0xe5c0f180e914ea 0x15605380490cae 0x5b45e38b6111e9 0x28c1cc87968147)) (q (w 0x15c41283390bde 0x1543f28807139a 0x25c05380490cae 0x15641184090072) (w 0x124011821f04bd 0x15604b803900aa 0x150c04bc0730efd 0x195c0048825181a))) (q (q (w 0x30d2053c63f1206 0x11143cb82f707c6 0x203c08587ad0146 0x1b5403d881f014e) (w 0x208c40e823503b6 0x8c20480010fca 0x1244e680550a3e 0xec459040a38072)) (q (w 0x76c03d40a788ce 0x1ee000881d103e 0x76c32b828f1049 0x1f9440e823500f6) (w 0x147c01180af8002 0x12605180550092 0x328a02ac3370b41 0x36f465140a3978e)))) (q (q (q (w 0x22058c163183a 0x25e40588b611236 0x124058c7d502c6 0x2ce32c80498002) (w 0x1272018c2a10061 0xee401140bd8662 0x2fba011c0490caa 0x3032024c07f01ce)) (q (w 0x166c170805b169e 0x1ec3f240bf8aca 0x37c05f823480f7 0x2cc01140bf8492) (w 0x8c00080b08047 0x13c4481848c8047 0x35448f40b181d2 0x68c0588b088167))) (q (q (w 0x8c0e380e91426 0x206c27883bc8163 0x33e00087d50046 0x14ec170807106d9) (w 0x115c38980cf1102 0x3a4058883f1046 0x1882067c0010faa 0x2cc4f8879705ee)) (q (w 0x208c46888570efe 0x248427b882081a3 0x24577810f1606 0xcdc33b88250f5a) (w 0x273426981430672 0x1f5406882970346 0x1b343fb87e50002 0x1cfc12b874f0e62))))) (q (q (q (q (w 0x207c067880708ae 0x1a442340dd8046 0x8fc12a82e10efe 0x19544128d1d16d6) (w 0x16cc23f4069907e 0x12e432a88251a3a 0x60c50980c509f6 0xe1435a84830a4a)) (q (w 0x8c3fb87e51036 0x115c38982570d9a 0x3c640e80010faa 0x1a4078851d1121) (w 0x95c36680dd107e 0x1f9440f80cf100e 0x33e01180010faa 0x17c4c68dfd0f59))) (q (q (w 0x1c442cd82e1066e 0x3a412482350aca 0x55c106807880bf 0xbdc3cb80d502da) (w 0x8d434082490faa 0x1eb434b87310aca 0xee44608711066e 0x406787e5103e)) (q (w 0x33e399853a80f3 0x11844ca8b051205 0x19c0b040dd81d2 0x1b743398b5e81e3) (w 0x3ce01185170cb6 0x272c63f85a70301 0x3c207ec517156a 0x166c11a40f1824a)))) (q (q (q (w 0x41e03383d88207 0x145c27f832516bd 0x1eb423687968217 0x1dfc40383ef1226) (w 0x1b543a788d101a2 0x117411a82570e6a 0x1f9400087d51046 0x2072087c0230fee)) (q (w 0x8d42cf86d500d2 0x18543f28655104a 0x43ea8079021e 0x5c40ab4069903e) (w 0x16411a80bb063a 0x43ea805f00a6 0x92401187f70fca 0x206c411881f00d2))) (q (q (w 0x3a406a80ba80a7 0x43ea882300a6 0xf44034405380d2 0xbdc26e405380a6) (w 0x15c202cc7971046 0x20941818b6d0e3e 0x8fc0e880590caa 0x205c40e850d109e)) (q (w 0x245af884b00ee 0x33c07280e901aa 0x8c3f283570346 0x14c03c80010faa) (w 0x1eb43c8805480b3 0x20740ed854d07de 0x92407480dd014a 0x147c03d4055903e)))))) (q (q (q (q (q (w 0x3ca02fc05900a6 0x43ea881f0cfa 0x37c07e800880d3 0xee402f806901ca) (w 0x1f94029805900aa 0x8c03c80010faa 0x1a619c809880bf 0x1a40bb8d4f0d41)) (q (w 0x1f5427f881d03b6 0x7445a8407b8a3e 0x1fdc20986a1020e 0x27a444a40bb8492) (w 0x1b3443880bb0306 0x2adc19c8b6d0426 0x92428b8a711566 0x1c7c4ec40bb8c2a))) (q (q (w 0x207404c824916da 0x1e403d880f0176 0x1f5401187f70fca 0x16412480530002) (w 0xb5a03dc05f103e 0xb840c188891baa 0x21cc0bb86a10d9a 0x207403481db0492)) (q (w 0x1ec07280df0216 0x147c02c805500be 0x1f543f2881f00a6 0x14e011800100f2) (w 0x15601184f10161 0x172202cc07d0011 0x1ccc2b3405f818a 0x1e607286be80d3)))) (q (q (q (w 0x2403389570145 0x58c6cb810f118e 0x1ee00080530faa 0x16c00882490dcd) (w 0x208c40d831d178e 0x58c01187f702d2 0x402987d50f82 0x23b4651407b80f6)) (q (w 0x58c6cb80b309de 0x60c12488aa8133 0x16c020800913e6 0x1f540b18bc3178e) (w 0x14c22e88f10002 0x2ce4368d9e8147 0x2cc04c80a31945 0x14c3ea81631b2e))) (q (q (w 0x167439140998002 0x27340d380211432 0x2f1c00480cf00b6 0x2d846e5811101aa) (w 0x1f540b18c1d02d2 0x26403d800100a6 0x104004407b903e 0xc045e18bc7169a)) (q (w 0x4bc43680748133 0x58c6cb80991946 0x2bc46c885848147 0xc0406a8bc7108e) (w 0x5a45b08dcb0222 0x1f540b180a3183a 0x14e029807b0002 0x195c029407b8cb2))))) (q (q (q (q (w 0x376476835a8177 0x37c577804b0925 0x6844818055114e 0x36c038819110fe) (w 0x3743db809b00a6 0x21fc01c81a10176 0x36e02980710322 0xbd412685990c71)) (q (w 0xcf427685ef08e2 0x209427a877f11ba 0x1d743f288230f5a 0x14c2d782570d9a) (w 0xe406a897b0f6e 0x372c36288ec81bb 0x1edc04d40f382da 0xe406e80fd81e6))) (q (q (w 0x41e2f7839881bb 0x208c41287970672 0x1c9c3cb410b8fca 0x43e3f28823104a) (w 0x49612b81218d9a 0x36c2b580bb01ba 0x112c2a4852481b7 0xe1436481d707d6)) (q (w 0x1ad440e833908e2 0x1fdc411881b104a 0xe402a88070fca 0x223c12b875d0d9a) (w 0x156011845d13f6 0x2ec02a80fd0241 0x15601c80db04ae 0x208a06dc2f30415)))) (q (q (q (w 0x14c2d787e500ba 0x195c12b875d0d9a 0x17602a80530ad6 0x1eb427a80db0a11) (w 0x2e63f286330172 0xa745fd847306ed 0x347419c863b0baa 0x2e441282710bde)) (q (w 0x76c2ba83c1078a 0x206c35a881d04fa 0x1b343f287f71046 0x223c12b875d0e9e) (w 0x115c39f845d13f6 0x17602a805d0046 0x1ac35a8d691039 0x14c3f287f7101e))) (q (q (w 0x27ec12b875d0d9a 0x2f1a035c02308ba 0x17403540b98b0a 0x3fc186405580aa) (w 0x13e40d187d480bb 0x1ae029800100e2 0x110c1e48d89073d 0xbf454685770b96)) (q (w 0x2a8c46787c70ab2 0x37c37a8b030302 0x1b7c33b82830012 0x68c4e680530046) (w 0x1bd402e89f281b7 0x2c4440873b0966 0x2a3429e889101d2 0xe40d180db0a3a)))))))) (q (q (q (q (q (q (q (w 0x14c02a802300d6 0x5c40788a1080bb 0x3c4004406b81aa 0x195c08580e90566) (w 0x1544e6806b00a6 0x190c41240b18072 0x36e32b87e50efe 0x2c602e80530162)) (q (w 0x1eb419b86570135 0x2c402980b30fca 0x36c02a8039139a 0x20a02ac05300ba) (w 0x2202ec2570d9a 0x1f5403c8b610cde 0x14a041c1630002 0x154041c08304ea))) (q (q (w 0x4546e580748163 0x1d609781630d32 0x106c0b180d50171 0x2e600087d50046) (w 0x58c0b48d971b3d 0x1f5431a800881b7 0x372c08880b90002 0x8c20d80db01aa)) (q (w 0x402a87d50162 0x1ac32b80568163 0x30746cb87c100a6 0x43ea81631946) (w 0x1ec05880550fca 0x4546e5810e80ab 0x2ec01c82570d9a 0xb8432b86da80af)))) (q (q (q (w 0x14c07484611afa 0x15c02a80230072 0x27e425487f680f7 0x240c46a80c501aa) (w 0x8fc170888d108e 0x201c05384990a6a 0x8c02a803900f6 0x1ee02b80bb0f6e)) (q (w 0x1e5c035c8c500d5 0x1f943d6877f08da 0x1ec24c82471046 0x95c36680bb0f6e) (w 0x2ca03dc0570072 0x195c09040b1807e 0x2ce01c805301e6 0x1dfc05985431869))) (q (q (w 0x1b3403d80530162 0x2ce3f2803904ae 0xb84682889b0f2d 0x13d43c8833708da) (w 0x208c3f280b30f5a 0x1ec01c82570d9a 0x240ba874480f7 0x8dc06780e501aa)) (q (w 0x14c32b80a70046 0xf844dc40b380aa 0x1a6c6ca40b993b6 0x29c28b8b310172) (w 0x15432b80570f6e 0x2bc01c805300f6 0x15402b80b30a3e 0x49202bc03900f6))))) (q (q (q (q (w 0x195c1ab80cf01aa 0xe402a807b00a6 0xc2c02e8776814f 0x5b40888d9105c2) (w 0x2c405381251b96 0x1ec02b80530cae 0xecc0c0405d8072 0x277c4e588a10b46)) (q (w 0x14c28b86e9151a 0x20ac02a89c31b2a 0x1edc011853505c2 0x14c03d865700ba) (w 0xe605380570072 0x1f540b18d9b00e9 0x328a02bc0390002 0x1f5402b8c1d00d6))) (q (q (w 0x182a02bc0010072 0x346428685cb0a7e 0x10ec1e0842f0842 0x16742d1881b03fe) (w 0x1f0c37687c100a6 0x8c3fb845d111e 0x7c0c080210142 0x44402d800901b2)) (q (w 0x3546e587ff178e 0x8c058841b02d2 0x1f5402a805702c6 0x8e01c80830002) (w 0x195c37487b70e1d 0x4240208009118e 0x1f9401f8bc3178e 0x20c0118c1d1946)))) (q (q (q (w 0x15402b816300a6 0x196400080390faa 0x1a143bf400180a6 0xe618780008047) (w 0x216201fc23f09d5 0x300419787dd16aa 0xa0400040418002 0x156144800080a7)) (q (w 0x202bc3450001 0x7dc000405d83de 0x1d60f9800080d7 0x203dc8970001) (w 0x4a400040838256 0x29e09380008143 0x2057c1230001 0x46c00040b18646))) (q (q (w 0x2e608980008167 0x205dc11f0001 0xcac00040cf864e 0x376196800081b3) (w 0x2078c3290001 0xa3400040f3865e 0x42e0f3800081fb 0x2087c1f10001)) (q (w 0x7b400041118516 0x4561a480008227 0x208dc9270001 0x24a4000411f9126) (w 0x48e4b680008243 0x2092c9750001 0x1f2400041278f4a 0x4ae45c80008253)))))) (q (q (q (q (q (w 0x2097c5f30001 0x1f7400041439446 0x53630f8000828b 0x20aac87d0001) (w 0x202400041578e36 0x59e4c8800082b3 0x20b5c89d0001 0x315c0004177908a)) (q (w 0x61662f800082f3 0x20c3c85b0001 0x29640004189949a 0x63e52f8000831b) (w 0x20c8ca630001 0x322c0004193959a 0x6ae53b8000832b 0x20d6ca830001))) (q (q (w 0x221400041b198e6 0x6fe50a80008367 0x20e3caab0001 0xd1c00041c99116) (w 0x73645780008397 0x20ebc8b10001 0x1f8c00041d994f2 0x77e6d8800083b7)) (q (w 0x20f2c8d90001 0x370c00041e792ce 0x7ae4af800083d3 0x20f6c8e30001) (w 0x32cc00041ef8ede 0x7ce341800083e3 0x20fac8e50001 0x361c00041f79106)))) (q (q (q (w 0x7ee527800083f3 0x20ffcadb0001 0x242c00042019212 0x81648680008407) (w 0x2103c62b0001 0x1d8400041498292 0x47608e80008417 0x2106cb170001)) (q (w 0x2b14000415182a2 0x84e59d8000841f 0x20b9c03902e5 0x2c8c000421f8f7e) (w 0x89e12c80008443 0x2114c9110001 0x1b4c000422d90de 0x8c65fe8000845f))) (q (q (w 0x2054c0a90001 0xfd400042338dfa 0x1360268000846f 0x211cc9190001) (w 0xac4000423b8eaa 0x90620f8000847b 0x2121cb270001 0x29ac00042458b2a)) (q (w 0x4e609c80008497 0x20a3c1470001 0x18bc000424d8d2a 0x9463128000849f) (w 0x212cc9350001 0x1834000425f876e 0x9b649c800084cb 0x2138c3bf0001))))) (q (q (q (q (w 0x64000427586a2 0x9de35680008033 0x213dc8bf0001 0x1fb4000427d8f9a) (w 0xa06600800084ff 0x2141c5cd0001 0x36fc000415382a6 0xa263538000850b)) (q (w 0x209bc1370001 0x1134000428b869a 0xa3e4988000851b 0x20cbc1970001) (w 0x85400040b5816a 0x2360468000842b 0x2149c85f0001 0x4140004297923a))) (q (q (w 0xa1e1438000820b 0x214cc3210001 0x784000429d96ee 0xa7e1bd800083c3) (w 0x2150c6110001 0x24b400042a591fe 0xab61e780008553 0x2157c4390001)) (q (w 0xa6c00042b1858e 0xaf616680008537 0x215fc5d90001 0x1a9400042c187d2) (w 0xb2e30d8000858f 0x45a000c6ff0001 0x20407540398072 0x245c29a40eb8032)))) (q (q (q (w 0x207435a8780822f 0x8e428d8298859b 0x8e603a820503f6 0x2413b81a105a9) (w 0x33c0e5835502d6 0x2840e4803b02f2 0x233c08e82390106 0x9ac166403b80ea)) (q (w 0x744278828f101a 0x1a6c55840a18076 0x11ac00281e50662 0xec08788590142) (w 0x1ad447388248143 0x28441180f304d6 0x196422b873f0cae 0x6ac30940a18076))) (q (q (w 0x28432c865701fa 0x22ca01dc03b0a32 0x9e040893b004e 0x2863eb81350fbd) (w 0x33e0e88075106d 0x56208ec9db02b1 0x47628d811d028a 0x4d608581e1051d)) (q (w 0x22d40ad814104d9 0xa045aa80ab0c8e 0x81410f82010486 0x5160538075040e) (w 0x5341e081d10635 0x207408b83310506 0x146c10a81451036 0x236c4d8846a829b))))))) (q (q (q (q (q (q (w 0xa4c0a2814d02c6 0x51610a851b014e 0x9dc134809102bd 0x93c156822710ee) (w 0x2a5c47d82170b7e 0x1d418f821f023a 0x4ec3ea40918a36 0x4f4013813b847e)) (q (w 0x51404888fb04be 0x113c1514027842a 0x5363fb83851a3e 0x1f5440d880f103a) (w 0x9c22b86f30e7e 0x8540a28091100e 0x1f4c575813c804f 0x56610a88fb04be))) (q (q (w 0x1cfc40d814d101d 0x1f540ac84570de6 0x244013881d02c6 0x9e10a8807028a) (w 0xc7c12c807d055d 0x218c479803e8123 0x6d4015867100f6 0x29c04885190c7e)) (q (w 0x23cc3cb403f804e 0x1bcc1988743032e 0x8544038457022e 0x1ee41187d5004e) (w 0xfc40d87f7070a 0xfe0538215100e 0x5740a2c9b10e65 0x24401f816311b6)))) (q (q (q (w 0x1b2a01fc027014e 0x1d404880bb0276 0x2c455d413b804e 0x940da80050a32) (w 0x1f4c10a88fb027a 0xfc09d825f1256 0x23143cb4027804e 0x1bdc08f877f0e86)) (q (w 0xe140a7807b0112 0x208c40e87f7122e 0x201c3ea881b101e 0x4ec013803f042a) (w 0x574362811e804f 0x58c14280111946 0x2260b1852880f7 0x57c0ac827708c5))) (q (q (w 0x234c004413b91f6 0x1e5c08d86c5023e 0x53c1c286f70e86 0x206c411813b0fee) (w 0xfc01381630faa 0x342013c215100e 0x85440387310e9e 0xec40f87f704ae)) (q (w 0x9c11980a7025a 0x3544fc85ce8077 0x201c08f81b5018a 0x102407580a9101e) (w 0x1dc14e403f842a 0x1de157820500fa 0x11bc29286170915 0x9d4287888f089e))))) (q (q (q (q (w 0x203c28c881d08ba 0x346403881b070a 0x34403b8271023d 0xec01f88230fee) (w 0x328a01dc027042a 0x2f1c06f803f81b6 0xec0b1801102be 0x19645f04011804e)) (q (w 0x81c10f84e10c9a 0x804140851b16aa 0x4403a8091040a 0x3ec3cb4027814e) (w 0x240bb80cd0662 0x218c03287968077 0x18fc0da803b11e6 0x111c151403b814e))) (q (q (w 0xa4c0e8878110b2 0x1f5405380410d6a 0x201c3fb8385103a 0x8540a786f71036) (w 0x195408c882480cb 0x19640cb881f0662 0x29c008861500ca 0x1f5401d8027103a)) (q (w 0xaa4223805e80cb 0x194001807d10b2 0xec01387f7070a 0x201c05387d51036) (w 0x9409e403b842a 0x97c0da82af0fa6 0x24202fc21511f6 0x42032c05f023a)))) (q (q (q (w 0x258c16840758caa 0x203c10a880700ea 0xec02f80b90212 0x126405880688123) (w 0x2ec08482c30d3a 0x207c41289630686 0x1eb404886590caa 0x203c008805f0172)) (q (w 0x112c045405f8076 0x32c06380c90752 0x142c23286ed0e0a 0x20740a786b50b92) (w 0x1f5408e844f08de 0x206c3fb8385101e 0x2074198811880d3 0x33c40f806501b2))) (q (q (w 0x85440380690cb2 0x209402f80110c2a 0x4ca032c03b00ea 0x2e44b185630946) (w 0x1c143ae80650212 0x2094067814f04ae 0x203c02f865900ea 0x51201dc0110076)) (q (w 0x29c46d815d004e 0xea013c03b02c6 0x3bc40e405f8112 0x20943fb86bf04ee) (w 0x2e408f87ad101e 0x9c09d805f0212 0x9e01d816300f6 0x1ccc09a82a502c1)))))) (q (q (q (q (q (w 0x14d417081eb046e 0x79408581e08077 0x4401d833101b2 0x7ac423403b804e) (w 0x8fc02c81d680bf 0x2bc29a84dd0662 0x17c09a82e10176 0x9c01d80af0176)) (q (w 0x2640b4403b8022 0xec0b180a300f2 0x652008c011004e 0x2843ed402780aa) (w 0xd0c29a403b8fb2 0x17e198829080b3 0x2b843bc85030ef9 0x1e243c1827d0f12))) (q (q (w 0xaec01087c680cb 0x1d610d85ca80d3 0x1df440a858b00d9 0x18b2036c8131032) (w 0x25bc0158029011e 0x6941cd80811276 0x4a401281ba8053 0x1e603e840102c2)) (q (w 0x42c046828b0cb5 0x307433640818022 0x65c40f83310102 0x2340c0825b00f2) (w 0x36203cc0110216 0x1e5406c40818426 0x128c04d408991f6 0x93432d408b904a)))) (q (q (q (w 0x4403c8215020a 0x58c2778c1c811f 0x4ac10580088123 0x1e42b4808f0133) (w 0xac0da40798022 0x234013865a8057 0x9e008807902fe 0x42c03cc5690011)) (q (w 0x23e05d80af0022 0x58c2a38c930a01 0x6040dd80250d7e 0x8fc28681d1014e) (w 0x1b34200807d0252 0x242b482b504ae 0x23414380af0176 0x26e0088027011e))) (q (q (w 0x1b3411f807b0815 0x4a431688c504ae 0x26c2b4840100fa 0x2bc05d80110012) (w 0x30a43cd407b804e 0x177403684dd02ca 0x21c4628be300f6 0x11744fd809b0c5a)) (q (w 0x744094850d047e 0x15a403e82b50802 0x23414387ad0012 0x2e405780bb011e) (w 0x9e0088027014e 0xc740a786ed05d9 0xabc1e0805b00e2 0x42c04481ff12ca))))) (q (q (q (q (w 0x1b610a810502fe 0x207203dc0710399 0x10404089630c82 0x195403682570eba) (w 0x23c044817b004e 0x4410a81050216 0x5dc11f82528083 0x23ec0da800d10fe)) (q (w 0x21fa036c0110332 0x27ec11f85dd09a2 0x53c22e84990dda 0x2a92040c1d10662) (w 0xc74040408780fa 0xd546ce816900da 0xe04043828f032e 0x96c0cc855d0a1a))) (q (q (w 0x19540c086b10716 0x440208287004e 0x434004406d8216 0x4403888f902c2) (w 0x1d7412a806480e3 0x207c22e89fb04ae 0x1262032c23f00e2 0xac19880650122)) (q (w 0x18140f6850d053e 0x1b40be81430322 0x9c32a81d1021e 0xae0088041050e) (w 0xac2b482810131 0x33a015c0410022 0x29c04787bd001a 0x1f400880270caa)))) (q (q (q (w 0x3601580bb051e 0x340c88029019d 0x10405380bb051e 0x4401386550056) (w 0xac05780bb00f2 0x4fc3ea400d8022 0x42c41180d90662 0x379a013c215020a)) (q (w 0x58c08d80d9022a 0x19643a08009004e 0x42c44f808f00f6 0x44082817f02f6) (w 0xb2a013c00d042a 0xa3c1bc83c900ea 0x1f1c03488fb073e 0x66415d855904ba))) (q (q (w 0x3e410a810b0302 0x4401386570cb2 0x2ec0954029801a 0x82c01485690012) (w 0x45a014c0270022 0xa40be81ed0662 0x24400680270cb2 0x5f401381ed00ae)) (q (w 0x8242b140298052 0x2bc004402b92c6 0x29c05c80bb0056 0x196407c80290212) (w 0x4400680270cae 0x23ec28e8ce4801b 0x42c047884f00ee 0x340d18215020a))))))))) (q (q (q (q (q (q (q (q (w 0x99400440278022 0x9c1ab812504e2 0x36008800d0346 0x4613782e30589) (w 0x12440db81d50201 0x62c25540278d46 0x1174478822a8053 0x120a020c05b0057)) (q (w 0x6e404f405784e6 0x3c11184d709ba 0x115c3898d6f0e7e 0x62c008805703aa) (w 0x199a007c2350d7a 0x230c1648279002a 0x9245fd802705d6 0x1aac008800f1156))) (q (q (w 0x15c0ee82350d7a 0x115c3898d6f074e 0x160a007c18b0906 0x8da008c3e100d6) (w 0x60200ac2ff033a 0x3cc0b3819d00ba 0x362013c2d905be 0x2cdc04180110c9a)) (q (w 0x1cc4018401180d6 0xc612b85650e22 0x2164273804b01e5 0x19615f800880af) (w 0x1eb400480b301b1 0x60c46681d10362 0x268c1708331046e 0x1a600685650e22)))) (q (q (q (w 0x3431f829d03e9 0x1c61ef81f880db 0x206c40f85bb1045 0xa9a03ac2570e62) (w 0x9842e5406f80de 0x56c00e808480ef 0x1c2c3cb407982ba 0x1b5400687d500f7)) (q (w 0x365203ec81f046a 0x5c40004081969e 0x13e02780f08003 0x207c11a86d500f5) (w 0x18dc0b0407b8faa 0x1bec004817100ce 0xa5403080f08107 0x2144e0816080c3))) (q (q (w 0x74405e4087801a 0x23614480f10113 0x8ec020c1d10081 0x246198808f81b2) (w 0x26612483fb1049 0x1eb40b78b7103e1 0x26e006881f0132 0x2663d68099103d)) (q (w 0x57204dc6550135 0x27e033816103a6 0xa54050c17f03f9 0x14059c1f50486) (w 0x34043804e817b 0x5840698936809f 0x13c00282430082 0x26c0068a19045a))))) (q (q (q (q (w 0x3404381f4809f 0x58406b8936810f 0x21c00382430086 0x326027809b001a) (w 0x39c0b080410485 0x26c50c80c9000a 0x124c41b4041801a 0x1c12181d10096)) (q (w 0x10404d8655010e 0x2840304041809e 0x10400180050486 0x106006809b009e) (w 0x13e12480910e21 0x12ec3884061903e 0x26e05c8098810f 0x10632a800d0082))) (q (q (w 0x3a42cd8249103d 0x207a050c8a100b6 0x7441558183119a 0x13407980f103de) (w 0x3264ab806702c2 0x364078811302f1 0x32450c83710662 0x32e11a86ab0daa)) (q (w 0x106c16c82e11489 0xf0a067c11101be 0x3941d681611432 0x60c3c288aa81b3) (w 0x2864412823700d2 0x2406580c905fe 0x8d436a80cf0d56 0x36400686550082)))) (q (q (q (w 0x26c020800d046a 0x30a020c00d0caa 0x20842e4406988b2 0x31428e87f90702) (w 0x24549822d0c7e 0x1040068069100e 0x23602d808c80d3 0x30e41280311039)) (q (w 0x1a2048c0910931 0x90a030c00d00c2 0x10b429e851d0af6 0x141cd8a1d00fe) (w 0x1e2a030c04100c2 0xba43d0879d1346 0x286438e4069948a 0x35c01d806902de))) (q (q (w 0x2a4c116829703a2 0x1b5400680090486 0x19540308041046a 0x3c4d187ac8077) (w 0x1b943d8850f0faa 0xa5c31b816d00a2 0x14c40048a93045a 0x8d436a80831432)) (q (w 0x10400686550076 0x13c006403b80c2 0x11a01dc03b103e 0x5bc50c81cf0052) (w 0x90c0e887d500d2 0x57432a82350daa 0x146fb807f01a6 0x10400680610076)))))) (q (q (q (q (q (w 0xee0738a348053 0x1c4440c83430f55 0x19544b1881f05a2 0x424020803b100e) (w 0xa408f80a70172 0x74406e4029801a 0x2a4c0c182d3119a 0xcc41708009046e)) (q (w 0x343888565017e 0x207c11a86ab005a 0xb408f80290082 0x22014c0410052) (w 0x3074651809f03ce 0x57400e800b050a 0x90a016c16302b6 0x16c124802b03a2))) (q (q (w 0x5cc40f816302ba 0xee006816302b6 0x231408f40418052 0x11e05c8c1d1946) (w 0x10406a80a302d1 0xa40b1804702b6 0x208c36c87d48053 0x340148041903e)) (q (w 0x146020800c809f 0x1c0f3808502ad 0x1dfc06a8a8a80c3 0x207417b809d0f2e) (w 0x7a411787f71046 0x1bb435587310662 0x8d412b85650e22 0x13c014800d029e)))) (q (q (q (w 0x9240464069903e 0x1b440f829d075e 0x2203fc00d0c7e 0x308a046c00d017e) (w 0x27606280d513f2 0x1bdc050808d1526 0xa4006814f046a 0x207c027806900fe)) (q (w 0x286402d810280d3 0x1a40728161075a 0x542034c04f001a 0x17fc03a407f856e) (w 0xb843198d95100e 0x53c26e80990e0a 0x424006824900fe 0x13c05780bb0012))) (q (q (w 0xa403480a70172 0x86400c4029903e 0x29c05d80090052 0x660278069015e) (w 0xa600c80470075 0x58c5e08bc3007d 0x6402380290077 0x872014c6590033)) (q (w 0x1af43ea8797092a 0x1c0c3ea403f846a 0x8d45f186bd0ff2 0x147425780c501ae) (w 0x8b424984e702c2 0x90c004804b0086 0x8b4004404f801a 0x89438a816080d3))))) (q (q (q (q (w 0x324c3bf841500ce 0x2440e84d71a52 0x1fdc41189170faa 0x1bb400687f90702) (w 0x8d435e86d5029e 0x1a428e8029009e 0x1d60e184a2809f 0x34a42e2800f0efe)) (q (w 0x1f5440d86b5103a 0x1b54006804f1046 0x3e0348029046a 0x74404f80230fed) (w 0x1aac00682430012 0x1eb2007c00f046a 0x8d436a8825082e 0x58404281c30cae))) (q (q (w 0x1845f1800701c2 0x1f5420387968047 0x18401188071046 0x640068029001e) (w 0x8e32b8018801f 0x13e40389f901ed 0x1dfc411824709ad 0x6400683b50cb2)) (q (w 0x23143bf407f8faa 0x209420c830b13f2 0x196441189170046 0x3c00c800d00fe) (w 0x2cdc4b28982801f 0x24029813707c2 0x3a40ad82b3004e 0x76c0c98008804f)))) (q (q (q (w 0x7ba013c00d004e 0x37c20d8b330cae 0x34004829d03d2 0x44013867a80ff) (w 0x1e5a008c01900fe 0xc2c3d682f71b96 0x91c011882507f6 0x4407283ad0efe)) (q (w 0x6432c8823001a 0xed41584027801e 0x1064198877f13f2 0x1e5c17b85350616) (w 0x195c412808b1b96 0x3432c8823004e 0x2092013c00f0032 0x13a432c88230942))) (q (q (w 0x11409b820d0662 0x11611488a10012 0x208c41281070f2d 0xcc414480d5009a) (w 0x76409b804b02c2 0x8a4022846b0926 0xd7c55785aa808b 0x219c267830d1472)) (q (w 0x31bc07f86590c1e 0x56c146845500a6 0x216423581f502c2 0x11400180e5075a) (w 0x6400682290046 0x208a022c027001e 0x129a026c7f701a2 0x1fdc40e880f1926))))))) (q (q (q (q (q (q (w 0x16c07480170702 0x60459980dc80a7 0x77c51c8a8d03fa 0x1c088806103b6) (w 0x3a4450802900a6 0x9c022851d001a 0x272003c019001e 0x22aa029c14f0dee)) (q (w 0x147442581830822 0x1fe02682350d56 0x16c03f84790115 0x1c014805302c2) (w 0x9c0228657001a 0x1092003c019001e 0x132029c23705c2 0x7c00b805307ae))) (q (q (w 0x3941d681610042 0x14740228007000a 0x1e006800f004e 0x3e066805f030d) (w 0xd8c13587750589 0xcc404780f1048e 0x8d435e86d51482 0x91c04b40178faa)) (q (w 0xa4007809102c2 0x3e003800d00d2 0x34c0128317126d 0x1c006800f1bee) (w 0x2e2c121400f8032 0x10fc0b080e10012 0x2f8c212401f80e6 0x3400f80d70052)))) (q (q (q (w 0x148a010c0070032 0x8d4355877f092a 0x58402d851d0ffa 0x1c006801f0042) (w 0x7d200fc00f0032 0x86006809f1382 0x2414b816d0f59 0x1b540068a410686)) (q (w 0xa44128021046a 0x3b40118007001e 0x10644114021803e 0x8406689f917c6) (w 0x8c00f8029104a 0x5c3fc800c8043 0x49c11884230cb2 0x147400c800d0166))) (q (q (w 0x5840398a93001e 0x158200bc0070042 0x7d4048826b048e 0x1cc54984570e7e) (w 0x5c004802902c2 0x201c01180211526 0x3c003800d003e 0x5c00180bc802f)) (q (w 0x1802007c00d001e 0x240358de307be 0x1044015401781be 0x16c03980f303a2) (w 0x5c5498161053a 0x308a00bc019001a 0x19644fc814f0dee 0x6406280e901aa))))) (q (q (q (q (w 0x3c003801700da 0x60c17082c0802f 0xa7402d82df05b2 0x3400b8a9302c2) (w 0x3c64f8007001e 0x8c0454007800e 0x29c05c80190cb2 0x1dc0c04007800e)) (q (w 0x4c40df84410aae 0x328c118805d0af2 0x270403080ad0512 0x4433d806900f2) (w 0x740058019001a 0x1c0b1815b02ba 0x1a4030804e801f 0x74005800d005a))) (q (q (w 0x1c0b1815b02ba 0x3e00780190cb2 0x2f0c004806702d1 0x7400780119782) (w 0x1c0b1815b02ba 0x1f54248881a801f 0x270407981d115de 0x34007851b0cc2)) (q (w 0x56c0ae801d00b6 0x11aa007c00702c6 0x90a00bc22903b2 0x13c06680090086) (w 0x7400c802d0cb2 0x574007801702b6 0x34003800b02c6 0x56c0ae801d0022)))) (q (q (q (w 0x1c023800702c6 0x5a46ce8008801f 0x57400e8073183a 0x460b1829702b6) (w 0x1e003800f008e 0xc2c29a87730f11 0x240d786dc801f 0x195c28b825104fe)) (q (w 0xd0401c4017800e 0x714032401981f6 0x196428b83590caa 0x944004401d800e) (w 0x7da00fc359038a 0x2e404f875b000a 0x1c0068ca302d2 0x29c577823c800b))) (q (q (w 0x6144304021800e 0x29c23080b5132a 0x31145b8822e8047 0x16c04440258016) (w 0x340b080f101e6 0x5d405b814a804f 0x4bc1d6805d0f3e 0x1544ef80c10012)) (q (w 0x5843fa80270bc6 0x1954421800b02b6 0x24c006881f0492 0x1c00e88bb0046) (w 0x2c00680250136 0x60200ec655103e 0x174004837f1a86 0x50c0e3894307aa)))))) (q (q (q (q (q (w 0x145c15e8383025e 0x1adc4664023800e 0x1e5c3ea849505d2 0x96006828903a2) (w 0x1d6c3cb89f50fa9 0x34012826b0156 0x9640f80c5014e 0x9ac3cb8bdb0fa9)) (q (w 0x201c0068249004e 0x207c053815b02c6 0x19540538023004a 0x157451d4023803a) (w 0x1745a3818106f2 0xaf413385170286 0xfc00640258a2e 0x8c01280278e56))) (q (q (w 0x1c00e88070caa 0x7e003801e803b 0x196c006800b00c6 0x2c41334023803a) (w 0x6bc15481611576 0x94413f800907ae 0x1694012c0070a2e 0x8c403801d001a)) (q (w 0x1ea00ec01d0cb6 0x30a011c00d0016 0x147c01340298492 0x1432a881f0052) (w 0x201c006801d0c2a 0x2c26e40238046 0x8c5f1800d0492 0x140d44027903e)))) (q (q (q (w 0x740118be3004e 0xba400c401d801a 0x1e5c3ea8495104a 0x7200cc007001a) (w 0x1d441240238cb2 0x2c32b8535126e 0x3400e802317c6 0x246bb81f8804f)) (q (w 0x155c59c8709033e 0x29c4a18b3106fe 0x1c28b827f001a 0x15641b08a3a8057) (w 0xac55d80550302 0x195c28b824504fe 0x285c381402b800e 0x8d435e880717c6))) (q (q (w 0x7401180270056 0x1822016c7d5001a 0x4c3cb403984d6 0x1f5432b80191046) (w 0x201c4fc802d000a 0x1600e8023004e 0x632009c1a90019 0x1c107819d0d36)) (q (w 0x98c0178094803b 0xd541bc83fd02fa 0x62428c801d0a0a 0x116c0a0817514a2) (w 0xcc402b820d02ba 0x84402588bd007a 0x92c01d80030246 0x3405380210512))))) (q (q (q (q (w 0xe003800501fa 0xa6c43881d11199 0x1d5c0c1819b0d9a 0x38c40f8009024a) (w 0x80c00680e9184e 0x5c003815301fa 0x195400b83910caa 0xf1a00bc005001a)) (q (w 0xb6405d8d61037a 0x9ec07481f5024a 0x1c00280fd001a 0xb1c0ce81ca803b) (w 0x14640d482e1031a 0x3400b801d04ea 0x5e0018007000a 0x1eb440784a3069d))) (q (q (w 0xb841b9801d8d9e 0xb6412481090172 0x34074881f047a 0x8e003882501fa) (w 0x2e4170801d1489 0x3411e82d90212 0x5c003882501fa 0x18c200ec0050006)) (q (w 0x14bc302899b181e 0x322400a818d0302 0x1464108865b04ea 0x2bbc057820303f6) (w 0x7407280df0482 0x3f400b802304ea 0xe0018007000a 0x5665180b90075)))) (q (q (q (w 0x203a001c0050006 0x258c3d68343094a 0x2bbc11e81090172 0x209407e82030042) (w 0x18a46194017800e 0x35840a381890e2e 0x49416c80bb0012 0x3413d80e903ea)) (q (w 0x1a8200ec00701fa 0x6c04a8183047e 0x7bc1bc83fd0556 0x5740a0850502ea) (w 0xf4198845b041a 0x744108804b117a 0x84144824b00ae 0x3400380fd014e))) (q (q (w 0x140018657002e 0xae401b818e8037 0x88411e81ef018a 0x2bc040402181fa) (w 0x1eb402c802105c2 0x1c13a8519104a 0x1dfa010c01d100e 0x8840e883311a8a)) (q (w 0x8405c82a108f2 0x7400d865913f2 0x195c00680a9002e 0x5400380050006) (w 0x188c44a4003800a 0x2bec13581830bce 0x145c006824913ea 0x207c3cb80c7000e)))))))) (q (q (q (q (q (w 0x6a2002c8070cb2 0xc200ac00d05d2 0x1e843ce879b0492 0x185428f8005002a) (w 0x3401a86590caa 0xc20480a90faa 0x7044f64005800e 0xe6c435859d0b86)) (q (w 0x1c413f8009137a 0x4a00ac0070a2e 0x2a40028be30cae 0x5e00380030812) (w 0x3c0d981490011 0xc5c24384850662 0x12400980330a6a 0x1c00681e3072e))) (q (q (w 0x24037800e8027 0x92c07881210172 0xcc41658015001a 0x201c01c80070a6a) (w 0x1f545f180170026 0x5400384090152 0x1f2002c003000a 0x1c00184090152)) (q (w 0x2a400280190cae 0x1600180070812 0x1400880b91945 0x19a400440038006) (w 0xaf428b80030236 0x7c0124005800e 0x292009c0150cb6 0x54009802b01ae)))) (q (q (q (w 0x262009c003000e 0x3432a800502da 0xcc40aa40158006 0x23140068711023e) (w 0x147c01440178006 0x3400a86550c2a 0x6608f8082802b 0x5b40f8401b918a)) (q (w 0x14400a881e803b 0x231408f815a802b 0xd0c6b3401f82e2 0x1b3400f8a41001e) (w 0x1eb4001800d04ae 0x1f5400180d703e6 0x23140f38018801f 0x7425d401f8006))) (q (q (w 0x1b3400f8a410662 0x3c001800d04ae 0x3e00a86570cb2 0x231408f809f03ed) (w 0x2c0018007001a 0xc74390881e802b 0x95c3988015104a 0x47a00fc81d001a)) (q (w 0x460b180111bda 0x58c32a8005003d 0x1964001800f0022 0x9ac48b864e800b) (w 0x574062804301e6 0x307405c815b00f2 0x440028013002a 0x3400781630faa))))) (q (q (q (q (w 0x195402040058006 0x5c400b400f801a 0xa009c81f0006 0x21c0064015803a) (w 0x14c419880151a96 0x3e0068013001e 0x58c08d800b0035 0x2d6a005c003001e)) (q (w 0x1fdc18e86a90172 0x2c40d8a19183a 0x58c3e087d50022 0x14001800d001e) (w 0x6400080028017 0x600181e7118a 0x3d2005c6590015 0x2e005800d0002))) (q (q (w 0x10c079826b0bd5 0x56c03c815d018a 0x1f5400880b90316 0x2c40d8c1d02c6) (w 0xc00680050002 0x146434581ac8003 0x307407f8b2d04ea 0x51c46281a7178e)) (q (w 0xbf400481810272 0x29c05c80bb05c2 0x8f416c87ff015e 0x407e80d5024a) (w 0x3000e 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h48 h55 h59 h61 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4112,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,(R u98 Z1944 98),Z2992⟩,⟨Z345,Z1262,(R u98 Z2151 98),Z3446⟩,⟨Z612,Z1430,(R Z2378 u112 112),Z3737⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,(R Z2749 u119 119),Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4138 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,Z1991,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R Z2193 u59 59),Z3536⟩,⟨(R u79 Z657 79),Z1481,Z2598,Z3803⟩,⟨Z960,(R Z1795 u97 97),Z2782,Z3939⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1184 32),Z2056,(R u128 Z3215 128)⟩,⟨(R Z509 u66 66),Z1344,(R Z2249 u48 48),Z3591⟩,⟨Z713,(R u32 Z1515 32),Z2652,Z3839⟩,⟨(R u82 Z1000 82),Z1852,Z2901,(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z316,Z1227,Z2102,Z3319⟩,⟨(R u79 Z551 79),Z1394,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u63 Z1571 63),(R Z2694 u114 114),Z3875⟩,⟨(R Z1044 u17 17),Z1898,Z2948,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4118,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1087 18),Z1958,Z2998⟩,⟨Z362,Z1268,(R u98 Z2158 98),Z3471⟩,⟨Z618,(R Z1443 u96 96),(R u63 Z2396 63),Z3763⟩,⟨Z934,(R Z1769 u33 33),Z2753,Z3917⟩⟩,⟨⟨⟨Z139,Z4154,Z139,Z139⟩,(R Z1151 u55 55),(R (R Z2008 u111 111) u119 119),Z3113⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),Z2198,Z3542⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨(R Z964 u81 81),(R u34 Z1810 34),Z2789,Z3949⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1191 32),Z2065,(R u128 Z3219 128)⟩,⟨Z528,(R Z1366 u59 59),Z2258,Z3596⟩,⟨Z721,Z1534,Z2656,Z3848⟩,⟨(R u82 Z1010 82),Z1867,(R u128 Z2905 128),Z4031⟩⟩,⟨⟨Z329,(R Z1234 u96 96),(R Z2112 u97 97),Z3327⟩,⟨(R u79 Z557 79),(R u32 Z1400 32),Z2329,Z3683⟩,⟨(R u32 Z794 32),(R u32 Z1623 32),(R Z2699 u114 114),Z3883⟩,⟨Z1052,(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),Z1973,(R Z3016 u114 114)⟩,⟨Z399,Z1280,Z2171,Z3493⟩,⟨(R u79 Z646 79),Z1452,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3786⟩,⟨(R Z940 u17 17),Z1779,Z2761,Z3924⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,Z1156,Z2014,(R Z3121 u123 123)⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z681,Z1500,Z2630,Z3826⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),Z2872,Z3956⟩⟩,⟨⟨Z281,(R u32 Z1199 32),Z2077,(R u63 Z3246 63)⟩,⟨Z542,Z1375,Z2276,Z3616⟩,⟨(R u79 Z752 79),Z1546,(R Z2671 u50 50),Z3859⟩,⟨Z1023,Z1881,Z2922,Z4038⟩⟩,⟨⟨(R u79 Z334 79),Z1242,Z2117,Z3335⟩,⟨Z568,Z1404,Z2362,Z3718⟩,⟨(R u79 Z808 79),(R (R u32 Z1630 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨Z1063,(R u34 Z1917 34),Z2969,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1119 82),(R Z1983 u55 55),Z3086⟩,⟨(R u1 Z414 1),(R Z1287 u81 81),Z2183,Z3505⟩,⟨Z651,(R Z1471 u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3795⟩,⟨Z950,Z1790,(R Z2776 u50 50),Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),Z2041,(R (R Z3199 u61 61) u64 64)⟩,⟨Z471,(R u82 Z1332 82),Z2223,Z3577⟩,⟨Z706,(R u32 Z1504 32),(R Z2644 u123 123),Z3832⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64),Z4017⟩⟩,⟨⟨(R Z299 u66 66),Z1212,Z2094,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z546,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3632⟩,⟨(R (R u79 Z772 79) u111 111),(R u63 (R u32 Z1560 32) 63),Z2680,Z3866⟩,⟨Z1037,Z1888,(R (R Z2935 u59 59) u61 61),Z4045⟩⟩,⟨⟨(R u79 Z341 79),Z1251,(R u34 Z2134 34),Z3352⟩,⟨Z597,Z1423,Z2374,Z3724⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),Z2736,Z3906⟩,⟨(R Z1070 u81 81),(R u98 Z1937 98),Z2978,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4113,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2994⟩,⟨(R u79 Z346 79),Z1264,(R u98 Z2152 98),Z3452⟩,⟨Z613,Z1440,(R Z2379 u112 112),Z3738⟩,⟨Z917,Z1752,(R (R Z2750 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4139 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,Z1997,(R u128 Z3108 128)⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),(R Z2194 u59 59),Z3538⟩,⟨(R u79 Z658 79),Z1490,Z2604,Z3805⟩,⟨Z961,(R Z1796 u97 97),Z2783,Z3943⟩⟩,⟨⟨(R u65 Z232 65),Z1186,(R Z2059 u112 112),(R u128 Z3216 128)⟩,⟨(R Z511 u66 66),Z1355,Z2252,Z3593⟩,⟨Z718,(R u32 Z1516 32),Z2653,Z3840⟩,⟨(R u82 Z1007 82),Z1854,(R u128 Z2902 128),Z4028⟩⟩,⟨⟨Z319,(R Z1230 u96 96),Z2103,Z3323⟩,⟨Z554,(R u32 Z1395 32),(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨Z777,(R u32 Z1617 32),(R Z2695 u114 114),Z3880⟩,⟨(R Z1046 u17 17),(R Z1899 u97 97),Z2958,Z4055⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,(R u18 Z1089 18),Z1965,Z3001⟩,⟨Z363,Z1273,(R u98 Z2160 98),Z3488⟩,⟨Z628,(R Z1445 u96 96),(R u63 Z2399 63),Z3765⟩,⟨Z935,(R Z1770 u33 33),Z2755,Z3918⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4155,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1153 u55 55),(R (R Z2009 u111 111) u119 119),(R u128 Z3114 128)⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2200,Z3543⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R Z966 u81 81),(R u34 Z1811 34),(R Z2804 u114 114),Z3951⟩⟩,⟨⟨(R u65 Z239 65),Z1192,Z2067,Z3222⟩,⟨Z532,(R Z1367 u59 59),Z2259,Z3613⟩,⟨Z722,Z1535,Z2664,Z3849⟩,⟨(R u82 Z1011 82),Z1868,(R Z2908 u119 119),Z4032⟩⟩,⟨⟨(R u79 Z331 79),Z1235,(R Z2114 u97 97),Z3328⟩,⟨Z558,(R u32 Z1401 32),Z2339,Z3684⟩,⟨(R (R Z799 u15 15) u48 48),(R u32 Z1627 32),Z2700,Z3884⟩,⟨Z1053,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),Z1976,(R Z3017 u114 114)⟩,⟨Z401,(R Z1282 u81 81),Z2175,Z3495⟩,⟨(R u79 Z647 79),Z1464,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3787⟩,⟨(R Z941 u17 17),Z1780,Z2762,Z3929⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,Z2017,Z3177⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z694,(R u32 Z1501 32),Z2636,Z3828⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),Z2878,Z3957⟩⟩,⟨⟨Z293,(R u32 Z1200 32),Z2080,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u79 Z543 79),Z1381,(R Z2297 u61 61),Z3617⟩,⟨(R u79 Z755 79),(R Z1548 u96 96),(R Z2673 u50 50),Z3860⟩,⟨Z1025,Z1882,Z2932,Z4040⟩⟩,⟨⟨(R u79 Z335 79),Z1245,(R u34 Z2122 34),Z3337⟩,⟨Z584,(R u32 Z1407 32),Z2363,Z3719⟩,⟨Z814,(R (R u32 Z1631 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z1064,(R u34 Z1922 34),Z2971,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4135 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),(R Z1984 u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z415 1),(R u18 Z1290 18),Z2185,Z3517⟩,⟨Z652,(R Z1473 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3799⟩,⟨Z951,Z1791,(R Z2778 u50 50),Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),Z2043,(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z484 u2 2),Z1337,Z2226,Z3578⟩,⟨Z707,Z1507,(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),Z4018⟩⟩,⟨⟨Z300,Z1214,Z2096,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨Z547,(R Z1391 u123 123),(R Z2302 u61 61),Z3635⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u63 (R u32 Z1562 32) 63),Z2681,Z3868⟩,⟨Z1038,Z1892,(R (R Z2938 u59 59) u61 61),Z4046⟩⟩,⟨⟨Z342,(R Z1256 u17 17),(R u34 Z2137 34),Z3384⟩,⟨Z604,Z1424,Z2375,Z3725⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),Z2745,Z3907⟩,⟨(R Z1071 u81 81),(R u98 Z1938 98),(R Z2989 u50 50),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z2995⟩,⟨Z349,Z1265,(R u98 Z2154 98),Z3456⟩,⟨Z615,(R Z1441 u96 96),(R Z2381 u112 112),Z3739⟩,⟨Z922,Z1763,(R Z2751 u125 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4140 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,(R (R Z2005 u111 111) u119 119),(R u128 Z3109 128)⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R Z2195 u59 59),Z3539⟩,⟨(R u79 Z659 79),(R Z1494 u95 95),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z962,(R u34 Z1801 34),Z2787,Z3944⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1187 32),(R Z2063 u112 112),(R u128 Z3217 128)⟩,⟨Z512,(R Z1363 u59 59),Z2253,Z3594⟩,⟨Z719,Z1532,Z2654,Z3841⟩,⟨(R u82 Z1008 82),Z1855,(R u128 Z2903 128),Z4029⟩⟩,⟨⟨(R Z322 u15 15),(R Z1232 u96 96),Z2106,Z3324⟩,⟨(R u79 Z555 79),Z1398,(R Z2327 u125 125),Z3665⟩,⟨(R u32 Z789 32),(R u32 Z1618 32),(R Z2696 u114 114),Z3881⟩,⟨(R Z1048 u17 17),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),(R (R Z4056 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),Z1969,(R Z3012 u114 114)⟩,⟨Z396,Z1274,(R u98 Z2161 98),Z3489⟩,⟨(R Z640 u15 15),(R Z1446 u96 96),Z2488,Z3774⟩,⟨Z936,Z1777,Z2756,Z3922⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,(R Z1154 u55 55),(R (R Z2010 u111 111) u119 119),(R u128 Z3115 128)⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),Z2205,Z3553⟩,⟨Z669,(R Z1498 u125 125),Z2623,Z3817⟩,⟨(R Z967 u81 81),(R u34 Z1815 34),(R Z2805 u114 114),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z244,(R u32 Z1196 32),Z2074,Z3223⟩,⟨(R u79 Z539 79),Z1369,(R Z2270 u112 112),Z3614⟩,⟨Z723,Z1536,Z2665,Z3854⟩,⟨(R u82 Z1012 82),(R Z1874 u33 33),Z2912,Z4033⟩⟩,⟨⟨Z332,Z1236,(R Z2115 u97 97),Z3331⟩,⟨Z562,Z1402,Z2349,Z3686⟩,⟨(R u79 Z804 79),(R (R u32 Z1628 32) u64 64),Z2710,Z3885⟩,⟨Z1057,(R u34 Z1911 34),Z2965,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R Z1979 u55 55),Z3071⟩,⟨Z402,(R Z1285 u81 81),Z2177,Z3496⟩,⟨(R u79 Z648 79),(R Z1469 u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3789⟩,⟨Z948,Z1781,Z2767,Z3930⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2021,Z3195⟩,⟨Z455,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨Z701,(R u32 Z1502 32),(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1202 32),Z2091,(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u79 Z544 79),(R Z1388 u95 95),Z2298,Z3619⟩,⟨(R u79 Z761 79),(R Z1552 u96 96),Z2678,Z3861⟩,⟨Z1027,Z1886,(R (R Z2933 u59 59) u61 61),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨Z336,Z1247,(R u34 Z2125 34),Z3339⟩,⟨Z588,(R u32 Z1412 32),Z2364,Z3721⟩,⟨(R (R Z829 u96 96) u112 112),(R (R u32 Z1632 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨Z1065,(R u98 Z1932 98),Z2972,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4136 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),Z1985,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2188,Z3521⟩,⟨Z654,Z1478,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3800⟩,⟨Z952,Z1792,(R Z2779 u50 50),Z3936⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1181 u95 95) u119 119),Z2044,(R (R Z3201 u61 61) u64 64)⟩,⟨Z491,Z1341,Z2231,Z3579⟩,⟨Z709,Z1510,(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),(R u128 Z2899 128),Z4023⟩⟩,⟨⟨Z306,Z1215,Z2097,Z3317⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),Z2320,Z3639⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u63 Z1566 63),Z2682,Z3873⟩,⟨Z1039,Z1893,Z2946,Z4048⟩⟩,⟨⟨(R u79 Z343 79),(R Z1259 u17 17),(R u98 Z2145 98),Z3417⟩,⟨Z607,Z1428,(R Z2376 u112 112),Z3733⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R Z1072 u81 81),(R u98 Z1942 98),(R Z2990 u50 50),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4115 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z2997⟩,⟨Z353,Z1267,(R u98 Z2157 98),Z3469⟩,⟨Z616,(R Z1442 u96 96),(R u63 Z2394 63),Z3756⟩,⟨Z924,Z1766,(R (R Z2752 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1141,(R Z2006 u111 111),(R u128 Z3110 128)⟩,⟨(R u65 Z441 65),(R u18 Z1306 18),(R Z2196 u59 59),Z3540⟩,⟨(R u79 Z660 79),(R (R Z1495 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨Z963,(R u34 Z1802 34),Z2788,Z3945⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1190 32),Z2064,(R u128 Z3218 128)⟩,⟨Z522,(R Z1364 u59 59),Z2257,Z3595⟩,⟨Z720,Z1533,Z2655,Z3847⟩,⟨(R u82 Z1009 82),Z1866,Z2904,Z4030⟩⟩,⟨⟨(R u79 Z328 79),(R Z1233 u96 96),Z2109,Z3325⟩,⟨(R u79 Z556 79),(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨(R u32 Z791 32),(R u32 Z1620 32),(R Z2697 u114 114),Z3882⟩,⟨Z1051,(R Z1901 u97 97),(R (R Z2960 u123 123) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4124 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),Z1971,(R Z3015 u114 114)⟩,⟨Z398,Z1277,Z2170,Z3491⟩,⟨(R u79 Z645 79),Z1447,Z2499,Z3784⟩,⟨Z937,Z1778,Z2757,Z3923⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4157,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1155 u55 55),Z2011,(R u128 Z3116 128)⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2211,Z3559⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2624,Z3823⟩,⟨(R Z969 u81 81),(R u98 Z1826 98),Z2859,Z3955⟩⟩,⟨⟨Z276,(R u32 Z1197 32),Z2076,(R Z3228 u125 125)⟩,⟨Z541,Z1370,(R Z2275 u112 112),Z3615⟩,⟨(R u79 Z751 79),Z1545,(R Z2670 u50 50),Z3858⟩,⟨Z1021,Z1880,Z2921,Z4034⟩⟩,⟨⟨Z333,Z1239,(R Z2116 u97 97),Z3333⟩,⟨Z565,Z1403,Z2361,Z3716⟩,⟨(R u79 Z805 79),(R (R u32 Z1629 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z1058,(R u34 Z1916 34),Z2966,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R Z1982 u55 55),Z3085⟩,⟨Z406,(R Z1286 u81 81),Z2179,Z3498⟩,⟨Z650,(R Z1470 u61 61),Z2525,Z3792⟩,⟨Z949,Z1789,Z2768,(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),Z2040,(R (R Z3198 u61 61) u64 64)⟩,⟨Z460,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z704,(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨(R Z298 u66 66),Z1211,Z2093,(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u79 Z545 79),(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3620⟩,⟨(R (R u79 Z771 79) u95 95),(R u63 (R u32 Z1557 32) 63),Z2679,Z3862⟩,⟨Z1032,Z1887,(R (R Z2934 u59 59) u61 61),Z4044⟩⟩,⟨⟨(R u79 Z340 79),Z1248,(R u34 Z2131 34),Z3341⟩,⟨Z590,(R u32 Z1413 32),Z2365,Z3722⟩,⟨(R u18 Z891 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z3902⟩,⟨Z1069,(R u98 Z1936 98),Z2977,(R (R Z4105 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4137 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z1988,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),(R Z2191 u59 59),Z3524⟩,⟨(R u79 Z656 79),Z1479,Z2594,Z3801⟩,⟨Z953,(R Z1794 u97 97),Z2781,Z3938⟩⟩,⟨⟨(R u65 Z227 65),Z1182,Z2047,(R u128 Z3214 128)⟩,⟨Z497,Z1343,Z2233,Z3589⟩,⟨Z712,(R u32 Z1513 32),Z2647,Z3837⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),(R u128 Z2900 128),Z4024⟩⟩,⟨⟨Z310,Z1218,Z2100,Z3318⟩,⟨(R u79 Z550 79),(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u63 Z1568 63),Z2683,Z3874⟩,⟨Z1043,Z1894,Z2947,Z4049⟩⟩,⟨⟨(R u79 Z344 79),(R Z1260 u17 17),(R u98 Z2148 98),Z3439⟩,⟨Z610,Z1429,(R Z2377 u112 112),Z3735⟩,⟨(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2748 u119 119) u125 125),(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z1074 u81 81),(R u98 Z1943 98),(R Z2991 u50 50),Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
