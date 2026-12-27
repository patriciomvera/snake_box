import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574825 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16644333688) (lf 90119) (lf 90119)) (lf 11879702695) (lf 1744981) (lf 14020102025498287898684)) (node (node (lf 3154239499) (lf 126457662455886) (lf 3154239499) (lf 3154239499)) (lf 1396146674501730326) (lf 14832836817) (lf 3359023)) (node (lf 6107127819) (lf 12617973936) (lf 59930565173291) (lf 3359079)) (node (lf 1384489) (lf 120410282221707) (lf 16175145137) (lf 13825064976))) (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (lf 16174686377) (lf 14161600663) (lf 1729453183732744304)) (node (node (lf 1204243) (lf 15704342629) (lf 1204243) (lf 1204243)) (lf 66524279119897) (lf 958565) (lf 3522871)) (node (lf 10478164998020038606868) (lf 1745097) (lf 62129722712141) (lf 3285391)) (node (lf 1400875) (lf 14832738507) (lf 133605831098546) (lf 1597464))) (node (node (node (lf 40133852274697) (lf 113262180548666) (lf 40133852274697) (lf 40133852274697)) (lf 100617462112403) (lf 1794139) (lf 3391755)) (node (node (lf 15944596496403) (lf 133056611369066) (lf 15944596496403) (lf 15944596496403)) (lf 1414163272303001626) (lf 15638257863) (lf 3342661)) (node (lf 1400995) (lf 13893165191) (lf 139104127393965) (lf 3408249)) (node (lf 129205167055019) (lf 14027448519) (lf 139104933028021) (lf 13825064988))) (node (node (node (lf 13624369291) (lf 1876163) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 51133398294557) (lf 3490079)) (node (lf 48929945346057) (lf 68723570860077) (lf 108807751456828358694338600) (lf 3227987)) (node (lf 56628003282983) (lf 15638143177) (lf 1080992568866095278) (lf 3441023)) (node (lf 15906218155) (lf 16174948553) (lf 136905641107641) (lf 1335363)))) (node (node (node (node (lf 1138823) (lf 102266258800686) (lf 1138823) (lf 1138823)) (lf 26941189365777) (lf 7852499029) (lf 139104664395965)) (node (node (lf 5301985295) (lf 136353267253326) (lf 5301985295) (lf 5301985295)) (lf 101717107859607) (lf 14765719760) (lf 3506479)) (node (lf 102264984453258) (lf 680003) (lf 1630362445917470762) (lf 3539303)) (node (lf 3825606697) (lf 129207314768011) (lf 1990771) (lf 15704342544))) (node (node (node (lf 4764917767) (lf 113261912113206) (lf 4764917767) (lf 4764917767)) (lf 63225610018867) (lf 14497136790) (lf 3227907)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 12416639157) (lf 2007269) (lf 3440955)) (node (lf 157231907782670) (lf 1876181) (lf 68727060930637) (lf 3457393)) (node (lf 32438747488267) (lf 15906611405) (lf 66528306159669) (lf 1875992))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 102816619585683) (lf 12765570287955624935450) (lf 3424531)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 15504007335) (lf 3195211)) (node (lf 1384611) (lf 5436416071) (lf 9298226494919463764140) (lf 3539321)) (node (lf 8633859947400709554314) (lf 1712209) (lf 9298276040562678857908) (lf 15704342556))) (node (node (node (lf 15944059559947) (lf 15705071722) (lf 15944059559947) (lf 15944059559947)) (lf 12416622771) (lf 68725718491165) (lf 3227941)) (node (lf 10330573028832560988180) (lf 11658900734477227950124) (lf 136904835915945) (lf 3359067)) (node (lf 56628003266567) (lf 58829979623499) (lf 70926084186161) (lf 3277185)) (node (lf 15906218125) (lf 63228026183699) (lf 136905573990584) (lf 14630469667)))) (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 14832804051) (lf 139104597278908)) (node (node (lf 113261375774858) (lf 126458467762266) (lf 113261375774858) (lf 113261375774858)) (lf 101167352037526) (lf 106994141352965631956762658) (lf 3277107)) (node (lf 981886983751221386) (lf 1728707) (lf 15906726091) (lf 3359083)) (node (lf 12416524455) (lf 1679437) (lf 1666395090623021106) (lf 16912449552))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 32439284424723) (lf 66526426767385) (lf 3350935)) (node (node (lf 5570453523) (lf 16912449637) (lf 5570453523) (lf 5570453523)) (lf 136901614297257) (lf 57731273252903) (lf 3277117)) (node (lf 157236471185422) (lf 56630151012359) (lf 139104396091627) (lf 3391859)) (node (lf 90067113590792198824411146) (lf 44535523106831) (lf 68727597867061) (lf 16241279000))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 6863008549520194945170) (lf 121510733373595) (lf 3522841)) (node (node (lf 3691175955) (lf 138555109113976) (lf 3691175955) (lf 3691175955)) (lf 103366643826858) (lf 66528037642343) (lf 3359055)) (node (lf 1482921) (lf 7047094345) (lf 1974479) (lf 3391869)) (node (lf 4094009387) (lf 62127843434513) (lf 70926621024313) (lf 16912449564))) (node (node (node (lf 13691363466) (lf 16241942642) (lf 13691363466) (lf 13691363466)) (lf 16443187381) (lf 139103053766869) (lf 3162407)) (node (lf 1946378259) (lf 139100906021045) (lf 136904835670185) (lf 3490139)) (node (lf 100617059377319) (lf 58829174300683) (lf 13577380161132188991536) (lf 229392)) (node (lf 26941189349391) (lf 16309199059) (lf 70926889558125) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 128654538260526) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 16443482325) (lf 25636634718)) (node (node (lf 44533509398537) (lf 136354072559706) (lf 44533509398537) (lf 44533509398537)) (lf 66524279136309) (lf 8929278099347788546210) (lf 3408183)) (node (lf 51129237020685) (lf 1646787) (lf 15772442795) (lf 3539307)) (node (lf 12416524425) (lf 6241787981) (lf 134156727894226) (lf 11677319192))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 92484965266054652776169490) (lf 2040025) (lf 3514795)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 1612345848116068390) (lf 3195205)) (node (lf 352291) (lf 113812943986823) (lf 130307900154029) (lf 3539315)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 136905641320629) (lf 11677319196))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 120960977617050) (lf 3359007)) (node (lf 100065692762246) (lf 1548349) (lf 66527500754985) (lf 3539279)) (node (lf 1876149) (lf 14564270279) (lf 1925295) (lf 3539325)) (node (lf 7315267629) (lf 14027448525) (lf 13872496542763149099064) (lf 12215148598))) (node (node (node (lf 43431850270727) (lf 16913031292) (lf 43431850270727) (lf 43431850270727)) (lf 31339772698647) (lf 1135028616763703500) (lf 3162411)) (node (lf 50031738724379) (lf 1135011022429913260) (lf 9150634525732254580904) (lf 3162467)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 16175177961) (lf 12214255632)) (node (lf 1360113478899384334) (lf 14698569875) (lf 68727329235005) (lf 16107462768))))) (node (node (node (node (node (lf 155655) (lf 16912449571) (lf 155655) (lf 155655)) (lf 11745452199) (lf 5973385299) (lf 14020088509751603462204)) (node (node (lf 5301723147) (lf 128656685744206) (lf 5301723147) (lf 5301723147)) (lf 1396146124410372118) (lf 1810649) (lf 3408175)) (node (lf 6107389979) (lf 1597507) (lf 59930564976683) (lf 3408231)) (node (lf 3288670247) (lf 129206375243915) (lf 132507057856721) (lf 14630469648))) (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 1080961229026328744) (lf 14497235142) (lf 3162371)) (node (node (lf 3422724115) (lf 15705350250) (lf 3422724115) (lf 3422724115)) (lf 66524279021593) (lf 1876195) (lf 3211577)) (node (lf 10478164998020038606860) (lf 1876169) (lf 62129722712109) (lf 3375473)) (node (lf 32438747504683) (lf 15906480331) (lf 2007157) (lf 13825064984))) (node (node (node (lf 11275411590) (lf 119859250413626) (lf 11275411590) (lf 11275411590)) (lf 133602945179827) (lf 51133398278219) (lf 3457297)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 1414163272302936090) (lf 15638257831) (lf 3211591)) (node (lf 1466531) (lf 15503777927) (lf 9298240007368016167116) (lf 3424633)) (node (lf 129205167022219) (lf 14027448463) (lf 9298276040563618513076) (lf 14630469660))) (node (node (node (lf 13624500363) (lf 15435874371) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 51133398229021) (lf 3522847)) (node (lf 48932092846089) (lf 68723570860061) (lf 108807751488355205353373736) (lf 3277139)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 1974385) (lf 3473791)) (node (lf 12685025453) (lf 1080978823360118984) (lf 136904835801273) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 62125695688749) (lf 6241820693) (lf 139104127525053)) (node (node (lf 113811198697611) (lf 138552290541646) (lf 113811198697611) (lf 113811198697611)) (lf 100617327796375) (lf 1859683) (lf 3522863)) (node (lf 119857170497674) (lf 811075) (lf 1630362445917274154) (lf 3178857)) (node (lf 7046832169) (lf 8634058124478226456770) (lf 1666395641519816786) (lf 16107044880))) (node (node (node (lf 4765048839) (lf 119858981978166) (lf 4765048839) (lf 4765048839)) (lf 32439150206995) (lf 14094483606) (lf 3260675)) (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 136901614297269) (lf 1892455) (lf 3473723)) (node (lf 1288081172219478030) (lf 1026937276964864194) (lf 68727060930605) (lf 3482023)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 68727329415253) (lf 15435874328))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 133603213631667) (lf 12765570287405265141786) (lf 3178773)) (node (node (lf 1677910035) (lf 138554572243056) (lf 1677910035) (lf 1677910035)) (lf 103916399583387) (lf 15503777959) (lf 3244363)) (node (lf 1417379) (lf 5973286983) (lf 9298240007367613317292) (lf 3187075)) (node (lf 8633913991695749628042) (lf 44535523155985) (lf 2039929) (lf 16107044892))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 12685058227) (lf 14832853205) (lf 3260709)) (node (lf 10330573028832560988168) (lf 12685107381) (lf 136905372803273) (lf 3391835)) (node (lf 56628540137479) (lf 58829040082955) (lf 70926084153425) (lf 3309953)) (node (lf 8707709976289488486540) (lf 12470404363979179180050) (lf 1121530463204868280) (lf 14631067738)))) (node (node (node (node (lf 1335435) (lf 11677769774) (lf 1335435) (lf 1335435)) (lf 62125695672337) (lf 16443416787) (lf 139104060407996)) (node (node (lf 113261375774854) (lf 128657491050586) (lf 113261375774854) (lf 113261375774854)) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3309875)) (node (lf 33537051025421) (lf 1859779) (lf 15906726059) (lf 3391851)) (node (lf 15637749927) (lf 5436448843) (lf 134706483716307) (lf 229400))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 1549304248486494280) (lf 3416479)) (node (node (lf 82814444134824463330082835) (lf 16913309820) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711622837) (lf 56631493189671) (lf 3350935)) (node (lf 1288081172219478030) (lf 12027628456416746422278) (lf 132507057873101) (lf 3424627)) (node (lf 90068884532266470469812234) (lf 52232104534087) (lf 112434676557187076642734132) (lf 16643981336))) (node (node (node (lf 5033517067) (lf 138550948364346) (lf 5033517067) (lf 5033517067)) (lf 8929061901273753084066) (lf 120410684874907) (lf 3375389)) (node (lf 3691175943) (lf 103366643826842) (lf 62129454243913) (lf 3408207)) (node (lf 1876137) (lf 5436416009) (lf 1974447) (lf 3416479)) (node (lf 3020251149) (lf 62127843418129) (lf 13872528070710125199448) (lf 11677319203))) (node (node (node (lf 13691617421) (lf 16643981379) (lf 13691617421) (lf 13691617421)) (lf 16443220149) (lf 139103053766861) (lf 3211559)) (node (lf 1946378251) (lf 139100906021037) (lf 9150666052579048063176) (lf 3539291)) (node (lf 100616656707719) (lf 58829979607051) (lf 13577312604388730732592) (lf 286736)) (node (lf 25841409253391) (lf 14295916691) (lf 70926889558077) (lf 15436374118)))) (node (node (node (node (lf 873787397950750854) (lf 131953073193006) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879702697) (lf 14564352199) (lf 8658067577)) (node (node (lf 10035244958226898321416) (lf 138553095848026) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 31339772715033) (lf 827491) (lf 3424567)) (node (lf 51131384569869) (lf 1679555) (lf 1062978719843958954) (lf 3178861)) (node (lf 15637881001) (lf 7315529805) (lf 134156727894194) (lf 12214255640))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 92487031301390908245950482) (lf 16711885001) (lf 3547567)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 33539064487963) (lf 1612345298024710182) (lf 3227973)) (node (lf 417827) (lf 15503794375) (lf 139104396091597) (lf 3342709)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 139104664576213) (lf 12214255644))) (node (node (node (lf 10403045515) (lf 14631329882) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 120960977551514) (lf 3408159)) (node (lf 31337759301653) (lf 33539064504349) (lf 66528037642313) (lf 3178833)) (node (lf 1026919682631073954) (lf 15638012103) (lf 1892559) (lf 3359103)) (node (lf 7315365933) (lf 14027448521) (lf 13872528070709319761976) (lf 12482723875))) (node (node (node (lf 3154255887) (lf 119860592590926) (lf 3154255887) (lf 3154255887)) (lf 30239992635415) (lf 6376087631) (lf 3195179)) (node (lf 3959644179) (lf 1548473) (lf 9150666052578913616040) (lf 3228003)) (node (lf 127005875298439) (lf 120410416455883) (lf 16175177937) (lf 12482723856)) (node (lf 1360112928808026126) (lf 16309182611) (lf 14020102025498824900700) (lf 16241279011))))) (node (node (node (node (node (lf 155659) (lf 16912769148) (lf 155659) (lf 155659)) (lf 792729753094504590) (lf 6241820755) (lf 139104664527069)) (node (node (lf 3154239495) (lf 131955220676686) (lf 3154239495) (lf 3154239495)) (lf 101717107957927) (lf 1810641) (lf 3440943)) (node (lf 120409073868947) (lf 581699) (lf 58830516477995) (lf 3424615)) (node (lf 3825541159) (lf 129207314800843) (lf 132507057660081) (lf 1875984))) (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 14497235094) (lf 3187075)) (node (node (lf 5570207763) (lf 16107044965) (lf 5570207763) (lf 5570207763)) (lf 11511025036863824265240) (lf 1908965) (lf 3359035)) (node (lf 1812127759) (lf 1745101) (lf 68726792478797) (lf 3408241)) (node (lf 58827026571307) (lf 14832771277) (lf 68727597867123) (lf 14630469656))) (node (node (node (lf 13422895238) (lf 12483076154) (lf 13422895238) (lf 13422895238)) (lf 102816485367955) (lf 12765570287955625001034) (lf 3522833)) (node (node (lf 46731190542357) (lf 138554169589866) (lf 46731190542357) (lf 46731190542357)) (lf 1414162721943142426) (lf 128108608413863) (lf 3342663)) (node (lf 1859747) (lf 8486430125394151096454) (lf 9298240007368016167084) (lf 3449251)) (node (lf 6862972516324592599178) (lf 13893198023) (lf 9150688575524852891828) (lf 1875996))) (node (node (node (lf 7453250302387237781643) (lf 15436636262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852236853) (lf 68725718605853) (lf 3178789)) (node (lf 10330428896601853558792) (lf 68723570810909) (lf 136905372803303) (lf 3539285)) (node (lf 30239724199943) (lf 1663051) (lf 70926084186217) (lf 3506559)) (node (lf 15906250925) (lf 1728595) (lf 136905574121688) (lf 13825064995)))) (node (node (node (node (lf 1335431) (lf 13087653934) (lf 1335431) (lf 1335431)) (lf 26941189333009) (lf 102762974726248130400632852) (lf 139104597410012)) (node (node (lf 95667109314694) (lf 14630559834) (lf 95667109314694) (lf 95667109314694)) (lf 101167352135846) (lf 63229100089443) (lf 3244337)) (node (lf 119859250946194) (lf 1630403) (lf 1630361895557480490) (lf 3309929)) (node (lf 7046897705) (lf 8634004080183119200394) (lf 1666395641519816754) (lf 16241278992))) (node (node (node (lf 79187223900077411688054791) (lf 12214640694) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 63225878454323) (lf 1777753) (lf 3293443)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 12416639145) (lf 57731273482311) (lf 3506491)) (node (lf 157236471218198) (lf 1630279) (lf 110016824868412175078228012) (lf 3539313)) (node (lf 58827026554891) (lf 1695823) (lf 68727329415221) (lf 15704342552))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 133602945163411) (lf 121510733439179) (lf 3375385)) (node (node (lf 1677910023) (lf 136355683172466) (lf 1677910023) (lf 1677910023)) (lf 102816351084699) (lf 1044962122311188646) (lf 3293515)) (node (lf 1482915) (lf 7047028807) (lf 1974507) (lf 3219847)) (node (lf 1417261) (lf 62127843434569) (lf 66528306077785) (lf 16241279004))) (node (node (node (lf 42333143965709) (lf 16107724912) (lf 42333143965709) (lf 42333143965709)) (lf 16443154611) (lf 14832853197) (lf 3309861)) (node (lf 10330573028832560971784) (lf 12685107373) (lf 136905372803241) (lf 3440987)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 70926083956785) (lf 3342721)) (node (lf 1433647) (lf 12470512450370236071954) (lf 136904768684216) (lf 1335397)))) (node (node (node (node (lf 1597579) (lf 15369355310) (lf 1597579) (lf 1597579)) (lf 62125695639569) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 44533509398543) (lf 131956025983066) (lf 44533509398543) (lf 44533509398543)) (lf 1515577) (lf 8634112179769926238370) (lf 3522869)) (node (lf 51129237069837) (lf 696393) (lf 130307900137643) (lf 3441003)) (node (lf 12416589993) (lf 6241755211) (lf 134706483716275) (lf 286744))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 63225610002451) (lf 1777877) (lf 3449251)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 16711622825) (lf 1612345848116297798) (lf 3547567)) (node (lf 1335331) (lf 12027736542807803314182) (lf 139104127639757) (lf 3473779)) (node (lf 102816082665643) (lf 43435743043599) (lf 139104933028083) (lf 16912449560))) (node (node (node (lf 80396297311661228071944203) (lf 13825065027) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8929043885775664726162) (lf 120960977617098) (lf 3391773)) (node (lf 12282159251) (lf 103366643761306) (lf 62129454243881) (lf 3457359)) (node (lf 1482925) (lf 7047159881) (lf 1925351) (lf 3441021)) (node (lf 7315234859) (lf 62127843385361) (lf 13872528070710125199416) (lf 11678277678))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 16980353237) (lf 3309863)) (node (lf 3959660571) (lf 16980091061) (lf 9150666052579048063144) (lf 3318163)) (node (lf 127005875314855) (lf 99739700883462732043010058) (lf 13577380161132188794928) (lf 1335312)) (node (lf 1360113478899417126) (lf 133605361361107) (lf 70926889492573) (lf 15704809578)))) (node (node (node (node (lf 1105927) (lf 133052584837166) (lf 1105927) (lf 1105927)) (lf 16174686383) (lf 14564352151) (lf 8658067569)) (node (node (lf 10035389090457605750796) (lf 15435874405) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 66524279136297) (lf 860261) (lf 3473719)) (node (lf 10478020865789331144716) (lf 1745091) (lf 1941613) (lf 3309933)) (node (lf 15637749897) (lf 7315628109) (lf 134156727763122) (lf 12482723864))) (node (node (node (lf 13745036271623) (lf 12482797626) (lf 13745036271623) (lf 13745036271623)) (lf 92487031319405306755432466) (lf 16711885013) (lf 3383707)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 33539064422427) (lf 15638257891) (lf 3260741)) (node (lf 811043) (lf 13490512007) (lf 139104396091565) (lf 3252619)) (node (lf 129204227498123) (lf 12322848423038629232654) (lf 139104664576181) (lf 12482723868))) (node (node (node (lf 11476787339) (lf 1876035) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 120410617757850) (lf 3440927)) (node (lf 48929945346069) (lf 68723570860085) (lf 66528037642281) (lf 3211601)) (node (lf 1368103) (lf 14564335817) (lf 1892527) (lf 3383707)) (node (lf 11879686315) (lf 16174948559) (lf 136905641238745) (lf 12483584058))) (node (node (node (lf 5301739535) (lf 13825253454) (lf 5301739535) (lf 5301739535)) (lf 1396146674501828646) (lf 778331) (lf 3244331)) (node (lf 6107127827) (lf 1548465) (lf 1925227) (lf 3309923)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 16175177905) (lf 548880)) (node (lf 97318524510375) (lf 133605361344659) (lf 14020102025498824900668) (lf 16241680498))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100067235512366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450033) (lf 7852433491) (lf 139104664527037)) (node (node (lf 5301723143) (lf 133054732320846) (lf 5301723143) (lf 5301723143)) (lf 101717107957911) (lf 1777873) (lf 3457327)) (node (lf 120409073868939) (lf 614467) (lf 1630362445917470794) (lf 3457383)) (node (lf 7046766631) (lf 120410416439435) (lf 1085497268139327664) (lf 15435874320))) (node (node (node (lf 4764852231) (lf 13087719478) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 118761350283414) (lf 3195139)) (node (node (lf 1812127763) (lf 16108003440) (lf 1812127763) (lf 1812127763)) (lf 11511308765289616048152) (lf 1941733) (lf 3391803)) (node (lf 6375530511) (lf 1876173) (lf 68726792478765) (lf 3441009)) (node (lf 58827831877675) (lf 15906513101) (lf 66528306159701) (lf 827416))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 12765570287955625000986) (lf 3391763)) (node (node (lf 10182981059645284720658) (lf 133057014022256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 103916399648939) (lf 15504007367) (lf 3162443)) (node (lf 10773348927599370633250) (lf 1646665) (lf 8855504637150434525356) (lf 3473785)) (node (lf 8633913991695816810658) (lf 936862535504150670) (lf 9298262528114529304756) (lf 15435874332))) (node (node (node (lf 1155085) (lf 15704342595) (lf 1155085) (lf 1155085)) (lf 93091568025198314593337364) (lf 68725718556701) (lf 3195173)) (node (lf 10330573011789929414664) (lf 68723570745373) (lf 136904835915977) (lf 3277145)) (node (lf 56628540203047) (lf 50033081294923) (lf 62129722695761) (lf 3539327)) (node (lf 15906349229) (lf 63228026200147) (lf 136905574121656) (lf 13825761358)))) (node (node (node (node (lf 1597575) (lf 113261375242286) (lf 1597575) (lf 1597575)) (lf 62125695688745) (lf 14564368595) (lf 139104597409980)) (node (node (lf 113259295359110) (lf 15369715802) (lf 113259295359110) (lf 113259295359110)) (lf 101167352135830) (lf 106993846205060452603936802) (lf 3162419)) (node (lf 119859250946186) (lf 1663171) (lf 15906726115) (lf 3342697)) (node (lf 11879653543) (lf 8634058123378647646346) (lf 1666395641519685682) (lf 16643981328))) (node (node (node (lf 10134610055) (lf 15369420854) (lf 10134610055) (lf 10134610055)) (lf 63225475784723) (lf 66526426865689) (lf 3326211)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 16711622839) (lf 57731273482279) (lf 3522875)) (node (lf 157236471218190) (lf 56630151028807) (lf 110016824881924623227781164) (lf 3359091)) (node (lf 58827831861259) (lf 44535523139655) (lf 68727597867093) (lf 16107044888))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 133603213598867) (lf 121510733439131) (lf 3424537)) (node (node (lf 3691192343) (lf 138554706460786) (lf 3691192343) (lf 3691192343)) (lf 846779546229620890) (lf 1908841) (lf 3342667)) (node (lf 1417385) (lf 5973352521) (lf 1974503) (lf 3375485)) (node (lf 3288703019) (lf 44535523123217) (lf 70926621024345) (lf 16643981340))) (node (node (node (lf 112711552835723) (lf 16241279043) (lf 112711552835723) (lf 112711552835723)) (lf 12685090997) (lf 16980353243) (lf 3326245)) (node (lf 1269787) (lf 16980091067) (lf 132506789159081) (lf 3473755)) (node (lf 88859811120682653817520134) (lf 50033081278475) (lf 13577380161132188991568) (lf 196624)) (node (lf 26941189349415) (lf 14698586323) (lf 2072701) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 1335443) (lf 1335443)) (lf 11215841098488869093392) (lf 16443449557) (lf 1056863)) (node (node (lf 44531361882121) (lf 133055537627226) (lf 44531361882121) (lf 44531361882121)) (lf 31339772813337) (lf 8929260084949279064226) (lf 3359031)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 15772442827) (lf 3457387)) (node (lf 15637815465) (lf 7315497035) (lf 134706483585203) (lf 1335320))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 63225878437907) (lf 1777865) (lf 3482023)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 1116994424628740264) (lf 1612345848116297766) (lf 3178821)) (node (lf 319523) (lf 13893181639) (lf 139104127639725) (lf 3506547)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 136905641320661) (lf 1335324))) (node (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3522845)) (node (lf 12282159239) (lf 102816283967642) (lf 66527500755017) (lf 3490127)) (node (lf 1876141) (lf 14027399367) (lf 1925327) (lf 3473789)) (node (lf 4094042157) (lf 12396716465226540220488) (lf 13872528070710125068344) (lf 12214255651))) (node (node (node (lf 1140973575) (lf 16912449603) (lf 1140973575) (lf 1140973575)) (lf 31339772796967) (lf 16980353229) (lf 3326247)) (node (lf 6107144219) (lf 16980091053) (lf 8855486620552901755048) (lf 3514795)) (node (lf 100617059360903) (lf 99740291179273090748661770) (lf 13577380161131920359472) (lf 11677319184)) (node (lf 1360113478899417102) (lf 16309248211) (lf 70926889492541) (lf 16107044899)))) (node (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (lf 16174686381) (lf 14564253847) (lf 8658034801)) (node (node (lf 10035389090457605750792) (lf 15436914790) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 66524279136281) (lf 893029) (lf 3506487)) (node (lf 10478164980977407000588) (lf 1679561) (lf 68727060930667) (lf 3342701)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 1099011914909499570) (lf 548888))) (node (node (node (lf 22541666230281) (lf 13087752250) (lf 22541666230281) (lf 22541666230281)) (lf 102816619602099) (lf 16711885001) (lf 3424519)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 1414163272303001642) (lf 128108608643271) (lf 3293509)) (node (lf 1368227) (lf 15503843527) (lf 132507057627309) (lf 3375481)) (node (lf 102816082649227) (lf 114912858300615) (lf 139104933028053) (lf 1597468))) (node (node (node (lf 11476885643) (lf 1597541) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 1810525) (lf 3473695)) (node (lf 31337759301641) (lf 33539064438813) (lf 108807456308923179341512744) (lf 3162451)) (node (lf 30239724216359) (lf 15638077641) (lf 1695919) (lf 3408255)) (node (lf 12684992683) (lf 16174948557) (lf 136905641238713) (lf 1597475))) (node (node (node (lf 43433863553039) (lf 15369617486) (lf 43433863553039) (lf 43433863553039)) (lf 1396146674501828630) (lf 778319) (lf 3309867)) (node (lf 3959644171) (lf 1515697) (lf 59930565173323) (lf 3342691)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 16175145169) (lf 1597456)) (node (lf 11879702699) (lf 8929206032956583854226) (lf 14020102025498824769596) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14b2469c3f70845 0xc2c25a452d893e 0x4f425b48d5860a 0xd7419548d7826e) (w 0x236e03d81f691b3 0x1962380c75d0e01 0x1d1434248dd8eba 0x238607782d291bf)) (q (w 0x1c9a471c7450e85 0x1d223a1c7430e8a 0x239633185d70c76 0x174a340c75d0d01) (w 0x1d6c30c48e789a2 0x1d743ad48e98c7a 0x23b63ae86a491d7 0x51c35f86f50cd9))) (q (q (w 0x18dc38348ef862e 0xa3a479c4bb11e3 0x23ac39f48f58322 0x115247bc61911d7) (w 0xfdc22a48f9870a 0x23661cf88d891f7 0x1d6c47ec75d0e45 0x240605d85a091ff)) (q (w 0x7d2481c63b0cc5 0x68416a490582ce 0x24263408722920f 0x18e4485c7650c31) (w 0x1cac32f490d8cc2 0x574149490f8d0e 0x244e081812e9223 0x1e1a48ac1ab03ed)))) (q (q (q (w 0x93c00d4917867e 0x1d2c34749198286 0x1a3e0a3823b0cca 0x17f248dc2710b91) (w 0x247630d85b105ba 0x83e10784dd0ae1 0x247e1ab835d0851 0x24862ed87430ae1)) (q (w 0x248e30d851f09a2 0x4ba492c4cb0851 0xb644704927921e 0x24a6134825091c3) (w 0x24ae0ef81e10c1d 0x1d3a496c68503f1 0x1cac36a492f8c7a 0x1b5a499c7631263))) (q (q (w 0x24d634486d78dee 0xa0449bc6350d35 0x1ba63ae86e89273 0x1a9a49dc6390d59) (w 0x24fe32d893d8ea6 0x6a49dc93b0de1 0x1d3a3f5c85b0fd6 0x21e400d49418dd2)) (q (w 0x1f7400d4943900a 0x18c436047dd907e 0x251e3b08618928b 0x11d419549498c6a) (w 0xdec22d494b88ee 0x18dc343494d88e6 0xa024a8c1f9129f 0x440864953852a))))) (q (q (q (q (w 0xf64195410d821e 0x5400c8108821f 0x1fbe3f7801a92ab 0x255e187831108a9) (w 0xb024acc75d0d2d 0x2394094495b844a 0x257631c869e91cb 0x18324afc6610502)) (q (w 0x19624b0c4a70952 0x197232cc57711fa 0x18ec3964963926e 0x257414149658aee) (w 0x6a4aec2330cc2 0x1d8a3ecc8270fb2 0x186434389678e56 0x1a2a4b4c1f90d0f))) (q (q (w 0x11cc195496b8c76 0x25be3a9875092db 0x56a4b8c6390cc1 0x1d3433349738326) (w 0x56a4bac1470d46 0x22cc40288210432 0x7e431c868892ef 0x86c41046398cc2)) (q (w 0x1adc18b497792ee 0x129c254860e92f3 0x22cc402815a92f7 0x51c318866e900b) (w 0x19be1c3845a8c63 0x17a24bec0b908b1 0x774168497f8b6a 0x25ca4c0c2ed0602)))) (q (q (q (w 0x17a42f684a90b72 0x12a42cd4973827e 0x261617782d29307 0xa4a4c3c3f90849) (w 0x10aa4c4c13f0286 0xc024c5c30d0622 0x24f434c498d843a 0x264614182c1131f)) (q (w 0x1b424c9c5b50b35 0x1d743684995925e 0x26663a986ea932f 0x232a4cdc9630251) (w 0x17924cec821043a 0x24c432f499f8b6a 0x4a24d1c3bb1343 0x237c34d46398c72))) (q (q (w 0x1ed430e87ae91bf 0x269e21c85ec934b 0x26a640789a30261 0x11524d5c47f101d) (w 0x11f444c49ad870e 0x26c626884b8935f 0x6a4d9c47f1111 0x6a3eac7d5101a)) (q (w 0x6a4c4c98b1312 0x16623f3c8570fce 0x4c24dac4a30952 0x5fa4dbc1f9121e) (w 0x3d43e349b9827e 0x1bdc3b249bb9092 0x243409846618cc2 0xbac11f82d08ecb)))))) (q (q (q (q (q (w 0x129425485e6937b 0x1ca631b8728937f 0x270625383a70a95 0x1cfc388c75d0e21) (w 0xb8c0d582c29387 0x53c0aa82b6938b 0x1cce3a28732938f 0x1d7439746a98d52)) (q (w 0x272e31d87389393 0x1a624e6c9c90e45 0xb424e7c7310ea6 0xb644e8c1a1044a) (w 0x1cbe497872e93a7 0x9bc169492f8bfe 0x25bc3a049d584d2 0x7ea4ebc5d50bf6))) (q (q (w 0x1d2c31148df91be 0x51c003866513b3 0x27760d281ad13b7 0x1cfa398c7530e61) (w 0x188c00349df9392 0x25bc39246238c4a 0x27862d2858e8c4b 0x1a0a49cc29f1271)) (q (w 0x279635389e38ea6 0x8844f3c2f90601 0x27ae0a7815113d3 0x27b642881ab103d) (w 0x1aba4f7c2330589 0xb8c3e1463b8c76 0x27c60b384ba8d5f 0x125e0a284a3092d)))) (q (q (q (w 0x1a72476c8ed0e9d 0x14742fe49f38c6e 0x27de4e7858e93eb 0x176a4fcc90903f1) (w 0x23f436849fb89a2 0x23f62d1860c8da3 0x1154238c47112d9 0x27f620b85c492db)) (q (w 0xa7c067899b04fd 0x27fe13686109337 0x28062c5851d11f9 0x1c5a501c10508b1) (w 0x281e3558a058e56 0x282630982730c19 0x17124f9c9f30e0d 0x282e309860d04e6))) (q (q (w 0x142a506c2330581 0x1d4c3894a0f8356 0x1422509c6991423 0xc02503c2c3140e) (w 0x16142a34a15855a 0x285e246850c8b0b 0x7da50cc63b057d 0x278c38949099212)) (q (w 0x278e20c86128e27 0x286e187831108b9 0x1adc36fc74b0dbd 0x1b1e3a586c6943b) (w 0x287e18b83750d6e 0x1222510c5a51115 0xbbc3084a2387ba 0x27ee30b89fa944b))))) (q (q (q (q (w 0xa3a513c51f0c01 0x10d41954a29844a 0x28ae2158425066e 0x28b621b83370851) (w 0x15d2517c3f708b9 0x120c2124a318a3e 0x28d63a287049467 0xcaa47ac8f51371)) (q (w 0xe42154a3788da 0x10541954a39806a 0xc401c83c69477 0x1a844e58590947b) (w 0x28fe01c84289397 0x1162520c0b50849 0xd642124a339466 0x12dc28085709487))) (q (q (w 0x10dc1954a4583ea 0xd042154a47886a 0xe7c1ab832a9493 0xcaa525c4890852) (w 0x277c2eb4a4d887e 0x29461128292949f 0x163a529ca470911 0x29562d285d713be)) (q (w 0x171a52bc4110655 0x29662f285ed04e2 0x15c40fa84af0a11 0x18dc39186830e2e) (w 0x1a9c355863d0c66 0xb8c28f82c30d4a 0x28da319c1ab0c2e 0x263c13f46a588d6)))) (q (q (q (w 0x263e1df84228d4f 0x1c8a500ca010a0d 0x168c2f24a3792b2 0x1d3c2b885fb099e) (w 0x291252dc6170e46 0x18dc39186850e0e 0x1a6c34e863d0c6a 0xa7c26882810d2e)) (q (w 0x13da31ac1670c2e 0x18de2f285e90336 0x142a31ec2110c69 0xf6c0874697940a) (w 0x1a2e4b2868a821f 0x6a4b2c8f50525 0x108a3cbc7a10f2e 0xf042114a458822))) (q (q (w 0x27bc11986a694bb 0x1c4ec86b68d4f 0x10401e86b7862e 0x3a407580c50182) (w 0x15742ac849493b3 0x89c11889da93df 0x182413985c894bf 0x5260a4801a94c3)) (q (w 0x2962531c3e10655 0x281a532c5e50952 0x92c1494a078356 0x29a612582d694cf) (w 0x544154817f0519 0x29ae17682d482ff 0xcac536c4170c19 0xb02537c3df0af6))))))) (q (q (q (q (q (q (w 0x13c42f24a718c76 0x1256251849494e7 0x116a53ac3f70849 0x166253bc47306fe) (w 0xfd422c8a798832 0x29f6237861094f7 0x29fe278843b0bc9 0x2a062f2819b0bd1)) (q (w 0x1de2521ca430855 0x2a164038a8380f6 0x2a1e22e83a108b1 0x2ec544c2c90211) (w 0x2a3612585a09517 0x4ba547c7530cb5 0x175a548c2c1127e 0x1694549c61911d6))) (q (q (w 0x2a5e4cc875e952b 0x3aa54cc619088a 0x1ada54dc03f0546 0x109254ec36706de) (w 0x1841c64a9f8872 0x4c2550c45908aa 0x1712551c27f12c6 0x1522552c26d0b2e)) (q (w 0x147c28345498752 0x2aa6081812c954f 0x2aa4547ca8f0dd5 0x2932555c1030892) (w 0xf7c5314a4d887a 0xdb407b844894c7 0x2abe17f85ec955b 0x1cac3774ab18b02)))) (q (q (q (w 0x143422287178e2e 0x9cc1684ab386da 0x3d40964ab584da 0x1864330812e956f) (w 0x162c37b87368cc3 0x92c2cd4ab98de2 0x2af6112859c9577 0x1a6e13f89490d35)) (q (w 0x4b24a4c5a31579 0x258c13f4abd921a 0x206c298882092c7 0x29a255fc61f0c36) (w 0x63c4dc4ac18386 0x2b163af86189587 0x1d463a887530ebd 0x2b262fd8ac78c32))) (q (q (w 0x17f2360c6c1062d 0x259c3834acb8e9e 0x206c26884b50c32 0x259e1e484888e0f) (w 0x1662566c5830bc9 0x2b4620b8acf8a1e 0x1d443004ad38846 0x18ec3b347518c32)) (q (w 0x2b5e30c82c515ab 0x20342ab834515a5 0x2b663a1856e95a7 0x1ad43504adb91ce) (w 0x2b7617187b88d43 0x109256fc2e30ea1 0x2b4401bc423006e 0xb444044ad195a6))))) (q (q (q (q (w 0x2b42569c2d905c6 0xd142114ad18aaa 0x10b42114ae1806e 0x2b9615885ec95c7) (w 0x1222573c4390c6d 0x10b42444ae98872 0x9b457485c895d7 0xea41d38acf102a)) (q (w 0x2054406832b0a6a 0x23dc4734acf95a2 0x2bb601a89b895a3 0x1682577c28d051e) (w 0x2bb2567cacf0a1e 0x2bb6146828f02a2 0x14ce29983f10655 0x2bc61d483a70911))) (q (q (w 0xfc421c8af38656 0x2bd640a880d159e 0x176a566cacd0911 0xf443bb4af791ee) (w 0x1d74391856f15f3 0x204423d86190eb6 0x203c40f84d107ee 0x2afc567851d0aae)) (q (w 0x23fc30c4abf903e 0x2bd455f881a91ff 0x203440a8533102e 0x134425a4533959e) (w 0x2b3e156828c957f 0xc5a299c5550a65 0x13942f246bb8d76 0x2bee20985e495eb)))) (q (q (q (w 0x2bf6403829f0f31 0x183257fc2af0521 0x155c5704b018b6a 0x2c1640684391607) (w 0x2c02583c1030589 0x205430e88211296 0x11b422a4b09901a 0x2c364088b0b86fe)) (q (w 0x1122587c19309ed 0x1afc18b4b118206 0x2c4e23e86188d7f 0xa7c58988eb0bb5) (w 0x168c245859891d7 0x1cfc38288e7096a 0x1d6c3b0875d0e8a 0x172258ac4d10c3e))) (q (q (w 0x2c5e2cc85a104da 0x207c30f8b150c31 0x19da58ac8171036 0xa8c0b68317128a) (w 0x239c2ed84b70b5e 0x1d743a2873f0e0a 0x23ac589875b0ec2 0x187c40987d31016)) (q (w 0x2c5c245881f09a2 0xcbc19888150bde 0x205c40d847b162a 0x2b842168799161a) (w 0xcac1c88557101e 0x19de5828815101a 0x11ec21688f70ba5 0x168c2ab880f15c2)))))) (q (q (q (q (q (w 0x2034299894b0c1a 0x207c268861f102a 0x208440b881b160a 0xdfc4b647058cee) (w 0x1d6c38288108eb7 0x203419586771042 0x61c2714677902a 0x19da0c3c4b50976)) (q (w 0x10e457046778a9a 0x1d6e07b87b88e0b 0x1bc23aeca1d062d 0x41c22e46f18dee) (w 0x1d8656a86188def 0x205a475cad11035 0x23ac40b47078e0e 0x23de4068b0291d7))) (q (q (w 0x19de47b84350ced 0xa3247bc43515c1 0x1d84160494582ba 0x205c55f881a8ec3) (w 0x2b5623a860c943b 0x111a581c2d90601 0x183254bc619152e 0xcfc2114b059296)) (q (w 0x19de2aa8676961b 0x1d92589c15d096d 0xabc4034b1580fa 0x24ce49986189633) (w 0x3dc2234b1b876e 0x1d7c3a986eb163b 0x1bae3dc845f0c32 0x3dc3afc07d025d)))) (q (q (q (w 0x1d9c35a86630f72 0x11ec331c6190eee 0xeea590c811163f 0x1cac21486d5065a) (w 0x18643b287630192 0xf243bb86d580fa 0x2c844074b238912 0x268c0974b218aae)) (q (w 0xfdc59049a380fa 0x187c40f4b218cee 0x206c5908b099612 0x17a2299c5330a9a) (w 0xc4c24b4b21855e 0x12560a28494892f 0x5f212bc14304ad 0x12a42e2417d827e))) (q (q (w 0x171e25485c68b8b 0x95224cc1450931 0xc441ff42558286 0x7160a081c487ff) (w 0x7220e3c141038d 0xc341a241c98282 0x170e25485c2868b 0x942129c14304a5)) (q (w 0x12a448d42518286 0x172625485c89237 0xe3a0e5c1410395 0x129c2a3438f861e) (w 0xe36187838c8a8f 0x23621c5c30f0715 0x129427a48d9861e 0x13ce25284f289eb))))) (q (q (q (q (w 0x13ea27bc4a509ed 0x129c2a544fb894a 0x150e25385428a97 0x13e22a2c4a70a89) (w 0x50c49444f9894a 0x27f625489fc9253 0x2a924f7c14513dd 0x10645304aa58952)) (q (w 0x239e30f88e694c3 0xcd226fc49d09bd 0xc1c1bc4335860a 0xdde183837686f3) (w 0x6ca1bac30706e9 0x127427041b38272 0x138e24e84e289c3 0x8f22d9c4a10b65))) (q (q (w 0x4ec11d423d8276 0x8e609d82388477 0x14ba0b6c13702d9 0xc241f5452f893e) (w 0xfb618483ec87d7 0x5ba0d8c1390361 0xc14199416f826e 0x124609e84908667)) (q (w 0x124a247c13d091d 0x129c2c24493827a 0x2aa623e8aa88b0b 0x1a3a107c61f041d) (w 0x5340bf468f8276 0x28ae4c58a2a82ff 0x2a724eec13913b9 0x12045374a9d860e)))) (q (q (q (w 0x268e23f89a28903 0x1a4d4c9ab1351 0x18bc003462d8c5a 0x189e31380068c5f) (w 0x1a314c629000d 0x18fc01640078c56 0x1563208054805b 0x2ca315c6470165)) (q (w 0x19940a340b38c92 0x190633381468c7f 0x51a323c669028d 0x19b40a346498cd6) (w 0x99e34a8266828f 0xc5a332c6b9062d 0x1b9420643178d7a 0x199e3b38618881b))) (q (q (w 0x188230cc7630c31 0x1dac31046698ed2 0x18863b686208cd7 0x15232ac7530ca9) (w 0x1d4c31540558ea6 0x193e3a2864e8c57 0x2ca016c7450059 0x1cac32140b38e8a)) (q (w 0x191635a86448c87 0x195a328c6b50ca1 0x1ad413346578d6a 0x19b63a586f884cf) (w 0x19e2338c74b0ce1 0x1d3433d46798e96 0x1a563a686c88cf7 0x1902313c74d0c4d)))))))) (q (q (q (q (q (q (q (w 0x1d3433246418e9a 0x1ad639e86fa8ccb 0x18a235cc73d0dc1 0x1cf432346298e7a) (w 0x1aee39e86ba8c8f 0x1922003c721000d 0x1c8418b46498e42 0x1af637a86cc862f)) (q (w 0x1afa316c6f50c59 0x1acc31746bf8dea 0x4fe09f801a8c5f 0x6a0a6c14d0035) (w 0x4d400d4145828a 0x5060a0801a826b 0x6a0a1c1430035 0x1f8400d414b8296))) (q (q (w 0x1b263f6801a8d67 0x6a366c7f30035 0x1fe400d46e18ffa 0x1bd63db801a8dcb) (w 0x6a37cc8010035 0x1dd400d46fb8fea 0x36006815a8037 0x56a009c01302b5)) (q (w 0x1f8c0ad4017802e 0x1246185849082b7 0x124a247c30b091d 0x126c24844938616) (w 0x123e24d848e8923 0x1fba249c49b0925 0xc4c24a472190c2 0x126625184988e57)))) (q (q (q (w 0x2a9239ec4a313dd 0x12a453047458826 0x51618981448e97 0x1aca09ac7df0269) (w 0x217c36443038606 0x56e430815a8d67 0x1b322c2c3a70b09 0x21c437046c990ca)) (q (w 0x1b8643686e48d9b 0x1be2372c7bf0de9 0x21a437d46f590ea 0x6e3bf801a8df3) (w 0x120237dc47d1555 0xe84244448187c2 0x108c1e08ae08e9b 0x166420b84190912))) (q (q (w 0x1d4e299880d092a 0x147428f8b051041 0x205440684d10ade 0x17923b1c5331032) (w 0xfc43a947678afe 0x1d4e40688150656 0x24a2369c9990da5 0x2dc2124769850e)) (q (w 0x1db623287b88ed7 0x1dd6009800d0285 0xf241ef87631035 0x203424a85988ec7) (w 0x1bac244477f8a66 0x11f430c87290ec6 0x33c34d46eb87ca 0x203a3b1c80715fa))))) (q (q (q (q (w 0x1d41b2836d078e 0x2024081812f0896 0x25c437887630496 0x1e6423e82251216) (w 0x166c375841b090e 0x14cc40c880d092a 0xf9440b88110ea6 0x3e43dc46eb8efe)) (q (w 0x207a3b1c45f088e 0xdb454c46eb8dd6 0x117c2a8880f0f6f 0x203a3dfc3df0912) (w 0xf943df847b0aa2 0x20643a988150c6e 0x1bac3bf84390a66 0x14ec58246eb9022))) (q (q (w 0x186c30f88211036 0x2a8a3bfc815101a 0x201c40780cf00fa 0xabc2a887770f32) (w 0x17a414a8617044a 0x18dc2cd877f103e 0x14cc4068495102a 0x1d4c375877f103e)) (q (w 0x1bac3bf881f0872 0x2c7c40746eb8ea6 0x2c5c23b848907b2 0x23ba3bfc325102a) (w 0xf6457047bf869e 0x12543bf47df8912 0x1dfe2998753101a 0x1f861ef83d90ac1)))) (q (q (q (w 0xf64475847b101d 0x11f447547e387be 0x161a3f6c42d1022 0x1cfc2e984cf05fa) (w 0x1544407847b11d2 0x1f8c3f6853b0c26 0x125440a8b1708ee 0x14cc3a98325101a)) (q (w 0x1dfc216881f0b46 0x23ba3bfc8110dd6 0x23a23f1c4d709b2 0x20443f7c74f08fa) (w 0x161c2ef83008fe7 0x147c16c881b1562 0xe943f985fb0bfe 0x168c40c845f0752))) (q (q (w 0x1bac3bf85b51042 0x20343ef87530a66 0x1dfe3bf84390ea6 0x1f7e22f8add0bfd) (w 0x5543f9c05f0391 0x1d2c2e482d305a2 0x2e44b247f59296 0x17c08547f98016)) (q (w 0x77c0e447fd85a6 0x2f4400c2d705a6 0x20543fa485f8022 0xcb41e347f5901a) (w 0x20243f787de90c3 0x20344a588210fea 0x14cc4088325102a 0x12223f7c5970b46)))))) (q (q (q (q (q (w 0x14cc3f787e18fc2 0x1fbe3a986eb0efe 0x26642ff88e1088d 0x20444748ac50e9e) (w 0x11f422f882107ca 0x11f43b147f59022 0x20243ef874f0dd2 0x20841f288110fea)) (q (w 0x1f7e47f85748ec7 0x1fbc2da87630fc1 0x165c2d185330ea6 0x2bf23b1c6eb0efe) (w 0x1cfc2eb8295051e 0x203c23d841d11d2 0x1fb421688110aa2 0x1d8c40f877f0b2e))) (q (q (w 0xa3a3bfc6eb0b46 0x10e43bf47e1883a 0x1f454847638ec6 0xbbc40788090206) (w 0x1ddc112855105b2 0x11dc29d85a10c26 0x186c30f88211036 0x1d4c4068495103e)) (q (w 0x1c123bfc6170a66 0x206c40687ed8aa2 0x1dfc2da88210c3a 0x1fbe547812e8eff) (w 0x40c1b6807d0896 0x1544177880f1012 0x11dc29d86130eee 0x186c30f88211036)))) (q (q (q (w 0x1fba3fac617103e 0x1ee43bb80f700fa 0x2ba41b6845f088a 0x20644088551101e) (w 0x1a4a432c3df07ca 0x219440d48e18c5a 0x1fd42da88210c3a 0x1d8c30b877f07ca)) (q (w 0x1d4c29988190dd6 0x2a2430946eb9022 0x168405d8815162e 0xe041d1839f15d2) (w 0x203424a8a8708aa 0x14cc1fb846d064a 0x206a375c7530dd6 0x1d4e1d383df1612))) (q (q (w 0x16823b1c41114f1 0x207a3bfc59b0826 0x16ec2db88210c36 0x21964d0812e8feb) (w 0x1f407b89ef877a 0x108a530c7770f72 0x2c344074a6f898e 0x1044537876294f3)) (q (w 0x10d45374a89882a 0x1bac40688150656 0x2a9c502861894df 0x2c6a548c8191036) (w 0x20441b68423065a 0x12241e4880f1542 0x29bc2cc8a89082e 0x203440a832b0dd6))))) (q (q (q (q (w 0x105c58685331032 0x20541958a6f0b32 0x151a537c6eb101a 0x2b5454cc61103ce) (w 0xcac1f88a6e954b 0x2042537c80d102a 0x203c23d83f11542 0x10d45864aab901a)) (q (w 0x2a245378aab07e2 0x205419586eb0a66 0x16dc57a4a6f901a 0x2aae2328aac9513) (w 0x1bfa558c54f1035 0xee256ac4910c5e 0x156c40749339266 0x1f5258dc36d15bb))) (q (q (w 0x2c7e0098017001a 0xee2592c3e50b39 0x1d6c03e886590ca 0x1f41e88864964f) (w 0x2ca64078ab110cb 0x1ddc3dc80f70ab6 0x1bac29988191636 0x2cae1d38ae89637)) (q (w 0x206440d851f0ea1 0x2cb617786128ea3 0x1f7a581c2951605 0xe7c47d47df8a3e) (w 0xd941bd8b28965f 0xfdc543845501de 0x204423686eb0eee 0xa3258dca6f1636)))) (q (q (q (w 0xe7c22a4b29831e 0x11b45978ae89663 0x204423d8adc965f 0x2cce1a1842a95bb) (w 0xfdc22a837b1355 0x29bc58d8add08da 0x2a2440f4a6f8dd6 0x208430e861b1036)) (q (w 0x2c2256ec41508ea 0x14cc40d8aa50a86 0x20541958add0fea 0x153c3758a6f101a) (w 0x2c2455845338dd6 0x29bc29986eb0752 0x2ac630f8ab08feb 0x2ac456ec439103d))) (q (q (w 0x1d4c3fa84890dd6 0x2b72299ca6f0a66 0x25bc2ff46eb8c36 0x1e419883ba8ea7) (w 0x1fd61f48a9c80f3 0x29be23d84470892 0x1c0a558c32d076d 0x147c50e85fb12de)) (q (w 0xcb42ab8819091a 0x105422f8ae10846 0x14cc40e85a50822 0x205419584751042) (w 0x2c2640d8817101a 0x2b824a0c941088d 0x207c58484110aa2 0x203440a832b082a))))))) (q (q (q (q (q (q (w 0x17ec4ca83b69613 0x20624cac51f06da 0x203c19689950aaa 0x29e24cacb0d0846) (w 0x16944ca877707a2 0x207440f845f1042 0x104420a881b0a66 0xcac23a846b1022)) (q (w 0x2656584880d102a 0x29e6408847b14f1 0x2c2453c854f1329 0xcac2358411082a) (w 0x18da4cac80d102a 0x20541958419082a 0x108a53cc995101a 0x105453c85e50982))) (q (q (w 0x205419584190822 0x1fb253cc995101a 0x105453c8af50822 0x203440a832b0832) (w 0xad458f47ed932a 0x17fa4cac8150566 0x1d4c56249419282 0x29e649883bc8ea7)) (q (w 0x1fb4584c3e30911 0x2ac655884229637 0xf0459ac0c90851 0x12243dc80f7025a) (w 0x242c4b887ed1636 0x203440a832b086a 0x2cde398858a9637 0x1ee403e80f70cc1)))) (q (q (q (w 0x2cee331880e9673 0x2c6c21a87ed1446 0x2c6e40688150656 0x123447389c3154d) (w 0xfbc57049c38b4a 0xdc05a87d4967b 0x116403087d5884a 0x2d061f78b3f88aa)) (q (w 0x1fb440688150656 0x23aa58dcb1b1022 0x2c6a5a1c5a50aaa 0x203440a832b086a) (w 0x2d1623e88109637 0xcac58d84351682 0x1fb63f6880d102a 0x1ddc3dc80f50ebd))) (q (q (w 0x14ac29488ee9637 0x2d2647f856e968f 0x2c7a5a5c57f15f5 0x1834308853704de) (w 0x20542df8a810bd2 0x2a6654c860c969b 0x3bc22d4b4f8b7e 0xf942124b5186ca)) (q (w 0x2d5615785ec96a7 0x2d5e07b8465088d 0x17123fcc0bf0ff1 0x2cec4084b5984e6) (w 0x2d6e11282d29677 0xb5255ccab90889 0x2d7e12a8b5d85d6 0x184a5b0c32d0855))))) (q (q (q (q (w 0xe9c5acc60d16b2 0x2d9603a83bc96c7 0xbd458fc815163d 0x1d763ae83ec96cf) (w 0x141a221c4430b15 0x18c438f4b69891a 0x29b620a8a6c8e3f 0x2d625b2c32d16c9)) (q (w 0x6242ea4a6d94da 0x17ea5b5c4dd0aee 0x2e41ff4b6d8a3e 0xd6c5b7c4290846) (w 0x2dce1f8859896e3 0x16ec5b94b75882e 0x2dde2de859a96e7 0x2cca5bcc3a30719))) (q (q (w 0xcb42144b7b81ae 0xe741ca850696fb 0x2cfe1fb8b3e872b 0x108a5bfc6310e1d) (w 0x16945b64b818676 0x41c1c4845a9707 0xb5c17981c8970b 0x2e2617782d4970f)) (q (w 0x2e2e308859705a5 0x2bb62e4891b15d9 0x9525c6c3430851 0x2d7c16b4b8f84d6) (w 0x2e4619e842896bf 0x184a5c9c33d0655 0x2ec1474b958592 0x3bc4ad4b97816a)))) (q (q (q (w 0x217a4adc4590b3a 0x7743f9485f817e 0x6ec16a4b9985a6 0xf7c3f64b9b85da) (w 0x2dba5cec48907c2 0x2d4a5cfc32106ae 0xcec50e4b538192 0x2c5c211848b065a)) (q (w 0xc8440f881507ee 0x2cec2368b9c943b 0xf942c74ba18fda 0x3bc11284591747) (w 0xa5457e875f051e 0x2a5439989710192 0x16944a3890b0eca 0x1f440f8821103a))) (q (q (w 0x2ce659c881095fb 0x2e84216877715fa 0xeb45d08483075a 0x2e861128ba295fb) (w 0x202407782d3084a 0x17fc58d875f05b2 0x1ccc4b789710192 0x251c562890b0eca)) (q (w 0x2e7422f877700fa 0x20742d28afd086e 0x116a57ec81f1042 0x2d441dc4b1b86ca) (w 0x1b5c4b8807d0ebe 0x2bf440d83d11216 0x2cea59cc7771672 0xeb43f68b3908da)))))) (q (q (q (q (q (w 0xf445b58b469677 0x1e643bb8b43085e 0x202c40987b905ca 0x1ca44a388e30fa6) (w 0x17ec59d83470c32 0x117c2ff8b831032 0x206c562896f1672 0x207440f85a515fa)) (q (w 0x26645ab4afd9042 0x108c3af83e50cb6 0x1224408835701ee 0x2ce62998437167e) (w 0x197451a854d1439 0xcec06484950262 0xfdc58b8423084a 0x1ddc03e8b3908f2))) (q (q (w 0xc7c19084370f72 0x20344108afd0a66 0x1d7c3bb4a1d902a 0x116c48580ef12e2) (w 0xc9450e8b590746 0x198e331881095fb 0x2c8a57ec7ed15fa 0x2bf657e8b39886e)) (q (w 0x287457e846f0cc5 0x2bf6125828c8cc7 0x14ca59dc9a10771 0x14ca331c6631672) (w 0x2d4c2234b39886e 0x2b144cc80f7157a 0x20443dc848308be 0x198e50e866308de)))) (q (q (q (w 0x280250ec2af0601 0x116422d83e506ca 0xa4413482569403 0x28fc1494b438526) (w 0x2d1e02f81c4947f 0x29625a8c0d71719 0x13ac52c4b6b8832 0x11345584ba58642)) (q (w 0x171c2f44ab186ca 0x27c0708130974f 0x644144817c9753 0x5f621484cd006a) (w 0xa262e082ab0bcd 0x184a33ac62d0ce9 0x18425d5c53705e6 0x146a5d6c5c105e2))) (q (q (w 0x29dc29a86130596 0x2ec12a4a7786fe 0x181c5d7c2d105aa 0x15bc40d4bb18a26) (w 0x1dda5d9c4cf09d6 0x10a4064813100fa 0x155424b4bb586b6 0xc841af8a58976f)) (q (w 0x2eee31786ce9773 0x242c4b88bb514b1 0x2c8c235846d0fda 0x2ed640a86631022) (w 0x19e631f86790361 0x20445da846f1645 0x251c399858a9647 0x198c21c8b22976b))))) (q (q (q (q (w 0x2ef612482929647 0x2af25dfc2730b8d 0x13a45724bc181de 0x2f1615a85ec9787) (w 0x2f1e19083250fd9 0x2f261cf83a115d1 0x2f2e27b81510b8d 0x206c3bb83d10da9)) (q (w 0xcb45b746d58a9a 0x2dbc1968a60979b 0x1b5440c836d0882 0x1fd236acbc71646) (w 0x10e436a47f587ce 0xd6c21146d58cc6 0xff42d046778cee 0x2c8e0f3861094c3))) (q (q (w 0x11525e7c0cf0259 0x2c025e8c3a90746 0x2f445264b0188e6 0x92c1694bd387ee) (w 0x29345e98b0097ab 0xa1c34d88069603 0x183a5e9c2250192 0x11e45744bd78a7a)) (q (w 0xc7c5e3844117b3 0x198c36a853306be 0x2f6c469881097b7 0x1b54299843f06b6) (w 0xbb41804bdb8cc6 0x2f7e1258aee97bb 0x202415d869b1631 0x165c22380ef05a6)))) (q (q (q (w 0x10a421180c907ca 0xa543318533087e 0xb6448586f11022 0x168c474874f0bfe) (w 0xd5c5ec42bb8daa 0x17b418f8bc70576 0x14cc21f8bdb0bca 0xaee41086630daa)) (q (w 0x41c3dc82e31011 0x2cfc558845d0faa 0x1d3c36b85ff07ee 0x208415d88e91216) (w 0x10fc5ed85e50b46 0x2be433186d50a66 0x10945e985a08577 0x1b54299843f07ee))) (q (q (w 0x2e7423c82950cc6 0x17b42a6854f092a 0x203415d881b09d6 0x14cc21f831f178e) (w 0x204215dc6630daa 0x2cfc15d88210eda 0x14cc21f82bb08be 0x2c8215dc6630daa)) (q (w 0x14cc21f82bb0b6a 0xb5a24ac6630daa 0x3bc07c88090a32 0x1bc411284470b36) (w 0x1254403890b0d36 0x19dc21483e50192 0x1ee42f4829506b6 0xd7c244846f1022))))))))) (q (q (q (q (q (q (q (q (w 0x14cc21f85b50bca 0x125615d86630daa 0x1db6249866d0c7d 0x15823eac00901b1) (w 0x139c27583ad092a 0x10fc15d85b50bca 0x117c33186d50a66 0x16d42f2835f0912)) (q (w 0x1b54299843f0576 0x65c27b42bb8cc6 0x16ac0298a1e892b 0x4ba331c5fb0a12) (w 0x123425a46d580ea 0x287e0c188ee9013 0x2ac619085bf0c6d 0x23e257cc5370c1d))) (q (q (w 0xcaa58cc4190826 0xd7c2f24b3f969e 0x2a4428f8662969f 0x1d3c15d880b1026) (w 0x20645628a1111d2 0xe4c5d946639036 0xcac29a8b58973b 0x2f4e19b8b6e9767)) (q (w 0x16942ff4bd98642 0x2f861f2842a97b7 0x2d9a5f1c6650d85 0x58c25b4b6785ee) (w 0x9dc2ea44d989b2 0x2f9e1d08a3a97cb 0x2fa61fd80d50849 0x2fae12588f514cd)))) (q (q (q (w 0x9425f6c2870b3d 0x93c16b4bef84d6 0x1124547813297e3 0xe8452b4bf38206) (w 0x2fd63f7844694af 0xffa348c6910471 0x2e45864bf7881e 0x163a5fcc33f0852)) (q (w 0x14ec5ac4bfb8b46 0x3bc36a4bfd864a 0x2ffe248850c8dab 0x23aa600c3250a8d) (w 0x2ce440e48eb8b4a 0xcdc1fd84229807 0x24ee49d82c2980b 0x122236ac90d0da9))) (q (q (w 0xd2450f4c07886e 0x15c413281d10b56 0x17ec2b784b5096e 0x299422f84cf0ea2) (w 0xda428484390912 0x28d4508896f0e52 0x251c56286191522 0x202c409881d091a)) (q (w 0x20545e3810f0fa6 0x147c2ad8817101a 0x154440d85571032 0x1d4641082bb101e) (w 0x10fc50fc4790911 0x43c3a88533063e 0x203c4068815178e 0x2a423a8c8110576))))) (q (q (q (q (w 0x12342d28b830886 0x1ccc40885511036 0x207c562896f128e 0x20642ad88170ea2) (w 0x208415d880f0aae 0xc7c50f8c030887 0x43c221881d0a66 0x203c4068815178e)) (q (w 0x23ac40f44438576 0x156c40e842d0872 0xaec40785511042 0x29945ce86628ea3) (w 0x2e0c3f6881f068e 0x1d44244845f08da 0x1864548896f0e52 0x43c40e848d158a))) (q (q (w 0x205c4068815178e 0x155c40c851f0ab6 0xaec40785511036 0x198e22184411042) (w 0xcdc21147519672 0x14cc3a888eb87ee 0xaec40784430cc6 0x198e4a58bb28887)) (q (w 0x1d41e34751886e 0x282c1d1875b025e 0x2f1c08787ed1296 0x203440a82bb101e) (w 0x1d6e33389030886 0x1d6a50fc2250519 0x1234383832d086e 0x155c2ad8819102e)))) (q (q (q (w 0xaec4078439103e 0x203c2a88811103a 0x2f644a547078576 0x2f1c08787070912) (w 0xaec407880d102a 0x1d6e59c87078886 0xcdc21183e51639 0x1ee448586f11523)) (q (w 0x43c3ad848908be 0x205415d880f178e 0x1c1c2998811101a 0x79c2e28a7c8e0f) (w 0x29345ac854702aa 0x1b541e3475b88de 0xdec4a684550836 0x11bc2ab84890eb6))) (q (q (w 0x2f1c08784430e0e 0xaec407880d102a 0x2ce415d880f0aa2 0x110c383846f0912) (w 0xaec4078bc7021e 0x17a215dc815101a 0x17042f344438b82 0x87c1108995163e)) (q (w 0xcbc4cc8a6e8dab 0x1d7c4d1865b0662 0x204c3dc846501ee 0x3dc43247078fa6) (w 0x252a3adc7b90eee 0x14d43064a6f887e 0x177652685dd0906 0x111c1f286771799)))))) (q (q (q (q (q (w 0x1774244845f08ea 0x177640688151022 0x184233bc0cf1545 0x2d9c30a4b1d8b7a) (w 0x16fc23a858309da 0x179440a880d14c6 0x20544068a630b7e 0x2ce63f78aaa8b07)) (q (w 0x1ddc3dc807d01ee 0x187440d854d1032 0x14cc5fe4b9d8576 0x20544068437148e) (w 0xaec40f861f1036 0x2f1e21b894a9767 0x205440684391766 0x20444078b9d1042))) (q (q (w 0x16d42ee85e49767 0x268c32d8bcd1332 0xf4403e80f7025e 0x1d6c1b688190eee) (w 0x2ecc24487b908ea 0x20444078b9d1042 0x181436a85868bbb 0x177440d84eb0bca)) (q (w 0x122440688151296 0x203c5ce88211766 0x1fbc55645dd9022 0x1ddc40c807d01ee) (w 0x207c30f881b0a9a 0x122422f87b90bba 0xaec40788111766 0x14cc383881c8bbb)))) (q (q (q (w 0xf8440b84010eee 0x187440d854f14c6 0xf2415d8815101a 0x1c1e31d82c28dab) (w 0x120440d861f15b9 0x208415d8815101a 0x16d45a744818daa 0x2d345e647ef8a66)) (q (w 0x1ddc07b89a31032 0xf243ad87b906da 0x12043f785831036 0x204440786d51042) (w 0x2e7c4a545838bba 0x205440687ef0b06 0x177424086d51042 0x2c9a240c811101e))) (q (q (w 0x153440c877706da 0x120440f861f1036 0xaec40785dd0792 0x154440d44819022) (w 0x12042eec61d0b07 0x160a36ac2bb1042 0x207c24085838c3e 0x2f643adc2bb0872)) (q (w 0x205436a894b0902 0x2a3c5484add901a 0xabc40380cf025a 0x3dc56e85b50bd2) (w 0x117c24088110f32 0x1ee440688151296 0x1d6e36a875b0912 0x1d6c2c1c583103d))))) (q (q (q (q (w 0x2cfa3adc4810576 0x206c30f881f0aae 0xf641ed83dd090a 0x203424086d50eb6) (w 0x2a82240c2bb102a 0x14ec298832b081e 0x1d6e1198a708dab 0x203429986d514d9)) (q (w 0x206c21b846f102a 0x208421c881f0c3e 0x1b5624082bb0dd6 0x160a375c3d91499) (w 0x160e15d86d50872 0x2b4c32d896f0c05 0x14740f08131044a 0x201c2c380cf1546))) (q (q (w 0xa54157899505fe 0x1f42f285ed0b46 0x207c27587770f32 0x1ee430e861b1036) (w 0x11ac23688210656 0x2034244845f08de 0x160c24082bb102a 0x11ac5a046d5901e)) (q (w 0x208430e881b14c6 0x120415d8815101a 0x146a538c6d50b06 0x42424b856100be) (w 0x2d9c17783f909d2 0xe7c309845b08aa 0x11bc1af83e315e2 0xcb40be4a918fde)))) (q (q (q (w 0x14dc4d484990ac2 0xbec4038613019e 0x2a442f682af132a 0x1b541e4880d0fde) (w 0x1ddc407807d0f32 0x160c2408a7108de 0x201e5a08a628fdf 0x2034538846f0fde)) (q (w 0x1b542c18481102a 0x206c23788068fdf 0x207c30d861f1042 0x205440686d50fde) (w 0x1b562c184810576 0x122423785dd1041 0x20845a68b3e8bbb 0xf74235881b0c3a))) (q (q (w 0x17741ec810f07b6 0x288a2eec815101a 0x187c410881b08de 0x1b542ee881f0c36) (w 0xaee15d84810b06 0xc02240c1e50c1d 0x105c2e34583840e 0x111a36ac5e70bbb)) (q (w 0x165428d47ef81f2 0xd405c813e900f 0x26560df82d4901b 0x5024d4c1c105ad) (w 0xb8c3004a7180be 0x2b4e1b6882a9523 0x2b7607d80ff0c5d 0x2c9e07e81010c59))))))) (q (q (q (q (q (q (w 0x20bc00b80130fb1 0x2d3623a86129683 0x2d025a7c3a3148d 0x2f422a4b41801a) (w 0x91c1684b6788b6 0x2d064178b40973b 0x29825d9c24f05a5 0x2f3641387d91232)) (q (w 0x300e12385b90b35 0xb42604c0330851 0x7da605c2d50176 0x3e44e24c0d8422) (w 0x3dc23e812e981f 0x304e16c82c29823 0x289a503c2e3140d 0x23b617189c511da))) (q (q (w 0x7e260ac47108b1 0x1cc45004c1782ba 0x2dac2f24a019422 0x29645e5863696d7) (w 0x27364e6856e9797 0x305a60cc5a30bd5 0x9b412a4c1792d6 0x307628e85749837)) (q (w 0x30724e7c9cf0501 0x20342144c1d8e46 0x105422c4c1f8846 0xa044f984ba882b) (w 0x308615a800c93e7 0x15c425b81ef0a11 0x185c39488f1140a 0x1a2e34581f883df)))) (q (q (q (w 0x242651881ab1211 0xcaa611c1ef0ead 0x2dc0a14415882a 0x16641368250984b) (w 0xfec4804c278b42 0x30a629385fc9203 0x1094615c3590689 0x30be1fc8c2d8856)) (q (w 0x1682618c3f70b41 0x30ce1fb859904da 0xfdc61982510b41 0x30de17f8204986b) (w 0x105261cc1bf16bd 0xe3422b4415950e 0x30f64f282c29877 0xd04524840f0851))) (q (q (w 0x27964f282be987f 0x1c4c2854c4183ee 0xcec1954c4383ee 0x64412b828e988b) (w 0x311e5a189b902a2 0x31260b4816113b5 0x163a625c48d0b15 0x8443bd4c4d8d52)) (q (w 0x31464df88ae989f 0x2f8e1828be30665 0x7d2629c7310b1d 0x9b43074c5592d6) (w 0xc2c24d89da98af 0x2eee5dd837498b3 0x10a262dc21f17b9 0x7e262ec36106b6))))) (q (q (q (q (w 0xbec2f44c5f80fe 0x318e3048bbe98c3 0x7a60f081e900c9 0x10ac21280331855) (w 0x116c1d4851a9857 0x79c2a54c6586fe 0x311c0188b4298cf 0x27964f281fa98d3)) (q (w 0x183a635c53b1659 0xb5416985130e8a 0x109419d841498db 0xb4a20ac98b0856) (w 0x117c22d4b87970e 0x183c0f2854698df 0x57450f4c718602 0x25ac31d81f5057e))) (q (q (w 0x31ce06180ec943f 0xb7611382dd057d 0x31d633286dd07ad 0x294263bc5410c25) (w 0x7ac0094a5182ba 0x31ee28f85fc98f3 0x31f6313867302dd 0x276e034806b13b5)) (q (w 0x2aea63fc48d0b19 0xb1c1284c818b6a 0x183c1d0826b0a36 0x2932641c5350c1a) (w 0x2fc6418c858622 0x320e2da859b0b32 0x944643c2ef0c1d 0x2fc6418159094e)))) (q (q (q (w 0x320e2da859b0b32 0x1dd429b82f30c1d 0x17944948269094a 0x2fc64185e91502) (w 0x16d42cd85990622 0x320e1e889a29253 0x3226044807b0f01 0x1d92645c9ab0575)) (q (w 0xf442bb4c8d819e 0x1a1e34381fa991f 0x1d92648c2c70601 0x59c4b44c938112) (w 0x3256236845a92d3 0xfdc2cc4c9786fe 0x210407a87c09933 0x213407a87ca9937))) (q (q (w 0x319e63382d4993b 0x19fa50cca190ccd 0x1b3264fc1b10c5a 0x32864558013001a) (w 0x328e10d82190019 0x329610d82190ee9 0x211c009800d0fb9 0x32a62af8aa0994f)) (q (w 0xffa653c017194d 0xee2655c44f0822 0x10642e24cad8da2 0x1dfc48d4caf8c1e) (w 0x9bc1684cb18b36 0x14dc6578baa9967 0xbcc5d74bab85e6 0x278e4f185c4995f)))))) (q (q (q (q (q (w 0x7241d485530a8d 0x32d649586110c1e 0x113c591cb230c19 0xfe422c4cb78e8a) (w 0x32ce1348cb29973 0x166a2e1c9e30b85 0x267c23c49e38e7a 0x157c6164cbb95d2)) (q (w 0x32fe62e84f8997b 0x1242660c55d1979 0xeda661c6310dfe 0xfec6164cc586da) (w 0x30de1668c36998f 0x332622e8a870719 0x11141968a790ddd 0x332e0bb829294f3))) (q (q (w 0xcaa610c2b31841 0x95416943f387e6 0x333e0dc82d4999b 0x221a666c9d51999) (w 0x16944604cd19442 0x1e442d2878c99a7 0x335e2d2889699ab 0x1caa66cc57d0c1d)) (q (w 0x183a66dc54d0a9e 0x12344184cdd8b6a 0x33861d4854699bf 0x11e2592c5a31649) (w 0x1842671c31f0642 0x362670c60f19c2 0x2c3a672c425006e 0x339e2f385e906c2)))) (q (q (q (w 0x105c1908b0f0bd9 0x1efa674cce70b8e 0x75c0c482610732 0x15c42fe85fb0ade) (w 0x13442b847bf8c3a 0x33b6177830099d7 0x24ca677c94b0c25 0x422499c47b06da)) (q (w 0x153c27c4cf180c2 0xbc43074cf38b0e 0xacc2f44cf58b82 0x33e62768bc499ef) (w 0x122267dc2b519d9 0x2b3430a4cfd94c6 0x170467b4acd9296 0x34061b6844899ff))) (q (q (w 0xffc5b7800b0689 0x187428f8b489a07 0x66c1b084fa9693 0x6ac28444fb8bc6) (w 0x341e1fd85a09a0b 0x3426020803f11dd 0xa32685c2af17b9 0x156c27b4d0d855e)) (q (w 0x23cc30c4d0f8aa2 0x2fc12b48f3891a 0x344e13685971a23 0x3456190832507c5) (w 0x2dac52c8d178912 0x346e1b688c49a33 0x2c841478d130849 0x9b41464d1d855e))))) (q (q (q (q (w 0x28062378a009a3f 0x3486211835b15c1 0xc02691c703096d 0x95a692c21905ee) (w 0x349e148828d016e 0xc9423a85470c29 0x108c1ad85ec9a53 0x34b625881f89a57)) (q (w 0xb4c16a81bf1849 0x34c62368a469a5f 0x1262699c0891051 0xc4c39e44998626) (w 0x16160f285848e7b 0x318a406c3111019 0x2f46554c638832 0x152625385489957))) (q (q (w 0x2f9a587c4a5161d 0xc4452b4be7861e 0x2c4623e8b1094af 0x1dd2518c61d1461) (w 0x186c5ed4775802e 0x289e30e8a2697b7 0x2ab2665c0d71995 0x11f45ab4aad88f6)) (q (w 0x1d7e23f875e96af 0x2e7a555c47b1555 0x11f44894b9f86ba 0x2e961918ba49227) (w 0x2eaa62cc13d18b1 0x10ec6954bab82aa 0x34d64ab8aa09a57 0x1d7258bc9b5162d)))) (q (q (q (w 0xca4558475d8612 0x23b630e88ec9563 0x339a64fc139193d 0x15646544ce7937e) (w 0x2b4630f8ad09953 0x2aca54ac61b1529 0x11fc4324ab388f6 0x312609b8c4890cb)) (q (w 0x292a3f1c49d0fc5 0x240494a4b9316 0x56c3ba40918122 0x1dd621d8bd88127) (w 0x29da5c1c61f1705 0x4461c4a7788e6 0x2fce23e8bf29873 0x24223dbc47b0f6d))) (q (q (w 0x10e465d49098c3a 0x34de0f085469977 0x172269cc2710601 0x2f7269dc2ef05d6) (w 0x211c6534d3d938e 0x1dfc2e4859a994f 0x35060bb8b429a7f 0x350e004800b0211)) (q (w 0x20d26a2c0c914e9 0x15744184d478aa6 0x352e2ac88329a93 0x12da6a6c55f1051) (w 0x271c1804d4f891a 0xaa417a83009aa3 0x355615483009aa7 0x26e26abca4d1641)))))))) (q (q (q (q (q (q (q (w 0x10a26acc2570016 0xbc1484d5b868a 0x357e0bc8ce69abb 0x33026b0c41d0b31) (w 0xa3c6af81771a26 0x357c1484d638522 0x359e06a81409acb 0xa9632086a30549)) (q (w 0x1a8e45e84d111a1 0xc8419284111611 0x13865bf84e09613 0xa3a5bfc4e50bcd) (w 0x2c826b4c5e704da 0x13444664d6b8872 0x5c3644d6d9172 0x86c10c8ca30026))) (q (q (w 0x4c00b86f49adf 0xabc6b8c8af001a 0x35ce0ca82190552 0x167a6bac36d0a19) (w 0x104c2124d778b46 0x35ee05a80d89af3 0x2cee095836d1675 0x2a326bec21f1a15)) (q (w 0xb4a6bfccdb083a 0x1fcc1694d81816a 0x360e1758155137a 0x2cb26c2c2a311dd) (w 0x88450a4d8788de 0x36261258cb0942b 0x161a38bc7170a19 0x5d43954d8b890e)))) (q (q (q (w 0x30c1334d8d9a7e 0x170c5eb42678542 0x2b642ea4d8f8a7a 0x325c2a5851a95b3) (w 0xb9c0a3454b8712 0x2f7c0c78afc9b23 0x22ac2d288b297bf 0x16946504d93915e)) (q (w 0x4c00b86f51286 0x7aa6cacd93001a 0xa141684d9780e2 0x5c0a24d99840a) (w 0x366e251800d0026 0x4fa6cec23f0125 0x56c0098d9f802e 0x368e10189bd1b43))) (q (q (w 0x171a6d2c21917b9 0x1cbc2c84da78826 0x221a6d4ca27091a 0x231a6d5c78d07a2) (w 0x22626d6c8cb0b4a 0xc026d7c7cf08ca 0x36c617589bd03fa 0x316233cc1d10cf1)) (q (w 0x7fc1804db3846a 0x36de2d288389b6b 0xdec5234db9906e 0x36f610d83009b77) (w 0x1840854dbf856a 0x2f2a6e0cc0b05aa 0x13442ea4dc38832 0x352e28f8d4a9b8b))))) (q (q (q (q (w 0x48406080c313b5 0xfdc01b4dc78246 0x3cc078862e9b93 0x14403481229b97) (w 0x373e2d18c989b9b 0x28c237bc3890ded 0x374651386258c4a 0xa425dbcbb70a35)) (q (w 0xb426e9c17301ae 0x3541474dd58496 0x2bf401a828e9baf 0x36741474dd98496) (w 0x183a6edc03502e6 0x32ac3084ddd8b86 0xd6451d4ddf8e8a 0x28ee212842b1316))) (q (q (w 0x37545d54de18c22 0x17125d5c2ed0376 0x30066708ddd1802 0x3572228c4511b81) (w 0xd742f640318062 0xce41e34d5d86be 0x92c11f85c68673 0x378e1248dd69b83)) (q (w 0x379660081e51bb9 0xa3c14881751b39 0x37a63978bda9bcf 0x37ae30d8ac717b5) (w 0x2c962238b250bfd 0x242c47486f10e9e 0x37be36a8b549bdb 0x17742f64df189da)))) (q (q (q (w 0xad42748df38bce 0x37de119827e9beb 0x366a6fcc2b31b35 0xb4a6fdc2ab0562) (w 0x18c5174dfd85e2 0x30f40fb4dff80be 0x2e0c2688c22987b 0x312a611c51f091a)) (q (w 0x296c6ab89c90b46 0x1dbc1088c230f66 0x147c1e3802f01b2 0x1e641f280b9089a) (w 0x157c51684230f5e 0x155c3d887ad0aa2 0x1ed4523833711a6 0x11ac236846f0656))) (q (q (w 0x1eac22f87a10f52 0x11f43d24c238ab6 0x308e2428c231c03 0x308c701c47f0f45) (w 0x4c00b87969847 0x38163d4800d0f52 0x3bc1f28c4d0589 0x1be2626c45b08aa)) (q (w 0x228c00b8013001a 0x38260da8c0a9c0f 0x382e00b800d0281 0xabc1568d9b1a7d) (w 0x4c00687e69c1b 0x20a2707c87f002e 0x1f0a708c88102ce 0x4bc4898e1381ea)))))) (q (q (q (q (q (w 0x184c24185ec9c2b 0x385e18085810afa 0x7ec25d83b50a19 0x1aac4a788f1140a) (w 0x12340b381ab057e 0x2c7c3648e071c1e 0x154c2a7854d0aa2 0xbbc65382d90466)) (q (w 0x366c04989931942 0x314400b8013001a 0x385c17a82f70b96 0x2c7c1468b40963f) (w 0x24c00b800d027e 0x56c2e58c510026 0x2c7e70b82f505ee 0x1f2270cc7330cb9))) (q (q (w 0xafc16081ab01ea 0x386e70a865b127a 0x384a70ec5b50bcd 0x181c6c54e138206) (w 0x88427685e70bda 0xbec58fce17163e 0xc4418684229b17 0x13ac2f18acd1c2f)) (q (w 0x161a2f1c4a50bbe 0x178c30982ff090a 0x33f22f1cb1f1b16 0x29342f285bf0c0a) (w 0x14f40ad84a70a76 0x2c7c15982b50bc6 0x13ac17d8acc9b17 0x56c5268d8b0bbe)))) (q (q (q (w 0x178c253853d0a76 0x178e58f82b50566 0x59c6828a1304f9 0x2b361b686fa9427) (w 0x284e119848d1425 0x365a58fc2ef05a1 0x1fc44341cb8396 0x208c0d588329b17)) (q (w 0x387e07b87bc9b2f 0x59c710c0cf0f55 0x7dc48789129c47 0x6e009801a9c4b) (w 0x4c00b800d0d91 0xc345b74e27913e 0x5c6504e299296 0x1ec0b389b69943))) (q (q (w 0x1e743bd8849019e 0x7dc49a83b89c57 0x389603d8e24926b 0x22ea62acc550ccd) (w 0x3892716c83902ce 0x28ec22c4e2f8356 0x234a718c3f7150e 0x234a719c35b06c2)) (q (w 0x348271ac35706ba 0x12fc05b8143070e 0x1d8c6e488d30b3a 0x38cc1958be70832) (w 0x2a1c50d8e31145e 0x27ba5f3c3f708b2 0x187430c49ef88fe 0x38e607a8bce9c6f))))) (q (q (q (q (w 0x375271dc24716ed 0x376c1484e3d8376 0x2f162748bc49c7f 0x2d5a720c089136d) (w 0x12942f24e43951e 0x15c63c4e458952 0x147c6824e4780ba 0xc4418e8b169c93)) (q (w 0x6e46ea4e4b8626 0x15645a34e4d85da 0x167253bc51b14ee 0xf443ef4b478496) (w 0x24ec2244e4f8c3a 0x394646e864c9277 0x40c729c07b025d 0x2d6e5ad858e9cab))) (q (q (w 0x39272bc3e50b15 0x28142844e598192 0x3fe07f86229cb7 0x38da72ec0c90ec9) (w 0x199a72fc51f1cb6 0x1f8c25b47078e0e 0x180428184489cc3 0xf942d189408a07)) (q (w 0x25bc4cc8b249283 0xb0c49f8132964b 0x39963948e369cc7 0x188a67bc5b919ed) (w 0x2a3c5564e6781a6 0x1222735c75f1cd3 0x101c2d94e6d821e 0x31e20580c6880f)))) (q (q (q (w 0x3712205c5b50c21 0x24343af45b38c3e 0x39c6481875e9cdf 0x12dc25d834d09c5) (w 0x3ee07d80fe9ce7 0x297a07fc0d11ccd 0x68c0d4816502be 0x28660d58a189ccf)) (q (w 0x28c262fc16718bd 0x19b42474e758422 0x101c2c84e778c7e 0x1cec24784078b1a) (w 0x39e631f86310cda 0x18b273dc4710c21 0x4ca73ec0850102 0x12642664e7f921a))) (q (q (w 0x243c0fb4e818aaa 0x3a161b68b109d07 0x397a743c1ab057d 0x9b46744e5f891a) (w 0x9bc3074e8999ce 0xd8424a4e8b84e2 0x17a224ac97f1c3a 0xa242e084f706c2)) (q (w 0x3a361218b768513 0x39ca38fc71f0a5d 0x9bc1464e8f8e1e 0x2244894e9184d6) (w 0x3a56020809e9d27 0x349a507c36d141d 0x5746934e9782e2 0x3241484e9983f2))))))) (q (q (q (q (q (q (w 0x30f60d58c3c9d37 0x3a763e685a50fa1 0x7ea11ec8e10479 0x196a470c131121e) (w 0x2b411e490f964a 0x13c42f6423d8276 0x1dc2750c32b1d3f 0x10646e04ea380f6)) (q (w 0x3a9e63185e89d4b 0x382a754c0890261 0x183a705c15b0026 0x14c44614eab894e) (w 0x7246054ead9192 0x22ac6504eaf8022 0x18c28a8b789943 0x2de609f828c8a2b))) (q (q (w 0x2252758c05b0215 0x3042759c7cb01ee 0x305c1484eb59cd2 0x3ade4818c10982f) (w 0x1d9433380c9182d 0x3ae61128760982f 0x3aee43d80f90f81 0x17b275ec1751a4d)) (q (w 0x25c46084ebf89ca 0x3b0e6ce8aee9d83 0x3b16004800b0215 0x37f60098d9d1bf9) (w 0x67c27484ed116d 0x6a763c15d02ce 0x24a00dc00d002e 0x16fc2f44ec984da)))) (q (q (q (w 0x2de60a18b789d97 0x38f24f6c9ed1185 0xc1c4f74ecd85e6 0x237c1414ecf860a) (w 0x3b466e085e891bf 0x3b4e22487f5088d 0x221276ac24705a5 0x1b9276bc8830a3e)) (q (w 0x1b96009800d002e 0x4c00680170dc1 0x1fa442c88ee9db3 0x21ac47747e9911a) (w 0x3a8242cc7f7114a 0x2f41694ea19562 0xa9e4ba82a69db7 0x179a4bac2250505))) (q (q (w 0x25d41684edd8b72 0x164435482c492eb 0x2c1e0d58b068d53 0x1c5e0d587171621) (w 0x353a76fc1dd1c15 0x8840494ee182ce 0x3b8e177897b1802 0x4ba772c2f71b1d)) (q (w 0x3adc3794ee781ea 0x22fc2f188c29d6f 0x3dc4324ee9918a 0x39543c44eeb86da) (w 0x37144614e559096 0x2142776c8b5117e 0x3bbe424884d1b8a 0x3bc617b82f51b35))))) (q (q (q (q (w 0x3bce17b82f51ae1 0x3bd60aa82f519c1 0x166a213c593084d 0x3d44e24ef784e6) (w 0x210448a88829df3 0x21340d588be9df7 0x3bfe48988529dfb 0x88a780ceb71555)) (q (w 0x2102781c15102aa 0x6ac4f24f058112 0x313e627884c93cb 0x3c1e44282110f01) (w 0x3852784c0f50ebd 0x1b7c1f6490d921a 0x1dec07a87709e17 0x3c3e64e82111e1b))) (q (q (w 0x224a354c48d0d51 0x89458f4e559caa 0x3c4e10f83009e23 0x5c009800d0fd5) (w 0x3b664538ed89e2b 0x7e426e813718f9 0x3c5263ec2110aee 0x19145d44f15911e)) (q (w 0xaac2214ba99206 0x3c667058b1e9e2f 0x6a78dc97b1b3a 0x1ec3bd401b8f0a) (w 0x37606e81209e3b 0x1f4444580891821 0x21ec03f87829e3f 0x3c8410881f89e43)))) (q (q (q (w 0x222a790c8950f06 0x3a446934f239dae 0x4bc5478d009e4b 0x3ca662880929e4f) (w 0x343a795c0931325 0x326c55e4d0f86c2 0x5547724f2d9926 0x38f61768e3c9dcb)) (q (w 0xa4421580391859 0x3cc626485a09e5f 0x132e14884cb0855 0x326a798cf310519) (w 0x3cce098812d0112 0x115279acb75162d 0x105c4694f378a2e 0x32c42ce84c71236))) (q (q (w 0x106469a4f3987ee 0x13da48dc91b064a 0x2c842f3843b8876 0x7941804f3b855e) (w 0x3cf60de851b03ce 0x383277fceff1135 0x2b3a79fc2a90126 0x38326c6c1511b1a)) (q (w 0x35c0a24e0d8552 0x3d0e264872a9e83 0xa3c53382af1b12 0x3547a04f458496) (w 0x23b647687c09e83 0x3cee2aa854d1e75 0x35a61578d691bdd 0x231a7a3c5571859)))))) (q (q (q (q (q (w 0x23127a4c8cb152a 0x22127a5c8530356 0x397c4644f4d9926 0x233445d88c313da) (w 0x13c0974e5f91a2 0x199c4b8896b03f6 0x311a7a7c0811216 0x10a43fc8b430072)) (q (w 0x3af27a9c4251ea3 0xcb45f04ebd82a2 0x26fc6be8ec297c3 0x8fc6c14f55855e) (w 0x3d267a488c89b07 0x13dc1908361174d 0xabc577823f1bde 0xab40a88df0974f))) (q (q (w 0x3d5e19f84289be3 0x33ba789c2f71e25 0x14f410f8587123e 0x24c00689649eb3) (w 0x3d6c17b8f589eb7 0x32fc4c58cdb1d1a 0x3b127acc54f0bc6 0x346cf4f5d889e)) (q (w 0x27fa6cfc01302b6 0x120467049ff85ea 0x16d46b0897e8903 0x3bc428786129ac3) (w 0x2be617b8af89ebf 0xc027b0c4d115ed 0x3d8e1468aef031e 0x17142a084131a69)))) (q (q (q (w 0x95a7b2c6110c26 0x3cee5778f3b04da 0xbdc29b85c315f1 0x27f46bc85c48b87) (w 0x5027b3c6111af3 0xc443fc82ad1bb2 0x14647468a8d1c16 0x17c4bd85611c7a)) (q (w 0xbbc6ea824b05a6 0x2cb47ae81409ed3 0x377c6bc8de09ebb 0x7841688b89050e) (w 0x30046ee8ced0a82 0x63c6ce4de19bca 0x25ec676828f0522 0xab47ad4f6b85de))) (q (q (w 0x3dbe03a87649edb 0xb027b8c29519d9 0x1cac6b04f738206 0x2f47ae4f758aae) (w 0x375454682d303c2 0x3d76177824b1c9a 0x3dde03d82111879 0x210a7bcc1e50445)) (q (w 0x19827bdc7bd01ee 0x24f44e2466180f6 0x156c3d14f7d8cb6 0x3e0628e8bb69eff) (w 0x3e0e78182731439 0x23fe10888ff191d 0x3e164df8ce91a4d 0x26e27c3c54d0f5d))))) (q (q (q (q (w 0x1ec77349b98072 0x3e2639185769dcf 0x35665778d591a4d 0x1e243c5851f19d5) (w 0x36b463f4f8b8f22 0x334a7c6c8c7117e 0x169463d4cd38a3e 0x22dc45e88b9116a)) (q (w 0x3e46058875c9f1f 0x1f0a7c9ce7d0d25 0x20327cacab71552 0x26046c18f310026) (w 0x92c147855518a2 0x2b22406cafd02ea 0x1ec60b4f318a3e 0xa3406b8c249f2f))) (q (q (w 0x3e6e2a787ae9f33 0x34fa7cec5510f45 0x92c57e8d830992 0x249c0fb4f9f8aaa) (w 0x1b963e286e4924f 0xbbc4bd8c5b1d85 0x3e862ab87a29d87 0x27a27d1c211124d)) (q (w 0xe1c5bc49e9829e 0x289c44a4fa5861e 0x3ea60f685609f4f 0x1f0273ac7291ce9) (w 0x3eae3e187c9141e 0x132614984c91961 0xabc725814b1e7d 0x1e32658c721055a)))) (q (q (q (w 0x12945f34d8b9b16 0x35be44f8d6e97cf 0x3b92662c47b1989 0x5542e14ee58bc6) (w 0x360605b8d808b87 0x39026fac1511be9 0x187c6754e4188fe 0x37c62f18df099d7)) (q (w 0x2ee2552c4751549 0x127427043238646 0x2ee60aa8d8e89c3 0x19e2584c40f1611) (w 0x4ec73346798272 0x1c7e24f871e9b1f 0x324a52fc13b14bd 0xabc6f74c9388fe))) (q (q (w 0x114622882d49bdf 0x3a22674c9bf19d1 0x11fc7374e67937e 0x340623d8d009cdf) (w 0xc8a552c5bb1549 0xaa46d8432386ba 0x1f7e30e87de9b63 0x3b4a53bc53514ed)) (q (w 0x774535447b88f6 0x3e3445b4e8997ba 0x7847054ed39192 0x3c660498f189e7f) (w 0x3e3617a8f031aa9 0x28ea7d6c1dd0391 0x3db47b54faf9956 0x2ee27b6c2ef12f6)))))))))) (q (q (q (q (q (q (w 0x153c7b6814f1eb2 0x1534177897b1b06 0xa3c6888f2e9edb 0xbec7558f5a9a23) (w 0x3aae6bc8d11055a 0xa3c62bc57d18ad 0x3aac15482f51aaa 0x3db67b685511dca)) (q (w 0x17f27d8c2ad19d9 0x45e28f8b83022e 0x3ece16982fb051d 0x3cfc0f08ee31f61) (w 0x37744bd8b8905a6 0x2c6468a4ee385de 0x29f44fe85c50912 0x3d0c1494b1988de))) (q (q (w 0x42c00c80b51eba 0x7240f08b2d08de 0x92c6ea82d300be 0x9346784f4385de) (w 0x3ec62d0845908aa 0x259a7daca8f0fdd 0x3e0c7c2496788be 0xc442cc4fb79aae)) (q (w 0x30f61718c3c9f73 0x3bf47ddc2110f11 0x253c48a4fbd8356 0x233c46388c11c6e) (w 0x18945c14fbf909e 0x3f0607c87d08c4b 0x3f0e42184650f79 0x3f1657b8a950d45)))) (q (q (q (w 0x1f447e3c07b1821 0x1f327e4c7911136 0x3f2e3c688971f8e 0x3f3617682eb1ae1) (w 0x3f3e17682eb1941 0x37be0a881971bdd 0x330a7e8c51f19d5 0x3924107891d0936)) (q (w 0x3e7c5ef4cc38a3e 0x2b424d868e9fa7 0x6ac1618e49123a 0x239a48ec51f1432) (w 0x1a423a1cceb0e86 0x3f146b64007800e 0xb8c7c7469195ee 0x1efc2ea4e49917a))) (q (q (w 0x17f42328e9c9f8b 0x335e2fe8cd70c02 0x289a348c6911e91 0x1afa4b3cb4912ce) (w 0x36345774f4987aa 0x1cac1258d890aa6 0x1ec3c44fd58a9a 0x147c7eccc171faf)) (q (w 0x3f6e47487230ae2 0x1e2a7eecf970f1d 0x3e5c3c34fdf9f2e 0x3f847cb8f8a9fc3) (w 0x3e2e47487231fba 0xaea589cb130519 0x3f8e10382ff1f16 0x19e27efc2071fbd))))) (q (q (q (q (w 0x17540c2805304c2 0x12dc28385090bfa 0x1c04388896f11c6 0x15c439187250e4e) (w 0x134428f848d0b4a 0x208440b881d1032 0x3f9640d8813103e 0x1e4466a8c7b0f11)) (q (w 0x39741474fe78422 0x3b4c3c5822500f6 0x23a43a78f8b1fce 0x1e3a72ecac50e62) (w 0xb6472e88c90422 0x4ba72ecf8b0602 0x1e1c3e3807b022e 0x35b426885cd116a))) (q (q (w 0x15c466985d48b9b 0x1d3c39f87230b9a 0x1736485897111d2 0x334e25b802b17c5) (w 0x15dc64783d3157e 0x1e442468431085e 0x231445e87b50d46 0x1c8c2e688cf1162)) (q (w 0x17364a38a3511d2 0x1ec5da8b530ec9 0x22fc45b878b091a 0x37125a9c8c71b5a) (w 0x1734108878719aa 0x1a4439f842d16a6 0xdd22e6c29511d2 0x6b40b48dcb0d9e)))) (q (q (q (w 0x4bc6088aa707a6 0x25c43ef81f703f2 0x393c03d8a11129e 0x2b1430c890b0422) (w 0x230c24687cf0f1e 0x21cc46888c91176 0x39742e688cd0ffe 0x305a2e6c2bb1fc6)) (q (w 0x37c2ed46cf840e 0x2ea44718131013e 0x1cb439389030c8a 0x221c5a9c3d1191e) (w 0x2ea63d8878d1ada 0x155c367cc890d9d 0x322460b4d6d8b9a 0x376c42e862c9f17))) (q (q (w 0x152c33f8b79003a 0xffc09c81cf0366 0x92458481fb1e9e 0x3bc053815d058e) (w 0xa44147898b1e5e 0x253c4b880c9025e 0xae430c890b0eca 0x32242ab84fd092e)) (q (w 0x35b45ee83011f16 0x227a2a5c5cd0aae 0x36547ad85d509a2 0x3245cd8ed91ae2) (w 0x25c4097813101de 0x3224474890b0e7e 0x152c14a82a9055a 0x174a2a5c5cd0aae)))))) (q (q (q (q (w 0x238c04f85d501c6 0x323c39687270c8a 0x152c15d40e387a2 0x1cac6c18d3e8a97) (w 0x8443c345cd8496 0x322473f485d916e 0x13445928d2296f3 0x207c410881708ca)) (q (w 0x2de43dc88111036 0xb6424580ef020e 0xc040648d3f1582 0xa3c0bf813f02ba) (w 0x376457e8fd31bae 0x17342ab8e3d1c1a 0x4fe2a5824b1c96 0x147c5138c6f19ad))) (q (q (w 0x152e26880e282ff 0x27403c80f113b5 0x240c32289970256 0x38c39687230b52) (w 0x38e03e83d10aee 0x3b622e6c0f71675 0x81c6b78e071fa2 0x2f0416749978436)) (q (w 0xa3406481fd05d6 0x1c8c4cb823f051e 0x812560cda511d2 0xb1c0648b3b9ede) (w 0x31ea5bcc28d0522 0x5c47038ed91b2a 0xc0416c82eb16f2 0x3694474874f1582)))) (q (q (w 0x50c0df8b3a9583 0x8fc65280c901ae 0x57414682910492 0x22f4351848d096e) (w 0x22cc43c88cb118a 0x2cee4a38a35119e 0xa3c16780c91781 0x22bc10d8d9d1f9a)) (q (w 0xa34164845a96f3 0x289c0b8845f1b5e 0x2de418082d91f9a 0x2a9c28483650342) (w 0x22ec461848d0a3e 0x2cec56088cd1192 0x23a43a7813f1b4a 0x560cac51422))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,98967590600720),(22,127242025229758921382625287),(24,101167351849095),(27,14497235079),(42,126033247002113479417102347),(60,100949106390483070995275783),(72,13825851535),(73,1026919683100868776),(89,127242468005662085500534803),(99,10183021592041931055122),(110,703177750891737809656326856727),(113,52662222773790962593885965607232201274742123772055458595249242129),(125,14351864159359312551942),(127,14351864157160289263626),(134,14631256219),(135,1026937277300465858),(139,63140926257734355484296113056148332571),(154,80273610948643),(159,5111781310923742016876461476020318),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,14905419600110310195234),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(173,107214464712872),(182,10846928735012546469894),(183,10847144912192706764806),(190,70126220951342822276407470),(191,517271073310536987722268394107554900041788),(195,7302553858654636807934968194465862),(216,10994520702001000833034),(217,10994736881380184383498),(226,837765199746654346),(227,1053944579064430763),(228,1053937981860438154),(229,4787228084062333391904306187575434),(244,8744666513181148037259),(247,8620303888645783627377463232553007),(263,13577348635934796931113),(284,11289668611578937106450),(285,11289920813158069854226),(286,282270278373146871828672757766),(296,837769598330101906),(297,1089973376620331187),(298,1089971177462849682),(299,1089973376486105234),(307,1072092648307097530813848461337),(324,626472924366146514227314466984),(338,247605237042488134778759692312),(339,297135834677144667480610062360),(349,11677712430),(366,11585118260682304167978),(385,80273610948675),(395,14794739153262386675778),(401,1135044011537080521),(409,1468216364308684806),(410,1468229558448218118),(412,7674777890850203615367),(418,1035941177416278150),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(453,1053962173398221003),(454,1053955576194228362),(455,1053962173263995018),(458,1630361895557636173),(501,1522266157712302098),(502,1522279351851835410),(505,8412665669296540106899),(511,1089990970819895442),(515,921139219441970303187357696050),(517,1139547611231649980),(518,130568268577384601418874900),(522,8523422703179470684310),(531,9039999095636198211734),(541,9187559540726467076264),(545,1139547609419415733),(552,995407130697097386),(568,9335079443522806939842),(573,57491443542417847953778846112267059206),(576,9335151511563211866289),(583,194620672491619),(584,194621209362531),(585,194621209395299),(586,76473745663680668939780273),(587,16242229475),(588,16242262243),(612,623996742166805818611863011478),(613,1040446974993031318),(620,13208413748962376736809),(623,13282160193960348811304),(624,297137347494716228791800496162),(625,13282196226605859799080),(633,1117024664621465800),(634,1117024664621465768),(635,1080992019110232232),(636,1117020816129196200),(637,131957033476281),(641,517286689427102108695301729244003095109658),(650,130305953980587),(662,13429788191944845393964),(663,13429788193594314162220),(665,133604085973038),(673,1135039063399416012),(674,1135039063399415980),(675,1080994218401956012),(676,1135037413930541228),(677,21270102391356940887579637577360220174),(705,12617973809),(706,130307833077937),(729,13872496542763753201720),(737,1139547061408850093),(738,1117027414004367540),(739,1135041812513849524),(740,1135043461982617780),(742,264947581521500075432001847310),(750,1135041812513890484),(753,16980582641),(780,28455207006),(784,1837539574789636208),(785,14351864145614343323654),(786,309521584070648513798452412464),(787,14499438098204019736582),(788,14647012050793696149510),(789,126033542186047456325828627),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,20771479611374824904953459660200058906),(794,20106865613482366968483541731550371862),(795,75264635363109006095352008),(796,1771099121151069306894),(797,3547451),(798,20106865613482366968483541180318138385),(799,14315123789751604543522),(800,14499591230488700059682),(801,3481873),(802,3547409),(803,14647165183078376472610),(804,14794739135668052885538),(807,3449113),(808,3547417),(810,3416349),(811,3547421),(812,10589007621190972997680),(816,576512432504258577),(817,626472622208501129054197973186),(818,14499591248083033849922),(819,28992077918),(820,1801510777770672240),(821,1819525176280154224),(822,3187043),(823,990912328437547147),(824,3186983),(826,10883876259756947619846),(827,3468240117676453863438),(828,247606446115881703097323814922),(829,3219755),(832,3383599),(835,4722789847075960176654),(837,316946806048744545341571121166),(839,282280554095039643588122443794),(840,41875712504042078660114793304267882552),(842,3219787),(843,1914089222441615402),(845,4722789852024635015190),(848,3547447),(849,9298276032309361516649),(850,1026942225773822146),(851,34758794281953105021190166),(852,284758551601710761349782781978),(855,981853444283801659),(857,80273610948709),(858,3252579),(859,2028448957264014187361744988487686),(860,3252563),(861,14647165200672710262850),(862,3318091),(863,14942313105852063088706),(864,15052993570294320398402),(867,3187019),(868,1035908187906162790),(870,1089951383434608754),(871,62266468936228574790926383),(872,3023183),(873,2842959),(874,76171514204269013099806900),(875,3514703),(879,3187027),(880,1080944184179867760),(882,98967590600732),(884,3383643),(885,9187505488733436240066),(888,3514715),(890,1116972981198831736),(891,1058466323049701515),(892,1053922586415644778),(893,414381198463688726),(896,3383655),(898,9187514492084198899906),(899,4722789854223926640666),(904,3383659),(905,2973999),(907,32342381650910975959195695),(911,307042983687456028022492430370),(912,125903880405126),(916,3481969),(917,15705358563),(919,3121523),(920,3416435),(921,3449203),(926,1859759),(929,36574286196933771584536624),(930,136355885244595),(933,136355885326525),(934,118761216123083),(936,626472622208501129054533615810),(937,4722929496601049923644),(941,15975398314778928013338),(942,34458075586179676921987090),(943,157235464585233),(944,4722789854223926706202),(945,133605831188693),(946,70375052591118),(947,1121530463808848081),(948,837771247530205330),(949,118761350127763),(950,282282369181081190045405478946),(954,1121529362753642697),(959,133605831123122),(971,80273610948632),(987,4722848418613416312911),(991,34714767393885933500583382057903757640672481845282),(1002,100065692762251),(1004,819735405792378934),(1006,837749804301860922),(1007,4612194984015461744688),(1008,977397129965658290),(1009,2454431560583041301546289728946210),(1011,927821796849270862),(1012,539769061058762446553242501160),(1013,981864992377716826),(1014,918844286824349742),(1015,104575551798932480008347677),(1017,1053937981860438171),(1018,2332724719933924086383570313297926),(1020,1035943925054292115),(1022,8043627195683594133650),(1024,8633918497494601515146),(1026,1135006073687965820),(1027,74055672631994578025996458),(1028,13208386729564038815814),(1030,73450766779625073846632568),(1068,594245071879327059109264850984),(1070,1080990361251618863),(1071,1053958323832209555),(1072,936862535503691847),(1074,508950193568432145),(1129,133605361385670),(1130,196819561537603),(1131,196819561537571),(1132,1026940026280878283),(1133,1360113478899417105),(1134,3383583),(1135,16624574905800796888285198),(1136,3468199578132176617486),(1137,3449209),(1138,316949224343141665562605830158),(1139,13872496542763753201752),(1140,27717009502),(1141,1094495120471482569),(1142,4178485897518167874120957206847514),(1143,2028448957264014187371642338213922),(1144,3481959),(1145,38689869460746878073749542),(1146,69519986937908557633470598),(1147,8486461656089570640066),(1148,1058466873409683663),(1149,133605428519114),(1150,139104060407925),(1151,38689795660254835544285201),(1152,133605830647955),(1153,3547423),(1154,11142297321521979711530),(1155,103366643630123),(1156,309519165923712734181814820878),(1157,28723642462),(1158,981855093819662350),(1159,47690983415062888520269550843301691418),(1160,100617260548135),(1161,157236270161934),(1162,11142315338119512449038),(1163,113812808974352),(1164,8965991420966902775942),(1165,623996742240606324399093170361),(1166,19084608564093071966602240827707049947585029948651542780674088),(1167,14027399318),(1168,316949224232551299505336025136),(1169,309521583996834513706558095408),(1170,127008089890966),(1171,3468204084480851525646),(1172,9335174031210683580598),(1173,139104596893867),(1174,1891538234929102862),(1175,13688060632172052840508),(1176,3481935),(1177,4722848418062922276878),(1178,232756908816962640674497576974),(1179,3449143),(1180,15532703475857474396182),(1181,232760536037143348928926007322),(1182,3416379),(1183,2580767),(1184,4969712802281476021418593589100570),(1185,1134987379708313724),(1186,101167352135719),(1187,28186771550),(1188,133604756594739),(1189,1139536064882999490),(1190,1139531116141191322),(1191,3481903),(1192,1914056233065955342),(1193,1396217593001721878),(1194,13087752347),(1195,14765744323),(1196,3383607),(1197,777500098112323837167787278395),(1198,10588949044705714552854),(1199,1292563883072208918),(1200,16980418780),(1201,1292563883072307222),(1202,8486326530506415587462),(1203,940899716463343182914901491772),(1204,38689426680315922522431502),(1205,3547439),(1206,76472970792326687528386754),(1207,3416445),(1208,3514655),(1209,9187573042176412975271),(1210,93698687838172068329078806),(1211,1135006074023149614),(1212,14315123807345938333762),(1213,16980418748),(1214,990912324880752787),(1215,1139547611231617208),(1216,102816686686381),(1217,133606032556210),(1218,139100771729562),(1219,120411019985043),(1220,824241204979908742),(1221,1597590),(1222,132503769120943),(1223,972892982260392139),(1224,18136064257745605194104854),(1225,1139547611231699122),(1226,846779546028163211),(1227,61149356163836464816287781831834574969),(1228,3416411),(1229,4464359791306752598030),(1230,1135004421198839854),(1231,1139547611231748312),(1232,2744607),(1233,360331405596770321),(1234,138554572283928),(1235,16712007864),(1236,1058448728716075162),(1237,113261375381550),(1238,990912328639307915),(1239,136354072559711),(1240,13208413754460270542886),(1241,136353267253343),(1242,16309330130),(1243,3468204084480583057422),(1244,1035937327380496551),(1245,126456320278555),(1246,102816619602090),(1247,16711983288),(1248,1135039063399211180),(1249,309521584070648513799190675530),(1250,94905289007684416478355482),(1251,136351858475181),(1252,3383667),(1253,1400682712608161842),(1254,13688060625574446301264),(1255,1670866251771330582),(1256,103366642786347),(1257,102808431255595),(1258,102816753819802),(1259,316950433453554850310979813432),(1260,3122240455364105195389349438561857214248787978),(1261,16616688715103144019930474951534026758),(1262,2170465435547780508135207559380998),(1263,3088755),(1264,13651153631026661179442),(1265,1099011912761753775),(1266,32340979549720044529565710),(1267,9297996783847455719596),(1268,9298244482926741192873),(1269,1135039609732268201),(1270,9150639005139001606187),(1271,355825057190330382),(1272,13208332681418425950255),(1273,31133455732197912253612054),(1274,14020592919508079771708),(1275,1400683263504826418),(1276,1661854653933207566),(1277,113643491664804369251631160),(1278,1117027414004408500),(1279,139102986346675),(1280,126039851733699377004109922),(1281,990912328639144083),(1282,3481963),(1283,309517654766519280688571850778),(1284,139104060407989),(1285,76473708765686722736128212),(1286,11585073225236054728730),(1287,109411771653779054783848495),(1288,3416427),(1289,284758853980834193189330411567),(1290,132503769112745),(1291,13355960682153647882282),(1292,38689574254271261716135983),(1293,14698438810),(1294,136901815623856),(1295,1072111691360620170398830813226),(1296,9298086821201158496334),(1297,132505916866767),(1298,139104597278907),(1299,14020088508102268911676),(1300,101167351906355),(1301,1026936177654595734),(1302,13893181590),(1303,133605361270938),(1304,13577366650333239574576),(1305,120410617364630),(1306,3449191),(1307,3023159),(1308,14094229639),(1309,1026942225169875094),(1310,936862535503896711),(1311,972878136772575367),(1312,118761349931155),(1313,14094508182),(1314,121510532128966),(1315,125358889861314),(1316,115462613680263),(1317,8412706208291061588118),(1318,1121521666105114818),(1319,13688060629973029552184),(1320,100615380688935),(1321,1026941675279843522),(1322,316950433453550335714759475250),(1323,1026942225236975816),(1324,76171514204269013838266580),(1325,8356969316130658788217708012601392),(1326,118761350373583),(1327,2028404386284037923462673126735878),(1328,1094498968963268755),(1329,1085492868750647490),(1330,9298280542513307254996),(1331,1094477526070509718),(1332,1094477526070542490),(1333,102815948423322),(1334,9335169527061367455961),(1335,9335174022963406774466),(1336,873792346357121158),(1337,1121530462131003561),(1338,133605361385622),(1339,626468692609219500911581560987),(1340,492728548786953075409384194062),(1341,1094498968963555482),(1342,139104597270716),(1343,136905573867689),(1344,136905573990569),(1345,100059182391311),(1346,100067235512335),(1347,120410617782426),(1348,9187573055923462799573),(1349,103915862581386),(1350,1094498968359362743),(1351,2842911),(1352,114852675792881974466011165),(1353,4722911482202540408888),(1354,4612231017210527285304),(1355,4722789871818260496410),(1356,9335151511563212128460),(1357,84629271881429188815798289),(1358,2028466290842674116885172300431366),(1359,16711827606),(1360,70730278001252019864174786),(1361,3468240117676453838862),(1362,9335147007963584700620),(1363,13356005721448725102666),(1364,157236270161942),(1365,12765709907790410670109),(1366,12765628834750780792861),(1367,136904768684209),(1368,9335174029561080512725),(1369,32342381650910976496230442),(1370,134702725243050),(1371,1288081174434127894),(1372,287236849347507371761057022026),(1373,1099011914909311159),(1374,70375052623894),(1375,13208413754460270772294),(1376,343045836833112709596349639441288222736478),(1377,1035925232752582790),(1378,27918336094),(1379,25569525854),(1380,4722929496601989464156),(1381,15200693646216236204092),(1382,3948017612972643278870),(1383,100617260703910),(1384,4464634545523806421080),(1385,8043600130098720235574),(1386,282281160218219458583758716934),(1387,4722789853673566847002),(1388,316949224343254284145827381304),(1389,2596448045819939095722619451408464),(1390,15089733922307694616582),(1391,38690238400127003955519517),(1392,8486475166888452751554),(1393,14094483545),(1394,1121523865061089449),(1395,9187577558973267345608),(1396,16711909584),(1397,14765654105),(1398,623996742240588306150480822446),(1399,8486331036855090659496),(1400,15906570445),(1401,8744783630414852456642),(1402,1121530463808970968),(1403,4722911475605470642232),(1404,139104597401773),(1405,1121523865061335251),(1406,1094477526137757862),(1407,136901479940246),(1408,76473745663674071132086466),(1409,11811659833),(1410,9335151509363786055874),(1411,11585037213481465954351),(1412,131955691249870),(1413,129207314825421),(1414,127008090243279),(1415,1080992019110232231),(1416,1558296054712582203),(1417,108205650081585031575036002),(1418,576512434651709457),(1419,9298276039463033012434),(1420,626472622208523650901095186612),(1421,120960977158219),(1422,1139544311153000629),(1423,139100771729578),(1424,136905573990583),(1425,139104597278893),(1426,69290938346567771454956415572857290778),(1427,14942272563556993163270),(1428,828762948696940713),(1429,136905104261325),(1430,139104060407995),(1431,136905506906317),(1432,990912328639324365),(1433,127007687098503),(1434,14497136663),(1435,1878064824006230098),(1436,309517352055417516911346532366),(1438,69521315274640093655662786),(1439,5132066196407620016681475903127746),(1440,819754099772031030),(1441,8929061901822569136274),(1442,119858445148206),(1443,1099011913835569335),(1444,4612194984016132948048),(1445,9187564034979104710865),(1446,139104060350652),(1447,1067478470576660674),(1448,127008090022023),(1449,21270102383926580236731829685550456846),(1450,136904768684215),(1451,1558314196654506013),(1452,9335169527061367455956),(1453,111832575132382713950920786),(1454,102816485294234),(1455,8929066404872709161106),(1456,14094090311),(1457,76473708765677925569274061),(1458,12323321336185217474634),(1459,120960977551507),(1460,13355960682703672369226),(1461,76171514204269013838307544),(1462,114852675792886373922201692),(1463,1089990971088339142),(1464,8929273590249864986825),(1465,139104530219221),(1466,133605831155925),(1467,1139544311555596466),(1469,127007687368839),(1470,14496743495),(1471,1121530463808970936),(1472,127008090243273),(1473,114852565094406983399596124),(1474,1058466873409495179),(1475,76473192009122789901680778),(1476,139100771664026),(1477,76473524199153047258488986),(1478,127008089751687),(1479,1089975025887764626),(1480,118760745910407),(1481,8412670172896100368519),(1482,9335115471767922434203),(1483,101167351947411),(1484,70729097265498520244568235),(1486,1094478076094881962),(1487,133055538405577),(1488,1666447872617250931),(1489,1666447868389384242),(1490,9298280542513911234761),(1491,5111783787408652625982783657197736),(1492,337600321797907728286983578123471319072782),(1493,9335169523209788121261),(1494,1139547609687875765),(1495,8929070911221921120426),(1496,626471715514145429128184512692),(1497,1094478076094660755),(1498,4722888963654916227154),(1499,1090000867967975594),(1500,9335169527061702738093),(1501,1825610005947136739023415943446534),(1502,842273746773524627),(1503,1135041812513849533),(1505,1121523315305275561),(1506,136904701575337),(1507,1139536064883138754),(1508,16711786699),(1509,5111783787408652626005325860470984),(1510,601707171482019217629267410998),(1511,1288081174165667865),(1512,130306826453197),(1513,8929206035155674325193),(1514,1094478076094898330),(1515,1139544862318100653),(1516,1089990971088298185),(1517,14020088512500852293692),(1518,102816686669997),(1519,73450729886136926427553966),(1520,10067009607),(1521,30226244894692669781499910),(1522,930969599633468175430514532391),(1523,133606300934298),(1524,133605159788691),(1525,73450729886136376067539078),(1526,73753441132041179422449815),(1527,851282596369686674),(1528,1094477525197996179),(1529,3394610777814538043406),(1530,3468402267056395993102),(1531,1089990971155439762),(1532,127008090218643),(1533,1666466560019677234),(1534,9335169527061703000269),(1535,109420847483397314911485994),(1536,626472622208523650349258932396),(1537,1121529913046163637),(1538,1094493470600011923),(1539,14765654217),(1540,118757323300999),(1541,103366643761299),(1542,11142342353119804006414),(1543,94905289007702009469853725),(1544,157236269916174),(1545,1414234190802927642),(1546,76472970792326687394119834),(1547,55617339787116352303915022),(1548,1121523865061097589),(1549,1103514961828012178),(1550,15201184540224685473840),(1551,972886384183664778),(1552,1121521663957368967),(1553,14831837208),(1554,873796744135131270),(1555,8966135548799832473746),(1556,114852675792886373519163437),(1557,1035943376841785487),(1558,1035943376841785478),(1559,8486488675484553076870),(1560,133605831172274),(1561,133605831172277),(1562,8966135553747634798738),(1563,56524108168531738159702158),(1564,8929066404873044705419),(1565,579422437386256546727319519370),(1566,309517350763951759375514943502),(1567,117111881121927),(1568,18136064235226508149735438),(1569,32644945066119525420056590),(1570,8523422699330777702594),(1571,599232499111764944048062873734),(1572,2089335797133173826439968242941962),(1573,13651113095330943262802),(1574,544759813427198308464242081834),(1575,1080966169043017775),(1576,15369437304),(1577,1878064824006098994),(1578,4722789847626051567654),(1579,9335137972173470589105),(1580,29922832695026112912244742),(1581,132503702012077),(1582,15638012054),(1583,91277699765998297211592721),(1584,136905573990589),(1585,134706416558269),(1586,8670987648569556943002),(1587,76171182140342293014855834),(1588,599232499111764944048062873743),(1589,1139543211641512123),(1590,76473708734147778764562586),(1592,76473561182725832682471608),(1593,84628054252211733247762440),(1594,277328795044833386145847509058),(1595,1139531665762648237),(1596,4787213223945863495938016134922379),(1598,2256059431077121500592624726825006475894964675693590429702),(1599,13651113095330943262770),(1600,9335174031210079281335),(1601,508950193299996689),(1602,1121521666105172172),(1603,139104597409979),(1604,13824811023),(1605,13825851438),(1606,576512433041121294),(1607,111225898279992691517685777),(1608,842274297401966763),(1609,70374046162966),(1610,120410282213530),(1611,129207314784410),(1612,134156727894235),(1613,113262180548635),(1614,131953878499355),(1615,163425616307353245215308726278),(1616,1089970077414260850),(1617,1026919682966675591),(1618,68915929865480813361356946),(1619,837768498281513018),(1620,8117553796213009563823),(1621,133055739748507),(1622,13614120508748389236750),(1623,76473487157030168680571050),(1624,76171292586608007025082502),(1625,102816753819818),(1626,9335151508261589835914),(1627,76473708662090184122540187),(1628,120960977158291),(1629,75264598433585463513710796),(1630,1035943374761410694),(1631,1117020816128934038),(1632,115460466196614),(1633,34714767716475112885402438281566097306805923577890),(1634,12322906976431257542726),(1635,8966153560996902494342),(1636,8634062630277010899082),(1637,100617260753031),(1638,73146948904731627220058258),(1639,846779545893945483),(1640,9298248997517256466510),(1641,59485062437019639940388342522091995207),(1642,1135040155125456912),(1644,1139544862318100657),(1645,1974499),(1646,1139547611231781052),(1647,8486321992267675230262),(1648,9335151511563211866284),(1649,138553297944777),(1650,118761350152338),(1651,9187577558973266985127),(1652,623997044361407791257462669479),(1653,13577348635934797389872),(1654,139100771778736),(1655,9335115476166841483452),(1656,111612913737874),(1657,74962293209714411527602344),(1658,1139547610761617589),(1659,136905506881717),(1660,136905372663977),(1661,1139547607473193129),(1662,8892357585203820658882),(1663,139104932790453),(1664,12765628834750780792858),(1665,599232500292505204447992463560),(1666,13355929156955920621615),(1667,133605830836371),(1668,16617053857904990317674203731435069449),(1669,1121499123834814637),(1670,136901480038566),(1671,128107668955304),(1672,599232499849648223295100059798),(1673,134704335896755),(1674,131955691233486),(1675,1080984871345234126),(1676,623997044361407792359927382222),(1677,9298212923638247186507),(1678,1121515066954801302),(1679,1103483076057931942),(1680,8597218685024296616130),(1682,139100570378413),(1683,8929061902373466046630),(1684,76473561182725833286451372),(1685,136903292166328),(1686,91277773661069779199713294),(1687,58639839069350577686372486),(1688,1026942225773961410),(1689,927841582420713487),(1690,8634067138824709456076),(1691,1080994218401956011),(1692,134702792351920),(1693,1117027411990913211),(1694,1116995524140335277),(1695,9298276039463032750258),(1696,73146875099735434166681735),(1697,12483518599),(1698,133605361385495),(1699,100067303096374),(1700,100067303014454),(1701,6715403041492127555638),(1702,100067302817846),(1703,13208386729564038815782),(1704,1116996073896149165),(1705,139100503318704),(1706,103366375415984),(1707,9187577552374452469943),(1708,599232499111769452597506064552),(1709,8486475164689026433158),(1710,136903225057464),(1711,75264635363083714307678375),(1712,9335174031210079256727),(1713,75264487545936744753258646),(1714,75264635363083714307678358),(1715,7158160953349493571718),(1716,9298280542513306984598),(1717,16712106167),(1719,1035926882221416550),(1720,1116991675178483832),(1721,833266548257185912),(1722,13355924648408021327914),(1723,1094498968359288949),(1724,1117027414004105366),(1725,100065961238662),(1726,1121528810917257389),(1727,8966203106642600845463),(1728,103366643605651),(1729,1053945129424298158),(1730,164713282643592123120496281013406914592793),(1731,139104060399803),(1732,76171477315281164759933111),(1733,1089984367172116495),(1734,76171477315285562537951401),(1735,247607957310063223079140941863),(1736,1000293334364073782189368819741),(1737,1135043461781430389),(1738,76171477310752275358351477),(1739,8633913996085943459883),(1740,465521978879489530049099808910),(1741,124806650757288),(1742,8412557571359201657000),(1743,1026919682631073959),(1744,8412526040113757872262),(1745,564557181948496944749679534214),(1746,102816686661805),(1747,1135041812513841332),(1748,2535585960821596911723025896276018),(1749,1089984367172657233),(1750,9298249016208954138736),(1751,1117012562744901725),(1752,842273747780362407),(1753,2332722233172369314840953806209030),(1754,103366442475691),(1755,9150404784419448447030),(1756,9150675031733708955702),(1757,8412701705240854487234),(1758,103366442475689),(1759,136901815558313),(1760,9298262511619103187123),(1761,41875732793879927379801613684080050376),(1762,113643749955257346237980728),(1763,3166841946425577600608726120151796729356886022),(1764,133605361385607),(1765,15089733908563463725062),(1766,85837127731351193309552651),(1767,133605831172213),(1768,37783101309053563100954672),(1769,101167352062087),(1770,1094478076094898346),(1771,101167352135827),(1772,1094477526137757831),(1773,68915671629080378624761991),(1774,9335169527061367193780),(1775,76473708765672976156090523),(1776,42041866003515193292252118579097821364),(1777,102816686727315),(1778,626472622208523650349258932401),(1779,69823878640316744065187990),(1780,13688047119174080364604),(1781,4612231017210527318076),(1782,4929066279031579845472555744329754),(1783,9298280542510018601129),(1784,1121529364296949929),(1785,9298280542513306992820),(1786,1135044011537260713),(1787,11437499272096421175318),(1788,1121521114201555112),(1789,1121521114201645228),(1790,626466575550026989830371754123),(1791,133605361016971),(1792,14630510616),(1793,13825204248),(1794,98967590600728),(1795,1053941280395296874),(1796,846779546028318867),(1797,1026919682631098536),(1799,927840490828922958),(1800,8486430115490425069607),(1801,14630215707),(1802,1288149346504105998),(1803,1769667),(1804,3039519),(1805,579421828310985100216798404622),(1806,1139547611231748280),(1807,102260688764955),(1808,126450682748951),(1809,1035858154019414039),(1810,3357573160184586780689),(1811,1035926881885814886),(1812,626470808303199817154495676616),(1813,69520097240006852000219183),(1814,9150620988537844391975),(1815,3948013091778749390865),(1816,1094500068474699926),(1817,133606300934345),(1818,133605361328329),(1819,233104854622302),(1820,10551960980966120595481),(1821,1139544311555645621),(1823,68915671629080378624622727),(1824,355810761995763734),(1825,1292601818639646749),(1826,16711983320),(1827,584376614251204040031361687691),(1828,517271073310631095347533624602865619656733),(1829,138555110088899),(1830,1094477526070567051),(1831,37783101309054662545375249),(1832,2351385),(1833,1288081173628796945),(1834,86446830160559462524108847),(1835,1666447868389384290),(1836,10330856755609085313032),(1837,1914089222441812010),(1838,2810231495336859317013296135618061230481850415),(1839,41875712504042078808148148795432960094),(1840,487304456093550977346198510397108112375842),(1841,28411970635968100255842318),(1842,202868284858462),(1843,623997044361407791257462661287),(1844,10588913034053053702173),(1845,32342160285471891727269905),(1846,8412706208291061620930),(1847,70374045990929),(1848,238049569226769),(1849,891425031574052344718489354278),(1850,128452980529038364334481425),(1851,262474119626695491017844785186),(1852,4125806661722910743014263376384913609589063714),(1853,76473561128674390548431036),(1854,14942159963120948363279),(1855,576512431094939662),(1856,1089998668676251814),(1857,1292559484488859662),(1858,12765628834750780792891),(1859,11585037196439035723823),(1860,102816686645402),(1861,139104060121269),(1862,1139544311555612853),(1863,1010267275345448851108805279782),(1864,103916131229862),(1865,1288079526509109295),(1866,82209907541635740163252238),(1867,73146875104243433854066857),(1868,6125886919503658430242193880244238),(1869,101167352037399),(1870,1135040155125456924),(1871,1121515067961442473),(1872,42041886280970014250817021570335572137),(1873,3154345999),(1874,9298262516566905512115),(1875,9187568541327712297144),(1876,1288081175776452630),(1877,344406966300771696185313361468028513255574),(1878,9335169524304802873450),(1879,8633923006042031358099),(1880,119857170497679),(1881,131956025983003),(1882,3948017612972643033102),(1883,190771374563342),(1884,6604510890821396422682),(1885,981897973699403803),(1886,8929264565456276480169),(1887,1121528813870317752),(1888,235851351302158),(1889,626470506145378748710797033640),(1890,14631002247),(1891,5050775606442694630595751628365863),(1892,1103507265045233832),(1893,1139547609419653304),(1894,9335147005211651268781),(1895,43435205804046),(1896,623997043402050974995499638963),(1897,7505115550093248009750285254524978),(1898,1094478076094881946),(1899,8855491110951476633678),(1900,1080962878159519856),(1901,950362888019001491),(1902,1121529913448792245),(1903,1026919682966642856),(1904,108203104088588605979025455),(1905,626472622208496602912635912346),(1906,139104463233197),(1907,10551960980965583724561),(1908,1053910490579599466),(1909,4169446095851568209937),(1910,7626800101776696917023053826572344),(1911,7626800101776549144912080545464376),(1912,139103456174248),(1913,1139547057851531384),(1914,1139544862251368629),(1915,1094498966950027442),(1916,11585118287070851620893),(1917,747786513489713412628992614414),(1918,8855491099955487432747),(1919,10552672637127211581454),(1920,4612167953620597448718),(1921,131953543487662),(1922,927843781712404495),(1923,1080977165501472815),(1924,1288072928096919569),(1925,1751962932847730706),(1926,12482469904),(1927,1080966168439021595),(1928,139100771663923),(1929,139104395657389),(1930,981883686357368922),(1931,1139547609419407541),(1932,9335079424828491792552),(1933,76471494908670757804802216),(1934,102258474082319),(1935,10552672630525980794927),(1936,91282754799957857779703846),(1937,9298240005716868702286),(1938,8929075414271926919334),(1939,32342234076958386618056718),(1940,6789212565475876470904),(1941,626472924476817994559859818664),(1942,7600896298274078973974),(1943,8486448143090188738710),(1944,38690238436166247341867100),(1945,10552465453945991847958),(1946,9298276039463033053394),(1947,1058470721767563474),(1948,76171477315283915686486194),(1949,41377130293830928810147718734552563858),(1950,8670987639222298845323),(1951,1067478468093370536),(1952,124806851911818),(1953,9335147004661895454894),(1954,9298253516514476351638),(1955,1058472370363351174),(1956,1002765587665289297588407255057),(1957,9298212957725321977899),(1958,72543149811958450080833558),(1960,599232500218695695859486933142),(1961,73148498561838757839224982),(1962,75264524637584925044097192),(1963,127008090218646),(1964,626471111014301572681356869782),(1965,569521333595312034896233693334),(1966,76473524226165299106734253),(1967,1139539913576513704),(1968,38690090848697360352739384),(1969,8486349051803691532462),(1970,42041866003513379386973340070493716653),(1971,76473708765677923958423702),(1972,626471110977417104378448765102),(1973,9334894775594703487126),(1974,626472622208528151749527453846),(1976,139100771713081),(1977,1414180314800414770),(1978,76473745663675169838137495),(1979,34156102277593464419074065),(1980,1080994214576505000),(1981,119859250151451),(1982,86745039725285669549088794),(1983,15502786584),(1984,1090000315997306989),(1985,9187582062569740214446),(1986,5111783787408652625982233968566452),(1987,15771500568),(1988,15200693639618360901680),(1990,1139542659402473646),(1991,63143441566239147381290725659529494588),(1992,34458075586179676921987123),(1993,11326598124673876246543),(1994,1288149346504106006),(1995,55617339787116352303915025),(1996,7158165463547197448330),(1997,15503065112),(1998,16173875224),(1999,623996742166805819711441789102),(2000,15771222040),(2001,34155622603691405556719630),(2002,66196326490279354777616518),(2003,940906973449409311594649436220),(2004,1080992568866095151),(2005,896339318646770991871876784156),(2006,1053939631262097546),(2007,8929251073900189802646),(2008,73450582460822367719866551),(2009,842273747578863766),(2010,86743895959616699681431581),(2011,2810232856466326990863025949842949489374453934),(2012,134156727894211),(2013,1053904442325606447),(2014,72544183090806216125177899),(2015,41875590804630881580844762849683562510),(2016,1134975281925677083),(2017,981886981737521210),(2018,2329674612335321987952040174553594976192864104722763104290),(2019,1288079524361379857),(2020,1288168046523809839),(2021,1288162548965589039),(2022,1116996623987441784),(2023,1089975026223218802),(2026,76171477315289413982838967),(2027,128649974374415),(2028,579411555725345091605250834479),(2029,38883651293200605806666193920300810287),(2030,614073876825335746999007707183),(2031,594266836196990343381617721391),(2032,569508035411062047207034585135),(2033,41875712499088505114491579032109318238),(2034,343045836833112709596349580863698352078894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574825,get4 s2574825 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574825 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x389a4cbc219132d 0x3b646ca85d509a2 0xa1c604808e9677 0x157c53582d100b6) (w 0x265c6cc81b505da 0xbb4348842d0e46 0xaa41568b3b036a 0x23a439f8ac1052a)) (q (w 0xcb459a4b79827e 0x123425a81311737 0x231445e86a300ea 0x8646cc88cf1196) (w 0x2cec17681b516f2 0x240c09f8691085a 0x28d4474873f0cce 0xab41548295128e))) (q (q (w 0x3343144b799582 0x19f40978131014e 0x366402981b100ea 0x7340da8aa70a12) (w 0x35c47e6848d0a3e 0x22ec3d988c31ae6 0x1ffc43988d11192 0xaa41568b79119a)) (q (w 0x2b144818a111582 0x4fc0f682b90cce 0x80c4de8d3e8363 0x6c46c4824b15fa) (w 0x4fe09f85590e56 0x6c67f18e5d0575 0x2b06693818f1ab1 0x25dc76c8e65132d)))) (q (q (q (w 0x25de10c821b03da 0x265e4248e490f8d 0x2de64258ab70f91 0x240c4cb8ceb0a3e) (w 0x23a43a787230cce 0x30262d38be29783 0x12dc29083d5004a 0x15dc3b2858d157e)) (q (w 0x1e442468ceb191e 0x22c446288bd0d46 0x1c8c0648bc1119e 0x3b4c4a38a3511d2) (w 0x353a637cac50e62 0x233c46288bd0d46 0x31bc1008b4298f7 0x25dc10382250482))) (q (q (w 0x1b141994241827e 0x2b7425b834d0d8b 0x12344798b1500ee 0x22fc45b878b109a) (w 0x251c51a88c710d6 0x31ea03bcabd0eca 0x57409d80771782 0xa3c14680c918de)) (q (w 0x251c51a81b10482 0xdd203bc13f040e 0x157c44442418882 0x230c3c78e4f15bb) (w 0x81c03b88d11192 0x2d8425c40778362 0x95c0ae828b017e 0x2f8a0d8c26b1a4e))))) (q (q (q (q (w 0xe641d883490b5e 0x147c5138b490bfa 0x1d9424d8b79004e 0x3240ae84b70972) (w 0x13440d8828f051a 0x23a43a786671206 0xec616c8947146a 0xa34202815d1cc1)) (q (w 0x1234112822d176a 0x37ac2fe85250a4e 0x36b445f8ed3109a 0xec446387f710d6) (w 0x1d3c3988a351f1e 0xb644748ac5128e 0x28d40d88b128763 0x22f4351848d128e))) (q (q (w 0x2c4e46788cb118a 0x12dc26a84d311dd 0xe540d38f2502ba 0x180428485ad0b56) (w 0x1d3c4788a050bfa 0x23a471b851f091a 0x232445d88511186 0x23343ff8873115a)) (q (w 0xc0416c8b130762 0x3a7203bc077027e 0x2304427896705c6 0x1a44216874f0b4a) (w 0xec6474873f0baa 0x3a7421480c9156d 0x214c2468abf065a 0x17541d888cf118a)))) (q (q (q (w 0x1cfc333890309a2 0x10b44a38a3511d2 0x1dc14a813f0d22 0x23a43a789968763) (w 0x14942348ac8932f 0x10bc11687e30f96 0x1ebc769884d0baa 0x21ac4658dad117e)) (q (w 0x265c1d888c70fee 0x1cfc3988b3b039a 0x4fc4748ac50d22 0x1dc15682a9052a) (w 0x10242d688ee8763 0xb8c54885fd072a 0x1ffc26a84d30f9e 0x123428f88ad10e6))) (q (q (w 0x2814474874f039a 0xebc56e43959c6e 0x141c1ca8b49096a 0x147c24688f1140a) (w 0x230c72f8d711c6e 0x234446488bb10a2 0xaa415683b1119a 0x3f0a03bc13f00ee)) (q (w 0x17f430085a31932 0xec62af8840872b 0xc0416c891d0729 0x33ac10782070416) (w 0x1f42105c5890a3e 0x57414880c9156e 0x1356481896b03ea 0x3d2c26a82110f21)))))) (q (q (q (q (q (w 0x3eec7ed44d590a6 0x1cac13a84d50416 0x1c8c333863b09a2 0x2b1450888e90e9e) (w 0x1afc1ea82168417 0x62432381470d1a 0x7344b3842d1ec2 0x13445a4839905f2)) (q (w 0x16c42508a270812 0x85e28f82d90bfa 0xa3c2cf841d12cd 0x17f42d182170486) (w 0x33ac103830105b2 0x2aa210bc4d10a3e 0xa3c44d84098192 0x1cac4bb82431866))) (q (q (w 0x28a416044d590a6 0x2adc07a85258192 0x167e333863b1206 0x135418082d90fa2) (w 0x1356333890310a6 0x30cc14784091125 0x212c39589770486 0xb642cf87c88c03)) (q (w 0x85c42586010602 0x235c10582bb09aa 0x1c8c3a78a3511aa 0x199c47489471206) (w 0x1dc09f872b09a2 0x330c1708a1e8417 0x102444842178356 0x35bc1218c33051e)))) (q (q (q (w 0x162410382170576 0x1f1a10bc9030fe2 0x168c64c889108ca 0xc0416c8a270bfa) (w 0x1ca4502874f042e 0x38dc28f866711d2 0x82c45e8849116a 0x82e03b813f0e56)) (q (w 0x11942fe8dcf1121 0x287a10bc2e31522 0x149455b44d58356 0xa3c20488948a4b) (w 0x1cac4bb82431866 0xb8c3e54409909a 0x81c20482bb09aa 0x199c48188bf1196))) (q (q (w 0x32742924409909a 0x199c31d89030f96 0x102418082d9109a 0x82e03b813f0416) (w 0x1092204c2251861 0x210c5ab83e517da 0x238c2ea85a31932 0x10b439187270dd2)) (q (w 0x134414a892319d6 0x119c2fd45258a3e 0xf4c7a4459f8b5e 0x3dc1b4844887a7) (w 0x10c464c86c11086 0x17542ed85a30bf2 0x1c8c39386e911c6 0x51c31883d30ade))))) (q (q (q (q (w 0x20f4422851f05ca 0xe5429282150fb6 0xa543bd87bd0b3e 0x7343ce851f09a2) (w 0x1cac15682a9194e 0xda609f820b00ee 0x1dec10a83d3028d 0x15bc2ea85af0b62)) (q (w 0x1d5439488e30ae2 0x329c0e683690eae 0x4fc422883d0fb6 0x82c15682a9052a) (w 0x244a10ac51f09a2 0xb8c3e18771012a 0x32642168b4912ce 0x1d3c2b885d50b46))) (q (q (w 0x3d8439489030e7e 0x85471b866711d2 0xa5403b872b0a3e 0x37204ac4d10416) (w 0x40c7ca82e308ca 0x168c64c88930f92 0x240c32b873f0baa 0x1eb433388e91ec2)) (q (w 0x4fc39580951096 0x1344105829500ee 0x20842af888a812b 0x3bfc3c88fc900fa) (w 0x1cfc2ea85a31932 0x25433388e91206 0x1dc09f872b09a2 0x1f1a04ac20b052a)))) (q (q (q (w 0x147c474874f042e 0x25445e8849116a 0x25603b813f0e56 0x32641fb855f1235) (w 0x894618889481bb 0x8561718a19181e 0x119407c85030e0d 0x85440d80dd112a)) (q (w 0x18ec45f88cb05c6 0x2664474874f0cce 0x25442687cb158a 0x1dc09f872b0416) (w 0x17f46e78dae812b 0x1d3c3e782e31522 0x230c28f885111d2 0x1dc04a88d11192))) (q (q (w 0xaea03bc13f0e56 0x313c7cb40958ab2 0x2b0206ec77b0576 0x53c17c420b9e06) (w 0xc040d88aef02a2 0x1d7c3c541b18416 0x155c4428215993a 0x4ba10bc6671206)) (q (w 0x240c6448c171e1e 0xe5615d83698cce 0x1dc09f85590aae 0x1ec2ab8ba88a4b) (w 0x167e2d28cd50422 0x13444dd8e530f0d 0x199c481859f0baa 0x1dc04a88e90e7e))))))) (q (q (q (q (q (q (w 0x85c292813f052a 0x222a04ac13f00ee 0x1e4407a875f0aae 0x214c3e886671206) (w 0x25603b813f012a 0x210426888ff0ef5 0x3bc51942179092 0x385409780c907ee)) (q (w 0x199c4818c890eca 0x291c5704217842e 0x85a292c3f71616 0x2542ac82bb0aae) (w 0x85204ac13f00ee 0x25444286671206 0x25609f80770aae 0x206a10bc1511d2d))) (q (q (w 0x3c243c7459f8ab2 0x1dc3e785571112 0x4fc42886671206 0x32243b24077812a) (w 0x1e141088c16812b 0xffc0838e891bce 0x262449284cb086a 0xa3c124829102f6)) (q (w 0x156c64480950192 0x1dc209fc2bb00ee 0x1e343c48cd5022e 0x84448381f6822f) (w 0x1d3c09780ef022e 0x199c474896b1206 0x132e17d855b1912 0x32c06680f318f9)))) (q (q (q (w 0x39bc1e8896b0e46 0x1e4433388e90eca 0x1f4444587b50112 0x4fc15d84cb10ee) (w 0x15542ad84ab04ea 0x8947d9413f80ee 0x3acc51983e50b1e 0x1cc4064875f01de)) (q (w 0x199c5628f4d1206 0x36b4442881b0f16 0x1dc2ad813f118e 0xda209fc0770aba) (w 0x4fc15d80770ab6 0x27c07087ac86d3 0x3efc1e88e4f152a 0x4bc7878c9b022e))) (q (q (w 0x23a448186450e9e 0x38604a8c890cce 0x1e4408bc0f51cdd 0x38442987d11116) (w 0xda414a85550ab6 0x38609f80770576 0xb021b4c2ad1d79 0x157407044cb927e)) (q (w 0x19843c540e180ee 0x3842ae82bb193a 0x32c2070c077027e 0x35469f8d9b1c9a) (w 0x36346c18f9f01ae 0x1554125855d1e8a 0xe562ad8394827f 0x89444984651649))))) (q (q (q (q (w 0xb8c07a8e1b138a 0x17e670a865b127a 0x17e43e4851f1f55 0x17e670a865b1422) (w 0x180617180f50581 0x1dc070813f0729 0x1e2c4b88e52872b 0x22fc64e89c50d5a)) (q (w 0x249a32bc84d0f96 0x3d43c8821100f6 0x232c42987d11e96 0x156c72788408cc3) (w 0x1dec62785551096 0x131c215468d8576 0x3ce448d82870b32 0x156c64485f907ee))) (q (q (w 0xaec1ca868d0aaa 0x195c03b80e1027e 0x38409f82bb0aaa 0x155415d866100ee) (w 0x157403b80e1027e 0x2e0419540e180ee 0x4540898dd0827f 0x240c322875f013a)) (q (w 0x8441e88a310e5a 0x22243e78c890f1e 0x23242aa88c30ab6 0x38403b88d1103e) (w 0x154403bc0770aba 0xa3c5d08f2e81c3 0x1cc464487650192 0x99a08ac5a5158a)))) (q (q (q (w 0x8344ee42678b62 0x23043c680cd04ce 0x21bc45487b10f9a 0x8940ae81fb022a) (w 0xc04147829105b2 0x4bc10380c9014e 0x3846448c170eca 0x199c4b5890b12e2)) (q (w 0x38603b854d0576 0x163c1128a3f12c9 0x2a54216842507ca 0x298c2c341158b4a) (w 0x28cc53583ef1e7e 0x4544558fcb1942 0x324077898b197e 0x15446448765025e))) (q (q (w 0xa5415482ad05fe 0x1cc4485897101c2 0x38603b82bb158a 0x16445da85a90471) (w 0x18b4519869307ca 0x29c06680ef01e6 0x1ec3b2812f0192 0x1ed43c88fc9091a)) (q (w 0x231445e87d1119e 0x1cc4070880310ee 0xaec4858ac512e2 0x1dc2a682b904ea) (w 0x16342468fd8814f 0x38656287310b4a 0x3843e68601109d 0x9ac18082071fc2)))))) (q (q (q (q (q (w 0x27ac5778d59044a 0x38615d86670c76 0x3d4a08ac5511e65 0x2a5421681150192) (w 0x99e15d890b12e2 0x1f344278ef91181 0x38414a8267072b 0x38615d86670c76)) (q (w 0x214c3e88ee70f21 0xaec485897101c2 0x29e05380770a9a 0x16445da85ad0471) (w 0x28cc46183e5091a 0x2264316854d0d26 0x33407780f501e6 0x4bc60880c90196))) (q (q (w 0x1ec4b887310eca 0x1ecc3c7890b158a 0x1ffc03b82750f9e 0x207c46688d110e6) (w 0x1dc2a780a71176 0x54415689e8814f 0x1ef47e3877a81c3 0x154464442399086)) (q (w 0x25c411c8e1504cf 0x195e03b85f99216 0x3ec4330c763162d 0x1cac32b868d87ee) (w 0x1dc7ea82bb0a9a 0xc0b740a7814e 0x4ec320868f0ce6 0x126c24f8d048c83)))) (q (q (q (w 0x75c12e81830c82 0x245458382c303f6 0x24f4508894f0356 0x1906081865b0cbe) (w 0x29e03b854f014d 0x85a32bc1710519 0x154c0534217855a 0x360c6f0407780ee)) (q (w 0x38a053c2ef12f6 0x203c3dc877709a2 0x202c40b881d0f32 0x206c40f88130fa6) (w 0x3241118181012a 0x170c10382ff1ed6 0x25603b80a70aae 0x33b46aa82ad1e35))) (q (q (w 0xbbc05385c3012a 0xc447ae409580ee 0x1cac0e48a8d01c7 0x3da4169805f0aae) (w 0xbbc04a824b1baa 0xaa4761409580ee 0xbbc50a8bb91e36 0x17c07181c88ce7)) (q (w 0x375439582d30b42 0x254339854d0496 0x26f204ac07705de 0x38e1778de503fe) (w 0x30aa339c46f1ec9 0x2c7c6cc82871bbe 0xab46ee8ee31e7e 0x157c0718ced1aaa))))) (q (q (q (q (w 0x2542ac82ef12f6 0x2b3c78d40e380ee 0x1cac5bb8203036a 0x38c2ac824b1baa) (w 0x1dc17780950aa6 0x38e17f820a812b 0xed45f14203812a 0x4bc066849f0a42)) (q (w 0x2afc286842f0862 0x3d8407a8ab71a0a 0x328437281ab091a 0x381c7138d711c0a) (w 0x242c4b88ca71db2 0x251c51a8ac51422 0x108c1e084888417 0x27f42e2841308ea))) (q (q (w 0x11d45ec8e28876b 0xed453e86110906 0x82c0ab85218ac2 0xc046aa8295055a) (w 0x80c04a82bb00ee 0x6ac78787068407 0x8447cb420b89aa 0x37410588bf0f12)) (q (w 0x80c16c82fb0cce 0x3cb2101c0950576 0x355426aceab0192 0x80c2ab85c301c6) (w 0x38e03b80950576 0x80c2ab85c309a9 0x38c17a80950576 0xcdc67740e380ee)))) (q (q (q (w 0x33ac211851d061a 0x3f845688729085a 0x158430c8fdf1fba 0x81c24085a30952) (w 0x80e15d80770602 0x2bba26ac46f1f61 0x165c10146919652 0x38c18084810d22)) (q (w 0x894583420380ee 0x55c516894a8f0b 0x33843088311050e 0x384a3dcc5990b36) (w 0x262c51680ef182a 0x8941438597058a 0x1df47c947d38952 0x4ec054825d0476))) (q (q (w 0x3e5438382c500f6 0x1f4c6188e131c2a 0x238c7778eed0356 0x199c4a389710c76) (w 0x1cac2c482751216 0x13523bec5a3052a 0x1bc1d544d587ee 0x252c4c483c50a82)) (q (w 0x29242158a2b021e 0x165c049898b145a 0x1be2548287049a 0x1584101877d0f71) (w 0x38c04a82bb0e56 0x152c420420380ee 0xc021e2c851109a 0xaec10185570d9e)))))))) (q (q (q (q (q (q (q (w 0x129c049859a8a97 0x1b3e57c860f1b36 0x1e7462783c50ef5 0x11bc7af84d4878b) (w 0xf1648683c48efb 0x22044dd8e6f0f0d 0x1df41e2cc89078a 0xaa415686cf0b46)) (q (w 0xaec10185570a96 0x80e03b80e3012a 0x199c4b8820b1ca9 0x135415d80dd1216) (w 0x13445a940dd8e56 0x1e74627877b1082 0x3224428884d1092 0x11bc79b84d48417))) (q (q (w 0x3224486454b87ee 0x3742ab820b0a96 0xaec10182d905f6 0x37603b80e3012a) (w 0x354c1008d1f19c1 0x55417a82a901c7 0x164452884ba8407 0x109421483e5065a)) (q (w 0x30402386748417 0x2a6c07487dd02da 0xac06480d701aa 0x272455f84b70416) (w 0x1d2439f86510e02 0x20f426882750bb6 0xbd4071416d8fb6 0x5b414a8d25194e)))) (q (q (q (w 0x213c246821703da 0x1852071c5591096 0x329c4fe82f70a82 0x38c2418a470406) (w 0x20fc3ce87bd0ef6 0x1dc2ac8217108e 0x32840ae8d4e81c7 0x3e520b6cd271c0e)) (q (w 0x80e4d8815d1d36 0x1854196848316dd 0x81c675851d0406 0xbd46a98a7d1a52) (w 0xa542d18d2502da 0x2b444b88a350e52 0x242c4a386191ec2 0x156410b84d101c6))) (q (q (w 0x157c44040e380ee 0x5b64dd87871cde 0x38e04a80dd01c6 0x1e3c07a8e6f15b9) (w 0x25407188510f9e 0x3bac42040e381ba 0x212c3de877b1086 0x384c3b042038abe)) (q (w 0x166c670822505b2 0x2b4414a85a31a4a 0x22022a5c2031ec2 0x1f1c3c388911dd6) (w 0x3bac44445db916a 0x230c3e7878f1132 0x157c2ed854b0c2b 0x1cac04a80e309aa))))) (q (q (q (q (w 0x38e03b80dd0ab2 0x2b1442180ef1401 0x157c4208eeb1cde 0x212c3de877b091a) (w 0x1dc06e8559109e 0x2fc488454b812a 0x2c2419683ff1362 0x3e5406484250852)) (q (w 0x15bc28e8b588ca3 0x11bc24483c91a2a 0x28d4394855f0ca2 0x242c4a3861912e2) (w 0x38c21684d10a96 0x82a2a5c07701ba 0x2af43988a350192 0x123407a8ac5128e))) (q (q (w 0x233446188510f9e 0x156404a816d0a96 0x5b6071842d01ba 0x1d14102892b19c1) (w 0xa4414982ff05f6 0x10a419689b102ba 0x38540648075084a 0x251c4b88a351f2a)) (q (w 0x156421682031216 0x157c2ed861500ee 0x254071816d09aa 0x1dc06e85590e56) (w 0x5b62af888481c7 0x38c4858971042a 0xaea06ec09501ba 0x242c0648971022a)))) (q (q (q (w 0x13542fc40e39eda 0x1dc2a6872b01c6 0x154c04a82bb01ba 0x1904749409581ba) (w 0x3d0c05340dd8112 0x38e03b80950aaa 0x3bac17b86731085 0x1ef43bd8ca71082)) (q (w 0x249a08ac84d1096 0x80e6448c9b1e0e 0x25ac0978f0f03ed 0x6ac485866712e2) (w 0x1e22105c2bb1912 0x82c44187c9022e 0x15541b4855b022a 0x38c03b8f8d012a))) (q (q (w 0x3bc1b28864822b 0xfdc237845908aa 0x1dec4208eeb1086 0x45e426884b0f7a) (w 0x1e0a105c46f08a9 0x10aa2a5ce131f46 0x115426380611e82 0xfdc23784d508b2)) (q (w 0x3742a588948bb7 0x32242c481ab0406 0x5bc338871a81bb 0x7e4015852d09ba) (w 0x68c1b38c8f0aea 0x2194394894f1346 0x197c10883d11c4a 0x230c44187890206)))))) (q (q (q (q (q (w 0x3744498e55117e 0x156c64481170bb6 0x9d407182bb022a 0x2542aa84ab0bde) (w 0x153c04a855d00ee 0x3346e540dd812a 0x9740c1867881c7 0x163425b850900a6)) (q (w 0x147c24689c30bfa 0x13444098fe51032 0x1cfc4e487110e02 0x205c473874112de) (w 0x206c40f881d0b4a 0xa340fe82d0822b 0x5be0da8e0a822f 0x7f610d8d9d022d))) (q (q (w 0x261a101c24d1bad 0xe1c2b044dd81aa 0xf24430452d8712 0x2edc6328c668a97) (w 0x125c083852d0386 0xa4c05f8b428a5b 0x92447a8bbc8bf3 0xb541798dfc8c83)) (q (w 0x19440dc8dfc8ca3 0xb4c12481408ca3 0x247c1a2467185aa 0x19d61ab83448ce7) (w 0x356a33cc24d14c1 0x30b41ff8321081e 0x9343fc85a0881f 0x19c64ca86708e37)))) (q (q (q (w 0x233c7a58a171189 0x1fe46234741917a 0x1f4e2a98c468efb 0x2d42407c48d1ae9) (w 0xe444ec48138872 0x2f2c5788cee902f 0x2d0a40cccfd0656 0xb24149481f8016)) (q (w 0xcf47228819103e 0x10a422783ef0072 0x35c21c84251b92 0x44240fc813001e) (w 0x2b9a088c00b0012 0xffc57484130ece 0xcf40888a671956 0x10942148e450072))) (q (q (w 0x204c40f80d70872 0xabc7db41118016 0xcac5e48c949027 0x10a472283ef067a) (w 0x3c06b8439084a 0x11fc43d41118222 0x10a41a0881f88fa 0x44608880d70872)) (q (w 0x1d0a430cd891bb1 0x350c66448d58a3e 0x241fb8a49151a 0x31a41e348d781ae) (w 0x43c19588ef86f6 0x28b41a08c3f0abe 0x258406b800f0016 0xcf41f148f588de))))) (q (q (q (q (w 0x3c52384290912 0xe8c6a1845a91ff 0x23d447f832516b2 0x35c088846f12c2) (w 0x1d1a47ac72b11ae 0x239c246851f03de 0x229c4598d9309a2 0x22bc44f88a31156)) (q (w 0x10b430b8a470fda 0x1fb41ec88ee8fdb 0x235c088800f0016 0xd042148a2d0e56) (w 0x21fa477c55f01ae 0xfbc5c948ff88fe 0x3c52380370852 0x244623f8880920f))) (q (q (w 0x33444458f0711a9 0x10b423f8883110a 0x23547a8803691ab 0x244408889b301ae) (w 0x23d44778d411356 0x1cac46b80d70016 0x23be2af80a691ab 0x158466582c91bbd)) (q (w 0x2f441d1845b11de 0x2584483832516b2 0x235c06b811108de 0x1642477c8d50e56) (w 0x24840fb88cf0a02 0x25ac26886171246 0x27ec39f89c90e92 0x1e3466a8c7e91eb)))) (q (q (q (w 0x1cfc4e488f50422 0x278446248f593f6 0x1cfc4e488f51182 0x293c76948f593f6) (w 0x208248dc6171b5a 0x22f208ac617022a 0x246c47a88b914aa 0x32c5dd48f58c2e)) (q (w 0x7dc0948aa7035a 0x1cd44b58903140a 0x84424685910e72 0x232446188cd0f66) (w 0x21cc3c788bb11a2 0x89408a88f50ffe 0x1d40188293052a 0x116c1e38a3d01de))) (q (q (w 0xe4423683d906f6 0x44400e800f0fda 0xae439588d70882 0x28b41d688ef11aa) (w 0x10a42168a4907ca 0xc62af80d70682 0x220c4438cd118fd 0x27ec39f89c908fe)) (q (w 0xa4411282951236 0x10b42b081771996 0x244408889b301ae 0x23d623f88848683) (w 0x15845258c3708b5 0xe401982930522 0xc9423683410852 0x23bc01888ff120e))))))) (q (q (q (q (q (q (w 0x1cac46b80d711aa 0x1d044f083948063 0x89449e8a110e62 0xbfc0fc828f0d06) (w 0xd941d18587040e 0x26cc6448d4308b6 0x241c2368bfd07be 0x574018855111fe)) (q (w 0xf940888173197e 0x1cac46b8b431472 0x15444d5800b01ae 0x14fc7ad40398062) (w 0xc7c17f82ad19e6 0xd0462d8e3e8683 0x44401c80d71b06 0x23fc06b890707be))) (q (q (w 0xc42a980310aa2 0x153c27d82908063 0xd0c1fb8499099a 0xc40bd8b7b16a2) (w 0x26d4483403181ae 0x146a01cc3f71616 0x129c47f81c5070a 0x350c64b41c582ae)) (q (w 0x125c00481c5120e 0x71606b80310072 0xd06483855711fd 0x3d6c27dc539176d) (w 0xa4c15482ad059a 0x13ea29cc3270522 0x35c1478ddb059a 0x6ec27d4741864e)))) (q (q (q (w 0x1d041548f5a89f7 0x325c193853902e6 0x35c01c837f09f6 0xc40e283410062) (w 0x1554018855901ae 0xfc45c940318062 0x3c52380370852 0x71617b87b88073)) (q (w 0x1e0c1088e130c65 0x224c42187c31136 0x22421a0c47d112a 0x7141a044fb88fa) (w 0x90c3a282ad1eb6 0x44439582930522 0x14cc524803109f6 0x71606b8039063e))) (q (q (w 0x3a3430982f71eb5 0x18ce23e889a8a73 0xe8c52b85390681 0x1cac0e28173147a) (w 0xf64524803109f6 0x35c01c831f0a66 0x3b145c340398abe 0xe412588611996)) (q (w 0xffc39581110012 0x207c61f800b1492 0x223a01cc0d70062 0xc401c811188fa) (w 0xc7c29a8b048073 0x7162ab881e82e7 0x207a01cc0390062 0xe401883418aa2))))) (q (q (q (q (w 0x14e62ad881e8073 0x1be2018c0390062 0x185c370894316da 0x1d06695832a8073) (w 0x11b42358b1712aa 0x3e94517845508de 0x19e44da8031050e 0x1ee61fb8a8d0b42)) (q (w 0x28ac0a1846d1359 0x26d401887b91316 0x1ee61fb85a10cf2 0x2c5a430c47f0fcd) (w 0x29ec523846f0bda 0x26d45f38a8708b2 0x1d0434648d587ee 0x115426a846d08d6))) (q (q (w 0x218400a88d500c2 0x2a343dc8c2d050e 0x26d401886790b42 0x11fc44544d587ee) (w 0x2d542ac8aec8d1b 0x11ac1958e330b3a 0x5141c4845508de 0x2c2c523803117d2)) (q (w 0x26d426a83130e56 0x3224094474187ee 0x28bc19b80ef0f73 0x23542ac8c8a91ab) (w 0x26cc55f87091206 0x1d042ca82870bd6 0x38cc064832d0916 0xcac19b88f51222)))) (q (q (q (w 0x5141c4845508d6 0x1094469803117d2 0xc4c3958b0b148e 0x17ae1fb89b509aa) (w 0x31e23a0c47d0fd5 0x18c7b182ff055a 0xab4723405980b2 0x1641e38f6305fe)) (q (w 0x3a34244874b0c0a 0x3543a0881f1326 0x16625480310bd6 0x2d546868ce3161d) (w 0x1645768ae911ab 0x12a420e8421021e 0x207c2cd85a10efe 0x17ac06a8741002a))) (q (q (w 0x225202cc72b0062 0x81c0cf48d788fa 0x14742a087430026 0x168c02b83ab008a) (w 0x13cc1be8599078e 0x10dc20f8a47083a 0x25840878489085a 0x1166b08b73002a)) (q (w 0x67e523841d1369 0x210c3c18e131eed 0x13ce23e88931022 0x235c638881185b2) (w 0x165c40f855f0aae 0x252c0cf83370846 0x35844d7804508ee 0x3a34125828b050e)))))) (q (q (q (q (q (w 0x155c2af872b00b2 0x1d0400a881f09f6 0x44446b803101aa 0x71439540458bd6) (w 0x13cc3578842833f 0x16412586af88fa 0x11431988d70abe 0x1162f5881f0aae)) (q (w 0x235a02cc5b715cd 0x252c30882d909e6 0x1abc46b44f38222 0x25942cb84f30c66) (w 0x28b44c5855f17d6 0x23be01885eb008a 0x1ba483c94b0911 0x90c2e48291055a))) (q (q (w 0x1c044d8815d086a 0x168c21688e70e7e 0x10e44d7842b065a 0x23bc2d08599084a) (w 0x11427d88d70aae 0xfc451540458bd6 0x112037c3d9021e 0x341a022c5eb033e)) (q (w 0x11440f419f849a 0x1d3c7e240458bd6 0x1c5438888e30e46 0x185c4e18aa7085e) (w 0x90e246851f09a2 0x2532126c55f188d 0xed430685470212 0x52c0a1814d163e)))) (q (q (q (w 0x218423789570282 0x2ba20a6c0450062 0x10e455885eb821e 0x255c0188861029a) (w 0x28aa0a6c46f12c2 0xfe45b38c2d06f6 0x11bc4b0814d01aa 0x2044308414d8062)) (q (w 0x157c7c683b50c82 0x28b44a580450062 0x44400c881f01aa 0xfcc515481191ae) (w 0x20421f9ca2d0032 0x252c1f983d915d2 0x1d0400c80d5145a 0xc40a6881f0222))) (q (q (w 0xfbc20e8e6c829b 0x2b8a408c95708aa 0x312c2e9832d07ca 0x1c044e488e3157e) (w 0x123430b874f0eaa 0xd9412148ef89a2 0x4d439088110f2e 0x169401883030d66)) (q (w 0x23bc01c845f1312 0x1be437089430b4a 0x263c22a40398062 0x90e08783ef026b) (w 0xc0e21c895715d2 0xc6460f81431a19 0x11ac5b58bcb06b6 0xe437a84390606))))) (q (q (q (q (w 0x1b34364872110c2 0xe60a680450062 0x228c45989c3115d 0xfcc44f88a71156) (w 0x1fb21f9c36506f6 0x2d9c23686b38abe 0x10b421c843707e6 0x3541fc84dd185a)) (q (w 0x11401880390032 0x19043574039829a 0x207c06a855f0062 0x224a1f9c8d70c66) (w 0x5341f9464188fa 0xe601c80310e82 0x3d1a0a6c55710c1 0xc40a680d507f2))) (q (q (w 0x11f43c1414d8072 0xe40a681c487e7 0x116c083824c8073 0x4401883871022) (w 0x29b20a6c46f12c2 0x258420e8a4717a2 0x79c7b246c988de 0xfbc5ac854702aa)) (q (w 0x2d8a390c46f1542 0x1b242448721064a 0x95c686479788de 0xe042e0845b020e) (w 0xd7c59f8ae7161e 0x1e5c21c8ae916aa 0x11bc4b08011002a 0x1e5e0228039029a)))) (q (q (q (w 0x5c41008d530025 0x41c018877d0bf2 0x2d641c0854108b6 0x11bc4b080150e42) (w 0xc43cb8c2d07de 0x17e60228039029a 0x10e457486730851 0x11bc0a687970bf2)) (q (w 0x53601c80450062 0x123428f8a071029 0x22cc42387c50abe 0x227c45388ab1146) (w 0x93422d80ef1022 0x114018845b020e 0xe41c3814d0022 0x13d40218362849b))) (q (q (w 0xbe456083008087 0xac6e586c48bf3 0x23c44968129157e 0x1ce439a87331206) (w 0x1e4424685910422 0x21dc3e888cf1042 0x33aa339c8bd1006 0x22e440e878d0422)) (q (w 0x1d5c4e4872913c2 0x19cc28f8a270e9e 0x23446d488cc8ce7 0x2782339c6731176) (w 0x230446188c51bd2 0x232c4978ed28d8b 0x1b1433988c91b5a 0xb5416b82d9044a))))))))) (q (q (q (q (q (q (q (q (w 0x5440a782ad0bf2 0x1d4045805d0086 0x108c1e383e51956 0xcac5238347066e) (w 0x1140188617021e 0x117c1d68039002a 0x23bc5c146738192 0x22cc6c988af0d8b)) (q (w 0x227c45388ab1146 0x19ce22f80450ce6 0xf1c0458ba71025 0xcac52c833709e2) (w 0x19cc21c8e45021e 0xe1c0a68015008a 0x934235846d0072 0x22bc47785fa8117))) (q (q (w 0x147c45586171b26 0x10e472246739166 0x227c45388a30ce6 0x11ac0458a2d0656) (w 0x114126845f08da 0x22e0a68039002a 0x291c126c38108a9 0x221a39ac015083a)) (q (w 0x2a9c246875788fe 0x147c2b787230e22 0x11fc44147978c2e 0x20461f28c4a8fdb) (w 0xd9439184551392 0x13442d287970ade 0x1d5c3f6851f0c2e 0xc8c59e8bca8f2f)))) (q (q (q (w 0x12241e487971366 0x1a3447a891111fe 0xe400a87351027 0x22c022814d11fe) (w 0x312c4ef88e6902b 0x10b421c89b30b4a 0x30b41f288131043 0xe400a8031102a)) (q (w 0x1d5c0a6868d11ea 0x22c48887ed008a 0x1b162d286c4902b 0x185c2fd872f1895) (w 0x1cbc2d18d568e5f 0x147c5b58d2107ca 0xe400a846d148e 0x117c36289b311fe))) (q (q (w 0x1fb40228757102a 0x244447a814d0d1a 0x240c094408b8116 0x26cc268856f0e5a) (w 0xf241af8b551912 0x291c19580c90912 0x147429a89ab0efa 0x3bc02f8bb70ab2)) (q (w 0x2e1422a845b07de 0x114018861708de 0x244447f8389002a 0xe4045855711ea) (w 0x13442d28ad8829b 0xc8c79e89b3052a 0x2bc41e489c10656 0x14743be87350912))))) (q (q (q (q (w 0xfbc02f8bb70ab2 0x185c5c2845508b6 0xe2400a84970062 0x1d5c47a891111fe) (w 0x155c0a6868d008a 0x6c23bec0390116 0x1c0447185d5052a 0x185c2fd874f0eaa)) (q (w 0x17e20d8c4d1008a 0x10840218151055a 0x2edc0de805f08ba 0x23d448881b10a3a) (w 0x11b41958a4708be 0x311c47f846b002a 0x1df42ac80110a5a 0x26cc2d280310712))) (q (q (w 0x53434680450eae 0x6c601c808b0aae 0x326c78386590251 0x6c41e48c8908fe) (w 0x244430b89b309a2 0x3242ab89ab11ea 0x1564008852d188e 0x22c022814d0072)) (q (w 0xabc79d41b18062 0x14b40d88b6b09e2 0x11ac523832b0ab2 0x23fc0a6877d08da) (w 0x54022808b0aae 0x13ca045c0390022 0x71c5c48f8d13fa 0x29b42a080a7021a)))) (q (q (q (w 0x540228437148e 0x207c2af81110072 0x151c306414d8116 0x3e3429083b505ee) (w 0x12241ec855f008a 0x22c40f8111029a 0x6c621b8bd8829b 0xe400a894b0299)) (q (w 0x22c40f81b10222 0x15141d5414d808a 0x16c02e805714d6 0x17610883f280af) (w 0x18cc32088d71246 0x25bc0bf41bd968a 0xc0438182d90592 0xa440ae8ac31362))) (q (q (w 0x107c4b281bd052a 0x1abc02b83c7065a 0x291c087837d0abe 0xc430b842d086a) (w 0x13ec01c8015008a 0x190408888d7103e 0x22c0a68633135e 0x1694408842280af)) (q (w 0x157c5a28fcb0782 0x1c8c48189c9103e 0x12241e4856f0e5a 0x15c28f84d10c2e) (w 0x18cc27d89af008a 0x22c32088d7029a 0x5fe23e889680af 0x15c319845f0d89)))))) (q (q (q (q (q (w 0x235c27d89af029a 0x22c320804502fe 0x2ac4087890680af 0x104c52e8ae8829b) (w 0x2b9c0a68bcb0832 0xe400a80570872 0x22c40f81b10222 0x22c40f8557008a)) (q (w 0x364c28f8ada8073 0x134430b88a31166 0x5400c8740808b 0x147c4e68c4a80af) (w 0x17446b408b8c2e 0x79c4fe8a7c80bb 0x5362378a6d02aa 0xe20dec32307c5))) (q (q (w 0x354617437d8aa2 0xe04083845a876b 0x1cd45238c470703 0x218400a88ff0912) (w 0x13542a98031076a 0xdf440f803919b6 0x107e49f812887e7 0x1f044208c9b138a)) (q (w 0x1f4c0648c8908fe 0x154c4d58031076a 0x1354346854d0fda 0xdf440f803919b6) (w 0xb644978c7e89e7 0x185c16b82d5044a 0x8fc50a80928a43 0x1d3c5ed82d905a6)))) (q (q (q (w 0x11741f28c4b1392 0x41c29080630372 0x2e944d985a509e6 0x11ac3468a470656) (w 0xfcc22f846f08da 0x336c3f684d50eae 0x244447f80390a9a 0x207c1da8861002a)) (q (w 0x2a421f9c03106fa 0x21ec3e0884108ca 0x298c5238b3c89ab 0x207c1da8861002a) (w 0xf841be803111fe 0xe601c83f307be 0x176c264437d8ab6 0x35408280bb0406))) (q (q (w 0x116422a806110c2 0xdf401c803107ee 0x2d9c00988608407 0x3e3405383a306d2) (w 0x15740188a0b029a 0x291c21a80390aaa 0xdf447f89570912 0x30f442040a78406)) (q (w 0x11fc64d87c11e0e 0x80e3468c890fda 0x21841f9c3f91405 0x29c10144c98702) (w 0xe42ae89ab0aaa 0x255c2448a470992 0x29e018837d11fe 0x68417d894503f5))))) (q (q (q (q (w 0x322410182d705a6 0x25ac4e489e1044a 0x32ac5c187590e9e 0x234c211875707ca) (w 0x120c70b832b0676 0x1fb447a88ff0072 0x1a34235846d08be 0x2182279c37d08de)) (q (w 0x2102290c0150032 0x93469a452d88fe 0x155427989aa849b 0x29c1be80390aba) (w 0x2daa053c37d1366 0xcac19d84e711a6 0x385c237846d08d6 0x29c21c8e4515d2))) (q (q (w 0x3b5c26a40a78072 0xdf4053881e89ab 0x1f043008840814f 0xe42a780a689e7) (w 0x151623f8780814f 0x176e69a838908a9 0x11ac1f784dd10c2 0x207c290832b148e)) (q (w 0xf741f083df11fe 0x13322fcc0a70062 0xf8c0ae833b06be 0x14b44b5838103f2) (w 0x8442ba89090e5a 0x126428f85451912 0x21842aa89ab0fda 0x185c24384dd0aba)))) (q (q (q (w 0x207c05383c90072 0x1a342fc88f50062 0x14745aa8a0a8cb3 0x185c2bb8575099e) (w 0xfbc2a282110792 0x121c26e8861049a 0xc405388ff0aaa 0x15744d585f911ea)) (q (w 0x15de01c881f0cb2 0x41c3908bc30ca1 0x25ac48a852d0702 0x322410885770e5a) (w 0x121c26e88610a8a 0xc429088ff014e 0x15543f685f911ea 0x207c32c855d1356))) (q (q (w 0xe9c53645778072 0x137232cc439148e 0x1841cf8861148e 0x15dc1fb845908aa) (w 0x148440f88ff014e 0x15543f644dd8062 0x26cc4d582110c4a 0x38d4191855d0eae)) (q (w 0x11ac346832b0a8a 0x137422f846f08da 0x23fc40f852111ea 0x29c1e480390062) (w 0x20a2018c37d0bf2 0x30ea01cc03108fe 0x1482053c011016a 0xe7c22b437d801e))))))) (q (q (q (q (q (q (w 0x109467280b5014e 0x11fc27940a78062 0xf942c887390c76 0x14b401c8233014e) (w 0x244424387ed091a 0x133c0ae84cc814f 0x15c40fc834308af 0x322410182110992)) (q (w 0x1ca42ae89ab0a8a 0x175c3a4874712d6 0x185c34685a50a3e 0x23fc1be8a47085a) (w 0xe44d98e03053e 0x1a9a23fc8f50fda 0x137601c81ab019e 0x14861778ddf163d))) (q (q (w 0x137429683810392 0x116c077855d1356 0x5345ac83a317a2 0x1fb424c854f08fe) (w 0xdf452384350eae 0x1224701829f11fe 0x155401c8ae91366 0x127c4ee89aa88ff)) (q (w 0x74283850d0aa6 0x14b422a84c906ca 0x8cc11a83e50612 0x136463f8c4b0452) (w 0x1cfc38087111392 0x2ff434685a50bae 0xdf4523842d0c2e 0x1224701829f11fe)))) (q (q (q (w 0x123401c8ae91366 0x127e48887570fda 0xebc202887d17c5 0x1b1441089c30692) (w 0xdf452383910f2e 0x12dc55f802b11fe 0x10b44fd873f0e02 0x134401c8e03053e)) (q (w 0x13763ab87ed091a 0xecc1a484a11811 0xf94283856f1896 0x1b245ac842b0a3a) (w 0xcb401584dd0d1a 0x27243948abf096e 0x1cfc3a387010e22 0x127c47a84d113f6))) (q (q (w 0x1d5c30b87ed091a 0x291c1c88435085a 0x380c14f88ff06fa 0xe457489b30912) (w 0xa021d9c47f1222 0x26ac24fc167019e 0x27ec3a486a10ab2 0x24441d9854d11ea)) (q (w 0x10b4701829f08fe 0x2ba44d980390912 0xf9452a868c8767 0xe9c14f845514da) (w 0x291c4d98e0311b2 0x185c2168439086a 0xdf401c875711fe 0x13765988aa088ff))))) (q (q (q (q (w 0x29c101855d1915 0x13741f78a630bde 0x29e15c837d11fe 0x80e5ac8af10e41) (w 0xb643988bfb14f9 0x84448a8c410d06 0x8cc2a281ab1912 0x3bc50645778072)) (q (w 0xe7c40c845b05b2 0xa546fb45f9863e 0xcac48f8d5d0192 0x1ce4350863b0bf2) (w 0x1574488848d0b22 0x1a3410185771916 0x1d5c119847f014e 0x23d41f287ed0072))) (q (q (w 0xdf426e83ef14c6 0x1d1a053c8ff0766 0x15742eb89ab1cea 0x380c48885a5053e) (w 0x10b421c88211366 0x23d41f280390c2e 0x163c4e985fc8aef 0x25ac4e4896f03ee)) (q (w 0x28c439687230e4a 0x15744d58c890422 0xf2430b89b30b4a 0x298c47a851f0a8a) (w 0x26aa2fcc8ff06fa 0x1cb42ae89030f72 0x2e342b780ef0192 0xe7c26484cf08b6)))) (q (q (q (w 0x204c2fc81bd1a32 0x185c2f7851f0aee 0xf943f683c90eae 0xfbc2a28a6311ea) (w 0xdf41d988ff09ba 0x2cb2264c0a70a5a 0xdf41d9865915e2 0x34dc58f457791fe)) (q (w 0x2eb412a8577165a 0x132434686590406 0xfe401880a70a5a 0x23fc26e83ef14c6) (w 0x3032053c37d0766 0x1d244d5896b1912 0x14b42eb81a10382 0xa7c47a8545176e))) (q (q (w 0x298c1d382330b4a 0x11fc46c89b31c06 0x10b421c8435148e 0xe43ab88ff0c2e) (w 0x80e05383b306fa 0x11642ed80b510c1 0xfbc01b8425074f 0xdf447f83df14c6)) (q (w 0x109458583a688ff 0x6845db43a7806e 0x13261cf8af1189a 0x15de01c829f1c05) (w 0x59c2ea88e31259 0x2444644821109a2 0x15dc2ac85551356 0x1d5c30b89b30b4a)))))) (q (q (q (q (q (w 0x151423f88f50072 0x176e1d980a70406 0x176c19185551795 0x80c23f83a707de) (w 0x17bc05383b311fe 0x16a409e8e768407 0x62c109849d09a2 0x15d42b7858f0b22)) (q (w 0x1a7434c87290e62 0x147448f80c91bee 0x26cc5ac86630aee 0x151427e83c90c2e) (w 0xe4119837d11fe 0x23f4264413d8eae 0x168c4fb421395e2 0x3242f282951bee))) (q (q (w 0xcac48f835f1aba 0x1d5c119813d0426 0xf9423f88f50072 0x1a3432c83a707de) (w 0x23fc1be83b30406 0x3074596413d814e 0x8440b381f90d02 0x15544d589111912)) (q (w 0x151409e852d0ab2 0x1a3432c847f11ea 0xecc1e480a70406 0xdf401c88ff0c2e) (w 0x4f61878dba814f 0x2392101c0cf0f59 0x1144534213819e 0xdec3594045913e)))) (q (q (q (w 0x422187c55b086e 0x33c4e743b38572 0x12340b3858b053e 0x231c41a8dad0f5e) (w 0x11fe01888b7117e 0x1de428f82110e85 0x13264198db91062 0x1eac2d2829f0425)) (q (w 0x4a2109c6171172 0x240c4e48c4b0406 0x169447387490e7e 0x18f43c642038426) (w 0x80c3d888c1019e 0xc423f84c90426 0x2542101c0750ab6 0x4a43c7865f0422))) (q (q (w 0x23243d98e2d019e 0x1e42094c0311072 0x22f43da80cf0c7a 0x11fc10188c51076) (w 0x16c1d981150252 0x3bc1e3855f00ea 0x115422d83e50836 0x255c018830f16ce)) (q (w 0x1544574855b085a 0x14840844115814e 0xf1c2af805b0392 0x2d9c22a845b0836) (w 0x4544b0814d027a 0x29c2ab80a715d2 0x4a605a8ce4822b 0x5360188459084a))))) (q (q (q (q (w 0x11208ac1150911 0x291c45785570ab6 0x4d4022c42d0872 0xf744ab83c907b2) (w 0x22a101c0a7022a 0x364c451889f09a2 0x229c45988ab115e 0x80c1f283ef021e)) (q (w 0xf741e489570ab6 0xc0a045c0a7022a 0xf64022808b1c8a 0x4542ab83c907ba) (w 0x90a022c0a712ae 0x255c02289610cb2 0x20aa022c0a7022a 0xd02045c03108fa))) (q (q (w 0x157c5a240a7808a 0x239c3a381ef022b 0x134428f85a5103e 0x5fc27d848d11ae) (w 0x207c053855b15d6 0x29e0228641135e 0x238c25b8be518fd 0x1c8c39387011392)) (q (w 0x13ec268848d0ade 0xf7446b855b0a3e 0x185c32080a70792 0x26bc2d2808b103e) (w 0x18cc0e2804502fe 0xbc06c40a7808a 0x22c14f8e0083df 0x18dc2098a5c8407)))) (q (q (q (w 0x385c08783230a72 0x288c40f81110872 0x207c053843915d2 0x59c08a40a7808a) (w 0x134439f8701096e 0x12342a888d713f6 0x10b4101855b09f6 0x22c40f817f0912)) (q (w 0x45602289af0c82 0x45202bc00f00ad 0x104c211411595d2 0x43c52383c11532) (w 0x207c08a83dd07b2 0x11402b80a70222 0x116022881f0aae 0x9fc43080c91665))) (q (q (w 0x168c2ce82250176 0x1c5435088e30bae 0xa7c21686170e32 0x23d2053c0391c06) (w 0xd940538aa70a9e 0xfdc22c845500c2 0x122c395814d008a 0x1a3469a8325162e)) (q (w 0x1141fb87ed1366 0x29c09e8488814f 0x1141fb8455136a 0x137409e8134814f) (w 0xfdc4da8455014e 0x1432053c04512ae 0x122c29689ab0356 0x30c43888b2d0e7a)))))))) (q (w 0x168c2eb8a8b0e7e 0x1834309842d0aee 0x34d426e8bd10912 0x255c30b87ed1366) (w 0x11540308365014e 0x45602283f708b2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,98967590600720),(22,127242025229758921382625287),(24,1499231),(27,14497235079),(28,13825204278),(33,5030631862445675805811126671048838),(34,16242147423),(42,126033247002113479417102347),(43,14631329887),(44,75264598469620858676224200),(46,1080983763712090159),(55,8966144555450740785302),(59,1135043457821179998),(60,100949106390483070995275783),(69,14630510646),(72,13825851535),(73,1026919683100868776),(74,1117019163707048030),(83,9298276034514828091487),(89,127242468005662085500534803),(99,10183021592041931055122),(110,136351723815006),(112,1135039609732260009),(113,123615100178951894835863575),(125,14351864159359312551942),(127,14351864157160289263626),(134,14631256219),(135,1026937277300465858),(136,15369715807),(138,9150639023833719881823),(139,56826413432934087280435375),(148,972892980448026775),(154,8117553799511947223247),(158,1026941126128033995),(159,69823878770936528233922754),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,14905419600110310195234),(164,873791246241448070),(165,873793445264703622),(173,107214464712872),(182,131953140301902),(183,8412557569709665771688),(185,9335151508814030282946),(190,70126220951342822276407470),(191,133055537627231),(195,7302553858654636807934968194465862),(207,133605830877331),(216,133055538389193),(217,10994736881380184383498),(222,76171514204273410609627340),(226,15772368991),(227,1053944579064430763),(228,1053937981860438154),(229,4787228084062333391904306187575434),(244,8744666513181148037259),(247,100065692762255),(254,564557484327566339441213956268),(257,119854888378425),(261,139102919475402),(263,13577348635934796931113),(266,1288161447306461263),(267,1089973376687399081),(284,1288149352678113327),(285,11289920813158069854226),(286,282270278373146871828672757766),(288,12175837419852752576522),(294,8634067138824709456011),(296,837769598330101906),(297,1089973376620331187),(298,1089971177462849682),(299,1089973376486105234),(307,16173621263),(324,626472924366146514227314466984),(338,247605237042488134778759692312),(339,297135834677144667480610062360),(349,11677712430),(366,11585118260682304167978),(395,14794739153262386675778),(409,1468216364308684806),(410,1468229558448218118),(412,7674777890850203615367),(416,16175022175),(418,1035941177416278150),(436,1089998115900416169),(442,12175256455500821782538),(443,12175328513094859710474),(444,12175328519691929477130),(446,13826023519),(448,990912328303599755),(453,1053962173398221003),(454,1053955576194228362),(455,1053962173263995018),(458,94909606117824641413038127),(467,71032509456158975961186399),(472,102266326073402),(474,8486488675486767669382),(482,41210936217155580590259988228173709359),(489,122407908650548009959440401),(501,1522266157712302098),(502,1522279351851835410),(505,120960977428627),(511,1089990970819895442),(515,921139219441970303187357696050),(516,133605831172147),(517,1139547611231649980),(518,130568268577384601418874900),(519,73148498570856949995421830),(522,8523422703179470684310),(527,173174826385422),(531,9039999095636198211734),(541,9187559540726467076264),(545,1139547609419415733),(552,995407130697097386),(555,1040455772024938535),(568,9335079443522806939842),(573,57491443542417847953778846112267059206),(576,9335151511563211866289),(583,194620672491619),(584,194621209362531),(585,194621209395299),(586,76473745663680668939780273),(587,16242229475),(588,16242262243),(591,11437445227251558113305),(613,1292566082363998234),(618,7707909931336695899347637563793486),(620,13208413748962376736809),(622,70730278001252020065517762),(623,13282160193960348811304),(624,297137347494716228791800496162),(625,13282196226605859799080),(633,11585483122075807367218),(634,1117024664621465768),(635,1080992019110232232),(636,1117020816129196200),(637,126458467762271),(641,517286689427102108695301729244003095109658),(650,130305953980587),(658,601709891971126388096771883202),(662,113262180687930),(663,13429788193594314162220),(665,133604085973038),(668,15503933535),(673,1135039063399416012),(674,13825204240),(675,1080994218401956012),(676,1135037413930541228),(677,932356183070220359),(699,113257818611769),(705,12617973809),(706,130307833077937),(719,131957166833710),(729,13872496542763753201720),(737,1139547061408850093),(738,1117027414004367540),(739,1135041812513849524),(740,1135043461982617780),(742,264947581521500075432001847310),(750,1135041812513890484),(753,16980582641),(757,9187505490382905008322),(768,1414199006430904349),(778,9150639022733335134321),(780,28455207006),(784,1837539574789636208),(785,14351864145614343323654),(787,14499438098204019736582),(788,14647012050793696149510),(789,126033542186047456325828627),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,138553095848031),(794,20106865613482366968483541731550371862),(795,75264635363109006095352008),(796,1771099121151069306894),(797,3547451),(799,14315123789751604543522),(800,128657491050591),(801,3481873),(802,3547409),(803,14647165183078376472610),(804,14794739135668052885538),(807,3449113),(808,76472970648196653763477643),(810,3416349),(811,828762948696924329),(816,9298276039463033086162),(817,626472622208501129054197973186),(818,14499591248083033849922),(819,28992077918),(820,1801510777770672240),(821,1819525176280154224),(822,3187043),(823,990912328437547147),(824,58639839069354977142194310),(825,5111781311528167699887470011998300),(826,1035942827086372998),(827,3468240117676453863438),(828,1094498968963309715),(829,3219755),(832,3383599),(835,4722789847075960176654),(837,316946806048744545341571121166),(838,138552290541663),(839,282280554095039643588122443794),(840,8486331036855090684078),(842,3219787),(843,1914089222441615402),(845,4722789852024635015190),(848,3547447),(849,9298276032309361516649),(850,1026942225773822146),(852,284758551601710761349782781978),(858,3252579),(859,2028448957264014187361744988487686),(860,3252563),(861,14647165200672710262850),(862,3318091),(863,14942313105852063088706),(864,15052993570294320398402),(866,309521584070648513799190732892),(867,3187019),(870,1089951383434608754),(871,76473561196237180246589608),(872,3023183),(873,2842959),(874,76171514204269013099806900),(875,3514703),(879,3187027),(880,1080944184179867760),(882,98967590600732),(884,3383643),(885,9187505488733436240066),(888,3514715),(890,1116972981198831736),(891,1058466323049701515),(892,1053922586415644778),(893,414381198463688726),(896,3383655),(898,9187514492084198899906),(899,4722789854223926640666),(905,2973999),(907,32342381650910975959195695),(909,8966153571994233585811),(911,307042983687456028022492430370),(916,3481969),(917,15705358563),(919,2535588437306175303799484397092946),(920,3416435),(921,3449203),(926,1859759),(930,136355885244595),(933,136355885326525),(934,118761216123083),(936,626472622208501129054533615810),(937,4722929496601049923644),(939,133054732320863),(941,15975398314778928013338),(942,34458075586179676921987090),(943,157235464585233),(944,4722789854223926706202),(945,133605831188693),(946,70375052591118),(947,1121530463808848081),(948,837771247530205330),(949,118761350127763),(950,282282369181081190045405478946),(954,1121529362753642697),(959,133605831123122),(962,11585361481452877209647),(987,4722848418613416312911),(991,34714767393885933500583382057903757640672481845282),(1002,100065692762251),(1004,819735405792378934),(1006,837749804301860922),(1007,4612194984015461744688),(1008,977397129965658290),(1009,2454431560583041301546289728946210),(1011,927821796849270862),(1012,539769061058762446553242501160),(1013,981864992377716826),(1014,128656685744223),(1015,104575551798932480008347677),(1017,1053937981860438171),(1018,2332724719933924086383570313297926),(1020,1035943925054292115),(1022,8043627195683594133650),(1024,8633918497494601515146),(1026,1135006073687965820),(1027,74055672631994578025996458),(1028,13208386729564038815814),(1030,73450766779625073846632568),(1031,109412029908202684592807978),(1032,13651540937845836177511),(1035,3122383375952297372136621685297776514333548554),(1039,14631419999),(1068,594245071879327059109264850984),(1070,1080990361251618863),(1071,1053958323832209555),(1074,508950193568432145),(1129,133605361385670),(1130,5111783786803820740778642877374642),(1131,131956025983071),(1133,1360113478899417105),(1134,3383583),(1135,16624574905800796888285198),(1136,3468199578132176617486),(1137,3449209),(1140,27717009502),(1141,1094495120471482569),(1142,4178485897518167874120957206847514),(1144,3481959),(1145,38689869460746878073749542),(1146,131955220676703),(1147,8486461656089570640066),(1148,1058466873409683663),(1149,133605428519114),(1151,15369617503),(1152,133605830647955),(1153,3547423),(1154,11142297321521979711530),(1157,28723642462),(1158,981855093819662350),(1159,47690983415062888520269550843301691418),(1160,126457662455903),(1161,157236270161934),(1162,11142315338119512449038),(1163,113812808974352),(1164,8965991420966902775942),(1167,14027399318),(1171,3468204084480851525646),(1172,9335174031210683580598),(1173,139104596893867),(1176,3481935),(1177,4722848418062922276878),(1178,232756908816962640674497576974),(1179,3449143),(1180,15532703475857474396182),(1181,232760536037143348928926007322),(1182,3416379),(1183,2580767),(1184,4969712802281476021418593589100570),(1185,1134987379708313724),(1187,28186771550),(1188,133604756594739),(1189,1139536064882999490),(1191,3481903),(1193,1396217593001721878),(1194,13087752347),(1195,14765744323),(1196,3383607),(1197,777500098112323837167787278395),(1198,10588949044705714552854),(1199,1292563883072208918),(1200,16980418780),(1201,1292563883072307222),(1204,38689426680315922522431502),(1205,3547439),(1206,76472970792326687528386754),(1207,3416445),(1208,3514655),(1209,9187573042176412975271),(1210,93698687838172068329078806),(1212,14315123807345938333762),(1213,16980418748),(1214,990912324880752787),(1215,1139547611231617208),(1216,102816686686381),(1217,133606032556210),(1218,139100771729562),(1222,132503769120943),(1224,18136064257745605194104854),(1225,1139547611231699122),(1228,3416411),(1229,4464359791306752598030),(1230,1135004421198839854),(1231,1139547611231748312),(1232,2744607),(1233,360331405596770321),(1234,138554572283928),(1235,16712007864),(1236,1058448728716075162),(1237,113261375381550),(1238,990912328639307915),(1239,136354072559711),(1240,13208413754460270542886),(1241,136353267253343),(1242,16309330130),(1243,3468204084480583057422),(1244,1035937327380496551),(1245,126456320278555),(1246,102816619602090),(1247,16711983288),(1250,94905289007684416478355482),(1251,136351858475181),(1252,3383667),(1253,1400682712608161842),(1256,103366642786347),(1258,102816753819802),(1259,316950433453554850310979813432),(1260,3122240455364105195389349438561857214248787978),(1261,16616688715103144019930474951534026758),(1262,2170465435547780508135207559380998),(1264,13651153631026661179442),(1265,1099011912761753775),(1266,32340979549720044529565710),(1267,9297996783847455719596),(1270,9150639005139001606187),(1271,355825057190330382),(1272,13208332681418425950255),(1273,31133455732197912253612054),(1274,14020592919508079771708),(1275,1400683263504826418),(1276,1661854653933207566),(1277,113643491664804369251631160),(1278,1117027414004408500),(1279,139102986346675),(1281,990912328639144083),(1282,3481963),(1284,139104060407989),(1285,76473708765686722736128212),(1286,11585073225236054728730),(1287,109411771653779054783848495),(1288,3416427),(1289,284758853980834193189330411567),(1290,132503769112745),(1291,13355960682153647882282),(1293,14698438810),(1294,136901815623856),(1296,9298086821201158496334),(1297,132505916866767),(1298,139104597278907),(1299,14020088508102268911676),(1301,1026936177654595734),(1302,13893181590),(1303,133605361270938),(1304,13577366650333239574576),(1305,120410617364630),(1306,3449191),(1307,3023159),(1309,1026942225169875094),(1310,936862535503896711),(1312,118761349931155),(1313,14094508182),(1314,121510532128966),(1315,125358889861314),(1316,115462613680263),(1317,8412706208291061588118),(1318,1121521666105114818),(1321,1026941675279843522),(1323,1026942225236975816),(1324,76171514204269013838266580),(1325,8356969316130658788217708012601392),(1326,118761350373583),(1327,2028404386284037923462673126735878),(1329,1085492868750647490),(1330,9298280542513307254996),(1331,1094477526070509718),(1332,1094477526070542490),(1333,102815948423322),(1334,9335169527061367455961),(1335,9335174022963406774466),(1336,873792346357121158),(1337,1121530462131003561),(1338,133605361385622),(1339,626468692609219500911581560987),(1340,492728548786953075409384194062),(1342,139104597270716),(1343,136905573867689),(1344,136905573990569),(1345,100059182391311),(1346,100067235512335),(1347,120410617782426),(1348,9187573055923462799573),(1349,103915862581386),(1350,1094498968359362743),(1351,2842911),(1353,4722911482202540408888),(1354,4612231017210527285304),(1355,4722789871818260496410),(1356,9335151511563212128460),(1357,84629271881429188815798289),(1358,2028466290842674116885172300431366),(1359,16711827606),(1361,3468240117676453838862),(1362,9335147007963584700620),(1363,13356005721448725102666),(1364,157236270161942),(1365,12765709907790410670109),(1366,12765628834750780792861),(1367,136904768684209),(1368,9335174029561080512725),(1369,32342381650910976496230442),(1370,134702725243050),(1371,1288081174434127894),(1372,287236849347507371761057022026),(1373,1099011914909311159),(1374,70375052623894),(1375,13208413754460270772294),(1377,1035925232752582790),(1378,27918336094),(1379,25569525854),(1380,4722929496601989464156),(1381,15200693646216236204092),(1382,3948017612972643278870),(1383,100617260703910),(1384,4464634545523806421080),(1385,8043600130098720235574),(1386,282281160218219458583758716934),(1387,4722789853673566847002),(1391,38690238400127003955519517),(1392,8486475166888452751554),(1394,1121523865061089449),(1395,9187577558973267345608),(1396,16711909584),(1399,8486331036855090659496),(1400,15906570445),(1401,8744783630414852456642),(1402,1121530463808970968),(1403,4722911475605470642232),(1404,139104597401773),(1405,1121523865061335251),(1406,1094477526137757862),(1407,136901479940246),(1408,76473745663674071132086466),(1409,11811659833),(1412,131955691249870),(1413,129207314825421),(1414,127008090243279),(1415,1080992019110232231),(1416,1558296054712582203),(1418,576512434651709457),(1419,9298276039463033012434),(1420,626472622208523650901095186612),(1421,120960977158219),(1422,1139544311153000629),(1423,139100771729578),(1424,136905573990583),(1425,139104597278893),(1427,14942272563556993163270),(1429,136905104261325),(1430,139104060407995),(1431,136905506906317),(1434,14497136663),(1435,1878064824006230098),(1436,309517352055417516911346532366),(1438,69521315274640093655662786),(1439,5132066196407620016681475903127746),(1440,819754099772031030),(1442,119858445148206),(1443,1099011913835569335),(1444,4612194984016132948048),(1445,9187564034979104710865),(1446,139104060350652),(1447,1067478470576660674),(1450,136904768684215),(1451,1558314196654506013),(1452,9335169527061367455956),(1453,111832575132382713950920786),(1454,102816485294234),(1455,8929066404872709161106),(1458,12323321336185217474634),(1459,120960977551507),(1460,13355960682703672369226),(1461,76171514204269013838307544),(1462,114852675792886373922201692),(1463,1089990971088339142),(1464,8929273590249864986825),(1465,139104530219221),(1466,133605831155925),(1470,14496743495),(1471,1121530463808970936),(1473,114852565094406983399596124),(1474,1058466873409495179),(1476,139100771664026),(1477,76473524199153047258488986),(1479,1089975025887764626),(1480,118760745910407),(1482,9335115471767922434203),(1483,101167351947411),(1484,70729097265498520244568235),(1485,14496096279),(1486,1094478076094881962),(1487,133055538405577),(1489,1666447868389384242),(1490,9298280542513911234761),(1491,5111783787408652625982783657197736),(1493,9335169523209788121261),(1494,1139547609687875765),(1495,8929070911221921120426),(1496,626471715514145429128184512692),(1497,1094478076094660755),(1498,4722888963654916227154),(1499,1090000867967975594),(1500,9335169527061702738093),(1503,1135041812513849533),(1505,1121523315305275561),(1506,136904701575337),(1507,1139536064883138754),(1508,16711786699),(1509,5111783787408652626005325860470984),(1510,601707171482019217629267410998),(1511,1288081174165667865),(1512,130306826453197),(1513,8929206035155674325193),(1514,1094478076094898330),(1515,1139544862318100653),(1516,1089990971088298185),(1518,102816686669997),(1519,73450729886136926427553966),(1520,10067009607),(1523,133606300934298),(1524,133605159788691),(1527,851282596369686674),(1528,1094477525197996179),(1529,3394610777814538043406),(1530,3468402267056395993102),(1531,1089990971155439762),(1532,127008090218643),(1534,9335169527061703000269),(1535,109420847483397314911485994),(1536,626472622208523650349258932396),(1537,1121529913046163637),(1538,1094493470600011923),(1539,14765654217),(1541,103366643761299),(1544,157236269916174),(1545,1414234190802927642),(1546,76472970792326687394119834),(1548,1121523865061097589),(1549,1103514961828012178),(1552,1121521663957368967),(1553,14831837208),(1554,873796744135131270),(1555,8966135548799832473746),(1556,114852675792886373519163437),(1557,1035943376841785487),(1558,1035943376841785478),(1560,133605831172274),(1561,133605831172277),(1562,8966135553747634798738),(1564,8929066404873044705419),(1569,32644945066119525420056590),(1570,8523422699330777702594),(1572,2089335797133173826439968242941962),(1573,13651113095330943262802),(1575,1080966169043017775),(1576,15369437304),(1577,1878064824006098994),(1578,4722789847626051567654),(1579,9335137972173470589105),(1580,29922832695026112912244742),(1581,132503702012077),(1582,15638012054),(1583,91277699765998297211592721),(1584,136905573990589),(1585,134706416558269),(1589,1139543211641512123),(1590,76473708734147778764562586),(1592,76473561182725832682471608),(1593,84628054252211733247762440),(1594,277328795044833386145847509058),(1595,1139531665762648237),(1599,13651113095330943262770),(1600,9335174031210079281335),(1601,508950193299996689),(1602,1121521666105172172),(1603,139104597409979),(1604,13824811023),(1605,13825851438),(1606,576512433041121294),(1607,111225898279992691517685777),(1608,842274297401966763),(1609,70374046162966),(1611,129207314784410),(1612,134156727894235),(1613,113262180548635),(1614,131953878499355),(1615,163425616307353245215308726278),(1616,1089970077414260850),(1617,1026919682966675591),(1618,68915929865480813361356946),(1619,837768498281513018),(1620,8117553796213009563823),(1621,133055739748507),(1622,13614120508748389236750),(1623,76473487157030168680571050),(1625,102816753819818),(1626,9335151508261589835914),(1627,76473708662090184122540187),(1628,120960977158291),(1629,75264598433585463513710796),(1630,1035943374761410694),(1632,115460466196614),(1634,12322906976431257542726),(1635,8966153560996902494342),(1636,8634062630277010899082),(1637,100617260753031),(1638,73146948904731627220058258),(1639,846779545893945483),(1641,59485062437019639940388342522091995207),(1644,1139544862318100657),(1645,1974499),(1646,1139547611231781052),(1647,8486321992267675230262),(1648,9335151511563211866284),(1649,138553297944777),(1650,118761350152338),(1651,9187577558973266985127),(1652,623997044361407791257462669479),(1653,13577348635934797389872),(1654,139100771778736),(1655,9335115476166841483452),(1656,111612913737874),(1657,74962293209714411527602344),(1658,1139547610761617589),(1659,136905506881717),(1660,136905372663977),(1661,1139547607473193129),(1662,8892357585203820658882),(1663,139104932790453),(1664,12765628834750780792858),(1665,599232500292505204447992463560),(1666,13355929156955920621615),(1668,16617053857904990317674203731435069449),(1669,1121499123834814637),(1670,136901480038566),(1671,128107668955304),(1672,599232499849648223295100059798),(1673,134704335896755),(1674,131955691233486),(1675,1080984871345234126),(1677,9298212923638247186507),(1678,1121515066954801302),(1679,1103483076057931942),(1680,8597218685024296616130),(1682,139100570378413),(1683,8929061902373466046630),(1685,136903292166328),(1686,91277773661069779199713294),(1687,58639839069350577686372486),(1688,1026942225773961410),(1689,927841582420713487),(1690,8634067138824709456076),(1691,1080994218401956011),(1692,134702792351920),(1693,1117027411990913211),(1694,1116995524140335277),(1695,9298276039463032750258),(1697,12483518599),(1698,133605361385495),(1699,100067303096374),(1700,100067303014454),(1701,6715403041492127555638),(1702,100067302817846),(1703,13208386729564038815782),(1704,1116996073896149165),(1705,139100503318704),(1706,103366375415984),(1708,599232499111769452597506064552),(1710,136903225057464),(1711,75264635363083714307678375),(1712,9335174031210079256727),(1713,75264487545936744753258646),(1714,75264635363083714307678358),(1715,7158160953349493571718),(1716,9298280542513306984598),(1717,16712106167),(1720,1116991675178483832),(1722,13355924648408021327914),(1723,1094498968359288949),(1724,1117027414004105366),(1725,100065961238662),(1726,1121528810917257389),(1727,8966203106642600845463),(1728,103366643605651),(1729,1053945129424298158),(1730,164713282643592123120496281013406914592793),(1731,139104060399803),(1733,1089984367172116495),(1735,247607957310063223079140941863),(1736,1000293334364073782189368819741),(1739,8633913996085943459883),(1740,465521978879489530049099808910),(1741,124806650757288),(1742,8412557571359201657000),(1743,1026919682631073959),(1744,8412526040113757872262),(1745,564557181948496944749679534214),(1746,102816686661805),(1747,1135041812513841332),(1749,1089984367172657233),(1751,1117012562744901725),(1752,842273747780362407),(1753,2332722233172369314840953806209030),(1754,103366442475691),(1755,9150404784419448447030),(1758,103366442475689),(1759,136901815558313),(1760,9298262511619103187123),(1761,41875732793879927379801613684080050376),(1762,113643749955257346237980728),(1763,3166841946425577600608726120151796729356886022),(1764,133605361385607),(1765,15089733908563463725062),(1766,85837127731351193309552651),(1768,37783101309053563100954672),(1769,101167352062087),(1770,1094478076094898346),(1772,1094477526137757831),(1773,68915671629080378624761991),(1774,9335169527061367193780),(1775,76473708765672976156090523),(1777,102816686727315),(1778,626472622208523650349258932401),(1779,69823878640316744065187990),(1781,4612231017210527318076),(1782,4929066279031579845472555744329754),(1783,9298280542510018601129),(1784,1121529364296949929),(1785,9298280542513306992820),(1786,1135044011537260713),(1787,11437499272096421175318),(1788,1121521114201555112),(1789,1121521114201645228),(1791,133605361016971),(1792,14630510616),(1794,98967590600728),(1795,1053941280395296874),(1796,846779546028318867),(1797,1026919682631098536),(1799,927840490828922958),(1800,8486430115490425069607),(1801,14630215707),(1802,1288149346504105998),(1803,1769667),(1804,3039519),(1805,579421828310985100216798404622),(1806,1139547611231748280),(1807,102260688764955),(1808,126450682748951),(1809,1035858154019414039),(1811,1035926881885814886),(1813,69520097240006852000219183),(1814,9150620988537844391975),(1815,3948013091778749390865),(1816,1094500068474699926),(1817,133606300934345),(1818,133605361328329),(1819,233104854622302),(1820,10551960980966120595481),(1821,1139544311555645621),(1824,355810761995763734),(1825,1292601818639646749),(1826,16711983320),(1829,138555110088899),(1831,37783101309054662545375249),(1832,2351385),(1834,86446830160559462524108847),(1835,1666447868389384290),(1836,10330856755609085313032),(1837,1914089222441812010),(1841,28411970635968100255842318),(1843,623997044361407791257462661287),(1844,10588913034053053702173),(1845,32342160285471891727269905),(1846,8412706208291061620930),(1847,70374045990929),(1848,238049569226769),(1849,891425031574052344718489354278),(1852,4125806661722910743014263376384913609589063714),(1853,76473561128674390548431036),(1854,14942159963120948363279),(1855,576512431094939662),(1856,1089998668676251814),(1857,1292559484488859662),(1858,12765628834750780792891),(1859,11585037196439035723823),(1860,102816686645402),(1861,139104060121269),(1862,1139544311555612853),(1863,1010267275345448851108805279782),(1864,103916131229862),(1865,1288079526509109295),(1866,82209907541635740163252238),(1868,6125886919503658430242193880244238),(1871,1121515067961442473),(1872,42041886280970014250817021570335572137),(1873,3154345999),(1874,9298262516566905512115),(1875,9187568541327712297144),(1876,1288081175776452630),(1878,9335169524304802873450),(1879,8633923006042031358099),(1880,119857170497679),(1881,131956025983003),(1882,3948017612972643033102),(1883,190771374563342),(1884,6604510890821396422682),(1885,981897973699403803),(1887,1121528813870317752),(1888,235851351302158),(1890,14631002247),(1891,5050775606442694630595751628365863),(1892,1103507265045233832),(1893,1139547609419653304),(1894,9335147005211651268781),(1895,43435205804046),(1896,623997043402050974995499638963),(1897,7505115550093248009750285254524978),(1898,1094478076094881946),(1899,8855491110951476633678),(1900,1080962878159519856),(1901,950362888019001491),(1902,1121529913448792245),(1903,1026919682966642856),(1904,108203104088588605979025455),(1906,139104463233197),(1908,1053910490579599466),(1909,4169446095851568209937),(1910,7626800101776696917023053826572344),(1912,139103456174248),(1913,1139547057851531384),(1914,1139544862251368629),(1915,1094498966950027442),(1917,747786513489713412628992614414),(1918,8855491099955487432747),(1920,4612167953620597448718),(1921,131953543487662),(1922,927843781712404495),(1923,1080977165501472815),(1924,1288072928096919569),(1925,1751962932847730706),(1926,12482469904),(1927,1080966168439021595),(1928,139100771663923),(1929,139104395657389),(1930,981883686357368922),(1931,1139547609419407541),(1932,9335079424828491792552),(1934,102258474082319),(1935,10552672630525980794927),(1936,91282754799957857779703846),(1937,9298240005716868702286),(1938,8929075414271926919334),(1939,32342234076958386618056718),(1940,6789212565475876470904),(1941,626472924476817994559859818664),(1942,7600896298274078973974),(1944,38690238436166247341867100),(1946,9298276039463033053394),(1951,1067478468093370536),(1952,124806851911818),(1957,9298212957725321977899),(1962,75264524637584925044097192),(1963,127008090218646),(1964,626471111014301572681356869782),(1969,8486349051803691532462),(1971,76473708765677923958423702),(1972,626471110977417104378448765102),(1973,9334894775594703487126),(1976,139100771713081),(1977,1414180314800414770),(1978,76473745663675169838137495),(1980,1080994214576505000),(1981,119859250151451),(1982,86745039725285669549088794),(1983,15502786584),(1984,1090000315997306989),(1985,9187582062569740214446),(1986,5111783787408652625982233968566452),(1987,15771500568),(1988,15200693639618360901680),(1990,1139542659402473646),(1992,34458075586179676921987123),(1994,1288149346504106006),(1996,7158165463547197448330),(1997,15503065112),(1998,16173875224),(2000,15771222040),(2001,34155622603691405556719630),(2003,940906973449409311594649436220),(2004,1080992568866095151),(2006,1053939631262097546),(2007,8929251073900189802646),(2010,86743895959616699681431581),(2012,134156727894211),(2014,72544183090806216125177899),(2016,1134975281925677083),(2020,1288168046523809839),(2021,1288162548965589039),(2022,1116996623987441784),(2023,1089975026223218802),(2027,128649974374415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574825 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45409e81350911 0x1144b083f708aa 0x4d426e40a7814e 0x255c1fb843915d2) (w 0xe9a053c045014e 0x26d447c8b0b148e 0x29c022895707ee 0x2d1208ac539014f)) (q (w 0x1d24350855f093e 0x235c08a84fb13f6 0xa7c216881f0aa2 0x22c57489af1c02) (w 0x35da08ac489014e 0x185c13f85d5044a 0x1c9c35088e30406 0x26bc268856f0e5a))) (q (q (w 0x13ec39580590a3e 0x2a940648b0d0c66 0x1bc46b8a4707e2 0xf741ed83d9021e) (w 0x185c32081150792 0x15c0458111103e 0x207c2ab8045014e 0x1cbc4884045814e)) (q (w 0xf942d184e70a3e 0x34ac2f485ed11ea 0x117c2bb89b3174a 0xa543468757008a) (w 0xa0422b85d480df 0x1d643aa86a111c6 0x23d42148b830192 0x117c30b854f0676)))) (q (q (q (w 0x16943f68039008a 0x59c4d540a78d1a 0x32419689f30aa6 0x291c01c8a3b0846) (w 0x114236837d11fe 0x32240fc41159222 0x154c10389ab02ce 0x1cfc2ea84cf0b0e)) (q (w 0x1ce44e4851d12d6 0x4541f28c4b0e5e 0x117c30b86c511ea 0x11bc34685a50072) (w 0x1fb4488848d008a 0x11ac195846f014e 0x11b41be88ff148e 0x272c6fb40a7808a))) (q (q (w 0x3184666852d0466 0x123439785a30bd2 0xf941fc844f0192 0x348462e851f1222) (w 0x2e9452c88f509ce 0x117c01880a71366 0x126434680390eae 0x11ac19587ed00de)) (q (w 0x11b41be88ff148e 0xa0a037c04508de 0x14b40b3823313ee 0x3242ac82d31356) (w 0x139c62e826d1222 0x113c2d18bbf0b8e 0x34ac2f485ed07ca 0x1d5c23785771366))))) (q (q (q (q (w 0xdf41958a470072 0x23fc022846b08da 0x26c2053c29500de 0x26ac0b382811736) (w 0x1cfc35087010ab2 0x23d426885d50e92 0x185c2aa89110a9a 0x11b41be8a470072)) (q (w 0x1694053806f11fe 0x1d5c022846f0d1a 0x59c64481fa822b 0x84452d41358072) (w 0x68428d851d0a8a 0x1a744ac894f026a 0x15644d581670502 0x244424b844d0192))) (q (q (w 0x23d42738d2118ba 0x4544d98ba514b2 0x11bc346803908be 0x11b41be832b148e) (w 0x1bc47f804508d6 0x19cc44f406f814e 0x7bc1e340a79146 0x28b421183f9089a)) (q (w 0x11208ac32b066e 0x391405341358906 0x156c2ab8115114e 0x117c01885511c2e) (w 0x4d4235846d08de 0x3392037c04500de 0x28ec0188c31016e 0xfdc4da846d148e)))) (q (q (q (w 0xdf466d80a7808a 0x25242ea411580de 0x1c04350873f04fe 0x15dc2688abf0e12) (w 0x322a09ac0390c2e 0xa544f981670e7a 0x23d409a89b31a56 0x324053848b022a)) (q (w 0x244419680391476 0xcac52388d30676 0x114235846d06fa 0xe603783f7136a) (w 0x26d452388eb0655 0x10e470b40a787ee 0xe40538e4b022b 0x11ac236846f00de))) (q (q (w 0x12140224039808a 0x1be1a080398072 0x235c2ad86c509f5 0x26bc22f864100de) (w 0x6c44a5863302fe 0x1140888057103e 0xe40e240a78072 0x185c4eb40a7814e)) (q (w 0x15c451b827c826b 0x168c2cd805d044a 0x117c30b8203026a 0x26bc26880a7008a) (w 0x235c28f808b02ce 0x17431a40a78072 0x252c51680c91846 0x1cac5a280a70c66)))))) (q (q (q (q (q (w 0x235c2ad855f09f6 0x44440f804500de 0x19044d780570116 0xe440f85570072) (w 0x29e6e1863680df 0x22c0b3805d03f1 0x49c140405d8072 0x12e426785ed052a)) (q (w 0x17403a83c7065a 0xe844b586a10e02 0x17ec19587590e9e 0x147c2d1841902ce) (w 0x235c31b84fb168a 0x19042a8855b0abe 0x22c40f845f0c2e 0x252c319806f0872))) (q (q (w 0xe4022811100ae 0x17601c881f0aae 0xbc1e38557071d 0x301451680d90012) (w 0x17418f833717b2 0x1bc21c881f0062 0x2c3431b40318072 0xf6c08784110832)) (q (w 0x1bc21c803107ba 0xe440f811100ae 0xfdc5854031808a 0x10d44b08663148e) (w 0x1161fc8cc88073 0x276202bc44d0911 0x385c622405d8c9e 0x30c684406f91a6)))) (q (q (q (w 0x1c12045c0e901d6 0x44621c8a8907e2 0x49e2da8c610815 0x121c1f08b3d14c5) (w 0x4f61ab8422826b 0x536453886d0655 0xc4c1888019184d 0x6c671a86a482ff)) (q (w 0x232a0e2c03111d1 0x226a101c61f0c36 0x84e462888b1a02 0xe2a121cfc11135) (w 0x3e9c44943038742 0xcc0178428861f 0x1f0c68087c88067 0x266416182e30f82))) (q (q (w 0x384c7ca865b127a 0x3bac3c843238062 0xdf61f28ce48683 0x1be43f38acd0fd5) (w 0x23221d0c0c901ae 0x22121d3c61b0c3a 0xe9c56384d50c3a 0x40c22343b38062)) (q (w 0x1f43c843c18062 0x115e1f287b68837 0x11f65548a8f0781 0x11fe1e88cad1461) (w 0xc407c82e31275 0x147c56f449f86da 0xc41d388950f86 0x340415e8a268993))))) (q (q (q (q (w 0x2814378874f0a16 0x187471b890b11d2 0xaf61b680310a3e 0x37226ace851129) (w 0x3ae46f644dd8062 0x32419144fb8062 0x1bc43f783e5084a 0x322c4e281ab0d5a)) (q (w 0x1f0475d88830aa6 0xc8e018888b10f6 0x3852290c225121d 0x384c04489c5127e) (w 0x240c749452d8062 0x2b841f284470de6 0x338c19181030a9e 0xc42a98c8b08be))) (q (q (w 0x224c29687c28a73 0xc8c2a98c8b0a72 0x3f24645453988be 0x340437989030aa6) (w 0x14e4462889b0486 0xc8e2a6845f0646 0x14e601881670d0d 0xaf63e582bd0f91)) (q (w 0xeca09fc9b5027d 0x3e427d43b38572 0xecc15e84fb85c6 0xaf619183a708be) (w 0x13221d9ca05141d 0xc8c15e889308be 0x2b144cc83c0857b 0x155457083e50993)))) (q (q (q (w 0xc8c1d3845f19c6 0x94215ec031057a 0x38e43d2454587f6 0x20ac01887c30aef) (w 0xc4333890301ba 0xaf615e8323074e 0x16a644288ed1105 0x22fc3e58efd093d)) (q (w 0x2dc3b4449f8572 0x1c144a086368baf 0x391422f8ce30206 0x391431b45db8062) (w 0x38542908e1a8bf3 0x157415d85a90112 0x1486018810308be 0x340428f83b30ddd))) (q (q (w 0x16a4171849f0f92 0x117c2aa81030a42 0xc42ae82bb0646 0x179425f85988767) (w 0x18ec3c2859a8a43 0x340438b86f30916 0x15122d4c10306da 0x17a42cc859b0566)) (q (w 0x2b9a312cb210c2f 0x1eea319ce4519c6 0x1e4c46a8635819e 0xb8c1f28d1308fa) (w 0x117c67185db15c2 0xaf41d986330572 0x155424f43b38646 0x221422f855d0576))))))) (q (q (q (q (q (q (w 0xc419183b30c3a 0x8541f28fb4893f 0x117c67187cb0e0a 0xc419188850572) (w 0xaf41d9861d093e 0xaec29688928767 0x21ec2ae87c30aaa 0x39c224fc0310766)) (q (w 0x17fc3c187591c26 0x21ec22f87c305c6 0x187424f86330b46 0xaf419183b3112a) (w 0x1bcc4818fc8857b 0x117c2aa82430426 0xaf4018855d0576 0x240c3af87908427))) (q (q (w 0x2b841f287ef0de6 0x117c67187d10486 0x90e018889b1116 0x90a101c20311a1) (w 0x942109c213057a 0x135445f424381ba 0xc8e1b68aa6857b 0x2c5a109c4830425)) (q (w 0xece462872b08ae 0x168222bc47d10f5 0x11f62128c27016e 0x127e018895f0259) (w 0x22fa26ac0d71721 0x14b644a88850b52 0xdb40d582d91275 0x1f14451860f01f2)))) (q (q (q (w 0xc4253888f10fe 0x39540d582c48bb7 0x111c37989030c76 0x18ce01882b90206) (w 0x385431bc93f0589 0x18cc44981ab1c26 0x166411283e51912 0xaec2a7872b0b36)) (q (w 0x18ce018845f0aa6 0x187c2cd83fb0485 0x56425189b5115e 0x11dc23a894b029a) (w 0x18cc15c814d8062 0x6ac55942438426 0x222430f88848947 0x230c30f88be8c7b))) (q (q (w 0x226430f88948c83 0x278c2a285988cb3 0x3622a2c55d0e56 0x109401b859d016e) (w 0x132601884c88ce7 0x21ec70980891cfd 0x2262343c0310992 0x187c31e86410b52)) (q (w 0xcec21480c90d0e 0xfec128859b0e56 0xaec296867307ca 0xc477a82b90a8a) (w 0x14b609f872a84a3 0x16a6190831f0b32 0x7a42428b650085 0x31c43078ce1055a))))) (q (q (q (q (w 0x18ec49882c105b2 0xf041b686f30dde 0xc418f845f0206 0x122c25182ba83d3) (w 0x128e018859b13c6 0x6ac15d855d03d1 0x128c1128143058a 0x40c1e086f30c76)) (q (w 0x19042d483e50cb2 0x3745f484d50c7a 0x18cc121810d04a2 0xae4181821308be) (w 0x12a44a541e98062 0x2fd2121c21303d2 0x9460188c890206 0x59c181c0cf11c1))) (q (q (w 0x224441587a50356 0x11f41f282511126 0x117c2a7872b1912 0xc415c85530576) (w 0x1fa4036811e8947 0x1764347842f0182 0x238c0c182db058a 0x249c7318655127a)) (q (w 0x384c32d865d11c2 0x1e0c3d28ea90356 0x223444c88930f86 0x34841f2825108ae) (w 0x3c4c2c38295099e 0x322400981cd043e 0x90c1a38a630742 0x153c50a8f590192)))) (q (q (q (w 0xaec251827517d2 0x168c2c4845f0aa6 0x1d2c30285bb0952 0xc410981e90b7a) (w 0xe86296847c8307 0x20ac48589710aed 0x115e01884c90f86 0x1d7c10a861f0f1d)) (q (w 0x128e37989030572 0x18f432c83c10206 0xae41d083e508ae 0x128c5884457863e) (w 0x190432c836d0206 0x90c22b80dd0c7a 0x7a42dd845f0306 0x161a0c1c0310426))) (q (q (w 0x12a419541e9843e 0x53623a8477029a 0x33942d180b70b39 0xae4212813f078a) (w 0x22448642438062 0xf94264803110f6 0x187c45b42438486 0x15ac41a43c59176)) (q (w 0xeec25d84b502ce 0x197432f8a351262 0x324196848b0266 0xae4212842308fa) (w 0x240c48944578062 0x115c1f283c10de6 0x18f432c8103078a 0x11d42aa8c890486)))))) (q (q (q (q (q (w 0x156415d845f08ee 0xc410981830a9a 0x17442e789d88487 0xb7c16d863088af) (w 0x5842498dc70dfe 0x115c25c84b502d2 0x1fdc3e587af0f16 0x1e3a23ec8c9114a)) (q (w 0x132630f84a387a2 0x28d449883bb08fa 0xd9c1b786550c9e 0x3b3c32d865d0cbe) (w 0x40c644813317e6 0x109421180c9065a 0x4ce018863d0b12 0xf1409983e504a1))) (q (q (w 0x3742aa854d0cb2 0x13f42ac82bb0486 0x4ce018845f0306 0xcaa0c1c0cf093d) (w 0xea427384bf148a 0x3bc457c8cdd0e56 0x2a0431282b31b36 0x16d44bf8e450bca)) (q (w 0x4ce10982b90266 0xaec5e384a90bb5 0x84c099845f0aa6 0x10dc0a642438062) (w 0x4cc15c8243029b 0x15340a642438426 0x84c09982b90486 0x1cac6b08d64829b)))) (q (q (q (w 0x3bd42a2855d055e 0x4ca109c5b50bc6 0x385a099c14d0872 0x4ce099814d8906) (w 0x39aa121c6350f25 0x39a478f425181ee 0x11f644587d1118a 0x12fe3e087b70f91)) (q (w 0x12fa296c41111ed 0xc4562899916ae 0x1f3c75b8b56897f 0x11f464484bf0c36) (w 0x14cc2968b1707ca 0x117c2a9854f19b6 0x131c330454599c6 0xf9425f456b8846))) (q (q (w 0x120c23e83a70ad6 0x338c2ae853308be 0x104421a856a8aef 0x80e1d382028ad7) (w 0xf9425f83b31115 0x15dc395852d162e 0x338c22f85450406 0x136c1e68b488767)) (q (w 0x83c18782e70fd2 0x1c8c3a785b10b5e 0x147c4748f310722 0x15ac44a853308f2) (w 0x338c22f854f0aba 0x226430d88930f86 0x1e92107c0311136 0x154c2998089191a))))) (q (q (q (q (w 0x226430d80771056 0x338c1d9887b1136 0xf443c1430f8062 0xc3c44a84d11692) (w 0x2264449820f1122 0xc41d9887b1136 0x1d946088242841f 0x80c33389031912)) (q (w 0x156467185330062 0xc3e018820300ee 0xc3a1d9c29f0305 0x3e22187c20f0a9a) (w 0x1e0c34083d10422 0x59c44a887b1e42 0x20ac2ac84d10a66 0xc3c44c8891112a))) (q (q (w 0x15542a6820300ee 0x1de0188ce3041e 0x214c3de8e430471 0x13b47aa420f9086) (w 0x2d5c3e0430f96aa 0xdb45ab87c8879b 0x15160188445079a 0x4c22b5cc110f81)) (q (w 0x1bcc4818c110486 0x15de018847d0a8a 0xa0478a829518b5 0x19742c3893709da) (w 0x33c4db8131040e 0x224441587a502ce 0x83c601830f0aee 0xf942a985331912)))) (q (q (q (w 0x153c1d487050e56 0x117c0888a6308f2 0x10e47228ce30266 0x11fa187c03100ee) (w 0x1f243e5877106da 0x3bac3bd447f8062 0x210442587bd109a 0x9941ea84e08aef)) (q (w 0x140c2fd8a310ae2 0x26644b7872902be 0x196c32f89b7034a 0x15ac07b80cf124e) (w 0x1e8c4148f070f02 0x1f044418ed7110a 0x9960188c890fca 0xc445f8eb31671))) (q (q (w 0x13866448eb487ab 0x266421183e50a89 0x4bc4d1865b065a 0x13843c483d101ee) (w 0x140e0188c8907aa 0x1f2c3b8821108fd 0x99223fcc890a06 0x99623f88850c3a)) (q (w 0x15dc13282af1019 0x99625585cb08fa 0x191409781130139 0x15d46e8872d1206) (w 0x147c30e83d10422 0x1f0c44988950f06 0x3224132887b1136 0xc421c855d0a66)))))))) (q (q (q (q (q (q (q (w 0x221430e85fa8227 0x1f41ea42659dae 0x18743e5878b07ab 0x1ba43a78265097e) (w 0xd0446542658a8a 0x99444587d1118a 0x147c30e8ac884cb 0x99444d8893112a)) (q (w 0x17e438285a307ca 0x4cc22f830f0226 0xc403b843919c6 0x99604485388227) (w 0x1de2187c54d0225 0x1d4a1a0c78702ce 0x3b1c181447d8062 0xc0e01887af106a))) (q (q (w 0x3e8a23ec61d08f9 0x226c3e8879101ee 0x17b40ce830308fa 0xb4c61082d905fa) (w 0x6ec08581411c16 0x2354644820f0386 0x146c2ac81a10a66 0x168c2dc85970b26)) (q (w 0x11e41d4830f0bf2 0x14b41f283fb14ae 0x391408985550e0a 0x117c67180770872) (w 0x339203bc0310266 0xc479341138ed6 0x10a41f28a78833b 0x299a0ddc031084a)))) (q (q (q (w 0xa320bdc17b01ae 0x83e1258dfb02ea 0x20d43d780cf1d51 0x6fc0a043038062) (w 0x22dc0b38834861f 0x22dc132883488f3 0x11f633b87a484cb 0x154c426861f0f6d)) (q (w 0xc411c82ba88ff 0x84c23f88508473 0x111437989030472 0xe8442583e506da) (w 0x11d423b884308be 0x84e0188847178e 0x187c26889f9191d 0x21442a6884d189e))) (q (q (w 0x4cc420877b00fe 0x8e601885590576 0x25fc53f8af91bf1 0x59c11c85b51252) (w 0x156415d85551092 0x1dc4a58bc70426 0x4cc4118841108e 0xc44a342138062)) (q (w 0xc44af8ea88473 0x11fe08985a08743 0x12fe45b8c5f0f15 0xcd40d9867b0d85) (w 0x7dc0ea816506de 0x15d40fc83b90776 0xc43c383d100fe 0xf4403f868a8a07))))) (q (q (q (q (w 0x59c06783a08a8b 0x5022b5c8b50f5a 0x2c7c16981bf1d8a 0x15de17783fb0b2e) (w 0xbbc67084811a79 0xbbc4bd894a8b53 0xb4a2d7c0770426 0x16a406c85971d8a)) (q (w 0x4fc21483fb05de 0x291c190833b0a9e 0x4fe177897b063e 0x38443d180f70765) (w 0x21ec44487c11052 0x10841b681ba8767 0x66414a83630ad6 0x15e42be809319da))) (q (q (w 0x25ec6438bd70b36 0x6663958e3b05de 0x6ee17787fd163d 0x6643dd8eb51065) (w 0x20aa0ccc72b08fe 0x33b40cc829508fa 0x8942cb8c870afa 0x11fc1fd83b30376)) (q (w 0x154c53182bb1912 0x1cac18f8a470642 0xc4177897b027e 0x16a42bb847e8333) (w 0x4fc39581990ac2 0x117c2d7831f148e 0x1dc10982ef12f6 0x2c7c2ca8c86827f)))) (q (q (q (w 0x2a5a0ccc5190a1e 0x388c13e447d8062 0x140a287c0311546 0x81c0fc84bf02ce) (w 0x24c4287829519da 0x197c49b8729129e 0x12fe018812f0cba 0x140e41a8c830ef1)) (q (w 0x12fc44c899b0f49 0x12fc5fa8658897f 0x364214832d0a06 0x6ec0778ec5044a) (w 0x11fc1f283fb18da 0x153427e82ef0766 0x156415d8c890332 0x252c5e383470062))) (q (q (w 0xbbc4bd813308be 0x1dc109813f0aaa 0x6560ca8494827f 0x31720cccd9b1e55) (w 0x302c4a58ec501b2 0x2a041598f3f1712 0xea4526897f0bca 0x84c1778c8712f6)) (q (w 0x4fe03b813f0b6a 0x2f546ea84d514e1 0x12a43a5894b178e 0x37520cfc19f1576) (w 0xaea109cbd500be 0x21342a987bd09c2 0x210422f80dd0c3e 0x21321d9c03110a2)))))) (q (q (q (q (q (w 0x21442a680dd0c3e 0x210c1d9884b0062 0x109a06ec13f0266 0x2f1c39584c71e82) (w 0x92c58f8cb5033e 0x1dc177821312f6 0x3da20cfc13f01ba 0x2c7c0e0854d0aaa)) (q (w 0x3740cf83b38496 0x366a06ec13f00ee 0x84c17882f3041e 0xfec640817b028a) (w 0x25fa0bdc5b5168e 0x1cac7668dfb0fc2 0x32041258b4702f6 0x2f1c590417b8b6a))) (q (q (w 0x3742da817b108e 0x5340998077027e 0x2b842968d0280ef 0x332c6b340dd80ee) (w 0xc409641338526 0x4c60188130825b 0x4aa097c031025d 0xc4224412b8062)) (q (w 0x5360188446827f 0x112a0bdc0310889 0xc41dc419f8062 0x84e01883ba841f) (w 0xef21dbc031076d 0xc43b243b98062 0xef601889b68777 0x2a52213c0311545)))) (q (q (q (w 0xc455b44458062 0x1126018869a888f 0x199a225c0311525 0xc456244bf8062) (w 0x140e018890a89c3 0x2ae2287c0310c31 0xc456b45198062 0x15ae0188abc8a5b)) (q (w 0xaea03cc03100f1 0xc45a442bb8062 0x15e601888f28aef 0x2b422cac0311769) (w 0xc45e745af8062 0x16ee01889348b73 0x38aa2e8c0311c29 0xc46f545db8062))) (q (q (w 0x17ee01887608bf3 0x38e230cc0311275 0xc472746258062 0x18d60188e1a8c67) (w 0x398a322c0310fbd 0xc462a46618062 0x19ce01889688ccf 0x2c5233dc0310e0d)) (q (w 0xc433b46818062 0x1a1e01889268cef 0x1732345c0311e61 0xc447045cd8062) (w 0x1a660188f948d1b 0x3cb234dc03115ed 0xc404a469d8062 0xc60188ea8812b))))) (q (q (q (q (w 0xef2353cec10a05 0x1a9406e46af82ce 0x1ab44b8875e8d67 0x1f34427839501ea) (w 0xc0414a83a08d8b 0x20dc7e78167019e 0xe8640e88b91eaa 0x13b415a86d519f1)) (q (w 0x3902364c5e302a2 0x22e40b383a1040e 0x3d5441b80cf103a 0x154444387b10d92) (w 0x1e321d0c5530a9e 0x154444383a10d8a 0x233c2a9881d0a9a 0xc4c7dc43a18bc6))) (q (q (w 0x176e2ed88228627 0x2ba20f4c53f03d1 0x10e47228e1714c6 0x10f451181108a7f) (w 0xe8429f8321063a 0xfdc66d847e8223 0xf84190831f1976 0x13ae1d084eb16aa)) (q (w 0x391429fce170d49 0x212c75a87bc8d8b 0x1da36ac8431082 0x44427585510d8a) (w 0x14fa088c4390742 0x178c21c8e45174a 0x34d21d0c1110b12 0x1224192857f15f6)))) (q (q (q (w 0x15342a88e4519fa 0xe861d0843912ae 0x17a2275c9551435 0x26640a6453f8872) (w 0x3a9c24446c58cb6 0x4b45548e1e8dd3 0x33f42a880dc8e03 0x17a4272841301bb)) (q (w 0x2e947228e170bda 0x372272c4390bc6 0x15fc57440dd9c2e 0x2bd42f280dd0822) (w 0x2e9427282b31b4e 0x178c21c84251c8a 0x37608885890742 0x1044209876715d1))) (q (q (w 0xe8420e80b907fe 0x37606e81110b12 0x108c5d2854f0689 0x4442c485e3006e) (w 0x154c15d43a18872 0x154406e83a089cb 0x2ba45a58cfc81bb 0x1a7c4b881308743)) (q (w 0x3b6430e88048aff 0x1c1e15a82b30d3f 0x33b417782b3175d 0x17c472b845c8e13) (w 0x1cc4286850906ca 0x25ec0b745f19422 0xbbc67d87090566 0x1f4098416f99da))))))) (q (q (q (q (q (q (w 0x22141ea88948e13 0xf5630e87cb0f16 0x2312388cb370cb5 0x1ec09847159dd6) (w 0x1c8648187088e2f 0x2e7a392cb9b0425 0x6ac2dd472788de 0x157415d45bb86da)) (q (w 0xaac68f85e88e5b 0x1cd604482128e5f 0x13da3a0c9a10425 0x3d4097474398ba) (w 0x1d2674181308e8f 0x2bc35b475380f6 0x1fe461640af880a 0x2c3c14846b78016))) (q (q (w 0x1d5621485ed06b6 0x4ac3abc903097d 0x1d966c782808ec3 0x7e23b3cb5509b9) (w 0xe8c53647699b1e 0x21c44558a470872 0x1df62ac82ba8ed7 0x1d423c2c1ab0a59)) (q (w 0x10d443888ab0872 0x1e5e10888da8ea3 0x2eda3dbc54d118d 0x2d416b445188a2) (w 0x1b4c10747b98492 0x2e466446d3833e 0x1b4410747c5820a 0x1f4e24688c28da3)))) (q (q (q (w 0x4ba3efca8f033d 0xe823f3c6d91206 0x15442a78ae10d66 0x1f43a087088743) (w 0x1fa66598bae8e83 0x34023f5c5570e55 0x11dc5fe47ed8de2 0x12f625e872a8fdf)) (q (w 0x83c06487210db1 0x1fe603e83651496 0x34d23fec2951a55 0x1da406c53b0a62) (w 0x26843af481388de 0x1f9c1074815841e 0x30541b280ef0fcf 0x1f7c489481988aa))) (q (q (w 0xf2410747df8206 0x197c22f89310912 0x207e1b6812f033a 0xb0a410c07b025d) (w 0x1c044214861927e 0x119427d488d8d32 0x227e30e888a89f7 0x16e246acc5309c1)) (q (w 0xe1422e48d781ee 0x1a5e34b850e870b 0x143a46cc2b31db9 0x71456548db940a) (w 0x952470c51f0c3a 0x7846ee48e5817e 0x16fc08748e78fd2 0x3382474c4890c22))))) (q (q (q (q (w 0x183a476c1550b82 0x3772477c2f1156a 0x177475f48f39d16 0xdb434b45dd96fe) (w 0xb4c3f982d08d2f 0x153466d8ef70fe7 0x67a123c24702aa 0x3c243dd48f586da)) (q (w 0xe4c1ba48f78ef2 0x23e65e38a6c86eb 0x3a240ac07d1029 0x2ac052812d1ca2) (w 0xfdc12a43ed87da 0x120c1b148fd87f2 0x1a921b1c4851296 0x5b440d48ff87c2))) (q (q (w 0x1e2c03d807d02db 0x1a9421f8202920f 0x2426453886d08de 0x11bc44a8eb3027d) (w 0x2f4c442490b88be 0x122440f84751296 0x243644a88a710da 0x1b7444a8a9d07ad)) (q (w 0x10bc244866508de 0x1fdc435842d069e 0x232410183c9114a 0xe2487c3930f5e) (w 0x11bc2448039886e 0xdbc1b888950c82 0x244610183c910da 0x81c04c8f7101d5)))) (q (q (q (w 0xa4c41a49138e92 0x289406480cf0e8a 0x1b840848913147a 0x11bc22d8b6708aa) (w 0x206c45f8373112a 0x2444442855f0aae 0x1543278365121e 0x1a4097865b0cba)) (q (w 0x11c002800101e6 0x1ebc10187cb0792 0x31ca000c9070f16 0x8246768147052a) (w 0x161038099041a 0x3bc759846f08b5 0x1600286869223 0x115446385a31021))) (q (q (w 0x225423788fb14fa 0x221445b88bf06da 0x206c2af855d0ab2 0x1fdc3278733000a) (w 0x161778365114a 0x29f445f84831219 0x3b646bc85c30c22 0xa3c0c085890552)) (q (w 0xb6c11281470476 0xb0c16282df05b2 0x33c41a8005109a 0xf2445287f70192) (w 0x24f43c587af0f96 0x2444097865d0cb6 0x1982002c69306ca 0x7f440d423b85be)))))) (q (q (q (q (q (w 0xbbc4898ced03fb 0x51c0e6823b109a 0xa5414f82a1106a 0x18b400289d91536) (w 0x229c45287f710d6 0x1e2c3d788c90f96 0x4bc46e864d0726 0xa32002c3651222)) (q (w 0x86c1008ed913fe 0xb6422f8d250602 0x47408f88351036 0x25c14a829f0d0e) (w 0x32c07380e90132 0x193432d86550182 0x2212349c12f11ba 0x1ac2af8859079e))) (q (q (w 0x190c343809b1036 0x1982408c12f0cbe 0x33b4180884d05b2 0x3144088207121b) (w 0x2a6c07382950542 0x14066803d13b2 0x22943fb886b0d26 0x1e2c3d788c90f96)) (q (w 0x4bc46e864d0726 0x12e2002c3651222 0x22dc40d87f502d2 0x1dc2aa8559118e) (w 0xdb41d683af0c82 0x1b7444a83d7029a 0x1224332845f08de 0x10b41a785cf085e)))) (q (q (q (w 0x197c4cc88f1000a 0xe4c488812f0cb6 0x22943fb886b06ca 0x1ebc46482030792) (w 0x2042002c001120e 0x2434103809b00da 0x39c14a82a1018a 0x33401e8a9b01d6)) (q (w 0x197c321865d0c9e 0x7f442640eb825e 0xbf40e6823b0d0e 0x243441a8147040e) (w 0x1fdc14a829f0542 0x19020fec8a7114a 0x142c2e7c8850aae 0x2762326c39b0796))) (q (q (w 0x1fdc4358a9b03fa 0x4bc32e864f114a 0x4740eb809a83fb 0x36c06f814713b6) (w 0x5b206dc2a30542 0x51c4bc8209079e 0x26407680c3018a 0x26645287f710d6)) (q (w 0x31406fc06b0239 0x142c4bc852f03b6 0x156444288bf079e 0x5b6452886b0abe) (w 0x206c343820d0131 0x19340fe80db02da 0x3ac31686230e3a 0x242c244842d0d26))))) (q (q (q (q (w 0x2664508864f0c86 0x196c32e865f0caa 0x22943fb886b025e 0xe9c10187cb0792) (w 0x241c3c587af1192 0x11643a282d28133 0x36e23782ef144a 0x3ae0778eb3193a)) (q (w 0x3ac00080050131 0x375441a40018406 0x2ad411289fd1336 0x1162002c8c9163e) (w 0x291a04cc45519e2 0x5b6453886d0a6a 0x150414a8dbd1db1 0x231c52385d90b7a))) (q (q (w 0x22dc4f7848d095a 0x206c2af855d110a 0x5b445f8efd0a0e 0x184c2d1851d000a) (w 0x2324453886d0c22 0x1974471865b1422 0x1621681a1025e 0xcc452f86571069)) (q (w 0x22dc45f89ef034e 0x157c2ae8559110a 0x8940c088a510d6 0x1f7c2308f9083b7) (w 0xe419888951b8e 0xf3c1e589ef0b12 0x5b445b888514da 0x206c77e85550aae)))) (q (q (q (w 0x3b64160818103b6 0xbd417782f7109a 0x122400282d905f6 0x22943fb886b1216) (w 0x19543e583c910da 0x4bc32d8999127a 0xe63c587af01d6 0x3240ae84570971)) (q (w 0x127a0b6c28f051a 0x20d414f80cf02ce 0x22dc44283af02da 0x21ac77e85550aae) (w 0x76e1c988a50fee 0x12d441a80cf08ad 0x22fc1d7850502da 0x15742ac8885116e))) (q (q (w 0x8940ed881b0abe 0xbec177884d0582 0x22943fb886b05b2 0xb6c3b6416d8726) (w 0x95c16081a30b12 0x89445287f7109a 0x11ec22f8a5283b7 0x2f7c4638b19112a)) (q (w 0x14d40b0816903b6 0x156428d881b1f1a 0x14141488641016e 0x12e425a815d0916) (w 0x229c43688a50fee 0xd940d082030f96 0x7e440d41db916e 0x7f6103815d0402))))))))) (q (q (q (q (q (q (q (q (w 0x1564652826d0901 0x379212bc8a710da 0xa8e40d8efd17be 0x22141e783af03b5) (w 0x95c7c682a30aae 0xa4406480b708ae 0x22943fb886b051a 0x1ebc3e5878b0792)) (q (w 0xe4c10180eb1192 0x8c442641db8602 0x8940b5890f163e 0x33c4cd849f13b2) (w 0x22943fb886b053e 0x4bc32e864f0f96 0xe41c981a101d6 0x1e2c3d788c90002))) (q (q (w 0x170a12bc9070406 0xf5c19b82bd00ee 0x11bc06b86dd0086 0x1224332845f1296) (w 0x3b64216834f085e 0xa5415482ad13b2 0x1fdc43581db0526 0xf24453886d114a)) (q (w 0xe40b683931332 0x24f432e864f146a 0x241c075812f0cb6 0x1e2c3e587af1192) (w 0x213445b8257106a 0x80c00081a1163e 0xebc28285ce8087 0x10c0ae84b9096e)))) (q (q (q (w 0x22943fb886b08ae 0x197451a864f0f96 0xe41c980eb025e 0x1e2c3d788c90002) (w 0x10e45b89070406 0x26e430984830851 0x2212151c5590a6e 0x206c25d855f075e)) (q (w 0xa8c45f8efd0a0a 0xaa4156815d1db2 0x10c064828f0526 0xe40b681a1163e) (w 0x19743278a350002 0x3ac097865b127a 0x1ebc4648203120e 0x95c41a878b0f96))) (q (q (w 0x7f41804043916e 0x29f444a42a3850a 0x2214615836d0e8a 0x3d9a15ec55f040a) (w 0x3bf45168dd51296 0x22fc15e881b0ac2 0xaf60d088a710da 0x170c29b880715f1)) (q (w 0xcdc14382bc866f 0xbfc15482ad1db2 0x20d402182a303b6 0x253c4cc88b704ae) (w 0x5b41b281a10cbe 0x193c51a80010072 0x4bc32d893d0cba 0x2324101890701d6))))) (q (q (q (q (w 0x10e3c587cb0f5e 0x11bc22a874514f9 0x3bf41b68b1f112a 0x156c45f881b110a) (w 0x5b402185550aba 0x24f43e5803906ca 0x197451a864f0cb6 0x1ebc46480eb025e)) (q (w 0x68448382030f16 0x156432040398002 0x21340d481af1036 0x242c244800505de) (w 0x2664000803900a6 0x80c075812f0cb6 0x63d789070792 0x160628405023d))) (q (q (w 0xf2401cc90b15d1 0x4bc32d89990002 0x10e48387cb01e6 0x22c01f81890135) (w 0xb9417380c510b2 0x1fdc4358123023e 0xf24574408b914a 0x50c227803681d7)) (q (w 0x21341688c0b05aa 0x48c44a82d905c6 0x3ac22f8483027e 0x443680431196) (w 0x6844cc8655008e 0x1a4097865b00aa 0x1f2c07989070f16 0x3ae78183008087)))) (q (q (q (w 0x21b41c88a4d0911 0x232a0b6c3c9114e 0x266400083c90072 0xe6483812f0cb6) (w 0x103407683e50ff9 0x3b632e864f1206 0x34ac21282951cb1 0x113c5ad88c68353)) (q (w 0x100c0d481db87ee 0x2ba424186a501da 0xb6417185f3109a 0x47c0908895012e) (w 0x21b423380c5027e 0x1f2c3c583c9114e 0x1cc44cc86550f5e 0x4bc32e864f0cb6))) (q (q (w 0xcc445b40ed920e 0x17b406084e70c5e 0x25c14a86a501ce 0x4fc04589d9112a) (w 0x10e4214845f0192 0x21b43fb843315d2 0x1f2c3c583c9114e 0x195402185cb0f5e)) (q (w 0x1974327865b1332 0x1b04097865f0c86 0x27bc19683170dce 0x3b433286dd07ae) (w 0x229443580010072 0x4fc44a4039920e 0xd1c574845f0d4a 0x26641e488a710da)))))) (q (q (q (q (q (w 0x22da021c12f0cb6 0x156c46388bf16d2 0x225435288eb0aae 0x5b4526813f110a) (w 0xe441cc839b0796 0x266450880430072 0x229c436812f0cb6 0xe6000878b120e)) (q (w 0xbec1758e9f1db1 0x28b2021c2d514d6 0x1c6448181310192 0x22fc02181a10a16) (w 0x293444286a50aae 0xe441cd83cb02da 0x3b63c588a710da 0x4fe17282e70c7d))) (q (q (w 0x5b662e8e3114c9 0x12cc45f868d0b3d 0x1b042d5858b091a 0x139c45b83311b96) (w 0x234c1f288c714ca 0x21ac1dc832d0846 0xd1c46588a50fee 0x324098865f1262)) (q (w 0x95e45380ef02da 0x22fc45b8a17118d 0xa8e2ab855b11d6 0xa8c39882571109) (w 0x324098865b1422 0x11ac02181a102da 0x2ba421c846f0d4a 0x3bc7598c9d01da)))) (q (q (q (w 0xf24453886d0072 0xe600087cb120e 0x1b2c40d81690c51 0x123445f83790ab2) (w 0x1fdc43584b50972 0xf5c34a86dc81db 0x360a12bc39306ea 0x3642e38d2f0386)) (q (w 0x5b42f486e90dc2 0x39414a8a2f07f2 0xf4098865d0c9e 0x18a4062801d019a) (w 0x22943fb886b0d76 0xd1c235845d0f5e 0x229c436845b0d4a 0x12342f8870282db))) (q (q (w 0x133c27388b701da 0xfdc46588c714ca 0xebc0b686cb06f2 0xd1c02181a104ae) (w 0x117424186a508d6 0x3cc64e891108b6 0x3bc07b8eb301e2 0x241c1e488a710da)) (q (w 0xd9400087cb0f16 0x11fa021c0390726 0x1bc719872b16aa 0xde427e8a2f089e) (w 0xe4c1b288a70882 0x1caa076c321063e 0x29cc63084e70d9e 0x16d44cf83e50b32))))) (q (q (q (q (w 0x117c44a8ce3029a 0x2664076843f19ee 0x1224483812f0cb6 0x22da076c43f0792) (w 0xebc26784e71012 0x11bc1ba837914ca 0x10fc19083930882 0xc5c334416d918e)) (q (w 0x338c0a685ef07ce 0x3b4463816d112a 0xe4c2e588a510d6 0x28d432d89990072) (w 0x241c021812f0cba 0xf24244845f068e 0x1aca076c001087e 0xeb40b6cae90872))) (q (q (w 0x41e488a710da 0x25c073425781da 0x1606280050806 0x3043018f0b027d) (w 0x276407384ff030a 0xd3c1a984b9096a 0x3240028c7506a2 0x16242118425065a)) (q (w 0x53446580a707ca 0x2b9c22f894b0b46 0xdd41bb8ae90872 0x1fdc43588b704ae) (w 0xf24453886d114a 0x43d787cb0f16 0x266432a80390726 0x28d4327865b12de)))) (q (q (q (w 0x241c021812f0cba 0x156c442400581da 0x12151c3cf04af 0x30c42c425784ae) (w 0x2764073806b030a 0xc5c37384330116 0xf9c066803d005a 0x232c0a688c708f6)) (q (w 0x1a944a5889500ee 0xeb41d78ae908be 0x3b400282a304ae 0x21b445287f710d6) (w 0x1f2c3c583c9114e 0xe4c00085cb0f5e 0x196c4cc86550072 0x197c321865d0c9e))) (q (q (w 0x164838043025e 0x11b4273806f14c9 0x10e42aa83d50d4a 0xf5c20083ad15d2) (w 0x229443582a30d76 0x1e2c1e488a710da 0x1b6c36580390726 0x1af433585ef0d8e)) (q (w 0x76a016c0010b96 0x5b467181a907ca 0x17cc4268ae90872 0x48404b82d905c6) (w 0x1aec0628467023e 0x229443583ad079e 0x1f2c1e488a710da 0x193c32d87310caa))))))) (q (q (q (q (q (q (w 0x17bc483812f0cba 0x180c0c2813e807b 0x124c0a684ff07da 0x1a942d18589112a) (w 0x10e4573845f014e 0xd2425c84b515d2 0xd1c18a8351069e 0xb445b803d07ae)) (q (w 0x1ae433586db0bde 0x1b2c35e86c70d6a 0x229c43688a50fee 0x1ebc3e5878b0792) (w 0xe41c980010b96 0x28d432d896f1332 0x241c021812f0cba 0x22541b988be805b))) (q (q (w 0x31d41a386a50aae 0x2ba422f811f018a 0x229c43688a510d6 0x19541c980010f5e) (w 0x241c021812f0cb6 0x22143c587cb00d2 0xe41e4802d000a 0x1a1c1068858807b)) (q (w 0x206c06180c505ce 0x15646e6811f1196 0x22fc574845f08de 0xf3c1b78371112a) (w 0x43d783c9007a 0x4bc32d86550726 0xe402989070086 0x1f2c016800500d2)))) (q (q (q (w 0x34946ce40058f16 0x5c445382d1050a 0x1b841388de2805b 0x6d470581bf19c2) (w 0x5c4453802d0382 0xbcc76c402d82ee 0xb60b8802d05e2 0x367476c826f051d)) (q (w 0xe61768171114e 0x6d416782851b49 0xaa4147403d8072 0xf4021cd9d1db2) (w 0x11f201ec171114e 0x80a034c57917c2 0x22fc23280691cce 0x41c44a85590f96))) (q (q (w 0x57405d82850dc2 0xf407788cb116e 0x37540bc88c702ee 0x80a016c02d0072) (w 0xe47044069855e 0x6d410c8d988117 0xa3c0da802c8187 0x22c370805b0186)) (q (w 0x10c0bb803d0072 0xa44016c171114e 0xf615784dc8073 0xe401e82ef00d1) (w 0x19c4083840e8073 0x299c436855f0aba 0xe401680110012 0x3b146ef820a8073))))) (q (q (q (q (w 0x15040f08a6b071a 0x37742ac855f1db2 0x80c67682ef055a 0xe43708a6709ba) (w 0xb411f8249194a 0xb457f886d114e 0x3b62016c02d0526 0xb4201cc2a9055a)) (q (w 0xa1c01c81b505da 0xbbc1014039805a 0x81201ec55d012a 0x229c436805b194a) (w 0x812021c2d505a2 0x10c612802f1946 0xf4168823f0516 0xb4453886d0f72))) (q (q (w 0x1a66f186e0807b 0xe443681bf1f31 0x1a2045c03d005a 0xe40df808b02ee) (w 0x35c370403d807a 0xb6016806981aa 0x1f2c1268aab1129 0x1bc45c488cb1b4e)) (q (w 0x22fc246858d0e6e 0xb40df88b70ab2 0xb2411f8225118e 0x318c2d18885051a) (w 0x2b9a045c03915fa 0x22c2f485e706c2 0xf4453855f0aba 0x44021408b8072)))) (q (q (q (w 0x8fc016808b037e 0x3b62021c039051a 0x5c46d28d5f156a 0xf401681bf0086) (w 0x236c286402d8072 0xf63a584588073 0x10e0f3860b0a91 0x4c2045c2330a59)) (q (w 0xa7c3c740959206 0x7fc78140c38ede 0x26f421c8a650b02 0x369c20982eb1aaa) (w 0x390c46b40c59ad6 0x3b649f8600819b 0x140a08fc2330c4a 0x107c160413f8c3a))) (q (q (w 0xbbc3bd877101ea 0x3d420f416d85b2 0x141c43341a98c02 0x19ca0edc3070616) (w 0x2332105c07b0422 0x186c46382578222 0x1b442ba42858c3a 0x84467588cc8547)) (q (w 0xd7c40e88b916aa 0x12242ac855501b2 0x231c584832b086e 0x147429885350e52) (w 0x17c2238bb70cbe 0x116c22a884f0f9a 0x22ac3668389170a 0x324237878d10e2)))))) (q (q (q (q (q (w 0xaf405a897c857b 0x11bc65c42bd88de 0x3bc43287b685cb 0x11bc5b3836505ca) (w 0x10dc5be42e7910e 0x24c46d5832b0426 0x14d432f88c71612 0x17c5db875f0a62)) (q (w 0xe2422d845501de 0x22ac15e82e70d9a 0x221c03e846f10e2 0x144c16842bd8f1a) (w 0xbbc48f80d71836 0xaf46a18b2d144a 0xfbc523832b0912 0xb9e455846f10e2))) (q (q (w 0x247c0aa80d7195d 0x350c59685471a6e 0xc5606c842885e3 0x140c30f88cd16aa) (w 0x1d7c4b882e705e2 0x1e34244835f06ae 0x291c67e88c70656 0x22ac237887107de)) (q (w 0x116a173c0ef110e 0xf243c682e70ff2 0x21c44558a470912 0xb9e1f7846f110e) (w 0x2f142b081930409 0x16c02f82bd0bda 0xbf417b82fb1942 0x116c5b381091a86)))) (q (q (q (w 0x2cb43098a0916b2 0x33f42448af1073e 0x11bc19288711156 0x19741b8805c80bf) (w 0x33c2dc829f10ca 0x187c3e684dd106e 0x230422d88c701de 0x1dac46687ef0f62)) (q (w 0x17c21684390ea2 0x21bc3fd83910f1a 0x17623788871152 0x11bc22a8b6705cd) (w 0xdc15e405f80ba 0x291c0308453071a 0x17c43888ab00ba 0x116417282e680bf))) (q (q (w 0x176237805d00be 0x44082885f1991 0xaf603d868680bf 0x3c52172c55b1171) (w 0xee2173c2ad0552 0x1ec1de42f18112 0xa3c11285fa868f 0xd462af8d16869f)) (q (w 0xd4404883c315d1 0x13c467680a71796 0x92c6f88bc3032e 0xd465aa8287137e) (w 0x2e246d38b0d174d 0x774046809100b6 0x24c5ee8da518b6 0x8fc1258b2106a2))))) (q (q (q (q (w 0x10e414389bf005e 0xc841b08ed0805f 0x8fc1258df309ee 0x92408a814280b7) (w 0x4566f88f54811b 0xd466528c910409 0x232c3c888651115 0x43c3758ab086a7)) (q (w 0x11dc1798c7686bf 0x23606b808c86eb 0x92c2f185dd0229 0x4561438553047e) (w 0xa2c11f824906a1 0x23414389bf002a 0x104c1ff402f805e 0xbe01782ba86a3))) (q (q (w 0x2ba21bbc1c308a1 0xc947528115037a 0x92c21c85e91b82 0x2cac69b4379850e) (w 0xde430981150386 0x34ac57941c3811a 0xb5408383510872 0x184430985bf0386)) (q (w 0x23400a82490496 0x70e1bc8287137e 0x181427383770ac1 0x252c21f85e90bda) (w 0x5412583790386 0xa1c4df8115011a 0x17a20e1c02f03da 0x2eda124cbf706a2)))) (q (q (q (w 0x10f476543518706 0xcac1a8856086ef 0x10e42f68bc309e2 0x19441bb853f0c0e) (w 0x70c16382c906f2 0x92c4df802f03da 0x4540468015050e 0xc44d082f0805f)) (q (w 0xcfe19f8e808387 0x10e43748da714b9 0xa1c125802f0a7e 0x156c02d4351847e) (w 0x37cc1a88301032e 0xa1c01781150496 0x11bc3ba4115847e 0xbbc21c88e91296))) (q (q (w 0x23400a824b022a 0xbe14389bf005e 0x23615884ed1be5 0x2341488de71ccd) (w 0x8fc12580930562 0x3241dd408d805e 0x214c3a387d0822b 0xd461b687e68563)) (q (w 0x6560c781951a4d 0xef21a7c0c9069d 0x275470543799912 0xd342b743838322) (w 0x5c46ce43498692 0xe66148828f1b4a 0xe9e26e82af1ac5 0xa2c10280750351)))))))) (q (q (q (q (q (w 0x1a620d4c0c9044a 0x17f43ac89031862 0x6a46868d5f0b46 0x77c2ac8ed70e56) (w 0x3e1444587c105b2 0x864692855d0602 0x32426e82af02aa 0x35520d4c841074e)) (q (w 0x357c70782730402 0x6a426e82af02e2 0xd842ae84f68787 0x3294397826d0bce) (w 0x215c15789bf0436 0xd8626e8d0d016e 0x15643958d6105f1 0x15741808e911e4a))) (q (q (w 0xabc0d483c306c2 0x6a62af83a709ba 0x2bbc0c984390ecd 0xa2c26e82af0ab6) (w 0xd862da84808517 0x1d4a076c0ed088d 0x3b43b887c90356 0x1dec03d83ba874f)) (q (w 0x1d4c3c843c3874e 0x3241e143cb9e96 0xd841e1c3cb044a 0x81c7818d270aae) (w 0x343406482af143a 0xf5615d828b09ba 0x3c3c7de86370259 0x89406483c3189e)))) (q (q (q (w 0xabc2ad872b1ac2 0xf54792855709ba 0xa2c26e8d0d055e 0x10e468e428b8576) (w 0xa2e14583c389ba 0x155424a84f31115 0x220c0fc815d1a4e 0x197c0d5893d129e)) (q (w 0x32243a386870cb6 0x137415787c11936 0xaec1458f071082 0x1d1a1eac2250352) (w 0x1f0464d8c890996 0x2104157830105b2 0xf5c78183d487af 0xaec14584dd044a))) (q (q (w 0x5741bc43d58352 0xf541478d0d0192 0xa2c26e82af1e0e 0x35c20d4c1a90576) (w 0x2b92145ced90c3e 0xa441eac1930872 0x3c1c1bc43d7855a 0x38742748f7486f3)) (q (w 0x326c265844687cf 0xb641f388410f82 0x89470e81970602 0x3241ea8d0d1a4e) (w 0xf5e156815107ae 0x53c0a8818f13cd 0xe9c42643e7855a 0x222a1d3c3cb0c3a))))) (q (q (q (q (w 0x155c42087c101da 0x36fc10382bb074e 0x5440a782f9143a 0xa4468682250192) (w 0xab41eb81a907ce 0xf2e44f8884874f 0xf5e15d89ed0f2d 0xaec4f682110579)) (q (w 0x1f3c07a85570abe 0x100630f88510f1e 0x81c49e8c130601 0x32743a386870cb6) (w 0xaec0d5807b0f96 0x1e2c2ab855f0c82 0xe9c31e8401109a 0x12221d3c1a9055a))) (q (q (w 0xec087842106c6 0x3943bf85a1085a 0x28c27a872b01d2 0x9d42c4868f0ab6) (w 0x21b43d788a50aae 0x3960648225114e 0x156c0238c490789 0x8dc43588a500d2)) (q (w 0x57414980e5118e 0x7ec14a825d044a 0x253c18082c3058a 0x81c106893d0c9e) (w 0x1a1c32d865d0cbe 0x21343e58c9d0e8e 0x80c03d85571dfa 0x3b643c581cd05ee)))) (w 0x1a61018f8d0576 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117024657641177169),(2,131950053294161),(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,98967590600720),(22,1080966727188471920),(23,1121499123834839191),(24,157235464757270),(25,14496686215),(27,14497235079),(28,576519582752784426),(30,9150688562879261024410),(33,130307833176253),(34,8634062628074497925258),(42,126033247002113479417102347),(43,986407079811612875),(44,75264598469620858676224200),(45,5111783786803820587637561634480296),(46,1139543761330225266),(47,8634062628076712738963),(52,5030631855493245425777750238568560),(55,73450766964291902237212876),(59,133605495619790),(60,12322888955985366491143),(69,4722884429266077171738),(70,76171514141193877023252652),(72,13825851535),(73,1026919683100868776),(74,29058318350),(76,990912328639135890),(83,5111783787408652626005326196048072),(87,16617236416925606785221221818539524102),(89,127242468005662085500534803),(97,136343267500048),(98,9298280542511897731255),(99,10183021592041931055122),(102,4612095891077146583065),(109,1139547059864952986),(110,2040049),(111,85835947004605444445601809),(112,1135039609732260009),(113,123615100178951894835863575),(117,1080967277011443886),(118,562982392370012182),(125,14351864159359312551942),(127,14351864157160289263626),(134,14631256219),(135,1026937277300465858),(136,16712081522),(137,118761350152371),(138,10134487054),(139,56826413432934087280435375),(143,4612203964823819755545),(147,1139547611231650008),(148,972892980448026775),(149,157231907782670),(150,19193348118),(151,19193348110),(152,19193315342),(153,58639654561377445085495434),(154,72846267160996439760945346),(158,118761350373577),(159,28723617905),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,14905419600110310195234),(164,873791246241448070),(165,873793445264703622),(166,1558296054712647706),(173,107214464712872),(182,9334903709115873361934),(183,76473745659147929032982703),(185,9335151508814030282946),(189,1558296054712647754),(190,70126220951342822276407470),(191,133603750527158),(193,252231818252861465),(195,7302553858654636807934968194465862),(202,42041886280970012701146392644845707433),(204,76473745663674068514472104),(206,3948017612972643008526),(207,1558295504352788506),(212,1080966177432272974),(216,8966144562048615981250),(217,10994736881380184383498),(221,1139530565042978962),(222,76171514204273410609627340),(225,355825057190502422),(226,3383424),(227,1053944579064430763),(228,1053937981860438154),(229,4787228084062333391904306187575434),(237,199027308986435),(244,1085495067505434797),(247,100065692762255),(254,11142914381749125251086),(257,138555110064257),(261,4722875446256078282769),(263,1504246261309063182),(265,1504246261309030414),(266,1288161447306461263),(267,1089973376687399081),(284,3440768),(285,17833316235449543199735822),(286,282270278373146871828672757766),(288,12175837419852752576522),(289,12214042647),(291,1094507213153018030),(292,9187568539678109270162),(294,8634067138824709456011),(296,3948017612972643033105),(297,1089973376620331187),(298,1089971177462849682),(299,133057081180274),(306,594280738806801738289658585130),(307,16173621263),(322,133049565028466),(324,626472924366146514227314466984),(325,9150666023438097121409),(337,316946806196318514975489785870),(338,247605237042488134778759692312),(339,297135834677144667480610062360),(344,1288168044376326158),(349,1425454),(350,216198623455821841),(366,11585118260682304167978),(370,133054799429734),(371,981886435874668634),(376,1504245711217672239),(385,10552618574135507410991),(391,7158178969948368552070),(393,16376553667),(394,972886383378186374),(395,14794739153262386675778),(401,109412398870107956041179215),(409,1468216364308684806),(410,1468229558448218118),(411,76473708734142830358143146),(412,7674777890850203615367),(415,1089998668676325542),(416,1035927973007777808),(418,1035941177416278150),(419,216198623187353617),(420,13577380161132188737607),(423,55617339787097661344268311),(424,3948013103325701685262),(425,9298239990318202699802),(431,626472924366146538418315321538),(432,76473745663680669208248497),(433,76473118406817720896602248),(436,1089998115900416169),(442,139101979762861),(443,139104932765880),(444,8855364939787931009046),(446,118759470809171),(448,990912328303599755),(449,68915671633577930871070874),(450,1058466323049865370),(453,1053962173398221003),(454,1053955576194228362),(455,1053962173263995018),(458,94909606117824641413038127),(460,8412557571909225930902),(464,9187564041576375713986),(467,1080966177432608846),(472,102266326073402),(473,9335147005212926369975),(474,8486488675486767669382),(475,1504246261309063238),(476,1504245711217672206),(477,8590114830),(478,216198623187353614),(480,1558296054712647739),(481,102266863534208),(482,1117024664419311718),(485,1135039061318180942),(486,12766074709255832354894),(489,122407908650548009959440401),(490,136901479964839),(491,747790745763099784740229488657),(499,1135009372961054887),(501,1522266157712302098),(502,836881924189781387738358169625),(505,120960977428627),(511,1089990970819895442),(515,921139219441970303187357696050),(516,133605831172147),(517,1139547611231649980),(522,8523422703179470684310),(525,138546787246095),(531,252231819058135054),(541,9187559540726467076264),(545,1139547609419415733),(546,563016481593032760),(547,157234122432534),(548,576491542320398358),(549,576527280542253112),(555,25577717216070220029365154163137664180975942377482),(568,9335079443522806939842),(572,8855473083357954695207),(573,57491443542417847953778846112267059206),(576,9335151511563211866289),(583,194620672491619),(584,194621209362531),(585,194621209395299),(586,76473745663680668939780273),(587,16242229475),(588,16242262243),(591,252231818252861462),(593,1116958685869514831),(606,15705383139),(607,3539072),(612,1116963633671839823),(618,118760746180743),(620,13208413748962376736809),(622,16644497536),(623,13282160193960348811304),(624,3408000),(625,13282196226605859799080),(626,1974318),(629,14698438842),(636,1117020816129196200),(637,8965694149300729634845),(641,3506304),(647,3473536),(650,130305953980587),(652,35063091961364546388115530),(656,75264635376620353927921863),(658,601709891971126388096771883202),(665,133604085973038),(668,4722830383870988599310),(671,16712106168),(673,1135039063399416012),(674,316946806048740041741943750673),(675,1080994218401956012),(677,932356183070220359),(693,8590147606),(699,563012083009781840),(700,4722884455657577693222),(703,20871036942),(705,12617973809),(706,130307833077937),(714,576524531696156754),(724,76473708774696121416507574),(727,544999334170386520),(729,13872496542763753201720),(732,157233853972505),(733,264946674421302480245042307086),(737,1139547061408850093),(738,1117027414004367540),(740,1135043461982617780),(742,32342123342444148407058446),(744,157244792987662),(747,102266997989527),(749,8486340043496535490607),(753,16980582641),(757,9187505490382905008322),(764,563016481593065532),(765,576493741612089370),(768,1414199006430904349),(778,9150639022733335134321),(779,75264635376617605148655798),(780,27808651491857247890653210),(784,1837539574789636208),(785,14351864145614343323654),(786,1288061932712206361),(787,14499438098204019736582),(788,14647012050793696149510),(789,126033542186047456325828627),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,4612194984014454849553),(794,70730203498120360675893262),(795,1292565532004139034),(796,1771099121151069306894),(797,3547451),(798,1117024662808698958),(799,14315123789751604543522),(800,1117024664687747178),(801,3481873),(802,563012083009585200),(803,14647165183078376472610),(804,14794739135668052885538),(807,3449113),(810,3416349),(812,1117024663614005338),(816,2213875024314650247182),(817,626472622208501129054197973186),(818,14499591248083033849922),(819,576487143736950822),(820,1801510777770672240),(821,1819525176280154224),(822,3187043),(823,990912328437547147),(825,4722830383871055749134),(826,1035942827086372998),(827,252231819058159630),(828,1094498968963309715),(829,576493741612023834),(832,70374045958161),(835,216198623455821838),(837,4722929496602325114972),(838,211692274780913678),(840,8486331036855090684078),(843,4722852930459380867114),(845,576527279736946744),(846,927843786410024982),(847,9298239976027773534337),(848,3547447),(849,9298276032309361516649),(850,1026942225773822146),(851,70374851321870),(852,284758551601710761349782781978),(855,3800277003555106373646),(857,69521647338553067831886018),(859,8486430116046624178323),(863,14942313105852063088706),(864,15052993570294320398402),(866,1292583676697788442),(868,136905439977641),(873,27506088022592307956236302),(874,70730204155715728079011854),(875,3514703),(879,3187027),(880,1080944184179867760),(882,98967590600732),(884,9187568538578396356792),(888,3514715),(890,1116972981198831736),(891,1058466323049701515),(892,1053922586415644778),(893,414381198463688726),(896,157242645766166),(898,9187514492084198899906),(899,9298280541410641150081),(900,157235464552465),(904,1292596872448065618),(905,2973999),(906,623992506535580601426821488657),(907,157233317068817),(909,8966153571994233585811),(911,307042983687456028022492430370),(912,238049569194001),(914,12323397862743259406350),(915,1139543761464467657),(916,3481969),(917,15705358563),(918,1892398),(920,3416435),(921,3449203),(922,1504246261309030447),(926,1859759),(928,360331405596737553),(929,1080992019109970070),(930,136355885244595),(931,157234122432526),(932,216198623455789070),(934,118761216123083),(937,216198623455789073),(938,75264487744112720610779286),(939,2351232),(941,15975398314778928013338),(942,34458075586179676921987090),(943,157235464585233),(944,70370489188366),(945,133605831188693),(946,51509613241051774149857492653679403030),(948,50180385245266858240042181398203031566),(958,1925166),(959,133605831123122),(962,4722848400468722704410),(971,1360149213027319825),(987,133056678477936),(991,34714767393885933500583382057903757640672481845282),(994,70730241049204429214081162),(1001,9150638968851158327395),(1002,100065692762251),(1004,819735405792378934),(1006,837749804301860922),(1008,977397129965658290),(1009,2454431560583041301546289728946210),(1011,360331405865205774),(1012,8929070911222122463402),(1013,15436898511),(1014,15827788350986566361114),(1015,1139547061408899277),(1017,8633923006042299809964),(1018,2332724719933924086383570313297926),(1024,8633918497494601515146),(1026,1135006073687965820),(1030,76473450488742895968469198),(1031,109412029908202684592807978),(1033,139104530178254),(1034,360331405865205777),(1035,3122383375952297372136621685297776514333548554),(1036,42041460300847410784164117699071959054),(1039,7969475375035735818254),(1040,157233317101585),(1070,1080990361251618863),(1071,1053958323832209555),(1072,1292566082363932698),(1074,508950193568432145),(1094,157244794028054),(1129,133605361385670),(1130,576524531696025650),(1131,1288079524898250777),(1132,136905507012789),(1135,16624574905800796888285198),(1136,563013732679901244),(1137,3449209),(1138,1089987120515678387),(1139,5132063721130307070606631761248429),(1142,9335174029561348718773),(1143,1139540460647653546),(1144,3481959),(1145,9335169527061367193785),(1146,12765628834200420999194),(1147,1288129554288173110),(1148,76473708765686722736103618),(1149,133605428519114),(1150,986404329086156979),(1151,8892357585753777774786),(1152,133605830647955),(1153,3547423),(1154,11142297321521979711530),(1155,16107044879),(1156,8855432571309320577136),(1162,11142315338119512449038),(1163,113812808974352),(1164,8965991420966902775942),(1167,14027399318),(1173,139104596893867),(1176,3481935),(1177,4722848418062922276878),(1179,3449143),(1180,15532703475857474396182),(1182,3416379),(1183,2580767),(1185,1134987379708313724),(1189,1139536064882999490),(1191,3481903),(1193,1396217593001721878),(1195,14765744323),(1197,777500098112323837167787278395),(1198,10588949044705714552854),(1200,16980418780),(1201,1292563883072307222),(1205,3547439),(1206,76472970792326687528386754),(1207,3416445),(1208,3514655),(1209,9187573042176412975271),(1210,93698687838172068329078806),(1212,14315123807345938333762),(1213,16980418748),(1215,1139547611231617208),(1216,102816686686381),(1217,133606032556210),(1218,139100771729562),(1222,132503769120943),(1224,18136064257745605194104854),(1225,1139547611231699122),(1228,3416411),(1230,1135004421198839854),(1231,1139547611231748312),(1233,360331405596770321),(1234,138554572283928),(1235,16712007864),(1236,1058448728716075162),(1238,990912328639307915),(1242,16309330130),(1245,126456320278555),(1246,102816619602090),(1247,16711983288),(1250,94905289007684416478355482),(1251,136351858475181),(1256,103366642786347),(1258,102816753819802),(1260,3122240455364105195389349438561857214248787978),(1261,16616688715103144019930474951534026758),(1262,2170465435547780508135207559380998),(1264,13651153631026661179442),(1265,1099011912761753775),(1266,32340979549720044529565710),(1270,9150639005139001606187),(1271,355825057190330382),(1272,13208332681418425950255),(1274,14020592919508079771708),(1278,1117027414004408500),(1279,139102986346675),(1281,990912328639144083),(1282,3481963),(1285,76473708765686722736128212),(1286,11585073225236054728730),(1287,109411771653779054783848495),(1288,3416427),(1289,284758853980834193189330411567),(1290,132503769112745),(1294,136901815623856),(1296,9298086821201158496334),(1297,132505916866767),(1298,139104597278907),(1301,1026936177654595734),(1302,13893181590),(1303,133605361270938),(1305,120410617364630),(1306,3449191),(1312,118761349931155),(1313,14094508182),(1315,125358889861314),(1316,115462613680263),(1317,8412706208291061588118),(1318,1121521666105114818),(1321,1026941675279843522),(1327,2028404386284037923462673126735878),(1329,1085492868750647490),(1332,1094477526070542490),(1333,102815948423322),(1335,9335174022963406774466),(1338,133605361385622),(1339,626468692609219500911581560987),(1342,139104597270716),(1344,136905573990569),(1345,100059182391311),(1346,100067235512335),(1347,120410617782426),(1349,103915862581386),(1350,1094498968359362743),(1356,9335151511563212128460),(1357,84629271881429188815798289),(1358,2028466290842674116885172300431366),(1359,16711827606),(1363,13356005721448725102666),(1365,12765709907790410670109),(1366,12765628834750780792861),(1367,136904768684209),(1368,9335174029561080512725),(1369,32342381650910976496230442),(1370,134702725243050),(1373,1099011914909311159),(1375,13208413754460270772294),(1377,1035925232752582790),(1383,100617260703910),(1385,8043600130098720235574),(1386,282281160218219458583758716934),(1392,8486475166888452751554),(1396,16711909584),(1399,8486331036855090659496),(1400,15906570445),(1404,139104597401773),(1408,76473745663674071132086466),(1409,11811659833),(1412,131955691249870),(1413,129207314825421),(1414,127008090243279),(1415,1080992019110232231),(1419,9298276039463033012434),(1420,626472622208523650901095186612),(1421,120960977158219),(1422,1139544311153000629),(1423,139100771729578),(1424,136905573990583),(1425,139104597278893),(1427,14942272563556993163270),(1430,139104060407995),(1431,136905506906317),(1434,14497136663),(1439,5132066196407620016681475903127746),(1440,819754099772031030),(1446,139104060350652),(1447,1067478470576660674),(1450,136904768684215),(1451,1558314196654506013),(1452,9335169527061367455956),(1454,102816485294234),(1455,8929066404872709161106),(1459,120960977551507),(1461,76171514204269013838307544),(1462,114852675792886373922201692),(1463,1089990971088339142),(1464,8929273590249864986825),(1465,139104530219221),(1466,133605831155925),(1471,1121530463808970936),(1476,139100771664026),(1477,76473524199153047258488986),(1479,1089975025887764626),(1482,9335115471767922434203),(1483,101167351947411),(1484,70729097265498520244568235),(1486,1094478076094881962),(1489,1666447868389384242),(1490,9298280542513911234761),(1493,9335169523209788121261),(1494,1139547609687875765),(1495,8929070911221921120426),(1496,626471715514145429128184512692),(1497,1094478076094660755),(1500,9335169527061702738093),(1503,1135041812513849533),(1506,136904701575337),(1507,1139536064883138754),(1508,16711786699),(1510,601707171482019217629267410998),(1512,130306826453197),(1514,1094478076094898330),(1516,1089990971088298185),(1518,102816686669997),(1519,73450729886136926427553966),(1523,133606300934298),(1527,851282596369686674),(1528,1094477525197996179),(1532,127008090218643),(1534,9335169527061703000269),(1535,109420847483397314911485994),(1536,626472622208523650349258932396),(1538,1094493470600011923),(1539,14765654217),(1541,103366643761299),(1544,157236269916174),(1546,76472970792326687394119834),(1548,1121523865061097589),(1549,1103514961828012178),(1552,1121521663957368967),(1554,873796744135131270),(1556,114852675792886373519163437),(1558,1035943376841785478),(1560,133605831172274),(1561,133605831172277),(1562,8966135553747634798738),(1564,8929066404873044705419),(1569,32644945066119525420056590),(1572,2089335797133173826439968242941962),(1575,1080966169043017775),(1576,15369437304),(1579,9335137972173470589105),(1580,29922832695026112912244742),(1581,132503702012077),(1582,15638012054),(1584,136905573990589),(1589,1139543211641512123),(1599,13651113095330943262770),(1601,508950193299996689),(1602,1121521666105172172),(1603,139104597409979),(1604,13824811023),(1609,70374046162966),(1611,129207314784410),(1612,134156727894235),(1613,113262180548635),(1614,131953878499355),(1615,163425616307353245215308726278),(1616,1089970077414260850),(1618,68915929865480813361356946),(1619,837768498281513018),(1620,8117553796213009563823),(1621,133055739748507),(1623,76473487157030168680571050),(1625,102816753819818),(1626,9335151508261589835914),(1627,76473708662090184122540187),(1630,1035943374761410694),(1632,115460466196614),(1634,12322906976431257542726),(1635,8966153560996902494342),(1636,8634062630277010899082),(1638,73146948904731627220058258),(1639,846779545893945483),(1641,59485062437019639940388342522091995207),(1644,1139544862318100657),(1645,1974499),(1646,1139547611231781052),(1647,8486321992267675230262),(1648,9335151511563211866284),(1649,138553297944777),(1650,118761350152338),(1651,9187577558973266985127),(1652,623997044361407791257462669479),(1654,139100771778736),(1655,9335115476166841483452),(1657,74962293209714411527602344),(1658,1139547610761617589),(1659,136905506881717),(1662,8892357585203820658882),(1663,139104932790453),(1664,12765628834750780792858),(1665,599232500292505204447992463560),(1666,13355929156955920621615),(1669,1121499123834814637),(1670,136901480038566),(1671,128107668955304),(1672,599232499849648223295100059798),(1673,134704335896755),(1674,131955691233486),(1677,9298212923638247186507),(1680,8597218685024296616130),(1682,139100570378413),(1683,8929061902373466046630),(1685,136903292166328),(1686,91277773661069779199713294),(1688,1026942225773961410),(1689,927841582420713487),(1690,8634067138824709456076),(1691,1080994218401956011),(1692,134702792351920),(1693,1117027411990913211),(1695,9298276039463032750258),(1697,12483518599),(1698,133605361385495),(1699,100067303096374),(1700,100067303014454),(1701,6715403041492127555638),(1702,100067302817846),(1703,13208386729564038815782),(1704,1116996073896149165),(1705,139100503318704),(1706,103366375415984),(1708,599232499111769452597506064552),(1710,136903225057464),(1711,75264635363083714307678375),(1716,9298280542513306984598),(1720,1116991675178483832),(1722,13355924648408021327914),(1725,100065961238662),(1726,1121528810917257389),(1727,8966203106642600845463),(1728,103366643605651),(1729,1053945129424298158),(1730,164713282643592123120496281013406914592793),(1731,139104060399803),(1733,1089984367172116495),(1735,247607957310063223079140941863),(1736,1000293334364073782189368819741),(1739,8633913996085943459883),(1741,124806650757288),(1742,8412557571359201657000),(1743,1026919682631073959),(1744,8412526040113757872262),(1745,564557181948496944749679534214),(1746,102816686661805),(1747,1135041812513841332),(1749,1089984367172657233),(1751,1117012562744901725),(1752,842273747780362407),(1753,2332722233172369314840953806209030),(1754,103366442475691),(1755,9150404784419448447030),(1759,136901815558313),(1760,9298262511619103187123),(1762,113643749955257346237980728),(1763,3166841946425577600608726120151796729356886022),(1764,133605361385607),(1769,101167352062087),(1770,1094478076094898346),(1772,1094477526137757831),(1773,68915671629080378624761991),(1774,9335169527061367193780),(1775,76473708765672976156090523),(1778,626472622208523650349258932401),(1783,9298280542510018601129),(1784,1121529364296949929),(1786,1135044011537260713),(1787,11437499272096421175318),(1791,133605361016971),(1794,98967590600728),(1795,1053941280395296874),(1797,1026919682631098536),(1799,927840490828922958),(1800,8486430115490425069607),(1801,14630215707),(1803,1769667),(1804,3039519),(1806,1139547611231748280),(1808,126450682748951),(1809,1035858154019414039),(1811,1035926881885814886),(1814,9150620988537844391975),(1815,3948013091778749390865),(1816,1094500068474699926),(1817,133606300934345),(1824,355810761995763734),(1826,16711983320),(1837,1914089222441812010),(1843,623997044361407791257462661287),(1846,8412706208291061620930),(1847,70374045990929),(1849,891425031574052344718489354278),(1852,4125806661722910743014263376384913609589063714),(1853,76473561128674390548431036),(1854,14942159963120948363279),(1856,1089998668676251814),(1859,11585037196439035723823),(1860,102816686645402),(1861,139104060121269),(1862,1139544311555612853),(1863,1010267275345448851108805279782),(1866,82209907541635740163252238),(1868,6125886919503658430242193880244238),(1872,42041886280970014250817021570335572137),(1873,3154345999),(1878,9335169524304802873450),(1879,8633923006042031358099),(1880,119857170497679),(1881,131956025983003),(1890,14631002247),(1892,1103507265045233832),(1895,43435205804046),(1897,7505115550093248009750285254524978),(1898,1094478076094881946),(1900,1080962878159519856),(1901,950362888019001491),(1903,1026919682966642856),(1904,108203104088588605979025455),(1906,139104463233197),(1908,1053910490579599466),(1909,4169446095851568209937),(1910,7626800101776696917023053826572344),(1912,139103456174248),(1913,1139547057851531384),(1914,1139544862251368629),(1917,747786513489713412628992614414),(1918,8855491099955487432747),(1920,4612167953620597448718),(1921,131953543487662),(1922,927843781712404495),(1923,1080977165501472815),(1924,1288072928096919569),(1926,12482469904),(1927,1080966168439021595),(1928,139100771663923),(1930,981883686357368922),(1931,1139547609419407541),(1932,9335079424828491792552),(1934,102258474082319),(1937,9298240005716868702286),(1938,8929075414271926919334),(1940,6789212565475876470904),(1946,9298276039463033053394),(1951,1067478468093370536),(1957,9298212957725321977899),(1963,127008090218646),(1969,8486349051803691532462),(1973,9334894775594703487126),(1977,1414180314800414770),(1980,1080994214576505000),(1981,119859250151451),(1982,86745039725285669549088794),(1983,15502786584),(1984,1090000315997306989),(1985,9187582062569740214446),(1987,15771500568),(1990,1139542659402473646),(1997,15503065112),(1998,16173875224),(2000,15771222040),(2004,1080992568866095151),(2006,1053939631262097546),(2007,8929251073900189802646),(2014,72544183090806216125177899),(2020,1288168046523809839),(2021,1288162548965589039),(2022,1116996623987441784),(2027,128649974374415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574825 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a244b887470f9d 0x21443c783d700f6 0x155c15d80690c3e 0x101c16d8f7280d3) (w 0x1a2072c731127a 0xe9c0d4863d0abe 0x89406480ec80d3 0x3a61578d0d0522)) (q (w 0x1f2c64e8f7d025d 0x3b642688cb120e 0x356417b84951439 0x22fc0768f8d1db2) (w 0x157c2ab855b0576 0x1a415783a7110a 0x3874687897e81db 0xabc7c6855b1ab2))) (q (q (w 0x220c2aa8d588803 0x1a1c7bc81ab19ba 0xbdc64d8c89143a 0x10044208e0f1e0e) (w 0xabc1d382bb1f1a 0x170477a440180d2 0xabc6928e0f081b 0xe9c20085590abe)) (q (w 0x155c7a5406980d2 0x1f4407a807b0d0e 0x1e442af82bb0422 0x187403483cb10a6) (w 0x2012034c1a901da 0x233a076cd710c36 0x3d415e41a9850a 0xaf62a88068850b)))) (q (q (q (w 0x184a1d3c5e31771 0x14f41d3840180ee 0x354c16c8a151c1e 0x3bec0d582070586) (w 0x24f464d80691106 0x1d1c32f894f0cb6 0xaec64488410f82 0x14f470743a7857a)) (q (w 0x354c16c8a150c26 0xe9c103846f0586 0x197c49e894f1df6 0x326c64487470cb6) (w 0x153444181ab0f82 0xaf442082bb00d2 0x137430d8888874f 0x27142a68882881f))) (q (q (w 0x32243a3865b127a 0xe9c44587c11936 0xaf442082bb00d2 0xd3e1a7856a857b) (w 0x1a603485530579 0x360c15ec5550d21 0xe9e6a9823f0552 0x3d8c5ef8def00b5)) (q (w 0x368a02dc2af143a 0xbc146817102ee 0xabc4df8da50732 0x13742af863c82ef) (w 0x42a1ccc06902ee 0x184c5ea871b08de 0x107e0dc81e111e6 0x2e241438ddf1455))))) (q (q (q (q (w 0x25ec20f8b1f1baa 0x2eac395837505de 0x3e34156828b0ab6 0x3792219c4dd0406) (w 0x10cc6768bdf0aae 0x80c1778f8d0ab6 0xe6403484dd0c7a 0x10f62628b0e8867)) (q (w 0x10fe686802f0521 0x130c6b4444f855e 0x184a228c2af1cce 0xdd40f28e891f5e) (w 0x11441778f6b19da 0x113c15789bf005e 0x33a2229c0690866 0x156c6c187f305de))) (q (q (w 0xa3c06483790aae 0xe6415d84531302 0x10cc227815d055e 0x10e44b9437980d2) (w 0x113c1bc824b1302 0xde60348433055e 0x178c0468d7f051d 0x35f42278973137e)) (q (w 0x236157806906f2 0xbac2a6898d1b05 0x376c0468df11b42 0xabc4df844f1afa) (w 0xde2046c37900d2 0x154420743998a9a 0x222a219c379011a 0x10ce1bc84330aa2)))) (q (q (q (w 0x28544bd8d9d0fe5 0x316c1cc843305de 0xde42a9837900d2 0x3b942a88e0e8733) (w 0xe6415682a906f2 0x1544207888a8733 0xe6604683790732 0x2c7c7b1841f0fe5)) (q (w 0x166c3bf8d3f1a76 0x153c2a98cdb1b06 0x2341cc824b0a9a 0x260a034c06906f2) (w 0x29a40ef83831b36 0x2f5413781910496 0x236125828f0526 0x33f20c8c155195d))) (q (q (w 0x151a125c46f148e 0x5ba137cd370322 0x16fc73d429383fe 0x374c0a443798642) (w 0xe662538f3e8707 0x91a207c5b50b31 0x11cc5fe42478aa6 0xed600583b4883f)) (q (w 0x5ca1bcc32906f1 0x26b41264173864e 0xc9e15c8fbc849b 0x2b82219c0110f89) (w 0x39145b544539c2e 0x11de70b8d2088e7 0x29da23ec97b19dd 0xc8402c437f86fe)))))) (q (q (q (q (q (w 0x8ee07a823a80b3 0x1a2a137c26f0a85 0xc24057447f8c3a 0x29e72280a6815f) (w 0x239a184ce170d65 0x127422b42f385e6 0x12b6238881888af 0xde2259c7070405)) (q (w 0xc6c0b9431d863a 0x166194805882e7 0x3bb2144c2ab0511 0x35435b42ab8c82) (w 0xbce0aa82f28637 0x3b12194c4e90e55 0x127425b437988de 0x13164e389808973))) (q (q (w 0x116a170c2e11851 0x132e23788f9169e 0x34d4276c3ef0495 0x1d1c07a886089e3) (w 0xb6427ac08909e7 0x6a227bc2bb00d2 0x11c6248c99046e 0x12342cd88ce89ff)) (q (w 0x13fc0e5851d1a0a 0x21dc46282bb08da 0x89423788531162 0xb140fd80ed0b92) (w 0x24f4508894f1aaa 0x3d432d865f040e 0xb7c16d8747050a 0x13dc27a80890f22)))) (q (q (q (w 0x1a407088531e96 0x1cac45e87d10576 0x80c30d846b0a9e 0x1c20e5c4dd08de) (w 0x1c616a81eb020e 0x13540a58107199d 0x80c50a80ed0906 0x11b423588b30656)) (q (w 0x11bc26e861b10f2 0x88427785868297 0x10c176880503d7 0x72c6c1805f0296) (w 0x22cc43c832b11fe 0x11ac03483ad0c36 0x1374237820308da 0x3f3402181ea8297))) (q (q (w 0x6e426a81408087 0x11b4235832b00e2 0x87c2418875115e 0x1c623784dd0406) (w 0xb4465582870849 0x316c03881e105aa 0x10c50a80ed0906 0x360c02f85c91576)) (q (w 0x1cac47f8069075a 0x11ac457832b0a9e 0x80c0a5887508da 0x13d2021c4dd08de) (w 0x10c42889ed05c6 0xaec0a588d10f9e 0x80c2a9846f00d2 0x80c2a684dd08de))))) (q (q (q (q (w 0x1aa2021c4dd08de 0x6a411280f507ca 0x2bbc42889ed0132 0x35c41548d831866) (w 0x154c1d683b50f9e 0x22ec2a6872b1186 0x80c2a780690086 0xe041c1405f89ba)) (q (w 0x17a038c2ad01c2 0x10dc03884f903d2 0x21d44578489148e 0x80c2a78043076a) (w 0x17e03483ad09ba 0x17a0a0c3ef08a5 0x1a41d6854f026a 0x137443a88af0406))) (q (q (w 0x81c48a899c80bf 0x13742a78202826b 0x33f419081408297 0x21e44598069075a) (w 0x12340d441418c36 0xe8c28e88fb1a0a 0x384523843719e6 0x22f443c88b3090e)) (q (w 0x10c101814b0282 0x137402f861b10a6 0x158c4a78a05026a 0x17c30d88530406) (w 0x4bc32f84e509ba 0x1f442987d101ea 0x17c30d82030f22 0x2312070c4dd00d2)))) (q (q (q (w 0x17c30d80e10a9a 0x3b2070c4dd0406 0x1c427c8d8303d2 0x291c21b85530a9a) (w 0x5040708487076a 0x186c45988790296 0x1a41d6820300be 0x203202fc04309ba)) (q (w 0x1a41d6853b09da 0x10c596895712c2 0x1d1469a407180be 0xe645d58375163e) (w 0x137403483ad0516 0x17c0218b2d144a 0x4cc4de40e180e2 0x255c7c6823f1b62))) (q (q (w 0x376458c8de48267 0x384156814919da 0x41c08280710266 0x17c4ab82ef01b6) (w 0x12e40a340718086 0x8dc198862d18b2 0x24c41608213045a 0x4e40d1893d146a)) (q (w 0x1a3432d865d0cbe 0xc46278f0f1d9e 0xf240238e410112 0x12240a4815d0576) (w 0x35c16c8f25042e 0x184402e80c9083a 0xda42e28d11078a 0x6040a8895709ba))))))) (q (q (q (q (q (q (w 0x1c404c8b09055a 0x1a41d6805f0086 0x1c4021809907ee 0x1162070c3f900bb) (w 0x1740708133972e 0x202ec043055a 0x10c09940e18992 0x15041c6413387f2)) (q (w 0xbec00b86130a6e 0x445b381330552 0x10c4b08069075a 0x2142099c05d00be) (w 0x327430f87cf01ea 0x1e3c30f878a826b 0x29f41fb85c48283 0x2c2402f82a905f6))) (q (q (w 0x2bc20a4c069075a 0x29f42a387450fc2 0x187c1eb8ef31a4a 0xa320a5c05f09ba) (w 0x6e66a989ff03fa 0x6e414585c51645 0x17c02184dd07ee 0x52c77986128373)) (q (w 0x1740a481b90c3e 0x1f41d680991612 0x5043af865f129e 0x10c26e813500d2) (w 0x526099807100be 0xfdc2ac8f8d0b89 0x2c2402f8ef314fa 0x2c620a5c069075a)))) (q (q (q (w 0x6e415482fb07ee 0x253c0a4814b0c3e 0x5043af807d0cbe 0x4cc04c8b09026a) (w 0x137403483ad00ba 0x176038805f0086 0x26469a867917f9 0x258420f84ec8133)) (q (w 0x153c395809912ae 0x17c038805d0a9a 0xfdc03483ad0086 0x153c2a6872b0132) (w 0x1a41d6807100ba 0x230a021c04300be 0x1e3c44c8daf04a2 0x226a02ec8d10f9e))) (q (q (w 0x1afa02fc8990c36 0x22f2038c46308c2 0x11c31183310a9e 0x10ac06b80d51286) (w 0x67c4bc83e507d2 0x11844cc83cf065a 0x196c40a89ef08c6 0x3dc608836d033a)) (q (w 0x22c43e88791118a 0x17430d88771006 0x17c10180690a9a 0x214a04cc04309ba) (w 0x1cac08e8a8d05be 0xa842558097028e 0xfb419a8a9b01ce 0x1b8c00180cb014a))))) (q (q (q (q (w 0x1c41f2875d0d86 0xf3c0cf8665062e 0x10b432a89990c9e 0x20544f7846308c2) (w 0x67440f865b0cba 0x231407b8c1106da 0x22c43da87d10f22 0x17430d88771006)) (q (w 0x1a404c81a90a9a 0x10c26e805f0406 0x1e4430d878e8007 0x17403e800280bb) (w 0x382001c06909ba 0x2b3a02fc0690a9a 0x3c542c382250326 0xb6417b82fd0c6a))) (q (q (w 0x14ec59686131086 0xaec5318cfd148e 0x336c2a98e8d16e6 0x225444b854d00ee) (w 0x1a41d6888f10b6 0x51a04bc0030086 0x1afc15080a501be 0x67c1e789d90eba)) (q (w 0x118432a89990c9e 0x173407b804708c6 0x1b5432d865d06da 0x1f6c422883d0fba) (w 0x4c43ce884b0f7a 0x32406b816d0c6a 0x64c5678291044a 0xbf467985870302)))) (q (q (q (w 0x10b421b82d905f6 0x1dc2448b2d0c26 0x187c04b80030086 0xeb42a9831b0576) (w 0x207a023c54f00d2 0x1f3443888f901ee 0xc03480471182 0x207a023c61f012e)) (q (w 0x21c407b8099948e 0x2852052c8c10f9a 0x291c189815b0c0e 0x354c05280770912) (w 0x11c29d853d0afa 0xc0218069075a 0x1832023c61f012e 0x12a425388ab00ee))) (q (q (w 0xfc42a7845281bf 0xf7c70b8cfd014a 0x11c1f08487090a 0xc06f861f012e) (w 0x11e03483ad0086 0x3acc0008351117d 0x10c03480470003 0x8ea023c61f012e)) (q (w 0x8ac0b081470346 0x304249862b096e 0x11840388a9d0dfa 0x108c22b83e5029a) (w 0x26641b78367166a 0x11840518a9c814b 0xb6409182c1023a 0x14d41d5861300ce)))))) (q (q (q (q (q (w 0x28d40528487148e 0x213432a893d0c9e 0xd94196832f0662 0xecc03b865b0cba) (w 0x231c3af87e71346 0x1f2c43588a50fee 0x50475987af10da 0x15642a683c50576)) (q (w 0x11c27e805f0aaa 0x1a41d6809701be 0x11e30f80030086 0x89411b81bb1099) (w 0x2a7406580c10c56 0xcbc3fa847b08c2 0x15641e280790636 0x197c2aa89991262))) (q (q (w 0x1d7c3f389a30cb6 0x1ebc3e588a50fee 0xeb432c81411d66 0x187c001804300d2) (w 0x17e2a6805f008e 0x57437c81ab0d19 0x3c9406480d70fba 0x71c0328d110636)) (q (w 0x43410b82bb0122 0x5441568a1505de 0xeb402f838b0a9e 0x1fbc039804300d2) (w 0xc02385891dca 0xbbc17d8d5880cb 0x315c180406785ea 0x262039cd5915de)))) (q (q (q (w 0x381c0ad8ca70206 0x1a403982a905ce 0x25ec3f78ee50086 0xc2a7855300ce) (w 0x1cc6ce81ba80e7 0x154c18d806712f6 0x3b940218069075a 0x1624032854f0006)) (q (w 0x1962023c05f008e 0x187c02f80470002 0xef2000c04300d2 0x11e06482bb0422) (w 0x2b3c147815d02e2 0x3bcc4288f73044a 0xc16c82ef05f6 0x304432d893d0f1e))) (q (q (w 0x232402188990f9e 0x14742b9405f8002 0x7e430983c50962 0x65c15d83630aaa) (w 0x196103832d0436 0x88c76f83370579 0x1942ac80031f1a 0xc04103809f0076)) (q (w 0x190c3948875115e 0x384608865f129e 0x3dc43283651906 0x1a44648eeb0c82) (w 0x1f3c3c780431132 0xee02f80030002 0xab46b885370801 0x19041d6803b0552))))) (q (q (q (q (w 0x226403488c91dd6 0x43e7878f0086 0x35c201dc05f0006 0x18aa032c2a9055a) (w 0x2a740a380cb045e 0x11ec230811900e2 0x10401f806b0fea 0x81c04f809d0042)) (q (w 0x23342e180650602 0x320c320805f0076 0x23240708eeb10ca 0x1ffc439800300d2) (w 0x3dc3c787b3115a 0x197c321865b1332 0x444c87cf1822 0xf3c03840218086))) (q (q (w 0x3dc1b6819d102a 0xec2a688c28077 0x226401085630cd6 0x21cc45687cf0f1e) (w 0x17bc02180690002 0xbd458e40018006 0x600084dc8007 0x1ddc26e85530281)) (q (w 0x1a4000808900fa 0x8603e801a8003 0xee177897b1e31 0x1063e7861f0f95) (w 0x10e426861f10a1 0x54400082af0329 0x63c100822280bf 0x4157843f19da)))) (q (q (q (w 0x19e0b882ba80cb 0xabc2748e1d06d1 0x367c14640718002 0xabc2e58c511e52) (w 0x1c402f40738002 0x5dc023842880bf 0xabc21f815d0872 0xd6c21e40478002)) (q (w 0x10fc21c85ed008e 0x1d52023c001055e 0x17b44c084c3005e 0x10fc3c8843900ca) (w 0x18740238001055e 0x34942618d58805f 0x25fc0cb8d2700e6 0xabc21c85ed1e2e))) (q (q (w 0x337474c40478002 0x55469281e50576 0x1961038001055e 0x14fa048c02f008d) (w 0x354c1578d270b6a 0x2661ea80978002 0x354c051c2f700e6 0x40178091143a)) (q (w 0x226c28d8714814b 0x79c5df88d30b26 0x35e13982f903be 0x81c0fc82010575) (w 0xa340ae80d70602 0xcb42118b091a26 0xd4c4d1894f06ca 0x3d41e8865f1642)))))))) (q (q (q (q (q (q (q (w 0x1e4442982b10872 0x1a41d6802f014a 0xbe30e8001055e 0x1a469280890575) (w 0x19a052c001055e 0x1a41d680971912 0x11c6a9406780be 0x106c052806700e6)) (q (w 0xe9a033c61d00d2 0x63c6ce803b022e 0x106c67682ef014a 0x18740178067087e) (w 0xabc2e58c5100d2 0x1f4034402f8002 0x1ac32440678f16 0x27c04e8259007e))) (q (q (w 0xc04032820700e6 0x1ca01fc001055e 0xfe01f82f705ea 0x253c01f805f0131) (w 0x1ebc3c5865f0c86 0x1a410a8669000a 0x1fdc45280010b96 0xfe01780670bde)) (q (w 0x1ebc09880e3025d 0x1fdc43585cb0c42 0x7e434489710bde 0x10fc0ae802d0576) (w 0x33b4103802f00ce 0xfe00082af007e 0x3bc147808d08a1 0x4c4097843f0192)))) (q (q (q (w 0x1f400082af042a 0x312032c0690f16 0x1174744890912e6 0x3274759843f08b6) (w 0xd9400082af01de 0x19432f8931041e 0x14034878b00fa 0x3b62033c02f007e)) (q (w 0x342c50e82eb07aa 0x57415d81f9040e 0x4157843f005a 0x1ae21c8000805b) (w 0x12dc2828559117d 0x1a41078179116e 0x2bba046c15d000a 0x17b4267808d0986))) (q (q (w 0xb0c1f3822500d6 0x213417180e90c02 0x253c4988067005a 0x197432f893d146a) (w 0x1e2c03e80650cb6 0xabc034803f1196 0x1f2a016c02f0002 0x3e32017c7d10c3a)) (q (w 0x415785c11abe 0x41ea8072807f 0x187401687d1007e 0xbdc0488300807f) (w 0x1dc43e8807d007e 0xb400082af00d2 0xfe01687cb0c3a 0xfc2278047012d))))) (q (q (q (q (w 0xb6016802f0002 0x1f401fc1150785 0xb8c1a7406580d2 0x1943b8879101ea) (w 0x196000802d055e 0x1dec03e802d007d 0x1ca016c06900ca 0x105c7c18dc11302)) (q (w 0x5e40ba85e716aa 0xfe00082af087e 0x342c50e82eb00e5 0x130c01f40658002) (w 0x4157802d087e 0x40bb805a807f 0x19201fc03f005a 0x10fc01f82fd07aa))) (q (q (w 0xb600082af005a 0x28746a98ced0145 0xfe000802d055e 0xa240398d251ab1) (w 0x4157849500be 0x2b0c1bc861280b7 0x3b7c69281e51712 0x339c0c785c100e6)) (q (w 0xfc02d843f05de 0xb415785cb18a2 0x130c2f6403f8002 0x5e47bc86130906) (w 0xabc21f82ef031e 0x16e01f802d0002 0x11e02d80470059 0x33b417b807100e5)))) (q (q (q (w 0xfc0238a1d1aa6 0xb600082af005a 0xfe04480f50c71 0x601680dd0001) (w 0x20aa016c5b70a41 0x112a023c7a5019e 0x40c47a405b853e 0x384c43085d080bf)) (q (w 0x17447bd812e80cb 0x1a6067868c80cf 0x1ae1fd824f0b41 0x226a038c757025d) (w 0x33c1dd40739a36 0x2461f28b56811b 0x361204bc2611b21 0x26621784310542))) (q (q (w 0x168204fca4d0bd9 0x116461280b5028a 0xfdc01b8389084a 0x154403b40a391f6) (w 0x32246968212814b 0x1de47758832818b 0x50206bc8350f76 0x79430940df80f6)) (q (w 0x2dc44a540e383c6 0x337423a81571c2e 0x38c23781e303ca 0x40c3de40e3955e) (w 0x384c7bd40e781ee 0x436362812c81d3 0x2a0208ac4e71295 0x6ac33d41178b6a)))))) (q (q (q (q (q (w 0x37dc5818a0c8233 0x197449b865b127a 0x5264ae84468267 0x17320a5c1170331) (w 0x374017414d80fa 0x5b666984b482c3 0xa7c0b8c0010f75 0x5de517807682eb)) (q (w 0x1e4a0bcc00b198d 0xe6c283417582ea 0x61425b418f8726 0x12344244195831a) (w 0x337c419419d9096 0x72e38784e28373 0x26a20f1c67f0365 0xbac76a41e59232))) (q (q (w 0x7a61758b9c83cf 0xc20f5c07b0f15 0x3cd401b41fd81fe 0x57419f87c08403) (w 0x1dc406782810e12 0x1a8428189710b12 0x133c6e287c7097e 0x187c0e2873f0baa)) (q (w 0x1f3c0ba87930b4a 0x3b6c0dd417182e2 0xefc69a417585de 0x10e45748bc90846) (w 0x2dc5f7421588aa 0xf841f88452842f 0x114a115c43914c6 0xfec5f7413d827a)))) (q (q (q (w 0x16d4207859b045f 0xcac01684228477 0x441b402d949a 0x94633982e4847f) (w 0x1ec40d080cf0ea5 0x94430e88cf1712 0x84403d8001106e 0x276c321809c84a3)) (q (w 0xa6c14b865f02ca 0x33c33b8031077a 0x21bc3fd87cd0f62 0x1ec00088371152) (w 0x84412888871b56 0x2ec0508225103a 0xa7c12b409d8f1a 0x441b87b10cee))) (q (q (w 0x231c3c6807b044a 0x88a04ec81d013a 0xa0c0b388b916fe 0x20dc40e865d126e) (w 0x1ec3c642518002 0x441b867704af 0x94412b813084c3 0x98414f88cd0602)) (q (w 0x89441b881d019e 0x5540a88c1b171e 0x404e825504d2 0x155445c409d8f62) (w 0x197449b828302ce 0x441b80cf0b72 0x16e414f896282a3 0x15343f94251819e))))) (q (q (q (q (w 0x20da139c2ef1dca 0x2363d88001011a 0x33c143c2110ea5 0x233c58f81a10f1a) (w 0x441b808d0c3a 0x207446387b1013a 0x1a02046c81d04ae 0x1ec40008837019e)) (q (w 0x2342a888870f1a 0x95c13981a884af 0x152046c09d011a 0x153452f88c106e6) (w 0x363c0fb89db0412 0x127c4a7816502be 0x196c32f8231044e 0x1f34130807b019e))) (q (q (w 0xa7c3c68fcb0206 0x22a443787fb0f62 0x225c4278001106e 0x23440e8111119a) (w 0x95e0678346813b 0x1e3410880cf007d 0x221c01fc001106e 0x22e40b3884f0aae)) (q (w 0x20dc40e808d0aaa 0x9863d887cd0002 0x23043c682111c5d 0x207404e88c704c2) (w 0x27644b808d109e 0x24546c781511181 0x21bc01f82110f2e 0x1e3400088371152)))) (q (q (q (w 0x1d1c32f894f01ea 0xfe1d68d8b0f9a 0x197c4a787690509 0x107c27841518e8e) (w 0xe54467811108de 0x24f401f88c70f6e 0x362c3e687470cb6 0x21c445583ad0f62)) (q (w 0x274046884f103a 0x1e5c2a888c6807f 0x253c2ab88c10356 0x33c03d81310cbe) (w 0x213c0008837103a 0x1e3401f8887011a 0x33c018403f8f62 0x15ac055819e811b))) (q (q (w 0x27628186f101fa 0x2d7a07ec559007d 0x9860df80110002 0x221a139c8d70f61) (w 0x25c438482898abe 0x324146c03f0a06 0x23b45d7428f8f1a 0x231c30f88cd0526)) (q (w 0xa3c0d482ef0aa6 0x3f607e803f0002 0xfa147c1c11569 0x58c52f42918aa6) (w 0x40c8429386e2 0xbd423e4191836a 0x231c6508645119e 0x161410e821b0432))))))) (q (q (q (q (q (q (w 0x230401f8871040e 0x53444b42a98792 0x104c1ee8d35110e 0x2bc413885c50a8e) (w 0x2cb40b78191144a 0xf24460803f19da 0x116c6a18314829b 0x225c1b2832d16ce)) (q (w 0x1f42e6820f0e82 0x213c223865f1262 0x53414482ad8f9a 0x1e34067828d0352) (w 0x121424387cd0f62 0xf244608275007e 0x10e4466414d8552 0x4fc4b882728553))) (q (q (w 0x1a943e688cf112e 0x21c445584891296 0x4fe14888c7029a 0x33c146861f0551) (w 0xa4446387b10f1a 0x33c146413f827e 0xa220a6c7b10f1a 0x235c32d8999155a)) (q (w 0x117c6034273807e 0x1ec43e688c104e6 0x225c2378c0684e7 0xab20d4c1a904e6) (w 0x1214067891f01fa 0xd741e488c104ea 0x1ec43c683db110e 0x15640a6813f0352)))) (q (q (q (w 0x1f4392403f807e 0xfc11f40fd8e12 0x4fe00085a8807f 0x157c15d8e870f3a) (w 0x18442cd82d9044a 0x16bc25f85a30c76 0x252c3d6872b085a 0x15443d7861f086e)) (q (w 0x1ecc3d087a90f46 0x1dba0a6c7ab0872 0x15c42af82bb0422 0x3e743d784d10a3e) (w 0x1ed430d81c50e46 0x1eac3d687a3029a 0x282a0a6c4390f66 0x2afc4a583490a3a))) (q (q (w 0x1c8c47887b502da 0x71428785a50b4e 0x1e9c30f84d10b5e 0x291c1c88437085a) (w 0x1ecc21a87a90f42 0x15443d7803f0872 0x1eac0a6803f091a 0x1e8c2ad87ad0f46)) (q (w 0x8442a2414d9f42 0x14cc3b7816702db 0x10dc00085590f36 0x1ecc268861f029a) (w 0x16ba0d4c7ab0872 0xfc33187b50b4a 0x6a43d987a10f52 0x1eac21a8437085a))))) (q (q (q (q (w 0x6a62aa8f870872 0x1dbc11fc2110c65 0xa8c1b687a484e7 0x8441e8807f12da) (w 0xe8c3f9876f0e8a 0x2cb417783750a3a 0x9cc3da894b0b52 0x1eb43d087a90002)) (q (w 0x1ecc3d7861f0f32 0x10e421b855d0a9e 0x5343d487a1148e 0xfdc4ad42738352) (w 0xa364708f9a8513 0x168c2d28289007d 0x1e7421c87b3051a 0x10dc3d487a10d4a))) (q (q (w 0x1eb413984bf0c76 0xb8c3c942898352 0x9cc3ce8289051b 0x132c1fb8c148513) (w 0x23ea148c4370872 0xb6401f86130746 0x1e640d581190116 0x3bc000855d0f36)) (q (w 0x291c14487b50522 0x6a4139879d0f5a 0x10dc3d487a10d4a 0x22c30f8f9a8117) (w 0x16ea045c4390f66 0x153c3d783d10422 0x5342ae879900fe 0x9cc3ce81a90f5a)))) (q (q (q (w 0x22e3b7808b0f4a 0x1dbc3c9807d1e01 0x9ce2d288e08233 0x1eb42bb83d10edd) (w 0x1ecc26881a9029a 0xa2604587ab0872 0x16642cd85a9045d 0x16ba117c0010c22)) (q (w 0x1ecc216822f0b46 0x22c39587ab0872 0x1ea43d0894b0352 0x1ebc14487b5086e) (w 0x1ed44a58a24845f 0x10b42d785a30b4a 0x1ebc3d487a1086e 0x8bc01f84390f66))) (q (q (w 0x1422144c08b0f56 0x1b043188523034e 0x169c5028abf065e 0x143c51a8263032a) (w 0x1e7411c869b0b5e 0x8bc01f848d0512 0x1e543d7861f09a2 0xe4421687a70f3e)) (q (w 0x1eb43d487a1148e 0x22c3d5814d0352 0x2ff20d3c4390f66 0x8b4152422f9296) (w 0xb840ca858d0466 0x8e43a78a350e66 0x186c22285a5038a 0xfc246822f0f6a)))))) (q (q (q (q (q (w 0x1e843d487a70f2a 0x1e4a117c7b30f56 0xa342ff426388ce 0xa363d9861b0513) (w 0x1e6c13182990fc5 0x174c1708001051a 0xe443cf87950896 0x10b43d487a1148e)) (q (w 0x186c0e2874f0e7e 0x1eac0d487ad0f3a 0x98e21c87b30116 0x46664c81190f49) (w 0x1cac3da82630b46 0x22c0d3879d045e 0x291c0d487ad029a 0x10e421b87a90f42))) (q (q (w 0x10244f24263885a 0x1e6c644816700ca 0x1e6416c81ab0002 0x252c29d85530c26) (w 0x10b43ce822f04c6 0x1eb41d68a47086e 0x1eac0d4872b029a 0x1e840d384390116)) (q (w 0x252c63540658f52 0x1e840d38a47086e 0x19ca032c0650f52 0x81c10e879900fe) (w 0x27d2117c0010f36 0x8bc180858705b2 0xa542e984cf0ede 0x714225873f0e9e)))) (q (q (q (w 0x22c3d5814d085a 0x1e8421a81a714c6 0x1943da861b0f52 0xfa0d3c4390f66) (w 0x69c2d185a50232 0x22c39580650f6a 0x1ecc0a681a90f5a 0x29467e40658872)) (q (w 0xfc64c859907e2 0x1e843d485a30b4a 0x22e39587b300ca 0x8240d681fd0c7d) (w 0x1e5403f86730a72 0x43cd87a70f3e 0x240c3cc8f9d0ede 0x1eb43da861b097e))) (q (q (w 0x1ecc14c829d0f56 0x4662a980010f36 0x33f43d283ef0279 0x117c23285510912) (w 0x1fcc16c85ff0f26 0x59c13e8225098a 0x1d3c08c85530f32 0x1e6c25f81c50d42)) (q (w 0x1943d087a90002 0x22c3d587b30c36 0xa22045c54d0f6a 0x3c243b7411988be) (w 0x46451187a30f26 0x12fc0e289030e9e 0x1ecc3da861b00ca 0x4f2045c08b0f3a))))) (q (q (q (q (w 0x288c2448cfd07e2 0x29466d8c988233 0x168c2d2803f0232 0x1943d087a90116) (w 0xe82045c7b30f6a 0x1e843d48ae907c2 0x5da0a6c08b00ca 0xd9406c8cdb1202)) (q (w 0x1f436c83b90002 0xcb46e487a30e42 0x19453a80c911a6 0xc245d2876f00ee) (w 0x22c03287a9029a 0x292045c54f0aa2 0x22c2a7811908de 0x29603287a10f52))) (q (q (w 0x154c3cc836d0385 0x1e8c19687a50192 0x2f642a687ad16de 0x33f423780a51296) (w 0x22c3d087a900ca 0x97c2d387e28233 0x16443d9818f03aa 0x179466284b50a0e)) (q (w 0x24c44788a050e66 0x2acc37786ed0b46 0x10941f2817b0a32 0x1eb4246836d0232) (w 0xcb41ad87a30a9a 0x1e7c3ca8b6f17b2 0x252c22f87ab007e 0x19467e846f0f4a)))) (q (q (q (w 0x29404587a10f52 0x207c07b87928233 0x1f43d2854d0f5a 0x11d451187a30ede) (w 0x536032808b0232 0x1f40a683ef0959 0xf2419087a10f52 0x12243b78a230f46)) (q (w 0x194045811908ea 0x19cc3d5408b8a9e 0x49c08a899e8233 0x5366a287a4822b) (w 0x29d461885d70bd9 0x5ee18480771c66 0x1e920c7c48d0645 0x13440b640918122))) (q (q (w 0x1eac3d1879902ce 0x1e6c2aa85570ab2 0x22c3d7861f0002 0x3bc06d87a482db) (w 0x1ed43c988211822 0x1ecc30f86450eae 0x1ebc108807b0f5a 0x156c08c41a78116)) (q (w 0x8440d383d10f46 0x43cd861f00f6 0x1ecc0b6808b0f5e 0x339465b84c48233) (w 0x11bc1f98af10a8e 0x3bac3d28d8701b6 0xf442bb87b50f26 0x157c3d587a309a2))))))))) (q (q (q (q (q (q (q (q (w 0x19408c82bb0aba 0x1eb4000808b0f5e 0x4663b787b302da 0x2eb45788bb104dd) (w 0x45968a25024e 0x1e8c1968c8282db 0x1e9407b8bd916de 0x33dc1cc82d4834f)) (q (w 0x301451680d91d8a 0x403b8cdd022e 0x1dba0d4c46f05de 0x11bc23a81a9034e) (w 0x1ea43c9816d1296 0x22c3d780650f42 0x39bc7bf41a78232 0x1e9467180f7014e))) (q (q (w 0x1ed430e811900ca 0x1dbc3c9808b0f5e 0xce43d140a7834e 0x36422687090066) (w 0x317421180c90172 0x240c05386a506b6 0x1e843d48473097e 0x187403281190002)) (q (w 0x22c3d781a70f6a 0x3602053c76f090a 0x29d46728d2b05f6 0x1e843d486a507ee) (w 0x29c08c800100ca 0x1e6410587aa8233 0x46403b855f0ab6 0x43cd876f014e)))) (q (q (q (w 0x1ebc0d387b50c3a 0x6c403b40a78116 0x6c62af82ba8233 0x155c3d686450422) (w 0x240c36b80fd0f46 0x1ed430e84bf0a06 0xf240d3808b0f5e 0x194053876f0912)) (q (w 0x108c4698090814f 0x268c32d832d1332 0x1ed43b780f50ebe 0x1ea408c81270f26) (w 0x29c3ce80650f42 0x362048c3c90f46 0x2e422d80fd9a86 0xd94214842316de))) (q (q (w 0x3d44d18815065a 0x1943c9876f1a2a 0x2441e4808b0f46 0x466053879d0002) (w 0xe940de872707c5 0x24604580910232 0x11bc3da861d0ec1 0x3241f283c10f4a)) (q (w 0xcb44cc84290846 0x3d43a389a30cb6 0x1e4c3b783d100fa 0x1e8c048848908be) (w 0x1e7404587af00ca 0xb8c2fd4091814e 0x11bc5ec41198c3a 0x8cc08c87b51296))))) (q (q (q (q (w 0x1e6c04587af007e 0x3d424480910002 0x1ea43d0879300ca 0x1caa0d3c0a70f3a) (w 0x16d40a5861715f2 0x45667b8001022a 0x3d427d814d0ad5 0x69c08a87b50c3a)) (q (w 0x1943d087a90f26 0x29c3ce808b0f5e 0xfc11981188297 0x1ebc1af80590f6a) (w 0x3d408780010f36 0x22c048814b0f26 0x29c3ce87a90f42 0xa5449b8df680b3))) (q (q (w 0x2234124803f0cba 0x2c3406483ef07e2 0x43c02c8bf91eae 0x1e843d480910296) (w 0x1e74000879b00ca 0x20840d84059814e 0x1ecc30f84bf1206 0x1e4c07a876f00b2)) (q (w 0x22c3d780a70f3a 0x19473787a280cb 0x187c3c9876f01ea 0x29c3ce80590f66) (w 0x283a02cc08b0f5e 0xb64502860f0a3a 0xdb468086190dde 0x30c401f40658356)))) (q (q (q (w 0x1de403e88288123 0x1e3c03e88888233 0x225414387828297 0x102c7bc8d50829b) (w 0x53c1778001165a 0x1d244e88426834f 0x68449b8974837b 0x59c098868d0cba)) (q (w 0x30041368ce083fb 0xb34477420b8fe6 0x15342be803b0fe6 0xa12117c2ef0442) (w 0x1de441988230356 0x3c72124c2bb0f76 0x3a8c2b583bb01ea 0x1d94128425f8776))) (q (q (w 0x102a131c0f5053e 0x39e401f897f178e 0x172c45188691e96 0xb0416c873102ce) (w 0x7cc095865b127a 0x68c0af863f01f6 0x22846c781650272 0xae46cb81ab10ce)) (q (w 0x442143c0010576 0x18742f98efd0b1a 0x24f439882c1050e 0x3ec247812b0cb6) (w 0x4e4318863f0dfe 0x5940af81f30346 0x219c4508d8f02ce 0xaec15c8d970356)))))) (q (q (q (q (q (w 0x37445f40fb8002 0x20cc08182508257 0x15fc6fb41a38002 0x44198fd7019e) (w 0x20cc11981a2850f 0xa7c14341a38002 0x98a143c0011066 0x1894067865d126e)) (q (w 0x228400088330f92 0x4ac4f687ad10ce 0x1eb2095c1ed1096 0x3ba411280ef04a2) (w 0x20cc2f78b1f1712 0x37446142638002 0x4ac13188c50c36 0x252a095c1a1117e))) (q (q (w 0x10e45d781270352 0x6a600082ef11da 0x19dc14a829701f5 0x3f5c0678151077a) (w 0x1eb43e48789064e 0x2284000883303da 0x23140d4884b10ce 0x4ac2b186410c3a)) (q (w 0x3ee0d088691146 0x1a7a095c4391789 0x18743c5415185da 0x8a44ee42638f22) (w 0x9fc0af8165046a 0x187441a42898502 0x6a2146c0011076 0xbbc4bd84391c2e)))) (q (q (q (w 0x21e430e886c8523 0xfdc06688948547 0xb445d7811307ca 0xacc07540cd8f5e) (w 0x430e80cc81d7 0x3360d081ed01d6 0x304078837d0165 0xa5c13b89dd0142)) (q (w 0x6f40b2815f019e 0x1ec09883bd0cba 0x232c3da8211019e 0x406688b110ee) (w 0x22c2050c263051a 0x282066c8a50c3a 0x33c05340a18872 0x180c2328894837b))) (q (q (w 0x89401f85011862 0x22dc1418ee1096e 0xaa6000861d08f2 0x232c45e82110d5d) (w 0x168c39582a9055b 0x17b42f48bc5099e 0x58414680fb0872 0x28d449b865b12de)) (q (w 0x98c03d81310cba 0xab603d82ac8553 0xbac34f81bd0551 0x28416c82ed05f6) (w 0x3ec148828d02c2 0x3bac31e40a18342 0x7f446483c50ab6 0x1ec10182ef04a2))))) (q (q (q (q (w 0x20d430f883883fb 0x6f40fe42518002 0x151c5e8865904a2 0x44c2418b2d034e) (w 0x89412a859701de 0x2e246058ab5014e 0x1042d482ef163e 0x405082030282)) (q (w 0x28607d81a103da 0x10141e98e950d7d 0xba408e812100da 0x1ac406080f10166) (w 0xa5c0a3864913ba 0x6940d581390cee 0x5940af865d0c3a 0x190c32d8655077a))) (q (q (w 0x1ec06781310cbe 0x10b440b8a4c80db 0x9dc144803f022a 0x1974327893700da) (w 0x33c03d8131077a 0x1ef43bd8c4f1e96 0x3bf4021861d0f3a 0x211441f8847107a)) (q (w 0x4e400080a11b2e 0x1b607d81ad0356 0x59c050c54f1091 0x4c432e89370502) (w 0x1dec4f6807b053e 0x6ac0f680dd0f3a 0x22f2053c06d01f6 0x3742a78e2d0c36)))) (q (q (q (w 0xa041128167163e 0x1b40d080010cee 0x4c432e8937014e 0x89469f412180f6) (w 0x153c3958e2d0506 0x24dc0d0800103d2 0x29c03d81310cba 0x123473941a780da)) (q (w 0x153c0008e2d1176 0x28d42b181a7007e 0xa7c03d81310cba 0xa5c318870f00da) (w 0x48414d80fb034a 0x17bc33441a78272 0x1b414f8563034e 0x3ec0d282970c92))) (q (q (w 0x374090829b0272 0x3c4433b412180da 0x69e30d829f1162 0x4840d380dd1159) (w 0x29c03d806d0342 0x69e06e806c8243 0x7a63da861b0f65 0x7f662d822f19d9)) (q (w 0x2e241128427052a 0x4840d381e9163e 0x1b40d081ed00f6 0x30c13f4121814e) (w 0x3bc096865d126e 0x2c7c5c485e3044a 0x30c06e805c8187 0x1b40d080a70242))))))) (q (q (q (q (q (q (w 0x291c03b8488814f 0x298c2c3853b0496 0x66c3f480c396e6 0x7f417f8cb3056e) (w 0xbbc5c4855119b6 0x37441c861b1076 0x4860008827105e 0x29a0d3c0011046)) (q (w 0x6ac03681a7037a 0x1e740f681a101f6 0x1b40d380a7019e 0x7b40d080fb0356) (w 0x154466d80c280db 0x32cc3f482b70336 0xbbc06e800105fe 0x33642548ec8814f))) (q (q (w 0x20e2061c221043e 0x33c07dc83b0c36 0x3740f4805d0ea6 0x81c03680c30002) (w 0x66e06780588187 0x7dc342893704fe 0x6f43ce41ab80f6 0x98c3a98285019e)) (q (w 0x81c036828d005e 0x3c0c12941fd8186 0x50210fc00106c2 0x87c0218041050a) (w 0x30c103806d03da 0x1d4c0a0421f83fa 0x8be1038251037a 0x10e4125c8e50225)))) (q (q (q (w 0x1204136822f06c2 0x30c0368001043e 0x18dc03340c383fa 0x3abc12a41fd81d2) (w 0x9a4000825305e6 0x87c6c08a9e843f 0x4129825511ca 0x6a408a421f84d2)) (q (w 0x337418984830732 0x6a615a85b50816 0x1ec10886770f5d 0x9440a081ab8356) (w 0x25ec14a806d0352 0x20ac07780da845f 0x23dc608875f1046 0x36e00087bb0ef2))) (q (q (w 0x5dc06c8b8b1859 0xb340e480630012 0x153c4bd80a7049e 0x87c2c48111138e) (w 0x3d416240638002 0x196c49e80631046 0x209c3dd882901b6 0x154464480a50cee)) (q (w 0x87c2c4822f0222 0x4180829504d2 0x30c112806d03da 0x1ec33b80fa80c7) (w 0x296000805d03d2 0x37414681ab04c5 0xc0414a80a5814a 0x18c061822500da))))) (q (q (q (q (w 0x22f430e88b680c7 0x2dc05f8a9e814f 0x13042f240c397de 0x10e454f84290b2e) (w 0x44417682168223 0x421c8bc50d3e 0x542088c20304d6 0x408882531bea)) (q (w 0x98a088c20304d6 0x6f446f815180f6 0x29c0b380c3051a 0x4101828d0222) (w 0x30e031822500da 0x1dc43bd80f51321 0x4346807b150a 0xca4207411183da))) (q (q (w 0x24fc41041ab9c3a 0x10c09a8141057e 0x89403682fb0356 0x2fc135825305b2) (w 0x403182ef17de 0x94c05f89b50126 0x30c17782f717de 0x30e031826b0002)) (q (w 0x15440bc413581ba 0x2fbc12980b70a9e 0x407682ed02f3 0x4d4061806304d6) (w 0x53c13582f881db 0x1ec716868c8357 0x48402e80cf053e 0x7b400080a503d2)))) (q (q (q (w 0x3ee00080fa8243 0x1b40d582c70241 0x3b42a78063044a 0x1162076c1350186) (w 0xbbc0bc412188de 0x9ac07680c30002 0x1ec034406380c6 0x7a407d805d02ce)) (q (w 0x22ea02ec06d01ba 0x3742a788bd0c36 0x1ec279405d80ba 0x30e067879c80d3) (w 0x3842076c5a1007d 0x3224067868d0a9e 0x15443d180011052 0x34e430840fb80da))) (q (q (w 0x5e6099812c826b 0x1fca0d5c2ef0fe5 0x16246ee41e99dca 0x7ec3898508842f) (w 0xc0210fc167091a 0x184a117c001056e 0x29f403b42539026 0x94a001c5bd0006)) (q (w 0x17407d83ad0afa 0x3ec1d6800284a7 0x178c129822f00ba 0x178c117400380ba) (w 0x4d402e425380ba 0x3ab40d187ac826b 0x178c2b1810300ca 0x284a032c0fb00ba)))))) (q (q (q (q (q (w 0x226444887a5053e 0x4032882b1126 0x19628e805d0bc6 0x208c4248f05043d) (w 0x153c03287f31096 0x4d422f846f0c0a 0x18c03681ed0002 0x14f428e80fb075a)) (q (w 0xc01f825300ba 0x3ab414387ac80cb 0x40e02e85e30ac6 0x283c415808d0f49) (w 0x1a2450889710206 0x464481f70d06 0xfc07d83ad00da 0x19410380030a3a))) (q (q (w 0x11bc4ab8a528207 0xdb403f8c42826b 0x40c42588430ef6 0x81c2c287f3026a) (w 0x147429e853b00ca 0x18c03681ed094e 0x19a032c0fb00ba 0x7dc03fc68912e2)) (q (w 0x3a2c18082071912 0x2d34307846f0b8a 0xeb42f1806d0c26 0x18c02e81e901f6) (w 0xe001806503da 0x1b9465380690035 0xbbc17b82f500cb 0x174036800305b2)))) (q (q (q (w 0x22c04680da8007 0x178c0fd868912e2 0x4d604680588207 0x284330854f1375) (w 0x22e0b3808b019e 0x69c3bc80690f75 0x71c04481030116 0x7b400082d905de)) (q (w 0x53c02e80fb00da 0x10b42ec408b8006 0x14244188489095e 0x14742d1854f0af6) (w 0xc0414a86130c22 0x42f188390442 0x11bc556882a8143 0x284447180a108be))) (q (q (w 0x1eec32d865d1332 0x178c000810301b6 0x1b400088330112 0x22c001805d01f6) (w 0x36e23789568143 0x276c02ac37100a9 0x9fc113823114be 0x21243e389bb0412)) (q (w 0x388c45a889d10c6 0x4dc0c080010682 0xa54081816502ce 0x7dc32e89370cb6) (w 0x1fcc09a865f129e 0x7b4031814f0602 0xc04580a10442 0x1b407d808900ba))))) (q (q (q (q (w 0xdac38f40038a9e 0x12443168d050a1a 0x4cc118816702ca 0x33c33b81fb0cda) (w 0x28444a781470c7e 0x1fdc452886b0f5e 0xb6c108865b0cbe 0x1a4142874703ae)) (q (w 0x10c020814101ea 0xad43f982510c82 0x1b40f6814f0302 0xa542f7800300c6) (w 0x8cc0fe405d8602 0x1b40748687189e 0x5d4520408b8006 0x20d2050c9850376))) (q (q (w 0x3a404586870ad2 0x8bc0d4803f0142 0x184c745846f0906 0x18c03680010a3a) (w 0x174180897b0006 0x92407789848117 0x20d43bc82110d0e 0x18c03681ed0002)) (q (w 0x178405040fb8006 0x78449589c71b0e 0x40e0008b1f0fe6 0x3c1c1b6827b0299) (w 0x156c0fe850b03f6 0x313c42e8a11129e 0x19c343865b0cbe 0x4d6001806d01d2)))) (q (q (q (w 0x158459f835702f9 0x12642448e6d15e2 0x6a418e85e10bbe 0x13ac3098271045e) (w 0xc044bd846f14fa 0x22fc3cb8788829b 0x7ec0b3813482eb 0x19c32f894f02ea)) (q (w 0x534036808b01f6 0x17403183010206 0x2c7a02ec1ed0006 0x33c09840679732) (w 0x22e00087bb0f26 0x30e00080c31045 0x7dc34489710e8d 0x4c4061806d040e))) (q (q (w 0x7dc34489710116 0x174033806d040e 0x269a02ec1ed00c6 0x12cc1118067832e) (w 0x22e001820303da 0xac43a3861d1099 0x187445f40fb805e 0xb4407d4135918a)) (q (w 0x1a244b8808b03ba 0x18c036820703ee 0x3ea045c00300ba 0x1a3434481bd12e2) (w 0xc146806d03f6 0x17d42fb8dc681f7 0xfc1148db282eb 0x122c26685df0b36)))))))) (q (q (q (q (w 0xb4c07781750a12 0xcb41b88a5f109a 0x232c0028735041e 0xf2c32a886b0f5e) (w 0x1b6438c865b0422 0x25409887490ab6 0x59c0b2827b014e 0x4ec07d815d02be)) (q (w 0x2940e68263005e 0x22c18082950966 0x80c14680cd026a 0xc031806d00ba) (w 0xbac0958ed880bb 0x256101808b85da 0x2134119823115a9 0x29c0b28137012a))) (q (q (w 0xdc4435828d02ce 0xafc045884c814b 0x1b42858509014a 0x29c09a820305b2) (w 0x24f41e5828d02ce 0x29a045c0031422 0xc1468167012a 0x19b40288bfe812b)) (q (w 0xafc31f8a5f0466 0x25442682dd0586 0x21ac465808b0a4e 0x33402e82d900da) (w 0x5940af8137026a 0xa340b380a70ab6 0x22e508893d0006 0x1a244b8808d0519)))) (w 0x187410887b503ee 0x156c1e5806d0116 0x98c1468167014e 0x8b8006))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,132506855677999),(2,131950053294161),(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,98967590600720),(16,810742502201614351),(22,616567590331083663853393346754),(23,138554572283932),(24,157235464757270),(25,14496686215),(27,14497235079),(28,576519582752784426),(29,1139513522142937256),(30,9150688562879261024410),(31,1982578),(32,136355549028380),(33,1117024661466521658),(34,8634062628074497925258),(35,119858981978135),(42,1032474334444456569721342492683),(43,986407079811612875),(44,24),(45,4722911482202137485337),(46,1053945675555135502),(47,12765628834200420999227),(49,128654873993263),(50,56221692214658290973794346),(51,136901547139241),(52,2213875027064503115793),(53,133605830910099),(54,128651517878315),(55,73450766964291902237212876),(56,8590147598),(57,9298212975317508284491),(59,133605495619790),(60,12322888955985366491143),(63,166590642864142),(69,126039814907751475536257038),(72,124259512238194),(73,1026919683100868776),(75,1000293334364073784938147889181),(76,2454419176951112886146214660423705),(78,70374851690515),(79,9187523509178924023992),(80,1139530566989209778),(81,8966176086696251818178),(83,1135039062928793702),(87,2028471242300489109506482273075206),(89,127242468005662085500534803),(97,12482723863),(98,6775072585666940281608049890033711),(99,10183021592041931055122),(102,138554572284005),(107,8855491097755055153206),(109,16980336835),(110,2040049),(111,1117024657640644623),(112,1117024657640923215),(113,1139547609419358381),(114,69293554643706700057063938193233428509),(115,12482994203),(116,14631256091),(117,1121528261228535982),(118,124258908258418),(125,9298212926384073129998),(126,837769596652150930),(127,14351864157160289263626),(129,76473192013631338069770414),(134,414381199000289302),(135,1026937277300465858),(136,56217264446574924480692246),(137,118761350152371),(138,76473745663674070930571450),(139,1139547611231617193),(140,113261911916559),(143,4612203964823819755545),(144,139102919475354),(147,1139547611231650008),(148,972892980448026775),(149,16711999657),(150,19193348118),(151,19193348110),(152,19193315342),(153,86746921329209985479163926),(154,1135039063197229162),(158,1035946675645587662),(159,9335169528161147633851),(160,136355549028368),(161,873796743799586950),(162,124804368777350),(163,14905419600110310195234),(164,4243016879570331869206),(165,136353267253263),(166,5132043911672970567929693998530728),(168,1135039056150126607),(173,107214464712872),(176,138555176263708),(182,9335174029560409424059),(183,76473745659147929032982703),(184,1116961434783064092),(185,139104597401805),(187,1094496219311980698),(188,6493771860342193995798),(189,5050921699690005991450281963536570),(191,133603750527158),(193,252231818252861465),(195,7302553858654636807934968194465862),(199,896306371617738378730550288463),(200,1139543759182487725),(202,1612345298024603689),(204,76473745663674068514472104),(205,450583),(206,8634112156672665083962),(207,1558295504352788506),(212,5132066197314535769347327035646132),(213,9335106446426121814188),(216,1695790),(217,10994736881380184383498),(220,8634112154473641828406),(221,1139530565042978962),(225,355825057190502422),(226,3383424),(228,1053937981860438154),(229,15053083657681976754216),(237,199027308986435),(241,14905446625006609326090),(242,601709890642776143012215996550),(243,133603213615258),(244,626470808782873693371478982830),(245,131948911910927),(247,100065692762255),(256,9298276039463032995975),(257,138555110064257),(261,5132063721132225743661129643966636),(263,1504246261309063182),(265,1504246261309030414),(266,1121524964841447634),(267,9335169523759611019379),(277,616567590700027562422779363522),(284,3440768),(285,76473745663672969606938806),(286,282270278373146871828672757766),(287,4612194984014454841361),(288,12175837419852752576522),(289,12214042647),(291,133606837543093),(293,1089989869294747827),(294,1053963273782313099),(296,136355549028406),(298,1089971177462849682),(299,2029358046731238055953),(303,102263171702806),(304,1089973925906169995),(305,138554572283920),(306,594280738806801738289658585130),(307,16173621263),(311,73148867591322213893497014),(313,4612231017211802509372),(322,2176931999321182937105),(325,9150666023438097121409),(326,138554572283958),(327,1103511113872875695),(329,1193230081073512208100200076980238649412345862),(337,138554572824705),(338,247605237042488134778759692312),(339,297135834677144667480610062360),(341,931005871798913197877985361976),(342,623994323835069286799552725009),(349,1425454),(376,1504245711217672239),(385,10552618574135507410991),(391,7158178969948368552070),(397,1035941176275222675),(398,1139547609620979900),(409,1468216364308684806),(416,1035927973007777808),(418,1035941177416278150),(425,9298239990318202699802),(432,76473745663680669208248497),(442,139101979762861),(443,139104932765880),(447,76473229078273864857125019),(448,990912328303599755),(450,1058466323049865370),(455,1053962173263995018),(472,102266326073402),(475,1504246261309063238),(476,1504245711217672206),(477,8590114830),(478,216198623187353614),(482,1117024664419311718),(485,1135039061318180942),(486,12766074709255832354894),(501,1522266157712302098),(505,120960977428627),(511,1089990970819895442),(515,921139219441970303187357696050),(517,1139547611231649980),(518,1139547611030438069),(519,1139547611231699154),(522,8523422703179470684310),(525,138546787246095),(531,252231819058135054),(537,8634062628076712550547),(541,9187559540726467076264),(545,1139547609419415733),(546,563016481593032760),(547,157234122432534),(548,576491542320398358),(549,576527280542253112),(553,1035946675645563080),(568,9335079443522806939842),(571,1049465171511754958),(572,8855473083357954695207),(575,563013732679901276),(576,9335151511563211866289),(585,194621209395299),(587,16242229475),(591,252231818252861462),(593,1116958685869514831),(601,1135039059909247105),(606,15705383139),(607,3539072),(610,1116995524140351661),(620,13208413748962376736809),(623,13282160193960348811304),(624,3408000),(626,1974318),(629,14698438842),(641,3506304),(647,3473536),(650,130305953980587),(658,601709891971126388096771883202),(668,4722830383870988599310),(675,1080994218401956012),(677,932356183070220359),(693,8590147606),(700,4722884455657577693222),(705,12617973809),(714,576524531696156754),(727,544999334170386520),(729,13872496542763753201720),(732,157233853972505),(738,1117027414004367540),(740,1135043461982617780),(742,32342123342444148407058446),(749,8486340043496535490607),(753,16980582641),(757,9187505490382905008322),(764,563016481593065532),(778,9150639022733335134321),(785,14351864145614343323654),(786,1288061932712206361),(787,14499438098204019736582),(788,14647012050793696149510),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(795,1292565532004139034),(797,3547451),(798,1117024662808698958),(799,14315123789751604543522),(800,1117024664687747178),(801,3481873),(802,563012083009585200),(803,14647165183078376472610),(812,1117024663614005338),(817,626472622208501129054197973186),(819,576487143736950822),(823,990912328437547147),(825,4722830383871055749134),(826,1035942827086372998),(827,252231819058159630),(838,211692274780913678),(843,4722852930459380867114),(846,927843786410024982),(847,9298239976027773534337),(848,3547447),(849,9298276032309361516649),(850,1026942225773822146),(851,70374851321870),(863,14942313105852063088706),(868,136905439977641),(873,27506088022592307956236302),(875,3514703),(879,3187027),(880,1080944184179867760),(882,98967590600732),(884,9187568538578396356792),(888,3514715),(890,1116972981198831736),(891,1058466323049701515),(893,414381198463688726),(896,157242645766166),(898,9187514492084198899906),(900,157235464552465),(904,1292596872448065618),(907,157233317068817),(916,3481969),(917,15705358563),(918,1892398),(920,3416435),(921,3449203),(926,1859759),(929,1080992019109970070),(931,157234122432526),(934,118761216123083),(941,15975398314778928013338),(943,157235464585233),(945,133605831188693),(958,1925166),(962,4722848400468722704410),(971,1360149213027319825),(991,34714767393885933500583382057903757640672481845282),(1001,9150638968851158327395),(1002,100065692762251),(1004,819735405792378934),(1013,15436898511),(1014,15827788350986566361114),(1015,1139547061408899277),(1024,8633918497494601515146),(1031,109412029908202684592807978),(1040,157233317101585),(1070,1080990361251618863),(1071,1053958323832209555),(1074,508950193568432145),(1094,157244794028054),(1129,133605361385670),(1130,576524531696025650),(1131,1288079524898250777),(1132,136905507012789),(1136,563013732679901244),(1138,1089987120515678387),(1143,1139540460647653546),(1144,3481959),(1147,1288129554288173110),(1149,133605428519114),(1150,986404329086156979),(1152,133605830647955),(1153,3547423),(1154,11142297321521979711530),(1163,113812808974352),(1167,14027399318),(1176,3481935),(1177,4722848418062922276878),(1179,3449143),(1180,15532703475857474396182),(1182,3416379),(1191,3481903),(1193,1396217593001721878),(1200,16980418780),(1205,3547439),(1208,3514655),(1213,16980418748),(1215,1139547611231617208),(1218,139100771729562),(1225,1139547611231699122),(1228,3416411),(1231,1139547611231748312),(1234,138554572283928),(1236,1058448728716075162),(1247,16711983288),(1251,136351858475181),(1258,102816753819802),(1261,16616688715103144019930474951534026758),(1262,2170465435547780508135207559380998),(1264,13651153631026661179442),(1265,1099011912761753775),(1266,32340979549720044529565710),(1272,13208332681418425950255),(1278,1117027414004408500),(1279,139102986346675),(1281,990912328639144083),(1282,3481963),(1286,11585073225236054728730),(1288,3416427),(1296,9298086821201158496334),(1298,139104597278907),(1302,13893181590),(1305,120410617364630),(1306,3449191),(1313,14094508182),(1315,125358889861314),(1316,115462613680263),(1317,8412706208291061588118),(1318,1121521666105114818),(1327,2028404386284037923462673126735878),(1332,1094477526070542490),(1333,102815948423322),(1335,9335174022963406774466),(1338,133605361385622),(1342,139104597270716),(1344,136905573990569),(1345,100059182391311),(1346,100067235512335),(1347,120410617782426),(1349,103915862581386),(1356,9335151511563212128460),(1359,16711827606),(1363,13356005721448725102666),(1365,12765709907790410670109),(1368,9335174029561080512725),(1370,134702725243050),(1385,8043600130098720235574),(1396,16711909584),(1400,15906570445),(1408,76473745663674071132086466),(1413,129207314825421),(1414,127008090243279),(1419,9298276039463033012434),(1421,120960977158219),(1423,139100771729578),(1427,14942272563556993163270),(1430,139104060407995),(1431,136905506906317),(1440,819754099772031030),(1451,1558314196654506013),(1452,9335169527061367455956),(1454,102816485294234),(1455,8929066404872709161106),(1462,114852675792886373922201692),(1463,1089990971088339142),(1466,133605831155925),(1476,139100771664026),(1479,1089975025887764626),(1482,9335115471767922434203),(1489,1666447868389384242),(1495,8929070911221921120426),(1497,1094478076094660755),(1503,1135041812513849533),(1506,136904701575337),(1508,16711786699),(1510,601707171482019217629267410998),(1512,130306826453197),(1518,102816686669997),(1523,133606300934298),(1527,851282596369686674),(1528,1094477525197996179),(1536,626472622208523650349258932396),(1538,1094493470600011923),(1541,103366643761299),(1548,1121523865061097589),(1549,1103514961828012178),(1552,1121521663957368967),(1554,873796744135131270),(1558,1035943376841785478),(1560,133605831172274),(1561,133605831172277),(1562,8966135553747634798738),(1564,8929066404873044705419),(1572,2089335797133173826439968242941962),(1575,1080966169043017775),(1580,29922832695026112912244742),(1581,132503702012077),(1584,136905573990589),(1599,13651113095330943262770),(1601,508950193299996689),(1602,1121521666105172172),(1603,139104597409979),(1604,13824811023),(1609,70374046162966),(1611,129207314784410),(1612,134156727894235),(1613,113262180548635),(1614,131953878499355),(1615,163425616307353245215308726278),(1618,68915929865480813361356946),(1619,837768498281513018),(1620,8117553796213009563823),(1626,9335151508261589835914),(1630,1035943374761410694),(1632,115460466196614),(1636,8634062630277010899082),(1638,73146948904731627220058258),(1646,1139547611231781052),(1648,9335151511563211866284),(1650,118761350152338),(1654,139100771778736),(1658,1139547610761617589),(1659,136905506881717),(1663,139104932790453),(1664,12765628834750780792858),(1665,599232500292505204447992463560),(1674,131955691233486),(1682,139100570378413),(1685,136903292166328),(1688,1026942225773961410),(1689,927841582420713487),(1690,8634067138824709456076),(1695,9298276039463032750258),(1699,100067303096374),(1700,100067303014454),(1701,6715403041492127555638),(1702,100067302817846),(1703,13208386729564038815782),(1710,136903225057464),(1722,13355924648408021327914),(1725,100065961238662),(1731,139104060399803),(1739,8633913996085943459883),(1743,1026919682631073959),(1747,1135041812513841332),(1754,103366442475691),(1755,9150404784419448447030),(1759,136901815558313),(1764,133605361385607),(1787,11437499272096421175318),(1791,133605361016971),(1794,98967590600728),(1795,1053941280395296874),(1797,1026919682631098536),(1799,927840490828922958),(1801,14630215707),(1804,3039519),(1806,1139547611231748280),(1808,126450682748951),(1809,1035858154019414039),(1811,1035926881885814886),(1816,1094500068474699926),(1817,133606300934345),(1837,1914089222441812010),(1846,8412706208291061620930),(1849,891425031574052344718489354278),(1854,14942159963120948363279),(1856,1089998668676251814),(1863,1010267275345448851108805279782),(1872,42041886280970014250817021570335572137),(1880,119857170497679),(1881,131956025983003),(1890,14631002247),(1895,43435205804046),(1897,7505115550093248009750285254524978),(1900,1080962878159519856),(1904,108203104088588605979025455),(1906,139104463233197),(1909,4169446095851568209937),(1912,139103456174248),(1914,1139544862251368629),(1920,4612167953620597448718),(1921,131953543487662),(1923,1080977165501472815),(1926,12482469904),(1930,981883686357368922),(1937,9298240005716868702286),(1963,127008090218646),(1980,1080994214576505000),(1984,1090000315997306989),(2004,1080992568866095151),(2006,1053939631262097546),(2020,1288168046523809839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574825 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c0fb82110605 0x4131808b0d06 0x29c2ad83cb00da 0x22e001828d02ce) (w 0x3ea046c61d1129 0x12f470e408b8116 0x3d43dd40959326 0x416182bf0466)) (q (w 0x15b410940a5807e 0x24c474081f7065a 0x2794355815d129e 0x264c01f8233057e) (w 0x3bc45a08e071c1e 0x156c0958ca71db2 0xc031806d0002 0xbd417b82ef05b2))) (q (q (w 0x279207dc05d0116 0x381c713823302ce 0x11e2095cca71682 0x7ec0fb83410422) (w 0xc036800102cb 0x14242b28ee082eb 0x212c411819d1092 0x284451a80a5109a)) (q (w 0x5d43418685127a 0x3ec3958993007e 0xc031806d0002 0x17404582ef05b2) (w 0x11bc27585ea814b 0xad41bb817500fe 0x15844c9803f0256 0x18c0f680010e56)))) (q (q (q (w 0xbdc17782d90006 0x129402e808b05ea 0x13a4032407f814a 0xb6403680a500fe) (w 0x22c17a82f705de 0x1a40a0406580ba 0x10c020800300da 0xb6404582ef00ca)) (q (w 0x37a02ec00300ba 0xc02032c05d0006 0x19e03282b500ce 0x1dec06782330221) (w 0x1ec1a0876f0ef2 0x54404a82ef007e 0x19c16c8c890ab6 0x18c0368001056a))) (q (q (w 0x19e032805d0006 0x544206807b0035 0x19c032805d0006 0x1dbc1a0818280cf) (w 0x4542807b01d2 0xa54081814d03da 0xbdc0a781ed0602 0x5440318c890ab6)) (q (w 0x18e001805d00ce 0x3de407184830c25 0x53c0a882f700c6 0x17400181ed00ce) (w 0x25c4312400380ca 0x3d416286ad00b2 0x18e07a863680bb 0x5fc2058a6f0229))))) (q (q (q (q (w 0x16f477a40658002 0x54c0ab869e80cf 0x1874429406982b2 0x10e4229406d909a) (w 0x22e188831900ff 0x1892046c08d1135 0x126c04ac58d1c32 0xa052c2330942)) (q (w 0x155c1e540df8aaa 0x8cc0d98053041e 0x1bfc3878e730926 0x96c32386310cfa) (w 0x28d449882830502 0x141068209126e 0x1a3432e865f0fee 0x59c098861d077a))) (q (q (w 0x54405380cf055a 0xc27e80cd04c6 0x28403b824a800b 0x3ac2ab816d08de) (w 0x7b400082ef0872 0x176a029c00301ba 0x19da071c001189e 0x114c69580eb852a)) (q (w 0x8cc00185571912 0x164002805301c6 0xfc06e80df0b96 0x3ac04f40fb8872) (w 0x340c5b7831f06b6 0xfc07182331912 0x10e455885570116 0x14c4bd806501f6)))) (q (q (q (w 0x16406f80050006 0x247a04fc5cb01ba 0x1444195845b01fa 0xfe457486130a6a) (w 0x2ac407d809f08de 0x155c00084390116 0xc029897b00ca 0x37402c80df000a)) (q (w 0x182463040658b96 0xdfc64b409f8906 0x4f468183e3092e 0x10e40458d5d022a) (w 0xddc4df809f15d2 0x155c03282f705f6 0x37c00280530006 0x162e580dd00b2))) (q (q (w 0x3141b28f810ae5 0x20a44328c83075e 0x68407a80030aae 0x208c3bc8211050a) (w 0x452032c0011062 0x22e2da8173149a 0x8dc06083e90165 0xb02059c0f50196)) (q (w 0x192060c2db045a 0x155441840658956 0x253c498808b00ca 0x208c3a3865f0e52) (w 0xa343dd8a8500a6 0x144178827106a 0x37400181ed0002 0x1dc71986a4800b)))))) (q (q (q (q (q (w 0x196175830080a7 0x22e3d9861f0f5d 0x84432e89391191 0x1ec12b80cf0262) (w 0x9441e281670282 0x153404580df000a 0x4ca001c003000a 0x2934750400581ea)) (q (w 0x23ec2e240c5937e 0x173419283a30cb2 0x151c13880cf00fa 0x22c07081410082) (w 0x184c31e864104a2 0x15642af855319c2 0xaec1808001138e 0xc27240cb8006))) (q (q (w 0xfc39e85a081bb 0x4341f280430466 0x9fc11280f708be 0x196446b865d126e) (w 0xa5402080cb08de 0xaec04580cf0602 0x28406e82510006 0x197449b827f044a)) (q (w 0x10432c80cf11ae 0x11bc06e82510116 0xc0414a80cb0906 0x7fc55a84808197) (w 0x87410d828b0ab2 0xc15d80cb0432 0x8cc246809481bf 0x19c02085a3007e)))) (q (q (q (w 0x15641e284810c82 0xa2c04582510aba 0x37c02182190436 0xc15d80cb043a) (w 0x108c48b878080cf 0xf941dc809b0872 0x9400f802b0236 0x141462c86fb033e)) (q (w 0x18c439d80e5091a 0x26642e580a50166 0x30432f89310c86 0x6bc09c8a0d05be) (w 0x3dc32d893d058a 0x24dc1418df7030a 0x110415c888d0cba 0x1e9c153401f8466))) (q (q (w 0xb7c09c8185003e 0xb140608df70506 0x197449e8937141a 0x11042e5888d0cb6) (w 0x7e11982b901ee 0x10e467f803b194d 0x81c6df85ef003e 0x178c1b0803f0432)) (q (w 0xc15d80670336 0x36fc67f86e4803f 0x10e400182bb00ce 0xaec0338219003e) (w 0x10e467f401f8006 0x36fc0008b410057 0xc15d80670432 0x7c0158e068117))))) (q (q (q (q (w 0xaec10c8dbf0116 0x6a200fc0670006 0x19c15985e312f6 0x1dec77583b08057) (w 0x4cc42587bd109a 0xfc2f1819b0e02 0xc04015816f01ce 0xaec00f80670002)) (q (w 0x35c6a6401f8006 0xc15d8001003e 0x189200fc0670bc6 0x210c3d280e90266) (w 0x441587c3008e 0xcc01a82048117 0x32a448f83f901b2 0x15040f084890656))) (q (q (w 0x29f418e86130bc2 0xfc04580db08de 0x410c802b02de 0xaec4bd8067003e) (w 0x292c22d402b8006 0x178408480d908de 0x4c00b8f150b7e 0xac610803b19c2)) (q (w 0x25ec00f8dbf0002 0xaec03385e3081a 0x1cc45d1402b8006 0xfc32d81210466) (w 0x3c5431285a30212 0x338400980170332 0x38145a086e5194e 0x10340158d250076)))) (q (q (q (w 0x178c6df800112f6 0xc15d8067003e 0xae11289e2803f 0x7c019c0030ef9) (w 0x14d45268442803f 0x160028624806b 0xfa033c2fd003d 0x18ec50682c10056)) (q (w 0x3c5407c8d010de6 0xb6422f860908de 0xcc703815b0dca 0xc15d855f1c1e) (w 0xae00f82f705ea 0x4c006808f0409 0xac4b08e0b1b3e 0x19c00182bb0abe))) (q (q (w 0x3600f82f505ee 0x116c39c80ef0eb5 0x3141f2839f0b1e 0xb64275821515d2) (w 0xad42f1803305de 0x3400f809f0aba 0x8cc2d180030576 0x340a009c5b5007e)) (q (w 0x10e4574813d1aba 0x157c2ae85b50026 0xc15d801f013e 0x4e00682b506ee) (w 0x3400984391501 0x3841b686d2801b 0x19040a0863d00fa 0x157c2a98e130cb2))))))) (q (q (q (q (q (q (w 0x41fd8bef1862 0x1cac006801f05de 0xaec1f280330aba 0x8942d040138006) (w 0x4b432d893d0582 0xb64020819b01ea 0xcc2ae872b003e 0xc15d800d0026)) (q (w 0x4e00182bb0aa6 0x1040cd80f502f1 0xfc033800d01ba 0x1c44097400d8026) (w 0x1c140dc811907ca 0x39b42d1803f1aba 0x2a044bf86e9178a 0xcc21c809f06ee))) (q (q (w 0x3d44178827056a 0xbdc5a080dd04a2 0x400687bb05ea 0xc396400d803e) (w 0x3bc388875e8027 0x116c420848d07ca 0xfc2d184771a06 0x17b418f8bc91cda)) (q (w 0x27c1bb823b1502 0xad43bd8439018a 0x211c42580010bc6 0xbd417b8ca7107e) (w 0x4c42480330e56 0xae00f82ef001a 0x3401585530085 0xc15d801f05de)))) (q (q (q (w 0xaec2a98202801b 0xfa00fc00d0006 0x166c01f402b9a7e 0x276c0d780548067) (w 0x89c1188ecf14be 0x58c0b5806d01ea 0x4ec112828105a2 0x196c32e8427126e)) (q (w 0x4d41e5870900fa 0xbec0e685590abe 0xc15d82950966 0x584146819b019a) (w 0x3740538263003e 0x30c40464041801a 0x8942d083e500be 0x3d409982c1007e))) (q (q (w 0xc0416c801f02c2 0x156409a873d0082 0x1c2432d8999127a 0xc15d855f0796) (w 0x374131828d0336 0x3ac416b4043801a 0x165c1fd82051862 0x17b423b81931b4e)) (q (w 0x19421c869f18c2 0x1cf4021806d17ba 0x3406e801f0abe 0xc15d80410602) (w 0x10600182bb0aba 0xa32021c439003d 0x15600680dd0292 0x7c46c843b19ed))))) (q (q (q (q (w 0x37400682190d3e 0xc15d80410436 0x1564462405f8026 0x18c439d8407091a) (w 0x24f43988a0d05be 0x47c32d813702c6 0x8cc22380f500aa 0x964066801f0b96)) (q (w 0xfc053802f0d3e 0x864009821b00be 0x269400182bb0082 0x3406e828d0336) (w 0x1b455a85e88027 0x1a7c259801f0026 0x86c021800d0432 0x37400182bb0082))) (q (q (w 0x1b4002803e8027 0x33c00f806519ee 0x232002c00d051a 0x2efc03e85cd17ce) (w 0x17b41e483cb1a2a 0x4d4574855f0bd2 0x1417c81c10596 0xbf40b089a5019e)) (q (w 0x12cc131828d003e 0xc15d801303be 0x14c3744005801a 0xaec242855f0bda) (w 0x1a4151801f0006 0x3400981df0966 0x18c2234005800a 0xbe00981a10466)))) (q (q (q (w 0xaec0028db50025 0x1e414940058006 0x15741e58353014e 0x33424483c90abe) (w 0x127c02e81cd04c6 0x21dc32f8931052a 0x196c49e82c305c6 0x3d4146819b088e)) (q (w 0x5840d081b7026a 0x12cc0da806d003e 0xc15d8013000a 0x1cac0bd4041801a) (w 0x104017803f0aba 0x6d4036828d0336 0x1425981b702c2 0x7c006801300d2))) (q (q (w 0xaec2af80030576 0xe02180dd0006 0xc46189331131 0x326447e803c800b) (w 0x22240a58004801b 0x222400684a30ab2 0x157c2a988c90e7a 0xb545348b5d05ae)) (q (w 0x140008b8e800b 0x32f2006c2d50016 0x1bd405f8875184a 0xb5c0028261001a) (w 0x365f8803e800b 0x4e001808900e1 0x564206803519e9 0xfdc01f401f8566)))))) (q (q (q (q (q (w 0xd62cc803e805f 0x95201ec59d007d 0x16241ff40418b12 0x14e00185d28087) (w 0xfa02ac0030ba9 0xfd401f405d87e2 0x18e1fe803e80bf 0xfa032c3fb007d)) (q (w 0xc2ba40678b2e 0x1b600185fc80d3 0xeea038c24f007d 0x16244fe40798006) (w 0x23658b803e8117 0xfa047c0030891 0x16245ac4095965e 0x27e00181c48137))) (q (q (w 0x12fa052c0030895 0xc11c40a78006 0x30600184e08167 0x143a062c0030a05) (w 0x1d8c01f40cb8006 0x36e001856a819b 0xfa06ec8d3007d 0x162433140df9602)) (q (w 0x38e5ba803e81c3 0xfa072cc05007d 0x30cc01f40e7986a 0x3ae2c48b5e81d3) (w 0xfa07ac5891871 0xc2bc40f9979a 0x3f65d9803e81f7 0x1652081c5891999)))) (q (q (q (w 0x372401f41098006 0x44664c803e821b 0x300208accdd007d 0x37fc01f411b8b12) (w 0x4ae718803e823f 0x199a099c40b007d 0xc33941358006 0x4f60018c928277)) (q (w 0x3b920a0c525007d 0x162476941498b12 0x536001869c8297 0xfa0a7c901007d) (w 0xc29c407780ee 0x56e47d803e82a3 0xfa0b0c589171d 0xc132406f80de))) (q (q (w 0x5ae2c486c882c7 0x2eba0b6c5890fdd 0x103c01f416f8b12 0x5d64cf803e82e7) (w 0x1a9a0bcc5891835 0xc01c417b8006 0x5f600186968073 0x9ba0bfc247007d)) (q (w 0xc46a41818b12 0x28e051803e8307 0x1e120bbc177007d 0xc5b641938006) (w 0x16e001805a832f 0xfa08bc117007d 0x79c01f406b80d6 0xb6016803e8333))))) (q (q (q (q (w 0xfa0cec22b007d 0x79401f4127824e 0x68e53a803e833f 0xfa0d3c58911c9) (w 0xc04e403f8402 0x6462c48190813b 0x97a0d4c5890415 0x16240f440038006)) (q (w 0x3f418782d4835f 0x11943f680c481fb 0x6de0178cc88367 0x396a0dec17d1051) (w 0x220c0e2c0cb091a 0x6f441941c79102 0x75e3948068837b 0x64a0eec4d11a9d))) (q (q (w 0x7146a441938466 0x2ad414781a11066 0x2894596808b0a3a 0x119c35f809683bf) (w 0x65c13984db08d2 0x20b44198d47031a 0x156441d88250fae 0x27c39f874f00a6)) (q (w 0x77c41d8db7088a 0x20e424187bb085a 0xe043ec40978872 0x2a140bd882b07e6) (w 0x1e5c0d080ea831b 0x4c41a896b01de 0x156c414854f014e 0x63400587790576)))) (q (q (q (w 0x1eec413882f148e 0x6a20cbc0970906 0x3841ba82ef02da 0x3cc078800681c3) (w 0x15340dc88210b1a 0xa844b88733106a 0x111406280b30b5e 0x74070883b1b6e)) (q (w 0x10d402c818d0ef2 0x20943eb8a47086e 0x1eec2168827105e 0x25c15d84830572) (w 0x65c41884391072 0x1d1c2af8a84803b 0x3144b888f71052 0x7600e88230f76))) (q (q (w 0x4ea01ac3e50069 0x2dc095409780f6 0x3860738091029e 0x2a1c4178827148d) (w 0x1c40178ce5005e 0x20bc39580e10122 0x2f445ca8a8681cf 0x10e4523808d08da)) (q (w 0x38e0718091005e 0x1bc3ec86f701cd 0x209c5438a4d021a 0x3840488071005e) (w 0x38c08640e7905e 0x209c078c10701f2 0x232079c82f01c2 0xbc06680e708de)))))))) (q (q (q (q (q (q (q (w 0x3c422c40e781e6 0x20bc41380e101ce 0x50439540e7805e 0x10ac524833d0686) (w 0x39c017882f104e 0x3ce06480da81e3 0xbc22c80ef01e2 0xdec263834481e3)) (q (w 0xf41ac84170656 0x2d405d842b0346 0x116403080f10fb2 0xbc417882702b6) (w 0x20bc698806181ce 0x2c343f540b5904e 0x3c605a80e7005e 0x1cac28b812902ed))) (q (q (w 0x3740d180f1098e 0xbc0738061016a 0x22e2f0808a80c3 0x25a05ac51f0389) (w 0x389c00d80978422 0x20bc2af82bb0ab6 0x54c2a888a70002 0x1e200dc15902ae)) (q (w 0x441780dd8336 0x55c0a981590042 0x1e2200dc01b10fe 0x863bc87871dc2) (w 0x1e42073c7170f11 0x4c403d81eb0c8a 0x3e60f5807881e3 0x133c0848c190f1d)))) (q (q (q (w 0x1e24010848d03ba 0x59c0598a35012e 0x29c350816712a6 0x43c02b83c68043) (w 0x15e00d831107de 0x4261e3874d071d 0x3e442e80211509 0x25c407380f100f2)) (q (w 0x156c54c82bb018a 0xf6402e84130822 0x4241e4810f07ba 0x6c1f2831100ae) (w 0x2e4064855f03de 0x155c210841d0002 0x8605c80010faa 0x11c202bc01b0655))) (q (q (w 0x6c523405d8036 0x5e00d80168173 0x37a073c01b1499 0x6c04940df8036) (w 0x3c600d84148127 0x321207cc01b1949 0x6c09541098036 0x4a600d8e0a821f)) (q (w 0x1ba095c01b0281 0x6c352406f8036 0xb600d802c8283 0x3820a7c01b0339) (w 0x6c07140e18036 0x6e00d8d3081c7 0x54e58680211ead 0x12ec0abc8f10195))))) (q (q (q (q (w 0xc2c182815982ce 0x564405416d90c6 0xc142a788630aa6 0x24c417841598616) (w 0x63618383050196 0x63442a855b02d9 0x6362af816d9016 0xedc2b3855903b5)) (q (w 0x28d44988a05096a 0xc1c18280b30196 0x63442a816d0616 0x5660ac886b10c6) (w 0x5660ac855d02d9 0x20920b6c07715d1 0x4ba0acc1590002 0x3c2041c0830202))) (q (q (w 0x35618d83f901aa 0x2e2080c9ff0081 0x63601780a31616 0x135c25a834b00a5) (w 0x26e28a809a80a7 0x65e08281070dc1 0x1eba0cec0011069 0x3bc06289710b72)) (q (w 0x1df20d4c001106a 0x2214664832d0386 0x15c00d80e50846 0x32405b803d0832) (w 0x2a1c0088019021e 0x6a422c845d06ca 0x3c4616403d80c6 0x646128a3280af)))) (q (q (q (w 0x6a4031c00b0022 0x32740c940e5817e 0xf415d8001106a 0x6a41fc8385117e) (w 0x200201ec55f109a 0xe142af801101ca 0xf61fc81a9007a 0x4400c8c2500ad)) (q (w 0x58a02bc0bf0016 0x3c406a82d70342 0x7b401e88850352 0xf4442813d0192) (w 0xaec4d48cc8817f 0x6a401e8011017e 0xf40d4805707f2 0x15e24688be807b))) (q (q (w 0x25c43d786250f95 0x21340008835018a 0x3acc06d403d807a 0x6740cd803d017f) (w 0x3560ac89dc807b 0x18b2072c1590c51 0x56431740f182b2 0x6760ac862282c7)) (q (w 0x2c9a0d4c1590c4d 0x56464f41c382b2 0x7760ac8c4883b7 0x39f20efc1590f7d) (w 0x56407f41e582b2 0x79e0ac823c81ff 0x1a04cc1590131 0xf4370400782b2)))))) (q (q (q (q (q (w 0x65c08f82d6807b 0xf601e80c9017e 0x401e807101b1 0x1c60cb810e807b) (w 0x20d43d788d70f95 0x2fe0628971112a 0xf6000803d00e2 0xd0c095872b01c5)) (q (w 0x21b45248a430856 0x3cc01e810d005e 0xf400580090216 0x405f400981de) (w 0x43400d845880e3 0xf40048071005e 0x9c4045400990da 0x1c600088f6807b))) (q (q (w 0x6ba045c0010989 0xf740a740bf85de 0x84516814081c7 0xe1c00a866f08ba) (w 0x1e240c9877a802b 0x25c40978821150a 0x407082bb018a 0x1cac00a810701de)) (q (w 0x562ad855f0aae 0x382079c02f08b1 0x7540ed40e180d6 0x42e1b68d750a0e) (w 0xd208fc1571a9d 0x45c3a140358b46 0xa7c3d1411782ea 0x67431f41419112)))) (q (q (q (w 0x55e0008826829f 0x172c2fc846502e1 0x64e0f2814682b3 0x1f2a0cbc1a90d85) (w 0xa0a0b8c7d102e2 0x50c01541a982ba 0x2f40214143828a 0x2f610282ba8087)) (q (w 0x39c016832100dd 0x9401380fa805b 0x13c0288038804b 0x6240c281f4804f) (w 0x1be0da82ba80a3 0x49c0ba84e700b9 0x4e409b81fa81cf 0x4de07f863e824f))) (q (q (w 0x1d1a0a2c0d30261 0x11bc0c641758232 0x21e0438144830b 0x208a06fc0df01cd) (w 0x362038c82900e2 0x196214842300ca 0xb601780950059 0xcec178805d1635)) (q (w 0x1544699405d865a 0x3440cb8332812b 0x96c0f340e781a6 0x59c04282830502) (w 0x3c40f140498092 0x54409d804f039e 0x13e06880d3024a 0x1a8409680490261))))) (q (q (q (q (w 0x1c243bd40499206 0x25c42ab88410186 0x5d43dd4125818a 0x406289710336) (w 0x1df2092c557024a 0x4962ab8125029a 0x1de2071c0e302d9 0x66c41a8d970f2e)) (q (w 0x494053896b0006 0x4962af82bb0002 0x1e464d807d1e19 0x1c203ec12501b6) (w 0x3144b8807d0336 0x1d1a038c1250002 0x30c0cd87bb150a 0x3144b882bb0006))) (q (q (w 0xe00080710aa6 0x1c641580d71051 0x116203ec19b01b5 0x288463f405f80be) (w 0xaea061c8811112 0x7b40e441258382 0x5160df82ba825b 0xaea0a6c21b0575)) (q (w 0x86415d416d83fe 0x62639e82ba82eb 0xaea0c6c1ed10bd 0x3e415d40f581ea) (w 0x65e66082ba81f3 0xaea0d7cdbf0575 0x7b478141b59a96 0x7060f68800837f)))) (q (q (q (w 0xaea0e4c1ed1f59 0x64415d419f833e 0x2fe0f680be8323 0x6aa002c0050575) (w 0xc3c15d41ab83da 0x3f607e82ba839f 0x1e2202bc057116d 0xae400141d58e12)) (q (w 0x26004800283c7 0xea0bcc17919c1 0xc00f82ef035e 0x3d40d38cc8803f) (w 0xee0018b5d05ae 0xa0f2c2450005 0x49400141e985d6 0x41e0838002824b))) (q (q (w 0xa082c1050005 0xb2400141ed859a 0x7d6168800283df 0xa0fec2d50005) (w 0xb5c00141ff85a6 0x80e16780028403 0xa037c06f0005 0xbbc0014145828a)) (q (w 0x8261768002840b 0xa105c2c70005 0x634001420d8596 0x83e5018002831b) (w 0xa006c00d0005 0x2cb400142139816 0x3d607a8002842b 0x76a10ccb890005))))))) (q (q (q (q (q (q (w 0x33b400141db83c6 0x40e08180028437 0xa10eca6b0005 0x1bdc001421f93aa) (w 0x89e64380028447 0x79a115cb1f0005 0x316c00141e783c6 0x4fe09f8002845b)) (q (w 0xa0ddc1bb0005 0x5bc00141c18382 0x8be512800282df 0xa118c4330005) (w 0x5fc001423391de 0x6060c0800282ff 0xa045c08b0005 0x1ac00140eb81d6))) (q (q (w 0x6660cc800280d7 0xa11bc9850005 0x78c003419f833e 0x8e66c38002800f) (w 0xa0c8c1910005 0x1400140bf817e 0x8ee5ae8002800b 0xa050c0a10005)) (q (w 0x73c00141ab8356 0xe07e8002839f 0x13a07ec1e30215 0x78c024404f83c6) (w 0x2ac0dc85908093 0x6da054c0d10152 0x50a055c09103da 0xbc07080e9007e)))) (q (q (q (w 0xa5407c821a807f 0x34644088890b66 0xfc2e480cd0499 0xfe0748111005e) (w 0x6e441d8db70b15 0x3863e988ba819b 0x3a610581e50235 0x42e41880b51075)) (q (w 0x20c4415880f1051 0x225440788848287 0x5e40fa41e3916e 0x1bc00f41e58426) (w 0x2ac402141f58432 0x1c2c0c34043884a 0x3f207fc0ff01ce 0x3c8c0e3409d813a))) (q (q (w 0x1cc246809c81fb 0x32c50288bd118a 0x1ce05389030106 0x1160928045039d) (w 0x3d4022877d0075 0x26c22d40458362 0x9cc3c8408388de 0x1c240ea878f0f16)) (q (w 0xc0204dc2d90336 0x3f40b6809b0206 0x1ccc04180cd09ca 0x2cc1f283ef12e2) (w 0x6840928cc9018a 0x6c4022800b01d6 0x11ac02f404581ea 0x1cac111819e80bf))))) (q (q (q (q (w 0x48400d8037011a 0x11402f802f01e6 0x139407482368037 0x116037877d039e) (w 0x139411b816102f1 0x1bc3be80450016 0x4c40bd8046808b 0x224a023c0c512e2)) (q (w 0x17e448889b016a 0x1c24039818f0f0d 0x25c40cd808703aa 0x1ce0658a05018a) (w 0xc0202fc05f1129 0x20e0b0804104d2 0x66c0ea807303c5 0x2814062897101ae))) (q (q (w 0x68402f80fd0196 0x11c12140738efa 0x11e06289710262 0x1140d884e500e5) (w 0x66c14140458036 0x11c112811900e7 0x1a8405e815d0402 0x8ec00b4087814e)) (q (w 0x21c0ba814d01d6 0x5c03a8046802f 0x6c02280178362 0x5f40528898808b) (w 0x34401b851d085a 0x168c03386130556 0x1ac0048003052a 0x86c09f81b100ee)))) (q (q (q (w 0x1cac0d08205046e 0x534092809f0e7e 0xe03781990252 0x6f201bc19b011d) (w 0x20ac41d8835036a 0x82c1808295006e 0xc0d8802b044a 0x6c0cc8129029a)) (q (w 0x1cac03781a1008a 0xf344454003824a 0x1394001402b90f6 0x66c14f808e8007) (w 0x20ec5558828806f 0x11641588330f76 0x8041128059006e 0x8640d880c50de2))) (q (q (w 0xc002801b0efa 0x20cc08588348007 0x16402d80e0800b 0xf94216801d0b16) (w 0x168c0c08bd115e2 0x1ccc2378ce10c26 0x2d43c3401b8166 0x106c3c580378f12)) (q (w 0x6c03e8004808f 0x68407784e50037 0x494001820d00de 0x66c0a18832810f) (w 0x32c502808701b6 0x3bc0d081250362 0x40411540878006 0xc043810508de)))))) (q (q (q (q (q (w 0x20ec1398834811b 0x66c04dc8391066 0x16e4063409d85b2 0x74c04d8123023a) (w 0x6740ed864b03a2 0x96400d81390096 0x8c04e816f02aa 0x3bc09780db0152)) (q (w 0x3144b8809f0ca6 0x21c3be80b30e66 0x1394001808d02e2 0x64410281e48037) (w 0x112025c77d010e 0x1bc400180ef00fa 0x6c0d8877d018a 0x34d200dc4e50096))) (q (q (w 0x11bc309815b0746 0xbc048803f1516 0x6c43be872b020e 0x65a01fc0030036) (w 0x6ec1178ec500ce 0x36c064806b00ee 0x66c022404b81de 0x31437880db0096)) (q (w 0x6c401f800301de 0xe00d877d0e56 0x11a00dc5e3003d 0x3f40cd80790e12) (w 0x25c400d84e5000a 0x68403781b1018a 0xea00fc77d0006 0x7e3be801f0362)))) (q (q (q (w 0x1f443e380b50f91 0x66c06d8eb301ee 0x6c272805f000a 0x5c00181a100de) (w 0x106a00bc77d003e 0x3acc01581d511c2 0x1140cd80db00f2 0x2ac06289710de2)) (q (w 0x3b401983e50b46 0x4a40d782d90416 0x6c40cc806f028a 0x6e0c4877d09ca) (w 0x1d408c81a90179 0x7e05386a100f2 0x6c40178d2b00fd 0x66410e8093056a))) (q (q (w 0x66c00f402b8402 0xac06286f1008a 0x34100822501f2 0x1df40d881f50036) (w 0xc00b84e50332 0x4bc0cd81188007 0x6c4062897101b6 0x68a001c00301de)) (q (w 0xa006c0c90872 0x8c06d40038002 0x5e0628971025e 0x6ca001c72d0005) (w 0x20a441587bb01ee 0xc0200dc8331076 0x32240b2401f8566 0x86a011c0cb129e))))) (q (q (q (q (w 0x155c0e48cb5007a 0x2c0088425185a 0x81402081a7016e 0x8a015c003046e) (w 0x8e0d080030aae 0x70402081a700c5 0x1ec01b4015802a 0x21740fb403383d6)) (q (w 0x547e4803302a2 0x25c401581a1000a 0x8c065894f018a 0xc0118fa90006) (w 0x69c05b8c2c802b 0x3ac10085570016 0x224a011c0150017 0x1e3a015c27302b2))) (q (q (w 0x3b82019c8bb012e 0xde45e88c50d46 0xac2fc845f041d 0x26c0a58033006e) (w 0x80416c818d044a 0x5410c816f01d6 0x2cc39980cb11e2 0x20ea011c0030046)) (q (w 0x2dc54f402b806e 0x2c0758201031a 0x2e00180150046 0x24dc13e8e23011d) (w 0x78408d40158166 0x13c0974023842e 0x44096403780f2 0x8dc0a480410a9a)))) (q (q (q (w 0x4600580030432 0xda01dc54d0015 0x253c0628971024e 0xa6413e40378196) (w 0x12740a3403d8452 0x123477080f109b2 0x2a406981ad034a 0x1e40938151006e)) (q (w 0x1ccc06588f1129e 0x2cc49b8167007a 0x7643f28192807f 0x136406a81c5026a) (w 0x30c43e848d046a 0x21404485511106 0x32c478803d007e 0x59c0598733126e))) (q (q (w 0x58c74740458006 0x2a4069818b035a 0x1ccc03c813b02a2 0x23c40b384b70166) (w 0x154444440478196 0x38446180470112 0xc2b180450ffe 0x1b7c0e183ea808b)) (q (w 0xd5426f870b0e1a 0x111402a81830806 0x1cfc0af827904f6 0x12e06985a5013e) (w 0x35414e818b00a9 0x12c01e81f903f6 0x1e409780a901a6 0x27c39f80c512e2))))))))) (q (q (q (q (q (q (w 0x1ccc49b80cb129e 0x22d444e87f10166 0x1544440403d8b4a 0x22f401e804b8112) (w 0x158c00180451176 0x149c026814e807b 0x5440e28039004a 0x1b41ce80ae804b)) (q (w 0x2c4003825d0bf2 0x5a401480fa800f 0x1e40978027000e 0x16343a780c512e2) (w 0x23c402980b30e66 0x25404f873f0196 0x6e441c8db71066 0x20b441880cd1076))) (q (q (w 0x2cc399803d0fae 0x4400580030076 0xdc2468046800f 0xde065894f024e) (w 0x654012c0d50049 0xa0414180ad04b6 0x3ec1a680ff01b6 0x21f43f2848d1dc2)) (q (w 0x2042a888831116 0x59c01b80850112 0x32c47885cb0ac6 0xde00180b3126e) (w 0x12c01b8e2100f1 0x4401d8003006e 0x7fa01bc00b000e 0x16b42c682250412)))) (q (q (q (w 0x1ccc41681cd03ba 0x58c0e5403b8166 0x7e4014834d0316 0x2d02014c0fb023e) (w 0x9c014803b02d6 0x158c03c812f0152 0x25c441d87d70b96 0x1ccc065894f018a)) (q (w 0x20cc0dc88310166 0x1c01b854d012a 0x1e00580030022 0x2412005c513044d) (w 0x46065894f0b06 0x22dc013c7970f0d 0x7a4065894f0022 0x1c11d821f0342))) (q (q (w 0x26415240118006 0x100c0ef85290a56 0x27842d985af00a2 0x1f5c41c8db709a2) (w 0x2c41d85e9105a 0x7fc0d0822504da 0x9640f4823b043e 0x27c3a7873f0e46)) (q (w 0x2cc39980cb129e 0x444188835003a 0x3bd2005c003000e 0x460aa81ab04da) (w 0x1ca014c0b50f11 0xa40d08203044a 0x32c478802b012e 0x440f480b3126e))))) (q (q (q (q (w 0x214012402982ce 0x52c01f84d9046a 0x23244658057117e 0x96401487f7114a) (w 0x2cc39980cb11e2 0x253c01340258022 0x8ea013c8b70196 0x9601280270342)) (q (w 0x7a401281bf003d 0x9e1a680e6804b 0x9a42c685e91b6d 0x684101822504da) (w 0x7a4008883b000a 0x6e400e80b30e66 0x1c001800b004a 0x960b381348017))) (q (q (w 0xa6065894f03ed 0x7da015c54d0015 0x7a400f40379506 0x7f40d08036803f) (w 0x87c180403783d2 0x57c09b403b83d2 0x7e403c81a5035a 0xa6065894f0052)) (q (w 0x1e1a00fc207003d 0x964014803f80f6 0xea014c89d0fe2 0x22d4014803b840e) (w 0xa6001802b000e 0xc01482670275 0x1c01e801f0016 0x862005c02b0016)))) (q (q (q (w 0x2c01d80250342 0x2e00180070052 0xec065894f006d 0x1e00380030016) (w 0x25c409785571911 0xc00380ef018a 0x25c441087868017 0x7e0778003018a)) (q (w 0x3b8407d84d301cd 0x960b387890ee6 0x15c4f88027096d 0x59c06588f10fee) (w 0x32c4788551004a 0x20406d88210026 0x3bc0628971025e 0xc003800b003e))) (q (q (w 0x3b8401380fa804b 0x59c01288830fca 0x4c06588f1003e 0x25c4097808101b6) (w 0x1c077800b018a 0x15f4119401f8006 0x2ec0f680410106 0xe5c1204025817e)) (q (w 0x8c01c81c50086 0x814008816f0342 0x20c400e81b9004a 0x1b2c06480131066) (w 0x1ccc06d80a901ca 0x240c09780810166 0x7c00b87d7014e 0x2c00380ef0006)))))) (q (q (q (q (q (w 0xd942a584ba8023 0x2a9c0f981f100d2 0x1c8c41a80050a3e 0x28440598a35013e) (w 0x20cc41881b90182 0x442a8883b00ea 0x7c009812f1052 0x2c07780a71206)) (q (w 0x3222002c003000e 0x37400280030ab6 0x17456982f0800f 0x3bc0018429065a) (w 0x1e400986d70192 0x744148003018a 0x1c002855b1066 0x2c0a98d328017))) (q (q (w 0x140018007003a 0x1de2005c0050aaa 0x20d44148003047e 0x3c043dd40119066) (w 0x4441d40179056 0x1c002854f0aaa 0x1c00e81530016 0x192002c001000a)) (q (w 0xa003c4890cea 0x46067800b827a 0x1f5200ec00501bd 0x7e08781b70462) (w 0x6a005c19b0015 0x18400b401b80c2 0x8e00280e2802f 0x2e410c8ec5000d)))) (q (q (q (w 0x1dc10a85350a26 0x142aa8001030a 0x4cc00e8076800f 0x2f4469a401d800a) (w 0x9611c802f08de 0x405080670225 0x185402d8070804f 0x4fc2d18027085a)) (q (w 0x8142a7801d0012 0x14012800100b2 0x9c29d80b8803b 0x85400e822f1f52) (w 0xc003802500ee 0x145c0354007800a 0x28c6728d7b02ee 0xbc00081a3021a))) (q (q (w 0x124440401d800a 0xc00280a7027a 0x72013c0cf004b 0x76002812b086e) (w 0x20ac3dd80f70025 0x16400e80271052 0x4e2aa80010006 0x235c78381d70cbd)) (q (w 0x21ec57483c90f82 0x2214001802d00ee 0x4479180050a9e 0x1642a78013000e) (w 0x8441e881d68023 0x3401887790cbe 0x147c3dd8f011056 0x20a441d8833106a))))) (q (q (q (q (w 0x42a780111a66 0x140018013000e 0xc041108092801b 0x33940f785e1045a) (w 0x7c01780910222 0x8c035817f0002 0x1cac00180051f52 0x2382006c00d0026)) (q (w 0x2040f385b104ba 0x23c03c80db010a 0x504441888b110a 0x1c0cd800b1112) (w 0x153c00680030026 0x5c419400b800a 0x2c69988291076 0xc00980070002))) (q (q (w 0x66c012400b800a 0x4c00380050036 0x156c003c0010016 0x8408481168017) (w 0x4cc08a81730752 0x155c3958551040a 0x22c0d5400d800a 0xa7c01940118006)) (q (w 0x1544004801500b2 0x3400882250006 0x1c00285570016 0x20c42d788388027) (w 0x19c672842d0026 0x3409f85a30022 0x1544004872b00d6 0x1c00080050aae)))) (q (q (w 0x12401f400d8016 0x29c001819b00f2 0x11fa001c00b000a 0x242328b57006a) (w 0x403085511056 0x1eec2ab872b1066 0xc41d80c11332 0x14003800b001a)) (q (w 0xe00780018002 0x2002c3110001 0x640004007861a 0x2406c842a8013) (w 0x9d400380050006 0x102ae 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h80 h95 h96 h107 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574825 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4014,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u119 Z1162 119),Z2117,(R Z3201 u61 61)⟩,⟨⟨(R u15 Z314 15),Z4108,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2472 112),Z3536⟩,⟨(R u15 Z633 15),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2707,Z3784⟩,⟨Z970,Z1887,(R u119 Z2892 119),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1226 96),(R u107 Z2211 107),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,Z1410,(R u34 (R u18 Z2561 18) 34),Z3579⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2756,Z3823⟩,⟨Z1023,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),(R Z3927 u76 76)⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,Z1264,Z2276,Z3363⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,(R (R Z1470 u31 31) u61 61),(R u119 Z2626 119),Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z1790 107),Z2799,Z3859⟩,⟨Z1064,(R u119 Z1990 119),Z3004,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4090,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2336,Z3465⟩,⟨Z574,Z1509,Z2671,Z3701⟩,⟨Z924,(R u98 Z1839 98),(R u119 Z2855 119),Z3883⟩,⟨(R u82 Z1109 82),(R u112 Z2054 112),Z3113,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1185,(R u34 Z2134 34),Z3222⟩,⟨⟨(R u15 Z320 15),Z4112,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1375,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3542⟩,⟨(R (R Z665 u78 78) u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3792⟩,⟨(R u18 Z981 18),Z1898,Z2912,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1239,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3321⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1421 96),(R u98 (R u82 Z2587 82) 98),Z3593⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1742 98),Z2767,Z3829⟩,⟨Z1037,(R u98 Z1948 98),Z2969,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1273,(R Z2300 u61 61),Z3405⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1479,(R u119 Z2633 119),Z3663⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),Z2804,Z3864⟩,⟨Z1072,Z2011,Z3017,(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z249,Z4094,Z249,Z249⟩,(R u82 Z1316 82),Z2349,Z3491⟩,⟨(R Z588 u16 16),(R Z1522 u32 32),Z2682,Z3733⟩,⟨Z936,Z1860,Z2874,Z3890⟩,⟨(R u82 Z1121 82),Z2083,(R (R Z3120 u123 123) u128 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z4127,(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2512,Z3559⟩,⟨(R Z669 u78 78),(R u98 (R u65 Z1694 65) 98),(R u119 Z2729 119),Z3801⟩,⟨(R u82 Z998 82),Z1905,(R (R Z2938 u59 59) u61 61),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1247,Z2243,Z3328⟩,⟨⟨(R u1 Z426 1),Z4151,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1429,Z2604,Z3602⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1765,Z2781,Z3835⟩,⟨Z1044,Z1965,Z2978,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1282,Z2311,Z3439⟩,⟨⟨(R u15 Z524 15),Z4167,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1495 u95 95) u125 125),Z2652,Z3680⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R u127 (R u119 Z2840 119) 127),Z3874⟩,⟨(R u18 Z1081 18),Z2021,Z3089,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4098,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u82 Z1329 82),Z2361,Z3498⟩,⟨(R u15 Z619 15),Z1533,Z2693,Z3739⟩,⟨Z948,Z1868,(R Z2881 u55 55),(R (R Z3896 u72 72) u78 78)⟩,⟨Z1132,(R u107 Z2093 107),Z3188,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1210 96),(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z372,Z4131,Z372,Z372⟩,Z1398,Z2539,Z3574⟩,⟨Z689,(R u98 Z1730 98),(R u119 Z2739 119),Z3809⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1256,(R u112 (R u107 Z2255 107) 112),Z3337⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1447,(R (R Z2619 u55 55) u59 59),Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,Z2789,Z3841⟩,⟨Z1057,(R Z1982 u55 55),Z2995,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1288,(R (R Z2325 u111 111) u125 125),Z3460⟩,⟨(R (R Z559 u76 76) u79 79),Z1500,Z2656,Z3688⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R u127 (R u119 Z2847 119) 127),Z3879⟩,⟨(R u18 Z1089 18),(R u112 Z2039 112),(R Z3095 u59 59),Z3984⟩⟩,⟨⟨⟨Z307,Z4102,Z307,Z307⟩,Z1349,(R Z2380 u78 78),Z3517⟩,⟨Z628,(R Z1551 u78 78),Z2697,Z3765⟩,⟨Z961,Z1877,(R u119 Z2886 119),(R Z3901 u72 72)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2103 107),Z3196,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u119 Z1168 119),(R u34 Z2119 34),(R Z3202 u61 61)⟩,⟨⟨(R u15 Z315 15),Z4109,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1367 u31 31) u59 59),(R u112 (R u80 Z2474 80) 112),Z3538⟩,⟨(R u15 Z634 15),Z1659,Z2710,Z3786⟩,⟨(R u18 Z971 18),Z1888,Z2897,(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1231 u72 72),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3317⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1414,(R u98 (R u82 Z2577 82) 98),Z3582⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),Z2757,Z3826⟩,⟨Z1025,(R u98 Z1937 98),Z2965,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4055,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1265,Z2281,Z3395⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,(R (R Z1471 u31 31) u61 61),(R u119 Z2627 119),Z3644⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z1792 107),Z2800,Z3860⟩,⟨Z1069,(R u119 Z1994 119),Z3013,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4091,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2338,Z3467⟩,⟨Z585,Z1510,Z2673,Z3703⟩,⟨Z926,Z1850,Z2859,Z3884⟩,⟨(R u82 Z1113 82),(R Z2060 u72 72),Z3117,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,(R u34 Z2135 34),Z3223⟩,⟨⟨Z342,Z4113,Z342,Z342⟩,Z1381,Z2488,Z3543⟩,⟨(R (R Z666 u78 78) u79 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3793⟩,⟨(R u18 Z983 18),Z1899,(R (R Z2933 u59 59) u61 61),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1241,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3323⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1424,Z2594,Z3594⟩,⟨(R (R u15 Z746 15) u16 16),(R u98 (R Z1745 u66 66) 98),Z2768,Z3830⟩,⟨Z1038,Z1955,Z2971,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1274,(R Z2302 u61 61),Z3412⟩,⟨⟨(R u15 Z513 15),Z4164,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1481,(R u119 Z2639 119),Z3665⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2805,Z3866⟩,⟨Z1075,Z2015,Z3071,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,(R u82 Z1319 82),(R u112 Z2356 112),Z3493⟩,⟨(R Z590 u16 16),(R u96 Z1527 96),Z2690,Z3735⟩,⟨Z937,Z1862,Z2876,Z3891⟩,⟨Z1126,(R Z2086 u43 43),(R Z3121 u123 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4026,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1198,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z4128,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,(R (R Z1393 u95 95) u123 123),Z2513,Z3560⟩,⟨Z679,(R u98 (R u65 Z1695 65) 98),(R u119 Z2730 119),Z3803⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2946,(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,(R (R Z2244 u43 43) u48 48),Z3331⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,(R u96 Z1433 96),Z2610,Z3613⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1768 u43 43),Z2782,Z3837⟩,⟨Z1048,Z1969,Z2991,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4064,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1283,Z2320,Z3451⟩,⟨(R u15 Z529 15),(R (R Z1496 u95 95) u125 125),Z2653,Z3682⟩,⟨(R u82 Z909 82),(R u34 Z1812 34),(R u127 (R u119 Z2841 119) 127),Z3875⟩,⟨(R u18 Z1082 18),Z2027,(R Z3092 u59 59),Z3981⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4099,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R u82 Z1332 82),Z2363,Z3500⟩,⟨(R u15 Z620 15),Z1535,Z2694,Z3741⟩,⟨Z951,Z1872,(R Z2882 u55 55),(R Z3898 u72 72)⟩,⟨Z1141,(R u107 Z2094 107),Z3190,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4030,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u96 Z1213 96),(R u107 Z2198 107),(R u63 Z3265 63)⟩,⟨⟨(R Z374 u16 16),Z4132,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1402,(R u34 (R u18 Z2551 18) 34),Z3575⟩,⟨Z691,(R u98 Z1731 98),(R Z2751 u125 125),Z3810⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1259,(R u107 Z2257 107),Z3339⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1453,(R (R Z2620 u55 55) u59 59),Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1780 107),Z2793,Z3849⟩,⟨Z1058,(R Z1983 u55 55),Z2997,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4084,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3462⟩,⟨Z568,Z1506,Z2664,Z3689⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R u127 (R u119 Z2849 119) 127),Z3880⟩,⟨(R u18 Z1094 18),(R u112 Z2042 112),(R Z3096 u59 59),Z3985⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4104,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1355,(R u63 Z2396 63),Z3519⟩,⟨(R u15 Z630 15),(R u96 (R u80 Z1644 80) 96),Z2699,Z3769⟩,⟨Z963,Z1880,(R u119 Z2888 119),(R Z3902 u72 72)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 Z2106 107),(R Z3198 u61 61),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4016,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1176 u95 95),(R u34 Z2122 34),Z3220⟩,⟨⟨(R u15 Z317 15),Z4110,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1369,(R u112 (R u80 Z2476 80) 112),Z3539⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z2719,Z3787⟩,⟨(R u18 Z972 18),Z1892,Z2901,(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3318⟩,⟨⟨(R u1 Z415 1),Z4145,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1415 u32 32),(R u98 (R u82 Z2583 82) 98),Z3589⟩,⟨(R u15 Z735 15),(R u98 Z1739 98),Z2761,Z3827⟩,⟨Z1027,(R u98 Z1942 98),Z2966,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4057,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1267,(R Z2297 u61 61),Z3399⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,(R (R Z1473 u31 31) u61 61),Z2630,Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,Z2801,Z3861⟩,⟨Z1070,(R u119 Z1996 119),Z3015,(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z244,Z4092,Z244,Z244⟩,(R u18 Z1306 18),Z2339,Z3488⟩,⟨(R Z586 u16 16),Z1519,Z2678,Z3715⟩,⟨Z934,Z1852,Z2870,Z3885⟩,⟨(R u82 Z1115 82),Z2064,(R (R Z3118 u123 123) u128 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1188,Z2140,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4125,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R (R Z1389 u95 95) u123 123),Z2499,Z3547⟩,⟨(R (R Z667 u78 78) u79 79),(R u98 (R u65 Z1689 65) 98),(R (R Z2726 u55 55) u61 61),Z3799⟩,⟨(R u18 Z985 18),Z1901,(R (R Z2934 u59 59) u61 61),(R Z3915 u72 72)⟩⟩,⟨⟨⟨Z113,Z4042,Z113,Z113⟩,Z1242,Z2223,Z3325⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1425 96),Z2597,Z3595⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1746,Z2778,Z3832⟩,⟨Z1039,Z1958,Z2972,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1277,Z2307,Z3432⟩,⟨⟨(R u15 Z517 15),Z4165,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1490,(R Z2644 u123 123),Z3668⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R u127 (R u119 Z2834 119) 127),Z3868⟩,⟨Z1076,Z2017,Z3085,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z262,Z4096,Z262,Z262⟩,(R u82 Z1323 82),(R u112 Z2357 112),Z3495⟩,⟨(R Z591 u16 16),(R u96 Z1528 96),Z2691,Z3737⟩,⟨Z938,Z1866,Z2879,Z3892⟩,⟨Z1129,(R Z2088 u43 43),(R (R Z3122 u123 123) u128 128),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4027,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1201,(R u98 Z2154 98),(R Z3229 u128 128)⟩,⟨⟨Z363,Z4129,Z363,Z363⟩,Z1394,Z2537,Z3570⟩,⟨Z680,(R u34 Z1720 34),Z2736,Z3805⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2947,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1251,(R u112 (R u107 Z2250 107) 112),Z3333⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1438 96),(R (R Z2615 u55 55) u59 59),Z3620⟩,⟨Z830,(R Z1770 u43 43),Z2787,Z3839⟩,⟨Z1051,Z1971,Z2992,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z218,Z4079,Z218,Z218⟩,Z1285,(R (R Z2323 u111 111) u125 125),Z3452⟩,⟨(R u107 Z554 107),(R (R Z1497 u95 95) u125 125),Z2654,Z3684⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R u127 (R u119 Z2843 119) 127),Z3876⟩,⟨(R u18 Z1083 18),Z2030,(R Z3093 u59 59),Z3982⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,Z1341,(R u112 Z2367 112),Z3505⟩,⟨(R u15 Z621 15),(R u96 Z1539 96),Z2695,Z3756⟩,⟨Z952,Z1874,(R Z2883 u55 55),(R Z3899 u72 72)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2096,Z3191,Z4008⟩⟩⟩,⟨⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R u96 Z1217 96),(R u107 Z2200 107),(R u63 Z3266 63)⟩,⟨⟨(R Z377 u16 16),Z4141,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1403,(R u34 (R u18 Z2557 18) 34),Z3577⟩,⟨(R Z692 u16 16),(R u98 Z1732 98),Z2753,Z3816⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z146,Z4051,Z146,Z146⟩,Z1260,(R u112 Z2261 112),Z3341⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1455,(R u119 Z2621 119),Z3637⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1781 107),Z2794,Z3854⟩,⟨Z1059,(R Z1984 u55 55),Z2998,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4088,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3463⟩,⟨Z569,Z1507,Z2665,Z3690⟩,⟨Z917,(R u98 Z1836 98),(R u127 (R u119 Z2850 119) 127),Z3881⟩,⟨(R u82 Z1103 82),(R u112 Z2045 112),Z3111,Z3986⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4106,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3521⟩,⟨(R u15 Z631 15),(R u96 (R u80 Z1646 80) 96),Z2700,Z3773⟩,⟨Z964,Z1882,(R u119 Z2889 119),(R Z3904 u72 72)⟩,⟨Z1156,Z2109,(R Z3199 u61 61),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4017,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1182,(R u34 Z2125 34),Z3221⟩,⟨⟨(R u15 Z318 15),Z4111,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1370,(R u112 (R u80 Z2479 80) 112),Z3540⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3789⟩,⟨(R u18 Z974 18),Z1893,(R Z2911 u128 128),(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4037,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,(R (R u107 Z2220 107) u123 123),Z3319⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1420 u32 32),(R u98 (R u82 Z2586 82) 98),Z3591⟩,⟨(R u15 Z742 15),(R u98 Z1740 98),Z2762,Z3828⟩,⟨Z1032,(R u98 Z1943 98),Z2968,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,Z1268,(R Z2299 u61 61),Z3403⟩,⟨⟨(R Z483 u2 2),Z4162,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1478,(R u119 Z2632 119),Z3661⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,Z2802,Z3862⟩,⟨Z1071,(R Z2006 u111 111),Z3016,(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,Z1311,Z2348,Z3489⟩,⟨(R Z587 u16 16),Z1520,Z2681,Z3729⟩,⟨Z935,Z1854,Z2871,Z3886⟩,⟨(R u82 Z1120 82),Z2070,(R (R Z3119 u123 123) u128 128),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1189,(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4126,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R (R Z1390 u95 95) u123 123),Z2511,Z3553⟩,⟨(R (R Z668 u78 78) u79 79),(R u98 (R u65 Z1692 65) 98),(R u119 Z2727 119),Z3800⟩,⟨(R u82 Z997 82),Z1903,(R (R Z2935 u59 59) u61 61),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1245,Z2239,Z3327⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1427 96),Z2598,Z3596⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1752,Z2779,Z3833⟩,⟨Z1043,Z1959,Z2977,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1280,Z2309,Z3434⟩,⟨⟨(R u15 Z518 15),Z4166,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1494 u95 95),Z2647,Z3670⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R u127 (R u119 Z2837 119) 127),Z3873⟩,⟨(R u18 Z1077 18),Z2018,Z3088,(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z283,Z4097,Z283,Z283⟩,(R u82 Z1325 82),(R u112 Z2358 112),Z3496⟩,⟨Z618,(R u96 Z1530 96),Z2692,Z3738⟩,⟨Z941,Z1867,(R Z2880 u55 55),(R (R Z3895 u72 72) u76 76)⟩,⟨Z1130,(R u107 Z2091 107),Z3177,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1203 u32 32),(R u98 Z2157 98),(R u63 Z3235 63)⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,Z1397,Z2538,Z3572⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),(R u119 Z2738 119),Z3806⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z2948,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1254,(R u112 (R u107 Z2254 107) 112),Z3335⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1444 u76 76),(R (R Z2616 u55 55) u59 59),Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1777 107),Z2788,Z3840⟩,⟨Z1053,(R Z1979 u55 55),Z2994,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1286,(R Z2324 u111 111),Z3458⟩,⟨(R u107 Z558 107),(R (R Z1499 u95 95) u125 125),Z2655,Z3686⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R u127 (R u119 Z2846 119) 127),Z3877⟩,⟨(R u18 Z1087 18),(R Z2032 u48 48),(R Z3094 u59 59),Z3983⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4101,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1343,(R u112 Z2369 112),Z3506⟩,⟨(R u15 Z622 15),(R u96 Z1541 96),Z2696,Z3763⟩,⟨Z960,Z1875,(R Z2884 u55 55),(R Z3900 u72 72)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u107 Z2102 107),Z3192,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1223 96),(R u107 Z2205 107),(R u63 Z3269 63)⟩,⟨⟨(R Z378 u16 16),Z4142,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1404,(R u34 (R u18 Z2560 18) 34),Z3578⟩,⟨(R Z693 u16 16),(R u98 Z1735 98),Z2755,Z3817⟩,⟨Z1021,(R u98 Z1932 98),(R Z2962 u123 123),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,Z1262,(R u112 Z2266 112),Z3343⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1469 u31 31) u61 61),Z2623,Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1789 107),Z2795,Z3858⟩,⟨Z1063,Z1985,Z3003,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4089,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),Z2329,Z3464⟩,⟨Z573,Z1508,Z2670,Z3697⟩,⟨Z922,(R u98 Z1837 98),(R u127 (R u119 Z2852 119) 127),Z3882⟩,⟨(R u82 Z1107 82),(R u112 Z2051 112),Z3112,Z3990⟩⟩,⟨⟨⟨Z310,Z4107,Z310,Z310⟩,(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3524⟩,⟨(R u15 Z632 15),(R u96 (R u80 Z1649 80) 96),Z2706,Z3774⟩,⟨Z966,Z1886,(R u119 Z2891 119),(R Z3905 u72 72)⟩,⟨(R u119 Z1159 119),Z2115,(R Z3200 u61 61),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
