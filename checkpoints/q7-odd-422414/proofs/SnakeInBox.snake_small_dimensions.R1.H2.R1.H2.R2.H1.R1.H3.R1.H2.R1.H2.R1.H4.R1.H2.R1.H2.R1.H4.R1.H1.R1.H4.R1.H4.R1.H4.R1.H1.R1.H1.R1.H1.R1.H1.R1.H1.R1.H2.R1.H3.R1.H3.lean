import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2386916 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3691421747) (lf 15503769766) (lf 141838208024582)) (node (lf 14161240211) (lf 35738221912093) (lf 136905574121688) (lf 14161240211)) (node (lf 1318945) (lf 6510223377) (lf 3506497) (lf 1318945)) (node (lf 15637749897) (lf 136903762043093) (lf 105562780467216) (lf 15637749897))) (node (node (lf 40133852274697) (lf 12416622741) (lf 24294293602) (lf 40133852274697)) (node (lf 5838659591) (lf 106115557171377) (lf 8658034753) (lf 5838659591)) (node (lf 53330676293649) (lf 1080978823225868432) (lf 3391835) (lf 53330676293649)) (node (lf 15906218155) (lf 8265118743802991411352) (lf 1277980) (lf 15906218155))) (node (node (lf 112710479126669) (lf 35737953558581) (lf 13577380161131920359472) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 6912794631) (lf 3424531) (lf 7969714099905612644488)) (node (lf 1417385) (lf 14295916693) (lf 3457387) (lf 1417385)) (node (lf 35737416622121) (lf 123709890863261) (lf 1572928) (lf 35737416622121))) (node (node (lf 114910844690577) (lf 101717107875993) (lf 1675405039931916340) (lf 114910844690577)) (node (lf 121508719730837) (lf 15638012041) (lf 3440943) (lf 121508719730837)) (node (lf 127005875364007) (lf 118761685926086) (lf 3187075) (lf 127005875364007)) (node (lf 106114751783057) (lf 123709622460577) (lf 131956428636256) (lf 106114751783057)))) (node (node (node (lf 9799024774) (lf 12081062034) (lf 66527500754985) (lf 9799024774)) (node (lf 954848893111279762) (lf 12953559221) (lf 1121530463204868280) (lf 954848893111279762)) (node (lf 6509830173) (lf 62128917192777) (lf 3293509) (lf 6509830173)) (node (lf 3154468875) (lf 123709622509721) (lf 131951059927056) (lf 3154468875))) (node (node (lf 900812294115631238) (lf 9002857885867424759956) (lf 1941613) (lf 900812294115631238)) (node (lf 100615582834823) (lf 106115490054320) (lf 14167680478939081080896) (lf 100615582834823)) (node (lf 106113677893777) (lf 712787) (lf 3375457) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 190221686292506) (lf 131951865233436) (lf 8707709976289488486540))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 132506789224625) (lf 918828892453707914)) (node (lf 7969822190145161560200) (lf 126457260597382) (lf 3440927) (lf 7969822190145161560200)) (node (lf 1368103) (lf 16443482325) (lf 3375473) (lf 1368103)) (node (lf 35737416605713) (lf 1008927826794610844) (lf 1966192) (lf 35737416605713))) (node (node (lf 1204243) (lf 136902151184565) (lf 136355885252788) (lf 1204243)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3211569) (lf 8117414157133615939724)) (node (lf 1035923583082487942) (lf 1777753) (lf 3383707) (lf 1035923583082487942)) (node (lf 132504104607917) (lf 123709555343520) (lf 136355548954736) (lf 132504104607917)))) (node (node (node (lf 4764917767) (lf 7852171315) (lf 132506789404841) (lf 4764917767)) (node (lf 1677910035) (lf 12685058205) (lf 1941725) (lf 1677910035)) (node (lf 4362346513) (lf 123709085556881) (lf 3440975) (lf 4362346513)) (node (lf 1417261) (lf 136904298930389) (lf 1245208) (lf 1417261))) (node (node (lf 10403029131) (lf 1396146674501828630) (lf 16175177901) (lf 10403029131)) (node (lf 963870385950048390) (lf 178126521466952) (lf 3326211) (lf 963870385950048390)) (node (lf 123705863905425) (lf 118211795902611) (lf 3514795) (lf 123705863905425)) (node (lf 1360113478899384334) (lf 6510321749) (lf 123156980039726) (lf 1360113478899384334))) (node (node (lf 3154255887) (lf 66524816023577) (lf 132506722107568) (lf 3154255887)) (node (lf 221203) (lf 14027399367) (lf 3178789) (lf 221203)) (node (lf 30239724199943) (lf 1761367) (lf 3391859) (lf 30239724199943)) (node (lf 62126769446929) (lf 12987084341976316444752) (lf 126456722931776) (lf 62126769446929))) (node (node (lf 10134659219) (lf 136902151184537) (lf 13872528070710125199416) (lf 10134659219)) (node (lf 2214813711) (lf 22415015950) (lf 3473719) (lf 2214813711)) (node (lf 7046897705) (lf 66526426882121) (lf 3506559) (lf 7046897705)) (node (lf 132503030800529) (lf 1612345848116297798) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 13355835527) (lf 12685058227) (lf 136905372803241) (lf 13355835527)) (node (lf 47832447000599) (lf 35738221944865) (lf 134156258083004) (lf 47832447000599)) (node (lf 53328528777241) (lf 132505178546321) (lf 3359063) (lf 53328528777241)) (node (lf 4094042157) (lf 123709622395033) (lf 126454038577176) (lf 4094042157))) (node (node (lf 11476885643) (lf 101167352135830) (lf 1974385) (lf 11476885643)) (node (lf 119307817394325) (lf 14228750536) (lf 3514795) (lf 119307817394325)) (node (lf 1008894837687255184) (lf 7852433491) (lf 3506535) (lf 1008894837687255184)) (node (lf 96768768655502) (lf 6241755165) (lf 123157516910646) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 136901614297269) (lf 203416228479026) (lf 96216999387275)) (node (lf 10403070090) (lf 15638077641) (lf 3326245) (lf 10403070090)) (node (lf 100617059377319) (lf 1540279456911376406) (lf 3277173) (lf 100617059377319)) (node (lf 132503030849709) (lf 12987084341976047943712) (lf 126458199326806) (lf 132503030849709))) (node (node (lf 10403111059) (lf 9150418326558640242840) (lf 136905641238745) (lf 10403111059)) (node (lf 157232310468630) (lf 6510223437) (lf 3350935) (lf 157232310468630)) (node (lf 12416589993) (lf 66526963769417) (lf 85771570872336) (lf 12416589993)) (node (lf 8855301943827497320592) (lf 128108608413863) (lf 8855301943827497320592) (lf 8855301943827497320592))))) (node (node (node (node (lf 1138823) (lf 3691405331) (lf 1908841) (lf 1138823)) (node (lf 14161436819) (lf 1423172670715232300) (lf 136905574121656) (lf 14161436819)) (node (lf 2214830105) (lf 7583965201) (lf 3522881) (lf 2214830105)) (node (lf 8560118009301034123400) (lf 119311441764505) (lf 117657408552976) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 16443187381) (lf 199018853187626) (lf 92919001391241)) (node (lf 5838921751) (lf 106115557171361) (lf 8657969249) (lf 5838921751)) (node (lf 88521223381137) (lf 1728595) (lf 3490139) (lf 88521223381137)) (node (lf 12685025453) (lf 9150562459341049888920) (lf 105563585773596) (lf 12685025453))) (node (node (lf 112711552966797) (lf 31339772813337) (lf 132507057856721) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3391773) (lf 7969822190145161576596)) (node (lf 1482921) (lf 14832836821) (lf 3506539) (lf 1482921)) (node (lf 35737416622097) (lf 15101304989) (lf 1753174) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 136901614297257) (lf 16712114389) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 3457327) (lf 6936696433977169445004)) (node (lf 127005338427527) (lf 118761685926038) (lf 3219847) (lf 127005338427527)) (node (lf 132504104607919) (lf 123709823844560) (lf 136354475212896) (lf 132504104607919)))) (node (node (node (lf 1105927) (lf 12215279762) (lf 13282196226605859799080) (lf 1105927)) (node (lf 954862087250813074) (lf 106115557073053) (lf 2007277) (lf 954862087250813074)) (node (lf 2214797329) (lf 62127843385361) (lf 3342661) (lf 2214797329)) (node (lf 1342097980676988938) (lf 136903762043081) (lf 136349106503696) (lf 1342097980676988938))) (node (node (lf 1138699) (lf 1499191) (lf 7584194605) (lf 1138699)) (node (lf 118209782161559) (lf 106115490054304) (lf 3162371) (lf 118209782161559)) (node (lf 123705863938193) (lf 5839151123) (lf 3440993) (lf 123705863938193)) (node (lf 1433647) (lf 23220420634) (lf 136349911810076) (lf 1433647))) (node (node (lf 1171471) (lf 66524279136281) (lf 132506990739664) (lf 1171471)) (node (lf 1269787) (lf 5436416071) (lf 3473695) (lf 1269787)) (node (lf 30239724216359) (lf 14832803989) (lf 3457393) (lf 30239724216359)) (node (lf 62126769446957) (lf 1843297) (lf 2031736) (lf 62126769446957))) (node (node (lf 1812127763) (lf 136901614280857) (lf 2039929) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3326259) (lf 8117414155484147122316)) (node (lf 1035927981128999046) (lf 66526426882133) (lf 3408255) (lf 1035927981128999046)) (node (lf 132503030833297) (lf 1013430876934635680) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 4094107701) (lf 136904835915977) (lf 4765048839)) (node (lf 1677910023) (lf 12684992669) (lf 1941693) (lf 1677910023)) (node (lf 6509830161) (lf 132505178579089) (lf 3457359) (lf 6509830161)) (node (lf 3288703019) (lf 123709622493337) (lf 105563317338136) (lf 3288703019))) (node (node (lf 11476770955) (lf 1396146674501730326) (lf 132507057627309) (lf 11476770955)) (node (lf 1253401) (lf 1679561) (lf 3350935) (lf 1253401)) (node (lf 123708011454617) (lf 14363033811) (lf 3539297) (lf 123708011454617)) (node (lf 792729753094504590) (lf 6510321741) (lf 1490998) (lf 792729753094504590))) (node (node (lf 122891) (lf 66524279021593) (lf 1085497268139327664) (lf 122891)) (node (lf 221195) (lf 14564270279) (lf 3195173) (lf 221195)) (node (lf 56628540203047) (lf 48934106488855) (lf 3424627) (lf 56628540203047)) (node (lf 91882494582086001678942224) (lf 12986944727638820388896) (lf 131954281152576) (lf 91882494582086001678942224))) (node (node (lf 10403094675) (lf 136901614182553) (lf 13872528070710125068344) (lf 10403094675)) (node (lf 2214780943) (lf 183623811121166) (lf 3506487) (lf 2214780943)) (node (lf 11879653543) (lf 66526426882073) (lf 3539327) (lf 11879653543)) (node (lf 132504104607889) (lf 1612345848116297766) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 11208417415) (lf 12148170901) (lf 1080992019110232232) (lf 11208417415)) (node (lf 3691175955) (lf 11806492703664571351072) (lf 3129472) (lf 3691175955)) (node (lf 35736342732817) (lf 132506252353681) (lf 3424599) (lf 35736342732817)) (node (lf 7315365933) (lf 136904298930329) (lf 131951596797976) (lf 7315365933))) (node (node (lf 42333143965709) (lf 101167352037526) (lf 70926084153393) (lf 42333143965709)) (node (lf 119309428007061) (lf 1630279) (lf 3547567) (lf 119309428007061)) (node (lf 1008911880453062800) (lf 14564368595) (lf 3342697) (lf 1008911880453062800)) (node (lf 96218677297294) (lf 15101305045) (lf 126456051843126) (lf 96218677297294))) (node (node (lf 79174434898054) (lf 106115288719529) (lf 2007157) (lf 79174434898054)) (node (lf 1286173) (lf 14027399305) (lf 3211559) (lf 1286173)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3375481) (lf 127005338443943)) (node (lf 106114751783081) (lf 123709890961617) (lf 131955757547606) (lf 106114751783081))) (node (node (lf 12013723795) (lf 9150449853405299277976) (lf 136905641238713) (lf 12013723795)) (node (lf 157232310468622) (lf 6510223433) (lf 3375425) (lf 157232310468622)) (node (lf 15637815465) (lf 53332287234073) (lf 95667175669776) (lf 15637815465)) (node (lf 8855301943827497287824) (lf 15571148998) (lf 8855301943827497287824) (lf 8855301943827497287824))))) (node (node (node (node (lf 1204359) (lf 1378131176279400466) (lf 66528037642343) (lf 1204359)) (node (lf 15944596496403) (lf 1423171020843745308) (lf 136905573990584) (lf 15944596496403)) (node (lf 2214830097) (lf 62128917192781) (lf 3547567) (lf 2214830097)) (node (lf 1400875) (lf 123709622509769) (lf 123154966773776) (lf 1400875))) (node (node (lf 110511187435657) (lf 12685058197) (lf 24294293546) (lf 110511187435657)) (node (lf 100615582834835) (lf 106115288670369) (lf 8657969217) (lf 100615582834835)) (node (lf 106113677893785) (lf 5839167571) (lf 3539291) (lf 106113677893785)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 123155772080156) (lf 15906250925))) (node (node (lf 918820095555379338) (lf 35737953558569) (lf 132507057856689) (lf 918820095555379338)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 3359007) (lf 7969822186296669536392)) (node (lf 1482925) (lf 16443449557) (lf 3178861) (lf 1482925)) (node (lf 62126769446959) (lf 14832803997) (lf 1835104) (lf 62126769446959))) (node (node (lf 7674638256168252850312) (lf 136901614297241) (lf 16712114357) (lf 7674638256168252850312)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 3506479) (lf 8117288054694580748428)) (node (lf 819750800968704134) (lf 118761685827734) (lf 3416479) (lf 819750800968704134)) (node (lf 132503030849681) (lf 123709823844512) (lf 131956831289446) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 1482805) (lf 136905372803303) (lf 4764852231)) (node (lf 954862087519248530) (lf 12953559213) (lf 2007261) (lf 954862087519248530)) (node (lf 4362346521) (lf 62128917192721) (lf 3359055) (lf 4362346521)) (node (lf 11544125578) (lf 119311441666201) (lf 85772107743256) (lf 11544125578))) (node (node (lf 1812062219) (lf 31339772796967) (lf 1639371844329504812) (lf 1812062219)) (node (lf 118209782145171) (lf 106115489988768) (lf 3187075) (lf 118209782145171)) (node (lf 123708011454621) (lf 5839151123) (lf 3473761) (lf 123708011454621)) (node (lf 1360113478899417126) (lf 23220338714) (lf 1425454) (lf 1360113478899417126))) (node (node (lf 3154255887) (lf 66524816023605) (lf 132506990739632) (lf 3154255887)) (node (lf 1946378259) (lf 5973286983) (lf 3490079) (lf 1946378259)) (node (lf 56628003282983) (lf 16443416725) (lf 3482023) (lf 56628003282983)) (node (lf 35737416572945) (lf 53332555800657) (lf 117660629778496) (lf 35737416572945))) (node (node (lf 5570224147) (lf 106115288604825) (lf 66527500640313) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3359031) (lf 8117414157133615890572)) (node (lf 1384489) (lf 66526963769431) (lf 3441023) (lf 1384489)) (node (lf 106114751733905) (lf 843875) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 10134610055) (lf 7852204085) (lf 136904835915945) (lf 10134610055)) (node (lf 3691192343) (lf 1581121) (lf 16443613405) (lf 3691192343)) (node (lf 6510092321) (lf 132506252353737) (lf 3490127) (lf 6510092321)) (node (lf 4094009387) (lf 136903762026649) (lf 117657945423896) (lf 4094009387))) (node (node (lf 10403045515) (lf 828762948696850582) (lf 15906480301) (lf 10403045515)) (node (lf 101715631349911) (lf 1745097) (lf 3449251) (lf 101715631349911)) (node (lf 123708011454609) (lf 14228807826) (lf 3424615) (lf 123708011454609)) (node (lf 96768768688294) (lf 6510321693) (lf 105565330604086) (lf 96768768688294))) (node (node (lf 122887) (lf 106115288719541) (lf 203417436569682) (lf 122887)) (node (lf 10470252690) (lf 15638012103) (lf 3260709) (lf 10470252690)) (node (lf 56628003266567) (lf 1540279456911474758) (lf 3473779) (lf 56628003266567)) (node (lf 106114751783085) (lf 12987084341976316444704) (lf 136352327729216) (lf 106114751783085))) (node (node (lf 12013707411) (lf 7084382990303170461848) (lf 13872496542763149099064) (lf 12013707411)) (node (lf 1812127759) (lf 22414934030) (lf 3522871) (lf 1812127759)) (node (lf 12416524455) (lf 66526963769429) (lf 3309953) (lf 12416524455)) (node (lf 7084346957107568115856) (lf 1612345848116068390) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 13355901063) (lf 16443154611) (lf 1117020816129196200) (lf 13355901063)) (node (lf 5838659603) (lf 11806492703664571285536) (lf 8658034801) (lf 5838659603)) (node (lf 53328528777233) (lf 1080987069898653896) (lf 3473751) (lf 53328528777233)) (node (lf 11879686315) (lf 136903761928345) (lf 136349643374616) (lf 11879686315))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 13577380161132188991536) (lf 86321394720907)) (node (lf 119309428072601) (lf 56630687899719) (lf 3383707) (lf 119309428072601)) (node (lf 1008911880453030032) (lf 14832804051) (lf 3391851) (lf 1008911880453030032)) (node (lf 1450033) (lf 123709890928797) (lf 131953610063926) (lf 1450033))) (node (node (lf 82209907429036952849072136) (lf 106115288719513) (lf 8121131093) (lf 82209907429036952849072136)) (node (lf 85835946946058649289785356) (lf 15638143177) (lf 3162411) (lf 85835946946058649289785356)) (node (lf 127005875314855) (lf 119311441649815) (lf 3424633) (lf 127005875314855)) (node (lf 97318524493969) (lf 123709890961569) (lf 136353804124246) (lf 97318524493969))) (node (node (lf 14161207443) (lf 1548349) (lf 136905641107641) (lf 14161207443)) (node (lf 157232310435854) (lf 5436416017) (lf 3440961) (lf 157232310435854)) (node (lf 12416524425) (lf 66526963769369) (lf 100065222246416) (lf 12416524425)) (node (lf 8855301943827363070096) (lf 15571148966) (lf 8855301943827363070096) (lf 8855301943827363070096))))) (node (node (node (node (lf 1204363) (lf 100617462112403) (lf 66527500755017) (lf 1204363)) (node (lf 86321931657363) (lf 106115557138589) (lf 136904768684216) (lf 86321931657363)) (node (lf 4362346525) (lf 62127843418129) (lf 3178821) (lf 4362346525)) (node (lf 3154485291) (lf 136904298930391) (lf 126453501706256) (lf 3154485291))) (node (node (lf 110512261243017) (lf 16443220149) (lf 24294211626) (lf 110512261243017)) (node (lf 118207768879251) (lf 869298094524989600) (lf 8657838145) (lf 118207768879251)) (node (lf 123705863938201) (lf 696403) (lf 3318163) (lf 123705863938201)) (node (lf 15906349229) (lf 23220420690) (lf 126454307012636) (lf 15906349229))) (node (node (lf 918828891648401546) (lf 35737953558553) (lf 132507057660081) (lf 918828891648401546)) (node (lf 7969822190145161576584) (lf 117661167575174) (lf 3408159) (lf 7969822190145161576584)) (node (lf 12081004712) (lf 14564368533) (lf 3285391) (lf 12081004712)) (node (lf 62125695688721) (lf 14832738461) (lf 1884262) (lf 62125695688721))) (node (node (lf 7674638256168252833928) (lf 106115288703129) (lf 16443416757) (lf 7674638256168252833928)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3522863) (lf 8117414157133615939732)) (node (lf 1035927981531660455) (lf 118211594469526) (lf 3359103) (lf 1035927981531660455)) (node (lf 106114751766673) (lf 123709823778976) (lf 136354877866086) (lf 106114751766673)))) (node (node (node (lf 2617434119) (lf 4094074931) (lf 132506789404873) (lf 2617434119)) (node (lf 1237015) (lf 12953559197) (lf 2007229) (lf 1237015)) (node (lf 6509830169) (lf 132506252353741) (lf 3408207) (lf 6509830169)) (node (lf 11678343306) (lf 136903762043033) (lf 100065759117336) (lf 11678343306))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 16175177933) (lf 2885902347)) (node (lf 118209782145159) (lf 106115221553312) (lf 3293443) (lf 118209782145159)) (node (lf 106113677861009) (lf 679955) (lf 3490145) (lf 106113677861009)) (node (lf 1360113478899417102) (lf 1810525) (lf 105564793733166) (lf 1360113478899417102))) (node (node (lf 139279) (lf 66524816023593) (lf 132506990543024) (lf 139279)) (node (lf 237595) (lf 7047028807) (lf 3522847) (lf 237595)) (node (lf 56628540153895) (lf 9003002018649834406036) (lf 3506545) (lf 56628540153895)) (node (lf 62126769446953) (lf 53332287299617) (lf 123158187999296) (lf 62126769446953))) (node (node (lf 82814444134824463330082835) (lf 136902151184553) (lf 13872528070710125199448) (lf 82814444134824463330082835)) (node (lf 2214813719) (lf 22415016006) (lf 3424567) (lf 2214813719)) (node (lf 3825541159) (lf 53332287348761) (lf 3473791) (lf 3825541159)) (node (lf 132504104607913) (lf 1892455) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 11208351879) (lf 12416622771) (lf 136905372803273) (lf 11208351879)) (node (lf 5838675991) (lf 35738222010417) (lf 15906611389) (lf 5838675991)) (node (lf 18143888220177) (lf 123709085524113) (lf 3539279) (lf 18143888220177)) (node (lf 7315234859) (lf 136904298930377) (lf 123155503644696) (lf 7315234859))) (node (node (lf 11476787339) (lf 101167352135846) (lf 131957301805228) (lf 11476787339)) (node (lf 119307817394327) (lf 1745101) (lf 3482023) (lf 119307817394327)) (node (lf 864779649611399312) (lf 6241820755) (lf 3457383) (lf 864779649611399312)) (node (lf 96768768688270) (lf 6241820701) (lf 117659958689846) (lf 96768768688270))) (node (node (lf 385039) (lf 101717107974297) (lf 203417436569650) (lf 385039)) (node (lf 10470252682) (lf 14564335817) (lf 3309861) (lf 10470252682)) (node (lf 10846928735012546469894) (lf 1540279456911474710) (lf 3506547) (lf 10846928735012546469894)) (node (lf 97318524526737) (lf 12987084341976316379168) (lf 123159664394326) (lf 97318524526737))) (node (node (lf 14161191059) (lf 9150449853405433594024) (lf 13872528070709319761976) (lf 14161191059)) (node (lf 1288047087359016974) (lf 1712209) (lf 3277117) (lf 1288047087359016974)) (node (lf 15637749927) (lf 53332287332377) (lf 83572547584016) (lf 15637749927)) (node (lf 8855234388183685070992) (lf 1612345298024710182) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 13356032135) (lf 12685090997) (lf 1117024664621220008) (lf 13356032135)) (node (lf 3691175943) (lf 11806492703664302850080) (lf 8658034785) (lf 3691175943)) (node (lf 53330676293661) (lf 1008921229187940496) (lf 3490135) (lf 53330676293661)) (node (lf 12684992683) (lf 9150593986187843240136) (lf 100066027552796) (lf 12684992683))) (node (node (lf 95118293082253) (lf 1515577) (lf 13577380161132188794928) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 6912925767) (lf 3457297) (lf 6789122479188201341064)) (node (lf 160532187676712) (lf 16443416787) (lf 3441003) (lf 160532187676712)) (node (lf 35737416622125) (lf 15101305037) (lf 136351656640566) (lf 35737416622125))) (node (node (lf 114909770817679) (lf 136902151184567) (lf 8121131061) (lf 114909770817679)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 3309867) (lf 85837127663781805736280084)) (node (lf 100617059360903) (lf 118211661586583) (lf 3449251) (lf 100617059360903)) (node (lf 132503030849705) (lf 123709890896033) (lf 126458870415456) (lf 132503030849705))) (node (node (lf 12013756563) (lf 35738221977629) (lf 136904835801273) (lf 12013756563)) (node (lf 157231907782670) (lf 7584096337) (lf 3473729) (lf 157231907782670)) (node (lf 15637881001) (lf 123709622509781) (lf 1179664) (lf 15637881001)) (node (lf 1466419) (lf 127558852591782) (lf 1466419) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c62c281c70b61 0x13122f5c2d70571 0x10142f144c58ad2 0x15a427d45ed8bbe) (w 0x17841be859a8bdf 0x12ec281459b8bd2 0xa7c25c85008a07 0x157c2ae4501899a)) (q (w 0xa7c23884fd0be3 0x15742af852a89fb 0xf62295c47307b2 0x1014237455d822a) (w 0x17d626285288be7 0x159c24d45f781fa 0x15a42ad44bd897a 0x17ee2b485668bf3))) (q (q (w 0xf642fec49b0a52 0x180625b85368bff 0x17ec2ad460387ee 0x13b2302c49b0bf7) (w 0x8fc11c44ed8bf2 0x181e2b485488bf3 0x182624d84410ace 0x6b2267c4bb099d)) (q (w 0x71414f41ad82a6 0x18361da85a88c17 0x12e4307c5710935 0x12ec2b94611899a) (w 0x153426546138936 0x23c11c461589c6 0x45408885848c2f 0xf6423684408c33)))) (q (q (q (w 0x13ec2948549053e 0xb541fc841c88db 0x187616882c88c37 0x173a30ac61501f5) (w 0xff230fc125024e 0x1744206862182c2 0x17542e985af0b6a 0x18961c784868c47)) (q (w 0x144a313c5310a5d 0x7bc15746298a9a 0x18b618a83e88c57 0x18be2c984a70b2d) (w 0x139428ac5310a29 0x12d625a84ee8c63 0x1712277c5f507ad 0x142a319c5c1094e))) (q (q (w 0x18d626c82b10966 0x13d22b6c56d0935 0xeec15c46138c26 0x12dc2714637877e) (w 0x35c00380d48c73 0x8cc25c84f281ab 0x157c28d40d7899a 0xd6428dc4c909e7)) (q (w 0x14662b485188c77 0x12d4264463d8ab6 0x12ee25d84e68c7f 0xab2273c4f30a21) (w 0x190e146864183aa 0x14a2322c1610479 0x12e426645198a32 0x19261c784848c8f))))) (q (q (q (q (w 0x16e42e782490bc5 0x6c425c84e48c97 0x141c15844b9899a 0x4fc25984d88c9b) (w 0x13660f182a88967 0x15a629485690a19 0x1482327c3150c6d 0xc3c1f146518aca)) (q (w 0x118c20b86370572 0x132a329c485090e 0x127c2ea46558c52 0x12842f146578b9e) (w 0x51a32bc657094e 0x1214243822702f6 0x7a415642278346 0xe6c1134659851a))) (q (q (w 0x97409982ab055e 0xd2c070808c844f 0x132c07e40e1844a 0x3f2112c4e3096e) (w 0x1c4070434b8c76 0x138e2af851081c3 0x159a31dc1610375 0x159e24d829d0bde)) (q (w 0x3f22f7c40507e9 0x33c2d245018a02 0x89611281b08cb7 0x3aa30ec61d08a1) (w 0xd8a075c3c70526 0x1072198c3830662 0xe0e227844d05b2 0x19760ac81db0371)))) (q (q (q (w 0x13342b8c5310ae1 0x197e30880fc899b 0x198616b82dd08a1 0x154a331c4b70a95) (w 0xdc03145538abe 0x10a422640338066 0x5040a282768ccb 0x7d60bc81f48ccf)) (q (w 0x12aa0b3c17502cd 0x426886698ac2 0x61c0c484d1827e 0x19ae22e84728313) (w 0x22a8c5650aa1 0x11da255c4ad0956 0x632256c23309da 0x9242ce44ed833a))) (q (q (w 0x12dc278466d848e 0x1436303850c89e3 0x12de2a584b709fd 0x13fe202830d0881) (w 0x1502303c34508d1 0x13c429b45418a9a 0x14de2b2853c89e3 0x10da29ec25b0551)) (q (w 0x92c2ea4447888e 0x19c611184988cdf 0xd9a339c55f0a69 0x7f233ac01b003e) (w 0x5ec20e41fd828a 0xae233bc44b089e 0xe1415c4345868a 0xe5c15c467986fe)))))) (q (q (q (q (q (w 0x19f60ff823c8cf7 0x7e213dc14104f5 0x8ca0fcc1fb0282 0x106a0fdc3f509e2) (w 0x13c6240848502fe 0xab2212c5410849 0x141a33fc2af043e 0x141e15880010cd2)) (q (w 0x19a61b1833d07c9 0xf92340c3150571 0x4fa341c3e905ce 0x68c15546358c6a) (w 0xb5c1f24685855e 0xb4c163468787ce 0x153e298854e8d13 0x1a2e240817f0909))) (q (q (w 0x8e22fac5f507a9 0x1594263468d840e 0x4d418883e68d1f 0x126c2fd84728d23) (w 0x1a4e2fe83d48bf7 0xe9c34ac6510ad5 0xe1c1b146978936 0x18fe31f80fc8d33)) (q (w 0x4ac190469b8462 0xadc15a83e307ca 0x11be22d846e8d3b 0x114234fc1ef0899) (w 0x49415546a1881a 0x148634785208d47 0x15342b7c56f0935 0xe641c982b88d1f)))) (q (q (q (w 0x1a9e20184508d4b 0x94414f8477037a 0x19ee1c8867a8d53 0xeaa340c30f0d01) (w 0x4142c646ab819e 0x133407d46ad8aee 0x14ba266c0570936 0xbfc21f452f8a9e)) (q (w 0x1abe17f83d68a9f 0x144a309c6130461 0x1ace17a86b18d1e 0x197a35ac61101f1) (w 0x146c07e46b7809e 0xbec1ec451b86ae 0x15ae2b5849a8d73 0x15c624d85710a3d))) (q (q (w 0x142c158435986b2 0x1aee22184808a17 0xfa228fc5310a3d 0xb241b046bd8262) (w 0x13d628284f48d7f 0x14161b0801d06c5 0xaaa360c23f055d 0x7bc15446c38266)) (q (w 0x141628286be8d8b 0x152a131c263090d 0xe1c1f1454b8d1e 0x1afe30285f28d1f) (w 0x8dc11c801b02d1 0x1b2615f83548d8f 0xf8a365c0a301f1 0x181423b46cd8d76))))) (q (q (q (q (w 0x181620283f088ef 0x10541fe8175090d 0x1b460ae83fc8d9f 0xfec1fe801f058d) (w 0x1b5620684808da7 0x141236bc5fd07a1 0x5dc20d46d9870e 0xac628482b08db7)) (q (w 0x3ea284c5fd07ad 0x144e289854d0996 0x8c2291c5310a45 0x138c29a45318146) (w 0x14d635882ee89c7 0x17f624d86950751 0x112a34ac2bf05dd 0x5241f946b1881a))) (q (q (w 0x1b7e02780fa8dbb 0x1212370c2bb05e5 0x12742f946e384be 0x1576253855c8be7) (w 0x3aa198c0a70661 0xef434e40438086 0x11b6250846c81d7 0x2257c4af0001)) (q (w 0x130403740018962 0x12c6269813e80df 0x4fa260c4d5027d 0x15cc24d413f89ae) (w 0x12a62ba84a88937 0x1ba261c5650985 0x153425f406f8abe 0x134e2b084dc897f)))) (q (q (q (w 0x1302258c5630961 0x149c25744c18a8e 0xac629382b0895f 0x226ac4f909d5) (w 0x5dc30d400189f2 0x111e174844689af 0x13762b786290d29 0x1a52275c6510a1d)) (q (w 0xbb422744f985ee 0x101c20486348a4f 0x151e25e84fa880f 0x11ce239863d06ad) (w 0x1b2a2a6c4e705e9 0x10bc33b455f819e 0x158e14582ac8ac3 0xc442b2c12b07cd))) (q (q (w 0x151c14f45738782 0xffe0a483fe8aeb 0x10fa30dc2bb0806 0x144c178443f8606) (w 0x144a31ec04f0a27 0xe9a289c04f0606 0x264239467789d6 0xe9c291853888e7)) (q (w 0x51a29cc2bf07e2 0xa6a34ec26904de 0x18a417a46e58a8e 0x1ba604783648dcf) (w 0x1152239c24b08e5 0x150428e46eb88b6 0xafc1f683550842 0x68c0fb46ed8652))))))) (q (q (q (q (q (q (w 0x1102377c2af0556 0x1a8a25bc29f096e 0x6f415646a384ba 0x3a4039808a8de3) (w 0x641b3408b81da 0x1bd6201844a8de7 0x109c21081970859 0xf141e382b8885b)) (q (w 0xd8403e8334878f 0x103c1fd407d86ca 0x1be602a80008def 0xfea37dc1f30559) (w 0xb4422546fd8586 0xb6422646ff85aa 0xb8c1774701889e 0x1c160f982ae8e07))) (q (q (w 0x14ea383c2bb06c9 0xb541fe47098966 0x1bd41f8470b8802 0xb1616283648deb) (w 0x322386c68107cd 0x38615580c701c2 0xdfe386837f07c9 0x1c3e15a82d100f9)) (q (w 0x1c4615a82c300f9 0x31c06480710119 0x23632a82f080e3 0x59232ac25f0551) (w 0x5961fe83fb003e 0x8f411d82170411 0xb0c1c583648e27 0x1c5620b82b88587)))) (q (q (q (w 0x1c5e1c583810571 0x1b4a37ec4130df9 0xae238cc3fb05a6 0xaba1cac39d072a) (w 0xb9c2f5439d84e2 0x1bac24045eb8686 0xd941fc823a8dd7 0x120a38dc0ab090e)) (q (w 0x115238ec46504b2 0x140238fc56d0aa6 0xa4c0a34501809e 0x137c0c547218522) (w 0xca436444af895e 0x114a2b8c57109bf 0x25407c472383d6 0x1c9e0bd841a8e4b))) (q (q (w 0x74e0e984b109d1 0x13a615a846309e1 0x13c620c840d02d1 0x51a394c4630571) (w 0x1cb6146872b8512 0x1cbe0e581cf0965 0x53e204814f07e5 0xaaa204c0a301f9)) (q (w 0x97c15547318252 0xacc15b839e8e67 0x1cd619d8334873f 0x121a39bc51f0aad) (w 0x10da39cc41504e6 0x14bc220473b856e 0x1cf619483568a5f 0x146a1aac32906a9))))) (q (q (q (q (w 0x142a28dc0970652 0x816108820509aa 0x1a7424184450551 0x84624584310926) (w 0x18da26ac4650909 0xfa41f38397872e 0x1a6e04a869a8e7f 0x120233bc6770d29)) (q (w 0x19443554741892a 0x9bc2434743898e 0x1d1e23c844a8e8b 0x16fa297c52f07b1) (w 0x1b841b245bf84a2 0x1d261be86928dc3 0x1d2e1e083bd0571 0x13b60dc84ed0375))) (q (q (w 0xff21a5c0970695 0x153426f474d82b6 0x15a4178454d857e 0x7b413682ae8ad3) (w 0x1d4613382aa8e9f 0x79c2b14753850e 0x1d56253860e8ac7 0x1ce074807301d9)) (q (w 0x113a3abc15b0369 0x9b40a347598346 0x33c07d475b84ce 0x1bd630086f48ebb) (w 0x1d7e0a081d90705 0x223b0c73506c9 0xb4c164476380f6 0x1342169c36706c6)))) (q (q (q (w 0x58411d4195832a 0x5d410482388ecb 0x1d9e38981690286 0x1da60aa814d09a1) (w 0xd923b5c1c70afd 0x1c1a3b6c2dd05aa 0x64200470786d2 0xe941b1476f802e)) (q (w 0x1dc620683fc874b 0x19f2353c2f70d4d 0x105c225467d8292 0x1dd615f82f28ee7) (w 0x197a3bbc3030881 0xc0c2c2477980ae 0xbfc2b483d88ef7 0x28c1ab477d8946))) (q (q (w 0x173c08985808eff 0x13ac17846198c32 0x1e0638582c689d7 0x1e0e2e882bf0b99) (w 0x1e160bc81750369 0x6ca3c3c4310ebd 0xf623c4c17902ea 0xadc18f478b85fe)) (q (w 0x10763b6841c8f1b 0x16823b6c68108a1 0x3b23c7c5c5076a 0x1e461e083e705d6) (w 0xe923c9c2bb05e9 0xe9615982b7066a 0x18c03282eb0091 0x1e5613782ae80c7)))))) (q (q (q (q (q (w 0x58e3b781630371 0x1e5e18883170571 0x1e6600a801b0371 0x120c24282dd0db5) (w 0x1e3615a878c8f37 0x1e760dc80370319 0x5e40ba81410f0a 0x10f6202843c8f0b)) (q (w 0xf8a3cfc40d0899 0x1b3424c47a18d02 0x87c24147a38c6e 0xae23d2c4650932) (w 0x138c1f847a78632 0x1f400282c887e3 0xb7420f47a9866a 0x6c23d5c47f02fe))) (q (q (w 0xdcc23946318c62 0xf1c149849888e7 0xfb4301856e8f5b 0x172c1b985908c07) (w 0x1ec616c841e8f5f 0x165a3d9c25f090d 0x178a3dac36d06e6 0x16763da859d06de)) (q (w 0x1ede2eb837d0b29 0x76c3dcc25b055d 0x87404182088f77 0x1efe15f83f48f7b) (w 0xc8615a82b70641 0x16762ce87b70bb9 0xfca2eec21d046d 0xaa22aac5550c02)))) (q (q (q (w 0x6d23e0c1d5051a 0x1ec1044037806e 0x126203dc23b046e 0x1f0e15b83bb086e) (w 0x6e2164c2c906c9 0x1a943164037806e 0x1cdc22c42b38566 0x1c9239bc3290e7a)) (q (w 0x9c436147258206 0xda4243859c8f8b 0x1f2602b80fe8f8f 0x3f23e5c67907d1) (w 0x69422347cd80ae 0x1d4e0928752888f 0x1c3a3dac7b50f6d 0x128c357470f85ae))) (q (q (w 0x1afe24e86be8d5f 0x1bca354c4a10d51 0x57c38946f3802a 0x1ede1f683f282bf) (w 0x1f3e12a82890551 0x6d401b81a10319 0x1f4612a82a88343 0x51a3e9c01500b5)) (q (w 0x1f5e12d87d584aa 0x1f6602581490371 0x1ec104800502d1 0x16a3eec2190fb7) (w 0x5641c1405f80be 0x5843cd47df82c2 0x107a3f1c23b0fc3 0xbca20fc3fd0e16))))) (q (q (q (q (w 0x136c0ab47e585fe 0x1fa60b9807a8fcf 0xd8a3c0c7810801 0xdc3e947eb867e) (w 0x23407b47d38372 0x1b8e1c086e281ef 0x8e229ec1ef0a79 0xf0433c47ed8156)) (q (w 0x11602281a88fdf 0xaa20d4c4c109ed 0x11c23f8c26f03b6 0x24c0004471880a) (w 0x1cbe397850a8fe7 0x12123fac3730e79 0x121a3fbc4630686 0x1f9a3fcc2d905ae))) (q (q (w 0xca429c47e78962 0x1fee05682388a73 0x1ff61368133055d 0x92c1b980990959) (w 0x1ffe2228482895b 0x6c4400c0510afd 0x19cc3db85c69007 0x171a270c80309c2)) (q (w 0x138627085b302a6 0x222401c207046d 0x16b2044c2290172 0x13c440140b989c2) (w 0x4e2114c005028e 0x14e2054c23b0152 0x171c2e184e187da 0x240f980a90cea)))) (q (q (q (w 0x6f405c8229066a 0xf1c2068403075e 0x7a43fb8483082e 0x12141ee86c503e6) (w 0x136415482ab0932 0x1d9c05b81388153 0x2dc1058088816f 0x2a40018007028e)) (q (w 0x105c20683dd078e 0x12643fb8483090a 0xaa40f981e90556 0xaa43ff84d90d8a) (w 0x2a620681648113 0x1b140448465028d 0x1cb4044c2a903d2 0x2e62478482816f))) (q (q (w 0x22605b80890832 0x2de2e3854d0b85 0x11fc105c63707c9 0xa84151844d082e) (w 0x11fc3d142298112 0x112a26cc47b082e 0x13c6240849907b6 0x123422682a507c9)) (q (w 0x8a426c84f108fa 0x12543d042298112 0x10bc33d848108c6 0xa8c1f544d98452) (w 0x105c22187a30c6e 0x10bc33d84d908f6 0x51a114c0890452 0x1a7404444d98862)))))))) (q (q (q (q (q (q (q (w 0x14e6134814689e3 0xdbc39e851907a5 0x11ec226436f8132 0x1160c7804487a7) (w 0x63e05180950b29 0x170c2c8836f0b89 0x16dc194867686df 0xcf4282836f0b76)) (q (w 0xbdc1d781290792 0x7ea1b7c10105ce 0xb9c18f41fb82a6 0xab4206847f06de) (w 0x97c2268701089e 0x7a4114808904e2 0x8a610884f1051a 0xa3411483d30931))) (q (q (w 0x22410884f103d2 0x84611181468113 0x1a7c226849903d2 0x164424f87488453) (w 0x99c0a3431f8b8a 0xc7e2e5831f06df 0x169408b836f0b2d 0x4642bb41178b0a)) (q (w 0x51c13385a1023a 0x45e3c7831f022e 0x3b40738031008d 0x11c1108146808f) (w 0x7cc22383e7022e 0x17fa08bc179054a 0xdf42c84119893e 0x1e3c09285c50232)))) (q (q (q (w 0xc7e080831f0b96 0xf262c8837d0b95 0x17141e481190b95 0xc7e080831f04da) (w 0xc00b818d036d 0x13c606785a087a7 0xbbc2878651075a 0x8841a783230a33)) (q (w 0x5d415d82790572 0x5aa1a7c3fd07f6 0x59e0ba816707a6 0x16cc2a6c63f0465) (w 0x164404b85c28b2b 0x163c04b85b68c7f 0xaec28c418f831e 0x63c1b183650646))) (q (q (w 0x166228cc595011e 0x16562d98153012a 0x16542dbc08d01f9 0x6842d680570a32) (w 0xbdc11f834f02ce 0x4b41f087d7062a 0xbdc080831f0266 0x122c08b8451055a)) (q (w 0x2241148431085e 0x59e249844c822f 0x43c2c242298542 0x127c1e8431f8216) (w 0x183c313859106fa 0x17121a7c5cb093e 0x51c133834f0c9e 0x113422581e905ee))))) (q (q (q (q (w 0x45c1d784910d3e 0xaa208bc0890452 0xaaa0b3c11702ce 0x1cac15542298512) (w 0x1340a98224869f 0x16442bf85c7012a 0xd3c080813307a3 0x7a40f185ad03e6)) (q (w 0x45c0b381bd03de 0x7bc0b285c50b66 0x6221a7c16703c6 0x6bc1978155029a) (w 0x154431c84590362 0x1343ae84c70996 0x51c2d083ed041a 0x404096857f0b8e))) (q (q (w 0x1b1c0ff87dd0556 0x16b40f481f3037a 0x45c0b381ef03c6 0x13425c875c829b) (w 0xaac080812d0b42 0x5242bf81470512 0x7a40f185ad07fa 0x59c0de81ef03e6)) (q (w 0xd3c2e2814d022e 0x1da41fe85c6822f 0x34c06881870292 0x12ec07d81af0362) (w 0x44c307849b0c8e 0x51c24f820d009a 0x45c2d685cb0afe 0x7bc0f981e903c6)))) (q (q (q (w 0x45e0448167037a 0x8ca0a6c05705e9 0x71414e41558146 0x122e02b81b0869f) (w 0x195a25cc4150e89 0x15c112451988ca 0x195e08685988b2b 0xab233ac2490ae9)) (q (w 0x79c156467783c2 0x9ee0a2827a8d3f 0x1ae2362c04d01f5 0xb44369437986f2) (w 0xf407143fb87f6 0x10043b782c6807b 0x150421140e38e16 0x108e1cd8484858f))) (q (q (w 0x176c35cc2ff0bfd 0x1c2e18d844e8da7 0x1e5a332c4030cc9 0x1a941f483e5077a) (w 0xa2c0a347458ae6 0x13fe27f85828e93 0x1d5a3b3c04b0371 0x6ca3b4c15b0f3a)) (q (w 0xa1c3a441b38292 0x1d261348484850f 0x12aa3cec79707d1 0x21c05847a3813e) (w 0xc16182872e8163 0xf9219cc33908c1 0x3b2230c70d0722 0xe4c3cb4347868e)))))) (q (q (q (q (q (w 0x1b0a397c3e507ce 0x111c24c46c384ce 0xed4284444787ce 0x1d2623287488faf) (w 0x122a04fc09f01f9 0x102a3eec49b0976 0x1fde1f983f7059e 0x113c33082ed0571)) (q (w 0x26e04d87a285db 0xf9c1f483c10cf5 0x115c19c84588cc3 0x115e18d85648673) (w 0x3fa176c34305d9 0x11f41f245658c22 0x114421987148c23 0xc4c3d34433889e))) (q (q (w 0x1d8a219c4330e2b 0x1d9411b80370f32 0x6340da476382c2 0x12f4236418d806e) (w 0x106c16e84848f33 0x1b423d1c71d08ca 0x101430446d182fe 0x15ac29b84268c13)) (q (w 0x12cc29d87f68f4f 0x86010805c8fff 0xf9202ec15900f5 0xc5c31b48038cf6) (w 0x1cbe098872e900b 0xaac15781ed0e59 0x17de2fb83d8900f 0xa120e6c1cd053d)))) (q (q (q (w 0xa1610781a98352 0x69e0d381a30f3d 0x1622170c2e10051 0xbca404c30105fe) (w 0xb741d0480b86a6 0x203624284830686 0x16fe33685bf0b1d 0x19b6336866f0b25)) (q (w 0x1212337c0970f99 0x17d2407c46504d6 0x5922afc55f076a 0x20242ff416582e6) (w 0x153e0e2854e8beb 0x1742408c08f0ef1 0x1d0c3ae46958d2a 0x54c31887748e87))) (q (q (w 0x1efe0a487be8c63 0x121a0aec15d00f5 0xfc0744813881a 0x10602080e481d3) (w 0x3a2072c4630909 0x5dc03d40e98526 0x205e0cd81a8902b 0x30c05f82df078d)) (q (w 0x47c090857885bf 0xa4614881468243 0x168a192c3250a0d 0x6f42ca48198212) (w 0x206e1da85a28b2b 0x1aaa40ec42f0d61 0x3bc1d446ab876a 0x51a1d4c3290e7a))))) (q (q (q (q (w 0x1aac2d0419d833a 0x207e08485a08d57 0x144a410c1530f6d 0x11c42e54513819e) (w 0x1d72238c5c70b92 0x15e2277c3b509de 0x1d42411c1090226 0x5140fb47518512)) (q (w 0x1dac2e448258286 0x209e3ae85a08ed7 0x157a414c1050b49 0x7a4154455f8212) (w 0x45408785929057 0x43c084858c905b 0xaa40f98138905f 0x1df42e448318556))) (q (q (w 0xf6417f860c8efb 0xf66262852907aa 0x1352306c0570ef9 0x15c42e8477d84b2) (w 0x20d602b88269067 0x15da41bc0570eb9 0x18aa41cc113021e 0x14841d5462b84b6)) (q (w 0x43c3bc452181f6 0x20242fb483b812e 0xa3c398483d80ae 0x20fe15f834a8e63) (w 0x8ec1b3801f05a5 0x4a60948562803f 0x19522b1c80101f9 0x13432f45958b2a)))) (q (q (q (w 0x5760a1815c9003 0x17de02b82ff0bed 0x20aa420c25b02b9 0x11bc24c482b851a) (w 0x17c429483d5075e 0x11142b184c9098a 0xf2c41882a90e62 0x172c39581170806)) (q (w 0xf5642080891056 0x11dc237c0890b95 0x23c1ea8563847e 0x12621eac1170806) (w 0x8744188445078e 0x8e40a382890fa2 0x158c08b840f1056 0x210408b840307aa))) (q (q (w 0x111408b43d58796 0x1f4410e84990ac7 0x5dc0b3472b8512 0x824002816903de) (w 0x59e11c823b0e56 0x45c237840308ed 0xebc4088167047e 0x43c0d583d50d26)) (q (w 0x2241e441678166 0x11da0b3c0b302ce 0x1cc41ec43d5880a 0xcd21ecc83d0f9a) (w 0x11be04187bd0dc6 0x1ccc02181e70271 0x123c03f80750caa 0x1c742418209028e))))))) (q (q (q (q (q (q (w 0xd8c1b3871707f2 0x8ec11c815d08de 0xcf424c40438b86 0xcd40a28289086e) (w 0x20c3de8209074a 0x59c087860c80eb 0x23c0a48594874b 0x1194021807b091e)) (q (w 0xf241b483cb090a 0xf22021c10f0166 0xe94059804304be 0x11bc00f40439076) (w 0xe961ec808f0472 0x23c11c8075003d 0x7e1e583a50ef2 0x191c40481291069))) (q (q (w 0x96c0a3860f0bfe 0x7e369801f04aa 0x5a436380050411 0x1214232807b02ee) (w 0x145437040758f66 0x1de417f860f011e 0xf2c2cd859d00ae 0x97c03a416986d2)) (q (w 0x6ac00f836902d2 0x59c41d810f0166 0x1fac234401f8086 0xd7434440438c0e) (w 0x6940fb401d803a 0x2ce052868c80eb 0xaba0b3c54b0eed 0x1f6c36341698fd2)))) (q (q (q (w 0x7e00f859086bb 0x208a1d2c28f0d46 0x20d21ecc101100e 0xf641d2860f0c8e) (w 0x7e00f825d074a 0x3121d2c615035d 0x129430543d98682 0x10f624e843c886f)) (q (w 0x144a237c1230e89 0x127c2954513820a 0xde624f83788a57 0x19d22a5c4a50a9d) (w 0x7ac219454f8942 0x13be08484ee8867 0x165637980190ec1 0x1f42305c431089d))) (q (q (w 0x1ee2306c289104a 0x954114461583da 0x50c12d88148453 0x1dd212ac117083a) (w 0x196a20ec4410a1a 0x3ec04b85970c3e 0x191c08082950cbe 0x7c2eb80570c1e)) (q (w 0x18fc400857e8c3f 0x40430f81350266 0x196e3d785c28c3f 0xd1e1de834707c9) (w 0xfa21dec10b0af1 0x40c1de46758d4a 0xe4c38643bd8d5a 0x1662346c3e50d13))))) (q (q (q (q (w 0xda41b983e909f2 0x2de02b85cb016e 0x51c30f822902d1 0x187c11482ab051a) (w 0xf94303844682d3 0x15bc31480b686e7 0x52424540b78b86 0x15bc31c80b7083e)) (q (w 0x7c12e81bd0b8a 0x187c0b4825b055a 0x2de0b4825b0e5a 0x18ac0b4c659028d) (w 0x2da27cc2290917 0x2de30f82290916 0xa3403d8173028d 0x2dc12f8733055e))) (q (q (w 0x1dd205bc61f0452 0x17b423b448b8606 0x58420f461f8f6a 0x170c1b685c48d47) (w 0x1b1e02785848d5b 0x1b4e41188290b09 0x178a370c30b0561 0xa2c32046e38d72)) (q (w 0x5de0bb818c8517 0x1692320c6dd046d 0x33c07b46dd8206 0x1ba615d86e881ef) (w 0x1bce03d817306b9 0x4fc183c3070dc1 0x1cae41286f28dc3 0x19a202ec14300b9)))) (q (q (q (w 0x19a618887970cf2 0x16842bf804d0eb9 0x1cce12d805c8e63 0xa9439581350b89) (w 0x1cc2395c5ad003e 0xf0c0a381e7077a 0x183c32385c506e6 0x1bcc12e825b0542)) (q (w 0x16b400f872b0452 0x4b409a87308543 0x7c30786470b8a 0x1eda379c1010b5a) (w 0x1cae2f085df0bda 0xabc146825b028d 0xa8437982ad0452 0x7fc300864084b7))) (q (q (w 0xfb43fa87370a3a 0x1b82150c5c9080a 0x110422e86418856 0x17b435f843d04a6) (w 0x178c2cb861f0b0a 0x15bc33185f50bbe 0x17d42f0461f8b3a 0xa3c15481bd0c3e)) (q (w 0x16740a3820d0272 0x96c08087c100ba 0xa240f082a88273 0x1f0402e81470272) (w 0xc2c31a413984b6 0x11740b786408617 0x1afc1ea843d0882 0x177c2b786630bda)))))) (q (q (q (q (q (w 0x1cac2c285e10bc6 0xa2415481bd0bea 0x15b43398147041a 0x167612d87c100ba) (w 0x176c1b684ff0bb1 0x6f42e285cb06da 0x16740a382890552 0x198c0808139025e)) (q (w 0x96c3e0805d0ade 0x171c31f82a08273 0x1174215830a8543 0x172412982a10b06) (w 0x11042c882e5042a 0x101409a81bd087a 0xf5409985c90b8e 0xaa42b685f10be6))) (q (q (w 0x198c2e4805d0e5a 0x172c32d85c70ade 0x17612d81390266 0x17242e583d50b8d) (w 0x17411f825d0cb6 0x4e635685ca80bb 0x51a10ac1db055d 0x96c32182538f76)) (q (w 0x94a02ec05d0452 0x1f02129c6430452 0x177c0a383d5047e 0x40437142a18d72) (w 0x16142f681668617 0x1f3c0f081bd0d72 0x404399830b0542 0x117c203416784b6)))) (q (q (q (w 0x8fc23b85fb0cd6 0x17d2150c1910f82 0xa840a387cf03c2 0x1a4c2ff855b05c6) (w 0x17a42f285e1097a 0x40412d873302ce 0x11620b3c25b04a6 0x7fc19181490aaa)) (q (w 0x9743f683630476 0x16441f684050156 0x5242f741ff8b8e 0xdf40ff42a18576) (w 0x171402e816706d2 0x116433e83f683ff 0xd8c1b283230576 0x7fe0ff85ca85c7))) (q (q (w 0x8ec15d81490c05 0x166c055825d06ca 0x59c0ff83690bca 0x144c2bf405d80ba) (w 0x4d409681678b42 0x172412d825300ba 0x404408825480bb 0x2de2d6805d016e)) (q (w 0x13e20b4c22902d1 0x51a05bc05d016e 0x1e1c3e781ff8e66 0x17405b825383c6) (w 0x16b400f85c480bb 0x2de0b385c8803f 0x59e00f8135025a 0xdcc0f383c3016d))))) (q (q (q (q (w 0x9560a3828d055a 0x95212dc28d0d3d 0x59c114801f1082 0x1ccc351416780ba) (w 0x5a20b3c05d02ce 0x1740b388410de6 0x182c00c805e82d3 0x100401b81b90cb2)) (q (w 0x78c0b087cf028e 0x1740b3884102d2 0x8f404187128033 0x11b426280fc80bb) (w 0x17e0e282ff00ae 0x23c2c9837d0bed 0x23c2d6801900be 0x170c1b686b880bf))) (q (q (w 0x3a202fc05f0156 0x7143cc4167878e 0x15c28a87e482d3 0x170c1b282bb0c1e) (w 0x17c35c836906da 0x4542e0405f8b5a 0x39a02fc01900be 0x941e380e90522)) (q (w 0x48c05f40258046 0xd8c2e140bf810e 0x1722074c36906da 0x2ac1e4405f80be) (w 0x17bc0a48712847b 0x8f41b282bb0b8e 0x1ae41b4836d0b86 0x9562b68673000e)))) (q (q (q (w 0x3a41b282a100b9 0xda41b685c3015a 0x15b433980090d72 0x206212ac2550b8e) (w 0x40401e825d822a 0xf610482190436 0x8d2148c36d0e79 0x185c14842358f7e)) (q (w 0xdb41ea823f007a 0x183c28f86190b86 0x1c1c1ea42a18796 0x8e40a4823f07ea) (w 0x19cc202803d0e26 0x59c0a3403d8ada 0xaec1b28167871a 0x4040a4815907ea))) (q (q (w 0x2ac12e83cb0c32 0x2ac01e430b905a 0xf2c30c882d0542 0xa8608a85d0807b) (w 0x2fa01ec009007a 0xdb41ea823f004a 0x8ea1b9c0870b86 0x20b405280b30616)) (q (w 0xc2c02e80e88167 0x2cc11f825707aa 0x10142b6867306e6 0x29412e83cb0c32) (w 0xa8400c8101105a 0x95402f8019007a 0x147c0478290807b 0x3b2052c5c30c1e))))))))) (q (q (q (q (q (q (q (q (w 0x82410c821b05be 0x20b40038101046a 0x8fc05285c304ba 0x10142e1836d07aa) (w 0xeb2052c56d0ce6 0xfd415d83670646 0x2ac11f823b0292 0x6cc1fa40b3905a)) (q (w 0xd9422082bb037a 0x2cc1ea8369079e 0x148c33980a50156 0x12f4307856d0a92) (w 0xe4150882d080a 0xd60658031006a 0x3a415085f907a9 0x2403f80790102))) (q (q (w 0x17c00c803d006a 0xd62e585c904aa 0xcd415a833b0591 0x27415e85068073) (w 0xf639e83550142 0x187202fc6030ba1 0x17c2a3829f037a 0xe601c82d280bf)) (q (w 0x147c01e4079847a 0x1a4c1d983b10c1e 0x170c1b685c70056 0x170435485908057) (w 0x13ec2b685f10156 0xe408c82f7097a 0x73201ec02b000e 0x1e401e407f849e)))) (q (q (q (w 0x6401a802b000e 0xf62b082b88057 0x116438f82cb0409 0x183c28f832906aa) (w 0x1a41f6856d0aa6 0xec41d985c70012 0xdb411586930bfe 0xf2034c02b0b86)) (q (w 0x1aa42c88331071a 0x19cc2a982f705c6 0x15b42ff84fb0ab6 0x17042e383ed097a) (w 0xd400c8009015a 0x17a01ec02b00d2 0x1fec0a484d7047e 0xd94041805d0576))) (q (q (w 0x2b401e836901d2 0xac00c80690012 0x86424c402b806a 0xe201ac209043a) (w 0xca41d640398156 0x17e04082d2807b 0x1732034c3430a09 0x4544194079822a)) (q (w 0xac03cc07906da 0xe441640838032 0x95c13081668073 0x2ac01280bf0182) (w 0x9740418039010e 0xf2c00c882d0c32 0xe2012c02b0202 0x20b403c80ab00be))))) (q (q (q (q (w 0x960158019004a 0x1602015c3ed084d 0xe609085a3023a 0x165202fc32d0649) (w 0x1b440ae4079800a 0x2960e8843e8107 0x1262059c40d0e31 0xb441b040bf8d76)) (q (w 0x32e38786368183 0x16b2074c1a1089d 0x41c2bc411d80ae 0x91c28041218222) (w 0x16442bf81d1012a 0x4b4093812b0b82 0xc7c2cb415d8202 0x4342cb41679072))) (q (q (w 0x164a0d9c82d0b9e 0x16320e6c5a30206 0xb9c2934205821a 0x86620c82628413) (w 0x1fb210dc31707d1 0x41c102421d84ca 0x8561368214840b 0x169211ac3170d79)) (q (w 0x8f612e85cf020e 0x86a06bc0d701f1 0xe1431b421b826a 0x95e2df829e84ab) (w 0x1c920e6c2050399 0x4542e24205819e 0x49413c425d8b82 0x1a619e8068824b)))) (q (q (q (w 0x1642130c04f0afd 0x1d0c2d14263821e 0xaf641b85a68523 0x16e2164c1150bc5) (w 0x13ac1d34115822a 0x141403487a885a7 0x1d2c3f7871080d3 0xb8e1e885b285bf)) (q (w 0xc2e15f83f105e9 0x5aa18fc7430b41 0x13c407c4017802e 0xc9602780fc8647) (w 0x89200ac01500f1 0x1ba417940798292 0xddc1bd850a865b 0xd9e11182748677))) (q (q (w 0x16b21b9c30f1039 0xa6c11f81bd0ec6 0x12121bbc29d069e 0xfa21bdc2590bba) (w 0x81c3fd42ed85da 0xdf602b82f2840f 0xbe617c83b307ad 0x6521c6c0910001)) (q (w 0x1ac017800f02de 0x3f407d81b1035e 0x3e10984cf0976 0x1a82035c4630da9) (w 0xa720b7c6b1034a 0x3e281829f001e 0x65624f836d0dad 0x164a14ec49708a5)))))) (q (q (q (q (q (w 0x58420043c98216 0xf4619485fc879f 0x17021f8c51f06a9 0x51a1fbc5cb0942) (w 0x129c2e8419f833e 0x129c2da44078bbe 0x9ac244443f8b72 0x12942e044598a32)) (q (w 0x1bd428e445d8b92 0xafc37684df0852 0x7640a3446d87da 0xbc427183f28913) (w 0x6dc0da804b0292 0xfcc3ec82f0892f 0x14fc2a186730a2a 0x125a1f9c3ed084e))) (q (q (w 0xfce1f683f3030a 0x125e319839107ed 0x18cc1ed83e10e19 0x11b42e34497892e) (w 0xfdc1c385c30166 0x117424b863306d2 0x125e086866e88db 0x129e1e1812b07c9)) (q (w 0x1ea246c48d0901 0x18b4105447b88f6 0xcce3d48332898b 0x1a0435844e388c6) (w 0x13e6248844e89d7 0x13fe31b84170919 0x161c201844907e5 0x1a04231806b0902)))) (q (q (q (w 0xc6c02b85ad009e 0x18cc27f83e305ee 0xfce1fb845d08da 0x173a27fc74108a5) (w 0x1406317882d021a 0x324063801b0161 0x9cc01186250306 0x6e20c821903e2)) (q (w 0xf8c20482f70119 0xfcc20385d90b76 0xfdc22e846d0432 0xf94093859e8047) (w 0x3ec0c7843f019e 0x8641f980fd0812 0x2361fb845d08da 0x234058c6e70995))) (q (q (w 0x170c01183f3057e 0x8e23683f70d9e 0x10fc04a80b101f9 0x1f43d0862f0576) (w 0x1a2c243846304e6 0x106410c83f30046 0x8e1fb846d08ba 0x121c387817909fd)) (q (w 0x1a6367841900d2 0x114c0c782f70b6d 0x121c24a817904e6 0x86420c83f30d16) (w 0x11741fb802300d2 0x6c280402388da 0x11742368619047a 0x1314011810107ee))))) (q (q (q (q (w 0x117423680230202 0x117423684c48037 0x7ac22640238202 0x11b422c81470862) (w 0x186400d83f708ba 0x10ca034c0230a02 0x23621887ad08c6 0x105c046880f028d)) (q (w 0x186411e850100d2 0xfdc22e846d0046 0xf0c18f40238036 0x1b32034c7a1075e) (w 0xfdc31984630776 0x18cc034846d08ba 0x11b422e83f30046 0x143c2a886ea80d3))) (q (q (w 0xafc18582f50806 0x13aa058c32907da 0x1a42e380c780d6 0x11b422e83f70c66) (w 0xf8c17b82f08193 0x148426583af0c52 0xc5436c418381f6 0x2c406383e30b86)) (q (w 0x117431980690192 0x2c623683f707e6 0x2c424c831509c5 0x16841e1872107c6) (w 0x1a40638183019e 0x8c00d83f308da 0x6e22e83f70c66 0xd6a011c32906b5)))) (q (q (q (w 0x7142ba40698a3e 0x326212856e8163 0x9ce159874b0d19 0x1142185c01b0c1d) (w 0xd9c24343158822 0x5c0da435b8902 0x12940584017836e 0x18dc1cc82348163)) (q (w 0x1db21b3c72f046b 0xe6631b83bb081e 0x1fda139c12704e5 0x100c27e43f3845a) (w 0xfde227844b037a 0x18da203c051001d 0xafc1ac440f8dfe 0xf9c12a83e886b3))) (q (q (w 0x1066342801a8823 0x18ea212c1bd0ae9 0x6c2b544338ede 0x172c12485c0887f) (w 0x175408385aa88a3 0x504218838288a7 0x3ae075831c8707 0x177c2eb883f0b2d)) (q (w 0x15cc0958802863b 0xafc01144598e96 0x117619f83348047 0x392236c735090a) (w 0x1dec2f040e58722 0x127c2e243919012 0xa42271c5cb092b 0xc0c179429180ae))))))) (q (q (q (q (q (q (w 0xc3b784ec89d7 0xaba27ec1610f02 0x51a27fc13503c2 0x185412d85018452) (w 0x18fc07e450f826a 0x50c40a81168a33 0xfe61fc86da8a3b 0x149e0f6826d054d)) (q (w 0x4842d181050b01 0x14fe044801a8243 0xd3a293c12f0a4d 0x128c3c5434f894a) (w 0x9624f80248a87 0x14ba03fc4a100fd 0x129425b452f8946 0x151e24e8608896f))) (q (q (w 0x3aa1bbc4a506ed 0x12841fb40eb856a 0x962358024856b 0x1e8a1eac49d07a9) (w 0x128c35c425984b2 0x3ae15b80ea87ef 0xf92250c1bd0ecd 0x125400c44a5825a)) (q (w 0x127c2e544958bc6 0x162224ac019092a 0xac224fc58b093a 0x1e21dbc3b9076e) (w 0x119c1d14079811e 0xebc1f1849905ba 0x1e411b43a3863e 0x103c03e40798472)))) (q (q (q (w 0x1e401a83dd0776 0x4cc08083a3040e 0x6f42d68495025a 0x45c15484450892) (w 0xd629e882b028e 0xd8c267808f01f9 0xcfc17985170f02 0xbdc20086810576)) (q (w 0x17c432d847480f3 0x135c1b085190992 0xc003807908ba 0xc3c24c804508b6) (w 0xe0c30583e107be 0x8fc15287d50862 0x4b40998101006a 0x45c2018495026a))) (q (q (w 0x5402d40358a7a 0x58401b81b909fa 0x4d401a81e304a6 0x14740a34015892a) (w 0x54144828d0546 0x17a200ac49d0b92 0x16ac09a858b0a26 0xd624a812d002a)) (q (w 0x148431e82fd076d 0xd421c84a9019e 0xa5400a85ab0b16 0x4d409681010796) (w 0xe0a00ac019092a 0x1f3c0a381b902c2 0x6424f81e30cba 0x12c02b804f0af6))))) (q (q (q (q (w 0x5624a8135002a 0x18ac28040358cb2 0x16a200ac015006a 0x172a01ac5ab093a) (w 0x6401bc5c9093a 0x1f041ae4015802a 0x97c0a281410033 0x51a022c3ef002a)) (q (w 0xda43be8487102a 0x97c18185770696 0x4d400a82270202 0x81e12c814680f3) (w 0x1fa211bc3ef002a 0x8e60a1801504be 0x54129c25f00f5 0x16b421d81b08547))) (q (q (w 0xa8c0a4815907ea 0x12ec33982370286 0x1e43ba85170a22 0x16c40d84079857e) (w 0xa8c0a481590b5a 0x1dec3ba85170976 0x128c1f782070286 0x20543e34237802a)) (q (w 0x50c11b812f063a 0x97c0808079040e 0xfbc1a884a3002a 0x8a411c814680f3) (w 0x97c03c8207855e 0x16b2022c045002a 0x51c0d8807982b2 0x132c31c807b0292)))) (q (q (q (w 0x40400a825f01fa 0xa8c0e3807882b3 0x161c2cc809702b2 0x21042ef41599082) (w 0x540ac82270453 0x8a20acc1470946 0x128c0a38159026a 0xe8439d849882b3)) (q (w 0x97c09a812f101a 0x742004229802a 0xa8e3f187e1046f 0x96420982290c1a) (w 0x119438e84d50512 0x5412f81590286 0x5412f820706a2 0x128c2e24045808a))) (q (q (w 0x564113851882b3 0x5240d884e50c8e 0xaa42d681bd00f6 0x5141a8828d0f82) (w 0x97c02284190202 0xb541fc4045802a 0x121c3be807b00fa 0x5412f80e5070e)) (q (w 0x1160ac80450b86 0x39600a87cf04a5 0x5412f87c10239 0x39402b8078823b) (w 0xa8c12c40798472 0x51c2d6846509aa 0x5412f807900ae 0x7fa022c045023a)))))) (q (q (q (q (q (w 0x1e600a825f0f82 0x172208ec48f0f35 0x14541784045808a 0x97c0a2807a83ff) (w 0x8dc12c4207802a 0x97c11d814309aa 0x4740724227802a 0x39600a825f0caa)) (q (w 0x8e412c8019028d 0x39400cc01504be 0x6f402287dc81cb 0x7da08ec1490b5a) (w 0x8e408e82070a1e 0x5841138146823b 0x8e408e82078f82 0x476072801504be))) (q (q (w 0x1f3c1468841028d 0x54072811d0caa 0x394022801e81cb 0x81a03cc7cf00f2) (w 0x6411c801504be 0x394022801f00f2 0x7e04b85988033 0x62022c1350e09)) (q (w 0xc2a00ac0150112 0x2200cc05703fe 0x165a03cc0af015a 0x3b204bc82f0dba) (w 0xc606c80d50062 0x3562c882510b95 0x314061812f0051 0x1d340bd87568053)))) (q (q (q (w 0x14003805a8187 0x31616485d480b7 0x39a06cc4510b65 0x77c24440318062) (w 0x59c3a986d281cb 0x9e013807081cf 0x16942e7811b0b09 0x19ec24340398072)) (q (w 0x46e17f85c881db 0x476330831708b1 0x19e43cb831b01d5 0xd12075c5730f96) (w 0x81e1e184a70d0e 0x112a113c7470931 0xca423942298922 0x8e61328422846f))) (q (q (w 0x12211dc4050839 0x5f4032806700b2 0x190c14481470f2e 0xf0c33b81e109fe) (w 0x732024c3bf0776 0x1261e1804906ce 0x8540a382890d85 0xef409080658c86)) (q (w 0xa9a024c3c30092 0x7dc0a3828904ce 0x18da033c121077a 0x50c13686a5004e) (w 0x9e1df83bb0786 0x7ee15f80a303f5 0xefc128c70f0f95 0x18c42c342538c6e))))) (q (q (q (q (w 0x8ec2d542598afa 0x4142d485a7006a 0x15c090801504b2 0xc0c08285a8806b) (w 0x162c20281fa8477 0x8ec2be85870b12 0xd20fdc121002a 0x94c2e181fb0de2)) (q (w 0xa34377823f04e2 0x4842d6802700ce 0xd602483c3077a 0x12602881c70c61) (w 0x106a033c6110931 0x2da0e3c2d90892 0xf8c1f28061094a 0x167c289857c83f7))) (q (q (w 0x984413423b8b7a 0x94e00d849b099e 0x97e03082598202 0x8fc136c5750b81) (w 0x6c0de81c7090e 0x58423d86208547 0xadc23481410546 0x1722151c1f9028a)) (q (w 0x100c2b786630882 0x97c09382a306b6 0x40417b8141037a 0x6c0a282b708d2) (w 0x18a434a425f80c2 0xa8e2e1856f0aea 0xf8c24c825f07c9 0x7ee0fd81a3034a)))) (q (q (q (w 0x50416c87290f61 0xf94030832084bf 0x49c12942a787c6 0x11a407682a504ea) (w 0x4040a08145054e 0x7ec12f83e500c2 0x68c0d2849907c6 0x1c3c11f82a2824f)) (q (w 0x51423482b901da 0x1884190801b05ee 0x97c093801503f2 0x40424c81bd03f6) (w 0x6941f183e500c2 0x642d640618346 0xbdc03081d903d2 0x104c31b801987c6))) (q (q (w 0x75415e85ac80c3 0xfa4080856b0036 0xe9c2928651099e 0x71c20183c309c2) (w 0x640a083af00c2 0x1f42e140618652 0xeec31b82d500c2 0x18600c848d0032)) (q (w 0xb441f4810104d9 0x199c05583650c6e 0x3b611f801b04f6 0x3b415280cb07d1) (w 0x32e0308019037a 0x16b41d78057063d 0xaac08081d50786 0x3b60d180190196)))))))) (q (q (q (q (q (q (q (w 0x16b41ae82570521 0x6f412c81d706ce 0x32c1e183af0282 0x140c38783e90202) (w 0x6c31b87110936 0x51400c806101da 0x16d4088857c8033 0x3b602780f68197)) (q (w 0x108207bc6790e21 0xba4350412785ca 0xfb42e341a58f3e 0xbc1608506838f) (w 0xb2c1978327084e 0xfb41d582f5024e 0x150431482f10d2e 0xbe30785230ade))) (q (q (w 0xf22093c18105c1 0x15da0c0c58104e6 0x604086811104e6 0x126c0e184068303) (w 0x16002815e8387 0xfa20afc1c50a5d 0xe2409081010cd2 0x734055823d039a)) (q (w 0x50c0fe41f9802a 0x306060850483f7 0x1dda0fec28b028d 0x4ac07542538a1a) (w 0xd1c01f87c281d7 0xf9c2b98797040e 0x1a4433d42578786 0xbec285425987ca)))) (q (q (q (w 0xcec34985ff0762 0x97e307862705f2 0xeb2136c2ed07cd 0x148c06886b500da) (w 0x5040bb406d8c1e 0x9d619583ac82ef 0x9ee0b7840d07f5 0x1f5a148c2170c89)) (q (w 0xe3419d411f823e 0xa9e09986748547 0xf3a15ec24b07a9 0x18a400a85af0f26) (w 0x54025801b0ade 0x58400e837a8593 0x7600a85af079e 0x164c16ac10b0649))) (q (q (w 0x1e0424d80ab099e 0x7420f81e50b02 0xc0038713011e 0xb240dc84ed033a) (w 0x16bc0b0801b0106 0x6040b34003802a 0x1e0435b80ab03f2 0x160404784330036)) (q (w 0x6d4061841f03ca 0x542d781610006 0x5840568780800f 0x160412984ea803b) (w 0x7400480590107 0x8ac003846b0c46 0x188420183ef0036 0x12c21983cf0576))))) (q (q (q (q (w 0xc0da81bd0c76 0x1e00a85af02c2 0x3940eb80830ba5 0x1d943228217028e) (w 0x30c02581bd000e 0xaec001863b036a 0x6c31083cf0806 0xe00a85af02c2)) (q (w 0xc92003c3c307c9 0x1932004c04f065a 0x172200ec3b10766 0x30e044808382b2) (w 0x9541bf40e589c6 0x18dc3444159898a 0x6a0dac2b3098a 0x40c2d040e581ca))) (q (q (w 0x75e1d783c3063e 0xbc428884f30fe9 0x15fc2c880510132 0x1c3417b831b0726) (w 0x5642e184c507ce 0x1bec0f9829c83f3 0x15fc02881d6842f 0x1a9416e8591042e)) (q (w 0x7e41df863707b6 0x16cc2e58037098a 0xb4a0ebc01b002a 0x1f402885c30652) (w 0xf6c3cb82d10afe 0xbdc1d783bb0c6e 0xbc4273873c83f3 0x1442e185910132)))) (q (q (q (w 0x15fc1b483870736 0xbdc0fc825907ca 0x542d981d70e7e 0xb7411440518036) (w 0x80c10081888133 0x8cc118814b02a2 0x14602880e483af 0xcdc18380210561)) (q (w 0xa0c06e80df0076 0x13dc04280cd00de 0x90c09f84c10312 0x61c00d82950d36) (w 0x8940a8814b0992 0x132c25f84c70986 0x86026809501fa 0x12d4010822d03ad))) (q (q (w 0x13407e82250992 0x16842bf876b012a 0x4cc09681350b22 0x542d980e50b92) (w 0x8602881010036 0x3f426484b503ad 0x15fc2e5804d0496 0x4cc09a853f0b22)) (q (w 0x144080801b01ca 0x542d940218042 0x1642037c01b0077 0x8404a80e50266) (w 0x86028806f0036 0x540ac82a7031d 0x2542c840518036 0x2163de836280df)))))) (q (q (q (q (q (w 0x50441581250cb1 0x3360448015028a 0x37600d808909c5 0xab4154813304f1) (w 0x22406fc01b002a 0x170a072c0dd0036 0xda42c886790a36 0x110c08083e300ae)) (q (w 0x45c24886c3055a 0x10bc06e801b01ca 0x19c2072c01b0ac6 0xaa415680df07be) (w 0x6c04481170892 0x3fa092c0dd01ca 0x209c278810100a2 0x15c0d784e50c8e))) (q (q (w 0x3741e183bf0042 0x394092844f037a 0x1394323882680a3 0x4b402b81af01ff) (w 0x6f402883e70202 0x840728125089e 0x6c39680dd0036 0x15c278818280a3)) (q (w 0x5fc157810107c2 0x37408b8493089e 0x6c147805103de 0xaa40bf811681bb) (w 0x37400d805103de 0x13c43b583a480a3 0xff2010c0510042 0x14404140dd82ca)))) (q (q (q (w 0xaac1ee849881cb 0x7dc030847f08f2 0x5406e841500ea 0xe5c03040dd8036) (w 0x5e403a81f700ce 0xb8a030c01b054a 0x37403082ab0202 0x6ac02881bd002a)) (q (w 0x18600d80e50f8a 0x79c0f685390555 0x6c0728061026a 0x40402b802080c3) (w 0x184156812d026a 0x18602880830036 0x4d439f880504b1 0x134082802080cf))) (q (q (w 0x18414785a10afe 0x19c00d40218036 0x14401b80e50042 0x7cc18d826c8043) (w 0xaa43c280de809b 0x138c00d80210b5a 0x16cc03780d680a3 0x52400d801509e2)) (q (w 0x14411184990342 0x4cc08082a9047e 0x842d682ad025a 0x13e2028c4e30036) (w 0x14400d82ad07be 0xda028c03709c6 0x842d6805103c6 0x1cf42e140518036))))) (q (q (q (q (w 0x51a030c369070e 0x132427980610e92 0x36c06783bd01f2 0x1bc0f081d50fe2) (w 0x842d680510f8a 0x4b42d040618036 0x1840a382690556 0x16b402881d50fe2)) (q (w 0x8ea030c01b0042 0x51c13482ab025a 0x7840ea87f1002a 0x842d680510112) (w 0x22404180610036 0x6a030c01b00a2 0x2da03ac0510186 0x4b402881350112))) (q (q (w 0x6c03082ad00ea 0x186027848a80a3 0x4d42bf85c90b8e 0x842d681db0f2a) (w 0x20c144828d028e 0x18a400d80510112 0x76c3b440758996 0x144144828d028e)) (q (w 0x2de01085ad0036 0x40405b80750649 0x4cc03781350afe 0x842d681db0f2a) (w 0x20c144828d028e 0x14400a85b30112 0x123c34540758036 0x20c03a85c3070e)))) (q (q (q (w 0xa2414681470112 0x153203ac01b00a2 0x684027814900de 0x164422681010496) (w 0x1ff40bb82af0afe 0x138c2e58785008a 0x51c0ed8075006e 0x14414682890b66)) (q (w 0x6c01085ad002a 0x122010c3590037 0xd9c09040378606 0x1332022c23d039a) (w 0x7841ce40498036 0x161c08885d080a3 0x20e00d860e80eb 0x15da05bc01b0d6d))) (q (q (w 0x9d2061c111021a 0x18142e340d781a2 0x6c14f40dd8b92 0x39600d83d681bf) (w 0x197a08bc01b0535 0x6c34941258036 0x52e00d8612827f 0x17ea0a8c01b0979)) (q (w 0x6c24d41658036 0x60e00d856c82ff 0x15ba0c7c01b0ad5 0x6c35a41af8036) (w 0x79e00d857083af 0x180a0f6c01b0bfd 0x6c3bb41ef8036 0x7e600d850883ef))))))) (q (q (q (q (q (q (w 0x1aca10bc01b0959 0x6c2b342238036 0x8b600d855e844b 0x11c2118c01b0ef1) (w 0x6c27742438036 0x94e00d84768497 0xbe20aec01b02b9 0x6c00742558036)) (q (w 0x96600d83d0801f 0x1e9a136c01b0ae9 0x6c06442758036 0xa0e00d84dc8193) (w 0x1b9214dc01b0ac9 0x6c052429d8036 0x8de00d8236814b 0x70a14fc01b0849))) (q (q (w 0x6c01741c38036 0x5a600d8168805f 0x1b212fc01b04bd 0x6c08f406d8036) (w 0x6e00d8534823f 0x874055838f0109 0x60a042c2650c92 0x16fc13640ab896a)) (q (w 0x6bc1f682c6843b 0xaa61998504854b 0x1ba0f7c1ef0b8d 0x10143db42b18266) (w 0xb1e0c685ac8567 0x20a0bbc17b02ed 0xaec1aa817b8a3e 0xb262e183690802)))) (q (q (q (w 0x5de16e81770835 0x11542ab851f09bd 0x116c19485c7038e 0x147c194877e85a7) (w 0x20842d942e18106 0x60c33982e38b8e 0x106c2d6814300f6 0x120c20182dd02ee)) (q (w 0x170c1b482c905a6 0x170c1b482e08287 0x5dc0f385ba82ef 0x7a0bbc5c306d2) (w 0x994194835703ce 0xda4041851f02ee 0x50c3d583fd0b86 0x50e1848304803f))) (q (q (w 0x17220bbc4350f59 0x12640d085ad0162 0x4fc0de827d075e 0xda42e2826d053a) (w 0xa540d9847d047e 0x68600f838f070e 0x9a43c78177028d 0x170415c813f04de)) (q (w 0xe041c583690b8a 0x7c1c381a108fa 0x59c12d869c82ef 0xe3c0bb81010366) (w 0x2e20bbc01f070e 0x6cc15582af0e4e 0xe1c1c7838b0202 0x17241fb85c48173))))) (q (q (q (q (w 0x2e41c383690343 0x4fa05cc01f02ee 0xaaa0bbc5c50f1e 0x96e0d081010e5a) (w 0x1eac12d81b30341 0xe1c05c83fd082a 0x7e1b4801f071e 0x15f205cc3bf073d)) (q (w 0x147c39e425b86ce 0x34c01e426f8106 0x4fc165801d0956 0x9bc04e80a10232) (w 0x1d6a01ec0830a46 0x27614782ab0252 0xf0c08cc1030b3d 0xa562c7810f0b72))) (q (q (w 0x424082825b0b71 0x16e212dc2950213 0x96c2cf83c30226 0x45404e85b48593) (w 0xf0c164857d013b 0x40414a825b0b3e 0xd9c080809c822b 0x274084859e813b)) (q (w 0x27408c858e813b 0x81c22382ac8213 0x16e42da8573051e 0x163c084810f021a) (w 0x27608a8101013a 0xaac35280bb0f21 0xa3c2c785b907ca 0x404065810b0226)))) (q (q (q (w 0x2ee04e857d022a 0x15f405d81050b3d 0x15c14d409d813a 0x32e0ff80828177) (w 0x4262e2878f03f1 0x1c8a08ac2f70329 0x1ab40b241198632 0x59608084c50b96)) (q (w 0x1c040cac1eb0c31 0xc4c0f5844e83ff 0x11a415c87ad0072 0x40432c8431028a) (w 0x10c43d6823c8073 0x116c08084c50cb2 0x10c426281ff02ca 0x12620b2c1010cb2))) (q (q (w 0xa4c16e82d70452 0x51430384310f5a 0x2e404c82b883ff 0x94a04cc5eb0686) (w 0x12640d1844d0806 0x181c0ff84530132 0x10c40a2816506d2 0x8f204cc1010cb2)) (q (w 0x4040ac828d0526 0x26408081588173 0xfc039803082cb 0x12641a6878d047a) (w 0xf1411e403f8202 0x182c3808039007e 0x196401cc431032a 0x40404c80b902ca)))))) (q (q (q (q (q (w 0x4040ac8038807f 0x28c1b6826e8073 0x192c01c85c3018a 0x8ac0808659007e) (w 0x40432c866d036a 0x206c08a4039807e 0x114c32582490eb2 0xa4c0808431036a)) (q (w 0x170c01f828d0cda 0xe611580390172 0x404230864f0e7d 0xe4044823c807f) (w 0x23420b811880e7 0x1cc30c808d8862 0xe401f80390112 0x1a0411387a08073))) (q (q (w 0x10c41e1849908c6 0x7b42e2403f8526 0xda411382f700e7 0xaa204cc4310072) (w 0xa0c2e340b98e1e 0x2e617b80b90b86 0x5043cf81d90151 0x100c17185ac822b)) (q (w 0x113c225867303b2 0x26408a80b90306 0x10c4115849908c6 0xf1a08cc03f0526) (w 0x59608c84310ee6 0x18a404686c705e1 0xbdc1d781af03f2 0x46401f803902ca)))) (q (q (q (w 0x1bda046c1ff007f 0x46621883c70dfe 0x36415a82f70035 0x14aa0b2c22b0b82) (w 0x9cc17b85c50272 0x170406c8591056a 0x33401c822b046e 0x46424c803f08b6)) (q (w 0x6561a884310526 0x170c1b082bb02c9 0x2340668039032a 0x514234833f08b6) (w 0xa4c08c8499007e 0x23601f85cb0862 0x6f42e5854f0b81 0xe4066808d0706))) (q (q (w 0x82424c403f807e 0x1c040a284690572 0x1ab4116408d8862 0x172c2e185a10b8a) (w 0x126419e808c819b 0x2d4066804306c6 0x20ac13c8133017a 0x22414681e90cb2)) (q (w 0x10c40a081450456 0xf641b14043807e 0x113c17b81088113 0x10c409d81eb011b) (w 0x2d6021803f0072 0x22616281270111 0x23c2d080ed0afd 0x113417b86810112))))) (q (q (q (q (w 0x643858383089e 0xe421880b50712 0x8ac0a28277007e 0x5da00cc0430282) (w 0x1cc2044c5cb0d5a 0xfc01c817f099e 0xe404481310b5a 0x552044c019007e)) (q (w 0x170c3c081490156 0x10c40ec875f02c6 0x8ac06c80890032 0x8742e040198086) (w 0x6a044c22b037a 0x52420080ab8576 0x4243858136816b 0x10c4044844f05ee))) (q (q (w 0x10c00c803f0072 0x85c0ac85c28033 0xbdc2018109016a 0x2241c1844f089a) (w 0xfc02180190862 0x2262c885cb0072 0x3640da829f0119 0xe4218822b0b82)) (q (w 0x22400c8043007e 0x82404c80b88033 0x6408a82b7061e 0x226218844f0456) (w 0x156429d83f30671 0x90412284c10966 0xeec33d80be811b 0x47c15c85c508c6)))) (q (q (q (w 0x113c13e82f70112 0x23414f829d0e02 0x71c0c186730aa6 0x4542e085a10b8e) (w 0x8ac21c801908d6 0xfc01c84310322 0x7043ff40198086 0xfe07386188073)) (q (w 0x5e40a387530b21 0x40414782ad0556 0x4a42bf4043821e 0x1712021c1130086) (w 0x40c2c840898786 0x43c04440998b42 0x10c2cb40898132 0x2641e181b30112))) (q (w 0x13d41ff81548113 0x1c42e1817f047e 0xb6416882db01ee 0x18dc35282a7006a) (w 0x22408081450cb2 0x27436983bf0776 0x1ac121002a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,127005874454574),(2,100617059221639),(3,123709554950301),(4,100955858448327420332474385),(7,15975173128199684227086),(10,1581239),(11,8486322025807343861928),(12,16174653495),(13,655430),(14,213311766110280),(15,136905305563302),(16,56630755123222),(17,188023401275414),(18,1035928528602734689),(19,8302030234801161896089),(20,4381495708741934918596408827347078),(21,24294252586),(23,6912966670),(24,8117414157133615890578),(25,6494024117452704669832),(26,995390635874844705),(27,4169428079252425007121),(28,487304290122605574295806762269036482232358),(29,1581110),(30,4464548963385917104160),(31,123157450194977),(32,66498483964537087903039633),(33,106113408966689),(34,12886179873),(35,544755279439118145865691332752),(36,3154378778),(38,1085491218207735953),(40,9187347839653445312657),(45,9866182799),(46,116010759012502),(47,3210107309380807507974),(48,1504264404861640721),(49,435806883542358030672054009992),(50,1013416030775804057),(51,136904298733713),(52,1932092074401251350),(53,1121528813870317781),(54,262163),(55,10200997911),(57,123151208546336),(58,1035933477075992609),(60,118209782145162),(61,101167352152230),(62,118761685942470),(63,11806461178465904492561),(65,428),(66,136903627563161),(68,14832304161),(69,544757697290793403921059741836),(70,61484056204829929571723992932211417132),(75,123155772538913),(77,213858702778378),(78,12214255649),(79,1288059732145324039),(82,1657386792527601681),(84,9187564043223361241256),(85,1630288),(88,508942495779250208),(89,1121528813870325974),(91,2147663889),(93,3154329622),(96,1035946675981140177),(97,83572547919905),(98,1117015865776078881),(99,9187564045975429062872),(100,884778),(101,655374),(106,136349642924089),(107,23220379667),(108,136352328237113),(110,13208949747138566045766),(111,1441187618644951072),(112,66801121396443998319747208),(113,127007955665039),(114,1585320401323032608),(116,1085481871218172070),(117,123709487816849),(127,166586480853006),(138,9187564045975428710573),(139,1441187618913452064),(141,16106922065),(142,1121520013012082833),(144,105563586428961),(146,2147663886),(156,136354475982937),(159,53332488683552),(161,34155733450810477121011761),(165,30790016974870),(166,22414934063),(167,13208413748962376736809),(168,413),(174,1013398437381414967),(175,279805884528870633537433624608),(179,123155504037921),(180,36574175444396339576037408),(183,1121528813870252205),(189,343),(191,432),(192,8892344059007815778337),(193,420),(196,1918673076490464280582),(198,96768768704678),(199,416),(206,98967926169768),(207,103915929821352),(208,131956428439584),(210,1121528813870227632),(211,1121528813870096557),(212,274748167525040156),(214,11142297321521979711530),(215,424),(217,123158188458017),(225,35737282281489),(227,1884259),(230,105563586494497),(233,33851841631294956146851856),(235,2147696662),(243,6912933975),(246,53332220182560),(247,15435612198),(250,7084382987553988771984),(251,1657386792259026961),(252,53332488618016),(253,1080969475833340048),(254,7121253956603356643485),(258,157233853997081),(261,123709555277984),(264,134702590951592),(266,869290946692645017),(268,1121528812863414441),(269,1013428676904624273),(273,573454),(274,35738154827808),(280,3154378774),(282,123709890437265),(284,1121530462734835865),(285,1080963976597209142),(289,13873068568094002020408),(293,53331682893838),(296,1013428127350202528),(297,66527433523256),(298,193520556679200),(299,8855450568661574852753),(300,6174728218),(302,15033958433),(303,224306881888281),(304,1179663),(305,10201341985),(310,35737886392352),(311,5906292758),(313,132506251927705),(314,802858),(317,1121528813870301357),(322,274747617769226268),(323,106115557032093),(325,869290946961080477),(328,8523229028602338467990),(333,1745010702),(334,35738154893344),(336,1035933474257379361),(337,29319734988387194905903110),(338,7248601130),(339,1013424279059439769),(344,1013416029835419671),(345,1612355194636263462),(350,4464621029226359218201),(353,1121523315238314134),(354,1040450275608019079),(355,96768567328814),(362,157231840673809),(367,1040455223813529757),(368,5906292791),(389,3506368),(394,1085494517749383337),(400,131955691233424),(401,157240632016918),(402,157232310435857),(408,118211795427475),(423,11806425149670160719904),(426,188022394642502),(429,75264192533143952200892568),(435,15100747921),(439,869296444452176025),(441,1121528813870391501),(443,96722588789153246367678496),(444,1585333595798052896),(445,1121515066753458342),(446,183623811121199),(456,131956428898385),(458,136903761952921),(460,1085494518890602672),(468,12766687180663011598369),(478,85772108693537),(487,127006882062511),(489,792729753228730503),(504,235851150450758),(507,62128917250080),(509,127558852722897),(516,1288077325875019790),(520,123709488234656),(534,1639509283484483660),(539,11806425149669892284448),(542,13577348635934797389872),(543,3408064),(555,1085491220019650705),(566,136903359135890),(567,123705595469969),(587,1288077326546231321),(592,96218407903247),(594,1013430876934512797),(595,123709554925713),(597,213856219643910),(599,1697298636805591089158),(600,216057524879400),(602,3449143),(603,34155991687204313848217632),(604,1121523315305357481),(605,3547439),(610,132506252411040),(615,3547423),(616,1918659564040838266886),(617,3186987),(620,132507057422504),(628,1121528264047395029),(629,1504264402646474766),(632,1277979),(633,3449175),(634,3547447),(639,1013416031379906705),(641,3547457),(643,3099395317538511470598),(650,3514703),(655,3514711),(657,3514715),(659,869298093518168209),(664,1396163716999209010),(667,3416427),(673,1585329197751664672),(675,544997684231667760),(677,13577312604388260847663),(679,544971292731113504),(681,3449203),(686,1585320401054597185),(692,23690084366),(697,123708816728209),(768,3481959),(780,123158188392481),(781,127000640020519),(786,1121523864993988761),(787,3514721),(788,3481935),(795,15101305032),(799,14362542103),(801,106114617548960),(803,3514655),(806,213310893555784),(808,3416411),(809,1121528813467664568),(811,1035911484024561697),(816,1121520016233332893),(817,3481969),(818,132502963200105),(825,3449191),(827,869298093920878737),(828,123709622509772),(829,136904298930380),(831,106115020226720),(833,123709555318944),(839,1121520017039089872),(840,1013430876196315281),(844,1121520016703504534),(847,869298093786661009),(848,1121528813870252208),(851,132502963167313),(853,23220944993),(855,1585329197751697440),(864,106114684551225),(866,1288055334098911249),(868,1540287703315832914),(869,1288077325875019802),(871,136904701575337),(873,123155772473377),(874,1121530463808970968),(879,157232310468625),(892,224851335962634),(894,136904701567177),(897,183624683593798),(900,198465338834984),(903,14430118089),(904,127008090284233),(905,100616455241874),(906,132505379938449),(907,136903762043084),(909,75264155639668449299849369),(910,136904768413877),(912,12684951709),(919,123709823328401),(924,1121523315305160857),(933,123709890822301),(935,869287647553724561),(936,106115020095641),(937,106115020071065),(938,28723388481),(946,1040432681274695830),(949,131951059410991),(952,136905372786854),(958,136903694672053),(959,1540279456911474743),(961,1035945574924869696),(962,12416573609),(963,1117025214175502509),(964,833262149740863630),(967,15033663581),(968,8301958174457740894356),(974,1013428677642551441),(978,1121526065158389941),(987,196819561537574),(996,157233317101590),(997,1013428127618662560),(998,157233317150742),(1001,792729752825946256),(1007,74962293209700666021634215),(1011,16322417233370934451429382),(1017,1841985993033531402),(1018,1540297598852866070),(1020,136903225057464),(1029,12322825909438941159438),(1033,1121528813870317752),(1035,490925897978019868),(1038,1121528813870252237),(1039,10469777441),(1043,157240632016910),(1050,157240632139808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386916,get4 s2386916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9c16d836f01c1 0xd409080890202 0x18dc15386d307b6 0x22436983bf0242) (w 0x9c11a8088804f 0x5c410981a8804f 0x10dc1a7815f0336 0x14cc28182ff0a96)) (q (w 0xd62a1852d0cc6 0x1b52038c36904dd 0x77c0ec88130422 0x266367835a8113) (w 0xbc205ac249022d 0x8fc03d40b98606 0x160578004817b 0x1892057c14303f1))) (q (q (w 0x2c42e040bf84ca 0x1a404140b18b92 0x33605d85ac80d3 0x133c06f84a101f9) (w 0x34c07d40e18a06 0x2443f940d380a6 0x49406886f881cf 0x97c06980e701f2)) (q (w 0x133c2e785930366 0x44413640e782fe 0x42c2c040ed83a2 0x2ba061c0c30b26) (w 0x73c0d483b50532 0x1a4433c40af8396 0x40e02b800e81ef 0x141a084c1c502fe)))) (q (q (q (w 0xe9c1d6802d0e06 0xca41b8836b0446 0x1460978050821f 0xbec069809b0039) (w 0x20c0f6813f0c8e 0x74166801a822f 0x14541854119879a 0xbdc065411f86fa)) (q (w 0x4a61d78258824f 0x482098c3d30319 0x15fa099c6190302 0x16b404186470d8a) (w 0x10840cb84ae826f 0x794074413b884e 0x125c2c840e982c2 0x171c31f80228287))) (q (q (w 0x55615f8222828b 0xc520acc2910ec9 0xecc151415f83e2 0x15a407240938126) (w 0x133c06980fd0126 0x145c178409385fe 0x72049c2ff0126 0xbc400682cd0956)) (q (w 0x3606980d105de 0x3963268375027d 0x26c08b83750c99 0x26e041864701a6) (w 0x3f61f4870f0e95 0xc4418b86790415 0x6320b1c1010822 0x76c15781750516))))) (q (q (q (q (w 0x151c2c34165850e 0x1f2c02382f705be 0x9a4110858b0f22 0x76c0f181470b12) (w 0x59415682ab037a 0x1644080828b0216 0x98c2e28163077a 0x98c07585c4808f)) (q (w 0x59431b809682cb 0x5d61c2821a82e3 0x4040b880f707c9 0x25e0b2809702ea) (w 0x4043a583c104a1 0x3de04b8167077a 0xf9c17b80570195 0x16b404b816701ee))) (q (q (w 0xf92023c101008e 0xf9204bc38901fa 0x11c04b8389004e 0x1d3c02340278202) (w 0x1a7c0a340f78202 0x3f602381010a4e 0x3f414680f7028d 0x99c155828901ef)) (q (w 0x11e080804701ee 0x1b4c02180270b89 0x177a013c027008e 0x5e40ce40478542) (w 0x15fa07bc1b90376 0x9c2e081630222 0x102013c02704ba 0xcc41b182b90102)))) (q (q (q (w 0x1c6a020c0a7010e 0x9c4409408184ca 0x7b43538252810f 0x3f606881d6814f) (w 0xfc20b1c2bb079d 0x55201ec755007a 0xbec364805f00a6 0x28427986290e06)) (q (w 0x60c0d7813f03da 0x15fa010c2bf0042 0xf42e94053864a 0x3bc09483ea807b) (w 0x4041aa806906d2 0x17e19480830a3e 0x1d92034c4f10f91 0x3be0b0815901ee))) (q (q (w 0xbdc18080e90afd 0x3ba074c5c50036 0x75c07d808f0096 0x3a207dc0830c8e) (w 0x15428340e982c6 0x26c053812506ea 0x172c1368379037a 0x3442d9825501b2)) (q (w 0x34c31385c50b82 0x26a053c0830c8e 0x9542e585b306f2 0x75c04dc0830c4e) (w 0x97407480a70b8a 0x6240088222814f 0x10c40a380c9041a 0x4622783150852)))))) (q (q (q (q (q (w 0xbc40de81c105ee 0x1f342e080d1001e 0x20c28a86470092 0x5fc05385ad00ae) (w 0x26c2e240a784ba 0x35407a80e08137 0x13c415d82730446 0x5fc0b080fb079e)) (q (w 0x38607585c28193 0x164405b87f50afe 0x15fa074c27300de 0xc8c36f806f0e5e) (w 0x6f41cc80e909e2 0x191c06485b30a9e 0x3262e580830a3e 0x15fc0de831b0021))) (q (q (w 0x70c00781c101a2 0x16b402b80490462 0x29c2e0817f0192 0x461b3806e801f) (w 0x147c1d783690751 0x20c1f383e90ca2 0x170c099831b087e 0x29c0078101004e)) (q (w 0x16e02d8712801f 0x3ea053c3670afd 0x191c28a85ad001a 0xfdc041816903f2) (w 0x172c2e285c905fe 0x12407d85ac8193 0x32600780c88093 0xa740a58201015d)))) (q (q (q (w 0x17241ba854f0136 0x172c2d980d90b8a 0xd0401840af8342 0xd8c3888041066a) (w 0x3c05740318246 0x93440b40418192 0x1524076807f014a 0x4ac12b407f82a2)) (q (w 0x13c4067807f0afe 0xddc024827d0b92 0x172c2e4817f0a06 0xc8a024c041001e) (w 0x164403787f501c2 0x2962bf807f86ce 0x20c07686470a3e 0x172c2d980d90b92))) (q (q (w 0x3e00780410092 0xd9c2c8404184ba 0x43402080498afe 0x3e2e0800f0222) (w 0x1060b0805b01dd 0x17202dc2ff02d1 0x4242f040af86be 0x13c40580b68193)) (q (w 0x33e04185150afe 0x1512068c6ab0b89 0x10b4036800b0956 0x71c12a80d3004a) (w 0x14a42e585c50b66 0x2e041864702a2 0x2a002c0050049 0x10e4007843f0a6e))))) (q (q (q (q (w 0x20c29180d08017 0x52c0c98284804b 0x153c05a802b029e 0x3642e381c70136) (w 0x54427d822b0b96 0x10fc29b81830ce6 0x9601280db001e 0x16c2e4400b8016)) (q (w 0xdb41fb803c8057 0xac2d6403d8b86 0x3c2e5803d000a 0x942d940058016) (w 0x209a002c5c5000a 0xd9c2bf8273009e 0x1082005c0830c8e 0x6343ef80258852))) (q (q (w 0x1bc05b81d28057 0x9fc01585b3029e 0x60c33984390b42 0x3541368199037a) (w 0x83c0a5403d8356 0x16cc0a7806f0352 0x1e1c01e80db0056 0x71c2e381830ce6)) (q (w 0x3541368199037a 0x38441a403d8016 0x16b40e1857f0286 0x20c323800b007a) (w 0x16b43c3802a8017 0x6f41b3857f0386 0xa7411280d901aa 0x142e581c70016)))) (q (q (q (w 0x2e007843f0a6e 0x89406a81d1014d 0x70c3f3402b853a 0xd9c21e857f0856) (w 0x924126824f052e 0xac0a8854901aa 0x136c03f81568057 0x73c22f857f0962)) (q (w 0x9b412180ed0396 0x374009802b0162 0x171c2e481c70566 0x156c00585cb000a) (w 0x20c28f864702a2 0x1600781830ce6 0x1702005c3890b85 0x343574005800a))) (q (q (w 0x74425b401385fe 0x284087402b861a 0x79c15f80d70046 0x20c291851f0a2a) (w 0x3140078047007b 0x11e00280270b86 0x8c02f80f3024d 0x147c2e185e7057e)) (q (w 0x195a027c0270106 0x41c03a85a708de 0xf40078005008e 0x11c02780270b86) (w 0x170a023c00f000a 0x11c2e885d5007a 0x160078005004e 0xf638b806b0571))))))) (q (q (q (q (q (q (w 0x15c04580ff0361 0x76405f85ad027a 0x1e940a38115034e 0xb9c17581bd02e6) (w 0xadc0d2881d085e 0x52420686fd007a 0x7d201ec0050ee2 0x2cc35088130112)) (q (w 0xf420683fb04f6 0x1c74054403d800a 0x1a840af814703ca 0x1aa023c40d02de) (w 0x11c38a83fb0702 0xf6002803d081a 0x7b2023c0ab00f9 0x118c023404f819e))) (q (q (w 0x15fa02dc005090a 0x170c02d823f0056 0xae2e48403009e 0x118c023804f0b85) (w 0xe442e2802b0902 0x1ca015c005007a 0xe44015804786d2 0xf408d402b807a)) (q (w 0x3dc03d404f8b8a 0x16e3be816101c6 0xd8a02fc161003d 0x1004057805900f2) (w 0x1660b0807b01ee 0x17242c880930069 0x15c040824b00ae 0x1df402c85ad0b8a)))) (q (q (q (w 0x17240e28102806b 0x17141b4855d0a66 0xd601a805f0b5a 0x14540f6835306f9) (w 0x170c04186470f9a 0x17c02d406b8192 0xd601a806b0b5a 0x23c04a80310b21)) (q (w 0x1e3c00680f90e42 0x7e43238515075e 0x362d981a10106 0x5040ad81dd0319) (w 0xac0278035001a 0x16b2006c03d000a 0x17242e2800d0212 0x360278047007a))) (q (q (w 0x17242d980130d95 0x145432381510a52 0x170c2e281ed0106 0x140278035001a) (w 0x37a006c02b007a 0x27a009c245039e 0xb040a6402b80aa 0x151426984ab0316)) (q (w 0x34c210842d032e 0x145413a853704aa 0x10fc03685290c8e 0x171c0e381510106) (w 0x12aa018c00d0872 0x464160806d01a6 0x7b400d81f90c8e 0x6e2e3811b0106))))) (q (q (q (q (w 0x362e28031001a 0xf9425282b10645 0x292018c7110c6e 0x164403785cb05aa) (w 0x147c32380310712 0x1c425340358106 0x28c19183250afe 0x20c32380350b86)) (q (w 0xc201ac0150b66 0x4742bf4031870e 0x28c191812d064a 0x20c32380310b86) (w 0xc600a85b3006a 0x15fc12f80510b21 0x3f419285ad0002 0x20c32380d30462))) (q (q (w 0xa403b846c8003 0x9c425c8363058a 0x170c2c883690586 0x23c0518095022e) (w 0xc42e2802b0002 0x51a000c0830c8e 0x4bc10a86430ea2 0x12ac00e80e48053)) (q (w 0xac069809b01fa 0x172c2e2837904aa 0x20c29486470002 0xec018801502a2) (w 0x75401f81468003 0x40415781db03c2 0x98c014857e803b 0xa600085c50226)))) (q (q (q (w 0x15c2e2811b0195 0xc401485ac8063 0x7dc30d84ea8053 0xc63b5857f0362) (w 0x147c3fa80b90091 0x27405180830a2a 0x401385c3002a 0x172c02b85c90052)) (q (w 0xc601885c8806b 0x12ec018811d09e1 0x20c0bf85490a2a 0x15c01a80bb02a2) (w 0x5404e80a30202 0xa400080270b86 0x8543a981fc8063 0x42c08285910b42))) (q (q (w 0x13c412c40358202 0xda41f284a7075e 0x16b401a857f04de 0x28c08080290062) (w 0x9c2e18015013a 0x21c09c40298002 0xb8404e403186d2 0x98c01885c3002a)) (q (w 0x401380290b8a 0x9bc1b484c48063 0x5404e80a30202 0x9c2e180290062) (w 0x10c40f40018002 0xc633282a48053 0x19fc3c2819f002d 0x540f1801d055a)))))) (q (q (q (q (q (w 0x171200bc1010002 0x171401480010036 0xbc1e682f08037 0x14542e28057022e) (w 0x542e385b30106 0x640c6401d8002 0x100c012844c8053 0x78c01481490f6e)) (q (w 0x16cc2e3801d0b5a 0x63c29b81830ce6 0x40e3801b002a 0x61401887b6803b) (w 0x78c0dc81b70292 0x49402580570b5a 0x60c33985c7003a 0x8ca00ec01b0002))) (q (q (w 0x16b40f981530d82 0x44c00b80a30afe 0x7408080270b86 0x171c0c184b50036) (w 0x171400a85b30002 0x6e01185c6802f 0xd42bf401d82f6 0x171c01b857e8047)) (q (w 0x164415e85ca804b 0x2a014c5c70b92 0xa2005c06f0146 0x11bc08e84a706d2) (w 0x5c00a85b3025a 0x25c2e140298002 0x542d9806f0146 0xa40298017025a)))) (q (q (q (w 0x16b2017c0830c8e 0x42e48023004a 0xbc01480270b86 0x75a012c0150b66) (w 0x9427880170022 0x4da008c0150b66 0x5c0eb806f00ca 0x8ec008802509e2)) (q (w 0x4601280150022 0xa600b82b103ad 0x5400881350476 0x4601284f1002e) (w 0x5f43c4803300c5 0x784321821f04f2 0x1a42d684ff0cee 0x191c080806706ce))) (q (q (w 0x28c14d804b0106 0x9c01284f10b86 0x5c00a8011013a 0xef403280cc805f) (w 0x170c04e80a3005e 0x13c40088101004e 0x4600b8015004a 0x492012c3c308ad)) (q (w 0x5542e3402f84c2 0xc601385c301e2 0x8e02b80230b59 0x9401780310536) (w 0x42d9827300de 0x60088017002a 0x13c40eb800b0989 0x16cc00b80110002))))) (q (q (q (q (w 0x134011400b802a 0x170c04e80a30536 0x5c00a800b004e 0x2e00084f10022) (w 0x2c08080290b65 0x600a800109e2 0x16b2005c1610b59 0x1642d640118262)) (q (w 0x5e02085ac802b 0x16b2011c05b0b59 0x9c2e140258fa6 0x4040038044804f) (w 0xa60008004800f 0xc8a017c0010019 0x1242bf809501d6 0xc418180088063))) (q (q (w 0x72018c3870b92 0x15cc0e6401d8146 0x1c1cd867b0186 0x400685c0800f) (w 0xce095811c801b 0x3201ac00104b9 0x51a01bc00104ba 0xe54409873904d6)) (q (w 0x7401885c28077 0x5fc2678001000a 0x1601b80830a2a 0xdc00080070051) (w 0x1702002c005000f 0x3c002401d8002 0x8142d0400f8002 0x1724004815d0092)))) (q (q (q (w 0x1a3c17b838707ca 0x5fc26786fd0c6e 0x3c00280830a2a 0x72c2684005801a) (w 0x14c413682030402 0xac1928049048e 0x28c20486cb005a 0x4c0bf84f5099e)) (q (w 0x170c0a884fb0b92 0x1600e800d000a 0xebc1f283690efd 0x40401a8329074e) (w 0x20c291851f004e 0x8040d44005800a 0x5ac117816d001f 0x66416380110292))) (q (q (w 0x8ac14e826d037a 0x1400085c10032 0x102a009c17f09ea 0x1edc0b682cf0e12) (w 0x440a4816b03de 0xa0413f81bd058e 0x6421c829d04da 0x171c00085c108d6)) (q (w 0x1401481830ce6 0x70400740118456 0xa74136822f0332 0x6b2007c17f09ea) (w 0xe2013c187037e 0xa74136800f04fe 0x1421c81c7011a 0x154c339815308d6)))))))) (q (q (q (q (q (w 0x5fc25d80270306 0x42e085c70052 0x3c0088012801f 0x89414085a0801f) (w 0x1242c881c904e6 0x171c0078247011a 0x10e400085c1038e 0x19cc006846b000a)) (q (w 0x3e01481830aa6 0xdcc33d803b0131 0x4006800f081a 0xa400280190456) (w 0x3e2d98005800e 0x17415d814903dd 0x3c1c3869906ca 0xc8a008c00d0052))) (q (q (w 0xcd4060868f0786 0x4404780ad09d2 0xe1c007817f099e 0x18fa008c00d0052) (w 0x170c00d8061014e 0x20c28f81af0c52 0x17242e38011001a 0x4e084801c8023)) (q (w 0x7c1bd80150045 0x9b200ac0110016 0x940de81fb017a 0xc0058001002e) (w 0x3c00a8011001e 0xe2e480130052 0x8e439783490f39 0x2e08e81cd0736)))) (q (q (q (w 0xc843fc86830571 0x30c330839b04ca 0x40400086190242 0x14001809d0052) (w 0x412e80028023 0x40400080110016 0x14001809d0052 0x5241bd807a8007)) (q (w 0xda4243840307ea 0x1e0c0d786010042 0x174413280850b86 0x1400085b50b9e) (w 0x9943294005805e 0x141cd8003001e 0x407380058052 0xf0c347400b805e))) (q (q (w 0xbdc004857e8023 0x133c1c380330022 0x260d7862902fe 0x34c02a80910275) (w 0x16440e388270646 0x14dc0bf84cf000a 0x2c0008009087e 0x5142e140098052)) (q (w 0x1600280830a3e 0xbdc00840098012 0x191c02b811f104e 0xd9415d80010616) (w 0xe1c0048231011e 0x600280290016 0x19ec10c84d9018d 0x3c206871d06e6))))) (w 0xc0148001001a 0xe 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h29 h31 h39 h55 h59 h61 h62 h79 h95 h123 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u37 := (R u53 (R u45 (R u39 Z1866 39) 45) 53)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2386916 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u57 Z1239 57),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),Z1514,(R (R Z3118 u123 123) u128 128),(R u65 Z450 65)⟩,⟨Z777,(R u39 Z2020 39),Z3618,Z777⟩,⟨(R u82 Z1012 82),Z2252,Z3903,(R u82 Z1012 82)⟩⟩,⟨⟨Z159,(R u82 Z1328 82),(R (R (R u53 (R Z2721 u37 37) 53) u55 55) u61 61),Z159⟩,⟨(R u15 Z530 15),Z1643,(R u63 Z3271 63),(R u15 Z530 15)⟩,⟨Z797,(R Z2060 u103 103),Z3735,Z797⟩,⟨(R u82 Z1109 82),Z2271,(R (R Z3945 u29 29) u93 93),(R u82 Z1109 82)⟩⟩,⟨⟨Z288,Z1395,(R Z2884 u55 55),Z288⟩,⟨Z613,(R u39 Z1765 39),Z3405,Z613⟩,⟨(R u82 Z906 82),(R u98 Z2152 98),Z3806,(R u82 Z906 82)⟩,⟨Z1187,Z2370,(R (R Z4050 u29 29) u93 93),Z1187⟩⟩,⟨⟨Z399,Z1428,(R (R Z2991 u50 50) u62 62),Z399⟩,⟨Z716,(R u98 Z1841 98),Z3539,Z716⟩,⟨Z961,(R (R Z2217 u111 111) u123 123),Z3866,Z961⟩,⟨Z1216,Z2479,Z4137,Z1216⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2656,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z507 u66 66),(R u126 Z1539 126),(R Z3123 u128 128),(R Z507 u66 66)⟩,⟨(R u15 Z781 15),Z2028,Z3639,(R u15 Z781 15)⟩,⟨(R u53 Z1039 53),Z2256,Z3914,(R u53 Z1039 53)⟩⟩,⟨⟨(R Z190 u66 66),Z1337,Z2753,(R Z190 u66 66)⟩,⟨Z546,(R (R Z1654 u95 95) u128 128),(R Z3290 u62 62),Z546⟩,⟨Z817,(R u57 (R u45 Z2076 45) 57),Z3758,Z817⟩,⟨Z1126,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3957,Z1126⟩⟩,⟨⟨(R Z298 u66 66),Z1401,Z2904,(R Z298 u66 66)⟩,⟨Z617,(R (R Z1795 u97 97) u103 103),Z3463,Z617⟩,⟨Z917,(R u98 Z2160 98),Z3826,Z917⟩,⟨Z1196,(R Z2377 u109 109),(R (R Z4061 u29 29) u93 93),Z1196⟩⟩,⟨⟨Z406,Z1433,(R (R Z3015 u114 114) u121 121),Z406⟩,⟨Z721,(R u98 Z1943 98),Z3546,Z721⟩,⟨(R Z966 u81 81),Z2223,Z3881,(R Z966 u81 81)⟩,⟨Z1223,(R (R Z2486 u111 111) u128 128),Z4163,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1297 18),Z2680,(R u1 Z103 1)⟩,⟨(R u15 Z513 15),(R u126 Z1545 126),(R u126 (R u125 Z3211 125) 126),(R u15 Z513 15)⟩,⟨(R u15 Z785 15),Z2052,Z3683,(R u15 Z785 15)⟩,⟨Z1076,Z2261,(R (R Z3924 u29 29) u93 93),Z1076⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1364 u31 31) u59 59),(R u126 Z2794 126),(R u65 Z225 65)⟩,⟨(R Z564 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3327,(R Z564 u79 79)⟩,⟨Z821,Z2094,Z3763,Z821⟩,⟨(R (R Z1154 u31 31) u55 55),(R u45 Z2330 45),Z4025,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z310 39),Z1413,(R (R Z2910 u119 119) u128 128),(R u39 Z310 39)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1826 98),Z3488,(R u45 (R u15 Z631 15) 45)⟩,⟨Z934,Z2170,Z3835,Z934⟩,⟨Z1202,(R Z2456 u47 47),Z4073,Z1202⟩⟩,⟨⟨(R u65 Z434 65),Z1439,(R Z3093 u59 59),(R u65 Z434 65)⟩,⟨(R u15 Z726 15),(R (R (R u39 (R Z1982 u37 37) 39) u47 47) u55 55),Z3577,(R u15 Z726 15)⟩,⟨(R u18 Z985 18),Z2231,Z3885,(R u18 Z985 18)⟩,⟨Z1227,(R (R Z2615 u55 55) u59 59),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1319 82),Z2691,(R u65 Z127 65)⟩,⟨Z522,Z1620,(R (R u126 Z3229 126) u128 128),Z522⟩,⟨Z790,Z2056,Z3716,Z790⟩,⟨(R u18 Z1087 18),Z2267,Z3934,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),Z2859,(R u65 Z237 65)⟩,⟨Z604,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3337,Z604⟩,⟨(R Z825 u79 79),(R u34 Z2125 34),Z3791,(R Z825 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u45 Z2338 45),Z4041,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1424,(R (R (R u57 Z2938 57) u59 59) u61 61),Z329⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1837 98),Z3496,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z948,(R (R Z2195 u47 47) u59 59),Z3847,Z948⟩,⟨Z1212,(R Z2460 u47 47),Z4118,Z1212⟩⟩,⟨⟨(R u65 Z443 65),Z1444,Z3111,(R u65 Z443 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z2013 39),Z3613,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1007 82),Z2240,Z3896,(R u82 Z1007 82)⟩,⟨Z1232,Z2630,Z1232,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z1251 57),Z2647,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R (R Z1522 u29 29) u62 62),(R (R Z3119 u123 123) u128 128),(R u65 Z452 65)⟩,⟨(R u15 Z778 15),(R u39 Z2021 39),Z3619,(R u15 Z778 15)⟩,⟨Z1021,Z2253,Z3907,Z1021⟩⟩,⟨⟨Z184,(R u82 Z1329 82),(R (R (R u53 Z2722 53) u55 55) u61 61),Z184⟩,⟨(R u15 Z531 15),Z1644,(R u63 Z3272 63),(R u15 Z531 15)⟩,⟨Z814,Z2064,Z3739,Z814⟩,⟨(R u82 Z1113 82),Z2273,Z3946,(R u82 Z1113 82)⟩⟩,⟨⟨Z293,Z1397,Z2897,Z293⟩,⟨Z614,Z1780,Z3452,Z614⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3808,(R u82 Z907 82)⟩,⟨Z1190,(R u126 Z2371 126),(R (R Z4054 u29 29) u93 93),Z1190⟩⟩,⟨⟨Z400,Z1429,(R u126 Z3003 126),Z400⟩,⟨Z718,(R u34 Z1916 34),Z3540,Z718⟩,⟨Z962,(R (R Z2219 u111 111) u123 123),Z3868,Z962⟩,⟨Z1217,(R (R Z2482 u111 111) u128 128),Z4139,Z1217⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1287 u81 81) u93 93) u121 121),(R Z2673 u50 50),Z88⟩,⟨(R Z509 u66 66),Z1540,(R u126 (R u125 Z3208 125) 126),(R Z509 u66 66)⟩,⟨(R u15 Z782 15),Z2030,Z3641,(R u15 Z782 15)⟩,⟨(R (R Z1044 u17 17) u29 29),Z2257,Z3916,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨Z194,Z1341,(R u53 Z2757 53),Z194⟩,⟨Z548,(R (R Z1655 u95 95) u128 128),Z3317,Z548⟩,⟨Z818,(R u45 Z2077 45),Z3760,Z818⟩,⟨Z1129,(R (R (R u45 (R Z2300 u37 37) 45) u47 47) u61 61),Z3959,Z1129⟩⟩,⟨⟨Z300,Z1404,(R (R Z2906 u119 119) u128 128),Z300⟩,⟨Z618,(R u34 Z1800 34),Z3464,Z618⟩,⟨Z922,(R u98 Z2161 98),Z3829,Z922⟩,⟨Z1197,Z2435,(R (R Z4063 u29 29) u93 93),Z1197⟩⟩,⟨⟨(R u1 Z417 1),Z1436,Z3071,(R u1 Z417 1)⟩,⟨Z722,(R u98 Z1944 98),Z3561,Z722⟩,⟨(R Z967 u81 81),Z2226,Z3882,(R Z967 u81 81)⟩,⟨Z1224,(R Z2487 u128 128),Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1299 18),Z2681,(R u1 Z104 1)⟩,⟨(R u15 Z517 15),(R u126 Z1546 126),(R u126 (R u125 Z3212 125) 126),(R u15 Z517 15)⟩,⟨(R u15 Z786 15),Z2053,Z3684,(R u15 Z786 15)⟩,⟨(R u18 Z1077 18),Z2262,Z3925,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u59 59),Z2795,(R u65 Z226 65)⟩,⟨Z565,(R u98 Z1735 98),Z3328,Z565⟩,⟨Z822,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3764,Z822⟩,⟨(R Z1176 u95 95),(R u45 Z2331 45),(R (R Z4034 u29 29) u93 93),(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1414,(R Z2911 u128 128),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1827 98),Z3489,(R u45 (R u15 Z633 15) 45)⟩,⟨Z935,Z2179,Z3837,Z935⟩,⟨Z1205,(R Z2457 u47 47),Z4075,Z1205⟩⟩,⟨⟨(R u65 Z437 65),Z1440,(R Z3094 u59 59),(R u65 Z437 65)⟩,⟨(R u15 Z729 15),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3578,(R u15 Z729 15)⟩,⟨(R u82 Z997 82),Z2233,Z3886,(R u82 Z997 82)⟩,⟨Z1228,(R (R Z2616 u55 55) u59 59),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1322 82),(R Z2696 u114 114),(R u65 Z128 65)⟩,⟨(R u15 Z524 15),(R Z1629 u31 31),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u15 Z524 15)⟩,⟨Z791,Z2057,Z3719,Z791⟩,⟨(R u18 Z1094 18),Z2268,Z3936,(R u18 Z1094 18)⟩⟩,⟨⟨Z262,(R (R Z1392 u95 95) u123 123),Z2877,Z262⟩,⟨Z607,Z1746,Z3339,Z607⟩,⟨(R Z827 u79 79),(R u98 Z2145 98),Z3800,(R Z827 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2367 126),Z4044,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1425,Z2965,(R (R Z348 u79 79) u103 103)⟩,⟨Z671,(R u98 Z1838 98),Z3500,Z671⟩,⟨Z950,(R (R Z2196 u47 47) u59 59),Z3858,Z950⟩,⟨Z1213,Z2472,Z4120,Z1213⟩⟩,⟨⟨(R u65 Z446 65),Z1446,Z3112,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u39 Z2016 39),Z3614,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2241,Z3900,(R u82 Z1009 82)⟩,⟨Z1233,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1233,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1256 u17 17) u29 29),Z2652,(R u65 Z25 65)⟩,⟨Z460,(R (R Z1525 u29 29) u62 62),(R (R Z3120 u123 123) u128 128),Z460⟩,⟨(R u15 Z779 15),Z2025,Z3620,(R u15 Z779 15)⟩,⟨Z1023,Z2254,Z3909,Z1023⟩⟩,⟨⟨Z185,(R u82 Z1331 82),(R (R (R u53 (R Z2724 u37 37) 53) u55 55) u61 61),Z185⟩,⟨Z541,Z1649,(R u63 Z3273 63),Z541⟩,⟨Z815,(R u57 Z2067 57),Z3741,Z815⟩,⟨(R u82 Z1115 82),Z2275,Z3952,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1399,Z2898,(R Z295 u66 66)⟩,⟨Z615,Z1792,Z3460,Z615⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3810,(R u82 Z910 82)⟩,⟨Z1191,(R u126 Z2374 126),(R (R Z4056 u29 29) u93 93),Z1191⟩⟩,⟨⟨Z404,Z1430,(R u126 Z3004 126),Z404⟩,⟨Z719,(R u34 Z1917 34),Z3542,Z719⟩,⟨(R Z964 u81 81),(R (R Z2221 u111 111) u123 123),Z3875,(R Z964 u81 81)⟩,⟨Z1218,(R (R Z2484 u111 111) u128 128),Z4154,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1288,Z2678,(R u1 Z101 1)⟩,⟨(R Z510 u66 66),(R u126 Z1541 126),(R u126 (R u125 Z3209 125) 126),(R Z510 u66 66)⟩,⟨(R u15 Z783 15),Z2031,Z3680,(R u15 Z783 15)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2258,Z3918,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1343,(R (R Z2779 u50 50) u62 62),(R u1 Z205 1)⟩,⟨Z554,(R (R Z1656 u95 95) u128 128),Z3318,Z554⟩,⟨Z819,(R u57 Z2080 57),Z3761,Z819⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u45 (R Z2302 u37 37) 45) u47 47) u61 61),(R (R Z4018 u29 29) u93 93),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),Z1407,(R (R Z2907 u119 119) u128 128),(R u15 Z308 15)⟩,⟨(R u15 Z619 15),(R u34 Z1801 34),Z3465,(R u15 Z619 15)⟩,⟨Z924,(R u98 Z2163 98),Z3830,Z924⟩,⟨Z1199,Z2446,Z4068,Z1199⟩⟩,⟨⟨(R u1 Z421 1),Z1437,Z3091,(R u1 Z421 1)⟩,⟨Z723,(R u98 Z1948 98),Z3572,Z723⟩,⟨Z970,Z2229,Z3883,Z970⟩,⟨Z1225,(R u57 (R u53 Z2499 53) 57),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1303 18),Z2682,(R u65 Z125 65)⟩,⟨(R u15 Z518 15),Z1606,(R u126 Z3220 126),(R u15 Z518 15)⟩,⟨(R u15 Z787 15),Z2054,Z3686,(R u15 Z787 15)⟩,⟨(R u18 Z1081 18),Z2265,Z3929,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1388 u95 95),(R u126 Z2799 126),(R u65 Z231 65)⟩,⟨Z597,(R u98 Z1736 98),Z3333,Z597⟩,⟨Z823,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3787,Z823⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2333 45),Z4035,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1421,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u39 (R u15 Z318 15) 39)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1828 98),Z3493,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z936,(R (R Z2191 u47 47) u59 59),Z3839,Z936⟩,⟨Z1210,(R Z2458 u47 47),Z4077,Z1210⟩⟩,⟨⟨(R u65 Z440 65),Z1441,(R Z3095 u59 59),(R u65 Z440 65)⟩,⟨(R u15 Z735 15),(R (R (R u39 (R Z1984 u37 37) 39) u47 47) u55 55),Z3579,(R u15 Z735 15)⟩,⟨(R u82 Z998 82),Z2235,Z3891,(R u82 Z998 82)⟩,⟨Z1229,(R (R Z2619 u55 55) u59 59),Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1323 82),(R Z2697 u114 114),(R u65 Z129 65)⟩,⟨(R u15 Z525 15),(R Z1630 u31 31),(R u63 Z3269 63),(R u15 Z525 15)⟩,⟨Z792,(R Z2058 u103 103),Z3721,Z792⟩,⟨(R u82 Z1103 82),Z2269,Z3938,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),(R Z2881 u55 55),Z275⟩,⟨Z610,Z1754,Z3341,Z610⟩,⟨(R Z828 u79 79),(R u98 Z2148 98),Z3803,(R Z828 u79 79)⟩,⟨Z1182,Z2368,Z4046,Z1182⟩⟩,⟨⟨Z378,Z1426,(R u57 Z2968 57),Z378⟩,⟨Z692,(R u98 Z1839 98),Z3517,Z692⟩,⟨Z952,Z2205,Z3860,Z952⟩,⟨Z1214,Z2474,Z4122,Z1214⟩⟩,⟨⟨(R u65 Z447 65),Z1500,Z3113,(R u65 Z447 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u39 Z2018 39),Z3616,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1010 82),Z2242,Z3901,(R u82 Z1010 82)⟩,⟨Z1234,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1234,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1264,Z2655,(R u65 Z28 65)⟩,⟨Z486,Z1538,(R (R Z3122 u123 123) u128 128),Z486⟩,⟨(R u15 Z780 15),Z2027,Z3632,(R u15 Z780 15)⟩,⟨(R u53 Z1027 53),Z2255,Z3912,(R u53 Z1027 53)⟩⟩,⟨⟨Z187,(R u82 Z1332 82),(R (R (R u53 (R Z2726 u37 37) 53) u55 55) u61 61),Z187⟩,⟨Z542,(R Z1653 u95 95),(R u63 Z3274 63),Z542⟩,⟨Z816,(R u57 (R u45 Z2070 45) 57),Z3756,Z816⟩,⟨(R u82 Z1120 82),(R (R (R u45 (R Z2297 u37 37) 45) u47 47) u61 61),Z3955,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1400,Z2901,(R Z296 u66 66)⟩,⟨Z616,(R (R Z1794 u97 97) u103 103),Z3462,Z616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2158 98),Z3823,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,(R u126 Z2375 126),(R (R Z4059 u29 29) u93 93),Z1192⟩⟩,⟨⟨Z405,Z1432,(R u126 Z3010 126),Z405⟩,⟨Z720,(R u98 Z1942 98),Z3543,Z720⟩,⟨(R Z965 u81 81),(R (R Z2222 u111 111) u123 123),Z3880,(R Z965 u81 81)⟩,⟨Z1222,(R (R Z2485 u111 111) u128 128),Z4156,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1293 18),Z2679,(R u1 Z102 1)⟩,⟨Z512,(R u126 Z1542 126),(R u126 (R u125 Z3210 125) 126),Z512⟩,⟨(R u15 Z784 15),Z2051,Z3682,(R u15 Z784 15)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2259,Z3923,(R (R (R Z1075 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R u126 Z2793 126),(R u1 Z211 1)⟩,⟨Z558,(R (R Z1657 u95 95) u128 128),Z3325,Z558⟩,⟨Z820,(R u57 (R u45 Z2083 45) 57),Z3762,Z820⟩,⟨(R (R Z1153 u31 31) u55 55),Z2329,Z4019,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1412,(R (R Z2909 u119 119) u128 128),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1802 34),Z3467,(R u45 (R u15 Z622 15) 45)⟩,⟨Z926,Z2166,Z3831,Z926⟩,⟨Z1200,Z2453,Z4070,Z1200⟩⟩,⟨⟨Z429,Z1438,(R Z3092 u59 59),Z429⟩,⟨(R u15 Z725 15),(R (R (R u39 (R Z1979 u37 37) 39) u47 47) u55 55),Z3575,(R u15 Z725 15)⟩,⟨(R u18 Z972 18),Z2230,Z3884,(R u18 Z972 18)⟩,⟨Z1226,Z2594,Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1316 82),Z2690,(R u65 Z126 65)⟩,⟨(R u15 Z519 15),Z1617,(R u126 Z3223 126),(R u15 Z519 15)⟩,⟨Z788,Z2055,Z3688,Z788⟩,⟨(R u18 Z1083 18),Z2266,Z3931,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1389 u95 95) u123 123),(R (R Z2802 u114 114) u117 117),(R u65 Z232 65)⟩,⟨Z598,(R u98 Z1739 98),Z3335,Z598⟩,⟨(R Z824 u79 79),(R u34 Z2122 34),Z3789,(R Z824 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2336 45),Z4039,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1423,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1836 98),Z3495,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R Z938 u17 17),(R (R Z2193 u47 47) u59 59),Z3840,(R Z938 u17 17)⟩,⟨Z1211,(R Z2459 u47 47),Z4115,Z1211⟩⟩,⟨⟨(R u65 Z441 65),Z1442,(R Z3096 u59 59),(R u65 Z441 65)⟩,⟨(R (R u15 Z746 15) u47 47),Z2011,Z3602,(R (R u15 Z746 15) u47 47)⟩,⟨(R u82 Z1000 82),Z2236,Z3895,(R u82 Z1000 82)⟩,⟨Z1231,(R (R Z2620 u55 55) u59 59),Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1325 82),(R Z2699 u114 114),(R u65 Z130 65)⟩,⟨(R u15 Z529 15),(R Z1631 u31 31),(R u63 Z3270 63),(R u15 Z529 15)⟩,⟨Z793,(R Z2059 u103 103),Z3722,Z793⟩,⟨(R u82 Z1107 82),Z2270,Z3944,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1394,(R Z2883 u55 55),Z287⟩,⟨Z612,(R u39 Z1763 39),Z3395,Z612⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2151 98),Z3805,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1184,(R u126 Z2369 126),Z4048,Z1184⟩⟩,⟨⟨Z388,Z1427,(R u57 Z2969 57),Z388⟩,⟨Z694,(R u98 Z1840 98),Z3524,Z694⟩,⟨Z960,Z2211,Z3861,Z960⟩,⟨Z1215,Z2476,Z4135,Z1215⟩⟩,⟨⟨(R u65 Z449 65),Z1512,Z3117,(R u65 Z449 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z2019 39),Z3617,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2250,(R (R Z3902 u29 29) u93 93),(R u82 Z1011 82)⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),Z1235,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
