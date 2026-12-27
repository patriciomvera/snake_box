import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 14362894422) (lf 286727) (lf 286727)) (lf 1053944578930204810) (lf 14295916693) (lf 3162371)) (node (node (lf 918820095555379338) (lf 133057014022256) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825655847) (lf 1810525) (lf 3375425)) (node (lf 48932092846089) (lf 35738222010417) (lf 1925227) (lf 3424633)) (node (lf 106113677893785) (lf 1053962173263995074) (lf 16443662547) (lf 14630469667))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 119311441748167) (lf 3244301)) (node (lf 720655664502898824) (lf 33539064422427) (lf 139103053766813) (lf 3408207)) (node (lf 1269787) (lf 1728707) (lf 1071986469458493610) (lf 13087408144)) (node (lf 1876141) (lf 13758980237) (lf 136905641074869) (lf 128654538260526))) (node (node (node (lf 110511187435657) (lf 128657491050586) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 66526963769429) (lf 3408159)) (node (lf 1728659) (lf 68723570860085) (lf 63229100089443) (lf 3318163)) (node (lf 120409073868947) (lf 5839052807) (lf 139104396091597) (lf 119856968712216)) (node (lf 1384489) (lf 6510223377) (lf 2039929) (lf 131953610063926))) (node (node (node (lf 13624270987) (lf 16108003440) (lf 13624270987) (lf 13624270987)) (lf 102266796671122) (lf 51133398212635) (lf 3309867)) (node (lf 5838921751) (lf 139100906021037) (lf 6913024039) (lf 3506539)) (node (lf 103914654638221) (lf 15638077641) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 58827831894059) (lf 133605361377491) (lf 1711436585663037500) (lf 136351925076026)))) (node (node (node (node (lf 1597575) (lf 1597536) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 16443482325) (lf 3260675)) (node (node (lf 96216999387271) (lf 138554706460786) (lf 96216999387271) (lf 96216999387271)) (lf 12282282134) (lf 53332555816989) (lf 3522881)) (node (lf 88520954929289) (lf 175926222979120) (lf 1630362445917470762) (lf 3375485)) (node (lf 105563922071704) (lf 1679437) (lf 68727597867123) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 14362124374) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417126) (lf 122609976631447) (lf 3522833)) (node (lf 936836693155233928) (lf 1414163272302936090) (lf 995415378645057692) (lf 3162451)) (node (lf 50031738724379) (lf 1679555) (lf 68727060930667) (lf 9664512016)) (node (lf 56628003282983) (lf 15906611405) (lf 9298262528114529304756) (lf 138550143057966))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 66526963769369) (lf 3522847)) (node (lf 117108525703317) (lf 68723839311925) (lf 827491) (lf 3473761)) (node (lf 981886983818403986) (lf 109964519030918) (lf 9298240007368016167116) (lf 128653061865496)) (node (lf 7046766631) (lf 62128917192721) (lf 8121032761) (lf 105565599039546))) (node (node (node (lf 7453250302387237781643) (lf 16644874360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094107701) (lf 1558295504352788506) (lf 3506479)) (node (lf 100615582834823) (lf 106115557073053) (lf 66528037642343) (lf 3309933)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 132507192074449) (lf 15369207836)) (node (lf 102816082665643) (lf 8929188018558074372242) (lf 139104664527069) (lf 117660629778496)))) (node (node (node (node (lf 106662426919046) (lf 1597542) (lf 106662426919046) (lf 106662426919046)) (lf 4094009357) (lf 5973401683) (lf 3416479)) (node (lf 95667109314694) (lf 66524816023607) (lf 68725987057741) (lf 3227973)) (node (lf 119307280490633) (lf 1581216) (lf 131407546245291) (lf 3539325)) (node (lf 352291) (lf 7315529805) (lf 112434676543674628493180980) (lf 102266258800686))) (node (node (node (lf 9740205152083120300038) (lf 131955757547606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 96218744414351) (lf 999917878962077846) (lf 3522841)) (node (lf 5570256915) (lf 103916399583387) (lf 14967070935) (lf 3211609)) (node (lf 6107127819) (lf 1876169) (lf 110016824868412175078228012) (lf 136349106503696)) (node (lf 88859811120682653817520134) (lf 183623811153990) (lf 991319) (lf 13087719478))) (node (node (node (lf 5033385995) (lf 16107044960) (lf 5033385995) (lf 5033385995)) (lf 12550856885) (lf 136903762043081) (lf 3260709)) (node (lf 1677910035) (lf 95509714816837451367415836) (lf 1876195) (lf 3342691)) (node (lf 51131384569883) (lf 5973352521) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 11342766217) (lf 114912656949392) (lf 136905641238745) (lf 119859250413626))) (node (node (node (lf 95117487743115) (lf 16107044966) (lf 95117487743115) (lf 95117487743115)) (lf 7852236853) (lf 121510733439131) (lf 3359035)) (node (lf 118209782145159) (lf 139100905906333) (lf 108807751456828358694338600) (lf 3457393)) (node (lf 8117414155484147122316) (lf 7181279307) (lf 132507124990160) (lf 133051376877596)) (node (lf 129205167038635) (lf 7852433491) (lf 139104597410012) (lf 15369502784)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 5839151127) (lf 3383707)) (node (lf 114908697059465) (lf 66524816023593) (lf 139103053766869) (lf 3162439)) (node (lf 972865490711134356) (lf 680003) (lf 131407411765419) (lf 95667175669776)) (node (lf 1417385) (lf 7315496973) (lf 139104664576213) (lf 119858445107246))) (node (node (node (lf 110510650499207) (lf 14630518874) (lf 110510650499207) (lf 110510650499207)) (lf 130853629149350) (lf 53332287348809) (lf 3375389)) (node (lf 1237139) (lf 35738222026805) (lf 1585320401323098192) (lf 3473755)) (node (lf 120407060603027) (lf 1026937276964864194) (lf 132507057873069) (lf 102264782405656)) (node (lf 100617059360903) (lf 1712209) (lf 942135) (lf 12214640694))) (node (node (node (lf 11476770955) (lf 835685) (lf 11476770955) (lf 11476770955)) (lf 12550856851) (lf 136903761928345) (lf 3211559)) (node (lf 3691175955) (lf 139101174472891) (lf 7047274595) (lf 3342697)) (node (lf 88521223397525) (lf 14564270279) (lf 131957436268718) (lf 102265050841116)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 16712007896) (lf 12483084346))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 12685058197) (lf 999920078253867162) (lf 3522875)) (node (lf 1253401) (lf 9298023808194401632412) (lf 136904835670185) (lf 3178869)) (node (lf 2342938) (lf 129207314784459) (lf 7852679251) (lf 12482723875)) (node (lf 129204361715851) (lf 7852433429) (lf 1139544861982818492) (lf 133053792796736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469699) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1053944579064422538) (lf 14832836821) (lf 3187075)) (node (node (lf 918828891648401546) (lf 136355548954736) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825655831) (lf 53332555817045) (lf 3408193)) (node (lf 10330573028832560988180) (lf 1441187618913452080) (lf 59930564976683) (lf 3449251)) (node (lf 106113677893777) (lf 981896882577490058) (lf 16309313747) (lf 835619))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 1062952877763674252) (lf 119311441748119) (lf 3293453)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 139103053717661) (lf 3457359)) (node (lf 1946378251) (lf 1859779) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 1876149) (lf 14832771277) (lf 139104664330421) (lf 131953073193006))) (node (node (node (lf 110512261177481) (lf 131956025983066) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 53332287332377) (lf 3440927)) (node (lf 1220629) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 120409073868939) (lf 6912794631) (lf 139104396091565) (lf 10201333784)) (node (lf 3288670247) (lf 7583965201) (lf 8121131097) (lf 133053121708086))) (node (node (node (lf 11476885643) (lf 16241279077) (lf 11476885643) (lf 11476885643)) (lf 133053122248850) (lf 1558296054712647754) (lf 3359023)) (node (lf 84023517546404981246148614) (lf 139100906021021) (lf 6912794663) (lf 3539307)) (node (lf 121506840682637) (lf 14027399305) (lf 1657386792527724592) (lf 119857237147676)) (node (lf 58827026554891) (lf 120410953375891) (lf 1711436585662906428) (lf 138550948364346)))) (node (node (node (node (lf 1204363) (lf 1597541) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 14832803989) (lf 3293443)) (node (node (lf 79174434898054) (lf 138555109113976) (lf 79174434898054) (lf 79174434898054)) (lf 35737953558581) (lf 68725718605853) (lf 3547567)) (node (lf 119307817394327) (lf 1581244) (lf 1630362445917274154) (lf 3391869)) (node (lf 105563922071696) (lf 5436448843) (lf 68727329415221) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 15369683030) (lf 13355901063) (lf 13355901063)) (lf 166029477404714) (lf 999917878962176198) (lf 3162391)) (node (lf 936836693155217544) (lf 172627285327898) (lf 1135028616763703452) (lf 3277139)) (node (lf 3959644179) (lf 1745091) (lf 68726792478765) (lf 128652524994576)) (node (lf 56628540203047) (lf 14832738445) (lf 9298276040562678857908) (lf 102266795671606))) (node (node (node (lf 1138699) (lf 1876064) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 954862087250813074) (lf 35738221912093) (lf 860261) (lf 3490145)) (node (lf 981886983818403978) (lf 1646665) (lf 9298240007368016167084) (lf 131951596797976)) (node (lf 3825606697) (lf 132505178579089) (lf 8120901689) (lf 12482797626))) (node (node (node (lf 9887797121270329483274) (lf 16912449637) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825639445) (lf 122610379350227) (lf 3522863)) (node (lf 118207768879239) (lf 139101174472877) (lf 62129454243913) (lf 3285391)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 132507057856721) (lf 10469818396)) (node (lf 96218878664843) (lf 8929206032956583854226) (lf 139104664527037) (lf 119859653066816)))) (node (node (node (node (lf 1105927) (lf 15705071722) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 5973401671) (lf 3482023)) (node (lf 1187857) (lf 35737953542169) (lf 53332555702301) (lf 3260741)) (node (lf 119307817394313) (lf 1597507) (lf 130307900334283) (lf 3383707)) (node (lf 811043) (lf 5436448781) (lf 139104933028083) (lf 105564793733166))) (node (node (node (lf 9740205152083657170950) (lf 133055269191766) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 131403384971431) (lf 999917328870719638) (lf 3162395)) (node (lf 10403094675) (lf 12550758555) (lf 14967062742) (lf 3277145)) (node (lf 6107389979) (lf 1745101) (lf 110016824881924623227781164) (lf 138548129792016)) (node (lf 100617059377319) (lf 22415016010) (lf 991287) (lf 117659958689846))) (node (node (node (lf 5033517067) (lf 16241279072) (lf 5033517067) (lf 5033517067)) (lf 12282405011) (lf 119311441666201) (lf 3309861)) (node (lf 1677910023) (lf 106115557187765) (lf 1908965) (lf 3359079)) (node (lf 10478164998020038606868) (lf 7047159881) (lf 16175194347) (lf 10469269532)) (node (lf 15637749927) (lf 131955422757008) (lf 136905574121688) (lf 12483035194))) (node (node (node (lf 95118293049483) (lf 16241279078) (lf 95118293049483) (lf 95118293049483)) (lf 1548469) (lf 121510733373595) (lf 3391803)) (node (lf 819738705199775878) (lf 7084401006900703232156) (lf 136905372803273) (lf 3482023)) (node (lf 8117414157133615890572) (lf 7181393995) (lf 132507124957392) (lf 136349911810076)) (node (lf 129204227498123) (lf 6241853525) (lf 139104597409980) (lf 12885737536)))) (node (node (node (node (lf 4764917767) (lf 16241942642) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 5839052823) (lf 3178761)) (node (lf 114909770817679) (lf 66524816023577) (lf 121510733455517) (lf 3244363)) (node (lf 972861642219094152) (lf 811075) (lf 129207851638955) (lf 100065222246416)) (node (lf 1482921) (lf 14027432139) (lf 139104664576181) (lf 11677728814))) (node (node (node (lf 110511187370119) (lf 14630559834) (lf 110511187370119) (lf 110511187370119)) (lf 130853629149326) (lf 66526963769431) (lf 3391773)) (node (lf 14161207443) (lf 35738222026797) (lf 193520556802136) (lf 3490139)) (node (lf 102814874558603) (lf 1630279) (lf 139104127639757) (lf 105563317338136)) (node (lf 100067236446375) (lf 6510223437) (lf 843863) (lf 15369420854))) (node (node (node (lf 13624254603) (lf 1876070) (lf 13624254603) (lf 13624254603)) (lf 16308986039) (lf 977398781112287384) (lf 3309863)) (node (lf 5838659603) (lf 103916399665309) (lf 7047274567) (lf 3359083)) (node (lf 103914654638235) (lf 15638012103) (lf 1974385) (lf 105563585773596)) (node (lf 32438747504683) (lf 120410953392339) (lf 2072701) (lf 128655343566906))) (node (node (node (lf 112710479126669) (lf 133056611369066) (lf 112710479126669) (lf 112710479126669)) (lf 16443220149) (lf 999920078253801626) (lf 3277117)) (node (lf 48929945346057) (lf 9298010295745849426076) (lf 1117024664621449416) (lf 3309941)) (node (lf 2342934) (lf 120410282221707) (lf 7718330451) (lf 12885426211)) (node (lf 129205167022219) (lf 14564368595) (lf 1139544861982818492) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 14631329882) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 16443449557) (lf 3195139)) (node (node (lf 918828892453707914) (lf 138554572243056) (lf 918828892453707914) (lf 918828892453707914)) (lf 3691307031) (lf 53332555817037) (lf 3473729)) (node (lf 10330573028832560971784) (lf 175926223011896) (lf 58830516477995) (lf 3187075)) (node (lf 106113677861009) (lf 1053954476615417994) (lf 134156727894226) (lf 15704342563))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 122610110881943) (lf 3457297)) (node (lf 936828446616682632) (lf 172627352576042) (lf 139103053652125) (lf 3490127)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 1071985919098699946) (lf 119856431841296)) (node (lf 125356406571176) (lf 15906513101) (lf 9298276040563618513076) (lf 133052584837166))) (node (node (node (lf 900803498022609030) (lf 133055537627226) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622097) (lf 66526963769417) (lf 3473695)) (node (lf 86321931657363) (lf 68723570860061) (lf 128658163130562) (lf 3408225)) (node (lf 837755303000948874) (lf 98531217821732469624815622) (lf 132507057627309) (lf 15369175064)) (node (lf 3825541159) (lf 62128917192781) (lf 8121131065) (lf 136351656640566))) (node (node (node (lf 13624369291) (lf 16242221170) (lf 13624369291) (lf 13624369291)) (lf 133053390684306) (lf 1558296054712647706) (lf 3408175)) (node (lf 100615582834835) (lf 106115557138589) (lf 13208337187768711561254) (lf 3178861)) (node (lf 121508719763613) (lf 15638143177) (lf 1657386792259289136) (lf 10469769244)) (node (lf 90067113590792198824411146) (lf 133605092909203) (lf 1711436585126035516) (lf 12885450816)))) (node (node (node (node (lf 1597579) (lf 1876163) (lf 1597579) (lf 1597579)) (lf 3288702989) (lf 16443416725) (lf 3326211)) (node (lf 95667176464522) (lf 35737953558569) (lf 68725987057749) (lf 3178821)) (node (lf 119307280507017) (lf 12953551008) (lf 1630361895557480490) (lf 3416479)) (node (lf 105563922038928) (lf 6241755211) (lf 68727597867061) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 14362132566) (lf 13356032135) (lf 13356032135)) (lf 166029477404710) (lf 999917878962176150) (lf 3277079)) (node (lf 1812127763) (lf 12685107371) (lf 1135028616763637916) (lf 3539287)) (node (lf 6107127827) (lf 1679561) (lf 68727060930605) (lf 131951059927056)) (node (lf 56628003266567) (lf 15906480269) (lf 991347) (lf 105565330604086))) (node (node (node (lf 2885787659) (lf 835680) (lf 2885787659) (lf 2885787659)) (lf 62126769446953) (lf 136903762043093) (lf 3195173)) (node (lf 954862087519248530) (lf 68723839311917) (lf 893029) (lf 3514795)) (node (lf 981886983751221386) (lf 5973286983) (lf 8855504637150434525356) (lf 133051108442136)) (node (lf 3825541129) (lf 132505178546321) (lf 66527500640313) (lf 13087752250))) (node (node (node (lf 9887797121271134789642) (lf 16913309820) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852204085) (lf 122610379350219) (lf 3178809)) (node (lf 118209782161559) (lf 139101174472861) (lf 62129454243881) (lf 3375473)) (node (lf 8117414157133615939732) (lf 1663051) (lf 1085498367919587536) (lf 128653330300956)) (node (lf 129204361732267) (lf 1744981) (lf 139104664395965) (lf 12885688384)))) (node (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 48934106488855) (lf 3514795)) (node (lf 1225023082331250700) (lf 66524816023605) (lf 68725987057693) (lf 3293509)) (node (lf 720660063086346376) (lf 581699) (lf 130307900334251) (lf 83572547584016)) (node (lf 434211) (lf 7315628109) (lf 136905641320661) (lf 13087653934))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 131403384938639) (lf 1777753) (lf 3244315)) (node (lf 1220755) (lf 103366643761306) (lf 53332555800657) (lf 3359067)) (node (lf 85232590957988797898440714) (lf 1876173) (lf 139104396091627) (lf 85772107743256)) (node (lf 96218610196615) (lf 22415016006) (lf 942183) (lf 119858981978166))) (node (node (node (lf 9597722763) (lf 16643981408) (lf 9597722763) (lf 9597722763)) (lf 16308953269) (lf 136903762043033) (lf 3326245)) (node (lf 3691192343) (lf 106115557187757) (lf 1941733) (lf 3178857)) (node (lf 10478164998020038606860) (lf 5973286921) (lf 16175194287) (lf 95667980976156)) (node (lf 15637749897) (lf 131955422724240) (lf 16712106216) (lf 12483076154))) (node (node (node (lf 112710479093899) (lf 16643981414) (lf 112710479093899) (lf 112710479093899)) (lf 1482901) (lf 122610245066955) (lf 3473723)) (node (lf 963853893275631750) (lf 9298023808194401697964) (lf 136905372803241) (lf 3506545)) (node (lf 19193348118) (lf 6107521035) (lf 132506990739664) (lf 138548935098396)) (node (lf 102816082649227) (lf 7852466261) (lf 139104597278908) (lf 128655746220096)))) (node (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 12617969311018801217558) (lf 3227913)) (node (lf 114909770817677) (lf 94300641405253634983526424) (lf 139103053766861) (lf 3342667)) (node (lf 972865490711134344) (lf 1630403) (lf 1071986469458690250) (lf 102264245534736)) (node (lf 1876137) (lf 14832738507) (lf 139104933028053) (lf 15369355310))) (node (node (node (lf 110512261111943) (lf 15369715802) (lf 110512261111943) (lf 110512261111943)) (lf 130853629116558) (lf 53332287348761) (lf 3522845)) (node (lf 1269907) (lf 35738222026781) (lf 193520556802128) (lf 3539291)) (node (lf 120407060603019) (lf 6912811079) (lf 139104127639725) (lf 13087473688)) (node (lf 95668787273862) (lf 6510223433) (lf 843831) (lf 12214648886))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 16308953235) (lf 1117012018828214424) (lf 3326247)) (node (lf 3691175943) (lf 139100906021045) (lf 7047274535) (lf 3391851)) (node (lf 121506840682651) (lf 13490512009) (lf 62129722499121) (lf 10469531676)) (node (lf 58827026571307) (lf 133605092925651) (lf 68726792364093) (lf 131953878499386))) (node (node (node (lf 112711552868493) (lf 136355146301546) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 990912328639266970) (lf 3326269)) (node (lf 48932092846103) (lf 9298023808193998979228) (lf 1080992018976014504) (lf 3342709)) (node (lf 19193348118) (lf 129206375243915) (lf 134706483716307) (lf 1597475)) (node (lf 837765199746654346) (lf 14832804051) (lf 1958111) (lf 138551351017536))))) (node (node (node (node (node (lf 1204359) (lf 786499) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 14564368533) (lf 3227907)) (node (node (lf 96216999387275) (lf 136355683172466) (lf 96216999387275) (lf 96216999387275)) (lf 12282290327) (lf 68725987057755) (lf 3506497)) (node (lf 119307280507029) (lf 175926223011888) (lf 1630362445917470794) (lf 3219847)) (node (lf 88521156264080) (lf 1053962173196812426) (lf 2007157) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 14362083414) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 122609976631495) (lf 3490065)) (node (lf 936836693155233932) (lf 172627352576026) (lf 1135028616763703500) (lf 3539279)) (node (lf 6107144219) (lf 1646787) (lf 1941613) (lf 9664462864)) (node (lf 1368103) (lf 14027432077) (lf 9150688575524852891828) (lf 136351119769646))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446959) (lf 53332287234073) (lf 3490079)) (node (lf 99516339658901) (lf 35738221977629) (lf 133056209641666) (lf 3440993)) (node (lf 981870491076804746) (lf 118210990497927) (lf 139104127393965) (lf 10201382936)) (node (lf 2751782921) (lf 62128917192777) (lf 8121032793) (lf 138550679928886))) (node (node (node (lf 13624500363) (lf 16643981413) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 1558296054712582170) (lf 3457327)) (node (lf 118207768879251) (lf 139101174472885) (lf 1908841) (lf 3244397)) (node (lf 121508719730837) (lf 14564270217) (lf 132507192107241) (lf 10469810204)) (node (lf 90068884478223274941366282) (lf 8043744303020015894674) (lf 14020088509751603462204) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 835651) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 1761367) (lf 3350935)) (node (lf 95667176464518) (lf 35737953558553) (lf 53332555767837) (lf 3195205)) (node (lf 119307817394325) (lf 12953551008) (lf 131407546245347) (lf 3506557)) (node (lf 319523) (lf 6241787981) (lf 112434528969722038816768052) (lf 100067235512366))) (node (node (node (lf 7305658333200028598407) (lf 128657222615126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 166029410254886) (lf 972895731106496662) (lf 3424537)) (node (lf 5570224147) (lf 12685107355) (lf 1135028616360984732) (lf 3178841)) (node (lf 3959644171) (lf 1745097) (lf 110016382146554406048989228) (lf 133050571571216)) (node (lf 88858040197222780681601030) (lf 8707854109071898132620) (lf 991335) (lf 12214362166))) (node (node (node (lf 2885902347) (lf 15704342624) (lf 2885902347) (lf 2885902347)) (lf 62126769446929) (lf 119311441764505) (lf 3227941)) (node (lf 1237015) (lf 68723839311901) (lf 958565) (lf 3539297)) (node (lf 1286173) (lf 4899528713) (lf 9298226494919463764140) (lf 136349643374616)) (node (lf 7046897705) (lf 131955422757064) (lf 13872496542763149099064) (lf 117660227125306))) (node (node (node (lf 86321394720907) (lf 15704342630) (lf 86321394720907) (lf 86321394720907)) (lf 4094074901) (lf 122610379350171) (lf 3211577)) (node (lf 118209782145171) (lf 139100905971869) (lf 66528037642313) (lf 3408241)) (node (lf 8117414157133615939724) (lf 6107537483) (lf 132507124990184) (lf 131951865233436)) (node (lf 102815948431499) (lf 5973385299) (lf 139104127525053) (lf 12885729344)))) (node (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (lf 12684992683) (lf 5973401623) (lf 3547567)) (node (lf 1225023082331250696) (lf 35737953443865) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 7969714099905612644488) (lf 614467) (lf 130307900137643) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 6241755149) (lf 136905641320629) (lf 117659421818926))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 96218677297294) (lf 53332287348821) (lf 3277083)) (node (lf 10403111059) (lf 1548349) (lf 1585320401323098192) (lf 3391835)) (node (lf 102814874558611) (lf 1876181) (lf 132507057873101) (lf 100065759117336)) (node (lf 100616656707719) (lf 22414966854) (lf 942167) (lf 12214599734))) (node (node (node (lf 10403029131) (lf 16912449632) (lf 10403029131) (lf 10403029131)) (lf 16308986037) (lf 136903762026649) (lf 3162407)) (node (lf 5838675991) (lf 106115557187741) (lf 2007269) (lf 3211625)) (node (lf 10478164998020038557708) (lf 14027399367) (lf 16040943791) (lf 100066027552796)) (node (lf 127554691580040) (lf 1728595) (lf 16712106200) (lf 15369453626))) (node (node (node (lf 112711552835723) (lf 16912449638) (lf 112711552835723) (lf 112711552835723)) (lf 2007221) (lf 999920078253867210) (lf 3506491)) (node (lf 963870385950048390) (lf 9298023808194401697948) (lf 132506789159081) (lf 3539313)) (node (lf 19193348118) (lf 99740291233316286277107722) (lf 1990771) (lf 12214255651)) (node (lf 129205167055019) (lf 5973385237) (lf 139104060407996) (lf 131954281152576)))) (node (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 122610110882003) (lf 3260681)) (node (lf 114909770817673) (lf 1531963) (lf 121510733389981) (lf 3359055)) (node (lf 972865490711117960) (lf 1663171) (lf 1071986469458690218) (lf 105562780467216)) (node (lf 1482925) (lf 15906480331) (lf 139104933028021) (lf 11677777966))) (node (node (node (lf 92919001391241) (lf 14630568026) (lf 92919001391241) (lf 92919001391241)) (lf 1071952929991475342) (lf 66526426882073) (lf 3359007)) (node (lf 14161240211) (lf 68723839311931) (lf 193520556769360) (lf 3244381)) (node (lf 120409073885339) (lf 6912925767) (lf 130307900154029) (lf 117657945423896)) (node (lf 100066833784966) (lf 7584096337) (lf 712759) (lf 128655075131446))) (node (node (node (lf 11476787339) (lf 16107044965) (lf 11476787339) (lf 11476787339)) (lf 16308986003) (lf 1794139) (lf 3244331)) (node (lf 5838659591) (lf 103916399599773) (lf 6913024071) (lf 3457387)) (node (lf 103914654638229) (lf 14564335817) (lf 1657386792527921232) (lf 13087506460)) (node (lf 32438747488267) (lf 133605361361107) (lf 1711436585663037532) (lf 133053390143546))) (node (node (node (lf 112711552966797) (lf 138554169589866) (lf 112711552966797) (lf 112711552966797)) (lf 31339772698647) (lf 999919527894007962) (lf 3350935)) (node (lf 48932092846101) (lf 1581121) (lf 1117020815994978472) (lf 3252619)) (node (lf 88521223381137) (lf 129207314768011) (lf 16443662563) (lf 14362001443)) (node (lf 1053937981860438154) (lf 16443416787) (lf 1949918) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6a446c3e10855 0x1e4a447c7270492 0x1c7a3c9c249049e 0x1c663c98719048e) (w 0xce23c9c3bf0761 0x1c4c369489186be 0x224e389863e8da7 0x225e0bb88958d02)) (q (w 0x1a0244cc4490e8d 0x11243a5489b8e26 0x5da44ec88310a2 0x211c3f0889f8266) (w 0x1a2630b86889143 0x226442648a38612 0x1854343489990ea 0x1c02452c6470612))) (q (q (w 0xd7c22e47018e06 0x114e2298338914f 0x1b0a454c7130cc5 0x22b60bd88ab9126) (w 0x1b0c457c7130ce1 0x21c41e487289163 0x226e44d86629167 0x224245ac3e108ed)) (q (w 0x1c4c37648b78736 0x22ee1d783389173 0x1b9a45ec6170c91 0xc9429886910dfe) (w 0x189e36686268a63 0x48445fc1d90569 0x18fc33181790456 0x6e414446638c32)))) (q (q (q (w 0x1472461c0e91183 0x22a437648c58afa 0x23261238308918f 0x232e42184890edd) (w 0x233633386f30c89 0x233e18f83230a39 0x10c2468c3c9097d 0x16c441648d381d6)) (q (w 0x16ec41a48d58b5e 0x5e246bc8d510ea 0x16fc3e248d98266 0x16cc3d948db8b62) (w 0x1ef246dc8db106a 0x21d246ec5af0b66 0x237e46e87c50b7a 0x1592470c1e10455))) (q (q (w 0x1bb418484bf0b9a 0x422e6c6810d86 0x16bc41f48e384be 0x239e00f804891cb) (w 0x23a61ab835f0861 0xd22475c02d0379 0x18429048ed86ae 0x7b429c88ef8476)) (q (w 0x23ce466817891e3 0x1a0247ac0d502f5 0xc1447bc2a5115e 0x6043f648f9857e) (w 0x23f629a856c91f7 0x147247fc4550bb1 0x22540bd49018a6a 0xb5c3f14895860e))))) (q (q (q (q (w 0xb8c3e449038ffa 0x1b12481c90305da 0x12f4482c70b0e1a 0x242627985d2920f) (w 0x1c22485c8010021 0x1b34365490d8c32 0x12f4488c687121f 0x1a8e37986a29227)) (q (w 0x19a448ac6cd0d49 0x246611683b5122f 0x12f2486c90d0c7d 0x24760ba891b9156) (w 0x247e385870d0d05 0x248609c813d0021 0x1b0c491c7130d69 0x249e30a8676924b))) (q (q (w 0x1904494c70d0ce5 0x249e49386ba9257 0x24b63e689210fa1 0x4ec497c8050021) (w 0x24b6496813f026e 0x42498c9230e11 0x1f9c00849339046 0x24de4048010926b)) (q (w 0x1a5a49cc7cd0021 0x24ee32a83250c1e 0xc1a227c44f08a5 0x184c33344539222) (w 0x24f6342822d0ccf 0x5260a5800b0291 0x52e006800f0289 0x24fe18f832108ed)))) (q (q (q (w 0x250626a84d70be1 0x250e41b85b11115 0x1bda31fc8b90c7d 0x424a2c5650c2e) (w 0x185c33549478f62 0x252e0f5823a9293 0xce24a6c5bf0f8d 0x1c34385494f893a)) (q (w 0x191e30a864692a3 0x6924a9c4550bad 0xa4442a495583a6 0x19324abc7b70fda) (w 0x25660cb866f0e0e 0x256e41385b110a9 0xc924aec82b0349 0x135c2f9495f8d1a))) (q (q (w 0x21b40d2496189aa 0x1f3c2d887e090db 0x65c307865492c7 0xc9413586970c1f) (w 0x25962c985d68cab 0x25524b3c2d50615 0x175c2ec84d70b2e 0x25a645486c292ab)) (q (w 0x7dc11c496b845a 0xc74190843292db 0x25c60fb852092df 0x25ce3fd85ad0ff1) (w 0x25d63d685b30ff5 0x25de3db85b310a9 0x25e641385bf0f6d 0x1a7a4bdc93d060d)))))) (q (q (q (q (q (w 0x25fe361897d8e26 0x260e25e8981876a 0x174a4c2c70d0d6d 0x1a8c32249878b26) (w 0x15c24c5c3b51313 0x59c066498d8a82 0x5ea0b3c2790816 0x1a941da42799316)) (q (w 0x52403446158c2a 0xafc15e87748d4b 0x1f6415e876a931f 0x1dc415e87de9323) (w 0x2296452817a9327 0x424acc9590539 0x25bc00849958f2a 0x266613a80cc932f))) (q (q (w 0x20e24cdc49f02d5 0x16124cec765024e 0x5ea4cfc4d109ae 0x13fa4d0c22d119a) (w 0x268e2b8856f06c2 0x20ca4d2c1b30479 0x26a62dd89a78b6a 0x26ae3ec81250ed5)) (q (w 0x26b626984d70ba9 0x26be1af83650ae5 0x15944d8c6130de1 0x215c24588389367) (w 0x87c29049b58eca 0xe942a849b7842e 0x1c4c36d49b989aa 0x26f60f082a89377)))) (q (q (q (w 0x91418449bf858a 0x270e49e83089383 0x2824e2c8c70ac1 0xc124e3c05900be) (w 0x6ac41f49c9923e 0x13542a749cb8f6a 0x273638286008a9f 0x273e0cb80030c96)) (q (w 0x8ba0eec1dd03c6 0x226c18349d183c2 0x91415f889b8456 0x180c300800293a7) (w 0x180e36d850a8c03 0x180a36dc9510ddd 0x161c2f046038c32 0x275e386866493ab))) (q (q (w 0xbec18549d98ce6 0x1f840f087a693b7 0x185e30b867893bb 0x1c22263c4d1098d) (w 0x1942924679915e 0x18429249df80c6 0x14d428f49e180be 0x1a7e45c869e93c7)) (q (w 0x12a2309c6130d09 0x184c37848b98812 0x1bc629a85f08c27 0x11dc24cc499129d) (w 0x27164e2822a929f 0x1b7a4f2c4050b4d 0x85c11d46df8de6 0x27a60f0850a93cf))))) (q (q (q (q (w 0xfa24f5c70d0db9 0x19cc15449ed87fe 0xa92308c611056e 0x231c11549ef8c2e) (w 0x1b764eb86dc918f 0x11fa4ebc4090bed 0x1aa24f8c31f0642 0x1fda354c68d0e0a)) (q (w 0x91439649f38ae6 0x89412389f58f46 0x27d638c89f493ef 0x11fa4fcc5290bc9) (w 0x14a42b149fb87c2 0xa4016843293fb 0x2806201833893ff 0x280e20283670671))) (q (q (w 0xbca502c5270ae1 0x1c343504a0784e6 0x161c2e946738ce6 0x139c2ec4a0989ce) (w 0x19ae4a2866a9417 0x179239ec73d0021 0x1a3230cc6190e12 0x1a361928003139a)) (q (w 0x16aa4a2c5570989 0x65a4e6c5ed04f6 0x10142f8493b9276 0x283e0d5882c941b) (w 0x1312508c617054d 0x10c19c44c589a2 0x114c25d4043833a 0x12ac19984ac88a7)))) (q (q (q (w 0x12b636686f48957 0x11ea509c3e10859 0x234a50ac49d06f2 0x10242c248d3889e) (w 0x28661ef8479142f 0x286e27c84510ba5 0x287621983590859 0x287e1d183ab0149)) (q (w 0x288607780f10021 0xfe41cc82151275 0x178c2f282950532 0x1c24182815302aa) (w 0x12ea1fcc6810c72 0x288e0bb86399156 0x27ec23b81210902 0x11e2512c3e10962))) (q (q (w 0x512513c47f073a 0x5da514c0bd055e 0x1c343204a2b81ae 0x28be4958178945b) (w 0x28ce15f8a31854e 0x1a361b783750d19 0xfe6167812707f1 0x28ac51ac92b0551)) (q (w 0x87c2f84a37824a 0x11dc03283849473 0xb3c1824a3b88f2 0x9dc2c085a6947b) (w 0x118c30c86b4947f 0x290629485068c33 0x290e010835d0091 0x1f1a522c1810619))))))) (q (q (q (q (q (q (w 0x28b435b4a47857e 0x4cc233889f145b 0xdcc09384669493 0x29362a283389497) (w 0x12fa527c9af0ade 0x294e0bc8a519156 0x4940bb4a558782 0x29c00e804894af)) (q (w 0x121c233401d8156 0x296e49284ba94b3 0x14ec28e4a5d88ca 0x12b625686ca94bf) (w 0x1b2e27583c70abd 0x12f2530c3bf0ac5 0x25fc1d84a63877e 0x5da533c4bf14cb))) (q (q (w 0x11342eb4a6994a2 0xefc2af4a6b8b2a 0x29be2de878e94db 0x29c63d385af0f3d) (w 0x1e5a539c3bd097d 0x16bc3d34a758b76 0x29e636284ba94ef 0x29ee3cf8a6b14e9)) (q (w 0x291253ec1b70511 0x1a5c1924a7f85ae 0x2912540c3bb0d2f 0x29ec53b4a4585da) (w 0x247c2f24a7b8f3e 0x2a0e1dc84bc923f 0x10aa542c1fb11c5 0x22ac0bb4a878692)))) (q (q (q (w 0x2a2e0c283109513 0x2a36215802b0859 0x1e7a547c2c5054d 0x12da548c7970b76) (w 0x1762549c55f095a 0x12dc54ac4e7086a 0x2a1a54bc3bf0abe 0x29bc3cf4a87951a)) (q (w 0x33c0998a689533 0x1e442158433086a 0xb401582889537 0x1b143778a968057) (w 0x16ac2ef870b0e1a 0x1e743d485850b0e 0x10d42738a92952f 0x29dc54ec5d70baa))) (q (q (w 0x95454b857f077e 0x1e7c3d185271532 0x14ec3d484870a6e 0x1e743ca8a7b0672) (w 0x12c453a4a978f36 0x2a5c3cc84771533 0xce43cf83a9073e 0x29ee3ce879514f6)) (q (w 0x149c1df85811539 0x12f254bc7a314f6 0x121c54b4a9d924a 0x29d254bc53b0f52) (w 0x2a5c54fc33907ba 0x1e7c53d87950f3a 0x2a5e3cd879f14ee 0x1e7454b8537153d))))) (q (q (q (q (w 0x2a5e3cf8a7b0f2a 0x2a5c3cc83e114e9 0x17fa53dc79f14f6 0x16042eb4a978aa6) (w 0x2a861df84b6953f 0x2a82348c6910649 0x1c2e385870d0d8a 0x96c54d802b0691)) (q (w 0xefc3cf8a6f0f2a 0x3c4144402b8f46 0x1e424ffc9ff1537 0x164c2f84aa18266) (w 0x10cc0678a249547 0x1e5454384350692 0x1e7c2de878f13fe 0xce4015879906f2))) (q (q (w 0xae3cd879d0f2a 0x1e44512c1330555 0x1e3c258879904b6 0x2a960ec879f0b7a) (w 0x10bc1a4802d0511 0x1c4c36184b7086a 0x1e3c3ca8aa50ce2 0x1e6c243879f0b7a)) (q (w 0x175a338c4b10f32 0x148433884250afe 0xefc2fe8a7b0a3a 0x10ba552c7a30f36) (w 0x12dc3c984350676 0x1c4c38686c30d42 0x4cc23386b50d6e 0xdf4510825b0f22)))) (q (q (q (w 0x1e542438aa506da 0x1e6c1df84b10f32 0x1e7c2de878f0f46 0x76445882a48d6b) (w 0x10d42908791096e 0x12041ce82b704b6 0x164c55185f30bae 0x16f43c786b50f52)) (q (w 0xefc2fe879f14f6 0xce401587a30f36 0x1e7c53a879d0f2a 0x1ad60e984fc8057) (w 0xa2235bc5870bc5 0x4cc23347138d6a 0x10cc076845c9163 0x1a541924aa58856))) (q (q (w 0x161413b85aa8d2b 0x1e7c0158a76954f 0x2aa61e585708057 0x692555ca970055) (w 0x26dc2b68aad89ea 0x17cc1ce83a304e6 0x2abe2a985931546 0x1a2c067864902f5)) (q (w 0xecc4bf84bc8c93 0x15c2559c3c11563 0x7ec5504ab58aa6 0x19c40678a21123a) (w 0x2ad41dc839b0a42 0x121c2a985bd0f1e 0xce40158aaf0f52 0x1e7c3ce8a7b0f2a)))))) (q (q (q (q (q (w 0x1e7c3cd8a751556 0x17fa338c79f14ee 0xc92510c5531532 0x28843cc46a98d52) (w 0xae3cf802b0ce2 0x175a338c981097d 0x1b3435d498188ae 0x1b360a1847e8d77)) (q (w 0x1e7c53a8a6b0055 0x121c2f887a88057 0xac53b4a218902 0x85c0fe402b8f3e) (w 0x19e42f14a77855a 0x2aae19d83b49533 0x131a4c5c98b02f1 0x74447344c78646))) (q (q (w 0x266605a899891cf 0x169a1f3c32107cd 0x135c2d445a789ae 0xfae19083ea8b53) (w 0xfa21c1c31f0705 0xc741a443e98642 0x169626b85a48693 0x15322d5c4d70b55)) (q (w 0xc7c1c2454d89aa 0xe0618f8380870b 0x22da1c3c31f070d 0x134c27d48b7863e) (w 0x13f626984fc89f7 0x15222a8c4d50aa1 0x13542a5454989aa 0x13fe26984fe8a97)))) (q (q (q (w 0x27d24fdc4b113f5 0x135c50149f585fe 0x27b619089ec9407 0x28fa4f2c4d713c9) (w 0x10244e64a3f89ae 0x79e0c881e6939b 0xd122c8c4cf0b21 0xc5c1bb4345862a)) (q (w 0x13c626584f086ef 0x6ba2c7c4cf0b1d 0x133429941af831e 0x14be266852e8a67) (w 0x7921ecc31907b1 0x63c0d841e58322 0x64e0c984c28363 0x23c2261c0e914f9))) (q (q (w 0xc7447648f18aaa 0x7760c881dc91db 0xa346c3170d19 0x1834001460b8c16) (w 0x181630280028c1b 0xa303c6070005 0x192c0cb40038c12 0x192e32681968c13)) (q (w 0x65a326c64f032d 0x194c0cb464f8ca2 0x19463478324832f 0x18ea192c6930649) (w 0x1c0c317463b8e1a 0x189637986248c5f 0x18c2314c68b0c51 0x1a2c31e46318d16))))) (q (q (q (q (w 0x194e38286988c7b 0x18ca315c7050c55 0x1c1432b46338e0a 0x181638386048caf) (w 0x1942325c7070c95 0x1bfc30e46518e0e 0x181e37f86068c3b 0x1a42326c6ff0c99)) (q (w 0x1bac30f468b8dfe 0xe37580028c3f 0xc92327c6eb0c9d 0x1b0431143258dd6) (w 0x182e360860a8c47 0x1972347c6c10d29 0x19fc33e465d8cfe 0x183633f860c8cfb))) (q (q (w 0x64e264831b0325 0x251218dc3230989 0xffc51f44c989a2 0x1a4626b89cc8cff) (w 0x42349c3230021 0x202c00846958efa 0x1b0640681a48d33 0x42375c8110021)) (q (w 0x205c00846f39036 0x1c0e3af80108dff 0x42382c81f0021 0x1c8400847079026) (w 0x1a864c286a08e1b 0x15ca390c929054d 0x15c42a7819909fe 0x202e0948a8e8ebf)))) (q (q (q (w 0x19e615386790bc1 0x11a2406c01f0379 0xaf4182494586e6 0x28fe2628584939b) (w 0x292253ec3a90ae1 0x184c2b14a8f86e6 0x140c2f34aaf860e 0x26144a882a908ce)) (q (w 0x28b40bc45e79252 0x285e1fe8a16956f 0xedc55cc98902f1 0x2af651684689577) (w 0x2afe2fa821f0a99 0x5ec06f80db0c19 0x2b0e166860e9583 0x4a42f2893108cd))) (q (q (w 0x292a562c2c50916 0x26c42b14ac78916 0x2b2e05d83e69593 0xaa2566c0c107cd) (w 0x2ae41d94a2f945e 0x2b12567c3c31573 0x2652562c52906e6 0x178a568c0ef01e2)) (q (w 0xd0c1da4ad392a2 0x2b5e29385de95ab 0x1902486c90d0bbd 0xdcc30c4ad395a6) (w 0x28b423246198a52 0x2b6e50285e495b3 0x2b763d285b50f3d 0x118a56fc6a3076d)))))))) (q (q (q (q (q (q (q (w 0x1a7c1d84ae186e6 0xb8c2fa469f8abe 0x2b96067843095c7 0x1ba2573c0250021) (w 0x84c374c52f0d1e 0x2dc032899495d3 0x10b4546847708f2 0x2bae0928178932b)) (q (w 0xc3a576c9510bc1 0x14a42af4aef85aa 0x167455f85f095e3 0x2bce1b68476957f) (w 0x159257ac5870bad 0x119257bc3090c26 0x17da57cc1270916 0x9ec2d34afb84f6))) (q (q (w 0x14ca57ec5f10bee 0x692299c5070416 0x1aa41ec4aff8f3a 0x2c061eb8ae08d53) (w 0x2c0e25184a50671 0x17fa506c4031419 0x25442ef4b05883e 0x2c2629485de960f)) (q (w 0x10c421580bb07d5 0x2c36373852e9617 0x15b2587c3d708c9 0x15ba588c35b06ae) (w 0x1612589c57106c2 0x10c258ac59907ba 0xe341d84b1781da 0xa640cb4b19871e)))) (q (q (q (w 0x2c761cf83849637 0x125a58fc3bd0d1d 0x147224bc68b0d7e 0xc4235fc53706f2) (w 0x154c47e4b218306 0xe541c6850691fb 0x12c41f089948a0f 0x1b6630786d8932b)) (q (w 0x2c8e4fd813d095d 0x178c592c9050975 0xc1448884ba964f 0xcb41978b229653) (w 0x2c8e1f0802b06fe 0x11ea595c13d13f5 0x46a596c14306fe 0xdb41d94b2f9332))) (q (q (w 0x33c45e81769663 0x14d446286f09667 0x2c4421548c58aa6 0xd7c1b288fc966b) (w 0x154c29a8b35166f 0x7ec09d82b4966b 0x11e409082a69673 0xfe624583f89677)) (q (w 0x149428e81f10aa1 0x2cfe0f882b4967b 0x19045a0c98515f1 0x2d164c483b29687) (w 0xce256ccad902ed 0x17525a3c49f0936 0xd1c2184b498b0e 0x12f448285e49697))))) (q (q (q (q (w 0x17c25a6c495058a 0x10d42eb4b4f8a82 0x2d4e279833896a3 0x2d56228844d0671) (w 0x2d5e22c84570671 0x224620183a31121 0x175a5acc4f30bb1 0x26dc2fb4b5b8b52)) (q (w 0x14ec19c4b5d8a7a 0x25c07d817a96bf 0x2d8615f830481f7 0x299a5b1c2bf060d) (w 0x10d419d842115e6 0x167c2ea44218962 0x297e1bc8a5e95e7 0x2d9629e82e10bed))) (q (q (w 0x2d9e2cf82dd0be9 0x14ec2fb82b10a45 0x98a158c379142a 0xac250ac2b5017a) (w 0x157a158ca5f0bfa 0x1b244d885df1412 0x16a2504c6c512a2 0xbc42fb4a5f84f6)) (q (w 0x13d42ec4b698a7a 0x2db601f811c96d7 0x2dbe27e819b0b51 0x29025b8c4f915fd) (w 0x151c2fb4b739376 0x2c142a9871296eb 0x16f43cb878f0846 0xac3ce879f0b76)))) (q (q (q (w 0x16042ea471386ca 0x16ec3cb84510056 0x2b7453887130f3e 0x9540f98b70960b) (w 0x2dc62148ad10056 0x160c015835b085d 0x15c25b8c5ff16e2 0x96c3c84b778772)) (q (w 0x2a74233813316f3 0xac1ad842a96f7 0x2dee1df8b7a96fb 0x14825bfc5970bad) (w 0x2dc61b6851d16e2 0x2a742314b7b96f6 0xf5c5bb8b711703 0x2dec3d184f30056))) (q (q (w 0x282650484bc8057 0x29ec27987a3077e 0x1ea4243802b0a4e 0xae3cf85bd0f1e) (w 0x1e7c2de825b0f1d 0xf5c54e84651542 0x154c3d183bf16fa 0x121c582802b0bfa)) (q (w 0x29d45388add0f52 0x27242f1402b8f3e 0x29c401585d89393 0x2b44537402b960a) (w 0x12c4591842d0f3e 0x1e64548899507c2 0x2b743cd8b050056 0x164c38985d48057)))))) (q (q (q (q (q (w 0x2a8a389c5930bae 0x1c4c01549958932 0x2a4a015ca7115ba 0x118a389c3bf0a52) (w 0x29d61eb8a6f94b6 0x2b743ca84c50b0a 0x10d424385d106e6 0x1b0a549ca710f42)) (q (w 0x1c4c25b84d916e6 0xa842864aa1877e 0xec423385e309be 0x25f449189bb12a2) (w 0xdcc25b86c30d8a 0x17545384b05890e 0x2dc62a285749647 0x177c38489231161))) (q (q (w 0x2c141dc85750a4e 0xdcc2438aa10f46 0x2b74591858716f2 0x10d43cf85bd0f1e) (w 0xac3d48a930f42 0x10d45374a938f36 0x15642ff4aa187ae 0x2a845108541160b)) (q (w 0x1e542628585083e 0x1e545aa87a106e6 0x2b7453885930f3a 0x1e6c0158a931522) (w 0x28862eb8a70898b 0x28261df85291411 0x2a7452c4a93890e 0x121c12d87910266)))) (q (q (q (w 0x1e7c2de878f16ee 0x16045434b238a8a 0x165419c8b230bfa 0x13cc5bf8aff1442) (w 0x1e5454987a309ea 0xdcc5388add0f3a 0x12b425e4a218f42 0x28842ec8a709527)) (q (w 0x2b744b28a910f52 0xac3cd84c514e2 0x1e542e88a3e898b 0x177c2c38a3e9443) (w 0x14a425b86c512a2 0x4f45684aff877e 0xb1419d87550866 0x185c4be82a70762))) (q (q (w 0xf8425b86cf0d86 0x1d5609084b115ba 0x2b461d4839f08ed 0x177a591c3b90ae9) (w 0x185c4a882ab0a06 0x12dc3aa86cf0d8a 0x1e3c12d87911646 0x28fc2c3879f0b7a)) (q (w 0x1e845108aff0f46 0x2b445138121086a 0x1e543ce8a7116aa 0x1d5656e83e10962) (w 0x1ea43c7c49d1545 0x12c45aa8ad10eaa 0x29c43ce879507c2 0xac3cd8a9115ba))))) (q (q (q (q (w 0x10ca3aac4c50f32 0x10d42108a69019e 0x108625884790242 0x10841df8b230f45) (w 0x12c45aa8ad11442 0x10863ce879507c2 0x2a423c8c90f0dc1 0x1e6c5388add0842)) (q (w 0x120426287990056 0x2b445aa402b8eaa 0x12fa210c3e10962 0xd6c5434755921e) (w 0x1e5621587950f3b 0x17623cfc3a30671 0x2a441f084b10f2a 0x1e640158a7115ba))) (q (q (w 0xefc578402b898a 0x2d54210878e898b 0x1e3e2a185f28843 0x126419c85411545) (w 0x2b342c2479587be 0x1e8600280f28f33 0x7f23d1c5370671 0x16742eb47a98436)) (q (w 0x28fe1ff83389443 0xce2538c4f50379 0x14e42b84a918b3a 0x2afe55f8338959b) (w 0x2b060bc81231581 0x5ea568cb4708f5 0x61c1884add819e 0x2bfe2c485e295e3)))) (q (q (q (w 0x183a591c32f0951 0xc245b9c24b049a 0x2dee090817896f3 0xc325bec0e102f5) (w 0x1bec2c74b838306 0xe7450046fb8d1e 0x9c41fa86fa970b 0x2e1e2ca858484e3)) (q (w 0x9c42ef4b8987ba 0x283419c42718bca 0x1b3a5c5c535166e 0x9cc13048a39146) (w 0x157c25684be971b 0x2e4621d84be971f 0x2bf25c9c3fb07d5 0x159257ec3330a82))) (q (q (w 0xf244688b95895a 0x2e662cf85d6972f 0x2b1a5cdc59f0be9 0x2adc5254b9d956e) (w 0x2e7e20285a8956f 0x2e5425f4ba18baa 0x2e8e1df8564972b 0x298a5d2c12908c9)) (q (w 0x12545314ba7921e 0x1f1c17187569753 0x114a5d5c4870912 0x7d415a4bad890e) (w 0xe4c1fb8654975f 0x5540a981cb041a 0xb3c24a8452841b 0x2ec636784bc8cab))))))) (q (q (q (q (q (q (w 0x2ece243891316c5 0x119a5dac2c50bc9 0xf0425e4bb786e6 0x247e48f8b629773) (w 0x17925ddc5bb0f79 0xa6c5944bbd841e 0x110449d4bbf8892 0x4ac097860c9783)) (q (w 0x2f1616483049787 0xb24182826d0bc5 0x9041218608978f 0x2f2e069844a9793) (w 0x2f3609681310c15 0x2f3e15c82930609 0x65a4c6c3cb1319 0x17625e8c2410486))) (q (q (w 0x692521ca4303aa 0xf0438d4bd38f76 0x2f5e09f82b497ab 0x2f6620283fb0b09) (w 0xad25edc0890479 0x9145d94bdd83ee 0x2f861fd83e697bf 0x11da5f1c2730be9)) (q (w 0x17825f2c47b017e 0x2b2a5f3c4bf120a 0xdcc2864acb87f6 0x147c1cf838297d3) (w 0x25fc1d94beb8a4a 0x5b25f7c4bb17db 0xc325f8c2e3026e 0x2cc0b9430d85ca)))) (q (q (q (w 0xda400e4bf382de 0xce25fac0ab03aa 0x1ec44714bf786ca 0xb541698bd297f3) (w 0x2ff605e82b497f7 0x20a5ffc6c30975 0x30060b5816d043a 0x1d0a601c12702f1)) (q (w 0x255e147895708aa 0x11e2602c2b7060d 0x69c1164c078932 0x17645b785d69813) (w 0x30264a48c0896df 0x8b2605c1991345 0x784463466b8cd6 0xe6c1e848c793fa))) (q (q (w 0x303e13982fc981b 0x1e7a608c0b90021 0x1e7e23f847b07fa 0x304e2c2827704c1) (w 0x10b460ac3590691 0x30661f18c178866 0x306e1f082770b09 0x98260ec209139d)) (q (w 0x155411d4c1f9836 0x255e4ab87b69843 0xa92611c3a90aa1 0x1ea428e49d993b2) (w 0x1b7428547a98a4a 0x309627e85d48dbb 0xa240de819b04c9 0x6b40d489ce984f))))) (q (q (q (q (w 0x17cc1d484a88353 0x92438e49cf8bea 0x30ae4d688689853 0x10c2616c4350ba5) (w 0x1aa617c36506b6 0x1ea2618c6070c42 0x17b452f4c338aa6 0x10b40138c14986b)) (q (w 0xea42914c378866 0x30ee10f85509873 0x30f661380250511 0x226a4ecc9d9045d) (w 0x9145b14c3f848e 0xfa41fe847a9883 0x6ac4264c438d9a 0x311e2908840988b))) (q (q (w 0x17523d1c9af0f45 0x9840d18bf797ee 0x148c15682609893 0x17c42f9839d04e6) (w 0xc845fb4c4b8a76 0x164c2c280c11896 0x175c2e08c2b17b2 0xe7c2924bf78b26)) (q (w 0x107c3cc4c4b8a3e 0x161428c83790bfe 0x91c4e2451997b2 0x31362dd87f2938b) (w 0x27164e28c4f8fd2 0x20c4628c5bb10e1 0x149c53d89c518a7 0x139c2ff851d083e)))) (q (q (q (w 0x1eb253dc3650b0a 0x1d9262ac7f30b7a 0xefc42b883915f2 0x22a44c286ed0aca) (w 0x3154123822b0cca 0x1cec47a87ac98af 0x252445e822b048e 0x213262cc4bb0d9e)) (q (w 0x316462dc7b70b7a 0x315c03d83af0902 0x316621a845513f6 0x1d943f682cf187d) (w 0xcfc1da4c3f90ae 0x15743f487f318bb 0x25244be822b048e 0x30fc25d86cf0d86))) (q (q (w 0x11ec240849f138a 0x10d41eb8c590f32 0x2f641b2833909ce 0x157626985850642) (w 0x1c9c4e2c3c30ac9 0x8ac45486ed1746 0xac273855d0e32 0x1f042de88708abb)) (q (w 0x17f4288855d187f 0xab4185851914f6 0x2fdc0ec81f70566 0x134c1908bd90672) (w 0xd9427e819b04c2 0x2e3a288c5850182 0x30fc62d8519877e 0x5ac18882fc8abb)))))) (q (q (q (q (q (w 0x1576293855c94f7 0x12fa5c7c3c30e4d 0x31661df8bed97da 0x148c1b68c3f18b6) (w 0x157627384350aba 0x317e06a82471149 0x1eca288c5110ab9 0x1ef22aec5bb0b7a)) (q (w 0x31862ae882d0b7e 0x1752631c3bf097d 0x4943b745118a22 0x125425d4c658fba) (w 0x14741d283ce98cf 0x17f420f879908ea 0x31a61af8bd90b0a 0x148c0cd82b304c1))) (q (q (w 0xde41d284fd0f3e 0xc841e785d5135a 0x31a42c2835f0182 0x354452479f8a22) (w 0xc2c62b8c3e98d7 0x32c0b885d509ce 0x2fdc12b82ad0566 0x161422a80c107ae)) (q (w 0x148c0ec83a70746 0x1e641e783a50736 0x14441af8bd90f3e 0x9840cd8c248f3f) (w 0x30943cf802a984b 0xd7c63485ff0aae 0x14462c280c10a22 0x69419c84f90ba9)))) (q (q (q (w 0x149412b81f109aa 0x1afc23a8c490a3a 0x2a5c2a9841f0f32 0x3041908bd90a22) (w 0x14e428f44758b0a 0x16f43e345118aa6 0xefc1d9479f90ee 0x31262dd8826984b)) (q (w 0xad223ac4750bad 0x30ee625851f1876 0x7960f2860b0cc1 0x80262bc8650349) (w 0x1f5c0d24c69842e 0x8e402e8ae698db 0xad45fe8ae78476 0xfaa638c1e918df))) (q (q (w 0x692238c47107fa 0x15545734c738fe2 0x31de2aa823898eb 0x15bc2b983a50a9d) (w 0x11fc513838498f3 0x275e4eb85a6870b 0x302e2a185551815 0x1dd22d2c9d70b49)) (q (w 0x15924ebc4870912 0xccc1e84a939526 0x1dcc224873498f7 0x211c224874098fb) (w 0x13fe61784fe98ff 0x32063e984890eb1 0xec2641c5350add 0xdcc1d94c8586e6))))) (q (q (q (q (w 0x32261f28c16990f 0x118c19d8adf0d71 0x322e1e084be95bf 0x2122646c55717d5) (w 0x323e4eb8763092a 0x17ca648c5530635 0x1844fd4c938b26 0x325e1d4854c992b)) (q (w 0x26d2646c1f71919 0x325c2fa49b5991e 0x6d45ed4c978be6 0xd842b583ce836b) (w 0xa411e4bdb874a 0xa2460885fd0046 0xe8c24c84a89933 0x144264dc4091606))) (q (q (w 0x94c0d284c703da 0xd9435a4c9d84ba 0x176264fc5d50bae 0x16a4202832f0d6a) (w 0x540194ca1993e 0xcbc63d401586aa 0xf4c19683d498f7 0x8f402f820087a7)) (q (w 0x328e2bf84c687ab 0x2f5a652c041022d 0xb641854ca785c6 0xd5400b80329953) (w 0xf0404b84bf076a 0x14d457d86f0802f 0x17cc64d85f68067 0x326e032814495f7)))) (q (q (q (w 0xa22655c4f50ba9 0xf3419c4cad884a 0x32c609f8478995f 0x2f82659c2ef0be9) (w 0x7842844cb596aa 0x32e648b822c996f 0x53265dc4810bed 0x67c17c4cbd80ca)) (q (w 0x241c2f142f785ee 0x10ec21f874285f3 0x1d3c21e8854887f 0x112439f443f887e) (w 0x3041324907904e 0x330613b8581197f 0x330e1b08c2109f9 0x10fe21f89071069))) (q (q (w 0x242a483c37310fd 0xda40524cc5932e 0x1e763ce842a998f 0x8e2664c2eb0615) (w 0x2e41324ccb80be 0x155c2ff4ccd8512 0x66410f89a2999f 0x334e1a4843099a3)) (q (w 0x23ba66ac349085d 0x332c11e48ef83f2 0x15c1d680829997 0x335e0b681730bee) (w 0x31e42ea84050f45 0x13d463c47a38bb2 0x10ac1ad85d899b3 0x10d42ec843e99b7))))))))) (q (q (q (q (q (q (q (q (w 0x134c22d85d299bb 0x337e19884d7066e 0x338624084791369 0x212671c3bf0f81) (w 0x168419c4ce580b6 0x339e063811e8b43 0xce2674c3bf14a5 0x2d5c67345a38b46)) (q (w 0x132619184c899cf 0x30d2565c4231595 0x2fc2384c358812 0x1ad626986b488e3) (w 0x1afa446c4b11119 0x155c4b846bf8aa6 0x2e1618f8b8492e3 0x2dc200ac1c70029))) (q (q (w 0x68460541c78796 0x302e2a98c8296e3 0x305a4abc2ff12ad 0xc8465a4c838bfa) (w 0x23be2ab88ee996b 0x234a66dc45119b5 0x24fc51d48d38012 0x2a9e4cf8aa69477)) (q (w 0x1bea354c3190d51 0xc843ca46fb899e 0x7960c881e48f2b 0x30da64fc9ad193d) (w 0x74c1444ceb8046 0x33660cc8cd899db 0x293a673c1a319cd 0x63c0d44a4f8342)))) (q (q (q (w 0x234002808e8353 0x147c0338382811b 0x1274158408f8a3a 0x33be10d854c8563) (w 0x33c619f83c10769 0x33ce00280070289 0x272267ac5bb0fb1 0x31a411b4cf7859e)) (q (w 0x33e629a87c098d3 0x12ea67dc2131275 0xb9c1854cfd921e 0x34061e0873299ff) (w 0x802681c3c10e2d 0x341611c8ccb0436 0x341e006800f1269 0x23a684c39b0705))) (q (q (w 0x343619a8d0b89aa 0xf5c60b4d0f89a2 0x99400381bc9a23 0x134c26a856e9a27) (w 0x345e01182889a2b 0x3466362895113f1 0x97463981eb0021 0xa22683cd0704aa)) (q (w 0x18c5734d1b993e 0x347e1b68c249a3b 0x7f2690c5270a3a 0x348e28f851d00ce) (w 0x4236cc6d909e1 0x9ec2ea4d258372 0x34a613b85d49a4f 0x34ae28f8c4b0aa1))))) (q (q (q (q (w 0x209a696c8690349 0x2d12697c8530b6e 0x1225a2c17506e6 0xeb40424d3186d2) (w 0x34d600789389a67 0x17fa69bc5430bed 0x13440d24d398962 0x34f612881a49a77)) (q (w 0x211a69fc3ff0b51 0xc2a245c7730916 0x193c33d4d4185a6 0xad403281468cf7) (w 0x10245b74d4397fa 0xc7c1948b3c9a8b 0xf842c24b3d8646 0x35261f08a8c9a8f))) (q (q (w 0x125468ccd1914c5 0x3536069860c9a97 0x1b326a7c13f08f5 0x1adc2eb4d5186fe) (w 0x27e436d89fc8d6f 0xad416f8d3c8db7 0x355626385229aa7 0x1a5a6abc1b71a79)) (q (w 0xd645004d5996e6 0xd66216843312de 0x46a500c4731a85 0x243c6314d5b81d2) (w 0x345e0128d169abb 0x357e1b0835f0bb1 0x358612d82510b51 0x27f26b1c5570a49)))) (q (q (q (w 0xee41da49fd8dda 0x12ec4828afe9acb 0x35a65d085d89acf 0x16340cb4d6b89ea) (w 0x16a41ff8a8c8b1b 0x19c4fd4d6d973e 0x24f41814d6f80c6 0x1d163a281a48607)) (q (w 0x17d220dc41b02f5 0x73449d4a399472 0xc2425e83970422 0x1b0c04a8097060e) (w 0x10e421b86250d02 0x5e452a86451126 0x10dc49d4d718782 0xe5c10881cd06aa))) (q (q (w 0xc1c18484bf097a 0x1a043618095012e 0x73632288930c4a 0xa22108c85d0349) (w 0x136c4e243558366 0x4cc322898b1362 0x2ff242ec3c311b2 0x15041e84d7383d2)) (q (w 0x15d26bac56f0ae6 0x2740404d778736 0x15c42fb822302c6 0x1b043d485430406) (w 0x206006831f0652 0xce42a08afb0ae1 0x167c2ce84c70102 0xdcc5f740818b26)))))) (q (q (q (q (q (w 0x58e2da86ea813b 0x16d43de46c18de6 0x20fa6bcc7c317df 0x3a40c34d7b8b6a) (w 0x4943b14d7d8512 0x36060bc88d91aff 0x1f7c6c1c5b50fb1 0x78436e88e09b0b)) (q (w 0x2d262738b488dbb 0x17046c3cc2b0349 0xc2c17382eb1b13 0x20cc2da882c9b17) (w 0x784092876c9b1b 0x190449482a5054e 0xac6c28d8f9b02 0x22dc2fe855517ca))) (q (q (w 0x164c2ce856f0aea 0x17542ec85ed0bd6 0x67417682d9056e 0x362c18584f51816) (w 0x36462c985d497cb 0x21bc4278cf1105d 0x1a8c11781e10e56 0x36146c086450cce)) (q (w 0xac22a8c0b1b22 0x75c0d382d90aaa 0x17ac2b785d90226 0xc4417681870baa) (w 0x33c66c584f50616 0x33c44f685fd129d 0x17641e884550652 0x15bc2ba8d5f181a)))) (q (q (q (w 0x2f940ce85d50bd6 0x13d418881871b22 0x253e18582ed1b16 0x1f4c3e884890139) (w 0x20fa04ec7db0eb2 0x143409488450982 0x1b0c30b89bb0552 0x122425c44c18d9e)) (q (w 0xdcc41c44b98982 0x33c627183b48983 0x21ec6c2c5b510dd 0x357c1e583389b27) (w 0xc2c2f5859d0aea 0x36566c584f5033a 0x253c60588130baa 0x35fa6cbcd8b09ea))) (q (q (w 0x32ac6c54d7f8266 0x10d40f084b89957 0x24dc2ec802b06e6 0x28ec49789390e06) (w 0xca42fe85550772 0x15d40048321001a 0x17b42f58d950ade 0xadc4a78d971956)) (q (w 0xc2c60582ed05b2 0x362c27a8d9117ca 0x17b62a989e28973 0x2f4a4a7c5bd0dd5) (w 0xb642f949e38b7a 0x32ae2aa802a97cb 0x362e2db85bb10e5 0x21ca4a7c94f128d))))) (q (q (q (q (w 0x35e46cac5b90b7a 0x36662de882c9b2f 0x20fa6cdc5bd0e8d 0x12244974d9d8b7a) (w 0x20a6cfc703126e 0x36860b9816d00ae 0x368e42985ad10a9 0x369639c80d70f9d)) (q (w 0x23626d3cc870f7d 0x6926d4c22b119a 0x25a41154dab9096 0x36be42d81a49b5b) (w 0x26826d8c5ad10a5 0x1ce43ec80d50356 0x8ac48b83b29b67 0x36d62d68770922f))) (q (q (w 0x27638e83c10139 0x11e26dbc1e11b51 0x12c41f08a2706b2 0xd6c1b2888c9b73) (w 0xd5c1af888c9b77 0x36ec5c2879c9b7b 0x12c423c89f113f6 0x22b45314dbf87c2)) (q (w 0x34007814c9b83 0x371619f83b69b87 0xc126e3c247060d 0x3c44134dc9851e) (w 0x372e2de85bb0f6e 0xa94153804f03cd 0x37361d6855083cf 0x72626e81c909e1)))) (q (q (q (w 0x373e07380eb0021 0x5b40b4807b094d 0x12ec2c38b509ba3 0x134c2e94dd38bc6) (w 0xdcc4374dd589ae 0x375e1da83b3067e 0x1c664fb87190fed 0x2a9a4fbc00b04c1)) (q (w 0x376619183210656 0x18226edc221014d 0x12343474ddd8a5a 0x378614d83049bbf) (w 0x1bf2561c2c91585 0x9b437d46fd96e6 0x17841828491091a 0x1a5a6f1c52913f2))) (q (q (w 0x1bea6f2c491091a 0x1bf42c74de787ea 0x12f42f0848d04da 0x1bd4377890f12a2) (w 0xdfc292458f8abe 0x11162228a728dfb 0x2572539c4911bbd 0x3241f44ddf84aa)) (q (w 0x157c1a984be87d3 0x1104347455f878e 0x37ae0d9895c9bd3 0x4626f6c3df0671) (w 0xe542984def81d2 0x37c60fc823a8a63 0x29b26f9c4870979 0x12543b04d219a42))))))) (q (q (q (q (q (q (w 0xadc16b89f91beb 0x37e60bf80a89bef 0x272438785cb19f9 0x11143744cfd8bc6) (w 0x1a1c4a8890f0bc2 0x170c5944dfb8d06 0x1eca2e2ccfd0b8a 0x4bc3004b299b32)) (q (w 0x2c363268b0c99fb 0x14826ccc1250ec1 0x79a6fec53706f2 0x2712326c64d0cbe) (w 0xba44ae465f849e 0x38062aa85fe9bff 0x298a701c1810621 0x381e4498e058d86))) (q (q (w 0x37fa704c8bd02f1 0x24ac0be4dff85ca 0x37ca495c2a902fb 0x3743004e0b8792) (w 0x383e0928a309c1b 0x121c48e4e11858a 0x9cc1854e138266 0xbbc178895c9c2b)) (q (w 0x244e48983089c2f 0x150c2fb8b131605 0x12f42938cba9c33 0x1a1c4d8890f0ac6) (w 0xd8c2b94cbb8d0a 0x28b45254e1b86d2 0x175c1b284fc9c3b 0x388644981789c3f)))) (q (q (q (w 0x93c711c3070d02 0x8e401281be9c4b 0x4cc23d88249c4f 0x12245d24e298242) (w 0x13d45ab85d89c57 0x4941534e2d8a82 0x281e10f8a069c5f 0x2a8a508ca110d9d)) (q (w 0x164c2fa4a07940e 0x38ce2f485d29c63 0x1b3a71aca830ae1 0x38e625e8e379c12) (w 0x275271dc2eb12b9 0xea419c49d58a4e 0x5ea71ec571135e 0x4ac67e4e3f84fe))) (q (q (w 0x383606c8e0c99fb 0x178a720c2490db5 0x139c6c84e43890e 0x38ee1738e3a9c8b) (w 0xcbc1998a17157d 0x392624c85f49c8f 0x2ad2725c0c104c1 0x100c71e4e4d8a6a)) (q (w 0xc0e12283029c7b 0x20ca727c8cd0455 0x16b441a4e518b5a 0x4cc1534e539066) (w 0x395e1b988b09cab 0x12fc2c384e71859 0x26c448785e114da 0x1a0c342868712a2))))) (q (q (q (q (w 0x1d543874c2d877e 0x13ac2ec8de3086a 0xc145b1858f09ce 0x20bc1df8529185a) (w 0x15542ab882d1062 0x1dfc41487ff0bfe 0x17043e78837057e 0x1d56413857711ae)) (q (w 0x179441883b91409 0x1a0c4a88a63097a 0x2cc2502c687121e 0x7b42b885210772) (w 0x99c37d4de38a72 0x149c27a85e112ba 0xee41de85710ae6 0x257272cc5c10ffe))) (q (q (w 0x10d45bf85d909ea 0x15dc6f18e59097e 0x1a0c4a8868112fa 0x12342488687121e) (w 0x347c2904de3940a 0x7b44aa8c989cb7 0x17f440088ef1cb6 0x12fc29384351cbb)) (q (w 0x378c41883bf185a 0x1a1c487868112fa 0x5fc39f4de38bfa 0x5ec5e1816f01a6) (w 0x37943918079043e 0xef41e08e590ae2 0x1dfc41487ff0772 0x1d8424684910902)))) (q (q (q (w 0x2f0a72cc121092a 0x111c6f2817b01a6 0x3986660847c9cbf 0xce429385710736) (w 0x161c2ca84f30bc2 0x12fc21a85d70bb2 0x20ac0bc81211cb2 0x1a0444985771002)) (q (w 0x1a1c487868312a2 0x28163e78a050902 0x281441885291859 0xc14502cde3105e) (w 0x235c3e78837057e 0x1d542fe88271652 0x17f45028b289bc7 0x14e427a8dde940b))) (q (q (w 0x148272cc5710ae6 0xce44ae837903da 0x17642ca84f50ad6 0x20044158b7f0bae) (w 0x83c326456b9abe 0x2d8c15f85e5178e 0x398e19e83b48c9b 0x1bea732c20f0dd2)) (q (w 0x39942f0826d1cc6 0x25443268491091a 0x1b0c362861712fa 0x15ac21a84bf0d9e) (w 0x1ffc2808e590772 0x15dc2e0877f1052 0x72c2fe8b29044a 0x2d8c6f1855b105a)))))) (q (q (q (q (q (w 0x20dc15f8755140a 0x15ae46b87cf104e 0x175c4aa85951499 0xce42a28dde8c9b) (w 0x3414279864d17b2 0x200441585710ae6 0x2f0c519464d9652 0x2b541da833d1bca)) (q (w 0x38240908e60949b 0xce41cd8a4d0d4e 0x120421a85d70b2a 0x20a43ff84bd097e) (w 0xee4400877f1056 0x20b418d864d1abe 0x209c41b856b19b2 0x235c3aa85fd0f9e))) (q (q (w 0x65c56a860a9bbf 0x14ae2f28bc70a56 0x2b562ca8bd90bad 0x4bc0958a4d0a55) (w 0x1b14704897d12a2 0xee46ef86cf0d86 0x20bc66c831b0c9a 0x20a43ff882d0ad6)) (q (w 0x2d8c0e585fd0efe 0xafc46b8755140a 0x378c3e78827106e 0x1944358844a8a57) (w 0x38241a58e5f0ad7 0x326435386b5117a 0x163c29388ef1cba 0x123421a85d909ce)))) (q (q (q (w 0x1ffc25e84bf0922 0x1704400877f1052 0x2d8c6f18b290aee 0xafc46b8755140a) (w 0x20c41df87cf106e 0x37aa326c8270a56 0x23bc72d8c9903da 0x1782358c5fd1002)) (q (w 0x149c5368a4d9692 0x25f44d889510d62 0x193436186c90d8a 0x209c41b82bf0eaa) (w 0x14ac12a88310f9e 0x2f9a326cb2911ae 0x17642ea84350b0e 0x20bc294858f09ce))) (q (q (w 0x14ac41883bf0c9a 0x12cc6f18a0516c6 0xafc3bf88290eaa 0x235c2e087cf106e) (w 0xa92295c8270aee 0x163e0f082bf115e 0x2364326c7210c81 0x2d4a390c1330d63)) (q (w 0x1d562b885730a8a 0x1d54502c3cb195d 0x9544ae8ad51693 0x27542ba4b538636) (w 0xd46fc49d58baa 0x175c485845b1a2e 0x289c23d8cc106f6 0x13cc19c8b4704ba))))) (q (q (q (q (w 0x2ca4400882b13aa 0x49450c8761140a 0x1f3c400882b0242 0x32442c78709145e) (w 0x7844e987230bfe 0x1c844128a97105e 0xafc46b852b0f2e 0x38a22c7c7cf106e)) (q (w 0x5e468f8a630902 0x1a1c449897d121e 0x20c412383070d02 0xafc29587970b1e) (w 0x163e3e78827106e 0x8b44eac1a70511 0x1a0406788a9145f 0x182a5f3c307112a))) (q (q (w 0x65c097812b01a6 0x22f45e7817902f6 0x12fc39f86cf0d12 0x16542eb843508ae) (w 0x90439183cb0672 0x357c5f382450486 0x20a43ff8e590772 0x1e5c400877f1056)) (q (w 0x20dc15f88d70a56 0x17f43e78b29104e 0x2d4c3914caf8b1e 0x20bc66c81e113a6) (w 0x1e5c400882b195e 0x2ca441b88d70a56 0x2d4e2c785fd0f9e 0x20bc4be85271cb5)))) (q (q (q (w 0x231c3408c2d03b2 0x91c1df83071136 0x163c2fe8b531062 0xafc413852b0f2e) (w 0x14ae46b87cf106e 0xa922c7c5271c69 0x163c2f24b5383c2 0x1a0c3438951121e)) (q (w 0xef41dd8de68b1f 0x12f425d8bc70bc6 0x14ae2958d8c985b 0xddc19e83bd0761) (w 0x29a1d8c69d0d2e 0x14ac3f44caf80f2 0x327c13b8ca08a57 0x1a0445782a69a3f))) (q (q (w 0x378e09983071bbf 0x326258dcb1b0611 0x25740d98de79996 0x20042ff825516e2) (w 0x20c441a8b291ca2 0x37ae5898afa96e3 0x242a5b8cb710a55 0x13d464c81b9193a)) (q (w 0x2a5c29a8c0b11de 0x326659488011056 0x9744d7879507cd 0x164c4b2858517b2) (w 0xc6c4d483e79056 0x20c464c8b29105a 0x2c0a5b8c52b16e2 0x25946c88e3106ca)))))))) (q (q (q (q (q (q (q (w 0x327664f8de69933 0x2bce579859f1c3d 0x36342c98c9d0bfd 0x235c2ad8b291002) (w 0x2dc6295879716e2 0x12ea64ec0cf0235 0x10d44b24df98b96 0xadc24084531c3f)) (q (w 0x26a429a8c931546 0x288419c4e29905a 0x2c4c39183cb1716 0x14d471482451c9a) (w 0xc1a714c8011056 0xf9c59448f791ee 0x20b4714831b1352 0x149c55143e7904e))) (q (q (w 0x139c22985610902 0x38a64b28d91086a 0x20ca71ac48114c5 0x20b42da8e299c52) (w 0xc1c34289b11062 0x20c41238827056e 0x2dc43f488d707ce 0x26c47144e598a56)) (q (w 0x38a618386850b6a 0xaf43b08c99134d 0x20044158e29134f 0x91c41688270f9e) (w 0x235c72c83e71062 0xf9e5b887e90a56 0x391c71884a10f31 0xaf43b089a90b26)))) (q (q (q (w 0x20ac416831b11ee 0x78441882471002 0x149c28c4b71905e 0x38a415b89a69cb3) (w 0x20c4416824711ae 0x20ac2ab85530f2e 0x26524d3c7cf1002 0x139c1b285190a4e)) (q (w 0x25946c88799086a 0x6cc66685931c8e 0x20044158e1705de 0x38ba714c8311652) (w 0x120453186cf0c2e 0x38a43b089a9140e 0x20b426487cf056e 0x209c29589a711ae))) (q (q (w 0xf9c2aa88310fd2 0x26c47228a6c940f 0x149c2408a630d92 0x281c6c68c931c62) (w 0x235c41385551062 0x26a2503c52b07ce 0x363670b84f51b22 0x243c2408e1f0975)) (q (w 0xa942a186771546 0x26a415b825505e6 0x23dc12388311b1a 0x78446b8b29105a) (w 0x20bc3e78a070f2e 0x209c29583e7134e 0x364247bc2b70fd2 0x2dc44d48c930ace))))) (q (q (q (q (w 0x1e5c47b87cf105a 0x209c4d388d7140e 0xf9e1f3852b0fd2 0x23623cbcb310a41) (w 0xdcc4f448f7917a 0x27a60d98ccc934f 0x5ec0d380cf0511 0x199c323822f140f)) (q (w 0xa945b8c6750cee 0x385e26e822c9b1b 0x15ba714c0c705e9 0x85461847a38f46) (w 0x3440698399009a 0x295c0aa82a90bca 0x22f431e861712a2 0x49416286cf0d8a))) (q (q (w 0x85618883e6809b 0xe663b885890ee9 0x16263fe82450455 0x30c62d885b7110d) (w 0x121c4234e4584b6 0x7c08d4e479116 0x397645684be9cb7 0x89a72fcbcd032d)) (q (w 0xad414481d9034e 0x5ec15b8121019e 0x252445e830702f2 0x398e12282278d12) (w 0x399600481b91bcd 0x1cc2733c13b1aa5 0x8640b84e698b62 0x4d2735c2df1aa6)))) (q (q (q (w 0x1792303c6070c6a 0xa2c5e8868f0722 0x5ec466822e8c6b 0x39b63058bd0919b) (w 0x87c737c21b0569 0x39ce2da88749ce3 0x39d65e984f50f81 0x1b0c32089511ba5)) (q (w 0x13d42b94dd39126 0x39e621a8bfe9cef 0x297425d84191511 0x104420b8ad88833) (w 0x10d422944118832 0x25f420d83b48833 0x2b6636786c3117a 0x12fc20b841304f1))) (q (q (w 0x16fc5ea827995b2 0x19ee33d82d097ab 0x34f273dc25b1b15 0x43c14481d31cd6) (w 0x26b42eb85d50216 0x130c73581a49cfb 0xad402c81709cd7 0x8e44fa88949cff)) (q (w 0x74c27a8289019e 0xadc16f82ad1a7a 0x176473580111cfe 0x35845cf832b0192) (w 0x5fc12d82511cfa 0x2662735c259135a 0x39f62eb811b0b2a 0x1e8a73fc53f0a41)))))) (q (q (q (q (q (w 0x3a0612387c11cea 0xce2741c4f50f45 0x160c23a4e858712 0x16fc5dd4e878b02) (w 0x3a265ab85d69777 0x3a2e19c84f90bb1 0x103400880351ab5 0x9642eb8d610656)) (q (w 0x3a3608585d69ab7 0x3a3e0d3804f045d 0x39fa748ce7b1775 0x91444a4e9383e2) (w 0x3a5e13b85d69d2b 0x2ee425d843b0e61 0x1dcc6818b909773 0x222c6808b909d33))) (q (q (w 0x2e465dc8e99092a 0x1cb61e083bf0e59 0x288a5dcc2770349 0x10246b04e99824e) (w 0x3a7635a82889d37 0x116a74fc3ad0a39 0x175c2ea840306ca 0x331e6af8cc69d43)) (q (w 0x181a751cc5910f1 0x3d41444ea58f02 0x3aa606b817a9d4f 0x5745b38e3104c5) (w 0x20a755c2e3026e 0x3140ff81710a76 0x17dc131821b0016 0x2e408d40839c62)))) (q (q (q (w 0x25942ce82631332 0x3ab65cc803f0bae 0x692757c5930f31 0x3ab66ea8b991d5a) (w 0x1f02758c0cd0235 0x15042fb4eb3848e 0x36aa75acb030672 0x8b275bc2e105ba)) (q (w 0x3aee4e08eb98502 0x3af6441853510f9 0x3a6275fcbcd17a1 0x91c4284e998912) (w 0x4fc5b380829d83 0x62c65384a105c6 0x67c10d8a149d87 0x16141918b56942b))) (q (q (w 0x17f427a856e9d8b 0x2cfe1708b3e9d8f 0x12f2737c2e11cdd 0x91444d4dad9b5a) (w 0x16746f587549d93 0x17f41708e6f0f1e 0x3b2e1708d369bd7 0x3b2a716ce2d1d8d)) (q (w 0x1262237cdeb08de 0x3b1e5b38b9908b2 0x11f4033851703fd 0x17d42fb867f1cde) (w 0x329c25082e3027e 0x2b26564864483ff 0x91c1df8cbb1191 0x3b3627b85729cdf))))) (q (q (q (q (w 0xc6c2c283211bd9 0x145c58e4ded89ee 0x27b423e806780ce 0x4fc2fa8e310bee) (w 0x145e65384a105c6 0x14824f6c24714c1 0x2a5425f4a6186fe 0x1a1c4d8890f0aca)) (q (w 0x91c1df83070d0a 0x29862fe8a60952b 0x3ac258ec3bf0fed 0x3ac66ba832f135e) (w 0xcd419b84a91281 0x3b462da884c9d9f 0x17f47584ed390a6 0xffc2c085a89d63))) (q (q (w 0xda40238021085e 0x23fc0cc819f0236 0x3b5625984550bae 0x1c3424383c11239) (w 0x3ac499892d126e 0x5642598ed5019e 0x62c09f813b026e 0x13f20acc121053e)) (q (w 0x165400680411692 0x2ff413181471cfa 0x6840cc819f0bfa 0xd2273ec5d702fe) (w 0x304048842f198e 0x18c10c8147000e 0x23fc22a817f1cfa 0x27b42568a629cfb)))) (q (q (q (w 0x3b5e1b98aba9dab 0x12b653184ad14d9 0x10408d80b30199 0x10340664ed9865e) (w 0x15c427e40b38166 0x3b6676c811b013e 0x6642fe8e7d043e 0x11542eb80b311fe)) (q (w 0x2a4a73ec19f02fe 0xee448e4edb877e 0x51c038805d014a 0x39f406780e70212) (w 0x149273ec17f0242 0x2ff46a182630afe 0x17f476c4bfd8bfa 0x39c0bf8199033e))) (q (q (w 0x26dc10f8065028e 0x2cc2fe81f117fa 0x213a059c19f02fe 0x39f441c8765156e) (w 0x115447f85d70166 0x5fc09084b3136a 0x374c0bc40b382b2 0x20dc3b082cf092a)) (q (w 0x2cc25888270fd2 0x3a44090815902fe 0x221424388428167 0x243c37684bd0aca) (w 0x1c6411586691152 0x1c920a3c02b0e5a 0x1faa0acc733090e 0x5641228589090e))))))) (q (q (q (q (q (q (w 0x2524361822b097a 0x10ba2c4c6a712fa 0x16042c48dcf1556 0xf4419983290b52) (w 0x51c27985710772 0x115401581d90bfa 0x175c62d84e70966 0x1626259845511fe)) (q (w 0x1624555c4b11651 0xb7c15a81ef0436 0x62c059819f1d22 0x2ade1238eda8b13) (w 0x22146a1c2cf1ba5 0x2adc421876f1806 0x3b6620689989cfb 0x46c76ec6490d9d))) (q (q (w 0x27e1dc809f097a 0x1d6c3fb8e071805 0x15c2703ce7d0fd6 0xac2fe8e07013e) (w 0x175c76c88ff09ce 0x300a73ec17f08aa 0x20e43b282cf15a6 0x161c73e88570fda)) (q (w 0x12cc4da84550bae 0x15c44184ad382fe 0x139c76c8ab7013e 0x5fc2fe85d90bae) (w 0x91c5a48830813f 0x27c21a84570caa 0x1fa441b8761092a 0x2b4c2588801104e)))) (q (q (q (w 0x2cc2c4817f1ce2 0x6840158e910bfa 0x1cb438c8dac813f 0x12040b840b38056) (w 0x22a4142822c88af 0x39c42b845898d02 0x298c09083b91062 0x224c4878179097a)) (q (w 0x125451e86810d0e 0x17f43f488370ec2 0x1dbc1678884947b 0x1dbc093884295a7) (w 0x298c48888c89b5b 0x39f62de87289223 0x12f41e08edf8e36 0x1f02770c8930d86))) (q (q (w 0x2b5c2b84ee38506 0x1c2456bc4bd0772 0x1c6a772c5fd0d86 0x1b92773c3c10506) (w 0xb3429787770c02 0xdcc2f185df0506 0xffc19c83891d4a 0x6c4a8842f0642)) (q (w 0x1b1418b80510676 0x3b9c25e83b3076a 0x33c2c38ee512fa 0x13d4279886d015a) (w 0x139c55b8dd51dc6 0xac770817b02f2 0x1cb438c89128a5f 0x9dc2978aad0056))))) (q (q (q (q (w 0x14be6ea814f053e 0x70400b861f0d65 0x189435186c30896 0x224c1f9834d034a) (w 0x5e452a898b0c8a 0x3a5200bc3c10242 0xadc0af81d5193a 0x9dc00b82b5034a)) (q (w 0x2ee200bc24501f2 0x7640a3815f89ea 0x17042978159002e 0x139c22a85d71baa) (w 0x1fca00bc02b11fe 0x5c62a41478b7a 0x5e04f8e910966 0x22f44e08e3f0459))) (q (q (w 0x14be12286891292 0xe34246834d0ad5 0xecc1da84bd097e 0xf0429786a70d9e) (w 0x187e3d988370e46 0x12c43ff88290fd2 0x170474880f9002e 0x5e0c58c5b0056)) (q (w 0x175c273815f1c0d 0x26d422a8dd511fe 0x316c0afcaab0966 0x3a4404f801702fe) (w 0x22f45bd40178056 0x12f40ec86cf056a 0x1cc204fc72d0166 0x1b961e080b38b66)))) (q (q (q (w 0x12f4367852f0165 0x16cc3da46e58dca 0x2f02555c8471227 0x237a556c2c70776) (w 0x3b0c2594017802e 0x14bc5d84bb9802e 0x327673e8bc18782 0x9a410481c50cf5)) (q (w 0x2704183822b045a 0x12f436786891292 0x1ddc38d83c1048a 0x32740154e078f72) (w 0x38fe104867a993b 0x176c14f8c9d1c0d 0x2dac6394c9d8056 0x22f40bc81211bd6))) (q (q (w 0x27c1e084bd0d9e 0x375464e871f0fce 0xc942dc8862993b 0xfcc1a6844b0d66) (w 0xed425f8317071a 0x14bc35386cf0766 0x20c15a4deb8782 0x23cc115408385c6)) (q (w 0x1204755808291e7 0x62c0a782e3193a 0x5c5dc84551732 0xa7c3728e069773) (w 0xac4ba814f0bb6 0x125e41d84968dcb 0x125c1b985b31d79 0xc5c1c683f3069a)))))) (q (q (q (q (q (w 0xecc1da84bf13da 0x14bc35386cf0dee 0x2cc29385db0782 0x33e264ec4810bee) (w 0x1a9c37b8da713da 0xa5471f4cf98a4e 0x2704183822b0532 0x33e44e0c6891292)) (q (w 0x1ed43e283c1048a 0x32743dc87770e36 0x25d424085f70bb6 0x53c17181ff0dca) (w 0x2ee4015829f0316 0x1a02372cc5b002e 0x11bc4ae46638cc6 0x20ac4008ec71c5a))) (q (q (w 0x9fc4a4822c88df 0xefc25e8dc10d9e 0x5e42938ac884ff 0x9fc24081510bee) (w 0xefc7378cbb060e 0x283c116427f848e 0xadc18386811152 0x11bc418824704fe)) (q (w 0x1fa43d984b30ec2 0x7c45fe85f288df 0x1154756482b8a7a 0x120450a85f6941f) (w 0x23fc4b284e7156e 0x122470e4ac988aa 0x36b4421887902f2 0xf2c2544bb98ede)))) (q (q (q (w 0x1e3c2a1859d0ae2 0x300a3c7c5fd1d96 0x32762448bfd9c3a 0x2b243ad87eb0fea) (w 0x283c415878f1772 0x20ae22a8b990962 0x3ab2564ca0b0ac9 0x11bc22a882b05c2)) (q (w 0x3ae4464482b82fe 0x283c3c78851048e 0x1a0432286670f6e 0x12c44ce81791126) (w 0xc1c7168ec08f1f 0x212c3c782b71d6e 0x5e444986811012 0x209c3f684b1133a))) (q (q (w 0xc223c7c17f1056 0x123c34b46638cc6 0x9fc3b944938926 0x173213fce6f0522) (w 0x1d5c3e28c031126 0xefc123827f0f6a 0x12f455684ba84ff 0x9041218305088a)) (q (w 0x224c33186810d86 0x220c0bc84890522 0x36b4421878710be 0xa463b787c1102a) (w 0x17dc2f983cb1171 0x1dca2e6c5351c9a 0x173443e482b8b66 0x300c32089851496))))) (q (q (q (q (w 0x20ac2d988470912 0x17343df48b98962 0x300c32089851496 0x22e43da87570912) (w 0xac258827f0522 0x140c623427f92ea 0x298c1b684610a4e 0x243c0bc8c2513da)) (q (w 0x764449897d1362 0x226c34086850d0e 0xa462fe8247060e 0xef4281c3bb1275) (w 0x12ec13583f70482 0x54c1828307097a 0x224c31d86810d86 0x49c60181c10c82))) (q (q (w 0x1dcc4238d2d0912 0x22e640e88670f16 0x9ac1fb82410a05 0xc1c22284bd0976) (w 0x1a043618153060a 0x70432088930c76 0x2f4c2448c03024e 0x1ddc3d787b50eae)) (q (w 0x25d445c85b30f72 0x9fc15b82e105ba 0x236c4bb802b0962 0x5c372817f0f1e) (w 0x6f200bce910056 0x74c22a80c91cb6 0x9ae47f80ed0512 0x1b3c13fc4810979)))) (q (q (q (w 0x12cc09f8e631cd6 0x62c41383c10bfa 0x3582281c7e90e46 0x11540c585d704d6) (w 0xac00b8e910a06 0x62c28b84b28a07 0x23ac21746e584b2 0x74c13583eb0f1f)) (q (w 0x23fc0c5825b0512 0x1b94258845501da 0x9ae00b82590a06 0x140e416825b1351) (w 0x22e600b86e59d22 0x3b6408d80350379 0x23fc2eb828903a6 0x5fc45c845501da))) (q (q (w 0xa22135c01704d6 0x96c72849759812 0x1b0c222849292ef 0x5e414c88930c1e) (w 0xb1c16581510cc6 0x18342494a0f856e 0x111405681230032 0x22a44878179045a)) (q (w 0x225434086871126 0x20d2507ca0f060e 0x121c5d8497792ee 0x1cc442383c11cc6) (w 0x1b3c6fc4aad9116 0x17146804bb1844e 0xadc343890f097a 0x30265d886630612)))))))))) (q (q (q (q (w 0x1cba623c1a7045d 0x91412d8cbb8b5a 0x3a92604c02b1812 0x14c0bc80ad08c2) (w 0x1a0400d889b1126 0x198c18488a5056e 0xecc25f83150b96 0x398c35386cf076a)) (q (w 0x30240ac83c1048a 0x2ab401584b1053e 0x2132556c02b0962 0x37e642a8c098b5e) (w 0x15aa556c14f155a 0x12fc1a6838d0906 0x1b3c1da83b3097a 0x211c1e08e630d4e))) (q (q (w 0x207443388550e62 0x2ec65d886629c0f 0x96c5d882451975 0xb41a44bb18056) (w 0x27942d3842f065e 0x3b414482510cfe 0x96c5d884810bea 0x9144e045a785c6)) (q (w 0x169c12d8db09383 0x5c07c8aad1c0e 0x22e40c584b104d6 0x1fca2d3ce910056) (w 0x2ab63fd89e58b5e 0x2ab230ac33b0c29 0x300a2d3c26b0b4e 0x15e46164bb1917a)))) (q (q (w 0x1a043618af90bc6 0x1904449898512a2 0x211c3b982cf1806 0x26d440e88551116) (w 0x1a040908e2095f3 0x17141678db4985b 0x32ec2d688889977 0x26d457c825b1b62)) (q (w 0x3af42b84af98962 0x12f453183b91106 0x224c4c286c31496 0x1dcc2448c030c82) (w 0x32ee2fe8855108e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(10,1188999232510689289),(11,67404698835513078512361625),(14,62871522074282909435568268),(21,1425454),(25,1139543212648267957),(33,7822338328240803946633),(38,7160000102906590091807376822968336),(51,15906463915),(64,2821383229564073103069781393953735475257999521),(65,344407132007951687922305863251728260079760),(70,11678122127),(71,8781713157805590659276),(78,579421831705618402075982102586),(79,594269254233142074664251301980),(89,136349105971216),(125,86448231532086434510086161),(163,12885426231),(164,119859250954395),(165,107214867234971),(172,9298140877039728304144),(175,343046002601127542279505000924416437829679),(177,80273610948723),(179,121508719665298),(190,21139505174),(201,194621209362531),(203,14905419600110310195234),(212,2089335797133173826439968242941962),(215,10846928735012546469894),(216,10847144912192706764806),(218,1071952929924194439),(227,1085495067303846033),(228,1621361843598065703),(230,390660774542793824806364689483518691262481),(238,2170465435547780508135207559380998),(242,163425616307353245215308726278),(243,94911671576630870917103660),(255,9335169514413695025309),(262,25942769225122153660684405521167855167062856146970),(264,1053941280395296874),(266,117660227731542),(275,15975722641572466393135),(309,75263860383661485056073881),(312,517249969341432039186687935647780430217282),(316,6510272592),(319,193528878342224),(328,67405657732891802423754799),(344,9335110971468977643707),(379,1135012671898730652),(380,4612208489316651499580),(385,2398346976349363945489),(390,106115020095645),(397,1917155),(402,14794739153262386675778),(418,12027736550504451858438),(420,13423403142),(426,100617059377302),(428,68916963067816319242567830),(443,12175328519691929477130),(448,128657491853515),(449,119860459298954),(450,8634076146023963771018),(451,128657491845258),(460,9298248970029465772060),(472,555396320233986056471815510634630354583562),(489,16107839632),(490,71939720181062681467642022),(492,12470512451469814947858),(499,117660630597718),(500,73147908243494456064647314),(501,1089990970819895442),(508,68457777383735339923533166142359355421),(520,436899747497435162),(524,8006323827735697784880),(525,19193847879),(528,626472924476817990714052501698),(543,136353804386393),(546,193522167455817),(551,8412692696941886718105),(553,3579082729848245289008),(555,6936682921528617173085),(567,2821383225908148375699088380233864255212535855),(568,133055739748507),(570,9187577560622870315190),(581,9150566931049000927325),(585,123314123386407213708361757),(587,4421872330836653025046226767724572),(588,9335079443522806939842),(597,138553297944732),(598,508966138500882524),(604,139104932995265),(608,119853948862539),(609,100616656593031),(610,13577366650333239771233),(611,1982691),(612,16040878255),(632,13282196222757367775272),(637,136355549880520),(638,131957033337000),(639,9150634521333335392406),(641,117660295028822),(643,1630361895557636173),(648,1085496717980573866),(651,76473745555579981345824914),(652,508966138500882520),(661,1135024766727962710),(663,1950094376470700049),(664,2515288693821595332952751874785324),(665,7383693401798483610300883088785451),(676,1135039063399416012),(677,1135039063399415980),(678,1080994218401956012),(679,1135037413930401964),(680,1135039063399170220),(686,14362787943),(687,13578388967448719925321),(693,2434136767347830231678982132613144),(708,1445685720177303575),(710,1000293335139089261252850286626),(711,97025189426642956575277116),(712,13724936101522781667380),(720,75264672202539662455619765),(721,76473598022154291630325941),(722,9150688575525389566132),(723,67404698835508679593369744),(724,1135041812513849524),(725,1135043461982617780),(738,4612231007314788229180),(742,76473450479734595121283217),(755,8458074324795364698291946002014234),(758,1139543212648317098),(768,14351864145614343323654),(769,1860046026913169450),(770,14499438098204019736582),(771,1825580289944514897476308764278790),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,1878104952422088730),(777,3023169),(778,28791332944),(779,3547451),(780,37783101309053563839332412),(782,3252489),(783,2810185206963800707383823253157642029916086296),(785,3318029),(786,3481873),(787,3514641),(788,3547409),(789,3186967),(791,3449113),(792,3547417),(793,3186971),(794,2329486767356351424437063343924869841002446768916767563810),(796,157786428899416),(797,3416349),(798,3547421),(799,3023135),(803,3514655),(804,3547287),(805,14499591230488700059682),(806,157783945601050),(807,14794739135668052885538),(808,14499591248083033849922),(809,3187015),(810,4612122915974116933661),(811,3186983),(814,3350823),(815,1657386792259166225),(817,6936817980582996082735),(819,3481903),(821,4169432579003291918374),(824,53332220182598),(825,2744635),(828,4612208495361817796634),(829,2515266397298923014271456770277404),(830,3350845),(831,16645005523),(836,3547457),(837,14647165200672710262850),(838,247615514018863101733507317766),(839,14942313105852063088706),(840,136355885326525),(841,124804368777350),(842,80273610948643),(843,15052993570294320398402),(844,80273610948709),(847,4169450606598088638534),(848,2842959),(849,3481935),(850,539802914745270831757384581259),(852,282280555275775397087943393298),(856,50031806079002),(858,131957033336999),(859,14020647011082119643196),(861,3514715),(863,1085496717980950733),(864,133050705985670),(869,13577312604388663763017),(870,8191340772507713495179),(873,3383655),(876,2434149150677748454006948261855266),(877,37783101309053563100954672),(878,3984978645767281836079),(879,3481963),(882,14362828983),(884,2271899778577775247328590166507564),(885,80273610948710),(888,1139544862318485724),(889,1089951383434608754),(893,297140974714950986839901093940),(894,8781708649257690808459),(895,1080944184179867760),(896,3449209),(897,702641815480746012),(898,1116972981198831736),(899,1053922586415644778),(901,1715933586945441880),(902,657604719695413264),(905,37783101309060161311834200),(908,8855301942176215605295),(912,6107398203),(918,131951059804241),(926,684627416971264024),(930,810742502202212376),(938,616566986126428274670519730349),(943,623996742093050394454129213640),(967,65289927304993261076406422),(968,2974049),(969,1504264404458881094),(970,626472924476876542457144828104),(971,12323497027707438710864),(972,9003105606939157643476),(974,8597182656227613229250),(975,16912924796),(976,819738705199775883),(977,623997044324505297013253357740),(980,71939757254709658328088714),(1029,1414199008578461725),(1030,95668787273865),(1045,136349911277596),(1070,4169428081451716706321),(1078,1135006073687965820),(1094,1094495120471548102),(1095,783705507583754289),(1096,1026942225639678146),(1097,3383583),(1098,35738154827798),(1099,21542158358),(1100,136349643227225),(1101,292766964349526058),(1102,1117024659184681049),(1103,157236270161942),(1104,10552654622728702066710),(1105,194068164837424),(1106,35737886392342),(1107,1117012018828288152),(1108,3383599),(1109,2892063),(1110,2891798),(1111,3383611),(1112,1558296054712582203),(1113,1080943082252017745),(1114,8966117539901095993546),(1115,1026940026280878283),(1116,67405510514773068648554649),(1117,4787213233618450788608549353701516),(1118,3547423),(1119,103366643630123),(1120,100617059221639),(1121,100617059246215),(1122,76473524293741835720483018),(1123,37783101309046964621803567),(1124,1441214007528063023),(1125,8855419025868775497821),(1126,25841342136342),(1127,130857723322563),(1128,1585329197751664657),(1129,68916963040788673358667911),(1130,1753209),(1131,2031830),(1132,19193880635),(1133,16644751542),(1134,1491065),(1135,2031798),(1136,1360145915297792047),(1137,1094481374629412998),(1138,14630723674),(1139,109962371203209),(1140,999917328803635350),(1141,109413085282471),(1142,14027382918),(1143,129758144094347),(1144,1085496714558021771),(1145,26391433527322),(1146,19193585689),(1147,29058883643),(1148,562985691509096490),(1149,725165861937872960),(1150,1139543212648366288),(1151,136904768675993),(1152,9335137999664885547210),(1153,851266649557827642),(1154,3121505),(1155,1135035757280059467),(1156,1121530463808848073),(1157,963850593868234838),(1158,1292601820317581404),(1159,3514721),(1160,4169401060404111015983),(1161,119858982232154),(1162,3514703),(1163,360328655341477930),(1164,360326456318222374),(1165,157786428899408),(1166,436899746758737942),(1167,37782916774043986845720624),(1168,986394981559394438),(1169,3383643),(1170,2892123),(1171,2842939),(1172,3416379),(1173,270248416054034454),(1174,707150362641645626),(1175,981864992377716826),(1176,3121499),(1177,1134987379708313724),(1178,864771402066083904),(1179,80273610948704),(1180,837749804301860922),(1181,2028448957264014187371642338213922),(1182,176474837868582),(1183,122060556427459),(1184,16980418780),(1185,138555109851260),(1186,1558304301049856026),(1187,819735405792378934),(1188,3547439),(1189,1071952930192605323),(1190,138550679928919),(1191,100065357152390),(1192,3416445),(1193,136905573982361),(1194,1121529912374952103),(1195,8006855301971831169081),(1196,2434136757675242939008448914014232),(1197,16644751456),(1198,963869287847886934),(1199,14315123807345938333762),(1200,16980418748),(1201,136353804664890),(1202,139104933011672),(1203,12953542829),(1204,2892079),(1205,194067023912998),(1206,1071985916481233062),(1207,122060220686486),(1208,1062978718233223343),(1209,136355683762240),(1210,1950159254032089135),(1211,1117010367882911830),(1212,14362787936),(1213,292766964349526054),(1214,3383631),(1215,2892111),(1216,136905573965977),(1217,53332488618054),(1218,3416411),(1219,1139547611231748312),(1220,2744607),(1221,5369282586),(1222,1139543212849471633),(1223,1134992872366907451),(1224,837755299443515453),(1225,8929061886975671803965),(1226,626472924476854024459007885506),(1227,8191322725120096682118),(1228,14228357269),(1229,66196252509633430609363084),(1230,119857237196827),(1231,16309330130),(1232,26391433494550),(1233,9150670558927857156264),(1234,1071957328373555342),(1235,13355929156955450859567),(1236,16242098279),(1237,102265051201563),(1238,2040037),(1239,132507124834505),(1240,3481969),(1241,1914091971019407408),(1242,138553096110173),(1243,1071985917487980717),(1244,1135039063399211180),(1245,3383659),(1246,11585037196439035699226),(1247,94905289007684416478355482),(1248,71946980590261139478941483053223215121),(1249,292764765326270502),(1250,1657386792259026961),(1251,770203506942501000),(1252,4612208486566060326968),(1253,981884780365078567),(1254,1441187618846343197),(1255,9335151499467107565724),(1256,1360145915297783846),(1257,4611978784841914466321),(1258,12282150951),(1259,1134992874514653275),(1260,270248416389709862),(1261,9298028310144358908060),(1262,9150422825756194070571),(1263,1071985919098314891),(1264,1071985919098216587),(1265,819754099772031079),(1266,12885893184),(1267,1071960626908471438),(1268,8929061901823508865193),(1269,3416427),(1270,13577312604388260847663),(1271,238048294428714),(1272,122060489121946),(1273,8781695128561391632448),(1274,1080959577744744497),(1275,102266796671115),(1276,14020088508102268911676),(1277,1094495120404332698),(1278,15200680128819680116784),(1279,999917328870596743),(1280,66800641758581733673107611),(1281,1103501219409182857),(1282,8892357580805304238225),(1283,19194634279),(1284,75263601827462591661482076),(1285,16711876713),(1286,139104060383445),(1287,254551317058779366365930851627030106357789),(1288,194067829317658),(1289,8966117539351138853014),(1290,8929291588153753649325),(1291,133605831188693),(1292,8966135555399117086874),(1293,1121530462063894697),(1294,999917328870744214),(1295,995408227322675336),(1296,139104932790485),(1297,436899747295608854),(1298,172629432950826),(1299,999919527894032538),(1300,103914319077514),(1301,157236001456153),(1302,2842911),(1303,1360187702846554159),(1304,4027015194),(1305,68723839295514),(1306,1292566082363932698),(1307,3210003717241516040217),(1308,139104597278893),(1309,8634076146574324023500),(1310,41875205374462836472320214564403331128),(1311,9039931532844889342146),(1312,13356005721448725102666),(1313,1121515067826962569),(1314,139101174210713),(1315,9297978704020017471542),(1316,414381198463688726),(1317,1558304301117038621),(1318,14020646961053199835196),(1319,72846562326914918312853677),(1320,157786428866640),(1321,53332220182554),(1322,53332219740177),(1323,157234122432534),(1324,12765709902292852490266),(1325,190771777732696),(1326,3579082731499056414746),(1327,1135041812513849533),(1328,8707921671313585160331),(1329,193521630584924),(1330,194069171617862),(1331,436897547735875654),(1332,436897547735482390),(1333,136905506873557),(1334,1657386792527921249),(1335,3579082731499056414794),(1336,9187564044322335940742),(1337,122408351372412926619615298),(1338,7784962898852928225354),(1339,103915527168138),(1340,228704928890968),(1341,5111711970865893093520534056108172),(1342,1085498366912757965),(1343,106115422724249),(1344,123314123386402266510065730),(1345,193528073035868),(1346,8966176072400452804742),(1347,8191327264458147430594),(1348,23689642006),(1349,12953264273),(1350,999917878962176135),(1351,481935743770910742),(1352,76473745672681269380055234),(1353,4169432588352093814832),(1354,9186987508795926085679),(1355,16175161566),(1356,1418702609883824188),(1357,118209782268039),(1358,190771777732688),(1359,136905506881747),(1360,8006837240843809284170),(1361,1139547611231781084),(1362,614085362801592058547415859383),(1363,9298276039463033012434),(1364,1085498367919366289),(1365,136354073067610),(1366,16644571200),(1367,4169450593402942357552),(1368,53332488618058),(1369,53332488568849),(1370,132506990764240),(1371,4169432588352093691951),(1372,5369315354),(1373,4966629402),(1374,1292583126337929242),(1375,5132066196407620016681475903127746),(1376,15090724729621026455581),(1377,123617277192009961460531234),(1378,4612194984015260246045),(1379,1558314197728321565),(1380,13577925153312284999728),(1381,119861331779735),(1382,1085498367852282029),(1383,62127373238289),(1384,564567761377705758646892470426),(1385,9298239962829606625341),(1386,136905506963669),(1387,940940824221417665257288769628),(1388,23690141776),(1389,114856845266004368513794108),(1390,2343063),(1391,896266909489184842),(1392,1558304301117038674),(1393,1139544860908806301),(1394,999917878962077719),(1395,8781523973632133652626),(1396,2271899778577775247328590166507581),(1397,19193618461),(1398,1878069771875745852),(1399,106115422855328),(1400,106113342308496),(1401,1139547611030003880),(1402,16711876725),(1403,4169432579004432842800),(1404,623996741428863999168954466369),(1405,76473265980763713637466300),(1406,9335169527061703000269),(1407,14020088512500852293692),(1408,1558361476728324187),(1409,9335079443521531822237),(1410,131957100626094),(1411,1878069771875745884),(1412,14020088509751939129436),(1413,73148203422957272563351750),(1414,2271899778577775211286597128749090),(1415,1558361475721682970),(1416,1085498367919333575),(1417,132507124990153),(1418,1139544311555875029),(1419,8191327264457341984921),(1420,183624683593798),(1421,8194885798074113179570465707229218),(1422,1080969470195408960),(1423,122407429021691294629068866),(1424,12953297041),(1425,995415378108162204),(1426,209463475404888),(1427,4612208489316651565116),(1428,14362787926),(1429,8966104026352293486731),(1430,8670969634721742938251),(1431,7969948288735704694920),(1432,22416023632),(1433,29059375130),(1434,76473450479736795956920521),(1435,1139543212648243401),(1436,1058449279075721355),(1437,94908868185029445893455931),(1438,9298240007917838819515),(1439,1139539910891774106),(1440,1878069770197811229),(1441,1292601818639646749),(1442,481935193276629014),(1443,8412710713539151020189),(1444,616566986126428274669580034193),(1445,8191327264457543041159),(1446,4612172460518827057181),(1447,1139544862318362829),(1448,16712106073),(1449,1414189110893436975),(1450,9187505488733838868674),(1451,9187505488733100589209),(1452,136905372664009),(1453,9298280542512233480372),(1454,9335124487215729164461),(1455,76473302905787504613982402),(1456,1441220604597854264),(1457,1441220604597854256),(1458,1139539913106481325),(1459,1139547609687875765),(1460,1139539913106366621),(1461,136905372663977),(1462,7969754636150751019153),(1463,76171514204273411079438536),(1464,173185362681898),(1465,123616834470152191827386402),(1466,1139531665762648237),(1467,132507124990033),(1468,1012731670370424791560442249250),(1469,2343067),(1470,19193847863),(1471,136905506881717),(1472,3579082731498653745226),(1473,106115489833105),(1474,1026942225639629000),(1475,1121529913046376658),(1476,1121529913046393045),(1477,76473450479740094625972418),(1478,103916332564626),(1479,79172421288017),(1480,106394770402078996147478615),(1481,1089990971155439762),(1482,4169432588351825379376),(1483,4169432588351825117201),(1484,139104932790453),(1485,1139547609687883957),(1486,563008783400542234),(1487,1135041812513890484),(1488,9298280542513307263156),(1489,1657386792259428400),(1490,12765561280206010277917),(1491,235852828254300),(1492,1585335795895246877),(1493,57128644878783260614418486),(1494,37782510941183410327486512),(1495,846779546028163211),(1496,29058883613),(1497,37782510941179012280967216),(1498,14020088505352482938909),(1499,1558304301117038618),(1500,8855491117550626799713),(1501,1491031),(1502,14020088496554242351149),(1503,4464548965583463874585),(1504,3579082717203190374417),(1505,15089733922307694616582),(1506,1441220604597829685),(1507,14020966716625669070901),(1508,117269494144196338226946082),(1509,851739018086837868878413094919),(1510,14942272563556993163270),(1511,1441187618846318617),(1512,122105197422654854925770786),(1513,819754099772031030),(1514,100065222598743),(1515,986391685037899933),(1516,133605831155925),(1517,15906709713),(1518,1058449279075868826),(1519,309514329630138468605683425297),(1520,981904030141407378),(1521,139104597278901),(1522,1139544861982597307),(1523,824194469963628591),(1524,1630361895557619754),(1525,8781708649257623699594),(1526,53332220182602),(1527,12214755382),(1528,76472675500278829288685715),(1529,8117414157133615882380),(1530,8597119575042276073612),(1531,9335174031210683580598),(1532,8965959893017980616758),(1533,7121294495598012334134),(1534,58830046847005),(1535,226505905635416),(1536,544755278406032920444406988938),(1537,19193880605),(1538,175934544551984),(1539,626466576841461225469494444186),(1540,991328),(1541,139104396075240),(1542,114912589840528),(1543,1135012671898615964),(1544,106662762463366),(1545,8966135548799832473746),(1546,14564253830),(1547,999917328870326406),(1548,8191340775253002576006),(1549,1094498968963571893),(1550,16616688737389691836617105506075492358),(1551,73450582456316567458594962),(1552,132502896590990),(1553,1135039063399309484),(1554,183626025934922),(1555,73146875099734884410867846),(1556,6862837375892594237487),(1557,1876088),(1558,2629787),(1559,1049460773398061206),(1560,16644980823),(1561,72846451619420630209118346),(1562,134706416558269),(1563,999917328870326415),(1564,8670987649669068832938),(1565,623994324130717185555184304282),(1566,73146875099734884410867855),(1567,16107618416),(1568,11806479192865622056977),(1569,4908892835657731691631724427624587),(1570,52780249505831),(1571,166037463359530),(1572,14362140768),(1573,1071985919098724522),(1574,12885614656),(1575,14362869824),(1576,16107044951),(1577,16107880560),(1578,12886392896),(1579,1089970077414260850),(1580,62128917250122),(1581,1491040),(1582,183625354764368),(1583,4169256925424154697753),(1584,1753270),(1585,193521630584920),(1586,1080966175620202523),(1587,1585335794821431325),(1588,70729134154481418030399626),(1589,292764765796040729),(1590,837768498281513018),(1591,8781523980780100247722),(1592,8781523980780100247725),(1593,864790096045736000),(1594,8892204438074390962322),(1595,132502896591014),(1596,9298244511517399384236),(1597,14295900304),(1598,9150287705671201398812),(1599,9150566928848098377817),(1600,837755298839748666),(1601,1076478522535624838),(1602,1504261105521393734),(1603,183625623232592),(1604,8966117537147685855366),(1605,193520556769297),(1606,8670987648018593210506),(1607,1135026963334570077),(1608,16175194339),(1609,1139547611231781052),(1610,8966104026349072146571),(1611,9335151511563211866284),(1612,76473745663674069454127261),(1613,914332989407846546),(1614,58830382391325),(1615,136905574187175),(1616,76171514204273411884482727),(1617,2007267),(1618,65289410570967669760229521),(1619,1139531114798727325),(1620,16980123835),(1621,16175194158),(1622,1004422028345139366),(1623,7674624745370176069774),(1624,8191345281055680061597),(1625,1139544860908757149),(1626,75264044968212307621019794),(1627,13355929156955920621615),(1628,184171419263014),(1629,9335169516614798508152),(1630,981896331680506002),(1631,133055068455092),(1632,16443400378),(1633,8597124086889448800398),(1634,8191029988944757440598),(1635,9187527997931184570508),(1636,16980123821),(1637,130853629116555),(1638,1089973376687440038),(1639,15772401839),(1640,9150670558927319965869),(1641,8191327264457475932294),(1642,7969961829224554872966),(1643,626464157735231702525732356240),(1644,9298280541963954241705),(1645,1121518367436062921),(1646,127557711364185),(1647,136904567341208),(1648,9298158927726081425501),(1649,1080963972637270070),(1650,918845935957803149),(1651,616555801939071663091001532552),(1652,62128917250074),(1653,999917328870269063),(1654,128105386942614),(1655,1080994218401956011),(1656,183625354706983),(1657,102265051635847),(1658,12482961466),(1659,4612208486566060294173),(1660,71783443808853769334563777689919340591),(1661,18112759891526742782501747786997104674),(1662,14351864159359312551942),(1663,16980123829),(1664,1134986279256858705),(1665,702640713217220636),(1666,8781717660852777509030),(1667,601696894284332870733365559360),(1668,119860794843274),(1669,8781708650907428405452),(1670,1071985919300223194),(1671,130857656164570),(1672,999917324843663443),(1673,8929061900173838712999),(1674,16175186149),(1675,12282093703),(1676,4612194984015663169596),(1677,1121530463741468822),(1678,8781523973631126945931),(1679,9298280542513844224167),(1680,911224823001686353112420122721),(1681,71939794188743396533059756),(1682,7158160955549590634634),(1683,136904768463029),(1684,16712007861),(1685,76171182144862937689718954),(1686,1116991675178483832),(1687,16242098272),(1688,1049431082355728518),(1689,1067447680156934282),(1690,878304191180750906),(1691,1139543211641372845),(1692,15973703895),(1693,124806650757288),(1694,1026923531660001448),(1695,1135041812513841332),(1696,12953542837),(1697,86749614598901636551680029),(1698,623997044472097268399016181960),(1699,1099011914909573335),(1700,8966117539351138852999),(1701,4612194984015662907421),(1702,123615100178949695544115210),(1703,8191345281055143190685),(1704,8670969634171383144587),(1705,68915671624569631903293594),(1706,1090000867967975594),(1707,8412557571358731853959),(1708,18777373889419200718953653516160606242),(1709,623997043401938382803711434890),(1710,235852828254296),(1711,16711819465),(1712,1135041810500378807),(1713,1058470170803429546),(1714,22416072774),(1715,37783396492990289057349692),(1716,1135044011537268916),(1717,9298280542513910939817),(1718,76171366630310925731004551),(1719,1094495120404078731),(1720,16617317556464519133319463504135274513),(1721,846779546028318867),(1722,9335137999664684007568),(1723,1085497268139303115),(1724,16241836086),(1725,14630674522),(1726,6752256017036995592327),(1727,119857236893723),(1728,157244793782331),(1729,12483190842),(1730,15704416362),(1731,98967590600824),(1732,136901278662824),(1733,1982551),(1734,824191721117442090),(1735,8634058096980770906159),(1736,139104933011688),(1737,16242262122),(1738,1982519),(1739,1982646),(1740,963856087936098331),(1741,10200997912),(1742,14630469687),(1743,8043483057952845250653),(1744,544755279439118145865691332752),(1745,16644980832),(1746,963872585039691799),(1747,12323478983612450865206),(1748,409860004905345066),(1749,98967590600800),(1750,1080983767806246939),(1751,98967590600806),(1752,16241336416),(1753,6862873374452842102831),(1754,133051376934940),(1755,481935191867523119),(1756,8966144560948835467414),(1757,1094502817254269129),(1758,1094495120404390089),(1759,8966167083895043580058),(1760,62128917282838),(1761,119859855179931),(1762,183625354764362),(1763,1441214007528095791),(1764,1441187618913443865),(1765,83022188437600),(1766,1135039063398908045),(1767,968380582781444234),(1768,5111707026057354508643886771110033),(1769,10589552563342484930620),(1770,16711983320),(1771,1504330924509814864),(1772,138555110088899),(1773,8744693534779314937998),(1774,960679253586773158480243392546),(1775,176475643273242),(1776,1441218405574606873),(1777,409863304245633072),(1778,123315045737123898500644930),(1779,8781654588467560439974),(1780,1002768005516987078039959044162),(1781,40211581001834621675593595595922800657),(1782,4949509654996515035728706335768745),(1783,7969817686545534189703),(1784,1071985915675656331),(1785,1585335794821455952),(1786,7895909093815544946774),(1787,63142670713340669229180433065040420950),(1788,2031712),(1789,29322770560242089627973219659233008964345499451436),(1790,8892402629446632841386),(1791,7896075762190894997590),(1792,16175055023),(1793,12953297049),(1794,226506979418204),(1796,3547162),(1797,12987070839973862924305),(1798,14351864157160289263626),(1799,4027015197),(1800,8389091357),(1801,4612122917624391098390),(1802,1581237),(1803,1360144818738954287),(1804,626470506440711306972765724829),(1805,132507124703369),(1807,139104933011545),(1809,35738154827802),(1810,508942496047513617),(1811,8781469930436605313167),(1812,623979815212880184710983262357),(1813,12765583798204147130397),(1814,626472924403031016616693670041),(1815,172627352576029),(1816,1139547611231649980),(1817,9335174027911947329752),(1818,193528878473313),(1819,2891802),(1820,53332488618010),(1821,9335016377732847435862),(1822,72846562308902719162286274),(1824,309519165923766788923020664849),(1825,14020088509750865256508),(1826,136351992701015),(1827,9298276025712023183453),(1828,76473561128674390548431036),(1829,116010960470196),(1830,139104396075216),(1831,157783140196394),(1833,136355683942486),(1834,172629432959035),(1835,1558304301117038651),(1836,1067415241073893464),(1838,53332220182550),(1839,2028466285401511664810180064010246),(1840,9039895508445782556826),(1841,15975722641572466384913),(1842,1071979319143030919),(1843,68915671624569631903293579),(1844,136349106233360),(1846,16616688747293212372292601787174699014),(1848,130304678666394),(1849,16643981427),(1850,75264229273503114548084790),(1851,1121528814340014249),(1852,226513958740060),(1853,12550856791),(1855,8781708637711677890730),(1856,2810232855801469514909737832330149304933425199),(1857,623997044324505294811948220585),(1858,1026937276696379469),(1859,1121529913650340022),(1860,9187577552374452469913),(1861,75264044959202359117365417),(1862,1121530458439622807),(1863,1360178899841146891),(1864,1531991),(1865,8781708637711678005421),(1866,292766964282212369),(1867,16711876789),(1868,436899197539819542),(1869,1135041811104358583),(1870,1080992017096827030),(1871,8781708649256751546509),(1872,1121530462466654360),(1873,8855491055974016024650),(1875,7896030713549163741318),(1876,19193847833),(1879,76473745663672971553325268),(1880,344405803023433949327733103809534083858568),(1881,8855256846250518388783),(1882,626470506071704371203474423965),(1885,96725207695355070116126737),(1886,9335169524304802873450),(1887,16617195810013112862227187352484405254),(1890,616567893005260429128409645209),(1892,292766964282376209),(1893,1139543211641364653),(1894,1085498366040285353),(1895,139103590629532),(1896,942176),(1897,1982560),(1898,4169450602750603173935),(1899,58829979566106),(1900,16442949781),(1901,508963939007823920),(1902,2891927),(1903,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ea703c5ad1089 0x292c53188810b9a 0x224c4c286c30b5a 0x17366da8c030c82) (w 0x292c4408c0b10f5 0x300c32089850b5a 0x34f414481d31b6a 0x173415b82e10522)) (q (w 0x10ba2e6cecf1c0e 0x46c19c83490802 0x342b9844f079a 0x130c1448d9f03a6) (w 0x2bf469e8259007e 0x283c12388431d96 0x20ec3c088030ec6 0x96c2e684810bfa))) (q (q (w 0x100625880ed1d9e 0x173420084891b69 0x36c4258825b01da 0xac2588cbb04b6) (w 0x5c45c826b15f2 0x1fe2200c5a702fe 0x10043fd85ad04b6 0x3a5200bc01704d6)) (q (w 0x1c9c3e982bf01c2 0x1042135c8570f6e 0x2f5413544018266 0x2eec1f3426b87ce) (w 0x2a022d3c0170823 0x191c48a83b51582 0x8b44d08669082a 0x2d2220ac4370872)))) (q (q (q (w 0x91c3ee8a710012 0x69c0e98c6d082a 0x25945cc859d199a 0x17f421a85d90bae) (w 0x1f2c3bc89ad0056 0xef424944158faa 0x243c56084bf0976 0x7144ac45cd8c8e)) (q (w 0xc2411682c70596 0xb2e3348687060e 0x22e600b8cf507cd 0x13d404082f10349) (w 0x17642eb8b9909e6 0x1ca2040c9ad0bfa 0x16ec43b4a0f8b76 0x2b065f382bf1503))) (q (q (w 0x2b0457cc245141d 0x32ee6e988769583 0x1dac6cfc49510ed 0x12fa6d8c98f1976) (w 0x26ac0bc4ad995b2 0x36c62dd8db11b6b 0x2b060158ac102fe 0x7340bd841715b1)) (q (w 0x206443181cd8782 0xae4718872f0f12 0x381e5f385b7056e 0x17d451c82ef0349) (w 0x11646ba84f50ba2 0x128470389f50102 0x12cc4d685fd0316 0x169c45c8ac10056))))) (q (q (q (q (w 0x3b12040c01707ce 0x25942c9846b093a 0x16dc15b89931c62 0x1daa560c9ad17ce) (w 0x381e32089291c5e 0x36d62dd89911b6a 0x5c1f3808102fe 0xbc469b40819172)) (q (w 0x5fc70787649173 0xafc5f382450e4e 0xadc64c88529a6f 0x62c1228be70b6e) (w 0x16de40489ad0e4e 0x4940bc85bb1c0d 0x16dc0bf8765057a 0xf9c0158d3710ae))) (q (q (w 0x5c04087d30b4e 0x22f4503822c8103 0x281e36785b79292 0x5fc38e83c1097e) (w 0x1b3a69bc6550eb2 0xf040a784bf1382 0x1f543bc871d0316 0x1e2c0e687309c0f)) (q (w 0x16c415c881d10ce 0x91473441cd97ce 0x2044b183e7039a 0x73600b802b0b4e) (w 0x169e15e85b10ee5 0x169c2d88e0f0ee5 0xf9c4b181cd02fe 0x2044ad8081002e)))) (q (q (q (w 0x7361e082788103 0x5c0408c4d07cd 0x39345898c0c8103 0x169e2fe85350a42) (w 0x121c6f589650fc5 0x17043e880f91782 0x10bc30a866892b7 0x175c0d38cc1045a)) (q (w 0x256c3d580ed0512 0x914258840f08aa 0x172c45146158782 0x228e2438d37097a) (w 0x171c46285650fb9 0xdcc240842f0fb6 0x12f43ef833b06da 0x1bdc2d683b50766))) (q (q (w 0x270421a86a70d9e 0x3b445187e31c0e 0x18543f085b30f56 0x1f4438e82450782) (w 0x53c25887790faa 0xafc14846158316 0xc0a451c8491086 0xafc74a8283050a)) (q (w 0x3aea181c7b51092 0x224c3e386670d02 0xc0c46c8bb30c8a 0x37aa181c3c1048a) (w 0x23162e08bc112ca 0x7643518cf90f2d 0x36a432288bd0f7e 0x23143da88d91b6e)))))) (q (q (q (q (q (w 0x17f412283c10606 0x12c42078edf01f2 0x74c3c7479788aa 0x23fc2eb82891982) (w 0xac22a879701da 0x1e5e22084968f1f 0xecc22284bf071a 0x2f0429786a70d9e)) (q (w 0xf0442387b51006 0x5430e86208a5f 0x8b425e839700da 0x199c3618097012a) (w 0x224c0ef81db0c4a 0x23646d48a550c8a 0xc0c2ed852f0266 0x1c6a00ac2450782))) (q (q (w 0x12c400a806d8166 0x19143338a2e802b 0x37ec2e184be8167 0x7842468491121e) (w 0x156c2e2868703b6 0x228c15f8c4113a6 0x200c41d83c11092 0x12fc1cb879683b7)) (q (w 0x25604a8445097a 0x191444986250d86 0x252181c8030782 0x200c1e08627121e) (w 0xc1c150822a812b 0x5e404a86870cd2 0x211c0ed85db0606 0x2cc46c4095848a)))) (q (q (q (w 0x395204ac245012a 0x1ca20edc929057e 0x3b404a87310b5e 0x3e430a878f002a) (w 0x53c00b802b0962 0x1eda00ac0810316 0x3b41444095988a 0x199c11681a7012a)) (q (w 0x1c9c46c82450c8a 0xac00a87d31072 0x5604084b1002e 0x1f8a04ac5bd0fb1) (w 0xee46a183039c9a 0x300c44986c3097a 0x1f841fc8302872f 0xee41de87dd072e))) (q (q (w 0x292c25e8a630fb6 0x190444989850d86 0x1f443ac8c811806 0xc0e3bc87cb0faa) (w 0x3b6453880350235 0x16f43da80ed0512 0x210c47f85d7107e 0x11543b182bd0522)) (q (w 0x16f43b542918962 0xaf415343978eae 0x1904494839707f3 0x10401a8348872f) (w 0x3b64660811b085e 0x4cc1cb80ed0bae 0xac6c084550522 0xeec03542918962))))) (q (q (q (q (w 0xa8c25e815503be 0x2f4430786230926 0xc141208243052a 0x111415e8125060e) (w 0x20ec3c088030ec6 0x1904494863b108e 0x360444986c30d02 0x20ac3ab41558962)) (q (w 0x190449483f903bf 0x37a2151cd810266 0x111445884bb06de 0x1214241868e872f) (w 0xc121cbc445072e 0xe5c5e882950572 0x1d743b387530ee6 0xa8c0768a2f07f2))) (q (q (w 0x1b0c14881550266 0x24a44c286670d02 0x360432086451126 0x12c400b802b0606) (w 0x540bf80930102 0x236415e864c82ab 0x1f4c41c8765133a 0x5c00a817f02aa)) (q (w 0x112a00ac0810962 0x55619286b313ca 0x295425e834d0906 0xf044c587e50fde) (w 0x1c7c1e083b306de 0x1fac3f6840f01f2 0xfbc0aa42918962 0x1fbc25e84bb077a)))) (q (q (q (w 0x22c41b784890fca 0x5fc3ad84891c56 0x261435186c30522 0x4cc32086451126) (w 0x1fb43e487eb11b2 0x20420784b1002a 0x256200ac0f9002e 0x9145f340178f72)) (q (w 0x5560ec822e8103 0x177c2f1839115d1 0x258450a81a48523 0x10d425a8ac88547) (w 0x38c415185f68607 0x175c1d58b568547 0xb6c13b816d02d2 0x1ec05142db818e))) (q (q (w 0xfe60f782b48723 0x2c6a297c07902dd 0x7c428f461597a2 0x266230ec5fd1ce2) (w 0x188608e8115080e 0x345c0d280790141 0x189e12880350986 0x187e3ff88290c3d)) (q (w 0xb7c15a821902d1 0x17045ea861e8ea7 0xfe230fc0f90056 0x2c4c04f43f985be) (w 0x8640b78481168e 0x68416f8e71056a 0x236a04fc13f0bfa 0x2d9c041461f8c3e))))))) (q (q (q (q (q (q (w 0x187c09f81ff0942 0x357c05540838966 0x1e40b78b4703ff 0x2401a81a505be) (w 0x251a30fc9ad027e 0xfe4062875d8b7e 0x4fc30f81a50ea6 0x3c3ae4767935a)) (q (w 0x26b416d8009001a 0x75c27a88708f1f 0x3a023cbc1a70356 0x5a415c9ad0bfa) (w 0x198c44d8269059a 0x228e3bb82b503b2 0x224c0bc804f0c0d 0x36e06d88c58d02))) (q (q (w 0xadc44d8895060e 0x24009882b1146 0x1ebc3bb85c1053e 0x3c4a349598f8e) (w 0x228c41589c712b7 0x228e3e385c1056a 0x225418380df01b5 0x344ad40db9136)) (q (w 0x228c15b80db1056 0x16fc3bb87af12b2 0x1d9c0cc81c1007e 0x117c14f80f90f1e) (w 0x4206dc13f029e 0x1d4c1fc8767818a 0x200416d895d0c3e 0x5ea16dc9ad027e)))) (q (q (q (w 0x8ac33486470506 0x3a0c418461f8cc6 0x20044d685fd048e 0x76430f478f8332) (w 0x231230fc02b056a 0x226c44a830701b2 0xa7c009861f056e 0x314485461f8056)) (q (w 0x33c70681150096 0x19a4304864702f6 0xa2c44d822b059a 0x1ffc15a866303b2) (w 0x2312415c77f1052 0x225418380d901ba 0x187c41582b71136 0xb6c0e0803f0f1e))) (q (q (w 0x1ffc3bf87b3106e 0x117c015829f01b6 0x2fc206dc13f029e 0x36c2508517018a) (w 0x12cc00a808311b6 0x65c1a68a728107 0x7041da84bd097e 0x34f435386cf0592)) (q (w 0xf047318081059a 0x20043918837013e 0x39ec3ff88290efe 0x145c01585c11856) (w 0x444050409f84b2 0x1d4c1fc8d5b0122 0x30ac3138d3d00f2 0x371437540db8b82))))) (q (q (q (q (w 0x2b409a804b00a2 0x19b40bc817b0c66 0x19a4134829d0c8e 0x226c11586630d4e) (w 0x44613e829f044e 0x1bfc6ad84f51741 0x7640888247138e 0x9642e080f9056a)) (q (w 0x44601f81c104b6 0x1bfc18f852519b1 0x89e2fe80110d26 0x2d1c53d83e908f9) (w 0x28405580611abe 0x2a54113800d00de 0x145c12882b7055a 0x4fc313825b04b2))) (q (q (w 0xfc0cc85c11856 0x28c6af8b46844f 0x242c037805f02de 0x89c15a81111002) (w 0x27c31380db007e 0x170461582590a2e 0x9440a7845f0056 0x39144bb409f827e)) (q (w 0x12cc00a8083013e 0x27e5b382a28107 0x12f41fb83bd0c69 0x1b0c0a983070976) (w 0x224c31d89510d02 0x125416781790c82 0x38346e9817a81b7 0xa2c30480db0246)))) (q (q (q (w 0x28f41678495051a 0x11bc0af8837040a 0x20a43bf87b30ec2 0x20c0158bbb0ffe) (w 0x914165408391b6 0x1c0c38686950d32 0xa2400f862081b7 0x30342b8411181d2)) (q (w 0x39ec041414f9626 0xca4257847c82a7 0x57e190832b063e 0x140a113c4350239) (w 0x532041c08302a6 0x339a0a9c005000e 0xa2e00880350722 0x104146c5a10bad))) (q (q (w 0x1eaa151cce716ae 0xcac15142db8266 0x31c0b48dd100f6 0x2c0c5ab8ca48723) (w 0x6840628bf3094a 0x17d21f4c07905e2 0x167c17782a3094a 0x28c01180f687ef)) (q (w 0xbc429740a3823a 0x140e01a80aa88df 0x4428183b904f1 0x243ae450380f2) (w 0x16fc67182788a2f 0x182604183e70b43 0x187e5ab8b590671 0x4401a80230229)))))) (q (q (q (q (q (w 0xa2e13080c70516 0xa8c5ab8b6b0349 0x140c304828b0796 0x12cc09e81390a2e) (w 0xac04183e704d6 0x16fc3dd428b802a 0xc1c5be8eb28a07 0x12fa28bc689117a)) (q (w 0x2841dc8023044e 0x22ea113c0350156 0x2ac053804100c2 0x1a404c811c8c13) (w 0xf3c25f839b086a 0x4430483b91abe 0x145c367822701ee 0xadc10f82170192))) (q (q (w 0x26603c816f02d6 0x2d5c0208d5f0145 0x2d22051c49f168e 0x28c0b580990192) (w 0x26603c84b30bfa 0x2d5c5a38cc70bb1 0x314048899b02d6 0x12cc04c80070016)) (q (w 0x266015850300f2 0x340078c130d81 0x28e19180090642 0x3de0b78e2902d5) (w 0x324113c61f0b41 0x1ec15182f502da 0x126c113451781ee 0xa2c04c8517093e)))) (q (q (q (w 0xac00a826b0a06 0x20c1f380a30966 0xfdc09c82608133 0x89e25089410146) (w 0x12844a083f704c1 0x2d5c08f426b8966 0x6940b5803f00f6 0x25041fb826b018a)) (q (w 0x89c25984a108de 0x12cc051809917aa 0x26604183e7002a 0xcbc0648047023d) (w 0x28e4d68b570c3e 0x89e4d68b5716d6 0x187c05180c91bdd 0x89c26189ad16ae))) (q (q (w 0x89e2fe85708147 0x9ae4d684f90349 0xce4064840902d9 0xbd42ec85d704d6) (w 0xa2e4d682a316ae 0x32624d80c902d5 0x472151c0c70229 0x167419c8369050e)) (q (w 0x26b45ab85d90bae 0xbc42528b748a07 0x175c1358a908a2f 0x26b45ab8b990bb2) (w 0x25940e98ccc84d7 0xbbc66b45a18bb2 0x16840d24609818e 0x74c6c8461f935a))))) (q (q (q (q (w 0x5ac083828904ca 0x694261801100ea 0x41e25289ad0c3e 0x69414481d10229) (w 0x39608380c501ca 0x145c2818c991999 0x41e4d6819f05e2 0x5e400880e90165)) (q (w 0x140e090813d0272 0x28e051872d04f1 0x283a281caf90a05 0x145e01582b70102) (w 0x140c24f807f02dd 0x140e28b802b0146 0x24e449982bf0101 0x24006800f0e1a))) (q (q (w 0x282281c02b0a06 0x4e400880351a2e 0x7fa01ac079027a 0x1e44d683390082) (w 0x2a545a48c508083 0x10424f816f056e 0x26b42fe80350192 0x1baa01ac0790056)) (q (w 0x3400780418b76 0xd428140c98012 0x7c15140358192 0x3a42618289034a) (w 0x28e06480a283ff 0x2f9c15b876702d9 0xeb41d382270e32 0x28c24f80f700ea)))) (q (q (q (w 0xd40ff89210056 0x3da051c0c9135a 0x28c145807b093e 0x32401a81ff1242) (w 0x26b40724035935a 0x28c1fb86088147 0x41c13581ff1242 0xaaa051c4a1135a)) (q (w 0x5e4064c6411252 0x11f40f0812101cb 0xc7c3d489390e0e 0x24190800d001e) (w 0xd425080a30646 0x542fe80990966 0xd604183e70056 0x33d204cc0830821))) (q (q (w 0x54425e40a39b62 0xb2c163890f1ae2 0x1d6412283c10102 0x1de43e587d50e3a) (w 0x6f4666408184fa 0x6642a18b13132a 0x3de4d685fd033e 0x17dc2f8827b05e5)) (q (w 0x3dc135849d0a82 0x3400780da81ef 0x4940bc864701ee 0x2b0412289f50e2e) (w 0x170401580f90102 0x3469a408184fa 0xb2c12387dd01ee 0x1f543ac84150b9a)))))))) (q (q (q (q (q (q (q (w 0x170407c87790f96 0x36d4015808104fa 0x26408880a30966 0x20c1f38015006a) (w 0x2062438400806b 0x182a041c9dd10f9 0x235a04cc2891d1e 0xa0c4d04035806a)) (q (w 0x162445240a38502 0x3de051830901b7 0x1f044a8890f15ad 0x161c55b86650cd2) (w 0x7142eb81cf045a 0xb241668663002e 0x1ddc07c85fd056e 0x1a341db410781ee))) (q (q (w 0x6b409683f5077a 0x8b42f184bd09c6 0x254448787bd02f2 0x1a1c44988a912fa) (w 0xc1c22986810d06 0x1ddc3da8487020e 0x41e01580f70f72 0x1f1c088c9651af1)) (q (w 0x41c22a80f7035b 0x41e01584550962 0x12c40ffcd9d0f69 0x39b2140c03504d7) (w 0x2c32145c859101e 0x1a5c13883ef15c2 0x12ec25e83bb077a 0x224c4c289510d86)))) (q (q (q (w 0x3832151c4870c82 0xa8c0bd81790262 0x1e1c40a8ac31792 0x90c120824710be) (w 0x203c13842c78592 0xef42b8852710b2 0x12ec25e83b90776 0x190444989510d86)) (q (w 0x1e0c14542cb8bfa 0x5e406c80dd0262 0x16e416382cb02f6 0x36616484870b7a) (w 0x1ddc3dc8bef0545 0x7c473a40dd8f5e 0xdcc1dc87bf0ae6 0x19a448a83b7076a))) (q (q (w 0x6400d81d9045e 0x4845e682b50722 0x2f4406e817b02f2 0x1d5c3e0871b1586) (w 0x3643dc87770f5e 0x17f415b82cf0592 0x90c1228241048e 0x2bd44e440d98bb6)) (q (w 0x16f465d817b0506 0xc7421740dd8bb6 0x5ec5a480cf0642 0x99c3e18e750b2a) (w 0x16d447f85d71ba6 0x163c18287bd002e 0x3743bb87c10e36 0x3e42fe848701b2))))) (q (q (q (q (w 0x91c22a8dd50962 0x5e12182450482 0x13d443b8b990349 0x17f42b885731ce2) (w 0x393443b40d99baa 0x119c1dc837310de 0x1b0c3208985097a 0x13d404f40dd9126)) (q (w 0x36204fc8ff10ee 0x12f406e83b90242 0x16f4438809f0902 0x6b444986c308aa) (w 0xee413f41ad88aa 0x243c43880d9013e 0x16f4142822f0cd2 0xad40ec84550056))) (q (q (w 0xfa471681a4813f 0x175c2c98263001e 0x1f0438d87571732 0x33c090809f0f8e) (w 0x6b40bd81791806 0x21ca04fc4551baa 0x16f42dc887712ca 0x1f1c1708e7481b3)) (q (w 0x23fc2eb827b01b2 0xa0400b809f08aa 0xd40838245048e 0x203200bc02b002a) (w 0xa2447f811d03a6 0x5c06cc0ed013f 0x5e01a801508aa 0x39cc443410791be)))) (q (q (q (w 0x5c083825b035b 0x41e2588912802f 0x1712131c8dd002d 0x16bc4394281890e) (w 0xa1612d82838b5a 0xa2e0c8818f045d 0x5e00b828504c5 0x211c22a80d904d5)) (q (w 0xafc43b40d98962 0x1eaa131c5bd0fb2 0x21c2131c263148e 0x176c718848101ba) (w 0x1f6409988d910e6 0x3dc2de85b9048e 0x44413182b70056 0x5c06c845504c6))) (q (q (w 0x37646f8015006a 0x4462de87210fb1 0x444131c7210f55 0xd400b80d901ba) (w 0xbc464940dd802a 0x115404f41118a7a 0x31c08c409f81da 0x31e4348b6d034a)) (q (w 0x3864063898d089d 0xaf415f87731116 0x21a407685fd056e 0x220c39882a7103e) (w 0x2cc4948247048a 0x1f8409988d90c82 0x36406e80ed013e 0x5c01a802b002a)))))) (q (q (q (q (q (w 0x3662d987aa818f 0x1ddc3d783970c29 0x1a0436185b30f72 0xae43208893130a) (w 0x41c06c88d90576 0x3642d9826281b3 0x239206cc02b020e 0x16bc3ec40dd8962)) (q (w 0x26141cb8bd0820f 0x236444986c30c82 0xc5418b8aba8233 0x98c145811884c7) (w 0x2cc33385af10b2 0x4cc15c88d90c8a 0x36406e80ed020e 0xac01a8017018e))) (q (q (w 0x3662fe898c8167 0x3740598721020d 0x5e01a8017018e 0x5c01ac5bb1099) (w 0x2b32059c017104e 0x9b42f040c78bfa 0x46601a882681bb 0x175a142c01718b5)) (q (w 0x7c53842a39ac2 0xa1404f8df8858f 0x5e00b80b3002a 0x20da059c3730ed9) (w 0x17f45f54285929a 0x26a46c5882c8593 0xb366188e528597 0xe462fe85371551)))) (q (q (q (w 0x34ca1cbc48710ed 0x15c405580a900aa 0x26b42fe8e82874f 0xfde241869687d3) (w 0x2102208c1d11019 0x5aa20ac87f090e 0x3a22281c2f5043a 0x145e4d685eb0a76)) (q (w 0x17f428f82171a45 0x163e72585848b13 0x259428b84c70b11 0xc7c619451788aa) (w 0x16122e6c323001a 0x164c64f46098636 0x12042938ed48c2b 0x14741ce85f68c3f))) (q (q (w 0x147a310c5fd0b12 0x18840474627843e 0x13e419c46218bfa 0x18d65108e8a8c67) (w 0x2dda331c01718a9 0x12c43f5466d8bfa 0x16bc3fd46958fd2 0x1fcc2da87f88d33)) (q (w 0x16ec04f87e88e1b 0x563318017002a 0x14742c4846d0bed 0x5434c409f8bfa) (w 0x289200ac0170fe6 0x12243ad401783c2 0x1a66315895e8cc7 0xefc3fb85430cd9))))) (q (q (q (q (w 0x1d9e2448a4a8ebb 0x18823bfc25d0021 0x24c42ef4621813e 0x1ece2dc8bee8f1f) (w 0x1af2406c4b1104d 0x49c56748299762 0x66c27e482b86e6 0x164c6c884590b1e)) (q (w 0xc6c46f84b912ca 0x1db2451c0151b2e 0x1f4245dc7db15d6 0xb9c69d48c59b02) (w 0xf9421748dd85d6 0x122448d8c029227 0x77c2588aab1237 0x2f54594492191b6))) (q (q (w 0xbac1738d2c929b 0x67c1738c9692b3 0x25de654801492b7 0xc4400a48a39146) (w 0xc2c13982fa931b 0x321c45d499b8302 0x1b0c45e897d118a 0x12c44da84bd0d9e)) (q (w 0x87c2b883b918c2 0x228c2fe899b0616 0x266e00a898d0302 0x21e24e0cc031189) (w 0x1f8a4e9c7dd03c2 0x36043ac49dd91b2 0x1b3c45e88c51236 0x253425889b5097a)))) (q (q (q (w 0x6040c289f58e5a 0x228c00a899b131a 0x134c1e885729337 0x692507c331066a) (w 0x345466c8a1592ce 0x350446f8a258bfa 0x28be4cd88a3002a 0x178c76d82490e65)) (q (w 0x139c36289511772 0x254c47f84bd0b0e 0x28f639684b3136a 0x1c8c41784951c81) (w 0x12c414288310ec2 0x1cb418582b7147a 0x614748872d1242 0x266c517898d0302))) (q (q (w 0xa1601580151146 0x6043b2812501c9 0x1f4c072c31103c2 0x2486427802b002a) (w 0x20a4563499b850a 0x209c25888391053 0x1d9445188571d22 0x213c4cd898d0302)) (q (w 0x2952142c015050a 0x20bc3b6843b024a 0x228e3ed887d0e56 0x246c45184b11081) (w 0x228e395876d0782 0xb344cdc0ed165d 0x7446ba832f135e 0x61425c8ccd03a6))))))) (q (q (q (q (q (q (w 0xb9c0d28a450622 0x17f468a830b05d6 0x3ac2517c285002a 0xa2412e81d303a2) (w 0x12e451788d701da 0xb9c0d28a45030a 0x17f468a830b05d6 0x28be14280150622)) (q (w 0x26c4361830314c5 0x494322889314aa 0x1db445d88a30492 0x28f63ed88790e56) (w 0x3194612836d08f9 0x164c61a8cc10242 0x1b0c64f8e3712fa 0x42c25f84b30512))) (q (q (w 0x6942d0843508aa 0xbac17388d7135a 0xc440c28a2f0e5a 0x291e1428015148a) (w 0x1b3c525c1e113dd 0x27625f809d14e3 0x266c05a8b1504c9 0xc6c04e84350236)) (q (w 0x3b3c14481a503a2 0x1cb452384b101da 0xc440c28a2f147a 0xadc0158285148a) (w 0xc2c00a82e705d6 0x12546e9409d802a 0x21fc3b688bb1146 0x28be0f08d8c9147)))) (q (q (q (w 0x28bc51ec2790f9d 0xb1c08d4a458056 0x291407684550512 0xee41e883331332) (w 0x87c2b8856f1626 0x345466c8273034a 0xc2c15b88a30bfa 0xa1454583110302)) (q (w 0xbea163c09d002a 0x274163827319a2 0xc2c0c085fd1a2a 0x283a163c0150622) (w 0xb144514a0f8bfa 0x228e3ed887f0eda 0x2d4a522ca8b0029 0x28f4523c6411252))) (q (q (w 0x28f606780ed02f6 0x1f724ecc1e113b1 0xa240d389d91852 0x1f72539c72d147a) (w 0x276445487e313fa 0x28f414481a7045a 0xc2a4fec72d14e6 0x228c4fe8a3d856e)) (q (w 0x2741638a451c06 0x27600a82850056 0x74c14480ed0599 0xb4c51281a504b6) (w 0x17f44b3830b18f2 0xa146548a8b141e 0x272163c09d002a 0x12546e042cd92ee))))) (q (q (q (q (w 0x20c441b87611147 0x2ee24bbc0cf01da 0x20fa4fec8310962 0x16d464e8a258962) (w 0x92439787170e46 0x27f612d8d9313fa 0x12c44188df7106d 0x254448784bd136a)) (q (w 0x27f411686650cd2 0xa2412d81a71b26 0x1cb41858e9112ee 0xb1c1668a7f1516) (w 0x54142802b013a 0xb1e51e8a46813b 0xb360c08aeb0ec9 0x209c6d580ed19d9))) (q (q (w 0xc2c7488c7905a6 0x1f4c65485fd12ce 0x213c00a802b01ca 0x248604e892081cb) (w 0x223c36d84b11369 0x61415b8827171e 0xc4418588571d22 0x248400a8a7f1952)) (q (w 0x27442780e510a2 0x13540d2409d850a 0xa1669d858901cb 0x246a070c0e11145) (w 0x23fc46f48a3877e 0x18c2be847c9243 0xf440fe86f115fa 0x2c4c28d82170932)))) (q (q (q (w 0x17f42d38e4d0616 0x188426884b90b9a 0x12e446f451b8a6a 0x14e40a789b68b4f) (w 0x6144a6414f8bfa 0x1b24fec015129b 0x34041e082c51ba6 0x224c36184bd1a06)) (q (w 0xf0448d4a459b02 0x291438e87590fa2 0x169c4fe84b1136a 0x544c68181030a) (w 0x27f612489c48b4f 0x253600a894d1319 0x1c5c0ef82490605 0x201428b8aaa8607))) (q (q (w 0x12fc46583031236 0x224c4d886c3097a 0xc0e258802b0c8a 0x360428bc9c10eb1) (w 0x60404e83031383 0x544c681850e5a 0xc2c2d3894d0962 0x6042d389f5002a)) (q (w 0x316c00a898d030a 0x34ec0728d228607 0x115440045a78bfa 0x25362fe8e8316d6) (w 0xc2c16981a511be 0x17f468a89671d22 0x34340d2498d9952 0x1b24facd3b0bfa)))))) (q (q (q (q (q (w 0x77c555891b0782 0x544c6830280db 0x2184070876883bf 0x27d425881a512ba) (w 0xb545fd8dab10da 0x29fc18582d905a6 0x77c1818015013a 0x260e396898281c3)) (q (w 0xcec066891314bd 0x75408d8983081a 0x66c4a988ff08aa 0x22f40bd80cf00da) (w 0x29fc39684bd0d9e 0x26d462d82d91516 0x38453f81df0966 0x1b6181801505b2))) (q (q (w 0x8b408981a703ad 0x1b3c27389490bb2 0x125412484bd1db6 0x20c43b088370e46) (w 0x29fc39683111d22 0x25e416c88db1516 0x77c015806d0962 0xc2c00a80e10606)) (q (w 0x53c0d2406d802a 0x2a2c13985fd1a2a 0x27a070c015013a 0xbac17388dd01ca) (w 0xa246be8c10813f 0x1c74092871681cb 0xeca089cc650492 0x69c55c81131972)))) (q (q (q (w 0x29841b6831f01ca 0xa1410f8217136e 0x3842fe872d04e6 0xac18881850302) (w 0x5404e806d0966 0x1cb455840e58232 0x26745674119830a 0x26d408c88510e4e)) (q (w 0x169c4db82eb06da 0x61407284b104e6 0x17f407083110302 0x1f3a070c015013a) (w 0x5e45c880e59b32 0xeca08cc647121e 0x384185414f8e5a 0xab428f40e1802a))) (q (q (w 0xb540d28d3b09aa 0x38418585fd05a6 0x1c92070c015013a 0x210a0efc7171236) (w 0x12f2142c76f1236 0x243c4628d811902 0x92411686690c8e 0xa1639681df050a)) (q (w 0x20e4426888f10b9 0xa143e988510e4e 0xc440c082fb1816 0x3b414481a703a6) (w 0x6640cd809d0966 0x1b401580e11516 0xdfc0084303802a 0x29b442f45a7863e))))) (q (q (q (q (w 0xddc34d868b099a 0x1c5e13183b3071a 0x1c5a46dc72d0226 0xfcc46d856518ca) (w 0x1a8c36184bd097e 0x5ec32288931362 0xc9c1a58c110096 0x16840eb84e709f6)) (q (w 0xa24067810b0212 0x1cb4261819b0a02 0x1a6c265868a8213 0xe341a6837711b6) (w 0x1cb413183b3076a 0x12f425f83f30226 0x199c11783b300a6 0x38dc32286a70dee))) (q (q (w 0x140408981791c12 0x31744d540538e5a 0x191c48a817901ca 0x69c029822d0cd2) (w 0x12c422f872d0212 0x14e0cd819905f6 0x1d9416681250c99 0xc4428d80530fa6)) (q (w 0x380c17d82b71516 0x274036802b0606 0x3840cd8199002a 0x266a029c0150616) (w 0xc7c2278c0d065e 0x34ac2928c4b0ae6 0x131c654830b055a 0xa2412d81d303a2)))) (q (q (q (w 0x6740cc85fd01da 0x235a084ca7f1516 0x6740cc8e91129a 0x1a2166c2d90212) (w 0x50c0fd8a611b9a 0xb641668b3d0022 0x12cc2d381990bfa 0xc2c26182590212)) (q (w 0x384545808d00a6 0x5600a809d00da 0x14e17582e70349 0x1f72036c10b0511) (w 0x276442876f1c22 0x1f443b18e111091 0x1d0446c873881c3 0xb366cd87368213))) (q (q (w 0x394181c5bb1355 0x21405283b914d2 0x3d419980050046 0x116c0c3825d019e) (w 0xd940ea83110512 0xb2c2c98d91193e 0xbac17385a1086a 0xc2c25c805305b2)) (q (w 0x211c74c8772869b 0x25642d88e3a8987 0x146e43081a489f7 0x1a6e75483bf14a1) (w 0x220a38bc5b10e9d 0x294a46dc69b0b62 0x1d2c39c83bf024a 0x10fc46d89138e6a))))))))) (q (q (q (q (q (q (q (q (w 0x33a246dc225002a 0x10fc46d883101ca 0x258a46dc225002a 0x5438b8ea9058e) (w 0x37b46664717844a 0x15cc72685eb03a6 0xb9c16c85fd0ae2 0x1664378494d833a)) (q (w 0x162424c8339098e 0x258e0ce85350b9a 0x1c5c4bcc0e502f1 0x1b3c45e89631176) (w 0x25341dc83cd097e 0x236c188818701b2 0x89400a843f0966 0xb1c75440d985b2))) (q (q (w 0x27c63687450422 0xbac17380d91c76 0x12cc112801505b2 0x337c1a6409f8616) (w 0x27e1128015013e 0x22f446283731175 0xefc62c84bf0d9e 0xefc46540d99772)) (q (w 0x1b0c25d84bf069b 0x10a42c247179126 0x74c1448ccd0636 0x15c42b98e4d0bd6) (w 0x12fc1dc83bf1196 0x270444986c30976 0x14c17382d90bfa 0x27c2588ecf0616)))) (q (q (q (w 0x3af4224874891b7 0xefc44e85711c9a 0x31fc64e891b0772 0x542fe88db18fa) (w 0x236e04f84b1044a 0x17ac651862101b1 0x10d42128289193e 0xb6417380530b42)) (q (w 0x3b3c46d84b90616 0x14e112809f0962 0x1f8204fc83d0349 0x42446c80d98892) (w 0x112438a462198fe 0x12ec25e83c10e62 0x236e176830a907b 0x18a407d405380a6))) (q (q (w 0x2cfc3fa40fb917a 0x1fac46c83730f92 0xecc3f481210962 0x22f44be8ea902f2) (w 0x1fca314c6cf0d86 0xefc4f9494d8b6a 0x1fa24b1c5fd0772 0x23643e449838962)) (q (w 0x1fec2c9870c931b 0x12fc24084490bea 0x1d741788629097a 0x89400a80530e76) (w 0x26364c687ea93e7 0x3aa43f484b104a2 0x167c2cd8972948b 0x25ce25d84810bea))))) (q (q (q (q (w 0x10d42248b990ff5 0x224c3618973148f 0x14c39d82ef148a 0x22fa528c225002a) (w 0x236411787c91206 0x12c414487eb034e 0x5e43f480cf0242 0x252445e8ea902f6)) (q (w 0x258c27a8aac917f 0x297e25f83bf0fee 0x11243fd89650e19 0x22fc3678a5f086a) (w 0x176c4f98a5118e6 0x89400a80530e76 0x1fac21e8982917f 0x246c3148983897e))) (q (q (w 0x89400a873b0eba 0x3aa460186948c53 0x1fd409289bc8d2b 0xb743fb80330f92) (w 0x25cc1df8481056e 0x190449484bf0976 0x1d6c34a88930d86 0x89400a873b117e)) (q (w 0x14c39d8a4700a6 0xe9a019c225002a 0x1fdc38f896303aa 0x17f41dc83bf0782) (w 0xe9c48d8982874f 0x224c361803318e6 0x1d6c0c486290d2a 0x54029873b117e)))) (q (q (q (w 0x1cb425f4033844a 0x1d44224888a80a7 0x18a647b86ce874f 0x1b3c45e845f0a2e) (w 0x1c4445e86208d2b 0x31f422f82c50bca 0x36606c87388c43 0x149c1dc85711139)) (q (w 0x1a5431084bd14c6 0x89400a80d90bfa 0x26d41128015074e 0x3aa43a7462188be) (w 0x3aa43a8475d8b62 0x1b3c45e875c917f 0x10fc2588c7e8ebb 0x2314258897892c7))) (q (q (w 0x12c46fa883692e7 0x22f44b94979936a 0x260e4bc84bb0d9e 0x89400a89630eba) (w 0x125475487348ebb 0x22fe1128015117e 0x16c44a184950ee5 0x31c44245b1881e)) (q (w 0x16c425d494390fe 0x12ec2438d008b63 0x27ce50389bd897e 0xe9c50384871079) (w 0x27ce112801513e6 0x281e44284950edd 0x291e25d89130d36 0x294641e8487074d)))))) (q (q (q (q (q (w 0x297e3a8843d106d 0x2572528ca511379 0x27c3a284b11d52 0x12fc5bb8a4694c3) (w 0x89400a85fd1306 0x1cd45d4874a948f 0x20c44bc8a6294e7 0x297e52f8a73087a)) (q (w 0x25e2539c14b02bd 0x104e25e83b50826 0x12c452f85710772 0x29ee11280150bfa) (w 0x15c44b988bf1505 0x29ec3538a5f117a 0x17f452380e10962 0x1ce2070c225002a))) (q (q (w 0x5e47548735024a 0x38436788bd12e6 0x87c1748225002a 0x298c04e40e18616) (w 0x17f425e83b90ae2 0x26dc45d48bf93ae 0xaa423381e106da 0x185c49185170266)) (q (w 0x22fc36786c3117a 0x87c070845f13ae 0x26b413981a505d2 0x38618582b70bfa) (w 0x544b185b11305 0x188425d45b1844a 0x1d722d8c5b113ae 0xb942d8c5b10d2a)))) (q (q (q (w 0x236453046218616 0x13542c48211058e 0x8940d28d3b18da 0xb1c17485b0858f) (w 0x89400a80e10c42 0x359c43240e18616 0x30ac12d84950892 0x69443687450ed2)) (q (w 0x38416982d705aa 0xc2c15b8225002a 0xb1e31c88d881c3 0x17f473b45b1890e) (w 0x14c1dc8e768c43 0x3a8a029c5fd097e 0xdb42d389af13b2 0x12c423e8da508b6))) (q (q (w 0x312c42046958bfa 0xa945aa81d903c2 0x1a5425987d1100a 0x33042bf825d02ca) (w 0x17546b48311080a 0x69c0e981b70bb2 0x5ec09080cf0512 0x89400a85fd02f2)) (q (w 0xb5c0ce819b056e 0x14c36788bd0c2e 0x14e0708b210616 0x210a34acb3108f9) (w 0x1a8c34a872513fa 0x5ea34ac72d1362 0x33c66086950c8a 0xc44144816502b6))))) (q (q (q (q (w 0x176427381d309ea 0xb5c02984350bae 0x14e0708b210616 0x175c2ea842519d9) (w 0x254472189dc8d2b 0x1d7636786c5117a 0x221443b824910b9 0x12f424381590fc6)) (q (w 0x10d42ec84f50e5a 0x1a542c3875d137a 0x2c84029845f0966 0xc2c16b80e1056e) (w 0x1da625888d680a7 0x239442348bb80a6 0x22ee02988bb117f 0x1f2c3f08bcd0b19))) (q (q (w 0x5e446c80d30ef2 0x179410784cf02f6 0x25444ee8109090e 0x1b3c362875d117a) (w 0x22ec22f89f314a2 0xadc112801500a6 0x2c8418582d70382 0x1884503405381c2)) (q (w 0x12ec25f83bf0772 0x163668f82888213 0x5ec3aec25b019e 0x5e4090815f1d06) (w 0x17f408486cf117a 0x66c02982fb033a 0x42618580e10332 0x13d452f8edd0511)))) (q (q (q (w 0x12c40848cdd03a6 0x3840298225002a 0x210c3ae8dc08213 0x4244da88051d06) (w 0x14c17d819d0bfa 0xc2c07081990336 0x1dd43b3887e8213 0x275c3208dd3130a)) (q (w 0xabc6518c3b02f6 0x74c14480cf055a 0x10d41dc85d90c42 0xadc2fe84bb097a) (w 0xc2c0cc819b05f6 0x12cc34a805313ae 0x57e070810908be 0x178c3aecc030ee9))) (q (q (w 0x1b3c36288bd12a2 0x12cc34a858702be 0xadc084845f13ae 0x42618580e100a6) (w 0xee456d415f8ed2 0x1b0c25d84bd074e 0x17f4320889312a2 0x2bfc12d88448d2b)) (q (w 0xe623b3c8471092 0x96c06784c31d32 0x149c2b781d30512 0x1b144a885e30bca) (w 0x1d9c3ae89b50976 0x17f425d86c512a2 0x1a540cc819b05f6 0x14c0af89b501c2))))))) (q (q (q (q (q (q (w 0x5418582b70212 0x300c63e44c3844a 0x5434a84c312c6 0x42418582b7044a) (w 0x130e029815f136a 0x12f434ac3bf1139 0x96c1cc47698976 0x1d742f18c030ee6)) (q (w 0x1b1445e89510ece 0x26d426187690d9e 0xadc112801502be 0x6640cd805305f6) (w 0x14e084830b01c2 0x38641285bb107d 0x1d1a084ca81106d 0x355c0de415f887a))) (q (q (w 0x12c4626852a8733 0x12ec24387eb0987 0x1cec52288930d86 0x5401980530ffa) (w 0x3a5c3fd452b844a 0x1cec29584350892 0x89400a803300a6 0x130c2d887ea8a57)) (q (w 0x1fda261c7c90ffa 0x298c3fa83b9018e 0x26143618bb7097a 0x121c46c86411126) (w 0x1fa425887eb0266 0x1f2439d84c3087a 0x130e11280150ffa 0x14c261852b18e5)))) (q (q (q (w 0x18e475444c38066 0x12c43f4843d0a57 0x16c611280150e76 0x1fac2588e910fd1) (w 0x6c231cc7fd090e 0x8ac11785b50386 0x196412d81d90ff2 0x4c430282df056a)) (q (w 0x2b4069875b0242 0x22f40bd8c0302f2 0x9f425d86cf1292 0x18e43f587e50ef6) (w 0x14c11280150e76 0x28b45db41c38066 0x1fd4090860582f2 0x1fdc33680c71ce2))) (q (q (w 0x196625e8a630772 0x1a3434b83bb0765 0x2b406981310c1a 0x22f44be817b02f2) (w 0x111c32c86cf0d86 0x16c43f581c30886 0x1cec1288c730c72 0x1f943bd8225002a)) (q (w 0x130c01980530fde 0x5bc20580ca8387 0x14c626440b82d2 0xfa43fd44c38066) (w 0x12ec53184490fee 0x121c46c88930d86 0x130c3f484b10fd6 0x1f9c00a873b0ffa))))) (q (q (q (q (w 0x1f2411281c30332 0x1c320e1c03300a6 0x70c019805304b6 0x14e12a81a48067) (w 0xba418541c3935a 0x235c0e1876b07d3 0x103c165840f0b76 0x70e540852b092a)) (q (w 0x2c840e6c1cd0e51 0x66c2dd830b05f6 0x1cb472e44c38332 0x176c26181c28a57) (w 0xbb45c141c3887a 0x12e434d88708987 0x103c46b85bb087a 0x116a0e1c1c31502))) (q (q (w 0x25945ec85b189f2 0x1b940e146399b22 0x14d469141c3881e 0xba43b046598aa6) (w 0x20dc3e78e110616 0x17440e3466d92ba 0x336c5c48a870672 0xccc51d469b89ae)) (q (w 0x61c34d85ab0d22 0xc4418582e914e6 0x351c1f084d7034a 0x2a5c18d82550cda) (w 0xecc07d86a68d23 0xc2a07dc36d18b2 0x1f3c70887611bfe 0x336c3b4470d906e)))) (q (q (q (w 0x224c05286c30092 0x33c48e81770772 0x33cc038805d182e 0x12040ae8187028a) (w 0x57623f84770242 0xc7c1bf89ff0021 0x267c0d2831102ba 0x95412e870d07c2)) (q (w 0xcc07c81c30d22 0xb460b415d85fe 0x1da2386c2890866 0x48424081771156) (w 0x2c123aec47f08ee 0xbfc0198767844a 0x22ee5ec8aa68fd3 0x70c348815d0fd1))) (q (q (w 0x57617f803301f2 0xf0415286730765 0x1f3c417872303c2 0x11ec23c836d07c2) (w 0xbec590815b02ca 0x2a5c188830b056e 0x1752339c1990336 0xf7c66085d70b62)) (q (w 0x4842408e388b63 0x16c407d847f08ee 0xcc59087230492 0x70c1df80f905fe) (w 0x20dc708876111ae 0x57433988310f9e 0x3ee17f80330386 0xd244498e791119)))))) (q (q (q (q (q (w 0x4842408cdb02ee 0x169c4fd84770eba 0x1c3406780f101de 0xcc3b385b187c2) (w 0x57433980fb05fe 0x70c07c82ff0066 0xf2412488c681f7 0x8560c1821482bb)) (q (w 0x1d760cc819b13b5 0x298c4178a971061 0x224c4c286c3176e 0x4cc24388d90c82) (w 0x1d9e41288370f9e 0x175c2ea845109f9 0x145c44f88c48fd3 0x12ec4aec6cf117a))) (q (q (w 0x10d42958183136a 0x1c3427e80cf0bb2 0xc443f48cc119b6 0x25ce17f80330aa6) (w 0x7cc291821f0615 0x26f62438dc09307 0x260c04f886d0a36 0x6f40088289019e)) (q (w 0x87418549d7844a 0xfa40c349f3814a 0x69418889f313fb 0x10c422e88a70662) (w 0x345c144802d003e 0x121c524433181e2 0x229e04f886d18da 0x25764da895d0ed1)))) (q (q (q (w 0xdb406788a707d2 0xcc40de89d70512 0x154c11282550b06 0xcc2ff89731bb2) (w 0x275e1ee83e505fe 0x275a4f9c5af10b5 0xcc0e1876701f2 0x31fa4ebc0fb05fe)) (q (w 0x14ac06c83a71c26 0xc444ae81830e5a 0xbfc019870d019e 0x3e42a9897313ae) (w 0x17fc0e180fb0ece 0xe1a4aec2ff0066 0xa241d781bd000a 0x108c65a85690956))) (q (q (w 0x1754174821d043e 0x14c660830b0bae 0x15641f289ad0bfe 0x13438149738bfe) (w 0xc4c3be87cd1046 0x12ec049869b001a 0x10ac4da8187086a 0x3c4185834905d2)) (q (w 0x1c342c2831104ba 0x17fc07c8c9100a6 0x25cc2ac8cdb135a 0xdcc453404d8bfe) (w 0x1f42029c09f0422 0x19043f187591682 0xadc17489c11b1e 0xa2406780530616))))) (q (q (q (q (w 0x89412a8331037a 0x322a029c3dd07ae 0x20f4528815918fe 0x8464ee88488127) (w 0x257402680f900a5 0xcc07d81c30ece 0x2a1a029c22505fe 0xc6c553832f17b2)) (q (w 0x25740268dd900a6 0x70c07d8767044a 0x24a026c2ff0066 0x1cb41da4053915a) (w 0x1a6e1748b828663 0x1df63ae8b2100a5 0x20f66608acb0bad 0x10d429584f503ad))) (q (q (w 0x336c1a480450856 0x33c0788287107a 0x175241ec2ff0066 0xa2438681d31982) (w 0x1d74590883d114f 0x1d7241ec2ff0066 0x33c3be495d9642 0xe7c6bb477d907a)) (q (w 0xdb40a78a970702 0x25f411781d900d2 0x24c36786c31292 0x25740b0815b011a) (w 0x8943ae83110616 0x69c0e981b7132e 0xcc3be828904ba 0x1d9c026883d05fe)))) (q (q (q (w 0x70c07c82ff0066 0x4cc424404d81f6 0x16bc44140fb8fc6 0x53e25f88d11166) (w 0x31fc44e8e0b0e61 0xe0607c83a70892 0x1d9e3ec85af0fc1 0x1df607780f10d25)) (q (w 0xc2a026c25b0099 0x2a5c3f442e585ca 0x2e470a82648fd3 0x202c63e483d809a) (w 0x12ec06c83a718fe 0x190444989290d86 0x14c59089b502f6 0x16d4443405381f2))) (q (q (w 0xefc44040d99132 0x22cc2d787309017 0x224c36184bf029e 0x25ce1e0872e829f) (w 0x265e17f8033152d 0xa2418582731a25 0x20f6026883d044a 0x1f844458e110ee5)) (q (w 0x1f8c0f0887e93af 0x6b614181ac93bb 0x304144802d184d 0x11ea503c42d0862) (w 0x15d42a9854f073e 0x1b0c25f83b90ae6 0x14e0bd80531126 0x309c060870d0595)))))))) (q (q (q (q (q (w 0xcc1128053019e 0x5940ad819905fe 0x6dc3ae830b0622 0x66c66681d31ad2) (w 0x6b2029c04d107a 0x3334029819d1942 0x14e41e804d0336 0x33340e985d901b1)) (q (w 0x66c02984350892 0x14e02680f9107a 0x3664d689671a79 0xe7e0268053035a) (w 0x20c42a7c3bf1cb9 0x16364d6858c907b 0x13f4197836516b5 0x35aa522c2511ad2))) (q (q (w 0x29260d68a478336 0x2204528c5b510e1 0xa24067854f14bf 0x29240ce819b1942) (w 0x2986026839f035a 0x20dc41289bd1061 0xe7c0268a48937b 0x10d43ce89bc9493)) (q (w 0xcac1ff80cf08f2 0x16a41448c35055e 0x17642eb8ca10616 0x66c21a82ff0066) (w 0xe7c52481ad033a 0x70c026805314c2 0x14e4f981a4809b 0x150c2ba88e915f5)))) (q (q (q (w 0x25bc12a81a505d6 0xaa21cfc4b909fe 0x1f840418773024a 0x26ac0f0892a89ff) (w 0x13fc2d787d910de 0x33c0bd86411252 0x276443e44ff844a 0x276443745a98fc2)) (q (w 0x69c2d485af0fb2 0xf8438645a98512 0xbb427f85a892df 0x2a5c25c830b056e) (w 0x13fe12d82ff0066 0x13427f84b90359 0x17fc2d8855889ff 0x12ec25f834d0b53))) (q (q (w 0x130c0bd88930d86 0xcc112883d0a56 0x16121a6c0cf05fe 0x16c62c989651596) (w 0x20f63b58e99107d 0x13fc0e180f90699 0xbb4072434d809a 0xefc25f830b1c6e)) (q (w 0xbfc019896f1062 0x20940998ce8937b 0x1dca418c8310f9e 0x228e44188471146) (w 0x31944658a5d1085 0x1f6446c883e9197 0x12fc36785af117a 0xbb445188cb077e))))) (q (q (q (q (w 0xf5c6608c9f0616 0x70c4de88310e1a 0x13417f803309fe 0x228a0e1c34d0512) (w 0x259421f85a911b6 0x10d417f8033044a 0x13407c81c30892 0x130c38b41c389fe)) (q (w 0x9921a6c52b02f6 0x176221fc7e904ee 0x333423b81d30846 0x120421f819b0b4e) (w 0x5ec44986c30976 0x33c07880ef069a 0x10fa1a6c2ff0066 0xd34453870d0182))) (q (q (w 0x89458282ff0066 0xb2c0d682ff0066 0x33340e98d12869b 0x10fe2ec85d70b3e) (w 0x8941a68435035a 0x70e0e184ff009a 0x70a1a6cc810fa1 0xed2026c04d1952)) (q (w 0x3620e1c56509b6 0x9244b544c3948e 0x49c3e844ff91a2 0x220c27f87308b4f) (w 0x1904308830a8b53 0x184609981e111b2 0x1c5238bc27b0615 0x1d443a5874902ba)))) (q (q (w 0x16d43a6415d8e72 0x13fc26e8b968fd3 0x33c411648318492 0x1bdc376894912fa) (w 0x139c12489c5114f 0xf2441884350bb2 0x1c543a38a970e96 0x1c5602682ff0066)) (w 0x5e40d381130459 0x33c4a488bd0512 0x380c25f852b0d9e 0x1138e5a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(10,14966702233),(11,1414189112973811759),(14,62871522074282909435568268),(21,1425454),(25,1004403328727646255),(26,786519),(32,80273610948695),(33,7822338328240803946633),(38,869295339906392089),(41,98967590600825),(51,15906463915),(54,977381735594729625),(64,563003285842878523),(65,9150639005139001606187),(70,11678122127),(71,8781713157805590659276),(73,106394770402113081545195617),(74,12482723895),(76,67298293027443060402089899309368754182),(78,1135039059976224880),(79,981883686357368922),(81,31339772772399),(89,1053928080819183644),(99,1085496717779533997),(100,157783878352922),(108,1121502422638190760),(109,11843102460087328178223),(110,14020088505350335438901),(112,14631485530),(114,963872585308356635),(123,35737819283503),(125,1135026965348057115),(131,12483239994),(132,16913186940),(136,9335174031210683146397),(137,4868256205953367868074600025489455),(140,1062228725184040930646701506657),(163,12885426231),(164,119859250954395),(165,107214867234971),(167,10589548122967930314840),(169,119859250946183),(170,166037731794982),(172,9298140877039728304144),(174,5111761502068101250244200284676120),(175,684603224963620951),(177,80273610948723),(179,121508719665298),(190,21139505174),(201,194621209362531),(203,14905419600110310195234),(212,2089335797133173826439968242941962),(214,2031858),(215,10846928735012546469894),(216,10847144912192706764806),(218,1071952929924194439),(225,13578307902655091572784),(227,1085495067303846033),(228,1621361843598065703),(230,79171683098711),(237,1878069770197671995),(238,2170465435547780508135207559380998),(239,8043483056850581717008),(242,163425616307353245215308726278),(243,94911671576630870917103660),(255,14631223386),(262,25942769225122153660684405521167855167062856146970),(264,1288168046524317820),(266,7896075760540889260118),(275,132506990665936),(305,548890),(309,122609976393818),(312,517249969341432039186687935647780430217282),(316,6510272592),(319,193528878342224),(320,4612231007314721120316),(321,1982585),(322,594277112177042965374771257382),(325,20267261987),(326,75264044959197960802418869),(328,517249969260297448407461202620828797698114),(337,9298280528218313679031),(344,9335110971468977643707),(355,436899747497443387),(356,8670987650769452613770),(357,1982678),(358,12215058456),(365,837769592356388891),(370,12953493661),(379,1135012671898730652),(380,4612208489316651499580),(385,102265051078683),(390,106115020095645),(397,1917155),(402,14794739153262386675778),(408,1504334226601549894),(418,12027736550504451858438),(420,13423403142),(422,981886983817895994),(426,100617059377302),(428,68916963067816319242567830),(443,12175328519691929477130),(448,7140032177227444056014261142102041),(449,119860459298954),(450,8634076146023963771018),(451,128657491845258),(456,1085496717779509393),(459,1134963187700703323),(460,68915671624571831195074727),(463,42041764588987667735089992589844480150),(467,9298275989428407902297),(472,555396320233986056471815510634630354583562),(489,16107839632),(490,71939720181062681467642022),(492,12470512451469814947858),(499,117660630597718),(500,12953428125),(501,1089990970819895442),(507,1010189298781447905144931418178),(508,842268248611438731),(512,436899747497435195),(517,465519862336850895076083253388),(520,11678310537),(521,871610742261008936700006309968),(522,9298212975316300472413),(524,8006323827735697784880),(525,19193847879),(528,626472924476817990714052501698),(543,76473745659163872220078254),(546,193522167455817),(551,8412692696941886718105),(553,3579082729848245289008),(555,6936682921528617173085),(567,76472675437228434505547921),(568,133055739748507),(570,9187577560622870315190),(581,9150566931049000927325),(585,123314123386407213708361757),(587,4421872330836653025046226767724572),(588,9335079443522806939842),(597,138553297944732),(598,508966138500882524),(604,139104932995265),(608,119853948862539),(609,76171514204273959291543735),(610,13577366650333239771233),(611,1982691),(612,16040878255),(632,13282196222757367775272),(637,9335169511665318731944),(638,131957033337000),(639,4169401058203879653393),(641,41875144472763757057525538908229812372),(643,1630361895557636173),(648,1085496717980573866),(651,1288149352678916154),(652,508966138500882520),(653,1080962878159519856),(663,66497856833787026402918545),(664,2515288693821595332952751874785324),(665,7383693401798483610300883088785451),(676,1135039063399416012),(677,1135039063399415980),(678,1080994218401956012),(679,62128917250070),(680,1135039063399170220),(686,14362787943),(687,13578388967448719925321),(693,2434136767347830231678982132613144),(708,71335294344913888814252206),(710,9298280542513843855510),(711,9003105606937009897652),(712,13724936101522781667380),(720,76473745542053789032677545),(721,76473598022154291630325941),(722,9150688575525389566132),(723,981886977240703003),(724,614090800347928272616303222822),(725,1135043461982617780),(728,9335174031210079535255),(731,238056548728879),(738,4612231007314788229180),(742,1085496715900305582),(755,8458074324795364698291946002014234),(758,1139543212648317098),(768,14351864145614343323654),(769,1860046026913169450),(770,58830046847002),(771,1825580289944514897476308764278790),(772,134156727959762),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,869253558061981743),(777,3023169),(778,1139547611231813799),(779,3547451),(780,37783101309053563839332412),(782,8670987650767372263578),(783,8744752048584893407279),(784,1121528813333381289),(785,3318029),(786,3481873),(787,8781708649255677567146),(788,23690174523),(789,3186967),(791,3449113),(792,3547417),(793,75264229480686291741327529),(794,76473745596113478644940969),(796,76473745663672971284521112),(797,3416349),(798,3547421),(799,3023135),(803,3514655),(804,3547287),(805,14499591230488700059682),(806,157783945601050),(807,14794739135668052885538),(808,14499591248083033849922),(809,3187015),(810,4612122915974116933661),(811,3186983),(812,76473450479738993033724076),(814,3350823),(815,1657386792259166225),(817,7084252339178893434944),(819,3481903),(821,4169432579003291918374),(822,76170222711482180439441494),(824,53332220182598),(825,343045006045288364044026243319866279510063),(828,4612208495361817796634),(829,2515266397298923014271456770277404),(830,3350845),(831,16645005523),(836,3547457),(837,14647165200672710262850),(838,247615514018863101733507317766),(839,14942313105852063088706),(840,343045006045288364044026243327567626174550),(841,124804368777350),(842,9150666008039900520529),(843,15052993570294320398402),(844,10293733599277256081474),(845,106114483200145),(847,4169450606598088638534),(848,2842959),(849,3481935),(850,539802914745270831757384581259),(852,282280555275775397087943393298),(856,50031806079002),(858,131957033336999),(859,14020647011082119643196),(861,3514715),(863,1085496717980950733),(864,133050705985670),(869,13577312604388663763017),(870,8191340772507713495179),(873,3383655),(876,2434149150677748454006948261855266),(877,37783101309053563100954672),(878,3984978645767281836079),(879,3481963),(882,14362828983),(884,2271899778577775247328590166507564),(885,80273610948710),(888,1139544862318485724),(889,1089951383434608754),(893,297140974714950986839901093940),(894,8781708649257690808459),(895,1080944184179867760),(896,3449209),(897,702641815480746012),(898,1116972981198831736),(899,1053922586415644778),(901,1715933586945441880),(902,999917328870596758),(905,37783101309060161311834200),(906,616565171077289191120021757999),(907,16443252917),(908,8855301942176215605295),(912,6107398203),(918,131951059804241),(926,684627416971264024),(930,810742502202212376),(937,6899861494274374975636),(938,616566986126428274670519730349),(942,1135013221453078684),(943,623996742093050394454129213640),(947,16644522042),(948,12987624852550708895836),(958,1022435325195247754),(959,1094481374360977542),(967,1562817797959811164),(968,2974049),(969,1504264404458881094),(970,626472924476876542457144828104),(971,75261867883058705618821159),(972,9003105606939157643476),(974,8597182656227613229250),(975,16912924796),(976,819738705199775883),(977,623997044324505297013253357740),(980,71939757254709658328088714),(985,1491059),(1012,133051108352024),(1029,1090003058870198353),(1030,122610244124758),(1044,68726658129949),(1045,508965587872096273),(1054,8043483033760837599254),(1070,4169428081451716706321),(1078,1135006073687965820),(1094,1094495120471548102),(1095,783705507583754289),(1096,1026942225639678146),(1097,3383583),(1098,35738154827798),(1099,21542158358),(1100,136349643227225),(1101,292766964349526058),(1102,1117024659184681049),(1103,157236270161942),(1104,10552654622728702066710),(1105,9150666044327743914081),(1106,35737886392342),(1107,1661884892717645871),(1108,3383599),(1109,2892063),(1110,2891798),(1111,3383611),(1112,1558296054712582203),(1113,1080943082252017745),(1114,8966117539901095993546),(1115,1026940026280878283),(1116,1139543211641249949),(1117,9298276039463033053394),(1118,3547423),(1119,16644784218),(1120,100617059221639),(1121,100617059246215),(1122,1288149352678916186),(1123,37783101309046964621803567),(1124,1441214007528063023),(1126,25841342136342),(1127,130857723322563),(1128,1585329197751664657),(1129,68916963040788673358667911),(1130,1753209),(1131,2031830),(1132,19193880635),(1133,16980123805),(1134,1139535513248047272),(1135,2031798),(1136,1360145915297792047),(1137,1094481374629412998),(1138,14630723674),(1139,109962371203209),(1140,999917328803635350),(1141,109413085282471),(1142,14027382918),(1143,129758144094347),(1144,1085496714558021771),(1145,26391433527322),(1146,19193585689),(1147,29058883643),(1148,562985691509096490),(1149,725165861937872960),(1150,1139543212648366288),(1151,136904768675993),(1152,9335137999664885547210),(1153,851266649557827642),(1154,3121505),(1155,1135035757280059467),(1156,1121530463808848073),(1157,963850593868234838),(1158,1292601820317581404),(1159,3514721),(1160,4169401060404111015983),(1161,72542412068318281699360792),(1162,3514703),(1163,360328655341477930),(1164,360326456318222374),(1165,53332421509149),(1166,436899746758737942),(1167,37782916774043986845720624),(1168,127557778718873),(1169,3383643),(1170,2892123),(1171,2842939),(1172,3416379),(1173,270248416054034454),(1174,707150362641645626),(1175,981864992377716826),(1176,3121499),(1177,1134987379708313724),(1178,864771402066083904),(1179,80273610948704),(1180,837749804301860922),(1181,2028448957264014187371642338213922),(1182,176474837868582),(1183,122060556427459),(1184,16980418780),(1185,76170554820422351037792362),(1186,1558304301049856026),(1187,819735405792378934),(1188,3547439),(1189,1071952930192605323),(1190,12885844032),(1191,100065357152390),(1192,3416445),(1193,136905573982361),(1194,1121529912374952103),(1195,8006855301971831169081),(1196,9335169500120178032760),(1197,9335151511563211907253),(1198,1135013221453078673),(1199,14315123807345938333762),(1200,16980418748),(1201,9150589446846235230297),(1202,139104933011672),(1203,12953542829),(1204,2892079),(1206,1071985916481233062),(1207,8966117539351071482006),(1208,1062978718233223343),(1209,1089950282312065105),(1210,1950159254032089135),(1211,623994322101219512941980426326),(1212,9298163401634934923350),(1213,292766964349526054),(1214,3383631),(1215,2892111),(1216,136905573965977),(1217,8670987639222902825099),(1218,3416411),(1219,1139547611231748312),(1220,2744607),(1221,5369282586),(1222,1288149353081815104),(1223,1134992872366907451),(1224,837755299443515453),(1225,8929061886975671803965),(1226,626472924476854024459007885506),(1227,8892389095555589742639),(1228,14228357269),(1229,65289927314005407328051336),(1230,119857237196827),(1231,16309330130),(1232,26391433494550),(1233,9150670558927857156264),(1234,1071957328373555342),(1235,13355929156955450859567),(1236,16242098279),(1237,102265051201563),(1238,2040037),(1239,132507124834505),(1240,3481969),(1241,1914091971019407408),(1242,138553096110173),(1243,1071985917487980717),(1244,1135039063399211180),(1245,3383659),(1247,94905289007684416478355482),(1248,157244794028188),(1249,292764765326270502),(1250,1657386792259026961),(1251,770203506942501000),(1252,4612208486566060326968),(1253,981884780365078567),(1254,1441187618846343197),(1255,9335151499467107565724),(1256,1360145915297783846),(1257,8855491099955487432747),(1258,12282150951),(1259,1135043458022735992),(1260,481918149437284390),(1261,9298028310144358908060),(1262,9298212957725321977899),(1263,1071985919098314891),(1264,1071985919098216587),(1265,819754099772031079),(1266,12885893184),(1267,1071960626908471438),(1268,8929061901823508865193),(1269,3416427),(1270,13577312604388260847663),(1271,238048294428714),(1272,122060489121946),(1273,1876089),(1274,8670974137219241312424),(1275,102266796671115),(1276,14020088508102268911676),(1277,1094495120404332698),(1278,869289846644080784),(1279,999917328870596743),(1280,66800641758581733673107611),(1281,1103501219409182857),(1282,8892357580805304238225),(1283,599230082367074480999647002774),(1284,75263601827462591661482076),(1285,16711876713),(1286,139104060383445),(1287,132506520903824),(1288,194067829317658),(1289,8966117539351138853014),(1290,1026926830463385768),(1291,133605831188693),(1292,8966135555399117086874),(1293,1121530462063894697),(1294,999917328870744214),(1295,995408227322675336),(1296,139104932790485),(1297,436899747295608854),(1298,122609975738458),(1299,999919527894032538),(1300,103914319077514),(1301,157236001456153),(1302,2842911),(1303,824217559707901999),(1304,4027015194),(1305,68723839295514),(1306,1292566082363932698),(1307,3210003717241516040217),(1308,139104597278893),(1309,8634076146574324023500),(1310,1581117),(1311,9039931532844889342146),(1312,13356005721448725102666),(1313,1121515067826962569),(1314,76171514204273409133043880),(1315,1135044011537342633),(1317,1950117466550525999),(1318,14020646961053199835196),(1319,72846562326914918312853677),(1320,16107069552),(1321,53332220182554),(1322,53332219740177),(1323,157234122432534),(1324,12765709902292852490266),(1325,190771777732696),(1327,16242311280),(1329,193521630584924),(1330,194069171617862),(1331,436897547735875654),(1332,436897547735482390),(1333,136905506873557),(1334,1657386792527921249),(1335,3579082731499056414794),(1336,1589829496360886319),(1338,7784962898852928225354),(1339,103915527168138),(1340,228704928890968),(1342,1085498366912757965),(1343,106115422724249),(1346,8966176072400452804742),(1347,8191327264458147430594),(1348,23689642006),(1349,12953264273),(1350,999917878962176135),(1351,481935743770910742),(1353,4169432588352093814832),(1355,16175161566),(1356,1418702609883824188),(1357,118209782268039),(1358,190771777732688),(1359,136905506881747),(1360,8006837240843809284170),(1361,1139547611231781084),(1362,614085362801592058547415859383),(1363,9298276039463033012434),(1366,16644571200),(1367,4169450593402942357552),(1368,53332488618058),(1369,53332488568849),(1370,132506990764240),(1372,5369315354),(1373,4966629402),(1374,1292583126337929242),(1375,5132066196407620016681475903127746),(1377,123617277192009961460531234),(1378,4612194984015260246045),(1382,1085498367852282029),(1383,62127373238289),(1384,564567761377705758646892470426),(1385,9298239962829606625341),(1386,136905506963669),(1388,53332220239952),(1390,2343063),(1391,896266909489184842),(1393,1139544860908806301),(1394,999917878962077719),(1395,8781523973632133652626),(1397,19193618461),(1398,1878069771875745852),(1399,106115422855328),(1400,106113342308496),(1401,1139547611030003880),(1403,4169432579004432842800),(1405,76473265980763713637466300),(1408,1558361476728324187),(1409,9335079443521531822237),(1410,131957100626094),(1411,1878069771875745884),(1412,14020088509751939129436),(1413,73148203422957272563351750),(1414,2271899778577775211286597128749090),(1415,1558361475721682970),(1416,1085498367919333575),(1417,132507124990153),(1418,1139544311555875029),(1419,8191327264457341984921),(1420,183624683593798),(1422,1080969470195408960),(1423,122407429021691294629068866),(1424,12953297041),(1425,995415378108162204),(1426,209463475404888),(1427,4612208489316651565116),(1428,14362787926),(1429,8966104026352293486731),(1430,8670969634721742938251),(1433,29059375130),(1434,76473450479736795956920521),(1435,1139543212648243401),(1436,1058449279075721355),(1437,94908868185029445893455931),(1438,9298240007917838819515),(1441,1292601818639646749),(1442,481935193276629014),(1443,8412710713539151020189),(1444,616566986126428274669580034193),(1445,8191327264457543041159),(1446,4612172460518827057181),(1447,1139544862318362829),(1448,16712106073),(1449,1414189110893436975),(1450,9187505488733838868674),(1451,9187505488733100589209),(1452,136905372664009),(1454,9335124487215729164461),(1455,76473302905787504613982402),(1456,1441220604597854264),(1457,1441220604597854256),(1458,1139539913106481325),(1460,1139539913106366621),(1461,136905372663977),(1463,76171514204273411079438536),(1464,173185362681898),(1465,123616834470152191827386402),(1468,1012731670370424791560442249250),(1469,2343067),(1471,136905506881717),(1472,3579082731498653745226),(1474,1026942225639629000),(1475,1121529913046376658),(1476,1121529913046393045),(1477,76473450479740094625972418),(1478,103916332564626),(1479,79172421288017),(1481,1089990971155439762),(1482,4169432588351825379376),(1483,4169432588351825117201),(1484,139104932790453),(1485,1139547609687883957),(1486,563008783400542234),(1487,1135041812513890484),(1489,1657386792259428400),(1490,12765561280206010277917),(1491,235852828254300),(1493,57128644878783260614418486),(1494,37782510941183410327486512),(1495,846779546028163211),(1498,14020088505352482938909),(1499,1558304301117038618),(1502,14020088496554242351149),(1503,4464548965583463874585),(1505,15089733922307694616582),(1506,1441220604597829685),(1507,14020966716625669070901),(1508,117269494144196338226946082),(1509,851739018086837868878413094919),(1510,14942272563556993163270),(1511,1441187618846318617),(1512,122105197422654854925770786),(1513,819754099772031030),(1515,986391685037899933),(1516,133605831155925),(1517,15906709713),(1518,1058449279075868826),(1519,309514329630138468605683425297),(1520,981904030141407378),(1521,139104597278901),(1522,1139544861982597307),(1524,1630361895557619754),(1526,53332220182602),(1529,8117414157133615882380),(1530,8597119575042276073612),(1531,9335174031210683580598),(1532,8965959893017980616758),(1534,58830046847005),(1535,226505905635416),(1536,544755278406032920444406988938),(1537,19193880605),(1538,175934544551984),(1539,626466576841461225469494444186),(1540,991328),(1541,139104396075240),(1542,114912589840528),(1543,1135012671898615964),(1544,106662762463366),(1545,8966135548799832473746),(1546,14564253830),(1547,999917328870326406),(1548,8191340775253002576006),(1549,1094498968963571893),(1550,16616688737389691836617105506075492358),(1551,73450582456316567458594962),(1552,132502896590990),(1553,1135039063399309484),(1554,183626025934922),(1555,73146875099734884410867846),(1557,1876088),(1558,2629787),(1559,1049460773398061206),(1561,72846451619420630209118346),(1562,134706416558269),(1563,999917328870326415),(1564,8670987649669068832938),(1565,623994324130717185555184304282),(1566,73146875099734884410867855),(1567,16107618416),(1569,4908892835657731691631724427624587),(1571,166037463359530),(1572,14362140768),(1573,1071985919098724522),(1575,14362869824),(1577,16107880560),(1578,12886392896),(1579,1089970077414260850),(1580,62128917250122),(1581,1491040),(1582,183625354764368),(1583,4169256925424154697753),(1584,1753270),(1585,193521630584920),(1586,1080966175620202523),(1587,1585335794821431325),(1588,70729134154481418030399626),(1589,292764765796040729),(1590,837768498281513018),(1591,8781523980780100247722),(1592,8781523980780100247725),(1593,864790096045736000),(1594,8892204438074390962322),(1595,132502896591014),(1596,9298244511517399384236),(1597,14295900304),(1598,9150287705671201398812),(1601,1076478522535624838),(1602,1504261105521393734),(1603,183625623232592),(1604,8966117537147685855366),(1606,8670987648018593210506),(1607,1135026963334570077),(1608,16175194339),(1609,1139547611231781052),(1610,8966104026349072146571),(1611,9335151511563211866284),(1612,76473745663674069454127261),(1613,914332989407846546),(1614,58830382391325),(1615,136905574187175),(1616,76171514204273411884482727),(1617,2007267),(1619,1139531114798727325),(1620,16980123835),(1621,16175194158),(1622,1004422028345139366),(1623,7674624745370176069774),(1624,8191345281055680061597),(1625,1139544860908757149),(1627,13355929156955920621615),(1630,981896331680506002),(1631,133055068455092),(1632,16443400378),(1633,8597124086889448800398),(1634,8191029988944757440598),(1636,16980123821),(1637,130853629116555),(1638,1089973376687440038),(1639,15772401839),(1641,8191327264457475932294),(1642,7969961829224554872966),(1644,9298280541963954241705),(1645,1121518367436062921),(1648,9298158927726081425501),(1649,1080963972637270070),(1650,918845935957803149),(1653,999917328870269063),(1654,128105386942614),(1655,1080994218401956011),(1656,183625354706983),(1657,102265051635847),(1658,12482961466),(1659,4612208486566060294173),(1661,18112759891526742782501747786997104674),(1662,14351864159359312551942),(1663,16980123829),(1666,8781717660852777509030),(1667,601696894284332870733365559360),(1668,119860794843274),(1669,8781708650907428405452),(1671,130857656164570),(1672,999917324843663443),(1673,8929061900173838712999),(1674,16175186149),(1675,12282093703),(1676,4612194984015663169596),(1677,1121530463741468822),(1678,8781523973631126945931),(1679,9298280542513844224167),(1680,911224823001686353112420122721),(1681,71939794188743396533059756),(1682,7158160955549590634634),(1683,136904768463029),(1684,16712007861),(1685,76171182144862937689718954),(1686,1116991675178483832),(1687,16242098272),(1688,1049431082355728518),(1692,15973703895),(1693,124806650757288),(1694,1026923531660001448),(1695,1135041812513841332),(1698,623997044472097268399016181960),(1699,1099011914909573335),(1700,8966117539351138852999),(1701,4612194984015662907421),(1702,123615100178949695544115210),(1703,8191345281055143190685),(1704,8670969634171383144587),(1705,68915671624569631903293594),(1706,1090000867967975594),(1707,8412557571358731853959),(1708,18777373889419200718953653516160606242),(1710,235852828254296),(1711,16711819465),(1712,1135041810500378807),(1713,1058470170803429546),(1714,22416072774),(1716,1135044011537268916),(1717,9298280542513910939817),(1718,76171366630310925731004551),(1719,1094495120404078731),(1721,846779546028318867),(1725,14630674522),(1727,119857236893723),(1728,157244793782331),(1729,12483190842),(1730,15704416362),(1731,98967590600824),(1732,136901278662824),(1733,1982551),(1736,139104933011688),(1737,16242262122),(1738,1982519),(1743,1134963187700703261),(1744,544755279439118145865691332752),(1745,16644980832),(1747,12323478983612450865206),(1748,409860004905345066),(1749,98967590600800),(1750,1080983767806246939),(1751,98967590600806),(1753,6862873374452842102831),(1755,481935191867523119),(1756,8966144560948835467414),(1757,1094502817254269129),(1758,1094495120404390089),(1759,8966167083895043580058),(1760,62128917282838),(1761,119859855179931),(1763,1441214007528095791),(1764,1441187618913443865),(1765,83022188437600),(1766,1135039063398908045),(1767,968380582781444234),(1769,10589552563342484930620),(1770,16711983320),(1771,1504330924509814864),(1772,138555110088899),(1773,8744693534779314937998),(1774,960679253586773158480243392546),(1775,176475643273242),(1776,1441218405574606873),(1777,409863304245633072),(1778,123315045737123898500644930),(1779,8781654588467560439974),(1784,1071985915675656331),(1785,1585335794821455952),(1788,2031712),(1790,8892402629446632841386),(1792,16175055023),(1793,12953297049),(1794,226506979418204),(1797,12987070839973862924305),(1800,8389091357),(1801,4612122917624391098390),(1802,1581237),(1803,1360144818738954287),(1805,132507124703369),(1807,139104933011545),(1809,35738154827802),(1810,508942496047513617),(1811,8781469930436605313167),(1815,172627352576029),(1816,1139547611231649980),(1817,9335174027911947329752),(1818,193528878473313),(1819,2891802),(1820,53332488618010),(1822,72846562308902719162286274),(1825,14020088509750865256508),(1827,9298276025712023183453),(1828,76473561128674390548431036),(1830,139104396075216),(1831,157783140196394),(1834,172629432959035),(1835,1558304301117038651),(1836,1067415241073893464),(1838,53332220182550),(1839,2028466285401511664810180064010246),(1840,9039895508445782556826),(1842,1071979319143030919),(1843,68915671624569631903293579),(1848,130304678666394),(1850,75264229273503114548084790),(1855,8781708637711677890730),(1857,623997044324505294811948220585),(1858,1026937276696379469),(1859,1121529913650340022),(1861,75264044959202359117365417),(1862,1121530458439622807),(1865,8781708637711678005421),(1866,292766964282212369),(1867,16711876789),(1868,436899197539819542),(1869,1135041811104358583),(1870,1080992017096827030),(1871,8781708649256751546509),(1872,1121530462466654360),(1875,7896030713549163741318),(1876,19193847833),(1879,76473745663672971553325268),(1882,626470506071704371203474423965),(1887,16617195810013112862227187352484405254),(1892,292766964282376209),(1893,1139543211641364653),(1894,1085498366040285353),(1895,139103590629532),(1896,942176),(1897,1982560),(1898,4169450602750603173935),(1899,58829979566106),(1900,16442949781),(1901,508963939007823920),(1903,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1943618ce10979 0x30440bd89831126 0xda408d80cf01d2 0x33046518ed9064e) (w 0x1cb44d681a509fa 0x17647018b7f0bae 0xcc54b8113086a 0x276a074c71505fe)) (q (w 0x2dfc70180e90332 0x1c5454b8113086a 0x3332074c2ff0066 0xc42089c9ad1942) (w 0x44c38b858d1d1a 0xcc38a8a9701d2 0xc343a240e985fe 0x384439a869b0306))) (q (q (w 0xc3639c875112ba 0x3a602680e91516 0x13a41e482490ac9 0x1d3c2d7874689d3) (w 0x1c3238ac04d0a57 0x13fc394473581da 0x69c2d485af10e2 0x265c46b80ed0512)) (q (w 0x1c5227fc0e90e2a 0x13a22d4c0e91c06 0x464391882d0dea 0x69c0de82851a92) (w 0x275c21d89770512 0xbfc0198225013a 0x3a438a875d086a 0x27627f85a9132e)))) (q (q (q (w 0x46621888eb0511 0xa241ee81d11335 0x6b20e8c0ed085a 0x1c5204ec0e9013a) (w 0x2a2c04e40e981d2 0x344c666409d81d2 0x1d1c2dd869081d3 0x1ce43a486110e82)) (q (w 0xcc026809d02ba 0x16ec339428585fe 0x5743088741050a 0x1d2439c82ff0066) (w 0xc340268747013a 0x1343a387e9009a 0x14e0298d86813b 0x1daa0aece030139))) (q (q (w 0xa163ec88771c22 0x1cd4186ccc10bad 0x16ec33644e988aa 0x27417f803309d2) (w 0x2760ae828504aa 0xa1404e85af13ad 0x2760ae875d02ba 0x8943ae8e1501d1)) (q (w 0x14aa04ec15d013a 0x57604e804d0972 0x244a142c8db0139 0x13404e8965086a) (w 0x134295815d050a 0x13a62da874682bb 0x576026815d0e9a 0x259430a806d0621))))) (q (q (q (q (w 0x228c076896e80db 0xcc54b806d11ae 0x10d40e844ff85fe 0x49452a8d2d0b53) (w 0x1dcc46b873104aa 0x12e45458cc90fc2 0x20c5b882aa8c23 0x1dcc092822509fe)) (q (w 0xcc308806d0fc2 0x10d4446406d85fe 0x317425f833b106a 0x224c35186c3076a) (w 0x228c1df81790c8a 0x1b227fc88310ea 0x1b604e815d050a 0x3b452a85a9073d))) (q (q (w 0x235442d89ab0e52 0x5741428a8b0b5e 0x1b404e82ff0066 0x246c1f0883e873f) (w 0x21c407683bf0e1a 0xbfc01988d50ed6 0xe7c0ae82850b5e 0x9245cb406d80da)) (q (w 0x295c44f8762850b 0xb2c22a843e873f 0x57404e8225035a 0x96c3f4406d80da) (w 0x136036804d0e8e 0xb2a04ec25b00d9 0x3284144815d81da 0x26b42618a450336)))) (q (q (q (w 0x13404e81ad00da 0x2760ec8d52809b 0x6b221fc8eb0861 0x32a403644c384b6) (w 0x16ec417404d809a 0x27e4421406d90de 0x1dac2dd87608b53 0x19b62948b4c8c23)) (q (w 0x21da339c5af10dd 0x1c5644586918b5e 0x21c239ac72d0979 0x1d7644187498b5e) (w 0x152c2a483a51bb5 0x1d8c4d3876c874b 0x1fa61f08cea8a93 0x28405383630091))) (q (q (w 0x20c6361809286c7 0x3732451c1d51a61 0x12c46a448cb8442 0x1c6611287189227) (w 0xfe2269c4d31b7d 0x8541f343f98276 0x25ae2fe8e64842b 0x291a4b7c5fd1bcd)) (q (w 0x34544d149838972 0x1b6626586d8932f 0x2c32374c4cd0dd1 0x1334298499b899a) (w 0x125e40184968a63 0x1d524d1c9f115a1 0x6845a447558342 0x26f650082b4934f)))))) (q (q (q (q (q (w 0x347a4edc9ad1941 0x12e47414a01935a 0x1e8e68a87a2948b 0x38f22d0c19b0b41) (w 0x6745224a479a2a 0x292610d81a4948b 0x1c3252ec2250ab1 0x14a44274a61997e)) (q (w 0x11dc12e8c9a94e7 0x35c52b4a7b88f2 0x2a0e19085849503 0x315a548c53b0ab1) (w 0x2f5a169c2d505a6 0xcfc41f42d585ae 0x231e1e188c6867f 0x25b60d9855712d9))) (q (q (w 0x31ba54ac2590021 0x2aa62ab81f7167a 0x1daa023ce1b008d 0x20b43ec87471502) (w 0x2ade24384ba9557 0xac560c04d1bf1 0xc741958aa4958f 0x2b2e0938b449593)) (q (w 0x2b92568c087046d 0x13ac49d4ad78676 0x161c6a344ed89da 0x2134243883e9277) (w 0x27e42f085871a8e 0x61444c4adb8a52 0x21345a68c671166 0x2132570c7d90ed6)))) (q (q (q (w 0x60c44c872911a2 0x1c3c4878ae10302 0xc4418582b715b6 0x16bc43b886f0a52) (w 0x6b4261831b11ae 0x31f43b24adb8e92 0x178449d848a95c3 0x122e3b982c5176a)) (q (w 0x1dcc49dc2c51c5d 0x1c4430b87e11116 0x220c43e85290916 0x122e46b888b0fc2) (w 0x121c2c38d47108d 0x2b9629489f90bc2 0xe04574c3e108f1 0x2b94387890f11a2))) (q (q (w 0xc2c15b816502b6 0x60442a87310e9e 0x220c44588d70306 0x2b6c43e848b0622) (w 0xe06261831b035a 0x333c015804d1811 0x66c4f4448b8702 0xac026885491a3)) (q (w 0xe062458381199e 0x2a9a245c249118d 0x231e1f08a7b142e 0x5e3208929002d) (w 0xe044f4ce01158d 0xe7a53dcca90703 0xf5411c439f8c8e 0xbb44d582a687ab))))) (q (q (q (q (w 0x1b3c30b830b056e 0x1d9c1c083bf097e 0x36e44234adb94f6 0x5ec46c8121019e) (w 0x12fc36788bd02f2 0x2b6c2d78869077e 0x29ec3b388d7035a 0x69256dc75d1bf2)) (q (w 0x6040e88ae59992 0x74621a885b1132 0x36ec1ae81d70349 0x10b414383491992) (w 0xf84489888d133e 0x24945db4af584aa 0x2496094848914c6 0x60c3988133159d))) (q (q (w 0x211c1b989250ee6 0x1d9c2d7887d10aa 0x6b412a81d115ea 0x2b1c46b8ccf14f6) (w 0x74656d84350702 0x16d428d82551101 0x3b466482890366 0xc4228dc871113a)) (q (w 0x235c56d851b03a2 0x7464f48381158e 0x2b2200bc01711b1 0x207a1c0c3270642) (w 0x2b9c64a451b8b5e 0x37c244ecd6f0476 0x4f42054925810e 0x622205c01100e6)))) (q (q (q (w 0x27a605480a500de 0x29ee05481610149 0x1a1a563c5af1131 0x1d1c15f8de11aba) (w 0x16bc43b87f310e2 0x2b1c26181d10ece 0x121c5928e429593 0x20fc1f08c1695b7)) (q (w 0x16bc2e280ed090e 0x1a4408382bf11aa 0x2b2426181ad13ca 0xb8469e4ac983a2) (w 0x7bc69e4af5856a 0x30c22b4af595ea 0x115e29385f88187 0xfda2fcc6891191))) (q (q (w 0x12fc25d860d078e 0x17e21fbc44901a2 0x12fc5ca86cf0b92 0xac1df85f9848e) (w 0x159430988c895f3 0x2bf612385c70b96 0x279457c8aff877e 0x316257cc02b03a2)) (q (w 0x10b41f34b0d86da 0x1d2258dc4350876 0xadc0614af995f2 0x1bc18281030976) (w 0xa6c31786810d86 0x1d1c3218893029e 0x33c076883d02ee 0x1a5c5e78b788187))))))) (q (q (q (q (q (q (w 0x29a444983c70d02 0x16442e7483d82ee 0x1a2438084ef179e 0x1b3c36386f912be) (w 0x34406983f70c02 0xfde099829b107a 0x11ba277c03f0349 0x6cc3948daf02fe)) (q (w 0xc242e48289172e 0x164614182550b5e 0x5fc23784ef0141 0x216c127872900de) (w 0x1a04043859108df 0x95446c8893029e 0x120c3b583f70e8e 0xb1c24084850912))) (q (q (w 0x176c41f81330186 0x16b414188d50096 0x16bc42c880f0f06 0x1d1c4c88bbe8187) (w 0x11e407684810942 0x53e42d83e11b72 0x11941fbc9231c09 0x21c39444ef8266)) (q (w 0x1dac57b824f08de 0x13bc24084b50912 0x3b412a8b1b07ae 0x30c2e385cb1132) (w 0x1d9c2d7814f107e 0x7444f288d50506 0x7e437e40c38986 0x2be40618ac888df)))) (q (q (q (w 0xc242e485648187 0x17260908a528b23 0x5fc1a488e9014d 0x2bdc0a4824f0e52) (w 0xa0c2e385cb07c2 0xf9c076842d0862 0x172421a843b1132 0x130c4f285af077e)) (q (w 0x30c02e805703a2 0x1bac12e82828187 0x1faa061c0c30b5e 0x305c46b443b8cc6) (w 0x11e205fc0bf016e 0x25143f545c78942 0x30c3a445c98fea 0x136c26e89188187))) (q (q (w 0x26c435181c28b9f 0x91c1df88d90c8a 0x211c43a87a70fc2 0x7443fd84c30387) (w 0x245a331c0c31106 0xdb41bf8083077e 0x235c0d6866313f6 0x130c44187a7048e)) (q (w 0x198e06181d10ff6 0x1b1e382825d0359 0xc12331c0c30cc6 0xae427640dd81ba) (w 0x26c418385650576 0x248c5878c1689db 0x298c48e86c3019e 0x7e443e46f9877e))))) (q (q (q (q (w 0x11a41b6837300d2 0x248c60b806f07ae 0x295436180cf0e62 0x1912234c4bf14d2) (w 0x13b6449868109da 0x1bf62238bcf1ab1 0x5fc21888ed014d 0x1bc37e874f01da)) (q (w 0x1a04276824f0e62 0x219c40e878b1126 0x1bf621a83bf10ea 0x7443fd846911b2) (w 0x1dcc2418485077e 0x198c09986f90912 0x220c26187e111ae 0x13b2234c0c3108e))) (q (q (w 0x21c46c8731049e 0x1be4242848308d2 0x1e2c42383bf0266 0x21d44418867103a) (w 0x130c3f081d10ff6 0x11a6061866311ae 0x16ac09284a10ee5 0x306c6a38a19123a)) (q (w 0xdfc240831b077e 0x36e44fd8479019e 0x235c0d6846907c2 0x130c3f0888310d2) (w 0x11a606186c70186 0x235a331c5571249 0x1dcc42384890df2 0x30c441813b0286)))) (q (q (q (w 0x211a363c4690242 0x11a409088d70df2 0x70a37cc0c31106 0x220c0e887fb0d8e) (w 0x1a8464241c38186 0x228437e8a688d43 0x305a37ec3bf0fc2 0x17d437e80cf0cfe)) (q (w 0x8dc0d98d2d05e2 0x17409082550386 0x1fec36388d700c6 0x120c240888303a2) (w 0x11a42448773090a 0x1be4243888b035a 0x6b20e1c0c3108e 0x30c0e1813d09fe))) (q (q (w 0x1c120e1c4690242 0x30c23481c3017e 0x30e2068170817f 0xfac19783fb19a5) (w 0xfee0678d108387 0x305a234c0871841 0xafc2e241c38386 0x19fe00b886e89ff)) (q (w 0x1b1e01587670b5e 0x2a5c05f8e010986 0x30460b46f9817e 0x1c061ce83828dfb) (w 0x15543a4c1b30471 0x1be637c88e48f4f 0x19662f682170cb1 0x309a41ecbaf1529)))))) (q (q (q (q (q (w 0x9dc5f148e98182 0x11e41f088d69233 0x21da48ec6f9035a 0x1d9c2d787f309fe) (w 0x2474240825b09ff 0x1fca48ec1ad03a2 0x96c46a85af029e 0x74437c81ad123a)) (q (w 0x13dc021836a829f 0xdae0c68da08087 0x130e26186c711c9 0x16bc27f8397107d) (w 0x2fc70084c2872f 0x3b45638a228987 0x120424e8359019e 0x19409e8477118e))) (q (q (w 0xf8412d899f0022 0x2f409088d70702 0x53c0d6831b0986 0x53c54b80be829f) (w 0xe062018a86829f 0x36e2261c36d1575 0x19dc15346c781de 0x7c429f8d548df3)) (q (w 0x24764a581a4918f 0x3062492c0cb02e1 0xdec23b49e581de 0xc8418e842a9447) (w 0x2b261ad8348958f 0x24f646482471279 0x1582511ca231475 0x9144bd4af9848e)))) (q (q (q (w 0x180e0ec8602961f 0x175a583c529160d 0xf7c51d4b1b9a8a 0x7847644b258666) (w 0x1b6e12786da965f 0x2cc638d865f0f81 0x1b6a1abc3570855 0x205c19c442b859e)) (q (w 0x3c60946db90c2 0x23a430c3230642 0x1a845db4b3d8a6a 0x21fc5db88488d43) (w 0x2d0604a87aa967f 0x11942d4c5a91081 0x2d164a88985167e 0x193a5a4cd050ae1))) (q (q (w 0x81c26786ab0396 0xfc41ec8b63178e 0x1ff21ecc3050bc6 0x1d6c3f587f5158a) (w 0x2a3c49743f18fee 0x133e06780f10e0e 0x28b4327c13308c9 0x16f443746ab913e)) (q (w 0x4cc3504a2d8f7e 0x22c449889f88d43 0x20e442784c1057e 0x1be2498c7ed10a2) (w 0x23dc35e49f98d76 0x213c26088b111ef 0xafc2d44ac59072 0x210c3858b5b8fd6))))) (q (q (q (q (w 0x1b0c4918e568e17 0x2bc1ec4b678976 0x227c32782bf0552 0x2d9c3c287f50266) (w 0x22f430b892312a2 0x1b3c36186c50d12 0x210a057c70b0976 0x59418543d99cae)) (q (w 0x16ce2d989468e17 0x17fa339c67310f9 0x35444b47859956 0x134468548979b92) (w 0xcb419784a696db 0x2dd6597872496e3 0x21da5bbc8af16a5 0xe8c53e4b798b7a))) (q (q (w 0xc6c50b84a714fb 0xf5c47b864e96fb 0x2df42fe8b83950e 0x226a5becb710902) (w 0x9b447c4b9183c2 0x178c1de83f50df6 0x1b3c38884bd0976 0xac0f089ef057e)) (q (w 0xe8c1d485710aaa 0xc6c50b84a70712 0x20e440188410b8a 0x15dc24082bf16fa) (w 0x4cc47b8bb696fb 0x2df43f587f5172b 0x2243bf4b7d8902 0x2e8620485d6972f)))) (q (q (q (w 0x38041c88ba9894e 0x4cc15f86b0975f 0x2ec61e08e388d63 0x2ebc01580331705) (w 0x16bc2de87fb0f5a 0x2dc42408bb10e3e 0x4cc5be87f30fda 0x29f45d4471f8d62)) (q (w 0xafc2e288471707 0x120438f88390fd6 0x237a2e2cb7d0aa6 0xea455a471f83a2) (w 0x1c2c1884b7d8746 0x17145d7c4ab1753 0x2ece2a98b828b8b 0x2ee600380b919a9))) (q (q (w 0x212409988f7167d 0x2dac43648f78902 0xf5c1dc8a871286 0x2614361864f097a) (w 0x2dfc46c86411126 0x140443b85af1116 0x2dc42ad848111ee 0x17162e2884910ae)) (q (w 0xa7c2d783971099 0x76c3628a62872f 0xe5c42a88830ff6 0x9821cbc5c50902) (w 0x2ec439448f787ca 0x250e42683110306 0xc440c18bb10e61 0x4cc4a185af10aa)))))))) (q (q (q (q (q (q (q (w 0x22fc24083970956 0x250e5088a62872f 0xfbc1dd83bd0d51 0xf6409989f887df) (w 0x2eee09989428d53 0xf5c3274bc190f2 0x14a43c78bb68c9f 0x2f0450486a88f1f)) (q (w 0x120432746a99262 0x76409982a88c9f 0x193c54385fd0a42 0xea41ce86171246) (w 0x178c25387110e12 0x1aa45b885870812 0x175c24085c5072e 0xe2437d464f872e))) (q (q (w 0x1e3c1fa84a7067a 0x1fd40578a170d42 0x1f942bb84810636 0x1fb43fb83bf0fe6) (w 0xf5c27743f58266 0x15fc28e46a18902 0xe743508a870bfa 0x2dc420484a70752)) (q (w 0x175c3f685c50fee 0x193c15f82c107ea 0xe5c2e085c5081e 0xfd64948e548583) (w 0x3546e044098c82 0x2ec45db872a8c9f 0x12f436189230266 0xc440c18ac50e5a)))) (q (q (q (w 0xb065d782c08d43 0xefc2eb858705f1 0x12043f582bf1072 0x17141608843072e) (w 0xbe62ab802a8583 0x22c2160cbaf0581 0x1aa61b98397953a 0x12f23f2c24f10b9)) (q (w 0x2a761df8a098c52 0x2214424848110ae 0xaa160c2c10b8a 0x2b1612385c5999e) (w 0x24c2434c9f310d1 0x76c53c40af815e 0x2142498c7fb10aa 0x7f429049f394e6))) (q (q (w 0x302414f84fe94e7 0x292c01544ff9262 0x24c625d8e010d9e 0xf5c231892716a5) (w 0x1c242f185870b0a 0x213c15f837316ee 0x10d416387850fda 0xafc49849278902)) (q (w 0x249c3f588391082 0x1204207831b015e 0x249e16084350aee 0xbe2498c553148d) (w 0x7644cd8521048e 0x72c10782a50322 0x25445b08bc70bca 0x1b3c36286890c2e))))) (q (q (q (q (w 0xafc28084bb08a6 0x24c45628850841f 0xafc0998ddf16c6 0x129c1d188390fda) (w 0xe2410742a58806 0x120421a839d0752 0x83c46c87ea841f 0xa9425d86cf117a)) (q (w 0x129c21a8481124e 0x36ba107c2c10806 0x2ebc10742a593c6 0xbe61df8842841f) (w 0x22fa2e2c04d0b89 0x120422e8e0309fe 0x100c5b884ab086a 0x17442c2445d8582))) (q (q (w 0x2ba27fc56d0636 0xf6443c40af8aee 0x249e1b98a4087b3 0x254418782b70b51) (w 0x20e425d86c50e16 0x2bc25586a10902 0x100c25383a909fe 0x17f420f899f1122)) (q (w 0x11742078481086a 0x346a057c2c1041e 0x236441c44ff9946 0x7fc31484b68b53) (w 0x13fc62d8c3f077e 0x1174057851d1262 0x129c4488b850752 0x107c212899f16e2)))) (q (q (q (w 0x10d4240820f0bfa 0x22c2057c2c10806 0x22f4108420f94b6 0x120414f84bb0d9e) (w 0x2bc1608857086a 0xaf42d78772815f 0xa7c37c82c19322 0x13fe23286bb08bb)) (q (w 0x304a2fccafd0bf1 0x19ca314c42d0172 0x1a8645f8481172a 0x31606280e7022d) (w 0xf5c21880cf0d55 0xb0614f82c0822f 0x1aae29a85531625 0x2ab235dc32d1645))) (q (q (w 0xf5c45f813309fe 0x13fe24086bb150e 0x154c59a8b11022d 0x3c45a541178a6a) (w 0x53c08b88468e17 0x21a4581870b017e 0x2bc24084ff11be 0x284208bcdf90d42)) (q (w 0xee457d84bd056e 0x1aec2408535156a 0x298c487845c89ff 0x24c62d7887108bb) (w 0x13fc498845d1105 0x12047678aad1afe 0x2a743ae445d815e 0x128c19c84810d56)))))) (q (q (q (q (q (w 0x117425285fd16da 0x2bc3508df9022e 0x2e3c57b4117917e 0x45a22ec7ed10a2) (w 0x233208bc0af12ca 0x1c7c08b44a381aa 0x12a418d8a1689ff 0x20e2350c5fd14fa)) (q (w 0xe7c33b8e55009a 0xa244b780cf0056 0xadc46e8c0b03a6 0x14d455a808f15f6) (w 0x3b3c2fe86a116fa 0x2b921cfc6bb015e 0x1a86076825506aa 0x3602016c02d0479))) (q (q (w 0x37e43b486cf117a 0xe7c76784810d42 0x13fc057811711be 0xac0198df8873f) (w 0x45c46f82ff073e 0x2bc08b88db09fe 0xb1a08bc0af12ca 0x45c6fc84350902)) (q (w 0x154c5b68b8a858f 0xb1e16388be873f 0x1d9409489f9176d 0x2c042c24129909e) (w 0x395227fc31b145a 0x118a30bc6cf0c2e 0x16141eb8ba50166 0x12ec36189230636)))) (q (q (q (w 0x273c15b8129086a 0x45c16385930806 0x1822059c481015e 0xa7c4624129883e) (w 0x10d425d86cf117a 0x182608b88390902 0x26b458140b38166 0xb1c22880af0166)) (q (w 0x91c22940b3822e 0x185e30b84ba8d43 0x10d430b84090b51 0x100c4e78609056e) (w 0xb1c24080af0b26 0x1a843f84609822e 0x155c15b82ed0056 0x212c5b689610db6))) (q (q (w 0x18242528b03073e 0x100c16384510166 0x12040578117086a 0xca419584a6815f) (w 0x10bc21a820e8167 0x3418e8321099e 0x204c1b98809001e 0x2a942fe851d100a)) (q (w 0x161405985e90b26 0xc74195831f10c2 0x2bc19183270642 0x237a057c481053e) (w 0x2bc3b3411784b6 0xc9e4518574858f 0x1f8c3ac8b430a2d 0x36b45ce439f8fa2))))) (q (q (q (q (w 0x1e5c25144cf90f2 0x69228bc74b0f82 0x2f22304c25703d2 0x182415a4617978e) (w 0x4ec09b80108c13 0xecc1f784ba826f 0x261435186c308c6 0xfbe32086451126)) (q (w 0x10b421883d715bd 0x2bc08b87668d43 0x1a84550870c8db7 0x2543d58a7d0bfa) (w 0x4b41f7817b019e 0xdcc25387d30c0a 0x120420787db0faa 0xc6c50b80af0aee))) (q (q (w 0x10d432486a0812b 0xfbe2318a6f0d7a 0x2a1c2c285d10ae9 0x28b41b983ef07ae) (w 0x12041138c5b0636 0x129c1d483a316e2 0x96c18d8a170db6 0x96c3da4095812a)) (q (w 0xfbe3e8883f0b7a 0x21e204ac0af012a 0x2e9c3704649877e 0x1fb44ab845c8d7b) (w 0xed41b9864888bb 0x27cc42b4649876e 0xfe61fc81a48dc3 0x21444ab8c5f0e85)))) (q (q (q (w 0x8aa38fc7ed0f6e 0x137c493474b848e 0x1b0c4be89bb0f26 0x1f6c1b9848114c6) (w 0x1f643e987e30fba 0x1e5e0fa80108f27 0xad23f8ca9f150d 0x177c09087090c06)) (q (w 0x180e29483730f1e 0x248c62d86c318c5 0x305a27fc43509fe 0xc1c3f6484b81e6) (w 0x4c0f2820714c6 0x2c4027825f1096 0x186428583d70632 0xadc34489bb121e))) (q (q (w 0x180c38887090e1e 0x13fc2c3878f0bbe 0x8941b98c3f0a52 0x2c622a8a2d0f3e) (w 0xdcc23183f7187d 0x2a1c1eb8c5b145a 0x2bc3c98b710162 0x2c624080950db6)) (q (w 0x142c0ec89550471 0x177c16f87091376 0xdcc61f85290c06 0x7962eb8587145a) (w 0x2b6c3f689571391 0x30fc2c38603056e 0x10d420f8a2d0b0a 0x2c42fe879f03ca))))))) (q (q (q (q (q (q (w 0x1b6c05787930636 0x2c624084ab012a 0x1fb20f2cb070d89 0x1a244878a631b8e) (w 0x177c15b87110e1e 0x175a1fbc5290c06 0x161c2c284ff883e 0x1e7c5168c3f07ee)) (q (w 0x1204058802b160a 0xc6c05786db0f26 0x2543c9825b012a 0xb5c18540b1815e) (w 0x12ac05787930162 0x25605783ef012a 0x2c61d4839d12e1 0x1eda1c0c3fd0701))) (q (q (w 0x129a1f7c7c114c6 0x2d0219ac335066e 0x298c62d43f7815e 0x2f1c14b8ddc87fb) (w 0x254430089111daa 0x1ddc3dc87ad0d12 0x34c068831706ea 0x316432786cf0d8a)) (q (w 0x30fc16684bb1b82 0x10d422a871f0f3e 0xdd601584810fe2 0x180e543857d0bad) (w 0x2c436d8a9706e9 0x2dc41c084a707ee 0x4844794375812a 0x138c0aa82b48c33)))) (q (q (q (w 0x25f40bc83b50242 0x1b0c3de8949117a 0xb3425b864f0d9e 0xb5c61f8c5b077e) (w 0xac3f8843502ab 0x333c1fb8a7f152e 0x1b6c255848106ea 0x2e821bac09516e2)) (q (w 0x89a253c4a716aa 0x2e0c5aa88910752 0x1b6c1ba85fd066a 0x129e19a84a68f27) (w 0x316c1238a0b1db5 0x397a3f8cc55187e 0x14b447983170eee 0xa4c06981c1099a))) (q (q (w 0x3b544888c590c9e 0x91c16681a51b82 0x1c7c3cf8c3f04ae 0x76462a87f1086a) (w 0x3a4c29080150056 0x129c1d4839d0162 0x2bc2408b410f26 0x17f419a80950db6)) (q (w 0x2244523452d86ea 0x17f419a8bb30e3f 0x10d465185d68f27 0x2c428e802b02aa) (w 0x1e4c25383a9073a 0x17f429683f714fe 0x1b6c255848106ea 0x2df45aa40b1812a))))) (q (q (q (q (w 0xcd404a86db1766 0x8ac4b48a6282ab 0x1204301852303b2 0x1f74667802b048e) (w 0x3b6c4a48e16866b 0xcd421a84b70d9e 0x1204667802b048e 0x1f741df87c90fb2)) (q (w 0x9746928288866b 0x1d2c01581f90efa 0x76453186cf1292 0xcd42fe851d0a42) (w 0x1f7425383a9073a 0x12043e487d302aa 0x2545b886db015e 0x96c05840958162))) (q (q (w 0x2562558ba9012a 0x7fa058c2d71551 0x2bc3e8825b012a 0x2ff43fa4095812a) (w 0x93c45241558eb6 0xdd6601876a866b 0x258429a8afb1569 0x21444158726894f)) (q (w 0x12ae41c8765109e 0x36b432f81550fd5 0x364427381df1762 0x1cb425d86c91362) (w 0x2fd46c841df8956 0x10d422a818903be 0x12a42eb83a30756 0x1204700831b162a)))) (q (q (q (w 0x77e04a88df0b26 0x3642291c4031741 0xb8458281a509ea 0x26b429189cf05ba) (w 0x25446f859307ee 0x4a42eb41df83be 0x25446f81df0b26 0x114c76d87f68253)) (q (w 0x77e21a871908ba 0x11762a984f50ad9 0x36442738bf503bd 0x175c22a818908ba) (w 0xb841d183ab1a76 0x12a415b85ef05ba 0xac35d8381139e 0x164c1fb8481199e))) (q (q (w 0x25446f812917ee 0xe74156852083bf 0x164c4e784a90bde 0x100c2eb42dd8bfa) (w 0xfdc09481df05ba 0x4a604a88df0b26 0x25841d48b5512c9 0xfdc09482d917ca)) (q (w 0x4a604a88df0b26 0x4a417189611931 0x4a604a83f711be 0x77e094825b058d) (w 0x16141eb8e1f14dd 0xdcc2c984810636 0x77c3e987d10fb6 0x1062163c0af012a)))))) (q (q (q (q (q (w 0x2a5c3ee85d7048e 0x1aec1c089cf056e 0x1f242c984810fa6 0xb1c667802b015e) (w 0x31b216ec09503be 0x2c0c5aa8a1b16fe 0x1f5c2c984a50222 0x26dc12a82f28223)) (q (w 0x175c2018b85139e 0x44416e85fd0d76 0x4a405787d7058e 0x44604a81df0b26) (w 0x16c43be88ef0635 0xea4026802b1a36 0x12e42eb8b550fa6 0x164c12d87d70222))) (q (q (w 0x2bc04a812903be 0x3c12d85b2812b 0x164c40f8009001a 0xc843e680b30b0a) (w 0x25605780950646 0x20fa057c3551a79 0x2134059c76b193a 0x1dc464e88528223)) (q (w 0x96c08885b5108a 0x4462fe8c6f05be 0xce4094c3231505 0x250455185930a82) (w 0xb1e6d987aa83bf 0x1f6216ec5950bad 0x1d62179c76b058a 0xeae3e887db17fa)))) (q (q (q (w 0xfde06c827301d1 0x20ba0a5c14b13e1 0x211220cc3731bae 0x36c46445239a72) (w 0x36e12380a3048e 0xed2291c4890a45 0x93c44a452d95ae 0x110c22386968adb)) (q (w 0x17be3448dc88b67 0x69c45e8add0511 0x180e4e2866b0dee 0x25f4296c52d02f5) (w 0x91c3fc465f9126 0x214c6ca87c3009a 0x8dc0fa88d08cd7 0x1b6e07888c08d77))) (q (q (w 0x15c1858c3508f5 0x3b405289e900b6 0x30bc1ff83691616 0x175c3ce84fd06b6) (w 0x36543e1881b0bb2 0x1d2c0d986ba8e97 0x62235dcd950f86 0x158a3a5c0a500f2)) (q (w 0x1b0c37684bd072a 0x2b40714395878a 0x5ec11681790032 0xe5444988a90f27) (w 0x1abc359862b064a 0x206443180f90896 0x17044298d951b16 0x2860c480a08faf))))) (q (q (q (q (w 0x65c1098a0b0ac1 0x371c3478293052e 0x1a0437683951192 0x1fe43c4881910c6) (w 0x214c6ca87c3009a 0x7241e289b28fe3 0xc2436a895f0d0a 0x34c07e804f0c02)) (q (w 0x8b40bc822b01a2 0x1fc444988a902f6 0x218c2e087d70e9a 0x1fe421a87891032) (w 0x214c6ca87c3009a 0x72457f88868393 0x36543e1804d0ff2 0xe2c34c41c990a6))) (q (q (w 0xcec1db87930cbe 0x10c444988a912fa 0xc2407680150d02 0x221c22485cb0e9a) (w 0x20cc21a881910c6 0x1343fc82251b16 0xe2e4298d950f86 0x1acc1ff8e850649)) (q (w 0x112c2eb842d09e6 0x3e4076801511fe 0x28fa2e5c5c1086a 0x1a662ec85d709e6) (w 0x22242cf820518ad 0xa5c56185d70c1e 0x218c18483070526 0x2dac08c459f8f12)))) (q (q (q (w 0x724440838b086a 0x1f0c6c58833044a 0x1a643ce46d59b2a 0x1a042cf86970712) (w 0x206c432817b1126 0x1343fc881910c6 0x36543e18b6b10a6 0x1b5406785d90e9a)) (q (w 0x22041c585cb086a 0x362c41982250392 0x218c40c8d950f86 0x27236ac8651036) (w 0x8ac3b887df0242 0x22a460188d902f2 0x36543e188651126 0xeec24284bc813b))) (q (q (w 0x1b0c2cf86970f27 0x12c4422809d0d02 0x2dac2e5874d0daa 0x1fe40e488810716) (w 0x206c4328225009a 0x36543e1881910c6 0x362c419843510a6 0x1acc2cf844a813b)) (q (w 0x206443183250d2e 0x20f20e4c5c1086a 0x1dc43ce896b026e 0x22245b182cf0fbe) (w 0xe2434c83390b3a 0x17642eb84f30392 0x206c4328307056e 0x36543e18833086a))))))))) (q (q (q (q (q (q (q (q (w 0x1acc5e58600826f 0x1e4c098832512be 0x2b470084b1108a 0x224c487817b02f2) (w 0x218c09b86810d0e 0x20cc42987891032 0x170404e802b1b16 0xfa47088770826f)) (q (w 0xb4c13d87df18ae 0x12e42eb830b1112 0x6b421a81370ff2 0x72614b8ac2826f) (w 0x158a169c80b10a5 0xa5c4d8839519f6 0x225432288930526 0x2bda1c5c17b114a))) (q (q (w 0x218c1c580fd1416 0x214c21a87891032 0xb4c09b8881035a 0x6c1da42d3826e) (w 0x5ec0bc80ad01c6 0xf141ca889312fa 0x1abc359862b064a 0x206443182d30896)) (q (w 0x22046c588531b2a 0x4de09b81ad0b82 0x1fe2169ccc918ad 0xb4c5cf43258e2e) (w 0x114427e85d5064a 0xb4e3fc855b0596 0x332465488d118ad 0x36543e1804d0056)))) (q (q (q (w 0x25bc3ce432590a6 0x206c19289db1a7e 0x175c429804d0056 0x1c5c6ca87c30bb2) (w 0xb2c3fc85d70ab6 0xab45688186864b 0x42c16b80f11822 0x234418582cb0512)) (q (w 0xc9416981b30622 0x1fe4026802b1036 0x6b44298d950f86 0x85c70a8c5685a7) (w 0xb4c440830b1306 0x61a192c7f9035a 0x178c2c385d708aa 0x26c25e86c512a2))) (q (q (w 0x1dc42b885230772 0x385462b83e9043e 0xadc16583250476 0x260c18583111112) (w 0x22042aa81ad0972 0x1fe4026802b05a6 0x26e4298d950f86 0x269c197844d1771)) (q (w 0xb4e00580c10116 0x12c430e811110f5 0x4466ca87c31036 0xb4c57382651c02) (w 0x6cc62b81b9098e 0x1f0c16585550476 0x1dc2169c81b1b2a 0x29540c6812502d2))))) (q (q (q (q (w 0x1f7c2eb843508aa 0x9cc69e827704ea 0x2b9c23480550e5e 0xbfc42988650022) (w 0x6cc40d82cb0136 0x1f0c2aa823b0372 0x94c169819f1b2a 0x1566ca87c305a6)) (q (w 0x148c0928a110975 0x29f40b887711326 0x9d42eb843516aa 0x206c432827304ee) (w 0x18c429809b0fbe 0x94c00881f500b2 0x6e42aa881b0596 0x5a602a8d950f86))) (q (q (w 0x17ec3b88e111111 0x2ee444885d102e2 0x4406080bd016a 0x2c4c2b8856f0fbe) (w 0x7a410c821703d6 0x1540b48c571492 0xb2c43281b30372 0x155440d8d950f86)) (q (w 0x5a607786f280ab 0x8f466582891a2e 0x1f0c165855500aa 0x40425f40559b2a) (w 0xcd431286c3012e 0x25cc3228893049e 0x214c043817b0e5e 0x93c09b40978136)))) (q (q (q (w 0x137c28341018136 0x2dcc27641379632 0x1b0c25e81370b66 0x191444989eb0d46) (w 0x5ec1df84430c82 0x214c3c4881910c6 0x99c44088730136 0x1f7c43d8c570a9e)) (q (w 0x8ec0fa81f903d6 0x1bcc04b8ccb0366 0x1d3442980f101de 0x36543e182cb01da) (w 0x4de02a8881019e 0x33c02a854f1101 0xa1c11b42d390a6 0x357c35d432583ea))) (q (q (w 0x234408084fd0e5e 0x111c22185d9064a 0x4dc2fe82d3086a 0x3bc3a686f3012e) (w 0x214c06780ed01e2 0x22046ca87c30596 0x9dc64f409780aa 0xa2402a810184ca)) (q (w 0x2c6ca87c3012e 0x28040a18af4826f 0x7d411d85fd0386 0xb2c02a8865026e) (w 0x25c14481b90366 0x4de0058d950f86 0x354c240842b0ee1 0x222461d847b10f6)))))) (q (q (q (q (q (w 0x34f40888af50386 0x36543e1809b10ca 0x2c44082cb098e 0x18439789730202) (w 0x8d402f808700ba 0x6cc02a800b026e 0x1f0c04b82890372 0x3092080c8531b2a)) (q (w 0xdcc46c81119312 0x12c4164884510f6 0x131c429823114c2 0x1f7c12980551102) (w 0x6e4080801104b2 0x1f0c16580970512 0x1aa209bc81b1b2a 0x28042fb88450902))) (q (q (w 0x214c53083bf0962 0x1f0c16582891102 0x7b443d87df1b2a 0x4dc11d89e71492) (w 0x3041298c8318ae 0x2194080801104b2 0xa240dc81b300aa 0x1f0c40d82cb012e)) (q (w 0x3c40b440559b2a 0x4064b984be812f 0x183209bcc2f09f9 0x144306416981a2) (w 0x8c625e83b31bca 0x354a11ac4b113c9 0x33c45242d3827e 0x1540d643358136)))) (q (q (q (w 0xe2e727817a80ab 0x15bc3d1854116a9 0x10ae0cc84f516d6 0x3a5c43d853716a9) (w 0x21942938a490a12 0x15c2225c1d91036 0x1384215844b1aca 0x21cc16581ad09c6)) (q (w 0x1a8c115866b1102 0x190432289eb0cce 0x206c432817b119a 0x76406780550f4a) (w 0x1400580f48897 0x36540ae87c289db 0x149c19380a48a0f 0x13841da85090772))) (q (q (w 0x154c439887b09c6 0x914335872f1102 0x27ac33386a30456 0x5ec46686410c8a) (w 0x33c02a87a50136 0x16402f80f103b2 0x112c28382cb012e 0x20ca193cd950f86)) (q (w 0x110c04e444b9b16 0x1543d28853088e 0x40c1378bd0813b 0x153c34c88808207) (w 0x171c23d842306f6 0x1dc444484b1027a 0x120c247848d108a 0x112c04b881b10ca))))) (q (q (q (q (w 0x12040d68d950f86 0x5ec44986c30976 0xe2a247c853019e 0x2f440cb88950412) (w 0xc12283c293052e 0x218c28383350206 0x1543d2809b0f12 0x1f0c22580ed0e9a)) (q (w 0x1a04321862f1b2a 0x2c7c067817b1126 0x12fc25d838f091e 0x1b0c429881910c6) (w 0x40e067817b1126 0x16744448de50bc5 0x13cc2c383890672 0x17642eb860f0d1e))) (q (q (w 0x219414985070602 0x1e2440c88631036 0x33c0bd864112a2 0x214c2218447086a) (w 0x220404d82410486 0x1d34081809d0cd6 0x36543e1844b01da 0xc060d680550f4a)) (q (w 0xeca19ac3bb10a5 0x214c19a84bd071a 0x224c36186450d46 0x88a19ac0cf02f6) (w 0x222462b854300e2 0x16cc3078ac304ce 0xc0418282b7066a 0x90c120888116d6)))) (q (q (q (w 0x40c21a809d0cd6 0x5ec4498681035a 0x112c04b80ed0e9a 0x1f0c3c4881910c6) (w 0x1e9404d88531b2a 0x25e19380cf00aa 0x3b43a6809d0201 0x9144298d950f86)) (q (w 0x5ec44986c30136 0x1543d280970e5e 0x307204bc44b019e 0x2b40278019038a) (w 0x5ec0bc822d0456 0x40613488bd1292 0x218c081c309060e 0x1e9404d87891032))) (q (q (w 0x12fc367868900aa 0xd3c01841c590a6 0xa4c182826f020a 0x186c5e4862d01c6) (w 0x6c02886010006 0xecc0bc80ad0836 0x914121817b076a 0x22f4318897d038a)) (q (w 0x12fc36786c30d12 0x36543c4881910c6 0x1543d2809b10a6 0x7644ea822e8037) (w 0x1f0c15c87df056a 0x48404d80971b2a 0xadc02a87a51292 0x12ec4bf83b68063))))))) (q (q (q (q (q (q (w 0x19ec0d88de509c6 0x13c0918051045e 0x2b44a48cfd0c16 0x195c30788bd02f6) (w 0xa8415a87de80a3 0x14400c822f03b2 0xadc0188bd11792 0x1e2440c8863060a)) (q (w 0x214c00d83bd1b2a 0x48404d82410486 0x1e9445e817b1292 0x34c04c403180aa) (w 0x192c3378283053a 0x1e2440c886317a2 0x90c04b8d950f86 0x2b402a87a50482))) (q (q (w 0x13d408c40518136 0x5416588ff08aa 0xa5414988870e9a 0x22f40bd803100a2) (w 0x26c6ca87c31292 0x234a018c055012e 0x315c3a6807d002a 0x26c43282670526)) (q (w 0xa243e1405180aa 0x355a03ec0971b2a 0x124c3ef877100f2 0x1445e4860f19fa) (w 0x7c0098025014a 0x219403e88eb037a 0x1f0c3c4881910c6 0x90412188531b2a)))) (q (q (q (w 0xb2c04d80550f4a 0x2d54146405189ea 0x1e403d809998ae 0x6f400f8025014a) (w 0xb2c02a881b10ca 0x5443b880e380fa 0x13cc27a8051060a 0xad450340518136)) (q (w 0x6940e3821f16aa 0x15440d88651492 0x36543e18d290596 0x15045cf4105812e) (w 0x4145b585d516aa 0x15cc2ba85fd1a52 0x206c43282cb00a2 0x1b3c25d81ad0242))) (q (q (w 0xef44b983b90062 0x38a018c8530036 0x1462ba84f309ea 0x161c2ea85670bfd) (w 0x12c402885270bc2 0x121c5618771108a 0x20644318de518ce 0x1543d282430f12)) (q (w 0xb2c42984bb0136 0x38e5aa8b6a80a3 0x15d42fe8541020a 0xb2c40d88650ae6) (w 0x174421f807c820b 0x1542fe85670be2 0x1f627a82cb012e 0x2662a185410131))))) (q (q (q (q (w 0x13cc27a807d0ae2 0xb2c0288889020a 0x243c25d8481035a 0xc4341868712a2) (w 0xee440d88650242 0x214c00d83bd12e6 0x206c43280988063 0x37204cc4f509e6)) (q (w 0x3766f2860f1586 0x218c29380991112 0x26c42987891032 0x1f40288888820b) (w 0x90412181050ae2 0x120404d80550f4a 0x14616588530976 0x150c2a080e318ad))) (q (q (w 0x149c69480dd1112 0x6b416580510aea 0x254434086c30976 0xc40bc86411126) (w 0x206c43282430482 0x26c3c4881910c6 0x1543d289730772 0xc6429801b077a)) (q (w 0x26a4028c4b108f5 0x23cc0c9836d0242 0x21140f08cb70dba 0x1a5c24984830cf6) (w 0x1204429860f0da2 0x40437182690bb6 0x1e9404d8309060e 0x218c40c878900aa)))) (q (q (q (w 0x221c5ab8b9880fb 0xa5c14c8c570e9a 0x26c40d88650382 0xb2c028884481bb) (w 0x142c090836d06e6 0x37403e820911e6 0xc2418381010dc6 0x26c3c4881910c6)) (q (w 0x14624080550f4a 0x1a5c24984830269 0x13c001860d0c6e 0x8ac47080ad0032) (w 0x22a40bd8179045a 0x21ec02886811126 0x218c29a85430a82 0x1e9442987891032))) (q (q (w 0x1832001c52700aa 0x8ac0568019009e 0x22a40bd8179045a 0x86c1cc40519126) (w 0x1f7c0e082d30512 0x1a041838b631586 0x121c3b8884500a2 0xc44486551bca)) (q (w 0x1e2440c886310ca 0x1e9404d8d950f86 0xeec1de809700aa 0xe01888530036) (w 0x6f469e8025195d 0xa5c3a6828902fe 0x2b0c3b887df0382 0x218c432865516c6)))))) (q (q (q (q (q (w 0x214c6ca87c30f12 0xc24183809700aa 0x17dc4448de50136 0x20644318307056e) (w 0x1f6240809b10a6 0x238443d84c70bd9 0x13c24188890c0e 0x3794056801903b2)) (q (w 0x8b411586970926 0x22a4028817b02f2 0xc03e86811126 0xee43c4881910c6) (w 0xef402a87a512e6 0xc4429801b0776 0x1a2408083088007 0xc25d84530d9e))) (q (q (w 0x1e2440c88630062 0x1543d2809b10a6 0x663a580a88007 0x6b45b580970231) (w 0x6e02a8d950f86 0x1bcc00c805d1ce1 0x10bc0608c5711d2 0x1f0c1a488a31d2e)) (q (w 0x25c04d82ff1b2a 0xc602a8015035a 0x31c090860510f5 0x219461e8d3d1ce2) (w 0x2644448487012e 0x1c42984b1108a 0x15c42b984f30062 0x914397801b0bfa)))) (q (q (q (w 0x2dac04d80550f4a 0x20cc0d68d950f86 0xc600184351b16 0x1f0c00c88e70511) (w 0x25c04d82ff1b2a 0x315a027c055002a 0x13cc018804f1d2e 0x1cbc00d85fd0ae6)) (q (w 0x1543d2809b048a 0x6b45b58d8b1066 0x46200dc003086a 0x2743a68031802a) (w 0x1f0c0d68b6b0036 0x10d404b80551b2a 0x6e0018d8b1066 0xc2418381010d4d))) (q (q (w 0x197c19d8681076a 0x2743a680150862 0x26c3c4881910c6 0x362c4198435012e) (w 0x2112027c0550f4a 0x197c1ed86c31be6 0x1f604b8853085a 0xecc06980d10d19)) (q (w 0x1b0c45e897d02f6 0x111c24384bd0d9e 0x54258874d108a 0x6b4510888900fa) (w 0x9143978a0507da 0x20cc00d83b9009e 0x219400184351b16 0x214c3c488631036))))) (q (q (q (q (w 0xe02a87a50136 0x1b6200dc0070df9 0x1a24081404f839e 0x17641ad8e9c80fb) (w 0x5422a84310133 0x1f436784be81bb 0x1e2440c8863013a 0xefc3d2866b0136)) (q (w 0x3743a6888110a6 0x25c00182cb035a 0xe6ca87c300aa 0x8ea02ac00b1a39) (w 0x32a04bc55703ee 0x5bc2038275021e 0x2c15a805902e2 0xd9c024409d8276))) (q (q (w 0x38e103860e81bb 0x115a080c3bf0ce1 0x26c418389ed056e 0x12fc36786c90d12) (w 0x3552081c3bf048e 0x121c2314105937a 0x50405d83848233 0xa240dc8a948177)) (q (w 0xce01987ec8247 0x4d62d8842112c9 0x175421a84e70e25 0x1e4449341c18bae) (w 0x71e0f082aa838b 0x73e109820b0551 0x174a103cac71001 0x48455c42098f3a)))) (q (q (q (w 0x11dc603836d0417 0x9be279857284cf 0x236213ace330ae9 0x225a146c133157a) (w 0x1fb43db8743133a 0x14d44678afa852b 0x14741cd808e8533 0xa860d9896e853b)) (q (w 0x2aa15cc5fd0479 0x10641d940398072 0x17f40f686268603 0x6cc665808a864f) (w 0x380c1f34335934a 0xd6e1b98ab2869f 0xd341d54389890e 0xe3e00a845a869b))) (q (q (w 0x12f21ccce270475 0x2cc43d643c98792 0x10dc21c869687db 0x106e21e84be8833) (w 0x10e623b8c9b08f1 0x1cb421fc3731571 0x17411b444b90f2 0x115e12d8a5e88a7)) (q (w 0x123e07780f10dfd 0x141e3b188b10eb1 0x142642181330fb9 0x142e0cc8543132d) (w 0x5f2114c2470451 0xa0bec93b024a 0x184c4f645238b6a 0x167e3408dc68acf)))))))) (q (q (q (q (q (q (w 0x46a2b3c5671b8d 0xdc055403b8076 0x16c61478c6a806f 0xbea218c0150861) (w 0x172e188818104b6 0x17b64518cc30149 0x1841d78b551d15 0x152c56a83d301ea)) (q (w 0x333c26480230116 0x5941508239046e 0x2c8418885cb02c2 0x1e9c17d82f5199a) (w 0x6940d982890172 0x2c6a0b0c823135a 0x310c23d847f0846 0x1dd427c8acb1092))) (q (q (w 0xf0c2b689031ad2 0x304404380610e66 0x2e406782b70046 0x96c14f88851046) (w 0x155c43f85fd055e 0x1e9c0b08239046e 0x26b40d281b30512 0x1fcc2b6872882c3)) (q (w 0x21c36043d38a46 0x132601180cf07a6 0x33843838713126d 0x3d40c38423010e) (w 0x132418882d70216 0x25b415b84e7086a 0xa2401184f508ae 0x26720c3cd6903a6)))) (q (q (q (w 0x22f448781750e6a 0x33842f187110e1e 0xb5c15b896f010e 0x5d6030847d0656) (w 0xac264c04d1da5 0x15b40ba81608adb 0xab4157832b1822 0xc2c58d8b6f1a7e)) (q (w 0x6644c184f91952 0xa1c067825104b6 0x175c2c385d90046 0x5d64d68251142a) (w 0x61a2e5c25b0ad9 0xabc0b080f5084a 0xc2c0858ca9055a 0x3640cc85cb0622))) (q (q (w 0x94412c825b02ea 0xadc1e940238046 0xd941514161907a 0x96c6b484fd065e) (w 0x10941c7417584a2 0x96412d86c0830f 0x3664c180d88547 0xa8e15180f10dc9)) (q (w 0xa72115c7190455 0x210a1e9c5fd1372 0x2b3c39944cf899e 0xe8467245cb910a) (w 0x2bd402b82228bf7 0x6642a182e103de 0xf2c2ba4607935a 0x43450180450a82))))) (q (q (q (q (w 0x2dac2ea81d706ce 0x94430381a509ea 0xa8c0068005050e 0x7d463b4045935a) (w 0x2d545ab80f4821b 0x1ca4559884c83af 0x234034852306da 0x6242118bf519c2)) (q (w 0xb7c0ae800501ea 0x1dc06c81ef055e 0x17fc2b484f5034a 0x340eb8333030e) (w 0xa1c4d6810d09e6 0x35a412c82a3000a 0x1a6128825b008a 0x1dc03485450445))) (q (q (w 0x34002825903ae 0x35a427a81a503de 0x9444d6825b008a 0x188c03540698546) (w 0x55c0cb84bd0726 0xa5c149863d121e 0x3a54388870f01fe 0xb3c2f18b2719ee)) (q (w 0x1d1c426876b092a 0x1fcc43b878310b2 0x33c16580ed0a46 0x161c06c802b040a) (w 0x12c0348e670bae 0x35a427a81a503de 0x43412d8251008a 0x11614382a3135a)))) (q (q (q (w 0x1dac39482cf1d29 0x148c025c7f310ee 0x3a6c0618d6080d3 0x21443708af880d7) (w 0xccc55f40778fda 0x30e2e8838f1d42 0x58206cc3250545 0x36402e8023010e)) (q (w 0xa8c0068005019e 0x8e12d804508ae 0xaa06cc3ff07d5 0x5406540238046) (w 0x156458185ff02e2 0x3fe4d685d909f2 0x3fc0eb84a50139 0x66402c8c970b3a))) (q (q (w 0x2ce409d8af5056a 0x2764d6800d000a 0xea42ac81fb1aa9 0x2a442fb40ff873a) (w 0xccc0c385ff01fe 0x3400281d7065a 0x148c0598d9281ff 0x2ac086c4ab0167)) (q (w 0x5407a81890962 0x7542ac8ca90bfe 0x96c2a383ad034a 0xa8c002825104b2) (w 0x1140118225135a 0x4320abc5d917b6 0x1740a1815d814a 0xce415a822106d2)))))) (q (w 0x340ab8cef0a9a 0x17645ed85d70b3a 0x894128809d01fe 0xa8c02289ad0046) (w 0xabc25b04b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1982578),(10,14966702233),(11,58829979476015),(12,62871226948891329703297160),(13,122060220317843),(14,62871522074282909435568268),(17,1121499123834609710),(21,1425454),(22,1071966124466356359),(24,65289927183396071137288342),(25,1004408282301333551),(26,786519),(27,7674606730970861240455),(28,7674750846158937096327),(29,7969898747490334834823),(32,80273610948695),(33,40047374898444427758836872034806734993),(34,1121528810917257367),(35,8892402592607959588998),(37,76169410888086656026796054),(38,106115153797167),(39,297137347494716231541116469282),(40,15238852613418789494818),(41,12081004712),(42,1071963375687393419),(51,15906463915),(52,76171255724630213455634454),(53,623995833443101100047070347404),(54,15705227370),(59,911200040096166707217247764527),(62,130869909619371662828232738),(64,563003285842878523),(65,9150639005139001606187),(70,11678122127),(71,8781713157805590659276),(73,106394770402113081545195617),(74,133605495619799),(75,129205167054990),(76,9187559531378537586838),(77,16241279040),(78,2821383228732230511711730274344104952710971531),(79,981883686357368922),(80,58034195410280065249935496),(81,31339772772399),(87,8412557571358933221526),(88,76171182131329046446203037),(89,1089999767315120225),(93,70730351788215666627207306),(95,9150666046528579223649),(97,23112771409782076346020527042747865969242037141656),(98,65289927079803932852248712),(99,1085496717779533997),(100,157783878352922),(108,1103514964244193426),(109,62126769496111),(110,977373488317800582),(112,14631485530),(113,123616354638624696568184866),(114,963872585308356635),(116,8929061901823508857000),(123,35737819283503),(125,1135026965348057115),(127,2821383229065592297478708515506470184918597771),(128,62128917250118),(129,626471412470475264000929570863),(130,599234314308446429700265689244),(131,12483239994),(132,16913186940),(134,8929305124243483361424),(136,157787502682186),(137,76171514204273409065935028),(139,16644989115),(140,12765709902292852555850),(145,7158178974346683531402),(148,16376553667),(154,626472924476817994562208809111),(155,8855486616153982566550),(163,12885426231),(164,119859250954395),(165,999919526887243932),(167,9150584960291521372257),(169,119859250946183),(170,8633941003392607019072),(171,626472924255484066382858346647),(172,9298140877039728304144),(174,4908937406032765389833624406294664),(175,684603224963620951),(177,80273610948723),(179,121508719665298),(180,123615100178949695544049670),(186,9298280541410775457960),(190,68723436396566),(195,8228225254555255160983),(201,194621209362531),(203,14905419600110310195234),(212,2089335797133173826439968242941962),(214,2031858),(215,10846928735012546469894),(216,10847144912192706764806),(218,1071952929924194439),(224,75264634845130719396372572),(225,73148203422956718444920966),(226,13023964328121953173595),(227,1414189110826229786),(228,1012672734756945604285812719641),(230,79171683098711),(231,1414190210337841178),(232,136354341593271),(235,616563056342643179739413627014),(237,1878069770197671995),(238,2170465435547780508135207559380998),(239,76473745663681218024734920),(242,13023964329771623342172),(243,94911671576630870917103660),(255,14631223386),(259,122060287795286),(260,75264635282036515348824258),(261,10402529354),(262,25942769225122153660684405521167855167062856146970),(263,3579082731499056349243),(264,1288168046524317820),(266,963872585375948886),(275,132506990665936),(276,11142342363015744405542),(277,11142914389993918423082),(280,3925385792954811961981697960010489306407911430),(282,986406528176251014),(305,548890),(307,5132014197485287293072140513329232),(309,122609976393818),(311,1121528814340014281),(312,517249969341432039186687935647780430217282),(314,76473745654669071034810576),(316,6510272592),(319,193528878342224),(320,4612231007314721120316),(321,1982585),(322,4169432588351825109009),(325,20267261987),(326,50033282596923),(328,517249969260297448407461202620828797698114),(330,65893541538462498779037756),(332,626470506440742850863264497852),(334,8781713157805590659281),(336,1004409381813870761),(337,102816619356298),(338,100067639132328),(344,9335110971468977643707),(348,122607291908238),(352,1116978473857425467),(355,6863008534118911049775),(356,8670987650769452613770),(357,1982678),(358,12215058456),(361,68916852234211894783967389),(362,986394433816969373),(365,837769592356388891),(366,136905506881749),(370,12953493661),(377,837755300987322429),(379,1135012671898730652),(380,1080983763846643793),(384,1504330932764237904),(385,102265051078683),(390,136903694901434),(397,1917155),(403,8670987650767506497709),(408,1504334226601549894),(410,8781474434036165378182),(415,119852807938119),(418,12027736550504451858438),(420,13423403142),(422,1053962172055650362),(423,963872585376014422),(426,100617059377302),(427,8191327264458147504329),(428,68916963067816319242567830),(429,481938492617351185),(433,50780788066544879878111366),(437,4462635250374772020399927075176592),(442,157240632590427),(443,12175328519691929477130),(448,8191349782456485609666),(449,119860459298954),(450,8634076146023963771018),(451,128657491845258),(452,563008783803703313),(453,26391433527318),(455,8228225255655572308142),(456,1085496717779509393),(458,1855545175393804336),(459,3579082731498519478331),(460,1071956778617749672),(463,9298140900133431820346),(466,76171182140358783877128334),(467,9298275989428407902297),(469,8634058113479888044090),(472,555396320233986056471815510634630354583562),(484,1585329197751697425),(489,623994324019996187069093912748),(490,8781704123664878108838),(492,104580938887782971285930043),(499,117660630597718),(500,12953428125),(502,111230030706492458335535158),(503,1585399022444314678),(504,623994323983066653078063677499),(506,229254281789499),(507,75264561364440985762119848),(508,8412557569709195894923),(509,999917323769503767),(510,193526261227612),(512,436899747497435195),(516,157786025984059),(517,36391551637595043261283717482605068422),(520,11678310537),(521,871610742261008936700006309968),(522,9298212975316300472413),(524,123314123386405015691821122),(525,1585320400987488281),(528,626472924476817990714052501698),(533,75264524673636264199078057),(536,7969961822625740300438),(540,67103500542408130997485714),(541,8043645193034236928064),(543,58829979648026),(546,193522167455817),(549,72544182901684172055339034),(551,8412692696941886718105),(553,788223404419539083),(555,131953946189936),(558,9187564045975697359017),(564,1085463728873414795),(567,8781708649257690849419),(568,133055739748507),(570,9187577560622870315190),(581,4612194984013112664081),(583,8855405529915917942896),(585,123314123386407213708361757),(587,539779337260333621221463228444),(588,9335079443522806939842),(593,247723820847513625),(595,9335137998013269033148),(598,508966138500882524),(604,139104932995265),(608,119853948862539),(609,13623672858),(610,13577366650333239771233),(611,1982691),(612,133053860470831),(615,72544183234974735615787037),(617,1094502817254269082),(628,10201489432),(630,117657945956491),(631,4169401060405856059451),(632,13282196222757367775272),(637,9335169511665318731944),(638,131957033337000),(639,1121530462600880339),(641,41875144472763757057525538908229812372),(643,104580127014836859749089308),(644,1080983769819512859),(645,1139547061341765805),(648,1085496717980573866),(651,5050914257540483394679276095004714),(652,508966138500882520),(653,16644595815),(657,1982567),(661,16644243480),(662,12323713192791696400464),(663,66497856833787026402918545),(664,307042076882487431396084695084),(665,7383693401798483610300883088785451),(676,896339318646545811890508259356),(677,1135039063399415980),(678,1080994218401956012),(679,62128917250070),(680,1135039063399170220),(686,14362787943),(687,13578388967448719925321),(691,4169450602748791193647),(693,2434136767347830231678982132613144),(694,133053860470958),(708,71335294344913888814252206),(710,9298280542513843855510),(711,9003105606937009897652),(712,111232981865750740874043440),(719,1855545173246181423),(720,9335174016363987919017),(721,76473598022154291630325941),(722,9150688575525389566132),(723,981886977240703003),(724,157244793290811),(725,1135043461982617780),(728,35737819283481),(729,123314123386405014953541657),(731,238056548728879),(738,1058467971176259681),(739,9335052420824926757018),(740,104580717454782197068726298),(741,9298239956233342238746),(742,1085496715900305582),(743,472934591091834927),(755,8458074324795364698291946002014234),(758,4726234768050135216133298061410438),(759,1950094376806309913),(764,4464621025927287545903),(765,111611974221965),(768,14351864145614343323654),(769,55312525679948288034725905),(770,58830046847002),(772,73450656103665879947215002),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,14362574876),(778,1139547611231813799),(779,64475265903537215234865257121279500322),(780,85215372763178),(782,8670987650767372263578),(783,8744752048584893407279),(784,1121528813333381289),(788,601707171592830304607492587702),(793,75264229480686291741327529),(794,76473745596113478644940969),(796,76473745663672971284521112),(797,3416349),(799,3023135),(803,3514655),(804,12323506033797920153670),(806,157783945601050),(807,508960090381279257),(808,14499591248083033849922),(809,3187015),(811,3186983),(812,76473450479738993235148974),(814,3350823),(817,129204361502859),(819,3481903),(822,37783101309056311880015901),(825,16644915306),(828,4612208495361817796634),(830,3350845),(831,1053898394005102639),(836,3547457),(837,14647165200672710262850),(838,247615514018863101733507317766),(839,14942313105852063088706),(840,16912449657),(841,124804368777350),(842,9150666008039900520529),(845,106114483200145),(847,4169450606598088638534),(848,67103352950408151153991754),(849,3481935),(850,539802914745270831757384581259),(853,139104396075209),(856,68725584175163),(858,131957033336999),(859,14020647011082119643196),(862,199568944537692),(863,1085496717980950733),(864,133050705985670),(867,73450656243292862095245459),(869,13577312604388663763017),(870,8191340772507713495179),(873,3383655),(877,118209782341767),(879,3481963),(880,1135039063197065312),(882,14362828983),(884,277331515939597768003812868140),(885,80273610948710),(888,1139544862318485724),(892,235299515359258),(893,297140974714950986839901093940),(895,1080944184179867760),(896,121510666264714),(897,702641815480746012),(898,1116972981198831736),(899,1053922586415644778),(901,8191327264457543311495),(902,999917328870596758),(906,16913465468),(907,16443252917),(908,1080969473349263407),(911,8892402625598476460226),(912,6107398203),(918,131951059804241),(926,684627416971264024),(930,810742502202212376),(932,1071957328373563561),(937,6899861494274374975636),(938,75264524673627467636293805),(942,16644964464),(943,623996742093050394454129213640),(947,16644522042),(948,12987624852550708895836),(958,1022435325195247754),(959,1094481374360977542),(962,16175054894),(967,37783212016547850265255962),(969,193520556793933),(970,626472924476876542457144828104),(971,7158178969948368552070),(972,9003105606939157643476),(974,8597182656227613229250),(975,16912924796),(976,819738705199775883),(977,76171514199768713014034604),(980,71939757254709658328088714),(985,1491059),(1010,4169428081452119449617),(1012,8966117539351071154311),(1030,122610244124758),(1044,68726658129949),(1048,124528657696332519165788257),(1070,4169428081451716706321),(1072,133603750527158),(1076,2031845),(1078,1135006073687965820),(1094,1094495120471548102),(1095,783705507583754289),(1096,1026942225639678146),(1097,3383583),(1098,35738154827798),(1100,136349643227225),(1101,292766964349526058),(1102,601710798259604168905910796427),(1103,157236270161942),(1104,10552654622728702066710),(1105,128103306305670),(1106,35737886392342),(1107,1661884892717645871),(1108,3383599),(1109,2892063),(1110,2891798),(1111,3383611),(1113,1080943082252017745),(1114,8966117539901095993546),(1115,1026940026280878283),(1116,1139543211641249949),(1117,9298276039463033053394),(1118,3547423),(1119,16644784218),(1121,100617059246215),(1123,8929282590301354418349),(1124,1441214007528063023),(1125,138554573168781),(1127,130857723322563),(1128,1089973376687399081),(1130,1753209),(1131,2031830),(1132,19193880635),(1135,2031798),(1136,1360145915297792047),(1137,1094481374629412998),(1138,14630723674),(1141,109413085282471),(1142,14027382918),(1143,129758144094347),(1144,1085496714558021771),(1145,26391433527322),(1146,19193585689),(1147,8966086009753687212212),(1148,562985691509096490),(1149,725165861937872960),(1150,1139543212648366288),(1151,136904768675993),(1152,9335137999664885547210),(1154,3121505),(1155,1135035757280059467),(1156,1121530463808848073),(1157,963850593868234838),(1158,1292601820317581404),(1159,3514721),(1161,1094495120471548039),(1162,3514703),(1163,360328655341477930),(1164,16980345013),(1165,53332421509149),(1166,71939498793112198920126603),(1167,37782916774043986845720624),(1168,127557778718873),(1169,3383643),(1170,4462655056206179551408873255616652),(1171,13356005721448725102683),(1172,3416379),(1173,270248416054034454),(1174,707150362641645626),(1175,981864992377716826),(1177,1134987379708313724),(1178,864771402066083904),(1179,80273610948704),(1180,837749804301860922),(1182,508942495779250214),(1183,122060556427459),(1185,4169401060403775496218),(1186,1558304301049856026),(1187,819735405792378934),(1188,3547439),(1189,1071952930192605323),(1190,12885844032),(1191,100065357152390),(1192,3416445),(1193,136905573982361),(1194,1121529912374952103),(1196,9335169500120178032760),(1197,9335151511563211907253),(1198,1135013221453078673),(1199,14315123807345938333762),(1201,9150589446846235230297),(1202,139104933011672),(1203,12953542829),(1205,122607828852871),(1207,1004409381813870758),(1210,1950159254032089135),(1211,623994322101219512941980426326),(1212,9298163401634934923350),(1213,292766964349526054),(1214,3383631),(1215,2892111),(1216,136905573965977),(1218,3416411),(1219,1139547611231748312),(1220,2744607),(1221,5369282586),(1222,1288149353081815104),(1223,1134992872366907451),(1224,837755299443515453),(1226,626472924476854024459007885506),(1227,1117025214712873128),(1228,14228357269),(1230,119857237196827),(1231,16309330130),(1232,26391433494550),(1233,68916963058801972490772634),(1234,1071957328373555342),(1235,75264524673627466696597649),(1237,102265051201563),(1238,2040037),(1239,132507124834505),(1240,3481969),(1242,138553096110173),(1243,1071985917487980717),(1247,94905289007684416478355482),(1248,157244794028188),(1249,292764765326270502),(1251,770203506942501000),(1253,981884780365078567),(1254,1441187618846343197),(1256,1360145915297783846),(1257,8855491099955487432747),(1259,1135043458022735992),(1260,481918149437284390),(1261,9298280542513843830951),(1262,9298212957725321977899),(1263,1071985919098314891),(1264,1071985919098216587),(1267,1071960626908471438),(1268,62871226854311889036468360),(1269,3416427),(1270,13577312604388260847663),(1271,238048294428714),(1272,122060489121946),(1274,8670974137219241312424),(1275,102266796671115),(1276,190769294434330),(1277,1094495120404332698),(1278,869289846644080784),(1279,999917328870596743),(1280,1135044011537334439),(1282,8892357580805304238225),(1284,436899747497377851),(1286,139104060383445),(1287,132506520903824),(1289,8966117539351138853014),(1291,133605831188693),(1292,8966135555399117086874),(1293,1121530462063894697),(1294,999917328870744214),(1295,995408227322675336),(1296,139104932790485),(1297,8634076146574324023435),(1298,122609975738458),(1299,999919527894032538),(1300,103914319077514),(1301,157236001456153),(1302,15704965226),(1303,824217559707901999),(1304,4027015194),(1305,68723839295514),(1306,1292566082363932698),(1307,3210003717241516040217),(1308,139104597278893),(1309,8634076146574324023500),(1310,1581117),(1313,1121515067826962569),(1314,75264524673617571024830633),(1316,1067478468093370536),(1318,14020646961053199835196),(1319,72846562326914918312853677),(1320,16107069552),(1321,53332220182554),(1323,157234122432534),(1324,12765709902292852490266),(1326,131957436268591),(1327,16242311280),(1329,193521630584924),(1330,194069171617862),(1331,436897547735875654),(1332,436897547735482390),(1333,136905506873557),(1334,1657386792527921249),(1335,3579082731499056414794),(1336,1589829496360886319),(1337,589330793994077818007768629386),(1338,7784962898852928225354),(1339,103915527168138),(1341,7674696801314141225096),(1342,132507124867277),(1344,1288077326143430681),(1346,8966176072400452804742),(1347,8191327264458147430594),(1348,23689642006),(1349,12953264273),(1350,999917878962176135),(1351,481935743770910742),(1353,4169432588352093814832),(1354,873801144329126022),(1355,16175161566),(1356,1418702609883824188),(1357,118209782268039),(1359,136905506881747),(1361,1139547611231781084),(1362,614085362801592058547415859383),(1363,9298276039463033012434),(1364,9298240006265417195695),(1365,10552501482747172421734),(1366,16644571200),(1367,4169450593402942357552),(1368,53332488618058),(1369,53332488568849),(1370,132506990764240),(1371,1585335794821455960),(1372,5369315354),(1373,4966629402),(1376,136352395354159),(1377,123617277192009961460531234),(1379,122060287959235),(1380,15637995654),(1382,1085498367852282029),(1385,9298239962829606625341),(1388,53332220239952),(1392,1116978479696125980),(1393,1139544860908806301),(1396,8966117539901095993498),(1397,19193618461),(1398,1878069771875745852),(1399,106115422855328),(1400,106113342308496),(1401,1139547611030003880),(1402,76472970648196653763477643),(1403,4169432579004432842800),(1404,13577312604388730609711),(1409,9335079443521531822237),(1410,131957100626094),(1412,14020088509751939129436),(1413,73148203422957272563351750),(1414,111608014315608),(1415,292766964282343441),(1417,132507124990153),(1418,1139544311555875029),(1419,8191327264457341984921),(1422,1080969470195408960),(1424,12953297041),(1426,8966171584196203208917),(1427,4612208489316651565116),(1428,14362787926),(1429,8966104026352293486731),(1430,8670969634721742938251),(1431,3947895998738931769361),(1433,29059375130),(1434,76473450479736795956920521),(1435,1139543212648243401),(1436,1058449279075721355),(1437,94908868185029445893455931),(1438,76473450493254742402875596),(1439,104581381609640741120475162),(1440,12483739706),(1442,8458388799046729633384101302468634),(1443,8412710713539151020189),(1444,72846562335917168020283558),(1446,4612172460518827057181),(1447,1139544862318362829),(1448,16712106073),(1449,1414189110893436975),(1450,9187505488733838868674),(1451,9187505488733100589209),(1452,136905372664009),(1453,7707909931336695836263705259753531),(1454,9335124487215729164461),(1455,76473302905787504613982402),(1456,1441220604597854264),(1457,1441220604597854256),(1458,1139539913106481325),(1459,3948040131521341489211),(1460,1139539913106366621),(1461,136905372663977),(1463,76171514204273411079438536),(1465,123616834470152191827386402),(1466,539785382405940517984769892399),(1468,16912449591),(1469,2343067),(1471,136905506881717),(1472,3579082731498653745226),(1475,1121529913046376658),(1476,1121529913046393045),(1478,103916332564626),(1479,79172421288017),(1480,3947895998738931777583),(1481,1089990971155439762),(1482,58830046847035),(1483,73449401702544270477615242),(1484,139104932790453),(1485,1139547609687883957),(1489,1657386792259428400),(1493,57128644878783260614418486),(1494,37782510941183410327486512),(1496,53332488175633),(1498,14020088505352482938909),(1499,1558304301117038618),(1500,972895731106513043),(1501,4169401060405855879227),(1502,14020088496554242351149),(1503,4464548965583463874585),(1505,15089733922307694616582),(1506,1441220604597829685),(1507,14020966716625669070901),(1508,117269494144196338226946082),(1510,14942272563556993163270),(1511,1441187618846318617),(1512,122105197422654854925770786),(1513,819754099772031030),(1516,133605831155925),(1517,15906709713),(1518,1058449279075868826),(1519,309514329630138468605683425297),(1520,981904030141407378),(1524,1630361895557619754),(1526,53332220182602),(1529,8117414157133615882380),(1530,8597119575042276073612),(1531,9335174031210683580598),(1532,8965959893017980616758),(1535,226505905635416),(1536,544755278406032920444406988938),(1537,19193880605),(1538,175934544551984),(1540,991328),(1541,139104396075240),(1542,114912589840528),(1543,1135012671898615964),(1544,106662762463366),(1545,8966135548799832473746),(1546,14564253830),(1547,999917328870326406),(1549,1094498968963571893),(1551,73450582456316567458594962),(1552,132502896590990),(1553,1135039063399309484),(1554,183626025934922),(1555,73146875099734884410867846),(1557,1876088),(1558,2629787),(1561,72846451619420630209118346),(1562,134706416558269),(1563,999917328870326415),(1564,8670987649669068832938),(1565,623994324130717185555184304282),(1566,73146875099734884410867855),(1567,16107618416),(1571,166037463359530),(1572,14362140768),(1573,1071985919098724522),(1575,14362869824),(1577,16107880560),(1578,12886392896),(1579,1089970077414260850),(1580,62128917250122),(1581,1491040),(1584,1753270),(1585,193521630584920),(1586,1080966175620202523),(1587,1585335794821431325),(1588,70729134154481418030399626),(1590,837768498281513018),(1592,8781523980780100247725),(1593,864790096045736000),(1594,8892204438074390962322),(1595,132502896591014),(1596,9298244511517399384236),(1597,14295900304),(1603,183625623232592),(1604,8966117537147685855366),(1606,8670987648018593210506),(1607,1135026963334570077),(1608,16175194339),(1609,1139547611231781052),(1614,58830382391325),(1615,136905574187175),(1617,2007267),(1619,1139531114798727325),(1620,16980123835),(1622,1004422028345139366),(1624,8191345281055680061597),(1625,1139544860908757149),(1630,981896331680506002),(1632,16443400378),(1634,8191029988944757440598),(1636,16980123821),(1637,130853629116555),(1638,1089973376687440038),(1639,15772401839),(1644,9298280541963954241705),(1645,1121518367436062921),(1649,1080963972637270070),(1654,128105386942614),(1656,183625354706983),(1657,102265051635847),(1658,12482961466),(1662,14351864159359312551942),(1663,16980123829),(1666,8781717660852777509030),(1667,601696894284332870733365559360),(1668,119860794843274),(1671,130857656164570),(1674,16175186149),(1675,12282093703),(1676,4612194984015663169596),(1677,1121530463741468822),(1680,911224823001686353112420122721),(1681,71939794188743396533059756),(1683,136904768463029),(1685,76171182144862937689718954),(1686,1116991675178483832),(1687,16242098272),(1692,15973703895),(1693,124806650757288),(1694,1026923531660001448),(1699,1099011914909573335),(1701,4612194984015662907421),(1702,123615100178949695544115210),(1703,8191345281055143190685),(1704,8670969634171383144587),(1705,68915671624569631903293594),(1706,1090000867967975594),(1707,8412557571358731853959),(1708,18777373889419200718953653516160606242),(1711,16711819465),(1712,1135041810500378807),(1713,1058470170803429546),(1716,1135044011537268916),(1717,9298280542513910939817),(1718,76171366630310925731004551),(1719,1094495120404078731),(1721,846779546028318867),(1725,14630674522),(1727,119857236893723),(1728,157244793782331),(1729,12483190842),(1730,15704416362),(1731,98967590600824),(1732,136901278662824),(1733,1982551),(1736,139104933011688),(1737,16242262122),(1743,1134963187700703261),(1745,16644980832),(1747,12323478983612450865206),(1748,409860004905345066),(1749,98967590600800),(1751,98967590600806),(1755,481935191867523119),(1756,8966144560948835467414),(1758,1094495120404390089),(1760,62128917282838),(1761,119859855179931),(1763,1441214007528095791),(1764,1441187618913443865),(1765,83022188437600),(1767,968380582781444234),(1769,10589552563342484930620),(1770,16711983320),(1772,138555110088899),(1777,409863304245633072),(1778,123315045737123898500644930),(1788,2031712),(1790,8892402629446632841386),(1792,16175055023),(1793,12953297049),(1797,12987070839973862924305),(1800,8389091357),(1801,4612122917624391098390),(1802,1581237),(1803,1360144818738954287),(1809,35738154827802),(1810,508942496047513617),(1816,1139547611231649980),(1818,193528878473313),(1819,2891802),(1825,14020088509750865256508),(1827,9298276025712023183453),(1828,76473561128674390548431036),(1830,139104396075216),(1836,1067415241073893464),(1838,53332220182550),(1840,9039895508445782556826),(1848,130304678666394),(1850,75264229273503114548084790),(1855,8781708637711677890730),(1859,1121529913650340022),(1866,292766964282212369),(1868,436899197539819542),(1869,1135041811104358583),(1871,8781708649256751546509),(1872,1121530462466654360),(1875,7896030713549163741318),(1876,19193847833),(1879,76473745663672971553325268),(1882,626470506071704371203474423965),(1887,16617195810013112862227187352484405254),(1892,292766964282376209),(1893,1139543211641364653),(1894,1085498366040285353),(1895,139103590629532),(1896,942176),(1897,1982560),(1898,4169450602750603173935),(1899,58829979566106),(1900,16442949781),(1901,508963939007823920),(1903,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d9429d86330349 0x176400685f702ae 0x94407f85d70b3a 0x1144d68023044a) (w 0x55e12d82590546 0x572082c1fb0209 0x210a0aec5d903aa 0x20e20b0c8790c0a)) (q (w 0x58476d884f0c0a 0x57411181a482c3 0x50c02b84a90746 0x4142ce82b500ba) (w 0x26b407f85d70bd2 0x8c112809d02ae 0xa8c12c8251008a 0x287c086415d84b6))) (q (q (w 0x13e40ea83390932 0x57402f82b315ea 0x16740ab85e9020a 0x27407f85d70bb2) (w 0x34128825904b6 0x8c11289ad0546 0x70443b405f808a 0x3b4c2918d9314be)) (q (w 0x3fe0f78222813b 0x1142408e9b0139 0x32a04ec25b00be 0x5bc2eb810f080e) (w 0x94412c806b02e2 0x1ac02c82b480d7 0x17c151809d0276 0x4364e3810c820b)))) (q (q (q (w 0x1740b080a90e31 0xf3c08682b50242 0x10944da8b6f0666 0x5407a81890962) (w 0x156418581050bfe 0x1412c84f903aa 0x11401182250546 0x17c1288d6909ce)) (q (w 0xe9438c410584b6 0x58418580ff0312 0x1740a18057136a 0x139c07682b50242) (w 0x362c4bb40ff83de 0x35a407f80f51a5e 0x1cc03540ff800a 0x4140d280ff0276))) (q (q (w 0x94412c825b013a 0x8c4d680450546 0x294034406b80be 0x2f6c0ba81d50616) (w 0x17403280571aaa 0x1ac0fd8b39056a 0x94412d805f1ad2 0x11401182a3019e)) (q (w 0x1fdc569830680bf 0x224c4d886810ac2 0x91c3fe40698c8a 0x3554582406b910a) (w 0xd941ce83a9030e 0x175c2ea81d70806 0x26b40068005186a 0x5425880f4813b))))) (q (q (q (q (w 0x17fc596855881ff 0x175a07fc00501fe 0x1b9206ccb9301b2 0x3fc06c800d0f3a) (w 0x89402f82ad013a 0x96415180450046 0x2132082c5d904b6 0x147c059c5230166)) (q (w 0xbf2086c5eb098e 0x4340ba81990ada 0x3fc2eb81050bfa 0x9641288225013a) (w 0xa8c011805f055a 0x210a082c04504b6 0x436428876f1d32 0x17c607819902e9))) (q (q (w 0x8c112856d008a 0x167c3f6415784b6 0x4340bd854f1126 0x41421a815705b2) (w 0x27407f82b7019e 0x8c112805f055a 0x96c12c82a3008a 0x1a046e387f2813b)) (q (w 0x297c0bd88930a46 0xadc067809d05ae 0x96c022802300be 0x5ec4c483b68047) (w 0x1cb45c78850808b 0x7ec4ef8c3a80bf 0x6f4144409d8bfa 0x9446b580050046)))) (q (q (q (w 0x12c405940ff84b6 0x26642eb811508b6 0x8c0c58c7b1ac2 0x11c279857104b6) (w 0x31d44788d691ce2 0x283c05783f912ce 0x35ac07f81f508d2 0x8c128825904b6)) (q (w 0x11e00680050bfa 0x2804057c0230511 0x1632023c04704b6 0x94412d81a51ad6) (w 0x1346d140b38046 0x16b46c340ff8056 0x96c2fe874918ae 0xc2c15680ff04a2))) (q (q (w 0x2ca07fc96704b6 0x32a407f85c11856 0x166c14140ff92ce 0x34e404a41058be6) (w 0x169446a810d8bfa 0x4162f985f7020a 0x285c2c2846b0f31 0x25bc4678200822b)) (q (w 0x17f40d98ccb0472 0x3b3c25884fa82af 0xbb41738157034a 0x41607f810505d6) (w 0x6cc468812912dd 0xbac2f582e7034a 0x3fc185815d89aa 0x136c0804105820a)))))) (q (q (q (q (q (w 0x5740ab41878a32 0x414664830b12b2 0x22ac633410581fe 0x20d43a789631502) (w 0x1cc454588470962 0x62e24a81251762 0x258c1e080d71cb9 0x60c0c087310e9e)) (q (w 0x20d40c587730622 0x2ec20c5c8470962 0xc440c187310266 0x3fc3f0818b090e) (w 0x4144eb81051116 0x37644b7418b81fe 0x6920e0c1b311a2 0x26a111c1c110d2))) (q (q (w 0x62c17f85ad04aa 0x3fc01581050446 0xac083818a8137 0x177c43b410781fe) (w 0xee42e185710a4e 0x254436184bd0976 0x17f446c86411126 0x6143a342238b5e)) (q (w 0x12f425d84491166 0x16bc46c88930d86 0x88e082818b0446 0x1a6c0c088931061) (w 0x88c24389b50422 0xc4422f810501fe 0x26e015809b020e 0x41e2d78a2511a9)))) (q (q (q (w 0x15c4396418b8316 0x26c0c542238772 0xefc442418b844a 0xa8e2f18283897a) (w 0x12c42dd8d9f0c21 0x161c1518c8f12f2 0x104c25f42a3993e 0x87c2fe85710772)) (q (w 0x1a8c32089510546 0xfa444986c30c8a 0x85c11c8cc9056e 0xa8e0c585fd0616) (w 0x1f4425885bb01c9 0x2bac3ec8c0302f2 0x12c430840e587d2 0xfa407287591b02))) (q (q (w 0x2032072c2a301fe 0x38443b242a38b76 0x1f4c66483e910ae 0x2fa2072c0ff01ca) (w 0x20e216cc64113d6 0x36aa151c85d0546 0x39440482a11c2a 0x36220c5c18b05cf)) (q (w 0xcd217fce1501ca 0x57417d896b1642 0x30ac0d2830b02ae 0x27a192c5fd0b82) (w 0xc94082809b0382 0x39411280ff0962 0x3d204dce1505ce 0x25ac144800f0302))))) (q (q (q (q (w 0x55c150815d05f6 0x62c17f830b0366 0x39470a83110136 0x2e407a409b81fe) (w 0x1542072c09b002a 0x165422d832d135e 0x74c2ec85d51ad2 0x542fe80e50512)) (q (w 0x170461581a50136 0x213c4ec87d281cb 0x15fc2c4804d020b 0x69c0e985d51ad2) (w 0x3fc04d802b0512 0x9241514157856e 0x1f4c3938851109a 0x3c0aeca45009a))) (q (q (w 0x17f4072815701ea 0x69459080150056 0x3fc17d85c11856 0x572072c30b0136) (w 0xbec59080e50012 0x3fc01585fd0616 0x170461581a50136 0x223c151872681cb)) (q (w 0x1f4c428884d1642 0x2dac185804d05f6 0x69404d802b084a 0x3fc07285c11856) (w 0x7644478da882bb 0x34ac3e988511072 0xac2fe854b009a 0x10aa0c5c0ff0136)))) (q (q (q (w 0x55c0c58cd90b9a 0xc2c2bf82fb1642 0xa240e985d51ad2 0x17f407284b102ba) (w 0x30ac0d280ff0136 0x102454040e58b82 0x1d0c41387651072 0x144c23e804d0fa6)) (q (w 0x30c51485831546 0x18e4750812909f2 0x10942c98d9109da 0x540158289199a) (w 0xbb415b85a10136 0x30ac0d284b90616 0x30e07280ff0b82 0x30c0abc6150991))) (q (q (w 0x26c01580e50972 0x544fe83108187 0x5f442b40e58136 0x1a6c185876505d6) (w 0x12c441380d701ca 0x1f4c04d80150e86 0x1c8441c40e581fe 0x28f407f87d301ca)) (q (w 0x26c015804d0186 0x26c0158ac10187 0x26c026802a81cb 0x9541fb830a81ff) (w 0x39407f8da30336 0x3fe07282550136 0x1dba0aec27701c9 0xed20c5c885099e))))))) (q (q (q (q (q (q (w 0x20442641c18786 0x6cc1ea42a38b76 0xa8c43b42e7834a 0x2122151c5bb01c2) (w 0xa9c2338507058a 0x36043208929130a 0x15542b942ed9afe 0xcbc2ce8e4885ff)) (q (w 0xbfe27a82fe864b 0xcd619c8b550e15 0x29221b3c1b7015d 0x91c4e9439389aa) (w 0xea62ab846e874b 0x16121e1c4b11169 0x43408a43d58b26 0x8d60038234822b))) (q (q (w 0x37f202ac00d00a9 0xcdc19243eb8aa6 0xcde2a98acc864b 0x1c7a05dc00b0175) (w 0x2b1c54343f79a2a 0x100e563879c87ff 0x2ee21c0c32f0701 0x67c20544078182)) (q (w 0x102e006889c8813 0x2d22021c32f0085 0x126413344138aaa 0xc96195832484cf) (w 0x29120a7c5c1029d 0xcac1c0442b8332 0x11ae2a98b3c8703 0x10a205c00b0815)))) (q (q (q (w 0x3bc00d4043879a 0x11be1228e228037 0x5ea23ec4551225 0xdc424b41118222) (w 0x7421b8c4450882 0x2542f841d181fe 0x110626b84d510ca 0xc041da833f1049)) (q (w 0xcfe6bf85a68603 0x116a222cd8903a1 0xa240858365026a 0xc6c4b28d9117b2) (w 0x333c22288d10366 0x7442e08c2b1992 0x4d609a8638892f 0x2a8c4ca80951d41))) (q (q (w 0xd942ac81350a1e 0x164c4b28d910bfe 0x17046158289199a 0x2594094810b03a2) (w 0xa2466684450b26 0x7440578cc90622 0x125c2c981288217 0x1dac0be8876826b)) (q (w 0x125e2dd874686cb 0x24a418582b7054d 0x42a254c1790c82 0x33fc061802b02ae) (w 0x4d4468410b83a2 0xbac06184450216 0xc2c1888cff1952 0x10cc62440c383a2))))) (q (q (q (q (w 0x276c12e89368217 0x744061819b036e 0x5d4660810a826b 0x57409a88eb050e) (w 0x13442681d1193e 0x3042085c0c30056 0x213408582891b96 0x42e015804d1012)) (q (w 0x4d6085809b199d 0x4d40abcc690615 0x74408580af1a2e 0x7440578156826b) (w 0x22c0c1870282af 0x14a41888157169a 0x24e437f8707077e 0x4d466789371266))) (q (q (w 0x74405782890172 0x4d6085809b0186 0x24e438183bf0cd9 0x24dc49986ff0e0e) (w 0x11141f4896704ba 0x6e40d980c304aa 0x276a0abc10b026a 0x327c06181570e2e)) (q (w 0x26c667813503a2 0x330464f410b8216 0x30e209ac289182e 0xf0c6b78b551946) (w 0x20e42ea85d906fe 0x223c301885d09ce 0x17046158ccf0056 0x2134085800d03a2)))) (q (q (q (w 0x55e3938851171e 0x48409984d31071 0x5762dd88270952 0x20e426081331571) (w 0x289c143845282eb 0x5d41f08d6f182e 0x1e6c0ae85d916aa 0x148c0ab884f0916)) (q (w 0x21345c785bb104e 0x214442b87270fa6 0x30c0e885c11856 0x55e085800d000a) (w 0x3b419c849f15e1 0x2e2460b8cdb1446 0x7442e08c2b07c2 0xc6c085800d000a))) (q (q (w 0x19b4172876a82bb 0x574089852310ee 0x30c0ab872d03a2 0x6cc0c08ea685cb) (w 0xb2c12a84450622 0x21dc336876b07d2 0xac085800b000a 0x276a229c0c3009a)) (q (w 0x175c144827712aa 0xd3c1f4843501ea 0x19b42948761030e 0xb9422985bb106e) (w 0x42c005800503a2 0x3d606181570e5a 0x16ec417815d0a45 0xac66780f510de)))))) (q (q (q (q (q (w 0x38207ac157009a 0xc0435388bd11b2 0x10d41868c1685cb 0x1b0c0bd8c63019e) (w 0x744353897d117a 0x1409a81d08603 0x131442441358216 0x10542ec837309ce)) (q (w 0x1b0c63183c9086a 0x5ec32288931362 0xc046128135019e 0x74407a85c505ca) (w 0x55c396810b000a 0x171422540f58186 0x3d40ab88430a12 0x148c2e2815c85cb))) (q (q (w 0x3d443882e518a6 0x57439140f582ae 0x333c39485230b76 0xb960ab804d0056) (w 0x100406781350e45 0xb9439281591c26 0x55c39680f50e66 0xdcc3e840f58186)) (q (w 0x17140ae8c250fb6 0x16ec3e785230602 0x1f740ab810b000a 0x13b207ac0f50fb2) (w 0x1c5c61385d7084a 0x39404d801504aa 0x2c00281d101ea 0x96c4ed409b8216)))) (q (q (q (w 0x2bc64f80c30e2e 0x26e0e8809b01cb 0x1a92072c0e503a1 0x224445b845b0786) (w 0x176406e80a506be 0x165411980710bda 0x9ec089891d088a 0x17046158c9f0366)) (q (w 0x39400680050186 0x60c185810b010e 0x26c0e88311030a 0x8dc0f582fa80e3) (w 0xc440c1807104e6 0x42c06180870616 0x1d92038c0e50136 0xc44067818302fa))) (q (q (w 0x6f206ec7d30512 0x13442b80dd12ba 0x26c07280710056 0x1c608580050186) (w 0x1c425c89670165 0x26e0e885c11856 0x412059ca9700e1 0x69c026830b056e)) (q (w 0x2ce07f80b30136 0x19dc061c64702f5 0xc2c15b8b5301bb 0x26c3e98289019e) (w 0x213a04dc04d0166 0x3fc026809b152e 0x12545d8404d80e2 0x21dc4d587290ed6))))) (q (q (q (q (w 0x3fc02687848137 0x33c061404d80e2 0x6f45a982890cee 0x1c600487cd1026) (w 0x37415340b38056 0x30c74a871c8187 0x54c0de8289019e 0x12c40c6816b0242)) (q (w 0xac0268033002a 0x1f64597872881bb 0x3741f3806d0b76 0x2cc502833914fa) (w 0x144401980150196 0x68465185950bfe 0x15c410e8217056e 0xac12e82f7043e))) (q (q (w 0x1340cc819f01d2 0x2f6420f838e8167 0x2fb442640dd8b0a 0x303422682150b76) (w 0xc6c290836d116e 0x37621a83b901ba 0x1fd43e48a71156d 0x3963fe87eb0fda)) (q (w 0x12fc18382450e4d 0x19dc457890f0d02 0x213c5ef884081eb 0x3fe5a9887f0e56) (w 0x1c743e882451759 0x3d407f87d30fc6 0x3fe1518cf481eb 0x85c0d080dd0bfd)))) (q (q (q (w 0x3a417b821f0ae2 0x175c0268199033e 0x20fa059c4f30166 0x1b3c45e852306ea) (w 0x10bc16540dd896e 0x26d406c80dd086a 0xb2a06ec2590046 0x96c76980dd0962)) (q (w 0x66405788eb05be 0x15c41dc80b30bfe 0x2c9419c40b3843e 0xdcc41f8b47075e) (w 0x6c206ec81106da 0x27641db82430682 0x19d4351866711c2 0x64c368865d16a6))) (q (q (w 0x19d436f80dd0a1a 0x1fcc3ec8b5303c2 0x9f41f3806d0b76 0x228a036c577009a) (w 0x184052817f000a 0xd6c1d7871d070e 0x1f4c3e88339090e 0x59426987e30f9a)) (q (w 0x29c38e40dd82b6 0x121c1ad838700c2 0x41604a87d1075e 0xf842e88a8d1259) (w 0x41422f8d4709a6 0x1f343e9833901ba 0x28bc02682f70fc6 0xbdc0368c911712)))))))) (q (q (q (q (q (q (q (w 0x15a412d802b009a 0x13cc05985fd0aa6 0x68415b821d043e 0x2940bf88a281bb) (w 0x18455980050e56 0xebc20a836d070e 0x4160ad816509a6 0x2ac07684110511)) (q (w 0x134c42040ab803a 0x9142378de30242 0xce408280ab0e56 0x1fd43ed884f1026) (w 0x87c10e82b70342 0x66412d82f70056 0x1b45c480dd009a 0x13412d802b05ee))) (q (q (w 0x87c10e82b70342 0x32442a985fd09e6 0x1ca2036c0b30ad2 0xac29187f3161e) (w 0x10440de8d17014a 0x1b407480af034e 0x67c02680b30ad2 0x1b60cc821d056e)) (q (w 0x281423b80f501c9 0xee421a82b71122 0x1c402681a1116e 0x17642028575056e) (w 0x87c2b785530bfa 0x96c2ea85810056 0x6640cf806d1ad2 0x324404a879880db)))) (q (q (q (w 0x283427983f70932 0x25946c88aa30252 0x1b417080e90b26 0x87c0d08199033e) (w 0x16ec56c884c80db 0xc6c2c2841f07ce 0x68402688b70a42 0x174421a83b9042e)) (q (w 0x15542b88e010ade 0x21c3bf4071843e 0x15c4094807118f6 0x87c2aa856f0ba2) (w 0x85c6108c770372 0x2814045407180da 0xa1c21740ab801e 0xc8402088010167))) (q (q (w 0x165447680ab0022 0x2ca020c1b90bae 0x12ca055c5d71982 0x29f40558e011cc2) (w 0x3402a80610672 0x175c2ca88ed0082 0x6e458981a100e2 0x15c410b8c2118ee)) (q (w 0x96c10f806d0aaa 0x380402386c08083 0x31dc0dc82e104b2 0x11e020806d042e) (w 0x101c5aa83cb0115 0x2c4c61081a10596 0x6e410f85550ae2 0x3c036821718ee))))) (q (q (q (q (w 0x11c0cf82650016 0x2dd43f540478082 0x35fc51840559082 0x1b64da83ab131e) (w 0x1c6258804d0066 0xac01984b100d9 0x149c2a4406d809a 0x1be415b82bd0bee)) (q (w 0x3604320864713d6 0x434258834d1afe 0xac036804d0066 0x1d945708c6280db) (w 0xadc15e8e310ede 0x552055c10d054e 0x2ce3f587ed0876 0x2cc055898f054d))) (q (q (w 0x190444989290d86 0x1341a68d7f1b02 0x38443b140ab8962 0xb14302876c81bb) (w 0x261459f80dd07ea 0x35fc4da8d810c82 0x25a06ec9b50756 0x148204bcc8d13c2)) (q (w 0x7b447885711a12 0x27464640e98a72 0x4162a8808e81eb 0x15c2085c9e10475) (w 0x12a089c537053a 0x12400c89d70b5e 0x54015804d019e 0x8ec0b88261085e)))) (q (q (q (w 0x27844ef809d0692 0x87c10d82c9000a 0x15441e788cb0332 0x103458a8b89021a) (w 0x12c404783dd0b0a 0xcbc20385fd0666 0xd943b3401997b2 0x275c21780cf0b5e)) (q (w 0x14025c1710692 0x1494164805b197a 0x12a09ac4b10bfa 0x7f400289df00b2) (w 0x12e11285fd026a 0x12c09ac2a10055 0x434026825b05ea 0x10345c48b150656))) (q (q (w 0xcbc20383dd0b0a 0x6429c89f517b2 0x12c42fe8333011e 0x1d0406a87b48033) (w 0x2e2400c88de8097 0x1da41dc875e8033 0x2e2446f4155897a 0x21dc2438b6682af)) (q (w 0x56e2d781071132 0xafc0aa85e70d89 0x211c44584870266 0x2ab4339876702b6) (w 0x9c01641558bfa 0x54076842f0692 0x13412d8df902aa 0xccc19785fd02ae)))))) (q (q (q (q (q (w 0x16142c38b8917b2 0x2c54258801907ba 0xb607d8b3e8033 0x5340a4805702e5) (w 0x556281816c8293 0x55e39c829b0fc1 0x56e2c285d1085d 0x57603c82df02e1)) (q (w 0xe7a0b5c1331289 0x121c5df417d85da 0x35fc51a8d80830b 0x1d64093878e8327) (w 0x1f443f187db0fba 0xb1c0348d8083a3 0x27a406581710e32 0x2c04e89df13c2))) (q (q (w 0xe4c110830b0592 0xda40478527043e 0x66427e832d1abe 0xac00a84e70bfa) (w 0x145c76d899c80d3 0x21210ac71911e6 0x2fd44e385fb1d3e 0x7642738189042a)) (q (w 0xab417d408583aa 0x544da80850616 0x17f469583d30056 0x43400c806913ea) (w 0x26c469040858962 0x298c36186c912fa 0x316c28b82158bfa 0x1ec465808e843b)))) (q (q (q (w 0x56412489168467 0x121c03542738e5a 0x2c8408889170096 0x272a035c3bf04e6) (w 0x22f4117817908c2 0x149c53686f71292 0x874035836d0a3a 0x7540428c5b0a2e)) (q (w 0x1a469589f503b2 0x12c42fe80150056 0x1a62738019021a 0x5e40bd84610095) (w 0x149c53686f7117a 0x3ea035c36d0a3a 0x44455c804b090e 0x30fc62d83bf00d6))) (q (q (w 0x316c10a8c3e8097 0x12e25885fd0096 0x1ae4fa81ed0731 0x21625880f50095) (w 0x3892035c5fd00d5 0x1f4c39382bf0266 0x20e442b885111f6 0x1f943fe421d82fe)) (q (w 0x9ce24388770fc6 0x85610a815903fe 0x210c3ee86b10fed 0x87410a827b910a) (w 0x47476c817f0302 0x11d40428dcf0236 0x332c25880f510c2 0x1a403581d303aa))))) (q (q (q (q (w 0x17f425884e70ba2 0xe8428e406988ea 0x1ef2035c5fd075a 0x22f408088f509b6) (w 0x12fc36782cd187e 0xa6e1df8c3e842b 0x10d40428c5b042a 0x2ee2042c5d911fe)) (q (w 0x27dc0fe42a387ca 0x252401b822a858b 0xc2c0c484bb0d9e 0xacc0658171136a) (w 0xb1412f82ad150a 0x1ac62d85d9086a 0xf4c08281d90652 0x12c42fe81991a56))) (q (q (w 0xac00a8019021a 0x25fc5314037810a 0x30fc4da82c5984a 0x1c0a980cb02e2) (w 0x5400c810d0962 0x10d410a804a858f 0x4405282a30e5a 0xcb416380910092)) (q (w 0x1ea414e808f06da 0x86410d8c5b10c2 0x17f40f8821703e6 0x12625889f5002a) (w 0x34025cb550bb1 0xdc02482c91896 0x12c46878069010a 0x3ea01bc8df0bfa)))) (q (q (q (w 0x199447989510bbe 0x624053822b0e32 0x277c4f08171136a 0x7f417a806b0a4e) (w 0x17f41e981051a46 0x32c026802b021a 0xdc12e825b002a 0x1260ec84b10032)) (q (w 0x23cc4c2833f0a0d 0x7411587190cca 0xdb44da8189065a 0x5340b8829d011e) (w 0x7cc10c821b0f52 0x7640248199042e 0x134015810d0bfa 0x97412d80150196))) (q (q (w 0x762588019006e 0x1264ce8ed50a11 0x1240bc890d0b95 0x5c44da818906c6) (w 0xdb402d8527043e 0x66400289df13c2 0x34ac16485250a3e 0x32c019825b003a)) (q (w 0x12c42fe80150056 0x13412e8019021a 0xa0c42b401d806e 0x224c4a886c30bbe) (w 0x41c42340498c82 0x440d98a9a80d3 0x7b40fc808593ea 0x124293851f119e))))))) (q (q (q (q (q (q (w 0x9744e084b10bfa 0x12c400e80f5006e 0x7ce4ef814c8093 0x12625889b50091) (w 0x5c20fcc32705e9 0x8560aa818d0466 0x6408680cb0092 0x7e42fe825d03e6)) (q (w 0x13400e84b101ea 0x42c1644049806e 0xd544fa81ed0217 0x7402480ed03e7) (w 0x7625885fd006e 0x5407a81f30b1d 0x17f408540378bfa 0x7b41aa89f48093))) (q (q (w 0x10a407a858f0092 0x742c385850962 0x3d608b81fc8093 0x29c36789490455) (w 0x8544da81890ed2 0x163c02682f51bf2 0x3d404e89df13c2 0x4140ec85d700d6)) (q (w 0x107c2fe8d2b07a6 0x12c421480370196 0xac2c283e50032 0x43400e85870092) (w 0x6f4144858e80d7 0x16142148005013a 0x66400e85870092 0x26d40be409d80d6)))) (q (q (q (w 0x54c3d4817106da 0x29dc00881f10432 0x124035809d0592 0x10a41f280370196) (w 0x161c094858507ae 0x43425885fd003a 0x24025401d8032 0x23c29c89f509ea)) (q (w 0x742fe8d0f0226 0x6ac25140378962 0x1264a386eb0e7a 0x1b3c0178949188d) (w 0x316c0218093011a 0xf41a3841f0852 0x2401b8339154e 0x76412d825f0092))) (q (q (w 0x27d400c82c903fa 0x343c089808f0a72 0xac00a84b10bfa 0x263c0c9402f803a) (w 0xdac62a8037873e 0x109c215804305ea 0x304c2d583d7083e 0x14e44fa810d0b1e)) (q (w 0x44c0068339011e 0x32c2fe8d0f003a 0x76400a80190016 0xf6258802f03f6) (w 0xde25883d7006d 0xdc035c04b154d 0x13401982f502e2 0x7640fd8059007a))))) (q (q (q (q (w 0x32c4ef802b021a 0xce427b80150016 0x27d400c802f001a 0x343c089808f0a72) (w 0xde00e84b10bfa 0x12c55383d702f9 0x96c17a8171136a 0x32c4ef810d009a)) (q (w 0xce427b80150016 0x14e44fa8019001a 0x12c46878113011e 0x149402d836d003a) (w 0xde01785fd006e 0x1ac01b8e8711bd 0xbc006833909ee 0x23c29c89f50032))) (q (q (w 0x742fe8d0f0226 0x26bc2ec402f8962 0x163c19c85ab09ee 0xbc04b801910c2) (w 0x44c047853913ea 0x17f4258801d1a1e 0x27d401782a1006f 0x12c4089808f0a72)) (q (w 0x1f9a00ec5fd003a 0x1f3440288230d62 0x25c01b804d003a 0x7625885fd005e) (w 0x31e2017c5fd19b1 0xbc553842919da 0x2e8a017c1990bfa 0x26c403b827b048e)))) (q (q (q (w 0x1764273817b0c8a 0x10a40158aa70066 0xa2417380cf084a 0x13425885fd04b6) (w 0x74017819d0332 0x1bc0c640378032 0x2d8c0b681711272 0x1a040bc82110242)) (q (w 0x8b433488a90c8e 0xbd4036827b048e 0xcc00a810d0962 0x32c12d804d0056) (w 0x69c0db81b3002a 0x74017819904ba 0x1c2017c0370032 0x134086818d02aa))) (q (q (w 0xf602e814c806f 0x26c44ee85dd0ac1 0x191444a838b02c2 0xcc13d817b048e) (w 0x63411f89a70056 0x370c0a68063007a 0x17f40b881730242 0x5346004059809a)) (q (w 0x1e4039807f031a 0x2254123827a80c7 0x85c11c802b0066 0x18c02c82b70082) (w 0x12c400e810d0bfa 0x32c067825b009a 0xbc4cf81a504ba 0x2a9c21285d909ce)))))) (q (q (q (q (q (w 0xa2407680190852 0x16625880dc8083 0x10600e825b0082 0xa3202cc01d00b1) (w 0x1f8c43f806b86e6 0x1ac3b3406f9092 0x1ac43fa407180d2 0x1bc03888410fb6)) (q (w 0x742c283d712a6 0x10ba038c04d0962 0x115447f85811592 0x540dc80710b56) (w 0x1c602082870032 0x5cc0aa803d13cd 0x5c40f5814c80e7 0x24e203bc9e70476))) (q (q (w 0x24cc49789350d62 0x18c03b408d810e 0x375420f899e8127 0x6340468092812f) (w 0x13403181b900e6 0x9ec123897a80e7 0x269c0b882b70127 0xcc0048153006e)) (q (w 0x18c039802b037a 0x12c42fe8097034a 0xbc026801d021a 0x32c02c8041034e) (w 0xde12e801900e2 0xadc10f89970125 0x6f4019815302e2 0x17f403180730056)))) (q (q (q (w 0x612031c1a7009a 0x27c6398d2d057e 0x18c436874518da 0x1c406580371bf2) (w 0x12c400c810d00b2 0x104017804d04ba 0x279c638402f84b6 0x263c5a240378bfa)) (q (w 0x7443628d7f07e2 0x1dc39689b5097a 0xc2c08680cb18b6 0xe6410c80a513ce) (w 0x176435a83610bfa 0x1c60983d7083e 0xdc2c785870b56 0x740dd80090962))) (q (q (w 0x6fc00f80250032 0xb2020c199005e 0x1b2449189b1098a 0x12f461f8a2d0d86) (w 0xfb42628b7880c7 0x1c636489b1187e 0x1244401883b0ad5 0xfcc13d806f04e6)) (q (w 0x56420a8071097e 0x3b6410e872d00c6 0x10407c803b023a 0x103c1cc8219014a) (w 0x279c18584e70b82 0x1ad41b0834b0bfa 0x304c1eb841f0bb2 0xdc2c785ab000e))))) (q (q (q (q (w 0x7c01284b10052 0x6640dd81bf0012 0x7e00c801d005e 0x28b476f835b03fd) (w 0xee24381fe8053 0x1f4a014c02900de 0xee4014884f02ea 0xf5c00f89a70eaa)) (q (w 0xdc2c78c130b56 0x6fc0038009004a 0x7400c85fd0376 0x7e0cc802f0962) (w 0x316c2fe89a70051 0x18c01d879e804b 0x742588c5b004a 0xbc2c785ab10c2))) (q (q (w 0x56a012c4e70032 0x304c00380b91592 0x163c2d5802507ae 0x392012c019005e) (w 0x85c1cc802b1b8e 0x1fc1f48171056e 0x2c2401640298332 0x30fa014c029136a)) (q (w 0x248c4a88029149e 0x1b3c36186c50d12 0x2d5462d84bf145a 0x7408685fd086a) (w 0x161c43081a10962 0x9400c858f0b56 0xbc60980bd016a 0xb605e803c8053)))) (q (q (q (w 0x22a01bc3e900b1 0x55406580070016 0x2d40b8403d831a 0x22411c808d042e) (w 0xb408685fd00f2 0x1cb410e40418962 0x23fc01283b90826 0x8e410b821902de)) (q (w 0xae40168041007a 0x7408684b10bfa 0xbc2c785ab003e 0x7e01b80590032) (w 0x9201ec0b50195 0x107c10f85d90446 0x55405e8c130292 0x12c42fe818d18b6))) (q (q (w 0xbc2c785ab021a 0x5401e803700b2 0xa200fc019003e 0xefc01285d9083e) (w 0x7c4d38c5b187e 0x17f4430858f0b56 0x62200fc02f0032 0x1ed2012c18d02ba)) (q (w 0x259c01240299b4e 0x6401e801f021a 0x1cb401c8338804b 0x241dc8571075e) (w 0x272c0938756806f 0x22f4117817911ea 0x12f416686cf1292 0x12462d8387006e))))))))) (q (q (q (q (q (q (q (q (w 0xac0ec821903de 0x6840cc8609056a 0x37240144037936a 0x1b0c344897d0166) (w 0xa5425e82cd0d9e 0x15c41df818a8053 0xadc14a80290772 0x1d4c4da8aef006e)) (q (w 0x4342fe8e71004a 0x97c01784b1003a 0x9600c803d003e 0x2ae4516837303fd) (w 0x241c42440298962 0x15cc079815a806f 0x269c0048321063a 0xefc61f88df1dbe))) (q (q (w 0xee412f85fd0782 0x94090802918b6 0x7c017801d0032 0x540f48398804b) (w 0x17f40cc801f004a 0x2a7c217401f805e 0x9c46f80eb08aa 0x17f411e8ccb0116)) (q (w 0x251a012c015005e 0x2244a740278b7a 0x542fe823d1996 0x9612f802f004a) (w 0xb1461f8e7518f1 0x1ed43e38373090e 0x28b446f84b10bfa 0x44466c8c3e8053)))) (q (q (q (w 0x16f441f80d506e6 0x237c1668a2d0052 0xbc00f8025054a 0x316c2fe84b1003a) (w 0xec5844025805e 0x12fc36289510f3e 0x25541df8587086a 0x237c5168c3f193e)) (q (w 0xa942fe81d318f2 0x74258802518b6 0x298a012c01f005e 0x28b40ff848703ca) (w 0x316c2588c3f0f3e 0x17f466c82a48053 0x163c2c385ab0052 0x74017801f004a))) (q (q (w 0x164c46f401d8032 0x9600e801f8b1e 0x6642a18aa3132d 0xa600e810d0bfa) (w 0x24ac017c13300d1 0x33c3b3867303c2 0x265c15b81d30512 0xac2fe85f70ade)) (q (w 0x19cc03580548073 0x107c21380430ece 0x161419c81a507ae 0xac15b85eb0252) (w 0xb9c01c8541009a 0x15dc22085fd0052 0x74258810d0032 0xce45028ecc8083))))) (q (q (q (q (w 0xdac03640438bfa 0x12600a804d021a 0x124021851b1021 0xe42a08041034a) (w 0x17f41738015007a 0x742208019021a 0x9401484b10aee 0x77c50d81a4804b)) (q (w 0x43401480250b26 0x15dc00e84410032 0x91c5c840258962 0xcc3ae87670ce6) (w 0xb9c0154029809a 0x6642fe80290073 0x5407683548083 0x78430c81708093))) (q (q (w 0x1d9c33982470582 0x13401982b70eba 0x15341d6803900ab 0x17f402082b70bee) (w 0x15dc00e8441021a 0xf40cc80250962 0x168201cc0190092 0xe41ea8041883e)) (q (w 0x87c0d24039803a 0x193202cce311546 0xbc41a689c11afe 0x1be2031c4b1056e) (w 0xdc4631406b805e 0x210c4238c2514c6 0x236457588391082 0x1ac3238915121e)))) (q (q (q (w 0x5c4036406f8ece 0x540de803d02a6 0xe4c00c85fd0476 0x69403185f70442) (w 0x742208039021a 0x2aa036c4b10aee 0x88400c803d02e2 0x69401280630bee)) (q (w 0x742208039021a 0x1c6258802d0aee 0x22fc0998ed70ce5 0x43c2c0842f0676) (w 0x434258817102de 0x1cc16080b280e7 0x134016876700e2 0x17dc110806f0bea))) (q (q (w 0xe402c81a500c6 0x176c01285770882 0xb6258810d003a 0xb6016806d0511) (w 0x341401580550051 0xb40768287007a 0x69403185f70442 0x4342fe803900b2)) (q (w 0x15dc00e84410032 0x7400f80250962 0x96089846a803f 0xac014c0cf06a9) (w 0x4cc44c85f914d2 0x1d9c08385af077e 0x1346fc875d155a 0x236431f89ec805b)))))) (q (q (q (q (q (w 0x2f3c3c98d588073 0x26c434086c30ac6 0xf61df86451126 0xac01e80291141) (w 0xd2c0c384430072 0x1fec441874f0672 0x21d440e8867108e 0xb440f878b0fc2)) (q (w 0x14f44fa80491bf2 0x12c4012808f0a4e 0x212014c04d0bfa 0x14742c4821706fa) (w 0xca4625853b0bee 0x43446f825d0052 0x15dc220801f0032 0x662fe84b1003a))) (q (q (w 0xf545fb804100b1 0x1104086801f0032 0x662588577003a 0x742c984ff07a9) (w 0x7408b8018803b 0xe6c06384fc8033 0x17545aa84511cfe 0x134419185fd0bae)) (q (w 0x642bf81171a76 0xc6a00ec0190636 0x6469d801d03e2 0x7e18d8018803b) (w 0x148429c8a63187d 0x24a436182ab03b2 0xbb4320889306da 0x35fc4da85fd1382)))) (q (q (q (w 0xc6c62d8b410962 0x13400e80191a76 0xe0c290831a8053 0x5c410c822100fe) (w 0x2f405a802905d2 0x12c42fe82610016 0x7400c8d3b021a 0x14f418d4029809a)) (q (w 0x43401482eb0bee 0x2a8a014c0191a76 0x14ba016ce31043e 0x1d0a020c12102fe) (w 0x35470940558b62 0x2d043588c5480c7 0x74258879f03fe 0xb446f406d8052))) (q (q (w 0x1b400c8d3b021a 0x1be0168df880db 0xdb43b58489041d 0x16bc18d8b5d16d2) (w 0x43403785fd0892 0xe5c285869480e3 0xdb43b98489041e 0x1c418d8b5d16d2)) (q (w 0x434037802d0bfa 0x1a4086802d0ece 0x14ac086802d0962 0x1d42034c10d005a) (w 0x1cec3a087390d62 0x3a4531827a80df 0x1fb43fe802b090e 0xf2038c5fd0066))))) (q (q (q (q (w 0x298c22384430a62 0xf644986c318c6 0x138c3478bd10459 0x12fc1da84470886) (w 0x14e455a802b0772 0x21dc01e827b01d2 0x1e4c358878d10d6 0x4cc1318501040a)) (q (w 0x1b0c32286a30cce 0x23644498681179e 0x215c15f86f8807b 0x191c3618071007a) (w 0xc6c03788d91126 0x4cc2fe84b100d2 0xee406387dc807b 0x1f2038c4bd14c6))) (q (q (w 0x5ec06981791d7e 0x9342b24073917a 0x2f341da819709b6 0xefc0bd817901a6) (w 0x1cc01580e90fba 0x25f44d88951178e 0x1b243628689117a 0x121c03886cf0d86)) (q (w 0x1f543f187c90fb2 0xf43e987790f96 0x1a418d806f040a 0xec201ec5fd0962) (w 0x374c3078491091a 0x2d845e78b630396 0x191444986a30d02 0x34c0bd4071857e)))) (q (q (q (w 0x2d8c0e581970c16 0x79a039c20516c2 0x18043058bc90cc2 0x1404102817b01a6) (w 0x79c0d4897a80ef 0x5ec069860b0cc2 0x1cc34088af00ee 0x1ce15f8501040a)) (q (w 0x318c03bc4470461 0x200c3c0884305f2 0x1dc25f40799076 0x1e429c85710772) (w 0x1a04343897d121e 0x5ec0698073179e 0x28cc095812f00e2 0x1fac472883f108e))) (q (q (w 0x200c41d88490fa2 0x81401e88390f02 0x1a418d806f0a02 0x1b201ec5fd0962) (w 0x2454198406984ba 0x10bc0358df90676 0x113c2bf858312a6 0x1a4c04688ef0a7e)) (q (w 0x8e411d81b900d2 0x3a407684d10646 0x5418d81ed0bfa 0x34ec014806d007a) (w 0x1a600e84b10032 0x1ae076857f1a35 0x1fec034c2bf00d1 0x3a4035888b0fc2))))))) (q (q (q (q (q (q (w 0x17f425880150636 0x34ec00e8029007a 0x1d9a037c01900da 0x3a40358aad00d2) (w 0x17f425880150636 0x34ec00e8029007a 0x1bc348801900da 0x742bf8a38803b)) (q (w 0x7600c810d1a76 0xc8c2fe8b971349 0x6d2014c01d0032 0x2a8c46f403d8bfa) (w 0x4342fe82390a2a 0x1a633180190052 0x1a40e98d9111bd 0x1a600e86630052))) (q (q (w 0x270444986c307f9 0x1ae4da82fd1552 0x1ac470980d50f59 0x2d043cf81ff059a) (w 0x113a036c4b10536 0x5fc5f980c500f6 0xbd462d806d007e 0x434258806b04be)) (q (w 0x44014819909a2 0x198c00c8323007a 0xa461f8069003a 0x29ac46f403d8cc6) (w 0x134401e83910086 0x198c00c83230052 0x286c5af4029803a 0x4342c98aa314d6)))) (q (q (q (w 0x7400c84d10646 0x2f7201fc8df007b 0x2d040908689180a 0x382c3588bb10d9e) (w 0x3b7c62d824f090e 0x31543cf81ff187e 0xa601484b1007e 0xa4021c3230541)) (q (w 0x237a014c019003a 0x10e00c801d0086 0x17f427a803d0f45 0x740cc80190646) (w 0xa6014804300d3 0x96c17a857f0de1 0x7400c810d0332 0x258c35883a68087))) (q (q (w 0x1ac0178a5280d7 0x302c12d8df90ece 0x1ac25f402f8066 0x5ec3b388930d86) (w 0x129c0678df900db 0x74c27b828904b6 0x237c0198043005e 0x6400e83230962)) (q (w 0x1a401480150056 0x117429b804a805f 0x1ac443b404389ea 0x12ec72385af11ca) (w 0x224c361876700d6 0xa246fc80cf02f6 0x17f42b981d304b6 0xcc72680150962))))) (q (q (q (q (w 0xee402180290056 0xc8c268801d005e 0x13d446f40438032 0x237a034c01d0086) (w 0x14dc02180690096 0xc8c01783b9044e 0x30fa017c01909a2 0x3b52021cc55048e)) (q (w 0x1d4201dcc3f0076 0x1eda025c7c70b62 0x1b3c1f7405580aa 0x1ebc3bb848700fa) (w 0xec26680f70f6a 0x3154021804b00aa 0x54015803f0962 0x21d201dc02f0052))) (q (q (w 0x2bdc49e85f909ba 0xe2021c3bf048e 0x96c2f881570a4e 0x1d7445f80430afe) (w 0x37e4019810d0962 0xec01780150032 0xe601e80290056 0x15fc2eb8c9f1959)) (q (w 0xefc3ae403d8032 0x10e0198df900da 0x1b3c2fc8e470979 0x9ec12383bf12ea) (w 0x96c6fc8043019e 0xec0198039007a 0xa400a802b005e 0x237a014c01f0962)))) (q (q (q (w 0x6419185fd0856 0xbe014804d003a 0x7dc11c81d31241 0x66417d804d0bfa) (w 0x7400a830b1c06 0xce00c831b0052 0x64019803f0635 0xfa019c029009a)) (q (w 0x6418d8029009a 0xab458685208033 0x161c29385d7086a 0xadc17d8e430bca) (w 0x6642fe8b210616 0x30fc53186c512a2 0x74017801911be 0x121c00f8029009a))) (q (q (w 0xa14058802a803b 0x136c3ab87ab0886 0x4b41a1833d0d1a 0x1ee43de891b11b2) (w 0x5e40e08ab30eee 0x25f400e8edf11ea 0x298c36786c3117a 0x121c61f82cd077e)) (q (w 0xa40268033005e 0x7fa00ec01f0032 0x743cf401f809a 0xa402684b1003e) (w 0xa40268c5b0032 0x6408689188033 0x6412a8c5a803b 0xa670a8018803f)))))) (q (q (q (q (q (w 0x6413b895311bd 0x7fc1fa8b40805f 0x175c21a84bb0d8a 0x642cb801f04ae) (w 0x12c446f801d136a 0x1d6416787e28067 0x740198257131e 0x2d4474c401d8032)) (q (w 0x1fac39d875b01aa 0x237c00e85970f5a 0x7c00c84b1005e 0x166c659401d8052) (w 0x2d040ed86c4805f 0x10d43cf8c55156e 0x7c13588df0bae 0x43400e802f0052))) (q (q (w 0x95400c825704ee 0x7670080198032 0x2ca200fc2bf123d 0x2caa014c3e7009a) (w 0x26dc649402f86fe 0xefc3ee40338a7a 0xdfc608842c8073 0x641e183e1151a)) (q (w 0x12fc1de8de48077 0x12c459d403d8976 0x2d54489403f87c2 0x2e43be801111be) (w 0x27ec6dc8a2706fe 0x161418d82a70242 0xfc24085e30b0e 0x204442d84b107c2)))) (q (q (q (w 0x83201fc9511252 0x16d4408404386a2 0x1a62dd80288097 0x12ea035c2db0f69) (w 0xc1c18284bd0086 0x224c31d86810d86 0x252021c2bd0c82 0x64644406d93f6)) (q (w 0x642ff4007800e 0x1c654c82a880df 0x321a039c4b10fd1 0xe8c23b407792fa) (w 0x36f41f083d1181a 0x21dc167876a80f3 0x21607f802880ff 0x10c2044c9b714e5))) (q (q (w 0x14a4256408b91d6 0x23e45d8a8c811b 0x16e4037c06f0005 0x7600e80028127) (w 0x216c00c8cdb168d 0x12ba04bc3e11022 0xffc196832f166a 0xf8400c86290636)) (q (w 0xfc362409d812e 0x21dc25d803f85e6 0x27421a8421109a 0x204442d829f012e) (w 0x2ca424088df0b7a 0x16e4001827d0b7e 0xc2df8b29012a 0x36ba04bc27d0b72))))) (q (q (q (q (w 0x16e40018b6b16fe 0x2762de827d11be 0x7fc243837314dd 0x21dc21a83d707c2) (w 0x16e4001844d03be 0x16fc5948451012e 0x154c51685bd11be 0x2e4003409f84fa)) (q (w 0x324404f80a79826 0x16e400185bf1652 0x24c04fc27d053e 0x9f42df8b29109a) (w 0x27604e80938b7a 0xc4454581810135 0x28cc3f9409b8b7a 0xb443b829f0136))) (q (q (w 0x21342dc8003013a 0x16f413e88df012e 0x4cc57481fe8137 0x2ca400c809b0242) (w 0x16e4001827d0b7e 0xec18d409b812e 0x2ca41f08093014e 0xa7c2dc80030b7e)) (q (w 0x25c2de881104fa 0x2a3c19b8a2c8127 0x24c0ff848701aa 0xb443b809b059a) (w 0x16e4001884d013a 0x16f404b827d11be 0x25e1ab83fe8127 0x118c1b98a971459)))) (q (q (q (w 0xf5c25e86c31246 0x259443b8487012e 0x237c42683b90032 0x16fc59485b90006) (w 0x26e2de827d0126 0x6404d809f0bfd 0x16e400185bd109a 0x26e13e85bf1652)) (q (w 0x281404d807903fd 0x216c408809314d6 0x2ca400c85bd11be 0x16e4001827d0b7e) (w 0x127c01f84b680f3 0xde443b83c30902 0x216c21a8b550842 0x30fc2de83bf1022))) (q (q (w 0xf84053831b00f2 0x16e4001829f11be 0xfe13e85bf1652 0x1b4531836d14c9) (w 0x12bc01786eb0272 0xcec240832d130e 0x244c01d83ff0806 0xefc18d803f111a)) (q (w 0x30fc14f8019014e 0xf8440888df00f2 0xc13e85bf1652 0x29ac2de884d0b72) (w 0x9f42df8b2911be 0x13ba01fc5b90006 0x1e461f884d090e 0xfc4b2887703fe)))))))) (q (q (q (q (w 0x237c2dc80030b7a 0x33c709409384fa 0x6404983d7085a 0xfc4b2887703fe) (w 0x16e400185bf1652 0x30fc42683bf11be 0x24e2de827d00f2 0x7fc22a80630599)) (q (w 0x1e461f83bf007e 0x2ca446f8093109a 0x18e2de827d0b7e 0x139c1ea8d2711ed) (w 0x149c29d85190636 0x18c3cf8aa31c62 0x24c21a8b55109a 0xc2df8b29012a))) (q (q (w 0x1e461f829f0b72 0x204442d827d11be 0x2e3201fc03f0b7a 0x18e71883d507ca) (w 0x353a03cc15f1099 0x120455840938942 0x26e23f847906da 0xdb4361827f08ed)) (q (w 0x4840bc8ab91126 0x19c2fb409b8136 0x276355829880cf 0x16ca04fc1d9046d) (w 0x27472640a782d2 0x3c40778934813b 0xafc35b40ab809a 0x2ce24b873e8163)))) (q (w 0x2d6241848512bd 0x3165aa82dd0671 0xeda063c04d18c1 0x3763518315062e) (w 0x18d2072c59b12b5 0x74c9ad16aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1982578),(3,133605092409491),(10,14966702233),(11,58829979476015),(12,16309280983),(13,122060220588179),(14,132505580986482),(15,4612172457769041354800),(17,136901748514967),(18,9335137999664885547226),(19,819735405792378983),(20,14362820694),(21,1425454),(22,1139547611231649965),(23,8966176086146227085451),(24,65289927183396071137288342),(25,76473745663679569763844269),(26,786519),(27,1135035763588563019),(28,1080966171660525626),(29,73450914502215694894686402),(30,123323420671525002857349186),(31,483383),(32,66497856833785376866967579),(33,47688082829932397457944366957449158682),(34,4966629398),(35,1121528811051475117),(36,1004420926685913241),(37,1597555),(38,1581239),(39,297137347494716231541116469282),(40,15238852613418789494818),(41,12081004712),(42,819738701508124720),(44,76473745663674071198892200),(47,16107307089),(49,626472924476808984064419119286),(51,1139531665628430507),(52,14362820711),(53,981886985562406939),(54,1094496219915960474),(55,15973671026),(56,37783211921946417352228890),(57,1094495120403849351),(59,227056332529744),(60,83569729544279),(62,130869909619371662828232738),(63,1134992874849968189),(64,563003285842878523),(65,9150639005139001606187),(66,138553096585402),(68,589330793994077819657841393802),(69,65289927142860375888961686),(70,4612194984016132972636),(71,623996742166783320956839018631),(73,9335052420824390131869),(74,133605495619799),(75,999917878962176209),(76,9187559531378537586838),(77,999919527893147728),(78,9335137999664885563580),(79,96218408665131),(80,58034195410280065249935496),(81,31339772772399),(83,16617317561419301641822431885672923142),(85,968374535333167168),(87,136901748514982),(88,114857140314784724117102651),(89,14362542104),(90,117269494288334069109948482),(93,8634076146022420242579),(95,9150666046528579223649),(97,32989308469270),(98,75264598415569415199850690),(99,1753281),(100,157783878352922),(108,1121529362753675410),(109,62126769496111),(110,3481667),(112,14631485530),(113,123616354638624696568184866),(114,9335147007963584536757),(116,9335174015815440154793),(125,1135026965348057115),(128,62128917250118),(129,626471412470475264000929570863),(132,16913186940),(138,1099011914909606109),(140,12765709902292852555850),(145,7158178974346683531402),(148,16376553667),(154,1004409381813821486),(155,8855486616153982566550),(163,12885426231),(165,999919526887243932),(167,999899731583770721),(177,80273610948723),(179,121508719665298),(181,1558304301049856059),(203,14905419600110310195234),(214,2031858),(215,10846928735012546469894),(216,10847144912192706764806),(225,73148203422956718444920966),(226,13023964328121953173595),(227,1414189110826229786),(228,1012672734756945604285812719641),(230,79171683098711),(231,1414190210337841178),(235,616563056342643179739413627014),(237,1878069770197671995),(238,2170465435547780508135207559380998),(239,76473745663681218024734920),(255,14631223386),(259,122060287795286),(260,75264635282036515348824258),(261,10402529354),(263,3579082731499056349243),(276,11142342363015744405542),(282,120410953146515),(307,626466576841461225469494444112),(311,1121528814340014281),(312,517249969341432039186687935647780430217282),(314,76473745654669071034810576),(316,6510272592),(320,4612231007314721120316),(325,20267261987),(328,517249969260297448407461202620828797698114),(344,9335110971468977643707),(357,1982678),(358,12215058456),(361,68916852234211894783967389),(362,986394433816969373),(364,1292591923504832554),(380,1080983763846643793),(383,1121528812326477993),(385,102265051078683),(397,1917155),(402,1139547609620979900),(410,5050884559070496112407118083448967),(418,12027736550504451858438),(420,13423403142),(422,1053962172055650362),(428,68916963067816319242567830),(435,1121499123834757255),(443,12175328519691929477130),(448,122060623503573),(450,8634076146023963771018),(452,563008783803703313),(453,26391433527318),(458,1855545175393804336),(459,3579082731498519478331),(466,72544183090809514660061227),(468,1058470171944280203),(481,1094495670428688586),(490,1139547611231699154),(492,104580938887782971285930043),(501,1085496717511073962),(503,1585399022444314678),(508,8412557569709195894923),(509,999917323769503767),(511,999917878962176200),(512,436899747497435195),(513,1049460773465284818),(516,4442328080760855366390445851689094),(517,8966189596945109344395),(520,11678310537),(524,123314123386405015691821122),(525,1585320400987488281),(528,626472924476817990714052501698),(540,67103500542408130997485714),(541,8043645193034236928064),(543,58829979648026),(555,131953946189936),(564,1085463728873414795),(567,292766964282245137),(568,133055739748507),(574,9187573043827760636039),(583,8855405529915917942896),(585,123314123386407213708361757),(587,10201260056),(588,9335079443522806939842),(604,139104932995265),(609,13623672858),(610,13577366650333239771233),(611,1982691),(617,1094502817254269082),(628,10201489432),(632,13282196222757367775272),(638,131957033337000),(662,12323713192791696400464),(664,307042076882487431396084695084),(665,7383693401798483610300883088785451),(686,14362787943),(687,13578388967448719925321),(691,4169450602748791193647),(693,2434136767347830231678982132613144),(712,111232981865750740874043440),(721,76473598022154291630325941),(724,157244793290811),(725,1135043461982617780),(729,123314123386405014953541657),(731,238056548728879),(739,9335052420824926757018),(740,104580717454782197068726298),(742,1085496715900305582),(743,472934591091834927),(759,1950094376806309913),(768,14351864145614343323654),(770,58830046847002),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(779,64475265903537215234865257121279500322),(782,8670987650767372263578),(783,8744752048584893407279),(784,1121528813333381289),(796,76473745663672971284521112),(803,3514655),(804,12323506033797920153670),(807,508960090381279257),(808,14499591248083033849922),(809,3187015),(811,3186983),(812,76473450479738993235148974),(814,3350823),(819,3481903),(825,16644915306),(828,4612208495361817796634),(830,3350845),(831,1053898394005102639),(836,3547457),(837,14647165200672710262850),(839,14942313105852063088706),(840,16912449657),(841,124804368777350),(847,4169450606598088638534),(848,67103352950408151153991754),(849,3481935),(856,68725584175163),(862,199568944537692),(863,1085496717980950733),(867,73450656243292862095245459),(869,13577312604388663763017),(870,8191340772507713495179),(873,3383655),(877,118209782341767),(879,3481963),(880,1135039063197065312),(884,277331515939597768003812868140),(885,80273610948710),(888,1139544862318485724),(893,297140974714950986839901093940),(895,1080944184179867760),(896,121510666264714),(898,1116972981198831736),(899,1053922586415644778),(902,999917328870596758),(906,16913465468),(942,16644964464),(947,16644522042),(969,193520556793933),(970,626472924476876542457144828104),(971,7158178969948368552070),(975,16912924796),(976,819738705199775883),(985,1491059),(1044,68726658129949),(1072,133603750527158),(1076,2031845),(1094,1094495120471548102),(1095,783705507583754289),(1097,3383583),(1098,35738154827798),(1101,292766964349526058),(1103,157236270161942),(1106,35737886392342),(1107,1661884892717645871),(1108,3383599),(1110,2891798),(1115,1026940026280878283),(1116,1139543211641249949),(1118,3547423),(1119,16644784218),(1121,100617059246215),(1123,8929282590301354418349),(1124,1441214007528063023),(1130,1753209),(1131,2031830),(1132,19193880635),(1135,2031798),(1136,1360145915297792047),(1137,1094481374629412998),(1138,14630723674),(1142,14027382918),(1148,562985691509096490),(1150,1139543212648366288),(1151,136904768675993),(1152,9335137999664885547210),(1154,3121505),(1156,1121530463808848073),(1157,963850593868234838),(1159,3514721),(1161,1094495120471548039),(1165,53332421509149),(1169,3383643),(1170,4462655056206179551408873255616652),(1171,13356005721448725102683),(1172,3416379),(1174,707150362641645626),(1177,1134987379708313724),(1178,864771402066083904),(1179,80273610948704),(1180,837749804301860922),(1183,122060556427459),(1185,4169401060403775496218),(1187,819735405792378934),(1188,3547439),(1189,1071952930192605323),(1190,12885844032),(1192,3416445),(1199,14315123807345938333762),(1202,139104933011672),(1203,12953542829),(1205,122607828852871),(1213,292766964349526054),(1214,3383631),(1216,136905573965977),(1218,3416411),(1221,5369282586),(1222,1288149353081815104),(1224,837755299443515453),(1226,626472924476854024459007885506),(1232,26391433494550),(1233,68916963058801972490772634),(1234,1071957328373555342),(1235,75264524673627466696597649),(1237,102265051201563),(1238,2040037),(1240,3481969),(1242,138553096110173),(1247,94905289007684416478355482),(1249,292764765326270502),(1254,1441187618846343197),(1256,1360145915297783846),(1262,9298212957725321977899),(1268,62871226854311889036468360),(1269,3416427),(1271,238048294428714),(1272,122060489121946),(1276,190769294434330),(1277,1094495120404332698),(1279,999917328870596743),(1282,8892357580805304238225),(1284,436899747497377851),(1289,8966117539351138853014),(1291,133605831188693),(1292,8966135555399117086874),(1294,999917328870744214),(1296,139104932790485),(1297,8634076146574324023435),(1299,999919527894032538),(1301,157236001456153),(1302,15704965226),(1304,4027015194),(1306,1292566082363932698),(1307,3210003717241516040217),(1309,8634076146574324023500),(1310,1581117),(1313,1121515067826962569),(1318,14020646961053199835196),(1320,16107069552),(1321,53332220182554),(1323,157234122432534),(1324,12765709902292852490266),(1326,131957436268591),(1329,193521630584924),(1330,194069171617862),(1331,436897547735875654),(1333,136905506873557),(1334,1657386792527921249),(1335,3579082731499056414794),(1338,7784962898852928225354),(1341,7674696801314141225096),(1348,23689642006),(1349,12953264273),(1353,4169432588352093814832),(1354,873801144329126022),(1355,16175161566),(1361,1139547611231781084),(1362,614085362801592058547415859383),(1363,9298276039463033012434),(1365,10552501482747172421734),(1366,16644571200),(1367,4169450593402942357552),(1370,132506990764240),(1371,1585335794821455960),(1372,5369315354),(1373,4966629402),(1377,123617277192009961460531234),(1380,15637995654),(1393,1139544860908806301),(1397,19193618461),(1398,1878069771875745852),(1401,1139547611030003880),(1402,76472970648196653763477643),(1404,13577312604388730609711),(1409,9335079443521531822237),(1413,73148203422957272563351750),(1419,8191327264457341984921),(1422,1080969470195408960),(1424,12953297041),(1426,8966171584196203208917),(1427,4612208489316651565116),(1428,14362787926),(1430,8670969634721742938251),(1433,29059375130),(1434,76473450479736795956920521),(1435,1139543212648243401),(1440,12483739706),(1443,8412710713539151020189),(1447,1139544862318362829),(1450,9187505488733838868674),(1451,9187505488733100589209),(1452,136905372664009),(1453,7707909931336695836263705259753531),(1456,1441220604597854264),(1458,1139539913106481325),(1461,136905372663977),(1465,123616834470152191827386402),(1469,2343067),(1471,136905506881717),(1472,3579082731498653745226),(1475,1121529913046376658),(1482,58830046847035),(1484,139104932790453),(1485,1139547609687883957),(1493,57128644878783260614418486),(1498,14020088505352482938909),(1499,1558304301117038618),(1501,4169401060405855879227),(1502,14020088496554242351149),(1505,15089733922307694616582),(1506,1441220604597829685),(1507,14020966716625669070901),(1508,117269494144196338226946082),(1510,14942272563556993163270),(1511,1441187618846318617),(1512,122105197422654854925770786),(1513,819754099772031030),(1516,133605831155925),(1520,981904030141407378),(1524,1630361895557619754),(1526,53332220182602),(1532,8965959893017980616758),(1535,226505905635416),(1540,991328),(1544,106662762463366),(1546,14564253830),(1547,999917328870326406),(1549,1094498968963571893),(1551,73450582456316567458594962),(1553,1135039063399309484),(1554,183626025934922),(1558,2629787),(1561,72846451619420630209118346),(1563,999917328870326415),(1566,73146875099734884410867855),(1567,16107618416),(1575,14362869824),(1577,16107880560),(1578,12886392896),(1580,62128917250122),(1581,1491040),(1584,1753270),(1585,193521630584920),(1586,1080966175620202523),(1587,1585335794821431325),(1590,837768498281513018),(1603,183625623232592),(1608,16175194339),(1609,1139547611231781052),(1614,58830382391325),(1619,1139531114798727325),(1620,16980123835),(1624,8191345281055680061597),(1634,8191029988944757440598),(1639,15772401839),(1649,1080963972637270070),(1656,183625354706983),(1657,102265051635847),(1658,12482961466),(1662,14351864159359312551942),(1667,601696894284332870733365559360),(1675,12282093703),(1676,4612194984015663169596),(1694,1026923531660001448),(1699,1099011914909573335),(1701,4612194984015662907421),(1702,123615100178949695544115210),(1704,8670969634171383144587),(1705,68915671624569631903293594),(1706,1090000867967975594),(1707,8412557571358731853959),(1713,1058470170803429546),(1716,1135044011537268916),(1718,76171366630310925731004551),(1719,1094495120404078731),(1721,846779546028318867),(1725,14630674522),(1729,12483190842),(1730,15704416362),(1736,139104933011688),(1751,98967590600806),(1755,481935191867523119),(1756,8966144560948835467414),(1758,1094495120404390089),(1760,62128917282838),(1763,1441214007528095791),(1772,138555110088899),(1778,123315045737123898500644930),(1792,16175055023),(1793,12953297049),(1803,1360144818738954287),(1816,1139547611231649980),(1818,193528878473313),(1819,2891802),(1830,139104396075216),(1836,1067415241073893464),(1848,130304678666394),(1872,1121530462466654360),(1876,19193847833),(1879,76473745663672971553325268),(1882,626470506071704371203474423965),(1892,292766964282376209),(1893,1139543211641364653),(1896,942176),(1903,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa077cb551731 0xf840014007800e 0x3de2bb826481eb 0xa07cc5850005) (w 0x15f400140ff91c6 0x41e2c98002820b 0xa085c5990005 0xf94001410d87be)) (q (w 0x44612d8002821f 0xa089c5950005 0x974001411784be 0x4e64fd8002823b) (w 0xa0a4c577098d 0x2a9c001414d9432 0x556551800282a7 0x2c2a0abc2550005))) (q (q (w 0x285c00141598aee 0x576446800282b7 0xa0afc4210005 0x2dfc00141618f2a) (w 0x5b65ec800282d3 0xa0b7cc1f0005 0x95c00141739836 0x5f62bb8c3c82eb)) (q (w 0x11c20bfcbf90005 0x341c00141818aee 0x61e4898002830b 0xa0c5cd470005) (w 0x376400141939926 0x6862bb8d6c833b 0xa0d2cd910005 0x265400141a99ade)))) (q (q (q (w 0x6d626980028357 0xa0dbcdbd0005 0x15dc6aa41b99b72 0x6f671880028377) (w 0xb2a0dfc9650005 0x15dc0d641c18aee 0x72e31c8002835b 0xa0e1c5770385)) (q (w 0x1b1c00141d18816 0x79e2bb88c683cb 0xa04ac0950005 0xf0c00141ed964a) (w 0x7ce430800283df 0xa0fbceaf0005 0x4a400141f987aa 0x77e0ef80028253))) (q (q (w 0x35a208ac1150005 0x15dc06c41fd8aee 0x81623e800281b3 0xa106cb870005) (w 0xcc001402d805a 0xee01d80028067 0xa036c06d0005 0x64001405980b2)) (q (w 0xbe01780028033 0xa031c0630005 0x23c00142119426 0x8565358002811f) (w 0xa039c0730005 0x39400140c5818a 0x2762a9809c8007 0x3960d6801911ad))))) (q (q (q (q (w 0x168a10bc0f50709 0x68c2fb85f50a82 0x66e0cd8af28347 0x1ef210cc04d0f65) (w 0x1a0a10dc7c50b5e 0x41c46f421d95da 0xf342ba42218316 0x24da113c4f30447)) (q (w 0x2e40dc40eb81d6 0x237a05cc16f017a 0x1eec3d8816f96aa 0x8ae00c80f5144e) (w 0x8c61e080a50e35 0x1edc1188a650979 0xcec1ae806100b6 0x8ac0c3815d128e))) (q (q (w 0xce4240836d036e 0x53423c8139144e 0x45c07a80190f62 0x16e3dd831b0172) (w 0x8843e38a8918cd 0x32c423c87570242 0x3d400c8433019e 0x2e40ae87b7086a)) (q (w 0x354402d414d8f76 0x289c5aa8187128e 0x45c07a80190f62 0x12ea02dc7bb0172) (w 0x5fc0c384351c6e 0x54c02d81210286 0x12043dd80b901ea 0x2ccc1ac41b782b6)))) (q (q (q (w 0x6dc25d849d0d9e 0x5fc0c384350f6e 0x2e407a80190286 0x86a0dbc4810f76) (w 0x4840db405b80b6 0x8c4533405b80b6 0x22dc19c87b70742 0xd1c010843502da)) (q (w 0xcec0bf8073030e 0x11e40a6836d0286 0x1ec405c805b03de 0x16e07a80190f76) (w 0x1ec418d837902dd 0x7bc039c05b0f76 0x3054108414d830e 0x5344a380b70866))) (q (q (w 0x640f7847900ca 0x2dec036406581ea 0x12ec36788bd00e6 0x19424084350f6e) (w 0x1f1c47e83ee80db 0x224c4a886c3176a 0x148452b85270c82 0xbc0d487ab0eae)) (q (w 0x11cc05b89471aa2 0x33c0c380650902 0x1b404b84030422 0x112039c0f50032) (w 0xdb40ae80cf0676 0x6410880730272 0x1ce02d831b00da 0x32443e08dc10f6d)))))) (q (q (q (q (q (w 0x1b410880cf00e6 0x6402d80650902 0x1963de855d00b7 0x6ac0838b371211) (w 0x14a4526406d8a6a 0x254436489b1098a 0x1c2405840738d8a 0x2c64d68868812f)) (q (w 0x23fa05bc03f1681 0x2c419c414d89ea 0x5fe058849882df 0x57a0d5c0b116a9) (w 0x2c40b0415f8162 0x6de0588b4682c3 0x2c0a10dc0b116ad 0x2c469e42218162))) (q (q (w 0x8c60588d528457 0x6e2119c0b11aad 0x2c44d141b98162 0x8e60588af4846f) (w 0xfe20f2c0b103c9 0x2c4502423b8162 0x8fe0588266847b 0x75a12ac0b105a5)) (q (w 0x2c419a41d78162 0x166058805884af 0x31212dc0b11d69 0x2c404e40c58162) (w 0x3be05880ee813b 0x1b205cc0b10171 0x13462d406d8162 0x97656183048163)))) (q (q (q (w 0x67c119c233015d 0xc6418b8118833f 0x2de13e80b68233 0x83212fc5af101d) (w 0x16ec407420d821a 0x97c40e42638ffe 0xc540908aba84bf 0x33c0224265862e)) (q (w 0xc5c18a82650372 0xc5c5c0426584c6 0x2d3c0d542678632 0x9ae04a8107037e) (w 0x99418985af103a 0x1ae2131c263101e 0x994401811901ba 0x37640382631042))) (q (q (w 0x10d424381bf1041 0x201c1df8a6704ce 0x20544018317062a 0x37612f826501ba) (w 0x37606e85b5101d 0x6208cc4af1475 0x5e212fcc4f129a 0x3446a642638262)) (q (w 0x137c5f440d181ba 0x1ae435186df076e 0x29643f6426586e6 0xf5c55681f90ffa) (w 0x117c09982650b92 0x2534280831b0fe6 0x12ca132c37303c2 0xf6c0b742678032))))) (q (q (q (q (w 0x72e18d81ca84e7 0xad20b6c16d03ed 0x1e441641f785c2 0x9de2dd8aaa80f3) (w 0x28dc183829701c5 0x124c15e89cd179e 0x12e43c188590fe6 0x16ec438887701ba)) (q (w 0x12ec34083bd077e 0xa444986c318ce 0x12c40148cf50962 0xa41818a2a81c7) (w 0x1daa071c4b101c6 0x12c401480e30b76 0x38e2588029092e 0x12fc36788bd04ed))) (q (q (w 0x38e258802901c6 0x1e4c03bc0770d85 0x20fc42c85b30776 0x15c4438427781ba) (w 0x9dc5f68c590772 0x4c1b987470c1a 0x7a454a886f002a 0x8c411d8e710c3a)) (q (w 0x1e0c40885fd1b5e 0x944426883f0292 0x1d4492401381ba 0x6ac22684a505c6) (w 0x1bac0e985d903fa 0x1241b380af04b2 0x1dac00982511022 0x49c098812d0fb2)))) (q (q (q (w 0x1ecc258883f0266 0x4e09081c1035a 0x79200cca510031 0x2f46298c3f14a2) (w 0x1d625882168093 0x2f61b9853317d1 0x49e0bb826301a1 0x7720bbc0e70859)) (q (w 0x37430541d381ba 0x7f606e868a83bb 0x257a10bc0dd0d1d 0x374328423181ba) (w 0x94606e86008477 0x1bea12cc0dd04e1 0x3745e6427181ba 0x9ee06e8bc284ef))) (q (q (w 0x379213fc0dd0dd1 0x37467e428381ba 0xa3606e8530850b 0x1f2148c0dd0521) (w 0x3742d9407d81ba 0x14606e8050852b 0x106214bc0dd0ad5 0x37401e429981ba)) (q (w 0x10e06e8042807b 0x29a05ac0dd0169 0x44461f40a781ba 0x846258821081bb) (w 0x1c9a0c2c04d0309 0x318214dc7ed08de 0x42214ec7b30172 0x3d423c42a18962))))))) (q (q (q (q (q (q (w 0x2e608b80b88547 0x2aea152c5b510ed 0x20da07dc03701f6 0x7643b85bb003a) (w 0xab645385cf0ac9 0x73e16181cf0bc9 0x26a08fc21b023d 0x444013421b877e)) (q (w 0x9e37585b50dd6 0x318c49982bf00e5 0x207c21a81f9126e 0x6142dd85af040e) (w 0x1bfc0cc816303e6 0x155c2aa82010e0e 0x1bac00883210d26 0x61601389390bfa))) (q (q (w 0x16ec66280cf0715 0x13449a82470dd6 0x30cc2da86ff03e6 0x9c0c2802b0406) (w 0xc7c34981d90bfa 0x2822013c6eb0022 0x1bc4854185890e 0x9c37585bb0b6a)) (q (w 0x24fc250814a804f 0x2e6c25280ee80df 0xd4c02740ef85de 0xc1c1848c6304d2) (w 0x68a027c6810d86 0x9420a5c2ef0442 0x3bc6d74199825a 0x20443b588b90c42)))) (q (q (q (w 0x12c413385b5035a 0x12c413385b510ee 0x2adc24084890032 0x4c0bc40198976) (w 0x1b3c45e85b501df 0x12c413383b90032 0x99c2da80128033 0x6600c8a530962)) (q (w 0x641df801314a5 0x6625882670b6a 0x29c33e819505a1 0x34c2438485052a) (w 0xdbc3298230814f 0x25f41da83b3068a 0x92c05384bd0d86 0x34c07e8309060a))) (q (q (w 0x22f413188d902f6 0x246c22384430d12 0xa3453640a7877e 0x656126824b09e2) (w 0x15942b18213009d 0x43408195060e 0x1b5c0bc83451126 0x8ec24384610ca6)) (q (w 0x321c3c984bd0462 0x1b3c37b83b50766 0x111c22180a70d4e 0x16b42da8001877e) (w 0x21dc480886e814f 0xdb40cac14910e2 0x262c09881988347 0x111c05a8653068a))))) (q (q (q (q (w 0xecc64381a2816b 0x34c0bd86450d46 0x29c2da85fd016a 0x12c4133804d04be) (w 0x1e0c00c8487081e 0x2d625882670b6a 0x12f436788bd01dd 0x12c413385b5016a)) (q (w 0xdb41488194816b 0x11945db84670af2 0x49c320898512a2 0x4e2da85fd0026) (w 0x2b0c0cb8bbd1129 0x25444498681178e 0x4a077c17b0c82 0x99c026825f014e))) (q (q (w 0x110c25a840f0962 0x2d41dd8295088e 0x99c2da87830032 0x12c413387b30962) (w 0x12c413385b5107e 0x12c413385b510b2 0x10bc06080d88027 0x230c47f84551592)) (q (w 0x99c274801501da 0xed2009c0130962 0x1f2200cc64905f2 0x392053c7eb0266) (w 0x12c413387b30026 0x12c476882668027 0x39c07540138026 0x3061bd8236816b)))) (q (q (q (w 0x6fa075c31b02a5 0x4c219412788aa 0x6560098b1682a7 0x652073c0e7000d) (w 0x55204cc0ed0132 0x13451641958a76 0x66613b8bd0832f 0x1e20d1c0130965)) (q (w 0x4c39f80798b76 0x7a60f4802a8403 0x8e2101c0130381 0x44401442078286) (w 0x4c21e82139652 0x209a100c2030402 0x1e6009820100f2 0xf2100c2bb060d))) (q (q (w 0x1a043618bcf0c1e 0x225444982410486 0x88615f80d71d52 0x84e10180130425) (w 0x314a11bc15700a5 0x1b427381551cb2 0x72c42681a51d42 0x41c09480790026)) (q (w 0xcc18d41cb81ca 0x8dc016846d022a 0x3942fe81070396 0xce0ab8dae805b) (w 0x21643c182210269 0x1e442687d91022 0x22b420d41158b76 0x7ac23440d781ae)))))) (q (q (q (q (q (w 0x25ac20486eb031a 0x47440880e5008e 0xac07280e30406 0x21643c187d90442) (w 0x11e03c884d0426 0x11c62983bf01ad 0x4c08a8033109a 0x16ec01682a104be)) (q (w 0x4440d182030426 0x1cc631402d8406 0x4c0168c608067 0x2ca016c013018e) (w 0x1bfa016c02d0026 0x252c02940478092 0x7342fe8087134a 0x4c01485bb0dd6))) (q (q (w 0x230c101811d02ae 0xa401a802d002a 0x560098c610026 0x5463082030221) (w 0xe9411640138026 0x4c7004015845e 0xd60098cce805b 0x1ce3fd86b11115)) (q (w 0x159203cc013152d 0x12f2027c3bf009e 0xf2059c3bb0922 0xa4c30780c7852a) (w 0x1bb402740d78166 0x38e00985fe809f 0x13e3408201009d 0x21f2072c0350055)))) (q (q (q (w 0x304139411593a2 0x306009813d08f2 0x3ba01ec2990079 0x10dc25a8299042e) (w 0x120402140ef882e 0x1dbc632843915d6 0xefc3c3885f0092 0x1e1a024c0130136)) (q (w 0x67209ac18f0452 0x1f820c6c01300de 0x154c0124115822a 0x63e10e8304804b) (w 0x6763b38133117d 0x1dcc25082a311ad 0x4c09281211116 0x21dc2e389aa8347))) (q (q (w 0x48446a85af01ea 0x6743b381a30026 0x3c40a7419d835a 0x19620d1c1b90026) (w 0x14d437885f7020a 0x11bc11e8730820b 0x17dc08582b7156a 0xac40f85350de2)) (q (w 0x4542708be88397 0x199c0e586730106 0x2364320864513d6 0xac4238875012a) (w 0x20e46b80131c02 0x220c08ac2470559 0x72c36d802a8397 0x220c43a80bf077e))))) (q (q (q (q (w 0x20c05fc8550026 0x6b444588df11ae 0x23b2041c767033a 0xe6c5528089000a) (w 0x2cd4085857102de 0x173408286f10bee 0x25470085530a6a 0x5c41f40898026)) (q (w 0x235a00bc5af0ce6 0x380401580170112 0x5e0d688df0026 0x4c42686db029d) (w 0x16441df884c8113 0x4163ae85af048e 0x16bc08280890055 0x191444989b10d02))) (q (q (w 0x20c00b808982f2 0x237c46b819d0ece 0x8fa00bc0830d22 0x4c59a8e4d0772) (w 0x20c0e386728107 0x3d40bc86411252 0x3804015818d11ae 0x22405f40838026)) (q (w 0x42041c08311ae 0x1c52044c0131446 0x6740d687670106 0x86a00bc8df002e) (w 0x130c0f740838026 0x287421981b70676 0x176c03940bf99e6 0x76c3204073908e)))) (q (q (q (w 0x1f840398016820b 0xafc1408c0880e7 0x5c039876711ca 0x126c1bf80ea80e7) (w 0x3022075c7730e0a 0xa8c07880eb0346 0x3d40f281b90272 0x49446b80130242)) (q (w 0x1d9c03981ad0bb6 0xafc06140eb802e 0x6e405f8c168187 0x3d40c680c3019e) (w 0x4c38640bf8026 0x3ac05f88d68187 0x1cc00b81ad0ece 0x10c0bc401791be))) (q (q (w 0xfac1c084ae8087 0x2c0d4802f0872 0x2ab2005c01301ea 0xa2c03e4017802e) (w 0x24145ad402f9292 0x15ec05e4073897a 0x2f64c289eb02d6 0x1b9c05e864111b1)) (q (w 0x21645ca848303fa 0xef42ad85b51b0a 0x10fc6c240bd8776 0x946c180bd0266) (w 0xa92012c1490bb6 0x960128d830d62 0x6fc378831b02d9 0xa467a84010902)))))))) (q (q (q (q (q (q (q (w 0x2f6083812904d6 0x2fe5b5816918d9 0x2fc0d585371569 0xee43e68553134e) (w 0x14a05fc3c10e3a 0x3ae2aa82ff134e 0x1a044d082510c2d 0x224c271834312a2)) (q (w 0x42e0bd80450c82 0x30dc219802114f5 0x1ec1eb8171182e 0x11540d58a6f0196) (w 0x33c00386a1086a 0x484098812d0216 0x3ac015834d0c0a 0x2fc0ab87db06e6))) (q (q (w 0x1f341dc83c10e3a 0x121c3ec87790faa 0x21410a80950fc6 0x662003c013017a) (w 0xed403e81790686 0x8645e87790faa 0xe2438e823d01d5 0xac66781570fb6)) (q (w 0x25f44a88bc70042 0x1b3c36186c50d12 0x21410a8007097a 0x1f8c24387d90f9a) (w 0xb62003c013017a 0x277407d88d909be 0x21dc43f801d0056 0x1ac405e8079003b)))) (q (q (q (w 0x1e00b8025000e 0x9ac07040219af6 0x13cc0624025900a 0x154c55a85730a6e) (w 0x2f640283b900fb 0xbc4bd86a719e1 0x1f411e8724817f 0x2f405f8805048a)) (q (w 0xafc41d883f042a 0xac3e880251092 0x940428013199e 0x53422a8030817b) (w 0x1e0406b874101da 0x27bc36788f91076 0x78444d82430482 0x212415f802d0056))) (q (q (w 0x2f442087d1004a 0x21400380170042 0x5c0038021004a 0x1e0c123804e800f) (w 0x236444985b514a2 0x360c2e080e50043 0x227c1fd816a804b 0xc600988931246)) (q (w 0xd2c1a48a2102b1 0x318c21a8001052e 0x120c24280310d86 0x21641df8373072e) (w 0x17042da8a511b0a 0xe5a000c013081e 0xefc018c373090e 0x29446c2800110ee))))) (q (q (q (q (w 0x1b6c00b8d830b6a 0x4010802a8003 0x5c2e080251b06 0x66bd81c1000e) (w 0x25f436788bd0a59 0x1f72010c0130d86 0xe40728025822a 0x6ac0df40858fb2)) (q (w 0x205c44280bd832a 0x91c156804e817f 0x199c14580bf077e 0x236432288930d62) (w 0x25401a802b0b82 0x2060408108817f 0xac21a810318a5 0x2040838035037e))) (q (q (w 0x2fc01484010902 0x40038017010a 0x6cc2118288810b 0x1660df805903f2) (w 0x23425e84d90389 0x25402c87e3090e 0x942dd802b0052 0x1f643ee80390fb6)) (q (w 0x2ae2012c31b02ae 0x4cc01b8885077e 0x4cc4fc83d8806f 0xdc15f84871286) (w 0x4cc18d815700b2 0x19fa01bc095004a 0x1a8c00a864909c6 0xac46c86450cce)))) (q (q (q (w 0x6fa00ac025006e 0x54014808102da 0x5c042831b004a 0x39200ac001000e) (w 0x20fc17c8843022a 0x2d841368270804b 0x26c434085e10abe 0x1904322889312a2)) (q (w 0xde15f817b0042 0x27bc369850509c9 0x6bc34f86f70dda 0x196c275833d0d96) (w 0x45414281dd0462 0x4ac0978aaf049a 0x34c2af82968073 0x25f401b80210dda))) (q (q (w 0xd0c00c8101086a 0xe45184019881e 0x14a4248848d0032 0x16442482bf00e6) (w 0x1f4413e85c1012a 0xbe442181150056 0x210441f87811076 0x5c012831b02ae)) (q (w 0x1c000801501c2 0x1e35888568003 0x16ec0148095017a 0x20243e980170b6a) (w 0x560008839109a 0x9ac42b81050b51 0x1a441c88090fa6 0x1a00cc84d002e)))))) (q (q (q (q (q (w 0x91c6db400780b2 0x20e404a8006804b 0x94015806902ae 0x213c768801910a2) (w 0x213441c80150636 0x600b80010fa6 0x121c5dd40078f66 0x2f461f879f057e)) (q (w 0x2d040f98c61012a 0x5c003807903fe 0x10d404b40158002 0x121c52c820f1246) (w 0x4cc516801d06e6 0xc6c04a80631682 0xc200cc1ff18c2 0xfc516879f19c6))) (q (q (w 0x2d0418d809500c6 0x1c0ff8c610032 0x316c0008017002a 0x13cc13a40018002) (w 0x272003c17f08a2 0x26ac02140158cb2 0x6642c87830ed6 0x7624084a10b6a)) (q (w 0xadc4c8832504b5 0xc60a580f6804b 0x1dac4d58a3515d5 0x7842da80250062) (w 0xac0a480151b0a 0x1ca2012c0131c02 0x22e411189911d92 0x2dac5cc8daf0a86)))) (q (q (q (w 0x784012845109e6 0x5401585b51b0a 0x740098e010292 0x70400b8d83046a) (w 0xf6c22683fe802b 0x12543b5401d8026 0x11445ac40258032 0xa2420880a48063)) (q (w 0x30437580f102fa 0x5bc03d823d036e 0xafc0128ec90e52 0x16d46c2887703c2) (w 0x740b786bf046a 0xb401581490062 0x400a8d83002e 0x216401e8876802b))) (q (q (w 0x5600a81c0803b 0x6624084a10031 0x82018c19b01ed 0x12040db8a6308a2) (w 0xa4c0c74021877e 0x2645b987470b16 0x3041a584510506 0x9455780211a32)) (q (w 0xc443b82bf0a52 0x29441df878310b2 0x1b6c37583a91b0a 0x5c0a482350b6a) (w 0x8600a80011b06 0x298c097838d06ed 0x5e44708c250d3a 0x22a44be80510d9e))))) (q (q (q (q (w 0x91c027802f1126 0x21643c180210056 0x5c2e085b514a2 0x400a8d8308be) (w 0xc6a00ac04b0382 0x20a010c1f9006a 0xc6014802f81ea 0xb43ec87dd0b76)) (q (w 0x27a4521815c806b 0x3b424781d7010e 0xb40dc8a2701e2 0x28c201bc01301ea) (w 0xafc01b80398242 0x26c44283b900be 0x8408e802d0106 0x5c00a800101ea))) (q (q (w 0x400a80350026 0x161c09086788043 0xd600980f908f2 0xa462983bf04f1) (w 0x204a010c02d0042 0x358c24082bf1a32 0x1bc40b8933004e 0x3c18f87cd127e)) (q (w 0x841918009001a 0x860098001005a 0x289c07881d70bb1 0x4c07a81b9036a) (w 0x149c11383fe804f 0x4c25d85df086a 0x12044ff8088806f 0x224c4a886c3006e)))) (q (q (q (w 0x9c09081790c82 0x62c0fc85870fc6 0xf0438e807d0636 0x20c04d87dd0772) (w 0x1a400980f5023a 0x57c10440378fb2 0xf600980f5020e 0xa9c15582bf13b9)) (q (w 0xeda01fc03d00f2 0x127c19d81ef06da 0x123c12b84330087 0xfc024813d008e) (w 0x190432289290d46 0x20c013812102f2 0xdc07a811d042a 0x13cc0d2403f8026))) (q (q (w 0x1b400c81ed03be 0x90c07740198026 0x7842c3889b164e 0x154c648886f01f2) (w 0x12040db84f30ae6 0xee42dd878310b2 0xe423c4049857e 0x9e41de83bb0092)) (q (w 0x6da01cc013057e 0x9bc0b7404984de 0x154c024847b06f2 0x37c20e40498026) (w 0x1b3c00e827b0682 0x90c07789ef0d5a 0x12443781e11136 0xee43c188590242))))))) (q (q (q (q (q (q (w 0x16ec13c83bd0776 0xf5c0868a31057e 0x42415f80250072 0x9e41df8c530032) (w 0xfc01480370b76 0x78415f80708033 0x24cc2c381210902 0x20c0238c330e0e)) (q (w 0x4a44f8893f00de 0x34007831f0f9a 0x6419180090642 0x5400b80210056) (w 0x3b44004c0130002 0x202401e8068801b 0x78403e884e801f 0x190411e89290552))) (q (q (w 0x9c09081790536 0xafc404811d042a 0xb4015800f10ae 0x5c000800d109a) (w 0x213403480090fa6 0x74449b400f8012 0x27a00ac6db0aae 0x3c46088287010e)) (q (w 0x93c386872713de 0x12042f0801f0e22 0x1b840c580350b0e 0x3d442880150636) (w 0xf442b82bf023a 0x5600987d31012 0xac0138c2d1b8d 0xf442b82bf002a)))) (q (q (q (w 0x214440487d3023a 0x34426800f00d2 0x3600080170012 0x3400081490539) (w 0x560898980801f 0x6618d804d0539 0x760fc810f04c1 0x2c42438a3d1a31)) (q (w 0x65c3e380190f6a 0x7200cc04d0f82 0x237c63080190006 0xc6c02687bd0b6a) (w 0x2f43cf4003816e 0x1ec46718095030a 0x318402d88df0f6a 0x13405b87b70432))) (q (q (w 0x6601680038006 0xc6c026829d00d5 0x32446c401d816e 0x2dc00e829d0f6a) (w 0x65c00c802b03c2 0xc54b804d0636 0x1345a040038026 0xf8c0bb40038006)) (q (w 0x4c23d40198026 0x7e0098a26803b 0x1b32010c0131659 0x4c6a840258026) (w 0xde00981a0806b 0x288a01cc0130385 0x4c350403f8026 0x1260098136808f))))) (q (q (q (q (w 0x2ea00dc0130035 0x4c12b404b8026 0x166009808e809f 0x24a031c0130231) (w 0x4c151406b8026 0x1b60d9802a8027 0x242037c1f50055 0x8944474071844a)) (q (w 0x1ee6b9802a80e7 0x1042016c02d0055 0x48c015407d844a 0x216112808a8103) (w 0x252015c7970055 0x962043c0bd007a 0x115400c408b84fe 0x243c71a81548033))) (q (q (w 0x371c2b386870a4e 0x6f430f8192811b 0x9aa046c08d056e 0xc00b408f807a) (w 0x24e12c84ba8123 0xf1c1e2890f12a2 0x158454986f50dde 0x1c241ca8092812f)) (q (w 0x2f840df40938d86 0xc00787ac8133 0x194000409b816e 0x27605b80030f5a) (w 0x3204fc0031299 0x26e04d809f0006 0x27e00187e7010d 0x1ff40c2802f0fd5)))) (q (q (q (w 0x5c13c8029013e 0x1f243fb87ed163a 0x274006809b0006 0x1faa00bc0030136) (w 0xc400180a7087e 0x1fb43fa8b1d04f2 0x5c001800d0fee 0x38a00bc09b013a)) (q (w 0xc4c6402f94ba 0x26e01680168063 0x34000800f00c9 0xa22000c0b70006) (w 0x3622a814d010a 0x1fcc2dd802901da 0x2dc00180010f5a 0x3e048809b002e))) (q (q (w 0x2ac027804302a5 0xa607a813d126a 0x5144df800b0fe9 0x24a435180290eb6) (w 0x4840bc86410c8a 0x47410a87c9004e 0x23c3fe80b70f5a 0xc00b87f30b6a)) (q (w 0x2e048809b0002 0xeec1de84430115 0x254436184bb039e 0x99424381851252) (w 0x29c3f586411126 0x23c3fe800b0062 0x170400b855b0b6a 0x1cec3f687ef0f92)))))) (q (q (q (q (q (w 0x26c00087f3001e 0x1fcc03480030122 0x31a000c0030002 0x2640fc400b8166) (w 0x2dc00487b0801f 0x440480030fce 0x2001c29f0003 0x32a4000400985aa)) (q (w 0x9e0f88000802f 0x2014c1fb0001 0x50c000403181fe 0x1a60a080008087) (w 0x2042c13f0001 0xabc000408b8566 0x26e09d80008123 0x204ec2d70001))) (q (q (w 0xb8c000409f856a 0x29e0888000814b 0x2055c1e90001 0x45c000406f80de) (w 0x2ce17080008163 0x24b205bc2df0001 0x8400040038006 0x2ee15880008043)) (q (w 0x205ecb650001 0x9400040bf9756 0x3060ba8000804b 0x2062cca70001) (w 0xd400040c78456 0x1ee03d8000806b 0x2064c9670001 0x20400040cb83ce)))) (q (q (q (w 0x12e02580008103 0x206fc2550001 0xd9c00040e188ae 0x2be057800081c7) (w 0x2011c0230001 0x3b2c00040eb95c6 0xae015800081df 0x207bc19f0001)) (q (w 0x1ac00040f98466 0x3ee0fb800080d7 0x206ec0dd0001 0x12840334001840e) (w 0x1d2033c0a500d6 0x3940378c610116 0x164008406b8f66 0x237a008c0f50172))) (q (q (w 0xf63d98c61007a 0x442d5815b007d 0x460b9818b01ea 0x7c01fc0910615) (w 0x47a004c00900c6 0x5bc0b2815d06ba 0x3cc0b380630356 0x6e4009801f000a)) (q (w 0x4e07a809f00ea 0x28b43f9807f0065 0x10d462d85bd0f3e 0x2140218031030e) (w 0x4410680090026 0x37402d80f50172 0x1ac3d980e50636 0x29a004cc61007a))))) (q (q (q (q (w 0x7e0048011835a 0x14a019c06d015d 0x2ac07c802b04a6 0xf6004801f0066) (w 0x3ec15b8d4b10ed 0x10c0404059813e 0x16d46c2876b00b2 0x3840728023018e)) (q (w 0x7c01e803301be 0x240538ed10012 0x17bc21d4009805a 0xdcc53786cf017e) (w 0x28b40ff82cd18c6 0x6fc07582b7086a 0x3740938095037a 0x7e405883d70132))) (q (q (w 0x39418d87b3020e 0x7e00488df002e 0xefc24380770979 0x30fc516879f03fe) (w 0x316c004801f01ca 0x46008801f805a 0xae05580f90055 0xf602980b300f5)) (q (w 0xefc1b9820b01f5 0x16d46c2883f1b5e 0xf401580e101ca 0x118a015c0330336) (w 0x1b0c49389230af6 0xdcc2438a630d7a 0x16d46c2883f10ee 0x39400480e10056)))) (q (q (q (w 0x3b44016801f0022 0x312004c01f014e 0x75427e401180ce 0x1a402186ea803f) (w 0xb62438bfe8057 0xce0c881350ef5 0xf61bf80290375 0x308a02cc1d3045d)) (q (w 0xa401e809f043e 0x2532010c0210086 0x3a40004029809a 0x6ac510804f02c6) (w 0x600d81490176 0x2f429e87010375 0x6c0b180f9004e 0xe60118038804f))) (q (q (w 0x6c0008027000a 0xde406540018f66 0xdc02485d30356 0x38c07b80f901e2) (w 0x1600d802102c6 0x3c401b80490ba9 0x1401c80e301ee 0x6b43d980010036)) (q (w 0x6004802f0382 0x1c2002c02f0011 0x7407c802180c2 0x62400380fb0152) (w 0x8bc008823d03b2 0x69c03e80d907b6 0x6c02680af0186 0x9e0118009001a))))))))) (q (q (q (q (q (q (w 0x2a400e8d170041 0x4411e8189000e 0x3406180d907b6 0x19a4323817b019e) (w 0x70400d804d004e 0x91439480af00fa 0x1ecc00080290b6a 0x15c05040078012)) (q (w 0x3b4375809b00ba 0x3e200ec04d01e2 0x3640c0802b01de 0x1f4003801d0186) (w 0x16d41228729015e 0x401481c10036 0x5e2003c0090f66 0x1dac32384bb02a2))) (q (q (w 0x25ec008866901fa 0x3644d0822d1386 0x1d1c05780c3034e 0x16dc3678023001a) (w 0x16d400d884d000e 0x1ecc00080290382 0x35c12e40078012 0x4600582410486)) (q (w 0x6e18481c9060d 0x1a04361800b0022 0x3b40bd87471126 0x7642c8783019e) (w 0x8634086c30021 0x3440d881e3045d 0x162011c0d30cba 0x90c5e486570362)))) (q (q (q (w 0x9c1498bc4804f 0x8c00586cf0d12 0x5ec05680d30486 0x22a4010889302f2) (w 0x1a0400d40238042 0x16dc367800b00a2 0x7400687470046 0x1e0c42c8877109a)) (q (w 0x9f40e08d850b6a 0x24003802900f2 0xb2000c0010f66 0xedc023897d086a) (w 0x40d6400786e6 0x133457c885e8003 0x21c630400d8996 0x4053401b8002))) (q (q (w 0x7446f801b003b 0xb34028800a8037 0x1a04123879f18b6 0x344648687121e) (w 0x1a1445489b10066 0x6c62a88c90d02 0x2e00080dd0012 0x316c3de8ce30559)) (q (w 0x406e82470146 0x2e0058c550012 0x1edc39b80110f8d 0x2164010400d8f72) (w 0x16f43cf8c5b059a 0x1a04361828b001a 0x5ec32288930cce 0x1e4005400d914a))))) (q (q (q (q (w 0x23402a400b803a 0x404780dd048e 0x12c3d040118012 0x237a00dc1b900ea) (w 0x32008cc550022 0x2682006c28f01aa 0x11444984e30042 0x29d40a9402182f6)) (q (w 0x1c023833b086a 0x121c1b98021019e 0x1ee402d87bd03fe 0x316c166800d0eee) (w 0x40048a2d0f3e 0x318462a800b0022 0x20c4264007803a 0x3600b80068017))) (q (q (w 0x1e406e85bd0015 0x193a005c00101ea 0x1e7c0ff8c5b090e 0x1e406e800d009a) (w 0xb340058001000e 0x3b7a005c007009a 0x92404e830f0306 0x338c48d82ad0eae)) (q (w 0x1ef402d87b70f6a 0x374004804d0016 0x3184000800700f2 0x6a005c007009a) (w 0x1daa008c04d007e 0xe244148edf1642 0x1e7c0ff8c5b0b7a 0x40068011009a)))) (q (q (q (w 0x3184003800b032e 0x1d5a008c007009a 0xe244148edf1642 0x1943da401b809a) (w 0x1efc3db804d0036 0x3402680110f8e 0x1e0058001000e 0x33c05a84811b81)) (q (w 0x84406e803b006a 0x4003845501ea 0x361b4801e8017 0x7403c800b18c1) (w 0x2e00080a711be 0x37400480db028d 0x338c08a40118002 0x316c00887ad0f7a))) (q (q (w 0x74004800101ba 0x36c06e401180f2 0x58200dc0090002 0x1c0fc81bf08b2) (w 0xe74257401f8002 0x640188089004a 0x834003820501ea 0x8e63080218002)) (q (w 0xc01881a90025 0x1c10280190042 0x418d820d08be 0xc6c002801f18c2) (w 0x49c00740038022 0x1600380010162 0x1daa007c01b18a9 0x10476f4013993a)))))) (q (q (q (q (w 0x404a83890c0a 0x2dc0ff8487000e 0x16f46d780130033 0x28b462d81ff0f3e) (w 0x40608007029a 0x4418d800f000a 0x385a007cc610006 0x25c27580931152)) (q (w 0x91c3e384870a52 0x170400087c1000a 0x1ef400487b50f72 0x6464e87568027) (w 0x5345e98c610f6a 0x4c00287c718c2 0x1edc3df831b0182 0x1c001800f0f5a))) (q (q (w 0x7446f80010022 0x8a002c0170007 0x1402680071c06 0x237c001800b0636) (w 0xa005c003009a 0x1ca007c0071516 0x26c43618565097a 0x33c0bd86451126)) (q (w 0x334273800d0236 0x39c06e88ff02d2 0x380c02f800908aa 0x40018007002a) (w 0x1c70189b518c2 0x2c0028003009a 0x3c001804d11be 0x14c0a68c60800b)))) (q (w 0x13400380c10192 0x237c0008003000a 0x1ec2000c003009a 0x42da85bd014e) (w 0x11022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h7 h15 h16 h39 h59 h79 h88 h89 h92 h95 h112 h115 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u25 := (R u89 Z1235 89)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u89 (R u82 (R u65 Z864 65) 82) 89)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4082,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1074 u81 81),(R u98 Z2152 98),Z3317⟩,⟨⟨(R Z295 u66 66),Z4162,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u59 Z1350 59),Z2329,Z3614⟩,⟨Z585,Z1617,Z2700,Z3860⟩,⟨Z815,(R Z1899 u103 103),(R u89 Z2948 89),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),Z2198,Z3375⟩,⟨(R Z400 u88 88),Z1455,Z2365,Z3682⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),(R Z2750 u125 125),Z3905⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3007,Z4029⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,Z1184,Z2235,Z3462⟩,⟨(R u89 (R u65 Z452 65) 89),Z1507,Z2499,Z3756⟩,⟨Z663,(R u39 Z1764 39),Z2793,Z3930⟩,⟨Z970,(R u39 Z2020 39),Z3071,Z4046⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u89 (R Z1282 u81 81) 89),Z2285,Z3524⟩,⟨(R u15 Z531 15),Z1535,(R u59 Z2609 59),Z3808⟩,⟨Z711,(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨Z1038,Z2102,(R (R Z3199 u61 61) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1081 18),(R u98 Z2160 98),Z3323⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2333,Z3619⟩,⟨Z596,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R (R Z826 u79 79) u112 112),Z1905,Z2966,Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1151 u31 31) u55 55),Z2209,Z3399⟩,⟨(R Z404 u88 88),(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3697⟩,⟨Z628,(R u98 Z1731 98),Z2755,(R Z3912 u115 115)⟩,⟨Z924,(R u98 Z1948 98),Z3016,Z4033⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,Z2242,Z3467⟩,⟨Z498,Z1513,(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨(R Z667 u79 79),(R (R Z1795 u103 103) u115 115),Z2800,Z3935⟩,⟨(R u18 Z974 18),Z2031,(R u59 Z3080 59),Z4050⟩⟩,⟨⟨⟨Z244,Z4150,Z244,Z244⟩,(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3542⟩,⟨Z546,Z1540,Z2652,Z3816⟩,⟨Z718,(R u98 Z1841 98),Z2891,Z3954⟩,⟨Z1051,Z2114,Z3220,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4092 u115 115),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u18 Z1093 18),(R u59 Z2173 59),Z3331⟩,⟨(R (R Z352 u79 79) u103 103),Z1401,Z2343,Z3635⟩,⟨Z606,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z2730,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1917 34),Z2990,Z4018⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4120,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1167,(R Z2221 u123 123),Z3439⟩,⟨(R u1 Z424 1),Z1481,(R u127 Z2420 127),Z3726⟩,⟨(R u15 Z633 15),(R u98 Z1737 98),Z2778,Z3916⟩,⟨Z941,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u59 Z3024 59) 63),Z4037⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4137 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u89 Z1262 89),Z2257,Z3493⟩,⟨(R u15 Z513 15),Z1525,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z681,(R u34 Z1810 34),Z2805,Z3939⟩,⟨(R u82 Z999 82),(R (R Z2059 u103 103) u112 112),Z3111,Z4055⟩⟩,⟨⟨⟨Z276,(R Z4154 u115 115),Z276,Z276⟩,(R u18 Z1306 18),Z2309,Z3589⟩,⟨Z558,Z1546,Z2671,Z3829⟩,⟨Z722,(R u39 Z1855 39),(R (R Z2909 u88 88) u128 128),Z3958⟩,⟨Z1058,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R u59 Z2186 59),Z3341⟩,⟨Z386,Z1412,Z2361,Z3642⟩,⟨(R Z614 u92 92),(R u34 (R u1 Z1668 1) 34),Z2742,Z3900⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),Z2997,Z4024⟩⟩,⟨⟨⟨Z174,(R Z4124 u112 112),Z174,Z174⟩,(R (R Z1177 u88 88) u95 95),Z2228,Z3451⟩,⟨(R u89 (R u65 Z446 65) 89),Z1501,(R (R Z2457 u16 16) u47 47),Z3738⟩,⟨Z651,(R u98 (R Z1745 u66 66) 98),Z2783,Z3924⟩,⟨Z960,Z2011,(R u63 (R u59 Z3031 59) 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4141 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u89 Z1273 89),Z2269,Z3500⟩,⟨(R u15 Z524 15),Z1530,(R u59 Z2596 59),Z3800⟩,⟨Z698,(R u98 Z1827 98),(R (R Z2855 u103 103) u115 115),Z3945⟩,⟨Z1023,Z2088,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4059 u115 115)⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,(R u82 Z1331 82),(R Z2325 u125 125),Z3596⟩,⟨Z565,Z1550,Z2693,Z3842⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z1886,(R u59 Z2915 59),Z3985⟩,⟨Z1065,(R u34 Z2137 34),(R Z3228 u125 125),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4083,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1075 u81 81),(R u98 Z2154 98),Z3318⟩,⟨⟨(R Z296 u66 66),Z4163,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u59 Z1351 59),Z2330,Z3615⟩,⟨(R Z588 u16 16),(R (R Z1628 u31 31) u64 64),Z2710,Z3861⟩,⟨Z817,(R Z1900 u103 103),(R u89 Z2958 89),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1126 u88 88),Z2200,Z3378⟩,⟨Z401,(R (R Z1468 u25 25) u31 31),Z2374,Z3684⟩,⟨(R u15 Z620 15),(R u98 (R u65 Z1695 65) 98),(R Z2751 u125 125),Z3907⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3010,Z4030⟩⟩,⟨⟨⟨Z186,Z4129,Z186,Z186⟩,Z1187,Z2236,Z3463⟩,⟨Z459,Z1509,Z2512,Z3758⟩,⟨Z664,(R u39 Z1765 39),Z2794,(R Z3931 u112 112)⟩,⟨(R u18 Z971 18),(R u39 Z2021 39),(R u59 Z3074 59),Z4047⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4147,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u89 (R Z1285 u81 81) 89),(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨Z536,Z1536,(R u59 Z2614 59),Z3809⟩,⟨Z712,(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64),Z3951⟩,⟨Z1039,Z2103,(R (R Z3200 u61 61) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4089,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u98 Z2161 98),Z3325⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4167,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1395,Z2339,Z3620⟩,⟨Z598,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1906 34),Z2972,Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2217 u123 123),Z3422⟩,⟨(R Z405 u88 88),(R (R (R Z1473 u25 25) u31 31) u61 61),(R Z2378 u112 112),Z3703⟩,⟨(R u15 Z630 15),(R u98 Z1732 98),Z2762,Z3913⟩,⟨Z935,(R u98 Z1949 98),Z3017,Z4034⟩⟩,⟨⟨⟨Z194,(R Z4134 u112 112),Z194,Z194⟩,Z1197,Z2247,Z3488⟩,⟨(R Z509 u66 66),Z1514,(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨(R Z668 u79 79),Z1799,Z2801,Z3936⟩,⟨(R u18 Z981 18),Z2053,(R u59 Z3081 59),Z4051⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4151,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1302 18),Z2303,Z3543⟩,⟨Z547,Z1541,Z2653,Z3823⟩,⟨Z719,Z1850,Z2897,(R Z3955 u115 115)⟩,⟨Z1052,Z2115,Z3221,Z4069⟩⟩⟩,⟨⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u18 Z1094 18),(R u59 Z2178 59),Z3335⟩,⟨Z353,Z1406,Z2344,Z3637⟩,⟨Z609,Z1659,Z2732,Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z2992,Z4019⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4121,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1168,(R Z2222 u123 123),Z3441⟩,⟨(R u65 Z437 65),(R u89 Z1490 89),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3729⟩,⟨(R u15 Z634 15),(R u98 Z1739 98),Z2779,Z3917⟩,⟨Z948,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u63 (R u59 Z3025 59) 63),Z4039⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4138 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u89 Z1264 89),Z2258,Z3495⟩,⟨(R u15 Z517 15),Z1527,(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨(R Z694 u16 16),(R u34 Z1813 34),(R u127 Z2834 127),Z3941⟩,⟨(R u82 Z1000 82),(R (R Z2061 u103 103) u112 112),(R (R Z3118 u123 123) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z281,(R Z4155 u115 115),Z281,Z281⟩,(R u89 (R u82 Z1319 82) 89),Z2311,Z3591⟩,⟨(R Z559 u79 79),Z1547,Z2690,Z3830⟩,⟨Z723,(R u39 Z1866 39),(R (R Z2910 u88 88) u128 128),Z3959⟩,⟨Z1059,(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128),(R Z4073 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u59 Z2190 59),Z3351⟩,⟨Z388,Z1413,Z2362,Z3665⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1669 1) 34),Z2745,Z3901⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2998,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z176,Z4125,Z176,Z176⟩,(R (R Z1179 u88 88) u95 95),Z2229,Z3452⟩,⟨(R u65 Z447 65),Z1502,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3739⟩,⟨Z652,Z1746,Z2787,Z3925⟩,⟨(R (R Z965 u81 81) u115 115),(R u39 Z2013 39),(R u63 (R u59 Z3035 59) 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4142 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u89 Z1274 89),(R Z2271 u112 112),Z3505⟩,⟨(R u15 Z525 15),Z1532,(R u59 Z2602 59),Z3801⟩,⟨Z700,(R u98 Z1828 98),Z2859,Z3946⟩,⟨Z1025,Z2091,Z3177,Z4060⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,(R u82 Z1332 82),(R Z2326 u125 125),Z3602⟩,⟨Z574,Z1551,(R Z2694 u115 115),Z3848⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z1887,(R u59 Z2926 59),Z3987⟩,⟨Z1069,(R u98 Z2145 98),(R Z3229 u128 128),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,(R u98 Z2157 98),Z3319⟩,⟨⟨(R Z298 u66 66),Z4164,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u59 Z1361 59),Z2331,Z3617⟩,⟨(R Z591 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2719,Z3866⟩,⟨Z820,(R Z1901 u103 103),(R (R Z2959 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2203,Z3395⟩,⟨(R Z402 u88 88),(R (R (R Z1469 u25 25) u31 31) u61 61),Z2375,Z3686⟩,⟨(R u15 Z621 15),(R u34 (R Z1729 u2 2) 34),(R Z2752 u125 125),Z3908⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1943 98),Z3013,Z4031⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4130,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1190,Z2240,Z3464⟩,⟨Z486,Z1510,(R (R Z2537 u81 81) u115 115),Z3759⟩,⟨(R Z665 u79 79),Z1770,Z2795,Z3933⟩,⟨(R u18 Z972 18),Z2025,(R u59 Z3075 59),Z4048⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4148,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u89 (R Z1286 u81 81) 89),(R (R Z2299 u47 47) u61 61),Z3538⟩,⟨Z541,Z1538,(R Z2617 u55 55),Z3810⟩,⟨Z713,(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨Z1044,Z2106,(R (R Z3201 u61 61) u64 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1088 18),(R u98 Z2163 98),Z3327⟩,⟨(R (R Z350 u79 79) u103 103),Z1399,Z2341,Z3632⟩,⟨Z600,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1910 34),Z2978,Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4118 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2219 u123 123),Z3427⟩,⟨(R u1 Z417 1),(R u89 Z1478 89),(R Z2379 u112 112),Z3724⟩,⟨(R u15 Z631 15),(R u98 Z1735 98),Z2768,Z3914⟩,⟨Z936,(R u98 Z1950 98),(R u63 (R u59 Z3019 59) 63),Z4035⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4135 u112 112) u115 115),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1200,Z2252,Z3489⟩,⟨(R Z510 u66 66),Z1515,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R Z670 u79 79),(R u34 Z1801 34),Z2802,Z3937⟩,⟨(R u18 Z984 18),Z2056,Z3091,Z4052⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4152,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1303 18),Z2304,Z3581⟩,⟨Z548,Z1542,Z2654,Z3826⟩,⟨Z720,Z1852,(R Z2906 u128 128),Z3956⟩,⟨Z1053,Z2117,Z3222,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1095 18),Z2179,Z3337⟩,⟨(R (R Z377 u7 7) u16 16),Z1407,Z2345,Z3639⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1663 1) 34),Z2733,Z3895⟩,⟨(R u18 Z887 18),(R u34 Z1922 34),Z2994,Z4021⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,Z1174,Z2223,Z3445⟩,⟨(R u89 (R u65 Z440 65) 89),(R (R Z1497 u95 95) u125 125),Z2446,Z3733⟩,⟨Z643,(R u98 Z1740 98),Z2781,Z3918⟩,⟨Z949,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 (R u59 Z3029 59) 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4139 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u89 Z1265 89),Z2259,Z3496⟩,⟨(R u15 Z518 15),Z1528,(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨(R Z695 u16 16),(R u34 Z1814 34),(R u127 Z2841 127),Z3943⟩,⟨(R u82 Z1012 82),(R (R Z2062 u103 103) u112 112),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4057⟩⟩,⟨⟨⟨Z282,(R Z4156 u115 115),Z282,Z282⟩,(R u89 (R u82 Z1322 82) 89),Z2313,Z3594⟩,⟨(R Z560 u79 79),Z1548,Z2691,Z3831⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u39 Z1867 39),(R (R Z2911 u88 88) u128 128),Z3960⟩,⟨Z1063,(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),(R Z2192 u47 47),Z3353⟩,⟨Z394,Z1418,Z2363,Z3670⟩,⟨(R Z616 u92 92),(R u98 (R u65 Z1689 65) 98),(R Z2747 u125 125),Z3902⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z3003,Z4027⟩⟩,⟨⟨⟨Z177,Z4126,Z177,Z177⟩,(R (R Z1180 u88 88) u95 95),Z2230,Z3458⟩,⟨(R u89 (R u65 Z449 65) 89),Z1503,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3741⟩,⟨Z653,(R u39 Z1752 39),Z2788,Z3927⟩,⟨(R (R Z966 u81 81) u115 115),(R u39 Z2016 39),(R u63 (R u59 Z3036 59) 63),(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u89 Z1277 89),(R Z2275 u112 112),Z3506⟩,⟨(R u15 Z529 15),Z1533,(R u59 Z2603 59),Z3803⟩,⟨Z701,(R u98 Z1829 98),Z2875,Z3947⟩,⟨Z1027,Z2093,Z3197,Z4061⟩⟩,⟨⟨⟨Z289,Z4160,Z289,Z289⟩,Z1341,(R Z2327 u125 125),Z3604⟩,⟨Z575,Z1552,(R Z2696 u115 115),Z3849⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z1888,Z2946,Z3990⟩,⟨(R Z1070 u81 81),(R u98 Z2148 98),(R u127 Z3260 127),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4085 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u98 Z2158 98),Z3321⟩,⟨⟨Z329,Z4165,Z329,Z329⟩,(R u89 Z1381 89),Z2332,Z3618⟩,⟨Z595,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1904 u103 103),Z2965,Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4115 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1150 u7 7) u31 31),Z2207,Z3397⟩,⟨(R Z403 u88 88),(R (R (R Z1470 u25 25) u31 31) u61 61),(R Z2376 u112 112),Z3688⟩,⟨(R u15 Z622 15),(R u98 Z1730 98),Z2753,(R Z3909 u112 112)⟩,⟨Z917,(R u98 Z1944 98),Z3015,Z4032⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1191,Z2241,Z3465⟩,⟨Z497,Z1512,(R (R Z2538 u81 81) u115 115),Z3760⟩,⟨(R Z666 u79 79),Z1781,Z2799,(R Z3934 u115 115)⟩,⟨(R u18 Z973 18),Z2028,(R u59 Z3079 59),Z4049⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4149,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨Z542,Z1539,Z2647,Z3813⟩,⟨Z716,(R u98 Z1840 98),Z2886,Z3953⟩,⟨Z1046,Z2112,(R Z3202 u61 61),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4091 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),Z2170,Z3328⟩,⟨(R (R Z351 u79 79) u103 103),Z1400,Z2342,Z3633⟩,⟨Z604,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2727,Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),Z2989,Z4017⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2220 u123 123),Z3434⟩,⟨(R u1 Z421 1),(R u89 Z1479 89),(R Z2381 u112 112),Z3725⟩,⟨(R u15 Z632 15),(R u98 Z1736 98),Z2776,Z3915⟩,⟨Z938,Z1955,(R u63 (R u59 Z3023 59) 63),Z4036⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4136 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1202,Z2253,Z3491⟩,⟨Z512,Z1516,(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨Z671,(R u34 Z1803 34),Z2804,Z3938⟩,⟨(R u18 Z985 18),(R (R Z2058 u103 103) u112 112),(R Z3097 u64 64),Z4054⟩⟩,⟨⟨⟨Z275,(R Z4153 u115 115),Z275,Z275⟩,(R u18 Z1305 18),Z2306,Z3582⟩,⟨Z554,Z1545,Z2664,Z3827⟩,⟨Z721,(R u39 Z1854 39),(R (R Z2907 u88 88) u128 128),Z3957⟩,⟨Z1057,(R u34 Z2119 34),Z3223,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1107 82),(R u59 Z2180 59),Z3339⟩,⟨(R (R Z378 u7 7) u16 16),Z1411,Z2354,Z3641⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2736,Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),Z2995,Z4023⟩⟩,⟨⟨⟨Z173,Z4123,Z173,Z173⟩,(R (R Z1176 u88 88) u95 95),Z2224,Z3446⟩,⟨(R u65 Z443 65),Z1500,(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨Z650,(R u98 Z1742 98),Z2782,Z3923⟩,⟨Z951,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u63 (R u59 Z3030 59) 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4140 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u89 Z1268 89),Z2265,Z3498⟩,⟨(R u15 Z519 15),Z1529,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨(R Z697 u16 16),(R u98 Z1826 98),(R u127 Z2847 127),Z3944⟩,⟨(R (R Z1021 u88 88) u92 92),Z2064,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4058⟩⟩,⟨⟨⟨Z283,(R Z4157 u115 115),Z283,Z283⟩,(R u89 (R u82 Z1323 82) 89),(R Z2323 u125 125),Z3595⟩,⟨(R Z564 u79 79),Z1549,Z2692,Z3832⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1877,Z2912,Z3983⟩,⟨Z1064,(R u34 Z2132 34),(R (R Z3227 u125 125) u128 128),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),Z2197,Z3355⟩,⟨Z397,Z1447,Z2364,Z3680⟩,⟨(R Z617 u92 92),(R u98 (R u65 Z1692 65) 98),(R Z2748 u125 125),Z3903⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3004,(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z184,(R Z4127 u115 115),Z184,Z184⟩,(R Z1181 u95 95),Z2233,Z3460⟩,⟨(R u65 Z450 65),Z1504,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3745⟩,⟨Z654,(R u39 Z1763 39),Z2789,Z3929⟩,⟨(R (R Z967 u81 81) u115 115),(R u39 Z2019 39),(R u63 (R u59 Z3037 59) 63),Z4045⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4145,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u89 Z1280 89),Z2276,Z3521⟩,⟨(R u15 Z530 15),Z1534,(R u59 Z2608 59),Z3806⟩,⟨Z709,(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64),Z3948⟩,⟨Z1037,Z2096,(R (R Z3198 u61 61) u64 64),Z4062⟩⟩,⟨⟨⟨Z293,Z4161,Z293,Z293⟩,Z1349,(R Z2328 u125 125),Z3613⟩,⟨Z581,Z1606,(R Z2697 u115 115),Z3854⟩,⟨Z814,Z1898,(R u89 Z2947 89),Z3995⟩,⟨(R Z1072 u81 81),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
