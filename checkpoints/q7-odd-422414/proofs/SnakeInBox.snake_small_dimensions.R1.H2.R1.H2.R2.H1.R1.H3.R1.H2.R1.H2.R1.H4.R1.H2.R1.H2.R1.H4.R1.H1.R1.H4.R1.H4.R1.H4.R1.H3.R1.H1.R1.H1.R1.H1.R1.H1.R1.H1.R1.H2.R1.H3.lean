import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1499191) (lf 136904835915945) (lf 3473791)) (node (lf 14161207443) (lf 68723570860061) (lf 132506990739632) (lf 138550679928886)) (node (lf 127004935774343) (lf 129207314800843) (lf 8658067521) (lf 127004935774343)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3244363) (lf 792729753094504590))) (node (node (lf 13355835527) (lf 31339772813337) (lf 130307900137643) (lf 100065759117336)) (node (lf 118209782145171) (lf 139100905906333) (lf 66528306159701) (lf 136352327729216)) (node (lf 15637749927) (lf 129756131049612) (lf 3490065) (lf 15637749927)) (node (lf 106114751783085) (lf 51133398278171) (lf 3539291) (lf 106114751783085))) (node (node (lf 10403045515) (lf 106115288719529) (lf 139104396091597) (lf 131951865233436)) (node (lf 120409073868947) (lf 1745101) (lf 139104664330421) (lf 128658296356966)) (node (lf 129205167055019) (lf 63228026200147) (lf 3457327) (lf 129205167055019)) (node (lf 63225610018867) (lf 1859683) (lf 3178861) (lf 63225610018867))) (node (node (lf 113809185431691) (lf 103916399648939) (lf 1892527) (lf 2064508)) (node (lf 1581201) (lf 1035945575462789254) (lf 68727329366109) (lf 1581201)) (node (lf 15906250925) (lf 6241820755) (lf 3473723) (lf 15906250925)) (node (lf 133603213598867) (lf 15638257831) (lf 3375481) (lf 133603213598867)))) (node (node (node (lf 9799024774) (lf 1396146674501730326) (lf 1117020816129196200) (lf 95667175669776)) (node (lf 15944596496403) (lf 68723839311901) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 3162371) (lf 1035923583082487942)) (node (lf 62125695688749) (lf 1761481) (lf 3457359) (lf 62125695688749))) (node (node (lf 7305658333200028598407) (lf 31339772715033) (lf 68727060930667) (lf 119856968712216)) (node (lf 1261021641035644936) (lf 9298023808193998979228) (lf 64329148440629) (lf 131955220676686)) (node (lf 8560118009301034123400) (lf 43435743043599) (lf 3178789) (lf 8560118009301034123400)) (node (lf 132504104607919) (lf 12765570287405265141786) (lf 3359079) (lf 132504104607919))) (node (node (lf 13624369291) (lf 106115288703129) (lf 1135039063399416012) (lf 1425454)) (node (lf 981886983818403986) (lf 56630687899719) (lf 1135043461982617780) (lf 138553901154406)) (node (lf 1053937981860438154) (lf 63228026183699) (lf 3162419) (lf 1053937981860438154)) (node (lf 63225878470707) (lf 15705358563) (lf 3375473) (lf 63225878470707))) (node (node (lf 927820697673220230) (lf 103366643826858) (lf 70926084186217) (lf 131953073193006)) (node (lf 1482921) (lf 1646791) (lf 14020102025498824769596) (lf 1482921)) (node (lf 1433647) (lf 16443416787) (lf 3408193) (lf 1433647)) (node (lf 1089973376486105234) (lf 1908841) (lf 3473785) (lf 1089973376486105234)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 59930564976683) (lf 113259361976336)) (node (lf 30238247673875) (lf 139101174472891) (lf 134706483585203) (lf 138550948364346)) (node (lf 3825541159) (lf 7315497035) (lf 3326211) (lf 3825541159)) (node (lf 35737416622097) (lf 16711868569) (lf 3408215) (lf 35737416622097))) (node (node (lf 900803498022609030) (lf 66524279119897) (lf 68727060930637) (lf 133051108442136)) (node (lf 1269787) (lf 1441222253865304112) (lf 13724936103172250435636) (lf 133055269191766)) (node (lf 58827831894059) (lf 12322848423038629232654) (lf 3309861) (lf 58827831894059)) (node (lf 106114751733905) (lf 14698496154) (lf 3539303) (lf 106114751733905))) (node (node (lf 42333143965709) (lf 9150418326558640242840) (lf 1974507) (lf 1687630)) (node (lf 12684861595) (lf 56630687883271) (lf 1693423836756607032) (lf 138554169589866)) (node (lf 4094042157) (lf 133605361377491) (lf 3424567) (lf 4094042157)) (node (lf 11289920813158069854226) (lf 57731273482311) (lf 3482023) (lf 11289920813158069854226))) (node (node (lf 10035389090457605750792) (lf 102816283967642) (lf 13577380161132188991568) (lf 102266795671606)) (node (lf 56628003282983) (lf 58829174317131) (lf 139104597409980) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 1540282755446358086) (lf 3547567) (lf 1360113478899417126)) (node (lf 7852204085) (lf 66527500755017) (lf 3375485) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 101167352037526) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 47832446984211) (lf 139100906021021) (lf 1099011914909499570) (lf 126456722931776)) (node (lf 7046897705) (lf 7315628109) (lf 3482023) (lf 7046897705)) (node (lf 62125695672337) (lf 1646745) (lf 3539287) (lf 62125695672337))) (node (node (lf 5033287691) (lf 66524279021593) (lf 139104396091627) (lf 102265050841116)) (node (lf 120407060603027) (lf 12953526449) (lf 139104664576213) (lf 128657491050586)) (node (lf 10994736881380184383498) (lf 62127843385361) (lf 3162411) (lf 10994736881380184383498)) (node (lf 8855301943827497320616) (lf 68725718491165) (lf 3391851) (lf 8855301943827497320616))) (node (node (lf 25839664226315) (lf 1414163272303001642) (lf 1925351) (lf 1917034)) (node (lf 1286289) (lf 118211393151111) (lf 16712114361) (lf 136355683172466)) (node (lf 12684992683) (lf 981902380739747986) (lf 3211577) (lf 12684992683)) (node (lf 133603213615283) (lf 1612345848116297766) (lf 3424627) (lf 133603213615283))) (node (node (lf 5570453523) (lf 35738222026781) (lf 16175177961) (lf 128655075131446)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 1056863) (lf 10847144912192706764806)) (node (lf 97318524510375) (lf 12617996332616565440534) (lf 3293509) (lf 97318524510375)) (node (lf 16443154611) (lf 13282196222757367775272) (lf 3359103) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 31339772796967) (lf 136905372803241) (lf 3506559)) (node (lf 12013756563) (lf 68723839311925) (lf 1990771) (lf 105565599039546)) (node (lf 100617059360903) (lf 120410416439435) (lf 8658034801) (lf 100617059360903)) (node (lf 1450033) (lf 118211594469526) (lf 3342667) (lf 1450033))) (node (node (lf 11208417415) (lf 35737953558569) (lf 15772442795) (lf 102264782405656)) (node (lf 118209782145159) (lf 7084401006900703232156) (lf 66528306159669) (lf 138551351017536)) (node (lf 12416589993) (lf 1695823) (lf 3391763) (lf 12416589993)) (node (lf 97318524526737) (lf 12765570287955625001034) (lf 3318163) (lf 97318524526737))) (node (node (lf 11476787339) (lf 136902151184567) (lf 139104396091565) (lf 133051376877596)) (node (lf 120409073868939) (lf 14228750536) (lf 1135043461982863540) (lf 131956831289446)) (node (lf 129205167022219) (lf 63227623530515) (lf 3506479) (lf 129205167022219)) (node (lf 63225878454323) (lf 63229100089443) (lf 3244397) (lf 63225878454323))) (node (node (lf 96216999387271) (lf 103916399648923) (lf 1695919) (lf 105564793733166)) (node (lf 105563586494608) (lf 5436416071) (lf 68727329366077) (lf 105563586494608)) (node (lf 12684992653) (lf 7852433491) (lf 3522875) (lf 12684992653)) (node (lf 837769598330101906) (lf 15504007367) (lf 3408249) (lf 837769598330101906)))) (node (node (node (lf 1105927) (lf 1396146124410372118) (lf 1117024664621220008) (lf 100065222246416)) (node (lf 29139004497941) (lf 68723570745373) (lf 1666395641519816754) (lf 128655343566906)) (node (lf 1035927981531652230) (lf 1679437) (lf 3187075) (lf 1035927981531652230)) (node (lf 35737416622121) (lf 2040023) (lf 3490127) (lf 35737416622121))) (node (node (lf 22541666230281) (lf 66524279136281) (lf 62129722712141) (lf 126454038577176)) (node (lf 1261038683667218440) (lf 1581121) (lf 68727597867093) (lf 133054732320846)) (node (lf 1400875) (lf 12322848423588720623686) (lf 3195173) (lf 1400875)) (node (lf 106114751766673) (lf 120410684874907) (lf 3408231) (lf 106114751766673))) (node (node (lf 13624500363) (lf 136902151184565) (lf 1135039063399415980) (lf 1490998)) (node (lf 981886983818403978) (lf 56630687948871) (lf 2039929) (lf 131957099724906)) (node (lf 1053944578930204810) (lf 120410953392339) (lf 3277107) (lf 1053944578930204810)) (node (lf 63225610002451) (lf 16242229475) (lf 3408241) (lf 63225610002451))) (node (node (lf 1187857) (lf 103366643826842) (lf 62129722695761) (lf 133052584837166)) (node (lf 1482925) (lf 1908937) (lf 14020102025498287898684) (lf 1482925)) (node (lf 26941189349415) (lf 2007253) (lf 3440961) (lf 26941189349415)) (node (lf 3825639475) (lf 66528037642343) (lf 3539321) (lf 3825639475)))) (node (node (node (lf 4764917767) (lf 828762948696850582) (lf 58830516477995) (lf 126453501706256)) (node (lf 47830433718291) (lf 139100906021045) (lf 134156727894226) (lf 113262583201856)) (node (lf 3825606697) (lf 5167996941) (lf 3350935) (lf 3825606697)) (node (lf 62126769446959) (lf 2040021) (lf 3424599) (lf 62126769446959))) (node (node (lf 900812294652502150) (lf 35737953443865) (lf 68727060930605) (lf 136349643374616)) (node (lf 32437539397651) (lf 1441222253865271344) (lf 139104933028083) (lf 136353804124246)) (node (lf 58827026554891) (lf 13893198023) (lf 3326245) (lf 58827026554891)) (node (lf 132504104607913) (lf 120410617757850) (lf 3211625) (lf 132504104607913))) (node (node (lf 112711552835723) (lf 9150449853405299277976) (lf 1974503) (lf 1753174)) (node (lf 846763051944411276) (lf 12027664488512367419398) (lf 1693423836756508728) (lf 133057014022256)) (node (lf 7315267629) (lf 120410953375891) (lf 3473719) (lf 7315267629)) (node (lf 11289920815357093109778) (lf 57731273252903) (lf 3539313) (lf 11289920815357093109778))) (node (node (lf 10035389090457605734408) (lf 1548349) (lf 13577380161132188991536) (lf 105565330604086)) (node (lf 56628540153895) (lf 58829979639883) (lf 16980541628) (lf 56628540153895)) (node (lf 1360113478899417102) (lf 1540282755446358038) (lf 3178821) (lf 1360113478899417102)) (node (lf 93091568025198314593337364) (lf 66527500754985) (lf 3391869) (lf 93091568025198314593337364)))) (node (node (node (lf 13355786375) (lf 100617260679318) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 47832446984199) (lf 139101174472885) (lf 133605831098546) (lf 128655746220096)) (node (lf 11879653543) (lf 15906480331) (lf 3514795) (lf 11879653543)) (node (lf 62126769446953) (lf 2039961) (lf 3391835) (lf 62126769446953))) (node (node (lf 2885902347) (lf 94300641405253634983526424) (lf 139104127639757) (lf 105563585773596)) (node (lf 102814874558603) (lf 106115490054320) (lf 139104664576181) (lf 131956025983066)) (node (lf 102816082665643) (lf 12396576851988690042896) (lf 3359023) (lf 102816082665643)) (node (lf 8855234388183685070992) (lf 6376087639) (lf 3441003) (lf 8855234388183685070992))) (node (node (lf 43433863553039) (lf 1414163272303001626) (lf 1925327) (lf 1966192)) (node (lf 1581213) (lf 127008023044231) (lf 16712016057) (lf 138554706460786)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3359035) (lf 15906218155)) (node (lf 102816619585683) (lf 1612345848116068390) (lf 3277173) (lf 102816619585683))) (node (node (lf 82814444134824463330082835) (lf 68723839311931) (lf 16175177905) (lf 131953610063926)) (node (lf 100617059377319) (lf 113813212455051) (lf 25636634718) (lf 100617059377319)) (node (lf 11879702699) (lf 14430134471) (lf 3342661) (lf 11879702699)) (node (lf 12685090997) (lf 13282196226605859799080) (lf 3383707) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 1117024664621465800) (lf 3539327)) (node (lf 14161240211) (lf 35738221912093) (lf 64329148424243) (lf 113262180548666)) (node (lf 127005875364007) (lf 129207314768011) (lf 8658034753) (lf 127005875364007)) (node (lf 35737416622125) (lf 1761493) (lf 3359055) (lf 35737416622125))) (node (node (lf 13355901063) (lf 35737953558553) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 963853893275631750) (lf 9298023808194401697964) (lf 68727329415253) (lf 126457662455886)) (node (lf 15637815465) (lf 44535523139655) (lf 3490073) (lf 15637815465)) (node (lf 106114751783081) (lf 12765570287955625000986) (lf 3514795) (lf 106114751783081))) (node (node (lf 13624270987) (lf 136901614297257) (lf 132507057627309) (lf 136349911810076)) (node (lf 837755303000948874) (lf 1630279) (lf 1117027414004367540) (lf 133056342933606)) (node (lf 837765199746654346) (lf 63228026216531) (lf 3522863) (lf 837765199746654346)) (node (lf 63225475784723) (lf 194620672491619) (lf 3342701) (lf 63225475784723))) (node (node (lf 113809185431687) (lf 103916399583387) (lf 1080992568866095278) (lf 126455514972206)) (node (lf 160532187676712) (lf 7047028807) (lf 14020102025498824900700) (lf 160532187676712)) (node (lf 15906349229) (lf 7852499029) (lf 3350935) (lf 15906349229)) (node (lf 1089973376620331187) (lf 15504007335) (lf 3424633) (lf 1089973376620331187)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 1925227) (lf 102264245534736)) (node (lf 954862087250813074) (lf 106115557187765) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 1384489) (lf 5436448843) (lf 3285391) (lf 1384489)) (node (lf 26941189333009) (lf 1761433) (lf 3539279) (lf 26941189333009))) (node (node (lf 84122371432583) (lf 35737953542169) (lf 68726792478797) (lf 128653061865496)) (node (lf 1253527) (lf 35738222010417) (lf 68727597867061) (lf 136353267253326)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 3227941) (lf 58827026571307)) (node (lf 132504104607917) (lf 14698561738) (lf 3424615) (lf 132504104607917))) (node (node (lf 15944059559947) (lf 106115288604825) (lf 1080994218401956012) (lf 1523770)) (node (lf 981886983751221386) (lf 47834057990151) (lf 1693423836756607080) (lf 133056611369066)) (node (lf 1417261) (lf 133605092925651) (lf 3391797) (lf 1417261)) (node (lf 63225878437907) (lf 16242262243) (lf 3441009) (lf 63225878437907))) (node (node (lf 44531361898505) (lf 103366643761306) (lf 62129722695729) (lf 136351119769646)) (node (lf 12081004712) (lf 1646729) (lf 139104664527037) (lf 12081004712)) (node (lf 26941189349391) (lf 1761367) (lf 3473729) (lf 26941189349391)) (node (lf 4094074931) (lf 62129454243913) (lf 3187075) (lf 4094074931)))) (node (node (node (lf 4765048839) (lf 101167352135846) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 47830433718279) (lf 103916399599773) (lf 134156727894194) (lf 117660629778496)) (node (lf 7046832169) (lf 6241787981) (lf 3416479) (lf 7046832169)) (node (lf 62125695688721) (lf 1745049) (lf 3473751) (lf 62125695688721))) (node (node (lf 1138699) (lf 66524816023593) (lf 13429788191944845393964) (lf 138548666662936)) (node (lf 50031738724379) (lf 12953559225) (lf 136905641320661) (lf 138552827412566)) (node (lf 58827831861259) (lf 113813011087502) (lf 3162407) (lf 58827831861259)) (node (lf 132503030800529) (lf 68725718605853) (lf 3342697) (lf 132503030800529))) (node (node (lf 774704907479523466) (lf 1531963) (lf 1974479) (lf 1785946)) (node (lf 1286297) (lf 118211393167559) (lf 16712114409) (lf 136355548954736)) (node (lf 7315365933) (lf 133605092909203) (lf 3506487) (lf 7315365933)) (node (lf 102816619602099) (lf 56631493189671) (lf 3359091) (lf 102816619602099))) (node (node (lf 792713258540826760) (lf 35738222026805) (lf 13577380161132188794928) (lf 113261912113206)) (node (lf 56628540203047) (lf 58829174300683) (lf 16980476092) (lf 56628540203047)) (node (lf 1360113478899384334) (lf 1540278906820018198) (lf 3195205) (lf 1360113478899384334)) (node (lf 12416622771) (lf 66528037642313) (lf 3416479) (lf 12416622771)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 15906726091) (lf 138548129792016)) (node (lf 100615582834823) (lf 139101174472877) (lf 2007157) (lf 131954281152576)) (node (lf 12416524455) (lf 13758980237) (lf 3547567) (lf 12416524455)) (node (lf 62126769446929) (lf 1117010369560772760) (lf 3440987) (lf 62126769446929))) (node (node (lf 5033517067) (lf 106115288719541) (lf 139104127639725) (lf 126454307012636)) (node (lf 120407060603019) (lf 178126521466952) (lf 139104933028053) (lf 133055537627226)) (node (lf 129205167038635) (lf 1728595) (lf 3408175) (lf 129205167038635)) (node (lf 1466419) (lf 6376087631) (lf 3457387) (lf 1466419))) (node (node (lf 43433863536651) (lf 1414163272302936090) (lf 1925295) (lf 1982578)) (node (lf 1253521) (lf 963883583378350214) (lf 136905574121656) (lf 138555109113976)) (node (lf 12685025453) (lf 1089990970819895442) (lf 3391803) (lf 12685025453)) (node (lf 133603213631667) (lf 1612345298024710182) (lf 3342709) (lf 133603213631667))) (node (node (lf 10403111059) (lf 33539064504349) (lf 16175145137) (lf 133053121708086)) (node (lf 100616656707719) (lf 129207314784459) (lf 8658067577) (lf 100616656707719)) (node (lf 11879702695) (lf 14430134423) (lf 3162439) (lf 11879702695)) (node (lf 16443187381) (lf 136905372803303) (lf 3408255) (lf 16443187381))))) (node (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 1080992019110232232) (lf 1179664)) (node (lf 14161436819) (lf 68723839311917) (lf 63228563054643) (lf 119859250413626)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 8657969217) (lf 127005875298439)) (node (lf 26941189365777) (lf 16711868629) (lf 3440975) (lf 26941189365777))) (node (node (lf 13356032135) (lf 66524816023607) (lf 1941613) (lf 117657945423896)) (node (lf 1253401) (lf 9298010295745849426076) (lf 68727329415221) (lf 128656685744206)) (node (lf 15637881001) (lf 52232104534087) (lf 3522841) (lf 15637881001)) (node (lf 106114751783057) (lf 12765570287955624935450) (lf 3162467) (lf 106114751783057))) (node (node (lf 11476885643) (lf 136901614297241) (lf 139104127393965) (lf 138548935098396)) (node (lf 981870491076804746) (lf 47834058006599) (lf 1135041812513849524) (lf 136354877866086)) (node (lf 1053944579064430763) (lf 63227757748243) (lf 3244337) (lf 1053944579064430763)) (node (lf 32439284424723) (lf 194621209395299) (lf 3285391) (lf 32439284424723))) (node (node (lf 113811198697607) (lf 102816351084699) (lf 1974385) (lf 128654538260526)) (node (lf 1417385) (lf 7047094345) (lf 14020102025498824900668) (lf 1417385)) (node (lf 15906218125) (lf 1745107) (lf 3375425) (lf 15906218125)) (node (lf 1089971177462849682) (lf 1044962122311188646) (lf 3449251) (lf 1089971177462849682)))) (node (node (node (lf 2617368583) (lf 101717107957911) (lf 59930565173291) (lf 105562780467216)) (node (lf 1237015) (lf 106115557187757) (lf 1666395090623021106) (lf 136351925076026)) (node (lf 3288670247) (lf 6241755211) (lf 3293443) (lf 3288670247)) (node (lf 62125695688745) (lf 16711868617) (lf 3244369) (lf 62125695688745))) (node (node (lf 110510650499207) (lf 66524816023605) (lf 68726792478765) (lf 131951596797976)) (node (lf 1515673) (lf 1441222253865304120) (lf 13724918087124272185396) (lf 138552290541646)) (node (lf 58827831877675) (lf 12322848423588720590862) (lf 3260709) (lf 58827831877675)) (node (lf 132503030833297) (lf 14698561690) (lf 3457383) (lf 132503030833297))) (node (node (lf 24740957921293) (lf 136902151184553) (lf 1135039063399170220) (lf 1572928)) (node (lf 10537361549) (lf 56630151012359) (lf 13872528070710125199416) (lf 136355146301546)) (node (lf 4094009387) (lf 133605361361107) (lf 3359031) (lf 4094009387)) (node (lf 11289668611578937106450) (lf 1892455) (lf 3457393) (lf 11289668611578937106450))) (node (node (lf 10035389090457605750796) (lf 846779546229620890) (lf 70926084153393) (lf 138550143057966)) (node (lf 1368103) (lf 1663051) (lf 16980541676) (lf 1368103)) (node (lf 26941189316623) (lf 52232641470535) (lf 3522881) (lf 26941189316623)) (node (lf 4094107701) (lf 62129454243881) (lf 3219847) (lf 4094107701)))) (node (node (node (lf 10134560903) (lf 101167352135830) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 47832447000599) (lf 139100906021037) (lf 134156727763122) (lf 119859653066816)) (node (lf 3825541129) (lf 7315529805) (lf 3449251) (lf 3825541129)) (node (lf 62126769446957) (lf 2040009) (lf 3490135) (lf 62126769446957))) (node (node (lf 2885804043) (lf 66524816023577) (lf 13429788193594314162220) (lf 1277980)) (node (lf 102814874558611) (lf 12953559217) (lf 136905641320629) (lf 126458467762266)) (node (lf 10994520702001000833034) (lf 62127843434513) (lf 3326247) (lf 10994520702001000833034)) (node (lf 132504104607889) (lf 68725718556701) (lf 3359083) (lf 132504104607889))) (node (node (lf 1171471) (lf 33539064487979) (lf 1974447) (lf 1884262)) (node (lf 12953297041) (lf 113812943986823) (lf 136905641238713) (lf 138554572243056)) (node (lf 11879686315) (lf 133605361344659) (lf 3522871) (lf 11879686315)) (node (lf 133602945179827) (lf 1612345848116297798) (lf 3391859) (lf 133602945179827))) (node (node (lf 3422773267) (lf 35738222026797) (lf 13577380161131920359472) (lf 126456051843126)) (node (lf 56628003266567) (lf 12175256455500821782538) (lf 139104597409980) (lf 56628003266567)) (node (lf 1360112928808026126) (lf 1540282755446259734) (lf 3227973) (lf 1360112928808026126)) (node (lf 12685058227) (lf 66528037642281) (lf 3441021) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 35737953558581) (lf 15906726059) (lf 1245208)) (node (lf 118209782161559) (lf 139101174472861) (lf 68727597867123) (lf 133053792796736)) (node (lf 11342766217) (lf 15906480269) (lf 3383707) (lf 11342766217)) (node (lf 91880723694654925561987088) (lf 1794139) (lf 3490139) (lf 91880723694654925561987088))) (node (node (lf 9597722763) (lf 136901614297269) (lf 130307900154029) (lf 128653330300956)) (node (lf 120409073885339) (lf 1679561) (lf 139104933028021) (lf 136354072559706)) (node (lf 102816082649227) (lf 63227757764691) (lf 3440943) (lf 102816082649227)) (node (lf 32439284441139) (lf 6376054863) (lf 3539307) (lf 32439284441139))) (node (node (lf 43433863536647) (lf 1414162721943142426) (lf 1892559) (lf 2031736)) (node (lf 1581209) (lf 1035941177416278150) (lf 2072701) (lf 1581209)) (node (lf 11879686285) (lf 1744981) (lf 3440955) (lf 11879686285)) (node (lf 133602945163411) (lf 15638257891) (lf 3252619) (lf 133602945163411))) (node (node (lf 12013723795) (lf 68723570860085) (lf 132507057856689) (lf 136351656640566)) (node (lf 127005875314855) (lf 120410282221707) (lf 8658067569) (lf 127005875314855)) (node (lf 11745452199) (lf 14430036119) (lf 3211591) (lf 11745452199)) (node (lf 16443220149) (lf 136904835915977) (lf 3441023) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7e0ca819d0cc5 0x1b7c30481930c1d 0x16a62fd85a88c13 0x159a36fc5e70a7d) (w 0x1f413546e18bf6 0x1b9628e856e8dc7 0x15ac373c5e70bc9 0x17942f385cc8dd3)) (q (w 0x1bae2fd853a8bcb 0xfac26646ed8bc2 0x1bc630184fa8ddf 0x1bce28f85f909f5) (w 0x17ec2f046f58bc2 0x1be62d485e08def 0x1bee1f586ef07ae 0x14c22adc5fb0ab5))) (q (q (w 0xaf407285790b46 0x1bfe37a84d08dfb 0xf742d7c5190b5d 0x1c0e08e82168e03) (w 0x14ea382c6f50ddd 0x1bdc2a7453b8dc2 0x1bde18083ac8dc3 0x17e4383c5fb0b91)) (q (w 0x17e61f584fb08ee 0x10d429685df0b85 0x1694290443581ca 0x1c2607a81708a43) (w 0x9a2385c6eb0b91 0x64c159470d83ba 0x1c4609881728e1f 0x22389c6490c9a)))) (q (q (q (w 0x17b42a4471583c2 0x3940e885290a93 0x1c5e113820483a3 0x139a38cc1fd0991) (w 0x9fe27e84ad04fe 0x1c6e0c783f708e5 0x11ca019c0190065 0xfac38ec4d30bca)) (q (w 0x1c8627e871f8852 0x1c8e0ac815b09e1 0x5d2392c55b0acd 0x15da393c5190a82) (w 0x12cc24b47298bbe 0x92612480ec8e57 0x162228fc51f0be1 0xcbc30085898ba2))) (q (q (w 0x16942c5472d89f6 0x1542397c5430b17 0xeec32a47318a2e 0x2e405e80088e67) (w 0x1cd62fa855c8173 0x2205cc0b90d0d 0x2de05c80b70176 0x15ea05cc0df0c9d)) (q (w 0x17fc27d47378a26 0x92612682488bff 0x1502126c2f90761 0x1c9c2b647398a32) (w 0x32c00380c88e4f 0x1a4c23186628193 0x19441df86528197 0x153e2fd854e8cc7))))) (q (q (q (q (w 0x155239dc6e909a1 0x179c2c9451b8a36 0x11dc28e85d28e7b 0x1bcc2b3456f8ade) (w 0x18023a0c2b10e7f 0x150627d85410ba2 0x14742a2474382ea 0x161a3a2c1750a8b)) (q (w 0x17d42f947478e7a 0x15642f7852a8e93 0x684076455981ca 0x74c286854a8e97) (w 0x144c29941d38a5e 0x6943a5450d81ca 0xaec0ab82688a27 0x11c1344533851e))) (q (q (w 0x4fc004454b84d6 0x1d3625984948e97 0x19822cdc5f50b35 0x141432f474f89fa) (w 0x141435947518c9e 0xf6c2d785948d67 0x154636f85508ea7 0x145c2c983770ca5)) (q (w 0x1ccc32945938a7e 0x1cce18183ac8dbf 0x1d5613d82790c8d 0xf6a3abc2890e81) (w 0x156411d475987d6 0x15661e186588477 0x1694301475b8cba 0xa340ea82688c07)))) (q (q (q (w 0x1d7e28c85ce8ebb 0x17842dbc5fb0b6d 0xa04098825c8ec3 0x39c07582508ec7) (w 0x1d9e0c882b28ecb 0x13e40c887270565 0x1da62f385d88e4f 0x17ec2ea476b8abe)) (q (w 0x1db607a87268bf7 0x9aa28fc51f0ba9 0x3b22eac1f503f6 0x1544102476f82ae) (w 0x5640a4477182ee 0x14223b9c26b04e2 0x429487758bda 0x4b4099877781ca))) (q (q (w 0x1dee24f865e8ef3 0x17822ebc5f50bad 0x4c40bb477d8bf6 0x1b3c113869a8eff) (w 0x1dee3bd86608f03 0xac23c1c2ef0829 0x64413d81730a76 0x1424000478589f2)) (q (w 0x127c24645098a16 0x82437084d28a17 0x1e1e2fa853c8dc3 0x89c31947898aba) (w 0x1c9412e4633844a 0x6cc15382ba8e4b 0x1a3c098866c8f17 0x1e3e0e4825e8f1b)))))) (q (q (q (q (q (w 0x13a228ec51d0ac5 0x3d41ee4563893e 0x1e4e2ad85f08f23 0x134a3cac2270565) (w 0x1c1c2c2479787d6 0x173c28c856c8b0b 0x9cc27945198566 0x193a3ccc49d0e0f)) (q (w 0x1bb4269479b844e 0x1e7e1b584c48f3b 0xeba3d0c1f909e5 0x17442de47a38182) (w 0x13bc0ff84c48b7b 0x72412d47a589ea 0x1ea609884188f4f 0xd6a3d5c5f50b71))) (q (q (w 0x90415d47ad86d2 0x1ec61e1841a8f5f 0x17662ec85e70b75 0x5ca3d9c51d04b1) (w 0x1e1c2dc470b8e16 0x1ed607a82048f0f 0x187a3dbc49d09a1 0xa4427947b981be)) (q (w 0x19a40c886168f77 0x1efe0b481930f7b 0x1e5a3dec6090f79 0x10a4275479789f2) (w 0x1f0e11586a08f83 0xe0c16a83850585 0x106c19383dc85ab 0x145428b85b90b5a)))) (q (q (q (w 0x4c40bb853d0a7e 0x10a423a45158786 0x16b62f385ac8a2f 0x18ea2dcc7030211) (w 0x9c1c145e78502 0x9c19a47038046 0xe2416147c5803e 0xb641c147c7870a)) (q (w 0x1f2e1cb82c28f93 0x94a3e6c77d09a1 0x1df424647cf81ce 0x17aa3e8c49f09a2) (w 0xf0c34d47458e8a 0x16f420c47d38d32 0x1f5e39c81728fab 0x1d1607a87450f2d))) (q (q (w 0x15ca3ecc5b90435 0x15ce15e80010eea 0x1dd6230845d0791 0x6fe0df81c70eed) (w 0x86a3edc1ff0991 0x77413847dd83ba 0x8f408482148fbf 0xa3c13647e181d2)) (q (w 0x1f961b584ee8fc7 0x3923f3c34f075d 0x28c00441d383a6 0x98c06247e98142) (w 0x77424d47eb8106 0x1fbe24f86fe8fdb 0x13ec1d1859b0bf9 0xeb402483068747))))) (q (q (q (q (w 0xa2415747f1875e 0x124426247f38a02 0x1cec15747f583f2 0x10a420a473b8a0a) (w 0xaf4394858e8fef 0x180427d433b8676 0xb0a2e8c5d10b1f 0x1f2a1cac399072a)) (q (w 0x7fc13443998726 0x77424a460183f2 0x146e28d85968e53 0x1f7a3e5c24f01d9) (w 0x46c08447f98286 0x17f62fe84fa8ff7 0x17ce2f987fd8bea 0x180e27d86030b2d))) (q (q (w 0x3b22bdc57b0579 0x16942cb47ff81fa 0x97c28e86048b2f 0x15c42ab480189f6) (w 0x200e140825a8aaf 0x862402c1b30575 0x173a403c027004a 0x174623885cf8ba2)) (q (w 0x85410b80230211 0x1bd637a84d29013 0x862405c3eb07ad 0x90410a480d8246) (w 0x20460408216901f 0x204e25b81d70929 0x15722bbc5770579 0x1ff612e855d8ffa)))) (q (q (q (w 0xeb240ac4b309dd 0x484203481785fa 0x15e62bc82bc9033 0x124c24d81f90991) (w 0xaf439b85369037 0x167e2d2859e8a6f 0x3b22aec55d04b5 0x6bc0764737835a)) (q (w 0x1fc004481d836a 0x208607783d8903f 0x852411c2250565 0xca412c2170046) (w 0xaac3de4033823e 0x1bbe28186ee8f7b 0x1bea38dc5030e35 0x14043ab46fb8a06))) (q (q (w 0x143e28780008eaf 0x1ea000c5110001 0x14a4072407b8a46 0x148e29580e48a23) (w 0x392294c52d01c9 0x14c4072452b8a5e 0x7ce2a681f281cb 0x13ea15ec5750579)) (q (w 0x17d403d44fb8c0a 0x7ce2fa81f280f7 0x149a292c5a50a49 0x17b42d345278ae2) (w 0x14be2f6857c8a5b 0x14e2298c5ed0a69 0x17bc29145358bda 0xaf62f782bc8a47))))))) (q (q (q (q (q (q (w 0x15da294c5df0a51 0x171c29545398bbe 0x143e2d1850e8a57 0x22a6c5a30af1) (w 0xda43fa40018aca 0x15c605a88028acb 0x133a2bac3c90925 0x640844577855a)) (q (w 0x15f613c82ae8af3 0x12521d1c2f30745 0x13ba2d1c359010e 0xfcc37e45a58882) (w 0x11c0a443f187e2 0x1404087d88b4f 0x1c04287728b8f 0x17b62e784748bbf))) (q (q (w 0x6b42f7c1b301d9 0x18163a383308beb 0x1d1e24a83690935 0x13bc27981650899) (w 0x200e39f82b28feb 0xac2413c08106b1 0x1ba426948298306 0xcf424b482b8566)) (q (w 0x20be20080ec905b 0x20c615a829b09ba 0x17b2419c29109e9 0xc6c27a45ed8852) (w 0x20de08d8214906b 0xe0a41cc1dd0ee5 0x17cc274483b85b6 0x1f2e12587ca907b)))) (q (q (q (w 0xe9241fc73f055d 0x12162748571090a 0x16522b8c5d70911 0xf0c1b884150b7a) (w 0x21061a282f30596 0xf0c37787610fed 0x10c437e4761893e 0xb2c39644318866)) (q (w 0x1cb625e87f48867 0x1d02421c0b1075d 0x2d4242484584f6 0x15bc1594485876a) (w 0x171e04385c68adf 0xe0a423c2c50705 0x14342e248498042 0x1f963f287a49097))) (q (q (w 0x1252272c42909c9 0xc6c183484d8976 0x2146051883a909f 0xc3e18c830f0829) (w 0x139218cc50d0b69 0xc141d844e5893e 0xa5c0a448538186 0xa44136485584e2)) (q (w 0x21660fb81e690af 0xaca42dc27104da 0x2141ad485d8ace 0xbf440b885f8762) (w 0xd6c1d648618582 0x2196165837090c7 0x177a433c33d06e1 0x55c2d345df810e))))) (q (q (q (q (w 0x11043d2486984d6 0x21b618383b090d7 0x1fc41ad8007010a 0x21c60ee821490df) (w 0x21ce37f8799055d 0x7a243ac2430575 0x21de10d821903ea 0xe1e1c783870585)) (q (w 0xaba1c7c85f0759 0x9ec158485f84f6 0x12fc11f84dc90f3 0x21f614b84f490f7) (w 0xa4c279487f887a 0x20c0f34881897e 0xf2a441c26904da 0x14d409b488588b2))) (q (q (w 0x1da424441378a22 0x76c10d48878bfe 0x222e25f80ec9113 0x180c432c34510c9) (w 0x77409e82688c07 0x223e1ab849a911b 0x6be22281af0901 0xeb2448c16509e5)) (q (w 0x77413548938636 0x219e4338492912b 0x13c244bc283055d 0x110440a48998886) (w 0x168c249489b8586 0x227614782ba8b47 0x121244fc1dd1011 0xd9c1c744858502)))) (q (q (q (w 0x49420346f78dee 0x228e17c838e9143 0x229603280610011 0x229e20183fd0211) (w 0xb0a454c43d09e1 0xb04451472d8e5a 0x129c0e0848a9147 0xb0c21d87a49157)) (q (w 0x2de05b83ae915b 0x3b215ec2bd0afd 0x14322bfc29d0536 0xf62457c1970336) (w 0x9a2079c3f301e6 0x7ac0e843f38522 0x22ce0fb81e29163 0x123a0f0c1e104e1))) (q (q (w 0x8743db48b5837a 0x4d609a841a8f6f 0x21aa45bc36706b9 0xb04226486b8582) (w 0x22ee1a283729173 0x1cea45ec34506e1 0xe2c1c748bf893e 0x230e0de82149183)) (q (w 0x13ca462c7cb09b9 0x12ec27848c78976 0x15c62b885909193 0x1f2a2c8c5570411) (w 0xdac26348cb8886 0x1372467c4dd119b 0xa2c37e48d183fe 0x234e05a83a48517)))))) (q (q (q (q (q (w 0x235601180810011 0x235e28885350271 0x13aa46cc2370cfd 0x1dc0e848db8502) (w 0x225e117889683a3 0x23760c2818b0a21 0x1c9613d872510f1 0x8b613a822d055d)) (q (w 0x237e0c2818b01c9 0x238613681f704e1 0x238e1b583670925 0xeb2472c3010ded) (w 0x209a473c3b1010a 0x1814432482786ce 0x76413446058596 0x64c1f5882a91d3))) (q (q (w 0x134c37c83da9057 0x76425b84948df3 0x23b614680ec91d7 0x20c13448ef851e) (w 0x2d43b148f184da 0x23d6231864891e7 0x196247bc45f0cad 0x1e4c3e048f988b6)) (q (w 0xcd247dc2810ec6 0x197247ec2d900ca 0xa2431b48ff8936 0x240e0fc81e69203) (w 0x12222c0c5290b01 0x105a3bec6ef0efa 0x16f423983d902d6 0x241627c875f0b5e)))) (q (q (q (w 0x1c2a483c54502e5 0x1e12385c5170262 0xba416f47858262 0xd4c484c38305bf) (w 0x24361a8849a9217 0xd4424981f90935 0x24460a78776921f 0xd4448781e30935)) (q (w 0x245609f885a9227 0x1f2248bc78904b9 0x1e2412c491986ce 0x5cc3c384188f13) (w 0x4740f482168f0f 0x246e43b810901d2 0x3c607b80f10eed 0x183207bc3c30911))) (q (q (w 0x724246491d832a 0x14d629a8510923f 0x123215ec2bd05a5 0x15140b849218bae) (w 0x24960e482049247 0x5c2411c1931045 0x6b444e453b8a76 0xe0c01082de924f)) (q (w 0x246c00f88768043 0x24a63c4817685bf 0x1b5a495c19110f1 0x185c33486cb0f0a) (w 0x12cc24946178d1a 0x215642a826a8f0b 0x1132496c49d0ddd 0x3bc461492f82c2))))) (q (q (q (q (w 0x151428e817104b2 0x24c622384f49187 0x139a35cc3c30d71 0xba417049338852) (w 0xacc374879685c3 0x1dda174c4f9046e 0x122a027c04d009e 0x12cc39446e98786)) (q (w 0x24d621d84ee8eef 0x194449bc05b0c0d 0x24ee1c586629273 0x11da49ec2cb065d) (w 0x15040bb493f866e 0x1d0e07a87429283 0xec2411c5071045 0x1ed4324494385fa))) (q (q (w 0x193c3f986368f6b 0x1ecc27d49458cc2 0x40c04e821a8f67 0x12543a38718928f) (w 0x1a6416586949293 0x25360fd82689297 0x13d24a7c2971105 0x2244277495182b6)) (q (w 0x25360fa894c9123 0x254e091811d0301 0x1252261c4f50985 0xbac20449558eea) (w 0x256622384f092af 0x86a4adc4611211 0x127c30c495d8206 0x127c35e495f8c3a)))) (q (q (q (w 0x258623d84f08d7b 0x258e22884530791 0x20b24b2c4b309e1 0x10a432c482d893a) (w 0x18e031818092cf 0x20624b4c15b01d9 0x233440cc4dd05d6 0x25b61f5847292d7)) (q (w 0xa4415d496f8326 0x25ce1c1866292e3 0x1962297c52f0a21 0x25de098897588a2) (w 0x3124bcc4570c91 0x114c204497b8092 0x93c4b844098902 0x25fe14c80e292fb))) (q (q (w 0x19524c0c1910c0d 0x195c328886f1082 0x196432e845308aa 0xe1e22083870ca6) (w 0x13d4419881d12fd 0xe641cd84410902 0x25fe44080ed0806 0x13544c1c5a50731)) (q (w 0x261e0fd84dc930b 0xe1a4c4c4410731 0x24ec2288481084e 0x854325438788aa) (w 0x1cd412c81bd0392 0x24e413981730a7a 0x11ec40e811b09ea 0x192409883870306)))))))) (q (q (q (q (q (q (q (w 0x114432c845708aa 0x197426c84bd0c9a 0x25fc07689830966 0x261c2794387930a) (w 0xe1e4c28387097e 0x195a25ec2f30ca9 0xbcc1d3481d8eb6 0x13fc21485d092ff)) (q (w 0x49c175840a8ba3 0x4c420b440b89b6 0x2616121889c9307 0x261e22a845f080d) (w 0x1c061e187010b1d 0x7e4248808703d1 0x26360fc82149317 0x139a4c7c0a10011))) (q (q (w 0xa7415d451f8a3e 0x1fc0f449918342 0x8524c9c219042a 0x4fc40f499582fa) (w 0x18024cbc26b04da 0xdf441349998282 0x21e62808878904f 0x158a28bc4ff0a2d)) (q (w 0x13fc3e0456389fa 0x22ee1dd88ba8f83 0x21924aec0a312b9 0x13f444b4865877a) (w 0x25be281896e912f 0x23ea301c3bd0c05 0x140c38248fb89fe 0x1fbe27e87ee8e0b)))) (q (q (q (w 0x22f2460c3931181 0x118c4ad43bb8776 0x139628184e4917b 0x24aa392c5010e49) (w 0x1c48a492b8a02 0xe8e1de83a2922b 0x2112302c3bf0c09 0xefc42048458a02)) (q (w 0x20ae283882a9083 0x1132385c4ff0e15 0xa34264495b82b6 0x132424a499b8522) (w 0x74424499d8e8e 0x267e08188769093 0x268600180050189 0x1bf24d1c3c307b1))) (q (q (w 0x1d9415d442b8856 0x8f414d82ba934b 0x26a611e82ba934f 0x85a4d5c23d01d9) (w 0x1408449ad83ee 0xb2c36449af83d2 0x7410c49b18d5e 0x219643286529367)) (q (w 0xcdc4dac0e10c0d 0x1b241f586dc936f 0x26ee250857a9373 0x12521fcc31907f1) (w 0x11f426e49bd87ca 0x13740fc8216937f 0x26560eb89949383 0x270e36283eb0db1))))) (q (q (q (q (w 0x271636083eb0d9d 0x106a4e3c2a309e5 0x83413449c985e6 0x27360d689849397) (w 0x1d742d3c5a704d5 0x20ca4e7c28d01d6 0x6cc3d749d18872 0x274e04f82168f5f)) (q (w 0x13d24a4c1dd1291 0x3fc1e449d58886 0x77443889d7933a 0x110c261889893b3) (w 0x277607081ba93b7 0x21c2218c3390861 0x6024efc89f0236 0x75407649cb9396))) (q (q (w 0x278e0d0889c93c3 0x1aae30c83370d55 0x279636b849f0da5 0xa343ae81790575) (w 0x27a60a7813693cf 0x19fa4f5c2f90731 0xaea33ec67d093e 0x27b6127867f834a)) (q (w 0x126a4f7c3eb099d 0xd4424949f1810a 0x10924fac49d13e7 0x6c44f04885910a) (w 0x1f413841b18356 0x21c4011821693ef 0x278410b49f983ba 0x224fdc02301fa)))) (q (q (q (w 0x27f600e807d0082 0x13ca4ffc1fd0929 0x9cc1344a018aca 0x263e4ae898e9407) (w 0x13cc27a88b90989 0x122a502c1fd1173 0x7c4d9481d903a 0x281e16b83349367)) (q (w 0x28261c5839b0149 0x131e0ee81d5098d 0x13d2505c09f0c3d 0x283e45c8a0d82c2) (w 0xeca508c1950c0d 0x28410b43b385de 0x285608282149427 0x85c10c80ff13c1))) (q (q (w 0x286613082ba942f 0x158e27e85f30ac5 0xe961d2882d09d1 0x1bc4379859f0be2) (w 0x1d6c1f583d889d3 0x20b620188ce8be7 0x196250dc2cb0ca1 0x25c3704a1d88b2)) (q (w 0x147c24546e18456 0x287e149826a8a3f 0x1372510c13b11e1 0x11fe15d84f108fe) (w 0xf0c4c185d90915 0x222c23f45d98392 0x11fe15d81ad100a 0xe1a402c29d01d9)))))) (q (q (q (q (q (w 0x137223fc47f053a 0x232c23f488b8966 0x288e3e5847e9197 0xa7427884d70901) (w 0x232c51181ad08fe 0x232e05a863688ff 0x2492511c3bd0ca1 0x197407a81710aa2)) (q (w 0x1cbc19645518cae 0x4c432c472f82e6 0x248e49184fa924b 0x163a512c351075d) (w 0xdc4884a2789fe 0x25ba488c17502e2 0x20aa28cc1930a32 0x64c1584a29846e))) (q (q (w 0x28b64fd82189457 0x113a517c1c70415 0x90c10a444f863e 0x247e1a2891e9463) (w 0x1efe3df86090d39 0x1c4433c80f50d81 0x89c4014a3382ea 0x1dd421181489007)) (q (w 0x1f3e07587ce946b 0x28de27f83370bd9 0x4e2457c8af0bb9 0x22bc2574139806e) (w 0x4e40ba44af83e2 0x120c4c9413982e2 0x5cc00780f8915f 0x3ec07640f982e2)))) (q (q (q (w 0x144429880f89473 0x28ee2de84168a63 0x289a1fec3fd09b9 0xf6251ec4291476) (w 0xc0436f43f187e2 0x67449f4a3f8cc6 0x126c3a383589483 0x13ac20883a69487)) (q (w 0x1d242cd83a4874f 0x29160778180874b 0x12c2523c42709e9 0x7dc3d0436386c6) (w 0x1e8625984f28963 0x13ca524c1c90ab9 0x27ba525c2bb03fa 0xb941fd4a4d8a06))) (q (q (w 0x11ca527c3d907ba 0x4c43d94a518852 0xf1e1e383dc8f67 0xd8e2458363091d) (w 0x143429685dd078a 0x100446243c58a22 0x294e04381e2918b 0x295622c83cd07cd)) (q (w 0x22c252bc13104b1 0x1de12e825900ee 0x25aa458c3c31479 0x123a51ec81903f2) (w 0xbac4504a598786 0xbac20348a19116 0x13ca43dc87b080f 0x1c3a52dc4bf03ee))))) (q (q (q (q (w 0x75c426473f8e7e 0x212e425843694bb 0x1d0252fc311086d 0x12fc2794a618326) (w 0x106a532c0ed14c7 0x299e1e185fd0f56 0x29a60fb81fb0429 0x25b2447c1df111d)) (q (w 0x15de28283eb0aee 0x264a3d4c2f30f51 0x228c1cc4a6b81f6 0x4c448b871094db) (w 0x190c24f8646922f 0x64402d81728c87 0x1e560c887948c8f 0xaa2537c4970cb9))) (q (q (w 0x29c6135827102b2 0x1e42414c82900e9 0x14b41e34a738596 0x22740ab87e2878f) (w 0x1bcc2b387668a5b 0x18cc46c86208ecf 0x18cc3e186248c43 0x18ce04b861e8c4b)) (q (w 0x223e1c4b30b45 0x524478489d8a96 0x1c0246cc1e7000e 0x169c1344a758596) (w 0x29de14b89d48b4f 0x29e630d82270c15 0x213a53dc227107d 0x169a210c04b0842)))) (q (q (q (w 0x29d432c484f93c2 0x1b5a53ac65d0cae 0x197a53ec6410512 0x197253dc64b14f6) (w 0x1dac48f4a7f8966 0x6f42ae476b8f4e 0x2a0e07f89929503 0xacc077821d0431)) (q (w 0x27e40044a8582ea 0x2a264f08808950f 0x2a2e0018005018d 0x29f6157870f14f9) (w 0x332546c1f901d9 0x1b3a066c003000a 0x64c401478d8f1a 0x141c5304a8f8a0a))) (q (q (w 0x2a4607a865694c3 0x1ab2549c1d904d5 0x15e233ac675044e 0x15c19a411f823e) (w 0xcfe19f85728af3 0x22e254ac0f51345 0x276a2f7c2910bde 0x27bc3674a97853a)) (q (w 0x13ca54cc6c10d96 0x284432d4a9b8536 0x2a762a281751423 0x6ea54fc1ff0929) (w 0x196a550c0e901d6 0x1c2e32686610e16 0x1a32494c1311251 0x232c3fe491d923a))))))) (q (q (q (q (q (q (w 0x2a960d682ba9547 0x46c0928871119d 0x264a553c24101d2 0xbac4c34aa994d2) (w 0xf9440980ec930f 0x774438889f0a66 0x108c41c4aab8486 0x171c03e81e10fda)) (q (w 0x85c07f80a5000e 0x7860ee887113f2 0x223254bc0eb152d 0x743ee4aad851e) (w 0x3f41ab80a4955f 0x90440782170936 0xe0c01389089563 0x238c40d4ab38432))) (q (q (w 0x1c6416087f0956b 0x3a44eb880e8e33 0x25241f283c893af 0x77410b87dd0486) (w 0x90c4e088ce956f 0x1b5c3f786d29383 0x1a4409886d09573 0x1e3445886d49577)) (q (w 0x1b7436c86c70d9e 0x2a0e0748a829163 0x2af612189cd1511 0x1b524e7c1d5139d) (w 0x101c4674ab99572 0x90c40481d5080f 0x904074882c957f 0x2a9614e8aa49583)))) (q (q (q (w 0x124a44cc49d1131 0x22a2561c4b3104e 0x12cc40c48a9853a 0x2b1e1f586f4958b) (w 0x854404811b0575 0x111c1b487f09593 0xda627984f5098a 0xa7421e84c31151)) (q (w 0xc6c14e844c887b 0x1e7c19a87e509e6 0x90454344c386fe 0x29743f680ed0b8e) (w 0x11c2328aad0846 0xa4438681dd04d6 0x22a63cf84f28847 0x85c10c811b13c1))) (q (q (w 0x75c0764a8792e2 0x24e43894aad9012 0x1942565c1691422 0x24345584acd88be) (w 0x1ecc46581bd0caa 0xaec139829f0ffa 0x2ab432c81b30262 0x5a4552845112c6)) (q (w 0x2b0455e4ab18c9a 0x2b460ad8832959f 0x6ea569c2910e1a 0x7fc43a4ad582c2) (w 0x173c49f4ad79542 0x26bc4c94ad9832a 0x279437449af9012 0x24ca56dc6d30d96))))) (q (q (q (q (w 0x1b2436286c1093e 0x3fc07649338d86 0x2b7e22a865095bb 0x1e2a544c9271511) (w 0x230c27d478b81ce 0x233c56b84dc95c3 0x59e0b3844e95c7 0x24f2227c1690f7d)) (q (w 0x141c52047bf877e 0x290623f8a96927b 0x1b8a21ec0eb0879 0x141c38746e380fe) (w 0x25b6281896c8e1f 0x26b254bc47f1581 0x3ac4ed49ad83f6 0x1466283851893b7))) (q (q (w 0x2762560c243119d 0xefc53a49d981d2 0xef61de897e877f 0x1e5225cc4b90fe9) (w 0x8f44f347958a0a 0x200e282880292ff 0x1b0a2f6c4ff0bd9 0x21b24f3c6d515b6)) (q (w 0x21b61d7835b0582 0x29d636a89e509a1 0x17ba56dc8b71091 0xa444e784f502c2) (w 0x2b9e098892295cb 0x2ba614d8aa11351 0x10c20abc1570291 0x11dc25684ab0472)))) (q (q (q (w 0x10c626684d308e6 0x1202575c24112e1 0x1c441eb818307d2 0x1efa388c05b0596) (w 0xedc1454aed8b0a 0x139411884e70772 0x187c33086370852 0x46432d83f50cb2)) (q (w 0x17c43bd86ff099a 0x195a145c6f30bc2 0x1dec32d870508b2 0xa2e32f865d0516) (w 0x85432880ef077d 0x1d6c24581bd08aa 0x114c2ff87690cae 0x1dec22886ff043a))) (q (q (w 0x197c329865d0516 0x1942145c0db01be 0x10a451b896d11ee 0xede303865b1422) (w 0x11541dcca1b0cad 0xede1db8453077f 0x196422c845b0771 0xebc32a43b7876e)) (q (w 0x19343b188f30162 0x23de3308659156e 0x196c50883eb0861 0x23dc22c84510cae) (w 0xddc1b8808f067a 0x14742e485e1076e 0x1bc427d86f30b2e 0x197c30f86070cc2)))))) (q (q (q (q (q (w 0x85a1dbc6530c6e 0xedc14548f7856a 0xede06f80e101b6 0x2b9427987b712e1) (w 0x121c20d47b78522 0x1edc32681311002 0xebc1d680b105de 0x22ec1b98655067a)) (q (w 0x1bcc2f0865f02d2 0x163c2de86f10b2e 0x13ca3dbc65d0cb2 0xfcc0de848b093a) (w 0x286e14884170256 0x196c32889b708e9 0x195c229845f1422 0x13d42138a1b0eb6))) (q (q (w 0x196432e80e10522 0x11543888650956f 0x26ea388c6071422 0xd141dd88870592) (w 0x164000858305ee 0xc44388817300b6 0x1d6c5338983084e 0x1bc42cb86530c0e)) (q (w 0x16f42d784fb0a8a 0x1964098865d0b1e 0x114c22f8aca80b3 0x193402c86571377) (w 0x1bcc2e480e1156e 0x163c2de84fb0a8a 0x24c32c85ff0ed2 0xedc32f87b7012a)))) (q (q (q (w 0x16632980df0c3e 0x196c27a842712d9 0x173c148865f1422 0x38422c865708a2) (w 0x1ede22d8650812b 0x2a0c32b83eb127e 0x1bcc07685c90482 0x11445748a110cb6)) (q (w 0x5a402c843d012a 0x197c0708607076e 0x256569814880b3 0x774386826b008e) (w 0x5a455bc291087b 0x109c24e84ee95a7 0x284432d896d0e0a 0x1bfc44c80ec95cb))) (q (q (w 0x2ac410e8241056a 0xf2432b8a5d15ca 0x16456986f30b92 0xedc32f80e101be) (w 0x2b4c27d85451376 0xedc02c80e10cb2 0x26dc576893e80b3 0x196c328893907d6)) (q (w 0x114422d86571422 0x384303805908b2 0x2baa02cc6530cbe 0x215c4b4815b0bde) (w 0x22a21dbc29109ea 0x25ea2f7c9cf0522 0x126c1d783ad03be 0x194421488f89133))))) (q (q (q (q (w 0x181c508893f08e6 0x1d7c32d89bb8cc2 0x2b3c57183e90b1e 0x164070824302d2) (w 0x230c2138710959f 0x19643ad81311306 0x1c4443083988e23 0x17c414084850caa)) (q (w 0x16bc2de859f0a3a 0x193432b86370e72 0x13ec37986610cba 0x90c567858f0de2) (w 0x121602c80e101b6 0x284432d83e914a1 0x1984121816915c6 0x163c3af865908a6))) (q (q (w 0x121402c80e108b2 0x109c41944858ca6 0x17fc2de87691436 0x197432c875b0b1e) (w 0x24e44db84328e23 0x196c388845b0ca2 0x116c49c443381c2 0x4c439c865902ea)) (q (w 0x193407789230b1e 0x195c50884331326 0x5a40708ae90ca6 0x228c49788328867) (w 0x11fc12184328e23 0xcb2219c48500b2 0x11d42c489070822 0x26dc2c784fb0b92)))) (q (q (q (w 0x196c32c86510de6 0x25c422f81831272 0x116423f80e10486 0x218624280590866) (w 0x284432c8ae70c99 0x1164430899301de 0x11fc57482430866 0x5a424280e100b2)) (q (w 0x90c0f08aaa8867 0x28443c5880883c3 0x9644618813037a 0x196432681310502) (w 0x13ec28e86610c6e 0x121612181690792 0x289c4db85890f7d 0x198432b865b0ca2))) (q (q (w 0x114422d89390ca6 0x78407080db090a 0x5a402c80df0866 0x230c2298a10890b) (w 0x196432681310502 0x116427d86610c6e 0x38406d8243090a 0x16406f843303c2)) (q (w 0x4c4570448582d2 0x1e2e32c864d1422 0x1e2c409c43b0731 0x12cc27787a104e6) (w 0x10cc0f0848508fe 0x37c070824302d2 0x173c4b6405980b2 0xed42b141e18852))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c1da86388867 0x1bd43f789b8890b 0xa3455380ec8b9f 0x49456047ef82ba) (w 0xc3429b486181d2 0x4c428b841901f2 0x9fc0e840f98852 0x10a43d9813104ba)) (q (w 0x9fe05a88fa83a3 0x145e31e80b50d6d 0x192229bc1a50c91 0x179437748fb88c2) (w 0x117432445e592da 0x286e0ed8008920f 0x84a3bec3c30ef9 0x5e409f80c700fa))) (q (q (w 0x270a528c26904d6 0x24ca2e7c6f50b9e 0x25e237ac6c90502 0xed432149c380b2) (w 0x139c35e84eb09ce 0x173e2e78ab88c87 0x1af64ce897f10e1 0x144a553c5130c91)) (q (w 0xa2c32482b9132a 0x2b1c32f428b80b2 0x265610e86570cb6 0x1532145c28b0576) (w 0x66407283150672 0x181c3e085d10862 0x17842e482390cb2 0x12ac30f86f30be2)))) (q (q (q (w 0x2b1c38281f107d6 0x195c32d86610cbe 0x164324845d01c2 0x118406f828b04e6) (w 0x20220ccc0590c92 0x7744a4845713ae 0x6620f8c4510792 0x17244dd41999386)) (q (w 0x19840f086588473 0x78632f865b0cae 0x27a2145c8210429 0x133c088803d03de) (w 0xf6420a841709ce 0x16a42db87490dce 0x11cc2e485cb0b9a 0xfac21483c3093e))) (q (q (w 0x19bc332866b0cce 0x2842218c6690cda 0x8e20f0c1e101c2 0x195c32f86f307d6) (w 0x26ea11cc0e10cb6 0x196c32f865707d6 0x173637384cc8b97 0x267211cc2390c91)) (q (w 0x20860ee83c9139e 0x85c10c81d51471 0xec432149bb93c6 0xf0c28f46438852) (w 0xfac23886ab093e 0x17cc32b451f8852 0x85407785f38cb6 0x16b428981d50d57))))) (q (q (q (q (w 0x147c32c49c38bfe 0x85423181bd13ce 0x24cc2fe85d70b92 0x28e437985f104e6) (w 0x270c15d828d01c2 0x8e4330865f13c6 0x173e10e85ce8a3f 0x1af228fc65f0a3e)) (q (w 0xf2428f894903ba 0x192211cc23908ba 0x1bd431e41e183c2 0x259c4b6451f8d12) (w 0x17c42e480db0a3e 0x128415e451f8de6 0x279c28f86608d7b 0x60c0de85fd0bae))) (q (q (w 0x17fc2d686ab0472 0x1bd61e186d08a3f 0x28dc4e1c4630d59 0x1b7436a86cf0c36) (w 0x7840c181a70a3e 0x21c42383da834f 0x264c0f480ef0422 0xfac35581e183ee)) (q (w 0xfc20f4c5ff0b5a 0x221c10a836101de 0x10bc1e181bd0386 0x1a342b184e7085a) (w 0x1b4c4f286cb13ce 0x175c2d6893303d2 0x1bcc2fe85ff0be2 0x78414541e984e6)))) (q (q (q (w 0x26e41e185ff0b5a 0x1b6c36b86d10d92 0xfbc1f686fc8517 0x4bc55480ef07b2) (w 0x105c25384a5061e 0x16bc2de84e709d6 0x289c21483c30be2 0x1b1c34786cf0de6)) (q (w 0xa2c0f486d90daa 0x66411c82bb04e6 0x69e2e7812f834e 0xc3c1b284a70df9) (w 0x7a614088db09ce 0xfb40f480db0c89 0x5341e1842907de 0x289c2de86f30be2))) (q (q (w 0xf5c19289c283d3 0x16f420a81e90ba2 0x289c21483c30b5e 0x1a3c36788b101da) (w 0x1b6436e86d50d8e 0x4bc11e8241034e 0x27cc242412f8472 0x69e27384eb093a)) (q (w 0x7440d380d71239 0x60c0c482bb04e6 0x120c214896d0e36 0xf2410086610cb2) (w 0x17c42e484fb0a3a 0xce40cf40d78de6 0x14a407285470a9a 0xa9c0a68ac70226)))))) (q (q (q (q (q (w 0xd941f585d1062a 0x9cc27384ad0f82 0x39615580db0852 0x75c10b88270931) (w 0x139c24e89f301ca 0x25b40c182bb04e6 0x198432c81990852 0x1bcc2e485f101ae)) (q (w 0x4bc11c83c90332 0x27d435b40d78cae 0xa0446d83b509ce 0x62609888c281cb) (w 0x2b1a06bc0d70cb5 0x18f20cfc0d7043a 0x1bcc2f880e501b6 0x1b2434486c10852))) (q (q (w 0x8e41e48199033e 0x118c38c40e5825e 0x1aea0cfc9f306a2 0x1ecc47981bd121a) (w 0xe9c3fe41a78502 0x67c35d83b5016a 0x1b5c14081a70cd2 0x17c427d851d0d96)) (q (w 0x67e2fe859b0de6 0x1a340cf80db0c81 0xf240cc80d701ca 0x35e32f812f0472) (w 0x1d7c072c0e10b95 0x1174324865b144e 0x29aa06bc66101ae 0x28dc328412f81d2)))) (q (q (q (w 0x67e32c8a110c0e 0x67a0d3c52d01d9 0x35c22c845f01c2 0x118432d86610c92) (w 0x90454140d781ae 0x194419b870a833f 0x24e432c8a110c0e 0x19541da827e83a3)) (q (w 0x7a632686590c6e 0x197431b84330ca9 0x18dc14082398cc2 0x196a13fc6610c9a) (w 0x74432d428b83d2 0x8e406183ae83a3 0x28c3d7800904e6 0x8e610b88091426))) (q (q (w 0xcf411c821d0dfd 0x1d6c2458489037a 0x175c32b865d0ef6 0x35c0cc84510bfa) (w 0xcf41d9423981b6 0x221c20d830f8162 0x14741e181310ec6 0x9fc2fe87ab09f6)) (q (w 0x193432b86370cb2 0x36c32e8649093e 0x8e406b84510cc2 0x8e606b84530cbe) (w 0x195414081311545 0x193431b86610cb2 0xc561a8889884ff 0x66422883c904fe))))) (q (q (q (q (w 0x8e406b81f10c92 0x115c06b845301b6 0x90409740d781ae 0x7c602c86488333) (w 0xa4427a843b0f8d 0x7c606b81f10bde 0x9ac023845b0129 0x7c40ee870d0846)) (q (w 0x2a2204ac0d70522 0x1ebc4ed80ed047a 0x114421e41f18522 0x35c148809503e2) (w 0x283c0bd875c812b 0x224c27a417b8522 0x36c528871110de 0x1304109807d0f5a))) (q (q (w 0x13cc4f08a1f12fe 0xae40d081a5141e 0x7c606b80950522 0x118c06d8369018d) (w 0x25a451089cb0082 0x90427a80ed076e 0xa440f889711352 0x820f8c09501ae)) (q (w 0xfcc4e5820f1402 0x26a412084f512d2 0xa44231817b12e2 0x25422e81f108ba) (w 0x203c076402181ae 0xf24426817f0276 0x8422e81dd0e1a 0x35c148809508ae)))) (q (q (q (w 0x25638986588043 0x196c32f87050cad 0x5ee06b84f3093a 0xc820f8c8371011) (w 0x24199844700a6 0x3b43e4838305aa 0x14e10781df0922 0x84e070878b0c91)) (q (w 0x181c32883eb15b1 0x116c32b865b0cbe 0x9cc15a821301c2 0x5ee010864902f6) (w 0xaec0be898d09e5 0x264409780ed0536 0x2654010817b01ae 0x84e49684f2825f))) (q (q (w 0x219a11cc4270bc9 0x194438282cb093a 0x1bc42cb865f0cae 0x118c1e4865b0ca6) (w 0x4be0bd812f08ba 0x60c4b6842709ed 0x2644076829b134e 0x1c143af821d093a)) (q (w 0x35c0cc858f158e 0x197c010817b0cae 0x9fe46586548333 0x13cc0de82730aba) (w 0x1934382849d092a 0x66418a86570cbe 0x4bc22e83c90042 0x196c06d80d702f6))))))) (q (q (q (q (q (q (w 0x8c404581f2825f 0x212c25181c304fa 0x4c44c1841b0622 0x181c3ad8187031a) (w 0x18dc32e86590c3e 0x137c22a8939012a 0x37c06d864908ce 0x197c3d5845101c2)) (q (w 0x17f42a2864d0cae 0x291c3d4408b89f6 0x19345588655056a 0x17f43d586590ca2) (w 0x22c18a845501be 0x16422883c901b6 0x84324812f01ae 0x17ba010c12f08ae))) (q (q (w 0x35c0108459156e 0x19242a08aca80b3 0x8422c845f0cb2 0xe0a02cc05901c2) (w 0xeb41f180490fd2 0x22e1a88315075e 0x114c010846100b1 0x43c4f440218042)) (q (w 0xf6420b803d03da 0xf0c3b084e70916 0xfac21886670852 0x17842fd85b70b52) (w 0x199437785e30e92 0x19a4336866b093e 0x29403e8996807b 0x8540bc826880b3)))) (q (q (q (w 0x1f72097c9e101af 0x21da0bcc1dd0b72 0x22220bdc21b010e 0x290a0c3c1db0b72) (w 0x254c438418d8762 0xa5c02080ed01f6 0x4fc38682710526 0x14ec158419983ba)) (q (w 0x20ac11b861e83e7 0x9f6372870e8463 0x242218ac34514b1 0x171c24d4333916e) (w 0x159c439433983be 0x1ec436843b78de6 0xf8e36486db1576 0x246a1f8c0871021))) (q (q (w 0x252c34944238b8e 0x10be22b87d8885b 0x1942218c08313e1 0x2722219c659077a) (w 0x1216349843d8786 0x198a19fc347067d 0x128e1c5849988be 0x1984392813111f1)) (q (w 0x193c0c88a6d0f42 0x34406c860701b6 0x2c432689a10c92 0x86c1d587c4894b) (w 0x128c22d83c90936 0x13ae44889c6895b 0x129633184630949 0xeac00e80250669))))) (q (q (q (q (w 0xf240ee87ed095a 0x128c252866308b6 0x1b7c1c5866314da 0x6f452b44a38716) (w 0x3bc2b3821b0ab6 0x4c427c81f30562 0x12b64f583b0894b 0x1b7c1c584a30cc6)) (q (w 0x13de51186548947 0x187a251c38b0945 0x187a28fc0d505d2 0x64c25282e9013a) (w 0x18dc13c845b0cb2 0x193c32484a30cbe 0x198c22a865b0c9a 0x197c32b851f0cae))) (q (q (w 0x115432d81930946 0x117c32786490cc6 0x87446144a58cc6 0x172c14087210ba6) (w 0x196c32f84f90cc2 0x147e50881310cae 0x14fc14e86e70425 0x3bc07e817101da)) (q (w 0x13d424e82388427 0x4a4556423989e6 0x8e415b82b5053a 0xb0c17582ed0426) (w 0x284428f8a5d049a 0x196c251865f01c2 0x1924098865708aa 0x117c1e487e70cb2)))) (q (q (q (w 0x268431b866308b6 0x129406d864d094a 0xbb61b3835a8427 0x36c00289a1075e) (w 0x198c2318213094a 0x24142f484cc8427 0x17bc330877b0852 0x196427c865d0eb6)) (q (w 0x117c32b83eb0c92 0xd6e32d865f0cc6 0x118c2518ab71041 0xd6c109866308be) (w 0x84c22a84a308c6 0x2bc1ce435b8cc6 0x20e43a383ab140e 0xc4fc81dd0fda))) (q (q (w 0x2be10986630946 0x193c17483950c3d 0x128c32f865b0cae 0x115432d81931146) (w 0xd6c32786490cc6 0x2be1e480af05d3 0x2ba1adc94913f1 0x2be331845f08c6)) (q (w 0x7c00e87dd05d1 0x198c05780670426 0x198c22d866308be 0x13d406889a080cf) (w 0x1f1c26483af1126 0x243c4f987ed070a 0x2be03384a306a2 0x84e17c82df0669)))))) (q (q (q (q (q (w 0xb6448c84630586 0x19c05180050712 0x28044ae846485bf 0xc6c1d889a101a2) (w 0x1f1c16087a51126 0x2bc03384a305be 0x84c3e342df8792 0xb641e480af000a)) (q (w 0x84e23180670146 0xe34118c2310cb5 0x193c07081d085d3 0x195c251865f05d2) (w 0xb7c109899f0c92 0x2bc03380a3000a 0x17bc07142138792 0x280216fc46311fa))) (q (q (w 0xb7c232895d04c6 0xc6c1c683b1017e 0x1f1c16087a51126 0xf2405780670946) (w 0x284438f42df8426 0x196c32c86490cc2 0x103c24742e989f2 0x1c8438e81730db6)) (q (w 0x17ac2a283eb09f2 0x12963cb85e10bf6 0x65430c895f0dd1 0x1e5c2f085fb094a) (w 0x1b3428586d0894b 0x1e5c2f085fb094a 0x27943e689e6894b 0xf433744cd89f2)))) (q (q (q (w 0x1f44364403d89f2 0x13e426684a50d8a 0x8740de803d0cbe 0x1f1402b89b30436) (w 0x1f1c17c88fd066a 0x9541e480af0946 0x1f2419e82df0426 0x118c03380a305b2)) (q (w 0x19643bd86e88427 0x17842fd82d98cba 0x6f410e84cd0f2e 0x1194081895d0432) (w 0x195c251865f0146 0x2bc03382df0426 0x175c16c42138792 0x5d410b853d037a))) (q (q (w 0xc6c24081830572 0x36c49c89a10762 0x1f1c435865701c2 0x255c077821308aa) (w 0x2bc43b84a301fa 0x19c00280a30792 0x127c09886cc85b3 0x5c41f184d10c9a)) (q (w 0x15ac37585b70dce 0x12040c182b30ace 0xb7e27c82ef0636 0x185430685150c21) (w 0x36449c87270c32 0x195c16f83b11342 0x197c16c864f046e 0x1f1c1c6861f10d6))))) (q (q (q (q (w 0x255c077821308aa 0xf24057887701fa 0x19c25180a3000a 0x111407642d98c92) (w 0xafc15c82410812 0xb7c4938a2c85bf 0x22fa16fc0a3139e 0x197433086370512)) (q (w 0x120418d83b1017e 0x75412981270246 0x8dc435821b0432 0xf8e32f861f0c9e) (w 0x5740af80bf01a5 0x6bc046848101c6 0x85c4fd81d5088a 0x57e16080a3000a))) (q (q (w 0x1f3c12981491299 0xf8c07e895702be 0x128c00182d905be 0x1f1c1c683c9015e) (w 0x115c10980670146 0x102c10c40af8426 0xd441e683e708a6 0x2bc083885105b6)) (q (w 0x1f1a057c0670146 0x57e1a88107902e 0x113c11b879d02e9 0x24e430f80db0c9e) (w 0x1924077838d07d6 0x36432b865b0cbe 0x250c4d0845b10ee 0x128c00284f90f8e)))) (q (q (q (w 0x19c05180af02be 0x84e21f8884835f 0x8f4120826701da 0x84a16cc2190436) (w 0x28c10b89fb04ce 0x4f609e821285bf 0xb6407e89ab05bd 0x57c17e813d1286)) (q (w 0x84e05780670146 0x87444284270e39 0x13e410d821904ce 0x134c376817085b3) (w 0x3b410e894d0256 0xb6407780fd05be 0x4f4109864f0326 0x196c32f864907d6))) (q (q (w 0x1f1c4a182fd0cae 0x57c25184f9035e 0x117403380a3015e 0x11640578451015e) (w 0x2be36f8067815e 0xba209ec29d09e5 0x904076813d01c2 0x8640eb8565043a)) (q (w 0x195c251865f0436 0x4f605780a30f92 0x6be52e880509e9 0xc6c0d7828b0cc1) (w 0x4f407e87c501b6 0x1f1c32480670792 0x8c4327413d815e 0x128c32f8649027a)))))))) (q (q (q (q (q (q (q (w 0x118c057838d0cae 0x2a2c06d8252827b 0x2574426885501fa 0x27e40ee835b0fba) (w 0xf242518003027a 0x143e4835d071a 0x28c03384f71232 0x1456d40af815e)) (q (w 0x6be22d84f6827b 0x13da057c0af00ce 0x2be057806708aa 0x19c109c45f09ed) (w 0xb8419a4067815e 0x2be18183b10082 0x118c03383390012 0x4fc13842318792))) (q (q (w 0x116c118866285b3 0x1241d642318cc6 0x19c4478009144a 0x41c1e442df86a2) (w 0x41e118835105be 0xf2408388270935 0x3b40c181288463 0xc421384470bca)) (q (w 0x127401f80610642 0x101417d8493066a 0xe241bf87c7104e 0x83c561865f1586) (w 0xf241188a5d0422 0x13dc32b809f08b6 0x196c03380a10012 0x206a118c1070dbe)))) (q (q (q (w 0x1b7c1c58385104e 0xf22118c231020e 0x41c11882e1835e 0x192406d81e88463) (w 0xb1437d865e83d3 0xe0c1c5849d0782 0x77c1aa84970936 0x2844465891685fb)) (q (w 0x192432a86590c9a 0xd76514864e86ab 0x13cc139835501b6 0x196a1aac6490cb6) (w 0xd541ae866103d2 0x5e43ec86490922 0xcd4231805700c2 0xe341bd865f0c3e))) (q (q (w 0xd3416182fb0716 0x196c17e80090712 0x41c36f82310cae 0x904327406180ce) (w 0x192410e80531056 0x132403388bd0432 0x1d64077838503ae 0x127437785e10b52)) (q (w 0xe2c32f8383058a 0x116c030849b0926 0x1b7c11886570cb6 0x13dc08382e1020e) (w 0x1d8432d4053820e 0x1ac2030c6570cba 0x10a428c41078ec2 0xeba118c64f046e))))) (q (q (q (q (w 0x24170c07d0102 0xeba17ec6df00ce 0x1f642e3834d8106 0x3da1aec6df00ce) (w 0x1bec2f0836f0bf6 0x19743ad877b0dde 0x118c1ae436f8cbe 0x19c00482fd0cc6)) (q (w 0x1ccc3d687f485fb 0x1c36f86631146 0xe0e06183b086bb 0x246a1b7c36f0cb1) (w 0xe641b743e388c6 0x195c451835d0ca6 0xbf402986df0cb6 0xbf6331845b0cc6))) (q (q (w 0xb521aec0670011 0xd4c473890905f2 0xbf4033835d0142 0x7840c485b086bb) (w 0x90432c864d1422 0xb54223827301da 0x171c0c384ef09e6 0x2ba43cf86490fb2)) (q (w 0x14c03380e108c6 0xfac17e84f70142 0x62632b865b0cbe 0x187c21382370a31) (w 0x118c324838d0fca 0x193c32f84f70cae 0xbf432d80530312 0x19c1ae80090716)))) (q (q (q (w 0xdf41d6418985fa 0x13e42e685f683c3 0x7a411842d587d6 0x195c0338649030e) (w 0x2841c6861f08c6 0x196c17e866109ee 0x19c00481890cb2 0xe2c32f418986ba)) (q (w 0x6ba0c4c2fd0312 0xf8a0c4c18906ba 0x6be0f083b10186 0x78600380670606) (w 0xdf43e388930fc9 0x3ac0b283688463 0x1fc41a587a5089a 0x78449d823086bb))) (q (q (w 0xda602982fd0312 0x3b403a89a701c5 0x5ec07d817d0066 0x10405e80670846) (w 0xc7c1d8838d0186 0x1e9415f82ff088e 0xda4484834b06ba 0x14c0c481e100ce)) (q (w 0x14c0f0893b05fa 0x6ba0bec18905fa 0x1c17e805300ce 0x13920d7c1890606) (w 0xbfc1d641e185aa 0x1fda16ac37d0f8e 0x11c42e485b70eb6 0x3da1aec4f90852)))))) (q (q (q (q (q (w 0x17241d685fb067a 0x127c1ae847105de 0x196421484f907d6 0xb5417e435d8cba) (w 0x127c3be43698312 0xcf4202c38b0cbe 0xbf403383691212 0x19740be86610cb6)) (q (w 0x6bc32b865900a6 0x6be24f81e082fb 0xeb422e82d50845 0x14c182806710a6) (w 0x5f617e818902fa 0xd520dcc1b900e9 0x38c42b8ae90f3e 0x130c02b861f0cbe))) (q (q (w 0x2ba406483e3028e 0x193c07080db0bde 0x1f9430f84471452 0x14c033838d0f8e) (w 0x196c32b8189000e 0xbf427b84630c92 0xc82064c17d0cbe 0x10c01f87e30896)) (q (w 0x1d24321403f8082 0xaec2d5827304c6 0x86407787fb0eb2 0xdfc3ec82e9043a) (w 0x7a401f8335058a 0x28a432780e101b6 0x187c17d84630c92 0x19c27c838d0f8e)))) (q (q (q (w 0x195c0c482fd00a6 0x197c32c865b09ee 0xfe0be80c90cc2 0xfa029c0d50c6d) (w 0x13dc22d82fd0716 0x594454403f82fa 0x1132064c7e501d6 0x228c3f280c911ca)) (q (w 0xb0418d838e828f 0x62622a803e82fb 0x28448541e18cc6 0x7a617f83828143) (w 0x2416a87c71236 0xb7c22b80670142 0x62427b803f12c6 0x62622f803f83c2))) (q (q (w 0x30404541e18cc6 0xebc1d680490012 0x78401f806706a2 0x17bc0cf80ec8117) (w 0x116423080c915d2 0x36c04580e1007e 0x241a987a285ab 0xb540e842df83d2)) (q (w 0x1184324845901c2 0x6243e382df007e 0x2b7216ac06703c2 0xdf41a8817b135a) (w 0x13bc2798893088e 0x7843e382df007e 0x2dc04542e980ce 0x12ac32e80f906a2))))) (q (q (q (q (w 0xfd41748661093e 0x1344269849d07ee 0x1bac2db86e70ebe 0xacc2b3856b0ada) (w 0xb543278193046e 0x80427c838d0c3e 0xe7c0f083cf00ce 0x1184324865f0cb6)) (q (w 0x19e01f84590cb2 0x19a045c2370e1d 0x62427b81e10716 0x19c229803e80cf) (w 0xf9a033c64b007f 0x5d416d83e901de 0x7440ca82df08e6 0x193c07086071272))) (q (q (w 0x1d7c23086491046 0x17ac2f486e50a8a 0x198424f842909a2 0x187c11587c709f2) (w 0x19c32f8663071a 0x193a05bc65b0cb2 0x2b2c41180f981c2 0x15842ad87390ace)) (q (w 0x19c12a81310f1e 0x28041f941898cb6 0x640dc41d18522 0xfa41f38101003e) (w 0x193c07181930e3a 0xb7c05f814903a2 0x19240c4864d03d2 0xec41bd80b108c2)))) (q (q (q (w 0x109c18d8893063e 0x196c05b80c90f4a 0x13e432c83cd08a6 0x8ac3e383850cba) (w 0xe2c32f838d0c3e 0x6622c80670cc6 0x106c22b87790c91 0xeb416f82ef0016)) (q (w 0x7240e5833d0c9a 0x3cc37480f70382 0x17842d485b70bf6 0x21ac330849f09a2) (w 0x187c11587c709f2 0x198c1c5865f071a 0x197432c83c300ce 0xd8415e40b78cae))) (q (q (w 0x10143b082e3064a 0xc2c1b6835d035e 0xf6440580150f8e 0x8ac3cb85e10b52) (w 0x19c331838d0c3e 0x197432c83c307d6 0xc9c17186bc8203 0xcf420a847101ee)) (q (w 0x8c43d28973084e 0xb1400a81010cc2 0x17ec3af880b07b2 0x17842f485a90b6e) (w 0x2dc32d83eb0f2e 0x197427c86590786 0x1f1c185838506da 0x197c1c6861f0456))))))) (q (q (q (q (q (q (w 0x195c03386630716 0x39432740158032 0x1d7c22e86491056 0x114432d87970bd2) (w 0x6432b8015115a 0xe141c4861f0456 0x197c03384f9071a 0x187a00ac6630716)) (q (w 0x19c11582270172 0x2de17c87c68033 0x1d243af896d1265 0x1c942b4856d0f1a) (w 0x2e612a827b10f2 0x187433786250ed9 0x109c05c86810d92 0x193c19087bd0c2e))) (q (q (w 0x31406c80db019e 0x2c401f84f904aa 0x10a40ca85e48173 0x19f433b88a50c16) (w 0x16a42f940cf8cf2 0x195c24f86ef0bc2 0x33c32b80f50cba 0x198422f803f0cb6)) (q (w 0x1f1c05c803d0cbe 0xcd423180570082 0x239c1d683b106f6 0xe2c22f838d016e) (w 0x19ea01ec01508aa 0x1b2c36986690bb2 0x8e432b40b98d86 0x13cc3de849d0172)))) (q (q (q (w 0x36406d80d10c9e 0xfe01f8255018a 0x229405f81d101c5 0x52432f803f0c9a) (w 0xdec19a84630082 0x109c47383ad0762 0xf406487e5016e 0x11541c6838b08be)) (q (w 0xf600a845b002a 0x117c32b836f020d 0xe6432f84550cb6 0xf432c86611146) (w 0xfe1d682ef002a 0xbbc22f845500c1 0x197c01f8367071e 0x198400a88a30732))) (q (q (w 0x1bda01fc03d0cb2 0x51a030c015147e 0xe64030803f08aa 0x5600a803d1146) (w 0x23d201ec3030705 0x17842d483d901ea 0x115432d879707d6 0x6422f86570786)) (q (w 0x196403384f70cba 0x1b7c1c580150cbe 0x5427b845b002a 0x24047883a802b) (w 0x125c0de8083040e 0x155c37384d1093a 0x8ac27c85bf0b76 0xfe033838d0c3e))))) (q (q (q (q (w 0xfc3fb84530cb5 0xebc1d6804905de 0xf041e4801506a2 0x19843f882c11036) (w 0x541a886590cbe 0x541a883ad016e 0x3e2030c499007f 0x196c00c8a110a32)) (q (w 0x196c214872111ea 0x64030865708aa 0x198432f86590cc6 0x36431b403f807e) (w 0x2e6098841a80c3 0x1dd41e0864d0c92 0x193c48685b71066 0x134439d87eb0bc2))) (q (q (w 0x6424e827301a2 0x1fc444984ef09ea 0xfc27c86590cbe 0xebc1d6804905de) (w 0xeb405b801506a2 0x198a05bc01506a2 0x1d12064c0b708aa 0x38419a8a1100ae)) (q (w 0x20ac37c864f058a 0x195c32483eb01ea 0x198c27c845f08c6 0x33e32d801900ce) (w 0x824072c6330ca5 0x118c32b864901ea 0x13442f5855708be 0xbe41ca87f5093a)))) (q (q (q (w 0x198c27c80c9019e 0x197c01f801900ce 0x3443f54019816e 0x198c00180ae807f) (w 0x11d2057c0190716 0x149c3af80a900da 0x1de42cc85950112 0x18cc110822906ea)) (q (w 0x5d432986370c3e 0x2a603384f902e2 0x14cc139814904d1 0x137424e849109ce) (w 0x1d242d683db07d2 0x314054853d0a7e 0x3d419e84f901b6 0x2400580670c92))) (q (q (w 0x2a610e86590852 0x12440958a0309cd 0xf4426e8417093a 0x1d242e4847307d2) (w 0x5d429e86eb0f56 0x2a4162833500ae 0x38406286071422 0x874112864f01b6)) (q (w 0x192407a866309f2 0x196c214861f00ce 0x1b40ba40a98cb2 0x3843038a1108ea) (w 0x159c055870f0c9e 0x153c3af87390a4a 0x2a410485530aaa 0x196c32c84f90852)))))) (q (q (q (q (w 0x39430f864901ea 0xfc3d0406d80ce 0x2bc03686610e9a 0x117c23186570792) (w 0xe6c47383ad08aa 0xe2c33184ad13d6 0x5200cc019002a 0x198a00ac01902be)) (q (w 0x5600c801508b6 0x103c0b840198426 0x193c0708a1112da 0x192407a8a2907b2) (w 0x15142d4875f08c6 0xfac2f585e10bd2 0x196c00c86570f2e 0x8ac32c84f708aa))) (q (q (w 0xe2c32f838d0c3e 0x116c00a80670dbe 0x24e200ac01509ee 0x1dd4324401981c2) (w 0xe140af88ac807f 0xb041a787f080cf 0x2a6312867280db 0x2ae28184fd0dad)) (q (w 0x1b52057c01514f5 0x1bc205bc4fd09fe 0x2a0427440c9802a 0x2112067c0b5002a) (w 0x3d44a040f7802a 0xa0406740f9802a 0x4064b3865a819f 0x1fda055c0ab0db9)))) (q (q (w 0x1414356410785e6 0x141434b41478d26 0x54379415f8d7e 0x6be25d80ec8313) (w 0x6e635685030d51 0x74636785030d95 0x78632f85030cb5 0x195a0f4c1ad0901)) (w 0x11440f042139016 0x8a622181e88443 0x8c607688c50791 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(10,95),(12,113262650056719),(16,1116998822741934174),(25,109962371203209),(30,120410416308363),(31,1859630),(39,15717511525130361974661126),(41,1253404),(44,64684468167423723425685638),(48,1187868),(49,6494042137350181625991),(51,9335169523211935867080),(54,1094503367010066638),(59,6368958884011645846577117779017768),(61,126033542186047456325828627),(69,11806461204855794294809),(74,11142887365099632590862),(80,69521315270132644193656966),(84,9150449851754151936057),(85,1135043461646393468),(87,1116992771736477756),(91,136355549028477),(92,13355924648406880313391),(100,3506304),(101,105558351282222),(102,119859250946183),(103,73446966471072129072193565),(107,56826413432934087280435375),(114,117657945169943),(120,31131758528153741401669642),(121,13208413748962376736809),(123,68723839295536),(124,4722830383870988599310),(128,131957099831405),(131,109412398870107956041179215),(143,126455515504777),(151,465521978842596042451436535976),(154,13355924648406880313355),(155,17531343052985563827470346),(156,747805852612901954708832616486),(158,1089990971020664967),(163,1117005970171502670),(171,1053939631262097546),(175,1117012567241269338),(179,138554573168781),(188,73450729886136376067539078),(189,8929174493463661822102),(190,1090001416650145997),(195,69520134534379144305860742),(196,3383424),(198,73450582433791421959061650),(204,9335146978823103701131),(207,8929264569304701395113),(211,7121285486749355933850),(215,1139545412208001192),(216,7121285486199533084817),(220,1117024662808698958),(223,17833685210871661313736710),(232,1117024664687747178),(233,34456525915544702910005266),(240,16644964481),(244,1085497268139204781),(248,8486331036855090684078),(249,38688024574640084908064806),(265,13208904651218371756102),(272,16644923521),(276,1139543212446720173),(278,11806492703664504217625),(280,75264635336085756714582188),(285,36269877760486248263516184),(292,106115288629401),(294,120410416455834),(318,1950120765420929071),(319,119857236893723),(325,72544183234991230370684975),(364,842270998598467723),(368,14698078355),(374,133055269986450),(391,120402093891611),(394,111829881547431942942285874),(396,198465338834984),(409,599232500292500697545736077446),(412,8966153571994233585811),(413,3099417838839076028432),(415,34759827421229969580310534),(422,120410617569427),(429,76171477315281164759916679),(433,921139219441970303187357696050),(451,139104932995244),(455,1089991520709935306),(460,2040012),(465,4722848418613416312911),(466,69290938346567771454956415572857290778),(467,517286689427102108695301729244003095109658),(473,120410617364555),(475,9334629028576098787384),(476,126457662332999),(477,1540294300586926150),(478,12765628834750780792858),(479,132506586898503),(482,61479310120983581885907971940762877992),(483,117581244339748101828427814),(504,116010826260627),(505,1139516821147631786),(508,36271648864101102147436584),(510,1121530463808970936),(515,623997044361407791257462669480),(516,9150670557825929183400),(528,130305953980587),(529,599232500034115663481835536518),(533,279807396055062014500664606760),(534,8486466157489234174016),(535,8892366572059559641222),(536,133605830647955),(537,12766200854575686836250),(538,37480722275684918531293224),(542,109412029908202684592807978),(551,1080969473349263407),(575,139104932995265),(578,7342742365850772844723108072390698),(599,297140974715081595626671513649),(600,16980025523),(604,9335147007963584700620),(606,119853948723275),(611,9298262511619103187123),(629,9335151485171711508636),(637,28992077918),(644,213856219643910),(645,13651153631026661179442),(646,224853617901608),(647,222652312666118),(648,213308745809960),(649,106114953126063),(651,8486484144393913065499),(653,2810167),(654,3547451),(656,3514641),(657,216057524879400),(661,220455571390504),(663,179773641162792),(664,6125540256393235927987932551790632),(665,869297544769192109),(666,164380478373928),(667,106114751733806),(668,218258695880776),(672,20335034462),(674,3547439),(676,3186995),(677,103366643826827),(680,599232494425719926745372942378),(683,3547447),(684,128650578813027),(686,4722789854223926706202),(690,136355885244595),(695,38689795660247138023440432),(696,1544798451580813394),(697,3099395317538511470598),(698,1099011915446534354),(699,7627097171416228316220263823319101),(700,113813011087375),(701,224306009833544),(702,11806492703664504242205),(703,139101174472872),(704,181972664418344),(706,3023183),(708,3481935),(709,3514703),(711,28455207006),(712,1950089428668301334),(713,1364708341146238998),(715,3514711),(719,3514715),(721,9003105606939157643476),(722,139104597450957),(723,8633923006042299809964),(726,3449191),(727,3481959),(734,3481963),(744,4612194984016132948048),(746,102816753819802),(747,3416435),(751,1053958323832209555),(755,7084252354570109820987),(758,4612194984015461744688),(762,132504104632497),(764,38690090848697360352673840),(766,27918336094),(767,28186771550),(768,134702725243050),(769,4722884453457749270607),(770,34760417753075173089165326),(772,864786795631353905),(784,1116992773347090489),(803,11142189240628413808657),(826,9150512902143969075257),(831,869298094524981417),(857,1117010363989803073),(860,8634058074443668545626),(880,38690090808156164995727385),(881,103366643605651),(882,3547457),(883,3449209),(884,13651113095330943262770),(885,3383599),(887,1693419988130340967),(890,9298212923639857995875),(895,576527280542302264),(896,38689869460746878073749542),(897,118211594215559),(899,16980541501),(900,11142297321521979711530),(902,1094478076094898346),(903,1441214007528063023),(906,1094477525801844870),(907,11437526296992653131814),(913,139104596893867),(916,1099011914909311159),(917,1139547611231568050),(918,9335174029561348849864),(919,232756908816962640674497576974),(920,3449143),(922,3416379),(923,1085473625149415592),(924,3481903),(925,544999330948808760),(926,3449175),(927,4722875441308947120175),(928,576512433712496688),(929,38689426680315922522431502),(931,133605831123122),(932,3416445),(933,842269349062525062),(934,1139547611231699122),(935,16912490617),(936,16644571265),(937,1544791853705510950),(938,1134992872366907451),(939,563001634830286877),(941,133056611278947),(942,869297544702107818),(943,3481969),(946,1116994424628682904),(947,4722789856972504424465),(948,3449203),(949,287236849089221411937397956634),(951,98967926169768),(952,16926990841658739207225358),(953,8633918497494601515146),(954,1859759),(955,9335174031210079281335),(956,32340684347767820887670790),(957,138555109056627),(959,11142315338119445266446),(960,9150639008432972570679),(961,1630414672786972770),(962,1139547611231699154),(963,32644945066119525420056590),(964,1364623676401926186),(968,13208332681418425950255),(969,3121467),(970,11806461178466844139537),(972,16979501117),(973,105561236906039),(975,136355885498548),(976,139104933011644),(978,1139547061408858324),(979,11585073225236054728730),(980,109411771653779054783848495),(981,3416427),(982,1103514963975757970),(983,1085473625686335657),(985,38689574254271261716135983),(986,11437765008663691845682),(987,1925198),(988,1581080),(989,139104597057723),(990,1080959577744744497),(991,12322888959833724805134),(992,14020088508102268911676),(993,76473745663672971553325268),(994,113813010833543),(995,1761484),(997,136902151184556),(999,1116998273120706712),(1001,8634112159971199967296),(1002,1914089222441615402),(1003,1914056233065988110),(1004,8486326530506415587462),(1005,1135043461982617789),(1006,1094477526070509718),(1007,1094477526070542490),(1008,69520355895311878990446726),(1010,139104865894636),(1013,851278746333962378),(1014,1094498968359362743),(1015,76171513983568989845381297),(1016,1053962723422486732),(1017,1441220604597829661),(1018,1139544862251368652),(1019,13356005721448725102666),(1020,8966176068551893532811),(1022,4722789854223926640666),(1023,824257699399393415),(1024,4722789853673566847002),(1025,544987236320862256),(1027,109413756493959),(1028,8486331036855090659496),(1029,13208413754460270772294),(1030,824256049930616982),(1031,869295345343209638),(1033,139104932962539),(1034,139104933011692),(1036,9187577558973266985127),(1038,111834567592453638510764082),(1039,98416425255046),(1041,11806425149669825175577),(1042,101167352135815),(1043,14631461015),(1044,792325453943110301899748286524),(1045,4464621029224815722543),(1046,76171514204273958687506601),(1047,1121524415823511724),(1048,76473745668179318281838764),(1049,139104060186811),(1050,139101979893948),(1052,73450877460088965743984778),(1054,4722929496601049923644),(1055,576512433712496696),(1056,34760602292582301121044559),(1057,14698561563),(1060,118211594018951),(1061,37480832969660159670714408),(1063,70729097265501268822294696),(1065,129207314636939),(1067,1139516821147566234),(1068,1089975025887764626),(1069,8929066404872709161106),(1070,1855553419583356976),(1071,11806492736650255753272),(1072,76171514204247570341306537),(1073,8929210537655790026898),(1074,12618536779966422147151),(1076,70729097265498520244568235),(1077,1139547061408899277),(1078,599233709255209296722970951818),(1079,73148646149317541506957516),(1080,1094477526137757862),(1082,1121502422705299632),(1083,8929061901822569136274),(1084,1441220604597854256),(1085,76473745650164369345388712),(1086,139104060137645),(1087,139103993028781),(1088,139104932552885),(1089,8929070911221921120426),(1090,1090000867967975594),(1091,4722888963654916227154),(1093,1139547611231748280),(1094,8966176069101918019757),(1095,1094498968963309715),(1096,16980541613),(1097,130306826453197),(1098,1094478076094898330),(1099,1441220608355999797),(1101,9335174031211086119112),(1102,846779546229424262),(1103,73450729886136926427529384),(1104,76473745663680668939780273),(1105,1089991520709894349),(1107,9187564044322335940742),(1108,1139547061408465076),(1109,13651153627726985224245),(1111,6863017558368784269427),(1113,851282596369686674),(1114,1666430276136091730),(1116,626472622208523650349258932396),(1117,1540294300586926102),(1120,136905439797450),(1123,139104529907893),(1124,1139544312226742453),(1125,85768014356507),(1126,138554908754100),(1127,9298280542513306992820),(1128,1121523863249158325),(1129,104575551798932480008347677),(1130,116009685147786),(1131,32038674276311596202786826),(1132,4908922536848503224489126426689708),(1134,1747432393037717551),(1135,1819489987075645487),(1136,102816485294234),(1137,16309305557),(1139,14698496147),(1140,1094478076094881962),(1141,1121529913046163637),(1142,869298644482097320),(1143,106115557187752),(1144,103366643761299),(1146,1695790),(1147,869298644213710998),(1149,1892398),(1151,124258908258418),(1152,85770296107069),(1153,1103514961828012178),(1155,1925166),(1156,8486470663288824971398),(1158,1094498968963571890),(1160,6125438744705404038538038238920710),(1161,73450582456316567458594962),(1162,8929066404873044705419),(1165,599232499111764944048062873734),(1166,8855274904080005603375),(1167,111829918476942290041921591),(1168,1878064824006098994),(1169,4722789847626051567654),(1170,128646820257835),(1171,1085473625619234989),(1172,32340979549720044529565710),(1173,11806479192865622056977),(1175,1080994218401956017),(1176,139101979771053),(1178,139104597401805),(1179,79170139185167),(1180,113259361722383),(1182,13577312602188029632529),(1183,111225898279992691517685777),(1186,1441290432109838392),(1187,824256600088977543),(1190,102816753819818),(1191,76473487157030168680571050),(1192,139100838797483),(1194,134156727500975),(1196,1139544859902181549),(1197,1080994218401956011),(1198,968374537145409671),(1200,1139544862318100657),(1201,1974499),(1202,1139547611231781052),(1204,130304208887976),(1205,623997044361407791257462669479),(1206,13577348635934797389872),(1207,111225640025577860217970735),(1208,1139516821147680944),(1210,1974378),(1211,132495110955051),(1212,1974318),(1213,914332989407846546),(1214,9335174003719671251113),(1215,7121285486199667286183),(1216,79169199677487),(1217,13355929156955920621615),(1218,9187347846252058771629),(1219,15638061224),(1220,139104932995309),(1221,134704335896755),(1222,1103483076057931942),(1223,7932924208295196156042),(1224,1139516820946280621),(1225,8929061902373466046630),(1228,1103511113872875695),(1229,9150688559029829476539),(1230,9298276039463032750258),(1231,73146875099735434166681735),(1232,102265051635847),(1233,13208386729564038815782),(1234,74960522106096258035064984),(1235,1139516820879220912),(1239,599232499111769452597506064552),(1240,9298194954321929101383),(1241,101167351849095),(1242,1581072),(1243,106110456045647),(1244,9298276032309361516649),(1245,7121285486749557317782),(1246,1099011915244781735),(1247,1121530463808585905),(1248,76171514204269011489185942),(1250,9150639029324163661929),(1252,13355924648408021327914),(1254,9187564022332975931565),(1255,8633945524040772264110),(1256,1139543212648046779),(1257,968375087236792473),(1258,139104395690157),(1260,623996742166819330510323900585),(1261,9335169527061702738093),(1262,8855306447427124691112),(1263,73450729886136926427553966),(1264,842273747646120104),(1265,869297544769167533),(1267,7505115550093248009750285254524978),(1269,136903896195275),(1270,1121502422705234089),(1271,113643749955257346237980728),(1275,842270998262898835),(1276,1094477526137757831),(1277,6899911046515666509959),(1278,10403111055),(1279,1094498966681591986),(1282,5132063722038993922395282962063532),(1284,136899332292742),(1285,118209782145048),(1286,139100838830253),(1288,131951059410991),(1290,1040432681274720431),(1291,8523238036351483216022),(1292,7121285486749288890539),(1293,842273747645841542),(1294,1892458),(1295,1139513522210095258),(1298,133605361377434),(1300,4464621029224815648793),(1301,11806492730053185994799),(1303,11437247068317056942099),(1304,1121502422369714342),(1305,747786514375139103323181146126),(1306,124806113878154),(1307,37783101309054662545375249),(1308,824257699600760999),(1309,1914089222441812010),(1310,623997044361407791257462661287),(1312,1139543762806513837),(1313,8966135553199758000274),(1314,792729753094307879),(1315,16980082797),(1316,38689869402176441069002778),(1317,1139516821214765232),(1318,13872496542763753201720),(1319,891425031574052344718489354278),(1321,950361788171845811),(1322,1089998668676251814),(1323,11585037196439035723823),(1325,139104932503731),(1326,1139544311555612853),(1327,13429788193594314154028),(1328,508958439301939247),(1329,139104932561077),(1330,1139547607540269224),(1331,38689869460746878073782314),(1332,103916131229862),(1335,134154512908402),(1336,76169411027718040785748122),(1337,108202661326189092844003375),(1338,931007081019916751981895352376),(1339,139104395681965),(1340,9150404794861318774800),(1342,792357796324418884869007278127),(1343,139104933027954),(1346,6491118844266153752437046743785486),(1347,76471679376112044857458838),(1349,119857237680263),(1350,134702188298408),(1351,4464621024277013389359),(1352,126447528566823),(1353,1094478076094881946),(1354,108203104088588605979025455),(1355,9187568552321285021865),(1356,7626800101776696917023053826572344),(1357,139104597057717),(1358,15975961310911032246286),(1359,1094498966950027442),(1360,1080963428250927248),(1362,1139543209829400749),(1363,106114953125934),(1364,8929075414271926919334),(1367,8965959893569615552647),(1369,69521167673662056447795350),(1370,1135043461848514770),(1374,616566985831122729758635704488),(1375,41875732786451682312077987517155360936),(1376,76171514204269011489185972),(1377,9335174031210079535255),(1378,76473745663680668939780263),(1379,4722911480553876996152),(1380,69520355917831526730317998),(1382,1892430),(1384,1139516821147590827),(1386,8855504605810728960144),(1387,616568195125877223662843969680),(1391,1974350),(1396,76473413397076021429518480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa11cc0150e81 0x240433042bd802a 0xb6e00a8a6085ab 0x193a055c0b70155) (w 0x196a05bc6610a02 0x3d430542df89fe 0x5441e42e98c26 0xbee00a854085f3)) (q (w 0xbf63988a910409 0x5ca182c0150e7d 0x3d433d430b9272 0x542ff431f8d86) (w 0xc9e00a8802864b 0x19621a7ca8b04d5 0x48c4504355897a 0x2254023870c86bb))) (q (q (w 0xd864c7821a808f 0xdda1b4c01506e1 0x541bc436f802a 0xdce00a837286e3) (w 0xcb21bac0150751 0x54197432d802a 0xcae00a832a865f 0x164a198c0150661)) (q (w 0x543ab4377802a 0xdee00a86fe86f3 0x17f21bfc01509f5 0x542c74383802a) (w 0xe5600a8800870b 0x17421d4c01511a5 0x5438043cd802a 0xf8e00a888687a3)))) (q (q (q (w 0x15721f3c0150e5d 0x5451b43f5802a 0xe9e00a83a687ef 0x17b2202c0150f65) (w 0x541d2440b802a 0x103e00a8a66874b 0x1d0a21fc0151245 0x543fe4447802a)) (q (w 0x11c600a8a8e8897 0x2b1a24bc0151491 0x540104499802a 0x128e00a87668043) (w 0xeda252c0150bf1 0x93c4674015802a 0xede23f80e90806 0xdba255c9890901))) (q (q (w 0x258c24944ad8b2e 0x396072864a897b 0x130e35a85010d29 0xae43e584450901) (w 0x155c103864a8993 0x130c07283730b32 0x87426d83990992 0x81e1c581bd0736)) (q (w 0x132634085010ce5 0x7dc076828f03c5 0x140434c41e38576 0x1d4c1b444cd8d92) (w 0x26c4280842c89cb 0x132426680f509ca 0x100c23e81e30986 0xe2c10384dd07d2))))) (q (q (q (q (w 0xcc432841e388aa 0xda4103c5950b12 0xc8417786530772 0x3b443a893902c6) (w 0x100c23c847d01c2 0x2dc12184dd0732 0x115c32481e303ae 0x1254043845308aa)) (q (w 0xe2c25e833d12c6 0x2920f1c3971136 0x4a408581790672 0x104c53940318062) (w 0x5dc2c485af0662 0xdbc1bb80f50b2a 0xc44fc80e50c96 0xaec22282a701da))) (q (q (w 0x196432b86510902 0xc649c83c90bea 0xc2085c44503d1 0x115422b84b70772) (w 0x192407080db0ca6 0x114c1cc80b708ae 0xe5c44d839b0716 0x11440f184d909aa)) (q (w 0x295a018c65d0726 0x1a6c31d86830502 0x16442cc41e38d46 0xee4325837101ea) (w 0xee41bb41e98cae 0x194c072864d1466 0x23340fc86011592 0x60c15c82b709ba)))) (q (q (q (w 0x11fc08584810292 0xdba085c6491272 0x7dc4d74207840e 0x81a1bbcabd1012) (w 0xedc1bb80e50772 0x11f415d86530906 0x38449c810b09b6 0x21bc177831b05fe)) (q (w 0x19241c9838b071e 0x1144229845701be 0x42e018848308aa 0x193419e88430f4d) (w 0x147439e83710c96 0xb2c3df858d0b0e 0x19541a281e8840f 0x23c1b941e98ca6))) (q (q (w 0x6f43258243042e 0x147439e825b0f4e 0xa041d485a10b3a 0x19341a288cb076a) (w 0x11fc32a86370cc2 0x194c085803101b6 0xe2c32943778716 0x3b414686e28753)) (q (w 0x85c51889fb014a 0x90c4e68a9713c2 0x11440a486008807 0x3b415d847d09ba) (w 0x249c0188483076e 0xddc44e800706ee 0xddc08580db069e 0x3b40fc89be869f)))))) (q (q (q (q (q (w 0xddc49382bb069e 0x23bc0188483076e 0xddc0188483076e 0x114c22a81e8869f) (w 0xd3c10e80e50062 0xe2c201810b0c92 0x37c018848306ee 0xb7c330410b88ae)) (q (w 0xa44125888283d3 0x1f2c4b8424b92e2 0xd3e0778a4e85bf 0x92e125813b05bd) (w 0x23ea16fc4ff0cc1 0xa443f74377832a 0x8fc4c683fc876f 0xc00380a4888b))) (q (q (w 0x11f6088817088f3 0x14c21fcc11907f1 0x1514542447d88fa 0x1d241c144bd8dca) (w 0x1326372837e8987 0x52266c1310729 0x22ec34b40158a0a 0x13960ed89f689b7)) (q (w 0x632274c49f0d45 0x196a0c6c1dd0792 0x197a27bc64f0a0e 0xf0c36744f9870e) (w 0x14560ba864889f7 0x13da28cc94d1105 0x141434d451f88aa 0x1acc34a45258d9e)))) (q (q (q (w 0x14141cc86c68a4f 0xe4c3a845058d32 0x2a631080a88a53 0x57c42084270fc9) (w 0x1f1c282852710de 0x149428f8147016e 0x2dc435845108a6 0xe640a3c65d0a52)) (q (w 0x12ac0ae838682bf 0x13d40a385a509aa 0x2de05b815f0882 0x2dc24180310ea1) (w 0x15c41b4403189ee 0x51e1ef83c8816f 0x57e22084390fe1 0xc921efc18910b9))) (q (q (w 0x193a21cc48b0ed2 0x19d434944ab87be 0x14160ce847489ef 0xe92067c3b5019d) (w 0x165c1b843a5876a 0x130e26184e68a3f 0x322292c2971261 0x24841c145278062)) (q (w 0x14b606d82a68a53 0xaea298c2410cfd 0xa344f18531025e 0x14c60188238825f) (w 0x234229dc7d50709 0x16f41c2454183f6 0x10a427f84c28a8f 0x153604381e68987))))) (q (q (q (q (w 0x1462182c5070609 0x7b40e9454f92a2 0x1274213857683a7 0xa4c30084f083db) (w 0x156e1018a4e8aa7 0xff22aec22b06f5 0xbcc29d43fd919a 0x258c54f85a68a77)) (q (w 0x158e0ec80eb08a2 0xdd22b6c74f0cbd 0x196432e834505e6 0xbda2b8c6510caa) (w 0x202c34c4577861a 0xaac13c85308b1f 0x12b625680c88a63 0xe2403345918596))) (q (q (w 0xebc2b2826a80cf 0xeba1c4c2910f76 0x3b22c9c3ad12f6 0xc41c145958a66) (w 0x151e2a3841a8b37 0x167634782270d05 0x5d2255c0310955 0x16a607785a185f6)) (q (w 0x5c216ac2d50471 0x13fc06445ab8326 0x4be11e812e8b63 0xeba264c4c910bd) (w 0x79a2dbc0c10bbe 0x9ac0ab8149130a 0x774203415784da 0xf0c21c440783aa)))) (q (q (q (w 0x194c45d86548873 0x16e6192873d0cba 0x16fe2cd85d71039 0x171e32985910cad) (w 0x113c18545cb8062 0x196c49f86068617 0x172e2e586508b9b 0x19722e7c46308c2)) (q (w 0x28640c045d18b7e 0x107c27a45138a26 0x55e42b81570ba7 0xc6c0b0841d0899) (w 0x16c220ec4f5075a 0x196c33088bb0b2e 0xebc32e86530caa 0x25c415d82ed04c6))) (q (q (w 0x2740518403011e 0x77450d81db041e 0x19641fb865085db 0x116432d86610c0e) (w 0x100c430840708be 0x77450d809d0146 0xbb410781b10306 0x13cc3d6841c8363)) (q (w 0x77420181db0362 0xedc50d809d0146 0x21840d341b185da 0x36c0d880c702ae) (w 0x77428982ed076e 0x26cc10881d503b6 0x1922063c20f1436 0x1d7c23981930b9e))))))) (q (q (q (q (q (q (w 0x193c33083850202 0xc4051808f0cb6 0x233c1f48a1b018e 0x55e0ea820f03ba) (w 0x8e434f84db0d29 0x135407681290306 0x13bc39e8273052e 0x27ac18d832509ea)) (q (w 0xc423283350732 0x3b4292872c834f 0x6c652a840107fe 0x6c40d384630b95) (w 0x23c0ea81dd02ae 0x5c05189b30422 0x286c063820f004a 0x193c41480e282af))) (q (q (w 0xa643728885063a 0x13d41bf827304c2 0x69e01883990876 0xc422785cd0ca1) (w 0x59c18e88848363 0x59c03a81b082cf 0xb540c9865a82cf 0x4ac18580d90c9e)) (q (w 0xe142a2875f02ce 0xfa4324803106fe 0x69c4678407024a 0x55c22e845908b6) (w 0x26cc04e8017018e 0x75410781dd1436 0x6d407141578732 0x135407682990902)))) (q (q (q (w 0x11042d2852509ea 0x11542e541678732 0x31c0ab816707fa 0x77450d809d0146) (w 0x31e107808f03aa 0x8e20abc6e90c7d 0x76c50441678f7a 0xf7a063c0c70006)) (q (w 0x91441641a7889e 0x86450b8a3c8363 0x77407682450362 0x28e20d8c0c703aa) (w 0x1b8c004412f825e 0xa344e78143036b 0x50e09780ed0eba 0x83e08d835d1325))) (q (q (w 0xa66372870f0cb5 0xfe216ac337065d 0x175407642e785ce 0x1f1410c42ed823a) (w 0x117c4198abe8617 0x118c328435d81ce 0x2041d785b8876f 0xa9c5048ac500fa)) (q (w 0x202407380db0716 0x90c22f87e11592 0x844011808f0042 0xa2e2c9828a87f3) (w 0x209c126c9a10499 0x841458a090732 0xff633080db00fe 0x2a844c9845b0f42))))) (q (q (q (q (w 0x84518824310ea 0xffe32483f901c2 0x28244f589a10761 0x117c1e483fd1586) (w 0x116c03f802101b6 0x28c412183ff1552 0xfe632483f90042 0x19620b8c92502e1)) (q (w 0x5c429e873514ae 0xbec0b843fd9422 0xff413988750306 0x85c0de80ef0c92) (w 0x8412183f90432 0x194422d80e10c9a 0x6ac43a42fb876e 0x1ac4da41ab853a))) (q (q (w 0x19241fe864c87f3 0x86410b81bd01de 0x46c15d82730f6e 0x9041fc821901f6) (w 0x19643ad80b887fb 0x2e629e87ab0cae 0xbbc05c8a1102e1 0x193402a83990642)) (q (w 0x2b4073838b08f2 0xa7c276865108b6 0x192415d8819158a 0x3bc07d811b01fe) (w 0x1561fe824107f2 0x238c161824d1411 0x100422d83c91586 0x49415d829f05d6)))) (q (q (q (w 0x264c03f86511116 0x3a41fe80551462 0x14b415d40558482 0x90407380e90236) (w 0x1edc14586608173 0x49432484dd1316 0x36c153887513da 0x28c403f80e901ce)) (q (w 0x90402a80b90432 0xbea02ac2fb03c2 0x261c44540b983c2 0x90c574845f135e) (w 0x2e402a83f90ca2 0x5c625f8a9a824b 0x90c4c8824d81da 0x198405c8055024a))) (q (q (w 0x115417d865b09fe 0x13f435640558ca2 0x11640f840b98042 0x269c0ea823d139e) (w 0x277c4308406824b 0xa2e12188751592 0x26ec063812f0429 0x6e2097c24313c6)) (q (w 0x154097802108c6 0xb0e0f080208373 0x28c417dc0c70431 0xf844e043218486) (w 0x19421f0c243147a 0x2a1c4b8816106ba 0x90c0dc80c707c2 0x31e02a82c30642)))))) (q (q (q (q (q (w 0x273c2d3829112d5 0x14cc328845b08be 0xc8412181b9018e 0x1dca063c0550586) (w 0x194423c807d08b6 0x27e410b838b1412 0x90c06f80c703ba 0x31e02a81b90586)) (q (w 0x258c22983391411 0x6c410b89fb08ae 0x31c4e6832108fe 0x50a0b0c24300aa) (w 0x27ec10b8161152e 0x11fc19089cd0362 0x50e06380550486 0x50c01089d10ad9))) (q (q (w 0x2e20b0c0c700aa 0x6e6063814308aa 0x31c0dc84550d5d 0xa443d7884e8373) (w 0x15449381610372 0x25c40dc4161818e 0x31c02a81610352 0x31c52080ec82c3)) (q (w 0x5860b08241047a 0x58422a80b90d5d 0x169a05cc143018e 0x26744cd83f312a2) (w 0x258c4e784950e8e 0x2e40ee845108ae 0x15602a80c70286 0x120426b89511339)))) (q (q (q (w 0x1254386815b0ede 0x2e60ee80e71012 0x57424084d71339 0x202405c8165052e) (w 0x2e60ee849501ce 0x49c4ce84ed0901 0x31e24a8123048a 0x12042768a0913b1)) (q (w 0x21c410b81f10242 0x169c07680c713f2 0xce42b184510172 0x258c24a845708a6) (w 0x943ee40b983ba 0x7c5574027804e 0x13940ac86e2803f 0x1f7c0ac82ec818f))) (q (q (w 0x18dc1d286608243 0x193a091c5690caa 0x48e0188123055e 0x2040638a350fd9) (w 0x2252063c00709ca 0x77410b821b0242 0x1dd41f281788243 0x31c10d81210862)) (q (w 0xf22063c1dd000a 0x86c1f281438f6e 0x13641ad415983ba 0x12540fe80ed052e) (w 0x77410d8217023a 0x6e61d5833482c3 0x267211ec7ed1486 0x1c344b484d909ea))))) (q (q (q (q (w 0x7f410d811d02c2 0x4760ee8217092a 0x56408e8acd02f1 0x6e4545411d876e) (w 0xf243f68027003e 0x24061812282b3 0x117c404821d02b2 0x31c328846308b6)) (q (w 0x29c405880e704e6 0x3ac14b81dd052a 0x26f4084412380aa 0x3a40ff8a6912aa) (w 0x6e6063800882c3 0x6e406181431485 0x11920dcc1dd018e 0x13b40cc8425066a))) (q (q (w 0x50c3f684950702 0x2ec02480410552 0x58405c812300aa 0x4740dc826503ba) (w 0xcd2020c0c70012 0x632024c0a50702 0x11943f68049013e 0x12c3fc813f0792)) (q (w 0x1043ef80090086 0x2b3405c811d018e 0xf2411e88388083 0x774328845b08be) (w 0x7c0138003018e 0x91439d86ac804f 0x255406580ed093a 0x7ec013816908c6)))) (q (q (q (w 0x1044fc80a3043a 0x77402a82730246 0x174c4ce4027823a 0x39c12285a7146a) (w 0x1c3402381dd01d2 0x94c51a89fe8083 0x2fc52140438f9e 0x77422f81590792)) (q (w 0x223432880a3018e 0x104021823f01da 0x6d44fc809d076e 0x9c44a80470e1a) (w 0x9e02a81dd023a 0x1a5a020c29906fd 0x1a6434a869f062a 0xc402040438d36))) (q (q (w 0x1a6421c869e8083 0x253a024c0310d36 0x256c226804b81d6 0x2e617d8214814b) (w 0x6d205dc0fd048a 0x42c0184047808e 0x42e22b85628197 0x10ba08ec2c10971)) (q (w 0x14050412388a6 0x50e280885e8143 0x61a0acc5071455 0x2942244161800a) (w 0x2ae0558a74814b 0x12920c3c5070add 0xa5c2a7418d8a06 0xaac01882b08333)))))))) (q (q (q (q (q (q (q (w 0x6e62818498836b 0x19a0e8c1d11531 0x10041e440678716 0x3d41f586e083f7) (w 0x8f606182d883ff 0x24da129c79b0c95 0xd9c437429581c2 0xc8c265886b0fe2)) (q (w 0x132c43587c700aa 0x3bc0de880e8557 0x151428e817714ae 0xbee2b6802085b3) (w 0x57c3e381af0f59 0xc8c53b87af0882 0x20cc3dd829100aa 0x57e17d83890182))) (q (q (w 0x14941f985650fe1 0xc8c076896910fe 0xbec41987bb00aa 0x10841b08862835f) (w 0x25fc260875d0976 0x1541918ae903aa 0x22a219cc8330f76 0x6bc120800913f2)) (q (w 0x30c060815f0672 0x57e17d82910712 0x164c3f8888f10d5 0x166413982d8835f) (w 0x4c407683690f5e 0xbac11483b900b6 0x115c329839d0c92 0x29740368351067a)))) (q (q (q (w 0xf2432c82ab035e 0x19340f0845308a2 0x384303815f0cbe 0x8417d80df01b6) (w 0x13d2036c0550646 0x1694220856511ee 0x57e03688270f8e 0xd6400280870245)) (q (w 0x1b4413836702be 0x2192091c0210ada 0x27242dd873d0f8e 0x15b4435865d0eb6) (w 0x27220afc131081a 0x16f40bb833107aa 0x97c2b087390b12 0x4c40af849b037a))) (q (q (w 0x2d422b864900b6 0x195417986570042 0x10341e4805500da 0x6a44d3406d88a6) (w 0x1ebc4f080ed0b4e 0x1b4326829114ee 0x25d4010856d081a 0x36c31b89b50246)) (q (w 0xa6c46340218586 0x228441989ae80db 0xa744c882bb15aa 0x3ac07382df0356) (w 0x48e1e780210486 0x6ea0afc9b700a9 0x2a1c4fd811b00b2 0x90c05c89710522))))) (q (q (q (q (w 0x21ec07640598042 0x83a0d7c3cf0042 0x6ee07480210486 0x90c10c808f06dd) (w 0x11bc0ba420f8042 0x3bc07d83db0c92 0x1cf42d681af041e 0x1efc2c685870a8a)) (q (w 0xb7c02a82cb02be 0x3ec32441238246 0x1004445819e82bf 0x1640768657033f) (w 0x67a02cc0210486 0x1620cfc0210486 0x6be07080df06da 0x21ec070846115d1))) (q (q (w 0x6be01081af01d2 0xb7a0ddc19f0375 0x1232091c123035e 0x13c2bd81c30952) (w 0x13e02680510002 0x2cc04481cd00f5 0x13419f804f0126 0xb34163802b00a2)) (q (w 0x1974197807100de 0x193430f89b7136a 0x175c290858b01be 0x3bc0ba853d0a86) (w 0x60c4b288331326 0x264415d864915aa 0x3ac02a81ab053a 0x84121812301ce)))) (q (q (q (w 0x82015c4ff0cc2 0xae01586530716 0x24d40a5818108c9 0x28241cc80031366) (w 0x8644c9807f0966 0x90c02a83231462 0xa744d380ed033e 0x1922026c02110ea)) (q (w 0x1544c881ab126e 0x57a027c0210486 0xc8c070804d1272 0x2852028c1bb00aa) (w 0x3b4324887b0962 0xc8c07080511272 0x13c010824300aa 0x492028c4ff0cc2))) (q (q (w 0x46c4f080ed01ae 0x19844b88291009e 0x13fc01580510172 0xae32d80210486) (w 0xae01580db0c6d 0x264c15d8ad512c9 0x39c14e89910356 0x84190824301d6)) (q (w 0x3a4230887a809f 0xac2e340518042 0x1be010838b00aa 0x18dc33080cf0ca9) (w 0x20640ef84910b26 0x23c10b8219147a 0x84015824300de 0xbe4330406f81b6)))))) (q (q (q (q (q (w 0x1be037864c80e3 0xddc22c840b0cb1 0x196c19b806f0cc2 0x1652037c9b500aa) (w 0x13741b58ad7098e 0x90c05c810501fe 0x24fc32d407b8042 0xac0ba86eb0b92)) (q (w 0x1ec1f489b501de 0x2e408286491272 0x384010824300de 0x21d203dc0550646) (w 0x1fe010898511da 0x3fc03f818300f5 0x84121806f0172 0x84097828a80f7))) (q (q (w 0x282203fc07b00de 0x6c44b58217018e 0x1fc147828d13f6 0x90c03780b900f6) (w 0x181432a406f8042 0x109417780590ca6 0x23540a2807d075e 0x3f423c8a090cba)) (q (w 0x37c49c84ed0796 0x2b141c5864901c2 0x3b407d881908ca 0x1344d38875053a) (w 0x84121806f12e2 0xfd202cc0550646 0x6f404183af04fe 0x16410b891b0846)))) (q (q (q (w 0x2b1407d80fd0c9a 0x9cc14e804d01da 0x90c43a89a712e2 0x8403780db0056) (w 0x3b44c889ae809b 0x90c45081bb10f6 0x283407640598042 0xa4440c811b097e)) (q (w 0x90c02680590172 0x13d2026c02100de 0x414070805995aa 0x90c05c82910236) (w 0x1ee026806f0042 0xc8c07089390b41 0x15432481830056 0x13c4ee402b81de))) (q (q (w 0x1bc03d81bb0056 0x264402880ec8057 0x90c03d81bb0056 0x3b2015c06f0042) (w 0x269c4b8829d033e 0x1bc026802b10ea 0x7c2015c0210486 0xac010824308a6)) (q (w 0x13e22b802a809b 0x13601581a90099 0x844222838b0b8d 0x840658055011e) (w 0xac0d981ad01da 0x16a410c404d809a 0x6a43248939009a 0x38402a83230306))))) (q (q (q (q (w 0xac01080cb0486 0x5dc4bb864c809b 0xc8c49c837f0a8a 0x38402a804f0c92) (w 0x146010802b0196 0xac23f89cd0361 0x23c2e3406f8042 0xe2c02880ef0432)) (q (w 0x1bc12180550196 0xac22980210056 0x282406382a680a3 0xac23f85411582) (w 0x8c026887501b6 0x90c0288217042a 0x115c453404d8042 0x854011802b009a))) (q (q (w 0x841218051042e 0x39c0278808809b 0xac0288453009a 0x1852010c0210486) (w 0x19740c886131346 0x159c2d780430562 0x19240c483850bae 0x26cc43680750b36)) (q (w 0x3bc08f81090006 0x26bc05c81db04c6 0x9cc07580210062 0x20240de816302ba) (w 0xee41b4402b81ce 0x324027c597009b 0x124c19e86530062 0xe2c015838b09aa)))) (q (q (q (w 0x11441f484530042 0x574240896308aa 0x192a015c45702ca 0x12c407640518042) (w 0x1be05d80ec80ab 0x1a203ac11b1019 0x197a034c005000e 0x1674338407b84a6)) (q (w 0x195c4f7865e80fb 0x20e3728a7c80ff 0x2263d081651029 0x24e32d819d0c0d) (w 0xa2434840b38c9e 0xda2067c7550c72 0x146c1b840d78596 0x8dc32f40fb8416))) (q (q (w 0x8744e981058c3e 0x194c07285908213 0x47e04982388237 0x192c03d822b0f71) (w 0x115449c41238cbe 0x192422b8092824b 0x181c327892b10f2 0xed431b80d901b6)) (q (w 0x46a097c1890ace 0x10ac367414583c2 0x11d41f583ef07da 0xf0c32b416388ee) (w 0x67e14a803082cb 0x202a0d5c2f30659 0x112a0d7c2cb0786 0x1e6448f41b18262))))))) (q (q (q (q (q (q (w 0x6ee2eb87350f4e 0x47e018811f0c9d 0x196c32f83b90425 0x7c60f0855c8387) (w 0xe62107c3370a09 0x2244075879f0a4a 0x8444a8870c8423 0x2645174213852e)) (q (w 0xc3418b84148133 0x46408883d88453 0x1e843bb82a28483 0x1a22121ca5d0112) (w 0xc1a145c68b0786 0x224418d844d08aa 0xd44424428f89de 0xec16785728547))) (q (q (w 0xb8c1a483411392 0xf0c1de83310452 0x162417981ab0746 0x3242cf83850b7a) (w 0x6ae1468a928077 0x193a114c28d11d1 0x1e0c19a428d8042 0x10a436442a788d6)) (q (w 0xbda155c419081e 0xac618881550b02 0xf0c23e82850c79 0xe408882b1082e) (w 0xdfc2a28173087e 0x4460f783850b7a 0xbdc309831300e5 0x160c12081170aee)))) (q (q (q (w 0x123c1a380010ef2 0x104c0998269037a 0xe142d781110256 0xf7c0f783830bae) (w 0x632e823904e6 0x1de413483471169 0xf0c20782410256 0xe0c2eb83850b5e)) (q (w 0xf7c0f7865700e7 0x194c32e823904e6 0xe7c05f86530002 0x11f4039865c8003) (w 0x4ac0a4814d0ca6 0x8e40f7827304da 0x1514324820107be 0xbbc010803106fe))) (q (q (w 0xc410080010762 0x117c29385210016 0x8414684630c92 0x19244c08323004e) (w 0x116c32c828d08c6 0x192410e80828003 0x118c22a821906fe 0xb40178033002e)) (q (w 0xf5a005c0210062 0xf0c0b1841508d6 0x6242e482ab025a 0x19741c285bd0b5e) (w 0xe741af86570cb2 0x64c17780210062 0x58c15389a2802f 0xa407789fb029a))))) (q (q (q (q (w 0x5c1ce82c506be 0x16f42d781890b92 0xf0c1858193070a 0xc432b86590cba) (w 0xc8c013845f0042 0x87416d81ef0732 0x29f400580650cb6 0x84018837f0dca)) (q (w 0x19743bd85be802f 0x8c05c8215037a 0xc8c013802108be 0x268c3fb89b88047) (w 0x195c32c865d0786 0x85c0de8a3d13ce 0xbbc16b802901de 0x874011830b002e))) (q (q (w 0x2c06e864914fa 0x16bc1bf86e500ca 0xe0c2eb83850b7a 0x9c010803108be) (w 0x115406c84630646 0xc8c013845b1146 0xc2a005c28d0002 0xa3a00bc335004a)) (q (w 0xc10a81d50f3e 0x9c10880548047 0x3f4012c8090646 0x117c19180270046) (w 0x8e0328463002e 0x116c01180bb0049 0x410e846308be 0x6001800b0006)))) (q (q (q (w 0x423182990c91 0x84018837f051a 0x1dec03f400188aa 0x8401881a68017) (w 0x8e47a821d051a 0x5e00b801d0615 0x195c32a83150cb1 0x175c012c653003b)) (q (w 0x117c01080310706 0xc8c013865d0002 0xa40de88248053 0x8e22a845b0046) (w 0x18aa014c323004d 0xb636386c30116 0xaf4055879909a1 0x6242f082371452))) (q (q (w 0xc41bf86e5005a 0xcea017c28d0042 0x1bbc16483170942 0xeec0c9818d12de) (w 0x18a431386310c5e 0x165c035865f005e 0x6242f085c90a4e 0xdfc372802d0046)) (q (w 0xc8c01080310002 0x11540148649051a 0x118c22f802301ba 0xcd441a83088053) (w 0x116c22a8a3d052e 0x201c01180650006 0x2e44fd89f90002 0x601480bb1012)))))) (q (q (q (q (q (w 0xa34011c0210081 0x1924000821d08aa 0x1982000c46308be 0x8c324402981ee) (w 0xa2016c21d0047 0xac0b3402f8326 0x3640698273054a 0x1c2015c0210062)) (q (w 0x193432a8661025e 0xe6418e802b019e 0x334010803108c6 0xe6c046849d051a) (w 0x12dc2598017000a 0x1154011402b896a 0xa34015821d08c6 0x117c22d85748057))) (q (q (w 0xe4c00283590056 0xce002899e8057 0x64c074887b0051 0x8c10e865b1326) (w 0x192422f828d08aa 0x26bc0fc88188053 0x8c07e821d1012 0x117c14684550052)) (q (w 0xe2c326802b08c6 0x5c231802c8047 0x4011828d13d6 0x17aa00bc4550716) (w 0x8e11b84d304fa 0x290c04280810241 0xf22014c1dd0fda 0x24d427988911062)))) (q (q (q (w 0xe641c984b30f86 0x19841e6865a8057 0x1062c2893e805b 0x1560c5823307bd) (w 0x52032c3170869 0xbbc4604015846e 0x1c6271848a80d7 0x123a020c04105a9)) (q (w 0x142429c81c50686 0x10dc42585c10b86 0x440a9811508da 0x5dc21f82e50072) (w 0x16bc1bf85451346 0xc441c185d7070a 0x130a01cc3c30a8e 0xf0c0834073893e))) (q (q (w 0x20e21387a88103 0x13ca042c90d0cb9 0xafc1ce408b940a 0x514328408d889a) (w 0x12cc12480210cae 0x118c14882bb09e6 0x1d92055c46108ae 0x8405587a101be)) (q (w 0x3b2055c2910576 0x2ac0d281a1118e 0x23441940ab8522 0x13044cc81a901be) (w 0x69407687bb097e 0x50422b808a811b 0x23415d824b0a32 0x22e05582910042))))) (q (q (q (q (w 0x2ac045813b0095 0x2b44025408b8042 0x7c4325404b8042 0x2692046c61f0cbe) (w 0x8441987a115aa 0x22c07080e70522 0x1d94493404b8096 0x8406f804b08fe)) (q (w 0x2ae14887a08097 0x20cc045841f0b4d 0xa4405580211106 0x522066c04b1102) (w 0x3344818007083e 0x1eec41988811106 0x22c14880210156 0x7fc32b404b8096))) (q (q (w 0x192c32d865f03c2 0x22c32986490c3e 0xdba055c0210096 0x8242aa8597077e) (w 0x192c32b812301ea 0x22c329864901ca 0x114c05580210096 0x13cc24e808c8117)) (q (w 0x84045804b0522 0x169c13385528097 0x6cc228847b01da 0x37c025408b8522) (w 0x236018838b0097 0x4c432681e103d2 0x22c4b840ab8cb2 0x11043e3408b924e)))) (q (q (q (w 0x253412881270902 0x32c06f80210572 0x215c04580310096 0xc4065864d0ada) (w 0x4ac32c81310156 0x2a344b0408b82d2 0x2ae01881b3035a 0x2ac066c0cb0ad9)) (q (w 0x2a82069c1e90157 0x843d081e501c2 0x2ac0b481e10062 0xe2c0f040fd81a6) (w 0x2ac01880fd0096 0x66446c40ab81a6 0x7d4018802103ca 0x3f63d081e081a7))) (q (q (w 0x41e32b80f50ee1 0x114c22a89390c96 0x87407080d301fa 0x5a401880210576) (w 0x2ae05581bd0116 0x2ac2b680cb03d1 0x4a400d82dc8157 0x222c0fd87848037)) (q (w 0x79415a81e101a7 0xa44459808703ee 0x3b401880210156 0x7dc01881e9053a) (w 0x15b406580fd8156 0x45e22986568223 0x9642b087390e12 0x9cc0de864b0c9a))))))))) (q (q (q (q (q (q (q (q (w 0x2ac148808b01fa 0x48608880310042 0x8ac30f80dd0249 0x84325816f040a) (w 0x3d408b41238062 0x1cc40918929022f 0x13e432682590abe 0x9cc0de864b0cb2)) (q (w 0xa4404580fd053a 0x44401880210156 0xa442d340ab8242 0x44606f825081fb) (w 0x48601880210576 0x2324091c03108fe 0x49601888c90e6e 0x110c018806d01d9))) (q (q (w 0x332036c0cd024a 0x292c01841238246 0x1952091c123019a 0x14f43d586590f52) (w 0xc8c045893902e6 0x6dc0c1842715be 0x21ba092c0310246 0x4a627987c70982)) (q (w 0x1834179805b0f0d 0x4a4092868b0d0e 0x60c0db85a701da 0x109c22184410246) (w 0x2ac04581690062 0x1b456f8323019a 0x1b427a80cc80db 0x1b601880cd0afe)))) (q (q (q (w 0xc401080f50c95 0x193413f825c8247 0x195a092c53d0e6a 0x22c09281770246) (w 0xa7c0cf845304e6 0x2b7c06680310522 0x2c451280e48247 0x1cc432e825d0412)) (q (w 0x14f429f81c90e6a 0x8ac08b81771252 0x1964326865f0c3e 0x11fc04580210c96) (w 0x67c06f829104e6 0x2b7c06680310246 0x12040418654819b 0x197410480e5121a))) (q (q (w 0x14fc0e487ab0e62 0x24e40bb81070a7a 0x87409380e101ea 0x258c06f82bb0cae) (w 0x19642d3864d08a6 0x39c0d980cd0c96 0x8456f832300da 0x2ac04581690062)) (q (w 0x1b412781e080db 0x1d92041c0310576 0xfcc2d3872309b2 0x482066c0310042) (w 0xaec27981fd09b2 0xfca041c0830062 0xc6c497410790d2 0x232c32a83b109ea))))) (q (q (q (q (w 0x1e8432e41178162 0x192c0f081c90243 0x36c010811704be 0x1cd4036864d0062) (w 0x22c0c181730a7a 0x5a40558083020e 0x1b40f440838062 0x23fa041c083020f)) (q (w 0x45e19e83c1090e 0x48e3a681471115 0x2952093c0df0061 0x5cc07781830036) (w 0x144018401b82ee 0x14632e82590392 0x1a1c19b806b07cd 0x38445d860d123a))) (q (q (w 0x19c43118685012e 0x1cd439e80510d1a 0x194c00d853d0a7e 0x48c1c583970cba) (w 0x2ac0458021049e 0x41c148827300da 0x117c09380310106 0x41c14d829d01da)) (q (w 0xc7a00dc0310106 0x5dc0b982e9032a 0x1b404580310042 0x105c2348a9480d7) (w 0x1a2c338828b0d12 0x1eac2d680510d1a 0x1ac29e853f0e6a 0xf243a6865d01c2)))) (q (q (q (w 0x2ac04580210036 0x41c148827300da 0x230200dc0310106 0x384035812513d6) (w 0x5a41e484650e9a 0x9cc03680ab0116 0x20c083829f0522 0xa7400d882f0062)) (q (w 0xc404181070536 0x14603681e08037 0x1d6c05b401b8036 0xcd432a82c5068a) (w 0x195c226831b1146 0x12741c5865309ea 0x48c279845f0cba 0x2ac07081071272))) (q (q (w 0x93c00d805700da 0x1e2202bc0510062 0x195c32587090392 0xc401081950c9a) (w 0x48c148865d0c0e 0x38449c845f03d2 0x93c02b82730cb6 0x1b4055808b0062)) (q (w 0x7a202bc0510036 0x1440368031049a 0x1544326405780ae 0x874066864b1422) (w 0x22c0b480210576 0xf243a6829d01be 0xc4070893908be 0x14402b81e90156)))))) (q (q (q (q (q (w 0x38402c806d0036 0x15c07381e9053a 0x6e03681690062 0x1463a684b30461) (w 0x25c165834501f5 0x16622c801a80af 0x7a400d881309e9 0x15c32a406b8196)) (q (w 0x196a02bc0f50ca2 0x15c3288207136e 0x24e401880210cae 0x7a440a865d0392) (w 0x8407286530c9a 0x116c04688130062 0x1640f482730036 0xc407080cb0c3e))) (q (q (w 0x84325806b0716 0x7d415d40578062 0x15c110801a80b3 0x197200dc03101be) (w 0x115c0f040578e56 0x1b600d864900d7 0x1b41cc84d912b1 0xc400d86491322)) (q (w 0x1b44f68a648107 0x20c018801b0c92 0x22e00d89068107 0x23601882b70105) (w 0x25e018857f0105 0x9cc13f876b0ca9 0x2ae0188083053e 0x16244db83b90655)))) (q (q (q (w 0x1e9c2b0865b0ca2 0x2de018808304e6 0x1a419e8a4501f5 0x194443683af0596) (w 0x52c05b80b10cae 0xe3c43782ef05fe 0xa74010865301ca 0x38423f808b0522)) (q (w 0x20c06f846308c2 0xe4c00d8649011a 0xe2c32e81c90062 0x2ac1d440698966) (w 0x1274259865d00d2 0x2dc1aa865080d3 0xa7c32e817d04fe 0x22c3fa846308c2))) (q (q (w 0x194c04184ef08fe 0x6c32480690716 0x21c45940698062 0x93c03480d300a2) (w 0xa6c14e8021012e 0x22c01880830522 0x192c00d864900d6 0xa4432680310042)) (q (w 0x197200dc0310106 0x125432e4031933a 0x32c00d81e880a3 0x1a61bf801b80da) (w 0xf8a035c3c70a21 0x16f420a83a309c2 0x1b600d82f3070a 0x1a72041c337030d))))) (q (q (q (q (w 0x21e351869b00e6 0x22e32780930955 0x2714365408d80f6 0x2ae2c7869c812f) (w 0x197205bc3510cb9 0x76432e40cb83ae 0x34e249865c819b 0x197207dc4830989)) (q (w 0x6c15941078e2a 0x49624181e68247 0x133a093c01b09a5 0xd5c32e41298036) (w 0x516248865c825f 0x11ca0a3c01b08e9 0x6c27341498036 0x54e0ee865c8297))) (q (q (w 0xaba0b1c1df0cb9 0x6c23b41678036 0x5ce3f6865c82df 0x19720c3c8150cb9) (w 0x47432e418d8fba 0x65624187a4823b 0xdea0c4c01b0311 0x6c19241998036)) (q (w 0x68600d8382833f 0xe12064c01b0191 0x6c1ca41a58036 0x6a63a3865c834f) (w 0x19720d6c5a30cb9 0x6c30141b3913e 0x71624187e4836f 0x19720ebc01b0459)))) (q (q (q (w 0x120c48d41d99226 0x77e241887683bb 0x24520f0c8eb0cb9 0x6c1e841e58906) (w 0x7a600d83e283cf 0x276a0f8c74d0cb9 0x27e432e41f58906 0x7ee394865c83ef)) (q (w 0x19720fec70d0cb9 0x120c45c41ff90e2 0x846512865c840f 0x1012110c01b074d) (w 0x6c11c422d8036 0x8ce52e865c8463 0x10fa11cc4831479 0x6c05742498036))) (q (q (w 0x92e00d8446815f 0x125a126c4831105 0x6c251424f8036 0x5e60bc865c84a3) (w 0x5f20f9c01b03e5 0x120c435417d8906 0x4f6241813c84bf 0xcca0bdc48302f5)) (q (w 0xd6c32e427d8906 0xa36218865c850b 0x216207cc01b01f1 0x1f7c32e428f8906) (w 0xa6e241886c8533 0x12f214fc01b07bd 0x1f0c32e42a58036 0xaae3c2865c854f))))))) (q (q (q (q (q (q (w 0x15f2157c4831205 0x6c2c842b18036 0xad600d85468567 0x14ea15bc8950cb9) (w 0x42c32e42b98036 0xb0e24185708217 0x12b2052c4830149 0x9c32e42c78036)) (q (w 0x10e2418042804f 0x1972024c4830091 0x6c2e64047808e 0xb36241885a8593) (w 0x197216bc4830ba1 0x6c29440c7818e 0x7e00f865c85b3 0xaf2044c0890cb9))) (q (q (w 0x6c08d42bd8036 0x83e00d820e8237 0x1fa16ec01b0999 0x6c2ae407f8036) (w 0x15600d805485bf 0x1972011c01b0045 0x8a432e41ab8356 0x6c600d81b08453)) (q (w 0xca01dc01b0075 0x6c00540338906 0xb8e241854c8017 0x1972174cab50cb9) (w 0xa432e42438486 0xae015865c8053 0x102151c2a30cb9 0x6c01c40418036)))) (q (q (q (w 0x6e00d84c88073 0x183a179c6090a29 0x121434b42f794f2 0x6242f842f98d32) (w 0xbfe11282bc85f7 0x972094c49f0251 0x2d41da82810442 0x6941e18a3a8443)) (q (w 0x52e3c9814a84bb 0x195c32c85591305 0x51c17381488613 0x526074887a828f) (w 0x1a2c3448a950ce1 0x19cc0e4804885cf 0xc362ed83628617 0x8c216ec1c905b9))) (q (q (w 0xcf4069431184e6 0xc4618881208627 0x193a18ac5af0349 0x8041398317815e) (w 0x22422184f5053a 0x2c419e83ae853b 0xb9c0e4824f091a 0x8041f484570c92)) (q (w 0x67c3b485ad093a 0x9cc448845308a2 0xa7453b844309ea 0x110c27a815d0902) (w 0xb9e1138166853b 0x2a92150c2a113a9 0x11fc07380eb0222 0x156c1b141118402))))) (q (q (q (q (w 0x14ac28685db0b6a 0x13d218ec21f0446 0x119c18e82bd04e6 0x16b4221814d09be) (w 0xa2a18fc19f0ed2 0x132c221831f10fa 0x4ac126428b88a2 0x1a4a18fc69b1392)) (q (w 0xa5c1e1831f08aa 0xa2c34b86830d36 0x16f4075820108a2 0xa2e14e8111034a) (w 0x1f413982bd0d05 0x1f622181f510fa 0x80403e828b0cad 0x9e4127407d8222))) (q (q (w 0x7d628b863d0d32 0x2d422886b90639 0x9e415887a7044e 0x1b940a684df08ce) (w 0x1da42d680690a3a 0x44403e81f5033e 0xc2a145c29d0542 0x9cc22884f1093a)) (q (w 0xa2c34b80b5049e 0xa7408884430402 0xf0c31f40b580fa 0x127422881568517) (w 0xc720abc44309e2 0xaf422882270516 0x2d431d815704e6 0x67c2d6876903ea)))) (q (q (q (w 0x137c233807d0392 0xa7408882a1029a 0xbac240407d88a6 0x39c27a815d0812) (w 0x1f603e80890886 0x2d60ec828d0421 0x1a02088c51f0191 0x21c350415785ce)) (q (w 0x33c2f386a283b3 0xa2e17d87c083eb 0xca14bc42904b9 0x1cf41b940338146) (w 0x194c19e808f033e 0x33c34140a386fa 0x87410a40cf83ea 0x8c41b284ae83eb))) (q (q (w 0xa2e261828b057a 0x2ce32780b30369 0x3ac11f89fb0171 0xa760a788d6847f) (w 0x1ba150c3e50319 0x3440fe406f847e 0x18e0d1806281a3 0x3120d1c34b075d)) (q (w 0x6a062c3b111ce 0x88c091401b844a 0x37405441238336 0x17c02e85088153) (w 0x17e210819480bb 0x6560de849d00a1 0x6d40b3811300ed 0xa6203bc6e50a3a)))))) (q (q (q (q (q (w 0x8412140d181a2 0x78c06782da8227 0x6f44c580cb09d6 0x1cd422f845b0fb2) (w 0x9c001865b0342 0x8405e80a30646 0x32e22a84630c92 0x1934330819101ed)) (q (w 0xc0c1d8419b8c0e 0x1c05e859283c7 0x78c0658323004e 0x1c00181dc817b) (w 0xf41d680a308be 0xe2318303017a 0x6fc168800d06dd 0x5442cb818f0ca6))) (q (q (w 0x32407c8249016a 0x3d416e81a70362 0x195c326865b0262 0x11541e4864b0cb2) (w 0x1924001803508b6 0x78c06180b108c6 0xc544d1400388be 0x7dc0238216800f)) (q (w 0x8d4288400d82a6 0x225c118829f050e 0x196a01ec1890ace 0x11e326802f805e) (w 0x1bbc06b849d0625 0x2f617a81348147 0x972065c0cd11fd 0x27c08240cd8072)))) (q (q (q (w 0x4d61c8861e81af 0x196a018c9630061 0x604324400b8016 0x3c00881e682a3) (w 0x4609d8648801f 0x29cc10581bd022d 0x9dc23e411781ea 0x19440db86548277)) (q (w 0xb1a0c0c6530cae 0xca43fb418f8772 0xf646e803c834f 0x198432c834500d9) (w 0x1b632985590caa 0xbda0d8c27b0515 0x6d60da8167033a 0x6de0de833d11fd))) (q (q (w 0xac203bc18500ed 0x1dc07b41bf846e 0x8740dc407780d2 0x242413e83f103bb) (w 0x73407840338066 0x73629782d281e3 0x95c20b8a5f0569 0x14342e285dd06c6)) (q (w 0x67c3b4827504ee 0x454087800683c7 0xf0c15e829f03c6 0x5bc0aa8064821f) (w 0x8bc11a82ad12da 0x1b9c093406587d6 0x49e1f581670ad6 0x9cc27a81ed09e5))))) (q (q (q (q (w 0x5be18d87f482ab 0x77605b81dd1565 0x96a055c7d30155 0x6f424e80b10296) (w 0x52e47f80d3075e 0xcf43fa889309dd 0x7b6245848f093a 0x195c18483c300e1)) (q (w 0x3d401c879080e3 0x16b432b83090786 0x4c40d087ab033e 0x1da40e4822d00e2) (w 0xe60d087ab033e 0x1c60f88a530555 0x123c19e83b30569 0x25e20fbc19f0ed2))) (q (q (w 0x4c44bc40398072 0x187c11581b8842f 0x196c32b865f01be 0xc0400180c4847f) (w 0x284449c824a8487 0x90c12bc9070493 0x90e32b80e101b6 0xe2c32981bb0055)) (q (w 0x1954015c0db04fe 0x6ee32681a10486 0x1c42ac81c903d9 0x5c6326802102e2) (w 0x1954326802b0341 0x67c3b4865702e2 0xae11f81bb0792 0x19441f589b70059)))) (q (q (q (w 0x196c32b865f0cb2 0x38422d8256805b 0xc3c24741718cae 0x15640e4824f0fee) (w 0x6843d5819f0ed2 0x27ac06241bb8cb2 0x194c19e804d0006 0x19540dd80b50296)) (q (w 0x36c31b82210502 0x195c33086590202 0xf24010864d0cb6 0x1474064859f0b2e) (w 0x5c40c485f100d2 0x1932015c02b047e 0x1ed201cc6590072 0x9fc22b8375036e))) (q (q (w 0xe405a865506aa 0x36c30f811b0456 0x155c22a865101be 0x197c06480690b3e) (w 0xf24010864d0cae 0x96201cc02b08a2 0x147432c81c9042e 0x193431b828100d2)) (q (w 0x45c324404d8cc2 0x39422b83b90222 0x194402680b50ca6 0x18dc110865508aa) (w 0x155c28e85f10b5a 0x67c06f80db0b3e 0x196406480690312 0x8432686570cc2)))))))) (q (q (q (q (q (q (q (w 0xe422883c908fe 0xe622c802b8056 0x192450889390129 0x1a42a2845f08c2) (w 0xe6015803901c2 0x1922026c1410c91 0x4fc32440958206 0x3160b48464816b)) (q (w 0x6ca06dc17f0c91 0x5a43ec410382d2 0x45e0f286488223 0x192208dc9470c91) (w 0x5a4404413f92ba 0x52e0b481788283 0x1dca0b0c16902c1 0xd84324417182d2))) (q (q (w 0x5fe0b485a682f3 0x19220d9c1690b6d 0x5a407e41b7847a 0x5a60b482f281fb) (w 0x19220ddc74b0c91 0xcc324406380c6 0xac22980388067 0x182015c0210c96)) (q (w 0xaf4045803984f2 0x1ec22881e58c9e 0x85e015864d0402 0x36430380930105) (w 0xfac09382790c6e 0x65410240838cb6 0x26404d89108127 0xa7204cc0f50416)))) (q (q (q (w 0x1a241258709006e 0x9dc04c83c4806f 0xc140f780370392 0x159c0c982db0246) (w 0x1a42ab85450312 0x187a01bc19f0ed2 0xea204cc63701aa 0x137c265840d006e)) (q (w 0xac327865b042e 0x24d41cc4037920e 0x85c01b809b94fe 0x85e015864e806f) (w 0xdc483864d005e 0x24a01bc45908a2 0x24e03481990aae 0x1962110c12f11fd))) (q (q (w 0x1da40f68165006e 0x19340e48037033e 0x198400d861e82cb 0x374067811e8037) (w 0x85c00d802b01aa 0x2ca00dc64d02ca 0x792059c66104f6 0x33e100802b00f6)) (q (w 0x67c3b481c90049 0x6c32680cf0716 0x20434d401b806e 0x1a8c34e86930d2e) (w 0x72c18640258d32 0x6a040c7790a56 0x9e404c401b91f6 0x6242b382db1046))))) (q (q (q (q (w 0x26610b864d0cb6 0xa1c0a3401b8036 0x296c03840cf8852 0x1c600d820103e2) (w 0x87c14385c9028d 0x64c18282db0312 0x1044196411f88e2 0x191c107805b066e)) (q (w 0x23401c80ae80b7 0x80410b864d0056 0x1c447d83c88073 0x1962038c0370072) (w 0x236330865b0362 0x85c03880390996 0x26401b801b0c9a 0xe60ca84c28037))) (q (q (w 0x181a038c9790035 0x159c3ca82b100c2 0x193403d865f0312 0x1c410b802b0402) (w 0x80c02e877e80c3 0x8c411688dd038e 0x17610f80690a8a 0xe1a04cc31907f5)) (q (w 0x186030801b00fa 0x12635084e90091 0x1942030c0610cc1 0x1c422a865900ba) (w 0x1840a1827b0036 0x193401b81890ace 0x14c082401b842e 0x193c0c983050a62)))) (q (q (q (w 0x23d4015865b0c9a 0x14e06e8606806f 0x4ea01bc455006d 0xb6c182854504ea) (w 0xf3c02ec19300d2 0x1c600d864a80c3 0x9cc3268a470611 0xac2cd82db0f56)) (q (w 0x85c32d88f508b6 0x11e47a8217008e 0x15a03ec1ef019d 0xc0048163025e) (w 0xe2c0d64017802e 0x117c53f811d0792 0x1840234017802e 0x196c015864f0036))) (q (q (w 0x23d422d86590262 0x5c01740478c9a 0xac326864f008e 0x23d422d8071006e) (w 0x9ec03b401788aa 0xde07788ae805f 0x194c07780a103bd 0x241c32c81af000e)) (q (w 0x195c32f83eb0ca2 0x1c40d285af0cb6 0xcc0c04007802e 0x195c32f8071000e) (w 0xaf2003c65b002e 0x8dc005803382aa 0x19640d786531416 0x1944327865f120e)))))) (q (q (q (q (q (w 0x6242f085c90cb6 0x6942d7802b0cae 0x1e003801700e2 0x1a023c0170ca1) (w 0xd3410d40578716 0xaca030c1df02f6 0x79c0778061011e 0x241c32c80470596)) (q (w 0x87401b404780e2 0x22c1dc81e70292 0x1b9401586590166 0x194a01bc01700d2) (w 0x11e32b8057008e 0x36446589070585 0x3242cf86530caa 0x11e023801700ae))) (q (q (w 0x11c3278907006d 0x194c038802b0c9a 0x1e32b800700ae 0x77404f81050105) (w 0x28a01bc6510cbe 0xdc32981c30782 0x3242d785e10b2e 0x193c32881a50312)) (q (w 0x1c4015865f0c9a 0x23201bc007002e 0x1c406c864d0226 0x1aba023c2170996) (w 0x1a9c0d8819d0622 0x15e26580170c22 0x83c0468427030d 0x6943af84cb0c0e)))) (q (q (q (w 0x85c023864d00ae 0x1c01b8907007e 0xfe04a8214806f 0xde32d80370cad) (w 0x37431b81bf0c3d 0xac326864f01b2 0x24f430380690dca 0x196c0d283eb0ebe)) (q (w 0xac32f864f0ca2 0x4741534047802e 0x132c046864c80af 0xf241c58057042e) (w 0x1c01b8047120e 0xf4c16a40078cae 0x24e430382c902d2 0xb6c13c863701b2))) (q (q (w 0x195c328865b0326 0x1ce42c482170c9a 0x5c01581a50ebe 0xde47d8007800e) (w 0xf3c02e81311439 0xac00d864d0c9e 0x1e32d8007006e 0x194449c80410c0d)) (q (w 0x27404a8218806f 0x11e4bc80068083 0x11c06a810504a1 0xac06c86070c9e) (w 0x176229800680af 0x9e4118819100a5 0x414015864d0c9e 0x15c31b8279057a))))) (q (q (q (q (w 0xac023864d0c9e 0x18608282bc80af 0xbc411681eb1095 0x43c120841b03c6) (w 0x19642ac83090262 0x137c1c38451029a 0x1934265800708ce 0x1eac32b86510c9e)) (q (w 0x6942d7802b0b36 0xe2c02b4071802e 0x79c05e80f080ef 0x114432c8559045a) (w 0x181c06e861f03ae 0x9ec07b892b030a 0x193400380710cc2 0xee432b86510c9e))) (q (q (w 0x1eac0c485670ca6 0x5c01580770b36 0xe1a038c04700ae 0x75c03540838112) (w 0x6140c5813102d6 0x37407b802f0c3e 0x1c4041819b0cc2 0x6942b385af008e)) (q (w 0x1dc32983b90312 0xac326864f0cae 0x15c00380170036 0x5e12a800780ba) (w 0x1b7200dc2af09e5 0x4a2015c6c7052e 0x1b3c36880970f02 0xbe0c485e10cf2)))) (q (q (q (w 0x1b52023c2970cc1 0x55c043402b8056 0xb8c1d7405780e6 0x17600388e104e2) (w 0x1a035c3c30d91 0xa4c003407183aa 0x136026800680ef 0x1a041c107000d)) (q (w 0x30400340878186 0x22e05f80068113 0x1a046c267000d 0x9a4003409784c6) (w 0x2861368006813b 0x1a051c26f000d 0x9c400340af84d6 0x2f600b81ce8167))) (q (q (w 0x1a05fc153000d 0x2d400340118022 0x3061488006816b 0x1a061c1db000d) (w 0x99400340cf84c2 0x3de299800681e3 0x1a083c173000d 0x634003410f8a96)) (q (w 0x47642980068227 0x1a081c103000d 0x23c4003412990fe 0x4c64198006825f) (w 0x1a09dc1e1000d 0x215c0034117822e 0x51e4b880068287 0x1a0a6c97d000d))))))) (q (q (q (w 0x1b8c003415393c2 0x55e0fd800682ab 0x1a09bc017026d 0x7fc003416383fa) (w 0x4e600b813882cb 0x1a0b9ca1f000d 0x52c003417b87e6 0x5860b080068297)) (q (w 0x1a0c3c285000d 0x5c4003418d8f76 0x65614c800682e3 0x1a0cdc24d000d) (w 0xadc003417f82fe 0x6be0d98006835b 0x1a085c10b000d 0x149400340a5814a))) (w 0x9e01380068363 0x1a0d9c1b7000d 0xbb8176 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,963884132261617799),(1,14698537099),(3,186),(5,113648325319812956455591992),(6,846779546632380530),(7,517972787932028935),(8,11611234350),(10,139096341618713),(11,59),(12,113262650056719),(13,9334899278094550581363),(14,111834272426527463511351346),(15,842273745229897842),(16,1581239),(17,4464621029774571462681),(18,60152678570769512973758263831053623360),(19,12281856078),(20,8338910223695779127410),(21,623996742056120814831286444074),(22,76171477301774766810185921),(23,5111781310923889784488783468453994),(24,9298276038360434098290),(25,931042140052608011589479047224),(27,62264992881410568043757615),(28,68308921007717462867148851),(29,34760565381073707878440974),(30,14315236417676849348655),(31,828762948696596526),(32,828762947018874926),(33,7505070978810781986962331767668786),(35,9297676989236350083114),(36,623996741834759925529190072370),(37,139102583791803),(38,15771983918),(39,1932170697804275794),(40,134155586650226),(41,1253392),(42,35737282355225),(43,435603305209026176933056928494870317588540),(44,869298094323687600),(45,7464753769368126177029977337618449),(46,986388385362034803),(47,76473708630562239562473587),(48,136349642924092),(49,6383339152709354840110),(50,7464233779847732975262144062267449),(51,139103993290967),(52,432),(53,9298194909241348546659),(54,76170960693850508305948751),(55,1121499123834781831),(56,12282405043),(57,4612231017211802509372),(58,100617193595030),(59,16980091061),(61,136352328237113),(62,61147023404446352143336132103339712560),(63,13873068562588793446456),(64,33798608172834084827045338062267115496124772057094),(65,98415552807026),(66,1017933926738837618),(67,14698111115),(68,14698111123),(69,14698127515),(70,12013887643),(73,8338473319547550490662),(74,100616522227758),(75,12685041819),(76,36271907132028932963270696),(77,139104932946034),(78,12617924778),(80,12617859226),(81,103366039781530),(82,8855504637148823732339),(84,1116998272919150649),(85,7261696920056801808792437280784448),(87,12617924762),(89,11946770586),(90,11476754478),(91,120410953375858),(92,1121499123901980838),(93,136901479964807),(94,1378131176279400466),(95,12282388594),(96,16980123837),(97,12282388627),(98,1080992568866095151),(99,102816619323506),(100,428),(101,1017928977057489010),(102,307043890308155370335036063782),(103,12685041835),(104,842273747042017394),(105,134155586912370),(107,9150553435095270170681),(109,11476983854),(114,117659959230487),(120,12684976283),(121,13208413748962376736809),(123,106115221569709),(124,463901001343385614),(125,1117027411990839411),(126,76473192036149335736811567),(128,131957099831405),(129,8486331036854419079215),(130,136349642924089),(131,124258908299378),(132,9150553435097082110009),(133,16174719090),(135,12617924747),(136,8486326530504804843567),(137,100616455241842),(139,819739803905843246),(141,824256598612434990),(142,15772377227),(143,37783101313562659279790127),(144,139104932561010),(145,1441214007528054825),(146,819754100241612915),(147,4464621029224815755320),(148,16980467885),(151,12617859219),(152,16980476097),(154,16711868440),(155,1918668573440794230794),(156,91284894117780385517895718),(157,136904365744242),(158,981902925864427635),(159,968374537145081902),(160,8486331036855090610223),(161,139101174317210),(162,134704335839346),(163,139101174431920),(164,9335174029561080242357),(165,8486326515110568149039),(166,1139547607875846313),(168,792727004046802990),(169,100617327837352),(170,12617703571),(171,134155586691186),(172,1441214007528095791),(175,100616656707630),(176,1035928529676689455),(177,103366375325810),(178,101167352037490),(179,175926223011896),(180,91280983579209279060885518),(183,9335151511563413569739),(184,1053940179675463727),(185,139100369076378),(188,7932924208294592069678),(189,139101174382762),(190,1067473522573025395),(191,1053945678844493871),(192,1035947775425626227),(195,9298276030114297864306),(196,413),(198,16980541633),(199,126457662332950),(202,100616723710066),(204,8121122872),(205,846776797584769139),(207,420),(208,416),(209,120410953392282),(210,424),(211,896306371543924375888534757391),(212,124259109585010),(213,869297544567668850),(214,103366375194738),(215,128657558495279),(216,16980222125),(217,120408469757998),(218,792356585627828941553341571132),(220,66528037625912),(221,842267148361449518),(226,139104865845363),(230,212949263467218823329530314758),(232,931005871798913197877985361976),(233,34456636623030742931537938),(236,623996742056138868812214173756),(243,517972787932479526),(244,63779392733266),(248,1139547610090455154),(249,2398346971951317467174),(250,100617260679225),(251,66194370739048437453832234),(259,626472622134709627167352127603),(264,120410952908914),(265,139100771770541),(272,1017933924255555698),(276,869297544567799922),(280,4362567728),(281,1139534962821079154),(284,623997044287575753677247668339),(285,36269877760486248263516184),(288,1612345298024603689),(292,8855364976075572961327),(293,463901001410535438),(297,105565331071033),(302,517973337956999210),(303,1139547061341495411),(318,569518312461471699435135221875),(326,124255217016946),(327,851280397144834163),(330,106108174065679),(333,579422134970316159343226077299),(335,4362534960),(336,8523418181985845297266),(337,986406525491798130),(338,130872972157190267312922638),(345,56630687948822),(348,486447589735653418),(350,4362567736),(358,6899902032168378056819),(363,8634112159971267207218),(364,63779392602162),(365,62126769537071),(367,66528238559257),(368,14698078355),(371,1441218405574606903),(372,1135043460707532914),(374,842274846687944858),(380,7342801794834034060705374474338346),(382,15533194368767754649647),(383,35738154885145),(386,62126769504303),(395,136352328237116),(403,66524816007216),(423,891425033308082321392344514600),(426,128657490829387),(436,188022327492678),(441,188022327492630),(442,1558295504352788506),(444,68723839205405),(451,139104932995244),(476,126457662332999),(504,116010826260627),(507,4612194984014454849553),(528,130305953980587),(534,8486466157489234174016),(537,12766200854575686836250),(542,109412029908202684592807978),(635,9150512907648506642489),(637,9150638968851158327395),(645,13651153631026661179442),(647,222652312666118),(657,216057524879400),(666,164380478373928),(667,106114751733806),(674,3547439),(676,3186995),(683,3547447),(684,128650578813027),(690,136355885244595),(700,113813011087375),(709,3514703),(715,3514711),(719,3514715),(725,11142342363015744405542),(726,3449191),(727,3481959),(734,3481963),(882,3547457),(890,9298212923639857995875),(897,118211594215559),(899,16980541501),(903,1441214007528063023),(907,11437526296992653131814),(920,3449143),(924,3481903),(948,3449203),(956,32340684347767820887670790),(957,138555109056627),(981,3416427),(995,1761484),(1003,1914056233065988110),(1005,1135043461982617789),(1013,851278746333962378),(1016,1053962723422486732),(1017,1441220604597829661),(1019,13356005721448725102666),(1023,824257699399393415),(1039,98416425255046),(1041,11806425149669825175577),(1045,4464621029224815722543),(1097,130306826453197),(1099,1441220608355999797),(1109,13651153627726985224245),(1135,1819489987075645487),(1136,102816485294234),(1146,1695790),(1149,1892398),(1151,124258908258418),(1155,1925166),(1179,79170139185167),(1180,113259361722383),(1186,1441290432109838392),(1201,1974499),(1204,130304208887976),(1212,1974318),(1241,101167351849095),(1257,968375087236792473),(1278,10403111055),(1288,131951059410991),(1293,842273747645841542),(1318,13872496542763753201720),(1319,891425031574052344718489354278),(1329,139104932561077),(1332,103916131229862),(1335,134154512908402),(1354,108203104088588605979025455),(1357,139104597057717),(1358,15975961310911032246286),(1363,106114953125934),(1382,1892430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a05cc0b9000d 0xb3400341b785da 0x7e00f8006837f 0x1a0e1c213000d) (w 0x8a400341ab8356 0xa60148006838f 0x1a000c001000d 0x2384003404b8096)) (q (w 0x3f607e80068393 0x1a0ddc1bb000d 0x286c00341cf8542 0x1be037800683ab) (w 0x1a068c0d1000d 0x3400340c7818e 0x1e0658006801b 0x88200bc01703a5))) (q (q (w 0x842065c1bb0106 0xba20e9c085011a 0x2a9c0a341d7816e 0x1ab4526821d09ee) (w 0x1c0c0a841db8d4a 0x2a9c04380830546 0x2e2041c0b70286 0x2e205bc24502be)) (q (w 0x7c0a841dd8472 0x7e004815d012a 0x1b220efc4fb0d8d 0x7860ef849f0dea) (w 0x19ea0f1c2730139 0x28202bc05705ce 0xc9c32741e584e6 0x6c04e41eb8c96)))) (q (q (q (w 0x1bc0dd401b825e 0x94c00541ed8022 0x6ec1a983ae8017 0x13a02ec05d03f7) (w 0x194c1d780c9067a 0x17647a805d009f 0x76202fc05f0761 0x142c035405780ae)) (q (w 0x9cc05781bd03ee 0x159c017802b00ae 0xb40cf87690312 0xcf41a5805f12f2) (w 0x4ac02683af0536 0x23d402e8005037e 0x2d4065402b822e 0x15e47a802c805f))) (q (q (w 0x13a02ec7db00a1 0xae01588f50422 0x25e4277816f0761 0x1ae0678206809f) (w 0x59a065c2f90d35 0x1962054c1b50152 0x11e32d8657008e 0x16614780590249)) (q (w 0x1964328843d0ca9 0x6942de81178cae 0x496483812b11ea 0x50c02b416f8056) (w 0x2a20dac90702de 0x9cc32781890ace 0x6d40b780a10cb6 0x66435f40a992f2))))) (q (q (q (q (w 0x7440ed84270572 0x196c10e849d09ea 0x3040a3818d11ea 0x1340c485e10256) (w 0x440d580ed0a6e 0x134054802b00ae 0x196c019864e80af 0x172432b865f04a6)) (q (w 0x15c019c1890bc2 0x2a60f5865e80af 0xae20a3c0cf00b9 0x198432886550202) (w 0xac02b88f50cb2 0xae4bc804d0256 0xc5a019c1430065 0x9cc4838033005a))) (q (q (w 0x25e401588f50142 0x187c16f81de8057 0xcf4325838d0912 0x1274052817d1126) (w 0x67c3b484f309ea 0x3c40958979008e 0x16f408b804d0056 0x4ac02688f5034a)) (q (w 0xb4005865e8067 0x9cc06083168017 0x178400580330036 0x25e447a89070312) (w 0x197c129807e8017 0x193a019c49d0cb6 0x12c016404d824e 0x178401984f2805b)))) (q (q (q (w 0x94c4a240338312 0x1b9401680330cbe 0x2c07881d300d2 0x22c47a89070792) (w 0x20c0eb40338056 0xb2025c1c7010a 0xf24019804b11ea 0x1fc2016c00b120e)) (q (w 0x13cc27a81451126 0x12e043808b0fd6 0x197c32d82530099 0x12c04e82730cae) (w 0x18dc14482bc8097 0x197c129864f0cc2 0x22c019802d0096 0xac00588f5120e))) (q (q (w 0x17404e402d92f2 0x1ec55382ba8067 0x25c24e807f043a 0xcf447f800701a6) (w 0x194432a835506ea 0xf2400589790cb6 0x6242f080c90b3e 0x241c01580b1005a)) (q (w 0x10b4055400791ea 0x195c03686508017 0xb61c580e48057 0x19441c582b30ca5) (w 0xaa025c02d0cae 0xb40c7404d8716 0x23d41c5839b0ca6 0x274c30f4007800e)))))) (q (q (q (q (q (w 0x76415e821d046e 0x15e01080a304e6 0x2ca02ec20d0471 0x78416c406d82a6) (w 0x4fc19e81bd091e 0x68c0fd805f075e 0x1c108819f0ed2 0x8dc1c6861e80bf)) (q (w 0x6f40278049057a 0x724059827301f6 0x68c02f865f0142 0x12600380210422) (w 0xbc02fc11b0739 0x13d40e282bf019e 0xec4210830706ce 0xebc02483c9000e))) (q (q (w 0x1cc30a402f816a 0x29c06e823b0c3a 0xfc40db821a80f7 0x1c0dd81d505c2) (w 0x20e05a83af0022 0x20c002829b030d 0xf2400380b5005e 0x1648388f50092)) (q (w 0xbe1d78565009d 0x1ec31a80730c59 0x8dc1178197033a 0x76415e8231046a) (w 0x2840598273005e 0x80400281950cbe 0x1c32d89070042 0x1c403580be800b)))) (q (q (q (w 0x1260fa82bc805f 0xa40d285bd0196 0x9cc076815f02f2 0x8401780af02e6) (w 0x241c47a80070792 0x2d4008812b000a 0x4ac4838046805f 0x51a035c02f009f)) (q (w 0x1ac05f81ad0352 0xbc48383c9000e 0x1ae04a8008805f 0x8404f80610c9d) (w 0x4f40a8406184e6 0x57c030827d00ea 0x65c09b811680c3 0x16f415e8231045e))) (q (q (w 0x207a039c273034a 0x1cc10c89b3006a 0x8c410e818302a2 0x57c0308043057a) (w 0x6f40618153021a 0x70c05080b304e6 0x197c002865b0042 0xbc0ca819f0ed2)) (q (w 0xd648388f5000e 0x187c020809f04f9 0xaf2020c21d046e 0x30c020804383ca) (w 0x16f4012865f00ae 0xac0108195034a 0x140178195006a 0x16003890711ea))))) (q (q (q (q (w 0x3b40638149008d 0x241c095801103da 0x542017c007016e 0xec414d804500ba) (w 0x54c0e1815d0716 0x2dc05080b30186 0x70c0364035832a 0x77410e80428083)) (q (w 0x6942de80250166 0xbc0ca80350082 0x1c0108005016e 0x164bc890711ea) (w 0x4fc15f82c100bd 0x22427a81bb089a 0x2340088907000e 0x494008c00501e2))) (q (q (w 0xa406d8178806b 0xf240038011006a 0x1404680b5120e 0x2e00586a08023) (w 0x2201ac011009d 0x4401a8187051a 0x2d448383c9000e 0x22008c979000a)) (q (w 0xfc0044035827e 0xd40058167043a 0x44010809d04e6 0x6942d780690dca) (w 0x21c0448907000e 0x25c103400b800a 0x23d4005403580e2 0x84024864e8017)))) (q (q (q (w 0x9cc03b80ed02be 0x440028035013a 0xd600381c3120e 0x17840b2821d00fd) (w 0x57c076403f8312 0x144119849d007e 0xf240e18035017e 0xd648380070cb6)) (q (w 0x1b940b381090055 0x9400881e300d2 0x16f401a800b11ea 0x1c0108907034a) (w 0x963bd82d68017 0x241c01a800b037a 0xca005c0070042 0xd400580bf0352))) (q (q (w 0x4448383c9000e 0x27403b80ec8017 0x25e400540118386 0x42015c02f0017) (w 0x5740a84011816e 0x29a410d82a913fa 0x22c044808700d6 0x44002804d0042)) (q (w 0x241c003800b0056 0x46015809d11ea 0xa200fc01f02c5 0xaa400f81b30716) (w 0x4ec0f880d1051a 0xf24010801102c6 0x1c0058005120e 0x18c07140118056))))))) (q (q (q (q (q (q (w 0x84045808703aa 0x83412380050056 0x2dc0a981c303ba 0x44003800b017e) (w 0x54c47a81c3009a 0x2dc4838011017e 0x23ec4bc80070016 0x18dc1da8432800b)) (q (w 0x67a003c6610caa 0x56c103400b85fa 0x14d409c401189ea 0x1942014c14f003f) (w 0x87c102402b8af2 0x4b404c402f8382 0xce12580f9022a 0x1c3c11180290b55))) (q (q (w 0x2a6a014c19305b6 0xd607580fd03f2 0x4d201fc7d70349 0x62020c29f044a) (w 0x384124401988b6 0x195c325845b0087 0x7a022c00508a2 0x5640c98123050e)) (q (w 0x193c32d80f5005e 0x11420686570cc2 0x69439c81890ace 0x14228819f0e62) (w 0x1640bd401f8c96 0x5d40bb81830256 0x114095812e808b 0x6406080f501f2)))) (q (q (q (w 0x1432b81a50e72 0x114432d4019803e 0x1cc40178029003f 0x6940cf85670e72) (w 0x64327840d0312 0x192c002865701ea 0x122c0e587788033 0x3e4019849f01e6)) (q (w 0xb940cf87691156 0x16bc54a80f503ce 0x38454e4029834a 0x1432b80f500d2) (w 0x1fdc1778579008b 0x6942de84550cb6 0x79c16286610ab2 0x195c07a80190cb2))) (q (q (w 0xa540144047800a 0x3d40f382cf08ce 0x69c0224049800a 0x11c32880490cb6) (w 0x19842ac81a50b7a 0x3d400c865903ce 0x822022c0050cae 0xcc01482530026)) (q (w 0x67c3b488ab0e62 0x2a5407a81e705ca 0x2a2014c1a50b5e 0x194c20d816d0082) (w 0x115432883b90652 0x15642de84670052 0x19640f381a50cc2 0xa6327865701ea))))) (q (q (q (q (w 0x92c17783290055 0xa432d81930fee 0x79c16280450c9e 0x19642ac866101ea) (w 0x640d285bd0cae 0x3340f34029800a 0xa7c08c80808057 0x1da4007816d064e)) (q (w 0x4b40cf85ad152a 0x155c07a802f0056 0x4c287404180d2 0x89c38b82090396) (w 0x5d40c988df0066 0x155c2a2802f0082 0xb94015813300d2 0x79c0cf85ad152a))) (q (q (w 0x30400d401381ea 0xac09580130c9e 0x195c32c855901ea 0x64002802909be) (w 0x14c30f40138c96 0x159c002882300b6 0x25a409840198b92 0x4401f8183029a)) (q (w 0x30401a819b0256 0x15140c480190c9e 0x1964064858b00d2 0x4c566865b000a) (w 0x6622980128023 0x37430f40118022 0x6242b3864f1046 0x38400289390cb6)))) (q (q (q (w 0x6400880051272 0x1164325801308be 0x116400940118026 0x181c50883f68033) (w 0x198432880e10cb6 0x193c00dc0050cb2 0xf3c32d8101023e 0x198400c80050026)) (q (w 0x117c00984530022 0x2e2008c64b0026 0x582009c24501fe 0x4a4037800905c2) (w 0xda00cc11d000a 0x8c1dc861f01ba 0x197c03383eb0ca6 0x64c22c86570032))) (q (q (w 0x44010864f0cb6 0xe2c0c04019800a 0xb6c2e480650cbe 0x137c00c8189060a) (w 0x84327840d000a 0x116432b865b0022 0x3bc49c81688033 0x8400280b901b2)) (q (w 0x8c06a81048047 0xc1431b8545043a 0x64330837900d2 0x84327865b0326) (w 0x1f200cc0050022 0x62418282db0b92 0x3b403b8a628047 0x8c33040298386)))))) (q (q (q (q (q (w 0x132c009c0130052 0x193c0c980190cb2 0xf3c002865b0042 0x16c02940238022) (w 0x15142c585c9020a 0x1a40648189060a 0x6432c86510046 0x196c00880210c9e)) (q (w 0x1400c80c5000a 0xd3a011c4530033 0x90429180b90b66 0xa7c1438283043a) (w 0x67c2d684cb0462 0xae22880188053 0xea017c1c3070d 0x2c41d786550742))) (q (q (w 0xce19e86590ca2 0x2ec3f9821d0281 0x21c04580090c6e 0x8432781af075e) (w 0xd406c8006806b 0x7a40de833d0066 0x1b94064859f05ae 0xa40c8860700d2)) (q (w 0x195c2ac802f0cc2 0x6423384510046 0x44010864f000a 0x87427182bc800f) (w 0x3bc0b580b904ba 0x129c29185b3149e 0x6140cf85ad0996 0x45a019c0290316)))) (q (q (q (w 0x6f419e816d006a 0xcc16b81e9000e 0x1eac01786610052 0x156403481a10dca) (w 0x6423384510cb2 0x1400880210c9e 0x1fc2003c0230cae 0x195c2ac81e9067a)) (q (w 0x37400a861e8053 0x8432781910c0e 0x1400880070cbe 0x543838230802b) (w 0x193c12f8029093a 0x1c01180110042 0x71200ac0190056 0x541aa8415084e))) (q (q (w 0x1eac2ac8659000e 0x195c328802b0342 0xf200ac6610046 0x7a403c80bd0a92) (w 0x137c24f8897004a 0x1a42ac86e5002a 0x195c003865f0056 0x804002864f0046)) (q (w 0x116c003c0110042 0x6622f8006802b 0x1400181d502e1 0x240aa81108047) (w 0x22012c00503aa 0xe00180230112 0xfb4096800f0399 0xf641ee85ab02ea))))) (q (q (q (q (w 0x35c10c40098326 0xdb400480ef0172 0x90410e80210c9e 0x6f408780248013) (w 0x194c0008003003a 0xb6c0f782730012 0x193c191865b060a 0x1a42a285590042)) (q (w 0x195c0cf87690b5a 0x1400a86590032 0x1c22a8011000e 0x197a001c09b0003) (w 0x41400286571056 0x114422c865b0c9e 0xc1432740038006 0x192a003c65b000a))) (q (q (w 0x1c327861f044a 0xc14002400788a2 0x4ac0f94009803e 0x196c154819301a2) (w 0x3a407380ef04e6 0x40c0b2800d08a2 0x43278009043a 0xc0038459000a)) (q (w 0x5c04882088007 0x114c32b800b01ea 0xbfc2ab865b030a 0x1a402a8305053e) (w 0x187c11280050002 0x52a003c64f0c96 0xc40d881130ffe 0x41c1c587c706fa)))) (q (q (q (w 0x1422989630216 0xc12004c001017e 0x196c327838b0212 0x405f80050012) (w 0xf3c0094009800e 0x1432d80c50326 0xda2005c4cb0cb2 0x41c064833d0b2e)) (q (w 0x2c22989630772 0x193c00180070002 0x73a005c0090ca6 0xcf41e48373011e) (w 0x12742cb8a6f02ae 0x197c08281990192 0x2432786530016 0x40018007017e))) (q (q (w 0x196c11283048007 0x9c327861f0c96 0x1400080030646 0x482001c00308aa) (w 0xb7c32540078002 0x1c0c6849d0cbe 0xc010861f0182 0x140218656800f)) (q (w 0xc01084510c96 0x1c00d400988b2 0x2e00184530012 0x3600180210096) (w 0x197c07a822b0125 0xf2430f864b0cae 0x14004800d0016 0x2600180210002)))))))) (q (q (q (w 0x3dc0bf400b88be 0x82c10481bd043a 0x9cc01c400d800a 0xb4000800d0416) (w 0x1964330865b01ea 0x140cf87310cae 0x116c1e48455000e 0xc01080090016)) (q (w 0x1e00180210c96 0x8ac22a81b90cb5 0x2430f86570cbe 0x84325800b000e) (w 0x2a41cd80038006 0xc06e86070322 0xa92003c0050c9e 0x181c49b8191015a))) (w 0x9c034800301ba 0x1c32780050002 0x301be 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h79 h80 h95 h108 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1341,Z2682,Z3884⟩,⟨(R u65 Z447 65),Z1510,(R (R Z2911 u104 104) u128 128),Z4049⟩,⟨Z953,Z1892,(R u63 Z3268 63),Z953⟩,⟨(R Z1176 u95 95),Z2211,Z3665,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),Z1397,Z2736,Z3923⟩,⟨Z554,Z1546,Z2968,Z4077⟩,⟨(R u82 Z1000 82),(R (R Z1955 u104 104) u110 110),Z3397,(R u82 Z1000 82)⟩,⟨Z1210,Z2283,Z3741,Z1210⟩⟩,⟨⟨(R u65 Z231 65),Z1425,Z2793,Z3957⟩,⟨Z663,(R u98 Z1739 98),Z3010,Z4153⟩,⟨Z1064,Z2070,Z3540,Z1064⟩,⟨Z1239,Z2488,Z3810,Z1239⟩⟩,⟨⟨Z330,Z1478,(R u127 (R u119 Z2850 119) 127),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u112 (R u80 Z823 80) 112),(R Z1796 u97 97),Z3194,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3594,(R u82 Z1115 82)⟩,⟨Z1280,(R u119 Z2627 119),Z3858,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1366 u31 31) u59 59),(R Z2697 u114 114),Z3900⟩,⟨Z460,Z1516,(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),Z3317,(R Z966 u81 81)⟩,⟨Z1186,(R u112 (R u108 Z2254 108) 112),Z3684,Z1186⟩⟩,⟨⟨Z139,Z1402,Z2755,Z3930⟩,⟨(R (R Z587 u16 16) u44 44),Z1552,Z2975,Z4110⟩,⟨Z1021,Z1971,Z3488,Z1021⟩,⟨Z1217,(R Z2302 u61 61),Z3784,Z1217⟩⟩,⟨⟨(R u65 Z238 65),Z1432,(R Z2800 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z667 u79 79),Z1754,(R Z3017 u114 114),Z4157⟩,⟨(R Z1072 u81 81),Z2083,Z3553,(R Z1072 u81 81)⟩,⟨Z1248,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826,Z1248⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1495 u95 95) u125 125),Z2870,Z4030⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1827 98) 108),(R Z3200 u61 61),(R u82 Z907 82)⟩,⟨Z1129,(R u98 Z2151 98),Z3615,Z1129⟩,⟨(R Z1286 u81 81),Z2647,Z3862,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,Z2710,Z3906⟩,⟨Z515,Z1530,Z2948,Z4064⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3327,(R u18 Z972 18)⟩,⟨Z1190,(R u108 Z2259 108),Z3718,Z1190⟩⟩,⟨⟨(R Z189 u66 66),Z1410,Z2767,Z3937⟩,⟨Z618,(R (R Z1630 u16 16) u31 31),(R Z2991 u50 50),Z4121⟩,⟨Z1038,(R Z1984 u55 55),Z3495,Z1038⟩,⟨Z1225,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3792,Z1225⟩⟩,⟨⟨Z262,Z1444,(R u127 (R u119 Z2834 119) 127),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u80 Z700 80),Z1766,(R (R Z3094 u44 44) u59 59),Z4161⟩,⟨(R u18 Z1087 18),Z2102,Z3575,(R u18 Z1087 18)⟩,⟨(R Z1259 u17 17),Z2597,Z3830,(R Z1259 u17 17)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1499 u95 95) u125 125),(R Z2880 u55 55),Z4034⟩,⟨Z924,Z1855,(R (R Z3225 u125 125) u128 128),Z924⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2191 u44 44) u59 59),Z3620,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u18 Z1303 18),Z2655,Z3873,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1392 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z528,Z1536,(R Z2962 u123 123),Z4073⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z3335,(R u18 Z985 18)⟩,⟨Z1198,(R u112 (R u108 Z2267 108) 112),Z3724,Z1198⟩⟩,⟨⟨(R u1 Z207 1),Z1414,Z2781,Z3945⟩,⟨Z651,(R u80 Z1649 80),Z2997,Z4128⟩,⟨(R Z1048 u17 17),Z2030,Z3517,(R Z1048 u17 17)⟩,⟨Z1230,Z2349,Z3803,Z1230⟩⟩,⟨⟨Z303,(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2843 119) 127),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u112 (R u80 Z818 80) 112),Z1790,(R u108 Z3113 108),Z4165⟩,⟨(R u82 Z1107 82),(R Z2112 u97 97),Z3582,(R u82 Z1107 82)⟩,⟨Z1268,(R (R Z2616 u55 55) u59 59),Z3837,Z1268⟩⟩,⟨⟨(R u1 Z426 1),Z1503,(R u119 Z2886 119),Z4045⟩,⟨(R Z941 u17 17),Z1880,(R u63 Z3235 63),(R Z941 u17 17)⟩,⟨Z1156,(R Z2196 u59 59),Z3639,Z1156⟩,⟨(R u82 Z1323 82),(R Z2671 u50 50),Z3880,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1343,Z2691,Z3885⟩,⟨(R u65 Z449 65),Z1513,Z2912,Z4050⟩,⟨Z960,Z1893,(R u63 Z3269 63),Z960⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3670,Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1399,(R u119 Z2739 119),Z3924⟩,⟨Z558,Z1547,Z2969,Z4078⟩,⟨(R u82 Z1007 82),Z1958,Z3403,(R u82 Z1007 82)⟩,⟨Z1211,(R Z2297 u61 61),Z3756,Z1211⟩⟩,⟨⟨(R u65 Z232 65),Z1427,Z2794,Z3958⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3013 u114 114),Z4154⟩,⟨Z1069,Z2074,Z3542,Z1069⟩,⟨Z1242,Z2499,Z3813,Z1242⟩⟩,⟨⟨Z332,Z1479,(R u127 (R u119 Z2852 119) 127),Z4019⟩,⟨(R u80 (R Z824 u79 79) 80),(R u34 Z1800 34),Z3195,(R u80 (R Z824 u79 79) 80)⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3596,(R u82 Z1119 82)⟩,⟨(R Z1282 u81 81),(R u119 Z2632 119),Z3859,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1367 u31 31) u59 59),(R Z2699 u114 114),Z3901⟩,⟨Z471,Z1520,(R (R Z2934 u59 59) u61 61),Z4060⟩,⟨(R Z969 u81 81),Z1905,Z3318,(R Z969 u81 81)⟩,⟨Z1187,(R u112 (R u108 Z2255 108) 112),Z3686,Z1187⟩⟩,⟨⟨Z158,Z1404,Z2756,Z3934⟩,⟨(R (R Z590 u16 16) u44 44),Z1606,Z2977,Z4111⟩,⟨Z1023,(R Z1979 u55 55),Z3489,Z1023⟩,⟨Z1222,Z2320,Z3786,Z1222⟩⟩,⟨⟨(R u65 Z239 65),Z1433,(R Z2801 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z668 u79 79),Z1763,Z3071,Z4158⟩,⟨(R Z1074 u81 81),Z2091,Z3559,(R Z1074 u81 81)⟩,⟨Z1251,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3827,Z1251⟩⟩,⟨⟨Z353,(R (R Z1496 u95 95) u125 125),Z2871,Z4031⟩,⟨(R u82 Z910 82),(R u108 (R u98 Z1839 98) 108),(R Z3201 u61 61),(R u82 Z910 82)⟩,⟨Z1130,(R u108 (R u98 Z2157 98) 108),Z3616,Z1130⟩,⟨(R u18 Z1290 18),Z2652,Z3864,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1388 u95 95),Z2719,Z3912⟩,⟨Z516,Z1533,(R (R Z2959 u123 123) u125 125),Z4067⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),Z3328,(R u18 Z981 18)⟩,⟨Z1191,(R u112 (R u108 Z2261 108) 112),Z3719,Z1191⟩⟩,⟨⟨(R Z191 u66 66),Z1411,Z2768,Z3938⟩,⟨Z624,(R (R Z1631 u16 16) u31 31),Z2992,Z4122⟩,⟨Z1039,(R u119 Z1996 119),Z3496,Z1039⟩,⟨Z1226,(R (R Z2328 u111 111) u125 125),Z3794,Z1226⟩⟩,⟨⟨Z283,Z1446,(R u127 (R u119 Z2837 119) 127),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z722 u110 110),(R Z1768 u33 33),(R (R Z3096 u44 44) u59 59),Z4162⟩,⟨(R u18 Z1089 18),Z2103,Z3577,(R u18 Z1089 18)⟩,⟨(R Z1260 u17 17),Z2604,Z3832,(R Z1260 u17 17)⟩⟩,⟨⟨(R Z379 u16 16),Z1500,(R Z2881 u55 55),Z4035⟩,⟨Z926,Z1866,(R (R (R Z3226 u110 110) u125 125) u128 128),Z926⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2193 u44 44) u59 59),Z3632,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1311,Z2656,Z3874,Z1311⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1393 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z532,Z1539,(R (R Z2964 u123 123) u125 125),Z4074⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3337,(R u82 Z997 82)⟩,⟨Z1200,(R u112 (R u108 Z2268 108) 112),Z3735,Z1200⟩⟩,⟨⟨(R u1 Z211 1),Z1418,Z2787,Z3946⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),Z2998,Z4129⟩,⟨Z1051,(R Z2033 u48 48),Z3536,Z1051⟩,⟨Z1231,(R u63 Z2394 63),Z3805,Z1231⟩⟩,⟨⟨Z310,(R (R Z1470 u31 31) u61 61),(R u127 (R u119 Z2846 119) 127),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u112 (R u80 Z819 80) 112),Z1792,(R u108 Z3117 108),Z4166⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3589,(R u82 Z1109 82)⟩,⟨Z1273,(R (R Z2619 u55 55) u59 59),Z3847,Z1273⟩⟩,⟨⟨Z429,Z1504,(R u119 Z2889 119),Z4046⟩,⟨Z948,Z1882,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z948⟩,⟨(R u119 Z1159 119),(R u108 Z2198 108),Z3641,(R u119 Z1159 119)⟩,⟨(R u82 Z1325 82),(R Z2673 u50 50),Z3881,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),(R Z2694 u114 114),Z3886⟩,⟨(R u65 Z450 65),Z1514,Z2922,Z4053⟩,⟨Z961,Z1898,(R u63 Z3271 63),Z961⟩,⟨Z1184,(R u112 (R u108 Z2250 108) 112),Z3680,Z1184⟩⟩,⟨⟨(R u65 Z129 65),Z1400,(R Z2751 u125 125),Z3925⟩,⟨(R Z560 u79 79),Z1548,Z2971,Z4108⟩,⟨(R u82 Z1009 82),Z1959,Z3437,(R u82 Z1009 82)⟩,⟨Z1213,(R Z2299 u61 61),Z3763,Z1213⟩⟩,⟨⟨(R u65 Z233 65),Z1429,Z2795,Z3959⟩,⟨(R Z665 u79 79),Z1746,(R Z3015 u114 114),Z4155⟩,⟨(R Z1070 u81 81),Z2076,Z3543,(R Z1070 u81 81)⟩,⟨Z1245,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3817,Z1245⟩⟩,⟨⟨Z333,Z1481,(R u119 Z2855 119),Z4028⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R Z3198 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3613,(R u82 Z1120 82)⟩,⟨(R Z1283 u81 81),(R u119 Z2633 119),Z3860,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,Z2700,Z3902⟩,⟨(R Z509 u66 66),Z1527,(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨Z970,(R u34 Z1906 34),Z3324,Z970⟩,⟨Z1188,(R u112 (R u108 Z2256 108) 112),Z3688,Z1188⟩⟩,⟨⟨Z172,Z1406,Z2761,Z3935⟩,⟨(R u108 (R u80 Z598 80) 108),Z1617,Z2978,Z4112⟩,⟨Z1027,(R Z1982 u55 55),Z3491,Z1027⟩,⟨Z1223,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3787,Z1223⟩⟩,⟨⟨Z249,Z1437,(R Z2802 u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z670 u79 79),Z1764,(R (R Z3092 u44 44) u59 59),Z4159⟩,⟨Z1076,Z2093,Z3564,Z1076⟩,⟨Z1254,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3828,Z1254⟩⟩,⟨⟨Z360,(R (R Z1497 u95 95) u125 125),Z2872,Z4032⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 (R u98 Z1840 98) 108),Z3221,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1132,Z2170,Z3617,Z1132⟩,⟨(R u18 Z1293 18),Z2653,Z3866,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1389 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z521,Z1534,(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z3331,(R u18 Z983 18)⟩,⟨Z1192,(R u112 (R u108 Z2262 108) 112),Z3721,Z1192⟩⟩,⟨⟨Z194,Z1412,(R Z2778 u50 50),Z3939⟩,⟨Z628,(R u80 Z1644 80),Z2994,Z4123⟩,⟨Z1043,(R (R Z2006 u104 104) u111 111),Z3498,Z1043⟩,⟨Z1227,Z2339,Z3800,Z1227⟩⟩,⟨⟨(R Z294 u66 66),Z1447,(R u127 (R u119 Z2840 119) 127),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u112 (R u80 Z816 80) 112),Z1777,(R u108 Z3111 108),Z4163⟩,⟨(R u18 Z1094 18),Z2106,Z3578,(R u18 Z1094 18)⟩,⟨Z1262,Z2610,Z3833,Z1262⟩⟩,⟨⟨(R Z402 u104 104),Z1501,(R Z2883 u55 55),Z4038⟩,⟨Z935,Z1868,(R (R (R Z3227 u110 110) u125 125) u128 128),Z935⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2194 u44 44) u59 59),Z3633,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u82 Z1316 82),Z2664,Z3875,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,(R u119 Z2729 119),Z3917⟩,⟨Z546,Z1541,Z2965,Z4075⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z3339,(R u82 Z998 82)⟩,⟨Z1202,(R u108 Z2273 108),Z3737,Z1202⟩⟩,⟨⟨(R u1 Z213 1),Z1421,Z2788,Z3955⟩,⟨Z653,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3003,Z4130⟩,⟨Z1058,Z2064,Z3538,Z1058⟩,⟨Z1235,(R u63 Z2396 63),Z3806,Z1235⟩⟩,⟨⟨Z316,(R (R Z1471 u31 31) u61 61),(R u127 (R u119 Z2847 119) 127),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z1794 u97 97),(R (R Z3119 u123 123) u128 128),Z4167⟩,⟨(R u82 Z1113 82),(R Z2115 u97 97),Z3591,(R u82 Z1113 82)⟩,⟨Z1274,(R (R Z2620 u55 55) u59 59),Z3849,Z1274⟩⟩,⟨⟨(R u65 Z443 65),Z1506,(R u119 Z2892 119),Z4047⟩,⟨Z951,Z1886,(R u63 Z3265 63),Z951⟩,⟨(R u119 Z1162 119),(R u108 Z2200 108),Z3642,(R u119 Z1162 119)⟩,⟨(R u82 Z1329 82),Z2678,Z3882,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),(R Z2696 u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u65 Z452 65),Z1515,Z2932,Z4055⟩,⟨Z963,(R Z1901 u97 97),(R u63 Z3273 63),Z963⟩,⟨Z1185,(R u108 Z2252 108),Z3683,Z1185⟩⟩,⟨⟨(R u65 Z130 65),Z1401,Z2753,Z3929⟩,⟨Z565,Z1551,Z2972,Z4109⟩,⟨(R u82 Z1011 82),Z1969,Z3439,(R u82 Z1011 82)⟩,⟨Z1216,(R Z2300 u61 61),Z3765,Z1216⟩⟩,⟨⟨(R u65 Z237 65),Z1430,Z2799,Z3960⟩,⟨(R Z666 u79 79),Z1751,(R Z3016 u114 114),Z4156⟩,⟨(R Z1071 u81 81),Z2080,Z3547,(R Z1071 u81 81)⟩,⟨Z1247,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3823,Z1247⟩⟩,⟨⟨Z345,Z1490,Z2859,Z4029⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R Z3199 u61 61),(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),(R u108 (R u98 Z2145 98) 108),Z3614,(R u82 Z1121 82)⟩,⟨(R Z1285 u81 81),(R Z2644 u123 123),Z3861,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1370,Z2707,Z3903⟩,⟨Z512,Z1528,(R (R Z2938 u59 59) u61 61),Z4063⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3325,(R u18 Z971 18)⟩,⟨Z1189,(R u108 Z2257 108),Z3691,Z1189⟩⟩,⟨⟨Z174,Z1407,Z2762,Z3936⟩,⟨(R u108 (R u80 Z610 80) 108),(R (R Z1629 u16 16) u31 31),(R Z2989 u50 50),Z4113⟩,⟨Z1032,(R Z1983 u55 55),Z3493,Z1032⟩,⟨Z1224,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3789,Z1224⟩⟩,⟨⟨Z261,Z1438,(R Z2805 u114 114),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u80 Z699 80),Z1765,(R Z3093 u59 59),Z4160⟩,⟨(R u18 Z1081 18),Z2096,Z3572,(R u18 Z1081 18)⟩,⟨(R Z1256 u17 17),Z2594,Z3829,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z377 u16 16),(R Z1498 u125 125),Z2877,Z4033⟩,⟨Z917,Z1852,(R (R (R Z3224 u110 110) u125 125) u128 128),Z917⟩,⟨Z1135,Z2181,Z3619,Z1135⟩,⟨(R u18 Z1299 18),Z2654,Z3868,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1390 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z522,Z1535,(R (R Z2961 u123 123) u125 125),Z4069⟩,⟨(R u18 Z984 18),(R u34 Z1917 34),Z3333,(R u18 Z984 18)⟩,⟨Z1197,(R u112 (R u108 Z2266 108) 112),Z3722,Z1197⟩⟩,⟨⟨(R u1 Z206 1),Z1413,(R Z2779 u50 50),(R (R Z3940 u15 15) u79 79)⟩,⟨Z650,(R u80 Z1646 80),Z2995,Z4127⟩,⟨(R Z1044 u17 17),Z2021,Z3506,(R Z1044 u17 17)⟩,⟨Z1228,Z2348,Z3801,Z1228⟩⟩,⟨⟨Z300,Z1452,(R u127 (R u119 Z2841 119) 127),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u80 Z817 80),Z1779,Z3112,Z4164⟩,⟨(R u82 Z1103 82),Z2109,Z3579,(R u82 Z1103 82)⟩,⟨Z1265,(R (R Z2615 u55 55) u59 59),Z3835,Z1265⟩⟩,⟨⟨(R u1 Z423 1),Z1502,(R Z2884 u55 55),Z4044⟩,⟨Z936,(R Z1874 u33 33),(R (R Z3229 u110 110) u128 128),Z936⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2195 u44 44) u59 59),Z3635,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u82 Z1319 82),Z2665,Z3876,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1395,(R u119 Z2730 119),(R (R Z3919 u15 15) u79 79)⟩,⟨Z548,Z1542,Z2966,Z4076⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z3341,(R u82 Z999 82)⟩,⟨Z1203,Z2276,Z3739,Z1203⟩⟩,⟨⟨(R u65 Z221 65),Z1424,Z2789,Z3956⟩,⟨Z654,(R u98 Z1735 98),Z3004,Z4131⟩,⟨Z1063,Z2067,Z3539,Z1063⟩,⟨Z1236,(R u63 Z2399 63),Z3809,Z1236⟩⟩,⟨⟨Z319,(R (R Z1473 u31 31) u61 61),(R u127 (R u119 Z2849 119) 127),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u112 (R u80 Z822 80) 112),(R Z1795 u97 97),Z3177,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u82 Z1114 82),Z2117,Z3593,(R u82 Z1114 82)⟩,⟨Z1277,(R u119 Z2621 119),Z3854,Z1277⟩⟩,⟨⟨(R u65 Z446 65),Z1507,Z2898,Z4048⟩,⟨Z952,Z1887,(R u63 Z3266 63),Z952⟩,⟨(R u119 Z1168 119),(R u108 Z2205 108),Z3644,(R u119 Z1168 119)⟩,⟨(R u82 Z1332 82),Z2681,Z3883,(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
