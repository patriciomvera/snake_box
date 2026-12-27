import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7084346957107568115856) (lf 1761367) (lf 68727329235005)) (node (lf 360297316978098184) (lf 32439015923739) (lf 68725987057755) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 128108608413863) (lf 119859653066816)) (node (lf 129205167038635) (lf 14027448519) (lf 62129655578704) (lf 129205167038635))) (node (node (lf 10134610055) (lf 102816619585683) (lf 53332287348821) (lf 3326211)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 139103322218709) (lf 102265050841116)) (node (lf 160532187676712) (lf 7047159881) (lf 136904835915977) (lf 138552290541646)) (node (lf 12685025453) (lf 62128917192777) (lf 63228563054643) (lf 12685025453))) (node (node (lf 5033287691) (lf 3691397158) (lf 123709622509769) (lf 3293509)) (node (lf 118209782145159) (lf 103916399599773) (lf 1761487) (lf 1785946)) (node (lf 127005875364007) (lf 129206509478091) (lf 58830449360938) (lf 128657893703776)) (node (lf 96768768688270) (lf 1728595) (lf 66528306159701) (lf 96768768688270))) (node (node (lf 1171471) (lf 16711606425) (lf 50583642456090) (lf 3187075)) (node (lf 120407060603019) (lf 532540) (lf 63229100089443) (lf 128655075131446)) (node (lf 11879653513) (lf 14027432139) (lf 132507057873101) (lf 11879653513)) (node (lf 106114751783085) (lf 1089990970819895442) (lf 1135043461982863540) (lf 106114751783085)))) (node (node (node (lf 9799024774) (lf 63225610018867) (lf 48384350765126) (lf 68726725247036)) (node (lf 7674638247921714299016) (lf 32438948806682) (lf 68725718605853) (lf 102264782405656)) (node (lf 12953297041) (lf 127008023060679) (lf 1044962122311188646) (lf 131954281152576)) (node (lf 129204361715851) (lf 13893165199) (lf 132507057856721) (lf 129204361715851))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 66526963769431) (lf 3195173)) (node (lf 1237015) (lf 68723570860061) (lf 139103322218653) (lf 119857237147676)) (node (lf 12081004712) (lf 13490512009) (lf 136905372803241) (lf 128657222615126)) (node (lf 15906349229) (lf 132506252353743) (lf 63228495937586) (lf 15906349229))) (node (node (lf 13624254603) (lf 12282388647) (lf 136904298930389) (lf 3162451)) (node (lf 1253525) (lf 139101174472885) (lf 53332488683600) (lf 1966192)) (node (lf 1035927981531660455) (lf 129207314768011) (lf 129758144512202) (lf 128658296356966)) (node (lf 35737416622125) (lf 63227757748243) (lf 68727597867061) (lf 35737416622125))) (node (node (lf 43433863536651) (lf 12953395353) (lf 14832853195) (lf 1179664)) (node (lf 981870491076804746) (lf 1581245) (lf 15705358563) (lf 105565599039546)) (node (lf 15637749897) (lf 14832771277) (lf 130307900154029) (lf 15637749897)) (node (lf 97318524493969) (lf 6241853525) (lf 2039929) (lf 97318524493969)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 14564384979) (lf 139104597410012)) (node (lf 12013707411) (lf 103366643826858) (lf 68725987057693) (lf 119856968712216)) (node (lf 15100747921) (lf 127007486173319) (lf 66528037642343) (lf 117661569302606)) (node (lf 1053944578930204810) (lf 62127843434573) (lf 132506990739632) (lf 1053944578930204810))) (node (node (lf 92919001325703) (lf 7852236853) (lf 66526426882073) (lf 3309867)) (node (lf 47832446984211) (lf 68723839311917) (lf 8265136760400524181660) (lf 136349911810076)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 1117024664621465768) (lf 123159932829786)) (node (lf 26941189316623) (lf 132506252353737) (lf 133605898215603) (lf 26941189316623))) (node (node (lf 11476885643) (lf 12953510069) (lf 9150593986187843240136) (lf 3342691)) (node (lf 32437539397651) (lf 139100905971869) (lf 6510280784) (lf 105564793733166)) (node (lf 3288670247) (lf 1053962173398212746) (lf 129207784521898) (lf 133056611369066)) (node (lf 62125695688721) (lf 133605092925651) (lf 139104933028083) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 864791196094234776) (lf 121510733373595) (lf 113259361976336)) (node (lf 1286173) (lf 1679561) (lf 57731273482279) (lf 123157785346106)) (node (lf 58827831894059) (lf 15906480269) (lf 139104127393965) (lf 58827831894059)) (node (lf 132503030849681) (lf 14832804051) (lf 8121122904) (lf 132503030849681)))) (node (node (node (lf 9597689991) (lf 133602945179827) (lf 14430134423) (lf 3162371)) (node (lf 14161207443) (lf 102816283967642) (lf 121510733455517) (lf 131951596797976)) (node (lf 123155772539024) (lf 1035945575865442438) (lf 13282196226605859799080) (lf 128656685744206)) (node (lf 11879686315) (lf 53331750412305) (lf 1085497268139327664) (lf 11879686315))) (node (node (lf 756688309946753158) (lf 1548469) (lf 53332287234073) (lf 3350935)) (node (lf 100615582834823) (lf 106115557187741) (lf 1843415) (lf 1523770)) (node (lf 100616656707719) (lf 58829979639883) (lf 1925227) (lf 133055537627226)) (node (lf 25841342136334) (lf 8855446076609906966728) (lf 1099011914909499570) (lf 25841342136334))) (node (node (lf 95118293082253) (lf 12953510041) (lf 9150593986187708924056) (lf 3285391)) (node (lf 50031738707979) (lf 9298010295745849426076) (lf 1843417) (lf 113261912113206)) (node (lf 1384615) (lf 7315497035) (lf 68727060930605) (lf 138554572243056)) (node (lf 62126769446953) (lf 133605092909203) (lf 139104664576181) (lf 62126769446953))) (node (node (lf 927820697673220230) (lf 1116998272919339160) (lf 990912328639266970) (lf 128652524994576)) (node (lf 14832345243) (lf 1630279) (lf 57181517430822) (lf 136351925076026)) (node (lf 102816082665643) (lf 43985767317518) (lf 1135039063399170220) (lf 102816082665643)) (node (lf 106114751733905) (lf 16443449557) (lf 16712114393) (lf 106114751733905))))) (node (node (node (node (lf 1138823) (lf 8855301943827497320616) (lf 48934106587159) (lf 68727262249052)) (node (lf 360314359609671692) (lf 32989308665898) (lf 53332555816989) (lf 85772107743256)) (node (lf 10537345169) (lf 56630151012359) (lf 127008828350631) (lf 123158187999296)) (node (lf 129204227498123) (lf 14027448463) (lf 62129655578672) (lf 129204227498123))) (node (node (lf 11208351879) (lf 133603213631667) (lf 66526426882133) (lf 3350935)) (node (lf 86321931657363) (lf 33539064504349) (lf 123709890928797) (lf 105563585773596)) (node (lf 1417385) (lf 14027399367) (lf 136904835915945) (lf 119861129461846)) (node (lf 11879686285) (lf 62128917192721) (lf 63779392733266) (lf 11879686285))) (node (node (lf 2885902347) (lf 3691397142) (lf 136903762043081) (lf 3342661)) (node (lf 819738705199775878) (lf 139100906021037) (lf 123159933796558) (lf 1835104)) (node (lf 127005338427527) (lf 129207314784459) (lf 130307900334251) (lf 131956428636256)) (node (lf 96768768655502) (lf 63227757764691) (lf 68727329415253) (lf 96768768655502))) (node (node (lf 43431850270731) (lf 12953493657) (lf 50583642390554) (lf 3219847)) (node (lf 120409073885339) (lf 4362567728) (lf 194620672491619) (lf 131953610063926)) (node (lf 15637815465) (lf 14832738507) (lf 132507057873069) (lf 15637815465)) (node (lf 97318524526737) (lf 1089990970954113170) (lf 1117027414004367540) (lf 97318524526737)))) (node (node (node (lf 1105927) (lf 63225878454323) (lf 48384350765078) (lf 139104664527069)) (node (lf 5570224147) (lf 103916399648939) (lf 68725987057749) (lf 105563317338136)) (node (lf 15100780689) (lf 118210990497927) (lf 127558852591782) (lf 133053792796736)) (node (lf 129205167022219) (lf 936862535504150670) (lf 132507057856689) (lf 129205167022219))) (node (node (lf 13356032135) (lf 1089971177462849682) (lf 53332287348761) (lf 3309861)) (node (lf 47830433718291) (lf 35738221977629) (lf 139103053717661) (lf 123155772080156)) (node (lf 1368103) (lf 14564335817) (lf 132506789159081) (lf 131955757547606)) (node (lf 15906218125) (lf 132505178595473) (lf 134706483716307) (lf 15906218125))) (node (node (lf 10403045515) (lf 12282388631) (lf 136903762026649) (lf 3178845)) (node (lf 1253513) (lf 106115557073053) (lf 53332488683600) (lf 1982578)) (node (lf 1035923583082487942) (lf 981897982156300426) (lf 129758144512170) (lf 131956831289446)) (node (lf 35737416622121) (lf 63228026183699) (lf 13724918087124272185396) (lf 35737416622121))) (node (node (lf 43433863536647) (lf 16711688361) (lf 14832853147) (lf 95667175669776)) (node (lf 981886983818403986) (lf 1581233) (lf 16242229475) (lf 113262180548666)) (node (lf 1400875) (lf 15906513101) (lf 139104396091597) (lf 1400875)) (node (lf 132503030849705) (lf 7852466261) (lf 66528306077785) (lf 132503030849705)))) (node (node (node (lf 4764852231) (lf 63225878437907) (lf 14564384967) (lf 139104597409980)) (node (lf 14161191059) (lf 103366643826842) (lf 105181121531399715324264476) (lf 123155503644696)) (node (lf 15101075609) (lf 127008023044231) (lf 62129454243913) (lf 119860592590926)) (node (lf 1417261) (lf 53331750412361) (lf 1085497268139327664) (lf 1417261))) (node (node (lf 110512261111943) (lf 1482931) (lf 66526963769429) (lf 3211569)) (node (lf 47832446984199) (lf 68723839311901) (lf 9298167940976811344028) (lf 138548935098396)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 126458467762266)) (node (lf 26391433527334) (lf 123709085524113) (lf 134156727894226) (lf 26391433527334))) (node (node (lf 13624369291) (lf 12282405017) (lf 8265118743802991411352) (lf 3309929)) (node (lf 32437539397643) (lf 139100905906333) (lf 53332488683600) (lf 113261375242286)) (node (lf 7046766631) (lf 1679437) (lf 1941613) (lf 136355146301546)) (node (lf 35737416605713) (lf 133605361361107) (lf 136905641320661) (lf 35737416605713))) (node (node (lf 113811198713999) (lf 1116998272919437480) (lf 14698569931) (lf 117657408552976)) (node (lf 51129237069837) (lf 1745097) (lf 57731273252903) (lf 126456320278586)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 1135039063399416012) (lf 58827026554891)) (node (lf 106114751766673) (lf 16443416787) (lf 8121024600) (lf 106114751766673)))) (node (node (node (lf 10134560903) (lf 102816485367955) (lf 14430036119) (lf 3187075)) (node (lf 12013756563) (lf 1548349) (lf 139103053766861) (lf 136349643374616)) (node (lf 123158188490904) (lf 5436416071) (lf 136905372803303) (lf 131955220676686)) (node (lf 12684992683) (lf 62127843434513) (lf 1990771) (lf 12684992683))) (node (node (lf 900812294652502150) (lf 2007221) (lf 66526963769369) (lf 3178821)) (node (lf 118207768879239) (lf 139101174472891) (lf 1843407) (lf 1572928)) (node (lf 127005875314855) (lf 50033081278475) (lf 59380809351242) (lf 136354072559706)) (node (lf 97318524510375) (lf 8265082710607389065360) (lf 133605831098546) (lf 97318524510375))) (node (node (lf 112711552966797) (lf 16711688375) (lf 1794139) (lf 3277173)) (node (lf 10404224881745549475850) (lf 9298023808193998979228) (lf 1843409) (lf 119858981978166)) (node (lf 11342766217) (lf 6241787981) (lf 13429734148749316948012) (lf 138555109113976)) (node (lf 62125695639569) (lf 133605361344659) (lf 134706483601589) (lf 62125695639569))) (node (node (lf 927837190414786698) (lf 1116998272785121432) (lf 1810525) (lf 131951059927056)) (node (lf 121508719730843) (lf 47834058006599) (lf 56631426072614) (lf 138550948364346)) (node (lf 96218878664843) (lf 43985767284750) (lf 1974385) (lf 96218878664843)) (node (lf 132504104607913) (lf 16443482325) (lf 136905574121688) (lf 132504104607913))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 48934106488855) (lf 68727262249020)) (node (lf 9731956877) (lf 32989308665882) (lf 68725718605901) (lf 1245208)) (node (lf 12953297049) (lf 12027736546106405347334) (lf 127558852821190) (lf 126456722931776)) (node (lf 102816082649227) (lf 113813078204559) (lf 62129655382064) (lf 102816082649227))) (node (node (lf 13355835527) (lf 133602945163411) (lf 48934106603545) (lf 3244315)) (node (lf 810733705035423890) (lf 68723570860085) (lf 139103322218701) (lf 113260167282716)) (node (lf 1482921) (lf 14564270279) (lf 128108608430249) (lf 123159664394326)) (node (lf 15906250925) (lf 132505178595533) (lf 63779392733234) (lf 15906250925))) (node (node (lf 10403029131) (lf 3691298838) (lf 119311441666201) (lf 3162439)) (node (lf 84122774184073) (lf 139100906021021) (lf 1843297) (lf 1884262)) (node (lf 127005875298439) (lf 129206375243915) (lf 130307900137643) (lf 136354475212896)) (node (lf 96218677297294) (lf 63228026200147) (lf 68727329415221) (lf 96218677297294))) (node (node (lf 43431850270727) (lf 16711688373) (lf 50033282596890) (lf 83572547584016)) (node (lf 120409073868947) (lf 532528) (lf 194621209362531) (lf 136351656640566)) (node (lf 1384585) (lf 15906480331) (lf 139104127639757) (lf 1384585)) (node (lf 132503030849709) (lf 1744981) (lf 1135041812513849524) (lf 132503030849709)))) (node (node (node (lf 1543577607) (lf 32439284424723) (lf 48384350666774) (lf 139104664527037)) (node (lf 5570256915) (lf 103916399648923) (lf 68725987057741) (lf 113259898847256)) (node (lf 15101075613) (lf 127007083520135) (lf 127008761233574) (lf 136352327729216)) (node (lf 837765199746654346) (lf 1712209) (lf 132506789224625) (lf 837765199746654346))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 66526426882121) (lf 3326245)) (node (lf 47830433718279) (lf 68723839311925) (lf 139103053652125) (lf 126454307012636)) (node (lf 56628003282983) (lf 15638077641) (lf 136904835670185) (lf 136353804124246)) (node (lf 8707709976289488486540) (lf 132506252353741) (lf 134706483716275) (lf 8707709976289488486540))) (node (node (lf 11476787339) (lf 100617327796375) (lf 136904298930377) (lf 3318163)) (node (lf 1777817) (lf 139101174472877) (lf 6510313560) (lf 2031736)) (node (lf 1035927981128999046) (lf 1053955576194228362) (lf 129758144315562) (lf 136354877866086)) (node (lf 35737416622097) (lf 12470512451469814947858) (lf 13724936101522781667380) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 16711688345) (lf 121510733439179) (lf 102264245534736)) (node (lf 981886983818403978) (lf 696397) (lf 16242262243) (lf 117660227125306)) (node (lf 32438747504683) (lf 15906611405) (lf 139104396091565) (lf 32438747504683)) (node (lf 106114751783057) (lf 7852499029) (lf 66528238960728) (lf 106114751783057)))) (node (node (node (lf 2617434119) (lf 11289920815357093109778) (lf 14564384919) (lf 139104597278908)) (node (lf 10403111059) (lf 103366643761306) (lf 139103322218715) (lf 126454038577176)) (node (lf 15101075601) (lf 963883583378350214) (lf 66528037642313) (lf 123159127523406)) (node (lf 4094009387) (lf 62127843434569) (lf 132506990543024) (lf 4094009387))) (node (node (lf 110511187435657) (lf 12685058227) (lf 53332287332377) (lf 3244337)) (node (lf 100615582834835) (lf 106115557187765) (lf 9298167940976811278492) (lf 1425454)) (node (lf 96218610196615) (lf 1663051) (lf 1117020816129196200) (lf 128657491050586)) (node (lf 26391433527310) (lf 132505178546321) (lf 134156727894194) (lf 26391433527310))) (node (node (lf 13624500363) (lf 16711606453) (lf 9150593986187843240088) (lf 3309933)) (node (lf 50031738724379) (lf 7084401006900703232156) (lf 15101305041) (lf 131953073193006)) (node (lf 7046832169) (lf 5436448843) (lf 68727060930667) (lf 138554169589866)) (node (lf 62126769446957) (lf 133604958691475) (lf 136905641320629) (lf 62126769446957))) (node (node (lf 113811198697611) (lf 1116998272919437464) (lf 14698569883) (lf 119856431841296)) (node (lf 51131384569869) (lf 1745101) (lf 57181517660230) (lf 128655343566906)) (node (lf 58827831861259) (lf 1695823) (lf 1080994218401956012) (lf 58827831861259)) (node (lf 132504104607917) (lf 14295916693) (lf 136905641238745) (lf 132504104607917)))) (node (node (node (lf 11208302727) (lf 133603213615283) (lf 972895731106496662) (lf 3227907)) (node (lf 14161240211) (lf 35738222026805) (lf 121510733389981) (lf 138548666662936)) (node (lf 123158188490896) (lf 5973286983) (lf 132506789404873) (lf 133054732320846)) (node (lf 11611234445) (lf 62128917192781) (lf 64329148555315) (lf 11611234445))) (node (node (lf 900812294652559497) (lf 16443220149) (lf 136903762043093) (lf 3227973)) (node (lf 118209782161559) (lf 103916399665309) (lf 1794263) (lf 1687630)) (node (lf 127004935774343) (lf 12175328519691929477130) (lf 59380809351210) (lf 138553095848026)) (node (lf 96218744414351) (lf 8855446076609906966672) (lf 2007157) (lf 96218744414351))) (node (node (lf 918828891648401546) (lf 12282306713) (lf 51133398278171) (lf 3309941)) (node (lf 102814874558611) (lf 1581121) (lf 15101305049) (lf 123157516910646)) (node (lf 15637749927) (lf 7315529805) (lf 13429788193594314162220) (lf 15637749927)) (node (lf 62126769446929) (lf 981902380739747986) (lf 139104933028053) (lf 62126769446929))) (node (node (lf 927837190414786694) (lf 1531963) (lf 53332555817045) (lf 133050571571216)) (node (lf 14832607389) (lf 56630687899719) (lf 128108608643271) (lf 113262583201856)) (node (lf 129204361732267) (lf 43435675926542) (lf 62129722499121) (lf 129204361732267)) (node (lf 132503030800529) (lf 16443416725) (lf 2072701) (lf 132503030800529))))) (node (node (node (node (lf 1204363) (lf 32439284441139) (lf 47834326425623) (lf 68727262117948)) (node (lf 14026940559) (lf 32989308600346) (lf 51133398229021) (lf 100065759117336)) (node (lf 15100780697) (lf 127007486189767) (lf 127558852821158) (lf 128655746220096)) (node (lf 129205167055019) (lf 13893197967) (lf 62129386946608) (lf 129205167055019))) (node (node (lf 11208417415) (lf 133603213598867) (lf 53332287348809) (lf 3178789)) (node (lf 954862087250813074) (lf 68723570860077) (lf 123709890863261) (lf 117658213859356)) (node (lf 1482925) (lf 15638012103) (lf 136905372803273) (lf 126458199326806)) (node (lf 12684992653) (lf 132505178595529) (lf 63779392602162) (lf 12684992653))) (node (node (lf 11476770955) (lf 30239925518358) (lf 136903762043033) (lf 3162443)) (node (lf 1253527) (lf 106115557138589) (lf 53332555800657) (lf 1917034)) (node (lf 819750800968704134) (lf 129206509461643) (lf 129207851638955) (lf 138553498501216)) (node (lf 1450033) (lf 63228026216531) (lf 68727597867093) (lf 1450033))) (node (node (lf 43433863553039) (lf 16711590041) (lf 14832853203) (lf 85771570872336)) (node (lf 120409073868939) (lf 4362567728) (lf 133606435250403) (lf 138550679928886)) (node (lf 1908905) (lf 13758980237) (lf 139104127639725) (lf 1908905)) (node (lf 106114751783081) (lf 5973385299) (lf 1135043461982617780) (lf 106114751783081)))) (node (node (node (lf 2617319431) (lf 63225878470707) (lf 47834259308566) (lf 139104664395965)) (node (lf 5570453523) (lf 102816351084699) (lf 53332555702301) (lf 117657945423896)) (node (lf 12953264273) (lf 127008023109831) (lf 1908841) (lf 138551351017536)) (node (lf 1053937981860438154) (lf 53331750412365) (lf 132506990739664) (lf 1053937981860438154))) (node (node (lf 22541129293831) (lf 7852171315) (lf 48934106505241) (lf 3162407)) (node (lf 47832447000599) (lf 35738221912093) (lf 9298167940976811344076) (lf 131951865233436)) (node (lf 56628540203047) (lf 15638143177) (lf 1117024664621465800) (lf 138552827412566)) (node (lf 1433647) (lf 132505178579089) (lf 134706483585203) (lf 1433647))) (node (node (lf 13624270987) (lf 100617260679318) (lf 136903761928345) (lf 3309923)) (node (lf 1269787) (lf 139101174472861) (lf 6510313552) (lf 2064508)) (node (lf 1384489) (lf 1053962173263995018) (lf 1062978719843958954) (lf 131957099724906)) (node (lf 62126769446959) (lf 12470512453668838203410) (lf 13724936103172250435636) (lf 62126769446959))) (node (node (lf 113809185431691) (lf 16711491737) (lf 121510733439131) (lf 105562780467216)) (node (lf 981886983751221386) (lf 178126521466952) (lf 1892455) (lf 119859250413626)) (node (lf 58827831877675) (lf 14832738445) (lf 132507057627309) (lf 58827831877675)) (node (lf 132504104607919) (lf 14564368595) (lf 8121122920) (lf 132504104607919)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 14430134471) (lf 139104060407996)) (node (lf 12013723795) (lf 846779546229620890) (lf 139103053766869) (lf 128653061865496)) (node (lf 105563586494608) (lf 1035941177416278150) (lf 66528037642281) (lf 126457662455886)) (node (lf 4094042157) (lf 62128917192783) (lf 132506722107568) (lf 4094042157))) (node (node (lf 110512261177481) (lf 16443154611) (lf 66526963769417) (lf 3309875)) (node (lf 118207768879251) (lf 106115557187757) (lf 1843419) (lf 1490998)) (node (lf 127005338443943) (lf 50033081294923) (lf 1117024664621220008) (lf 131956025983066)) (node (lf 26391433494542) (lf 132506252353681) (lf 134156727763122) (lf 26391433494542))) (node (node (lf 95118293049483) (lf 12953510057) (lf 9150593986187843141784) (lf 3342701)) (node (lf 50031738707987) (lf 9298023808194401697964) (lf 1843421) (lf 102266795671606)) (node (lf 11879653543) (lf 6241755211) (lf 68727060930637) (lf 136355548954736)) (node (lf 35737416572945) (lf 133605361377491) (lf 139104664576213) (lf 35737416572945))) (node (node (lf 113811198697607) (lf 1116992775226982552) (lf 14698504347) (lf 123154966773776)) (node (lf 12684861595) (lf 14228750536) (lf 57181517660198) (lf 131953878499386)) (node (lf 10994520702001000833034) (lf 43985767317574) (lf 1135037413930401964) (lf 10994520702001000833034)) (node (lf 132503030833297) (lf 14832836821) (lf 16712114409) (lf 132503030833297)))) (node (node (node (lf 13355786375) (lf 133602810945683) (lf 1777753) (lf 3293443)) (node (lf 14161436819) (lf 35738222026781) (lf 139103053766813) (lf 1277980)) (node (lf 123158188458128) (lf 5973352521) (lf 132506789404841) (lf 136353267253326)) (node (lf 15906218155) (lf 53331750395921) (lf 64329148424243) (lf 15906218155))) (node (node (lf 1812062219) (lf 1499191) (lf 119311441764505) (lf 3260741)) (node (lf 118209782145171) (lf 139100906021045) (lf 1794255) (lf 1753174)) (node (lf 100617059360903) (lf 120410416455883) (lf 59380809154602) (lf 126458870415456)) (node (lf 96768768688294) (lf 8855446076609906933904) (lf 68727597867123) (lf 96768768688294))) (node (node (lf 918828892453707914) (lf 16711606441) (lf 50583642456138) (lf 3252619)) (node (lf 102814874558603) (lf 4362567728) (lf 1859683) (lf 126456051843126)) (node (lf 1450153) (lf 7315628109) (lf 139104396091627) (lf 1450153)) (node (lf 91882494582086001678942224) (lf 1089988771796639890) (lf 139104933028021) (lf 91882494582086001678942224))) (node (node (lf 927837190347636870) (lf 33539064487963) (lf 53332555817037) (lf 136349106503696)) (node (lf 121508719730837) (lf 56630687948871) (lf 128108608643239) (lf 117660629778496)) (node (lf 102815948431499) (lf 114912858300615) (lf 62129454063665) (lf 102815948431499)) (node (lf 132504104607889) (lf 9003002018649834406036) (lf 68727329366109) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b460e881dd0da1 0x1b4433581cf0cdd 0x1b461cb83768cd7 0x1d123aec32b05ed) (w 0x1a523afc73f0a22 0x10ec34c47618876 0xa4a3b1c7570e86 0x1d8439f4765812a)) (q (w 0x139c28247618e9a 0x1da622282f68ecf 0x1b243b5c3a30cd1 0x1904326862a8edb) (w 0x93a3b7c2ef0242 0x894004477182b2 0x1dd60ae85368ee7 0x7123bbc37305ed))) (q (q (w 0x16ac2a44779830e 0x1df611182908ef7 0x1aba3bfc1cf05c9 0x1aba3c0c7370906) (w 0x61c35c4783853e 0xe8c26847858d6a 0x1e260b881b48f0f 0xb7a3c5c2270011)) (q (w 0x8ec2f3478d8542 0xc5c1d282f68f1f 0x7942c847918646 0x704027854c8f27) (w 0x5f40f285630f2b 0x1e6611982288f2f 0x1e6e0cd819f0c25 0x16da3cec55f0b1d)))) (q (q (q (w 0x98c094479f8ba2 0x1e8e29385fa8f43 0x1e9635d82cf0d9d 0x1e9e06e80df0011) (w 0x1ea625284a105ed 0x1da23d5c2690f41 0x5040df443f887e 0x3b400380ea8ed3)) (q (w 0x3b60a0824e81d7 0x1b3224dc49b05ed 0x1ebe36187ad8852 0x4a23d8c1e70251) (w 0x18ec17747b383c2 0x484311862c8f6b 0x18b602581c48c47 0xa4a3d9c1e70f65))) (q (q (w 0x14414847b78576 0x133c36147b98526 0x1ef60c381be8f77 0x16d23dfc1870a99) (w 0x139c2a547c18ba2 0x1b241d887a88f87 0x17442fd47c58d9e 0x4dc28f850a8f8f)) (q (w 0x1f2e0a0850a8f93 0x1f36150829f0d65 0xa523e7c51109f1 0x1b1a316c1850c5a) (w 0x1f4e36587d189c2 0x4023c8c7910b2d 0x14d23eac4ad05a6 0x1f5e2ca8591065a))))) (q (q (q (q (w 0x1f66195832f0b2d 0x1aac3a384890e61 0x66c0d4854c8fb7 0x9e409282748fbb) (w 0x48c093827684eb 0x1f7e0e682e484f3 0x16443f0c36b0aed 0x1f960b387e38b2e)) (q (w 0xa4a3f3c1590291 0x4a23f4c2330472 0x66c0c747eb8332 0x18623f6c2930532) (w 0x431387ef8cc2 0x10ec2f846278242 0x1b3c2df86cc8fe3 0x186c30c80008fe7))) (q (q (w 0x134e21d84d28c33 0xbda30dc1990321 0x16fc30347f5874e 0x1fe609784fa8fef) (w 0x1fee02880530aa1 0x1ff6026804f0aa1 0x152a3ffc5110be5 0xa6c30a48018abe)) (q (w 0x157c30848038b7a 0x201e10785a8900b 0x185224dc4970935 0x16f430a4809846e) (w 0x702406c47b1017 0x702407c19b0342 0x8f42f1481182ae 0x1852409c6170c22)))) (q (q (q (w 0x83c14248158592 0x20660b8853e902f 0xa6c40dc5530c2d 0x207e0978240903b) (w 0x185a410c1c70b2d 0x1984324482387f6 0x198432346498c76 0x20962df87208c8f)) (q (w 0x1ffa413c2bb0c29 0x73433d48298862 0x6bc0e786d58daa 0x1b5633586d49057) (w 0x1612416c5550c11 0x5640a5482f8aaa 0x1a8e15486a29063 0x14d2419c3f705ed))) (q (q (w 0x20d62c7859502c6 0x9ea41bc44d05ed 0xfc417b48398246 0x17ec11d85e49077) (w 0x20f621885f08bcb 0x14ca41fc23304e1 0x18ea299c5fb02ce 0x18ee17780010fde)) (q (w 0x836103820d0c4d 0x189e307823d0bcd 0x16d23f7c3b105ed 0x88c127484189be) (w 0x211611182989087 0x1842423c2b70529 0x14b42fd484987f2 0x213601b82f69097)))))) (q (q (q (q (q (w 0x12ce25982f50969 0x133225ac3fb0b65 0x110c2fd484f8856 0x59c2fd452d8a5a) (w 0x2fc060800890a3 0x215611185ba90a7 0x117a42bc5bf0be1 0xcec31d48598902)) (q (w 0x139c2d9485b866e 0x217e0d4812890bb 0x178a430c2b305c1 0x15da431c2370b5e) (w 0xa042d4486586da 0x7ec2c842818a82 0x21a62aa853a90cf 0x165a435c51b0b2d))) (q (q (w 0x17cc0e3886d8a1e 0x112441b486f85ca 0x1fbe1d687ee906f 0x165c2c781a510c9) (w 0x16442b782f690cb 0x8f414848718fb2 0x10ec2f94873846e 0x20440e248758a22)) (q (w 0x21de11185b49023 0x144e28983a10b01 0x21e609485670bcd 0x4a243dc5630251) (w 0x120c266487d84d6 0x22060c5884490ff 0x4ec441c51f0a0d 0x221e1c984d0910b)))) (q (q (q (w 0x1032444c47b0999 0x1244266488b85fe 0x223e0cf818c911b 0x1332448c3170839) (w 0x190c17748938902 0x15e409e88828c87 0xa84170413d8252 0x2256057840c9107)) (q (w 0x1e2a44bc51109e9 0x1c0c648998316 0x227615482849137 0x161244fc397099d) (w 0x56428348a1872e 0x141a452c5231147 0xbba453c5230276 0x99c094463d8c7a))) (q (q (w 0x141c01583149153 0x1432456c5051157 0x8a23bac5050eea 0x146c2fd48af8516) (w 0x22ce2e886109163 0x133245ac2f90839 0x190417748b7883e 0x22e626f85b28c83)) (q (w 0x16cc2dd82370bcd 0x13ec0a985189177 0x14a4094415389ea 0x192632482ee8a33) (w 0x165245ec47b099d 0x125c30848bf89b6 0x152402a834a9183 0x128430848c38a96))))) (q (q (q (q (w 0x4a2463c5d7118b 0x7dc09448c983ea 0x2a420e48cb83fa 0x1ea430848cd85f2) (w 0xa2c0cd818c919f 0x234e28d858e91a3 0x189a36ac2dd0da9 0x16c3ea462787f6)) (q (w 0x235621588948fab 0x230fc61f0001 0x187400046218c42 0x187631481208003) (w 0xbba090c62b0241 0x198432242ef8c7e 0x18ae330862e8c53 0x230ec6630c39))) (q (q (w 0x197c31e40018cbe 0xbbe32c82ee8c5f 0x190230fc64d0c3d 0x18e4310463d8c9a) (w 0x18e61f988628c43 0x108e21684230c79 0xf72216c1450451 0x18fe04f80090626)) (q (w 0x69409185350b2d 0x2272320c8350aee 0x92c3cc464581aa 0x196600e814a8c9b) (w 0x117a32fc29f05c1 0x27c2da46618672 0xdb42ca466387ba 0x2276028818e90c7)))) (q (q (q (w 0xa4c46bc05101d1 0x1c04e87ec91b3 0x18de30f863691b7 0x7d446ec1fb0251) (w 0x23862b5883491bf 0x16ea25ac3f10969 0x15da471c5b507e6 0x23962c78597034a)) (q (w 0x239e30a81a90ae9 0xac431148c5918a 0xaa424486088563 0x23ae2e988b091d3) (w 0xb9245cc3c11171 0xf042db48ed838e 0x210c09d827a91df 0x2106102884091e3))) (q (q (w 0xb8a479c51b10c9 0xaec30b48f5838e 0x112622488ea91ef 0x169a43ec26510f9) (w 0xb1430a48f9840a 0x15440cf857891f7 0x23fe011800891fb 0x168a480c2fb10b5)) (q (w 0x18f432a49038b7a 0x155c3b7455b8ab6 0x15542c045598ab2 0x239e47386108cab) (w 0x177430849058bba 0x242628d88ac920f 0xf32485c23d0c2d 0xe5c26443cd8c92))))))) (q (q (q (q (q (q (w 0x12ac25682f6921b 0x24460d08616921f 0x212232bc6230cad 0x1474282484987ee) (w 0xc2428249138612 0xc9c191858e922b 0x16541968590922f 0x246e0ff85969233)) (q (w 0xdf248ec4e71175 0x247e180840d0022 0x16ca490c4e70a91 0xdda491c5d707a2) (w 0x18821adc35b06ae 0xdec1bb80410022 0x103404583ce8023 0xd941a643cf8812))) (q (q (w 0x249e1cb84d0924b 0x24a62b083430a91 0xdec1bb80410679 0x143419385068083) (w 0x24ae15d8294867b 0x24b630a85af0525 0x2012497c38d0b1d 0x230a3bdc55f0ef6)) (q (w 0x24c6273892106c6 0x1e72499c5ad0c25 0x16d249ac32b065e 0xa5249bc5d9043a) (w 0x24ee0c5893981be 0x24f605d80b70011 0x24fe1a5800707b9 0x236a4a0c2ff0811)))) (q (q (q (w 0x6042bc48db813e 0xa524a1c5510a92 0x23924a2c2b70302 0x4a2472c2f10a3a) (w 0x200c17049478586 0x126417b48038be2 0xe342674499893a 0x10432387b4893b)) (q (w 0x141401581468083 0x149c17b46478a0e 0x110c21e82f69293 0x252e29085048887) (w 0x22b248ac5211229 0xbda4a6c505064a 0x1d724a7c44f0896 0x17923aec3f706d2))) (q (q (w 0x163a4a8c2f30a4e 0x9bc09449538ac2 0x255e2b282f692ab 0x25662b382c30c2d) (w 0x177c4adc2bf0c29 0xa5404d822a92bb 0x17924b0c29112bf 0x93a2f2c2f3065a)) (q (w 0x229409449638442 0x159c169861692cb 0x25a626f88a492cf 0x16424b5c25f0251) (w 0x157c4b6c52902be 0x25c62ef812892df 0x25024b9c7ef0f39 0x1fbc4a94941878e))))) (q (q (q (q (w 0x88c0c0829092a7 0x25de452864692eb 0xa4a4bcc1a90c29 0xe5c32a497b8446) (w 0x175410e85b692fb 0x184c16284b092ff 0x184a4c0c5d11166 0x15ac45949838ada)) (q (w 0x198c2d9498585ee 0x261e1a082f68cc7 0x18ca4c4c1510edd 0x173a30ec1df0c3a) (w 0x8be2d185a9045e 0x1652319c5670c25 0xbda4c5c56303ee 0x241c17b4905920a))) (q (q (w 0x5c18249078936 0x204a00bc40b0812 0x4a2182c2f70aca 0x12c2409c2cd0592) (w 0x764311498d85e6 0xaec14841d583aa 0x26461ea82f6931f 0x172e31e865d0b95)) (q (w 0x172a419c3631065 0x16ca2e5c23107d6 0x26561e889938ba6 0x172e30485cb0c05) (w 0xbda3fac3a50fe9 0x21262af89351092 0x219a49ac15f0b2d 0x24ec3c548678a3e)))) (q (q (q (w 0x266610f85b6932f 0x134241dc3631075 0xcbc3ba499b8852 0xbd42ba499d8a0a) (w 0x17cc2bf82e4933f 0xf1c205457f89a2 0x268e1e384089343 0xa4a4d2c5110b0d)) (q (w 0x1ea418249a78f16 0x26a630585fa860b 0x17ea4d5c5df0c29 0x176430a49ad8eba) (w 0x26c62b6887c935f 0x184a4d9c0270185 0x5ac29e49b5834a 0x17242e38558936f))) (q (q (w 0x26e62d6854e8ab3 0xb8a4ddc4e70ee9 0xe64268429f853e 0x26fe0c38298937b) (w 0x15424e0c43b1125 0x10ec37249c389ce 0x271e21d84cc938b 0x272625384a305ed)) (q (w 0x272e0e481cb0241 0x273614a82350531 0x16ca4e7c0e30529 0x70a4e8c3f907de) (w 0x139c4e849d380e2 0x275e0f281c093ab 0x7121f7c3ef07b9 0x7124ecc811029a)))))) (q (q (q (q (q (w 0x185230dc1c30c36 0x4dc28349db85a2 0x277e10e829093bb 0x15442a583650695) (w 0x1154179845693c3 0x115e113829288ab 0x278e0d081a50c2d 0x23f24f2c15d0299)) (q (w 0x16d247ec92109ce 0x21a24f3c21d0baa 0x4dc0df48b99172 0xa5404d829093d3) (w 0x27b60d0859493d7 0x1a7a4f7c3fb0a65 0x16ec36549f18552 0x27d62a9853c93e7))) (q (q (w 0x27de09181e50fad 0xb6a4fcc3610775 0x8a24fdc1a1046a 0x27f62dd85b3046e) (w 0x51a4ffc19f0b21 0x2806282850d02ba 0x223c2a44a038612 0xcbc285488f8aa2)) (q (w 0x184c1b684b0940b 0x83c2d34a078c2a 0x282e10782409413 0x214411c82e904e1) (w 0x8c012850c941b 0x28462e885b2941f 0x185a436c38d10d9 0x138429e4a138ae2)))) (q (q (q (w 0x174443b4a1582e2 0x2866293858e942f 0xd8c11a88af0a9d 0x22be2b286110c26) (w 0x154414584670c29 0x110c331879908e6 0x16d42d9809f115e 0x184a457c9d10ba2)) (q (w 0x8cc09485670586 0x27c45788510f32 0x22be2e885b50b66 0xd962a583650aa1) (w 0x19a250dc4110cc5 0x46a50ec6bd00ce 0x73c35d4a1f888e 0x288e17f837a9443))) (q (q (w 0x6da2c3c39b0b0d 0x224c3804a25825e 0x1aae15986aa944f 0x4a42b481810a9d) (w 0xbc41a1845304de 0x11cc4a1454f8466 0x22bc1eb84b70a9e 0x16cc04f879913a2)) (q (w 0x27442d98a1b0b6a 0xbdc0af87d88a9f 0x15444f381810252 0x198c49484730f32) (w 0x27c4e8854f0822 0x152a2a7c5b50b66 0x216436049438ac6 0xd2c25d86c30d9e))))) (q (q (q (q (w 0xf04457829500a6 0x152c0d48551066a 0x6041b282f707a6 0x1e6442882330252) (w 0x16cc2a785b5013e 0x16cc239866290b3 0x1304029834a9437 0xbcc50d83d7052a)) (q (w 0x15442a581a910b2 0x4a43cc818106ca 0x27c2a788510466 0xde21ebc5b50b66) (w 0x218434f454f872e 0x1b4250dc6bb10b3 0x18c2514c551066a 0x23da0bbc1770c3e))) (q (q (w 0x22318c55308f6 0x6fc011804b13d6 0x12c47f4a2b8382 0xa5247fc1c1037e) (w 0x28b60bc8a2b9456 0xfec2f14a2f8252 0x4a2518c6170c26 0x2e41274a3382f2)) (q (w 0x238c3c74a35827e 0x66c1494a378b6a 0x9241394a398532 0xc5251dc1590466) (w 0x139c2864a3d867a 0x1c1417f86fe947f 0x290e27385069483 0x16da522c2390521)))) (q (q (q (w 0x5640df4a47813a 0xbe42864a4982be 0x293616189609497 0x282527c3f107b9) (w 0x208c2f140c98192 0x25e64bc86109047 0x29460e2817d0c35 0x152a529c56d13ed)) (q (w 0x295e0be8a558ace 0x1782522c2331489 0xe8c38d45e19046 0x120c35948238732) (w 0x10ec34146b38902 0x10ec34846838d62 0x1fbc2cb4a598e76 0x2976119824e94b7))) (q (q (w 0x1a8252fc3bf0eed 0x1642530c6f10906 0x19442724a638abe 0xce41bb4a658c46) (w 0x29a619c837894cf 0xa4a535c13f049d 0x5fc14a4a6d8456 0x29b63f48a6c82ff)) (q (w 0x1acc35484910e79 0x2096412871c8d53 0x15d2537c5d10c25 0x184c0c38a7186da) (w 0x61c4f04a738c2a 0x29de0c3855094eb 0x1f6a477c5bd11dd 0x61c52447db8d52)))))))) (q (q (q (q (q (q (q (w 0x291e523845694f3 0x185253dc5550d8d 0x293a538c61314e2 0x12e41ee4a7d88de) (w 0x50c0e14a7f896e 0x274a541ca0f1503 0x240948a85826a 0x22543c179030a)) (q (w 0x7040388a8980da 0x16241dc4a87950e 0x70a545c36b065a 0x4a2546c021004e) (w 0x7940944a8f833e 0x12c2549c1eb1523 0x243c1b487a90936 0x185c3cd8a9587f6))) (q (q (w 0x28b254bc19b033e 0x250a54cc1a9034a 0xbc41df4a9b82fa 0x120426743bd877a) (w 0xf8254ec6c3077f 0x130c367841d0ba2 0xf86179845b153a 0x12f435f82ff11a9)) (q (w 0x1401083e10d82 0x70c362804d00f2 0x5643e486850d6e 0x1af41378a4904be) (w 0x73435a81c70d86 0x1ae21f0c5f90cd2 0x1b3c5178a9f9106 0xf84094856d0352)))) (q (q (q (w 0x16441b583bb0646 0x71c1de838d0bee 0x8ec33481cd0d6a 0xce4067846487c3) (w 0x1b041e0892d1543 0x10a435f84bd083a 0x64403c80210be2 0x29240ac81c3009a)) (q (w 0x15b430686c70252 0x246453186b50c16 0x1af433481c7039a 0xbcc2f185e70b7a) (w 0x17c2496c5e90476 0x2a9635f8aa38852 0x1b3a553c2f50775 0x12f454ec6c1153a))) (q (q (w 0x1b0c2de8aa51553 0x2a5c0df4aa5871a 0x9cc29a81290282 0xeec2b5859102ce) (w 0xcb44964aab877a 0x73435a8aab0656 0xb741de82e5038e 0x17a411d86690d86)) (q (w 0x2aac35a492d954a 0x19a416e81c7039a 0xda430b829b05ce 0x24b419183bb0ad6) (w 0x8ec1de85e9154a 0x1b341f082e485cf 0x6940df42e785ce 0x1340c843e1833e))))) (q (q (q (q (w 0x48c524892d8386 0x160a552c15f02b2 0x13aa555c1cf0a22 0xb144e74aad8b5a) (w 0xbcc3f788e4939f 0x157c4858804955f 0x184c54a86169217 0x2ac628d8590952b)) (q (w 0xec4559c49d0d85 0xec62b6861708f6 0x15b41d881a11231 0x1ae40e6829e8763) (w 0xb4c34f86690586 0xec454a82cd0d76 0x13fc0df4ab58ada 0x16440cd8943156f))) (q (q (w 0x17744fb8a950342 0xec43d486110fde 0x2ae62b68ab50d6a 0x1b0453480610381) (w 0xe3455c86c7096e 0x2ad435a86bd0336 0x15b41d88a950342 0x2a5416682d3023a)) (q (w 0x1afa55ac56d0762 0x1b342608ab99336 0x1b0c1d2838d120e 0x120c2674abb8752) (w 0x1b0c55d86c1157b 0x1a7c1c68ab50752 0x15b41d88a9505a6 0x10a425e86be956b)))) (q (q (q (w 0x1b0448386cd09a2 0xedc1d786c3157a 0x2a54169869f156a 0xec62b6838d0762) (w 0x241e2ef82bf0c25 0x14ec0cb83551311 0xb9417084cf09ee 0x1aec34284cd0872)) (q (w 0x279c3e9826504ce 0x17ec28786c7045a 0xfdc45886c509d2 0x11ec22d84b107ca) (w 0x1b0a1f2c0f1098a 0x1b0434f83e50f52 0x165c293849b121e 0x154c4ae836d0bbe))) (q (q (w 0x26b21f2c9070abe 0x22dc2fd45898b12 0x262623d85df116f 0x45c02881f1031d) (w 0x99413387e9148a 0x162c4c486c30952 0x241c2af858907ca 0x16621f2c5df12ba)) (q (w 0x1134425860b02be 0x15ec2fe87a90f8a 0x12742cc444d8a52 0x14a4428860b02be) (w 0x113622686c308f6 0x1d742c4c5291269 0xb8435d444d889a 0x9ac425c29b0f8b)))))) (q (q (q (q (q (w 0x16924d6c6151313 0x17e44d64ab58fa6 0xed417349ad889a 0x165c2b587f505ee) (w 0x57c35d8a5b0b22 0x26b442885dd04d6 0xf94173c1290a52 0x1b141078ab487cb)) (q (w 0x56412f85070d6e 0x16f4294896f09da 0xf9435c85d10d96 0x177442849ad90a2) (w 0x2aee2ef85fa956b 0x243c55fc65f0d3d 0x8e413286bb0c2a 0x4a455d85270bbe))) (q (q (w 0xf961f286b9135a 0x185414d82c90f89 0x2aee26686c2935b 0x11ec20f856b106e) (w 0x2b062ef82390c26 0xf94560844d0251 0x11360b8853c87cb 0x26b2560c4d10d85)) (q (w 0xb9e1f282e70bbe 0xa4c0288a4701d1 0xce436043e58522 0x1f4e3e986c49587) (w 0xbda562c33908c5 0x110c1f74ac7876a 0xcbc19287669593 0x8a4003888e865f)))) (q (q (q (w 0x4a4565c13b026e 0x16cc2dd85d51132 0x12fc1f74acd89ce 0xf0420443ef813e) (w 0x139c1b2841f159a 0xd0449085690d7e 0x16d2567c9d505ee 0x141a1f7c5b307de)) (q (w 0x139c1f785f5159e 0xc1c188830f05f2 0x139c2ea896487df 0xbd425f8662959f) (w 0x229c0944ad189ce 0x2b4447e88af0432 0x22c404f8009068e 0x139c1f78acf0b6a))) (q (q (w 0x26421f7c311061e 0x60c49080090682 0xc1c18883ef033e 0xbdc1ea800887df) (w 0xfbc2a88365068e 0xfbe183831109ce 0x4a44c8c5230a0d 0xd044908569159a)) (q (w 0x174c2ea82f706ca 0xc4427383ef0b66 0x122430143ef860e 0x27436081010d3e) (w 0x12fc1ee4acd87b6 0x179c11e8acc959f 0xf6c04986630b7a 0x159436788bb159e))))) (q (q (q (q (w 0x24842a9836d06e2 0x2b3627382f50682 0x12ec36184290811 0x1a7c14d8100959f) (w 0x1afc1e08ace95a3 0x147c5658506959f 0x23f40cf88990252 0x2b2e27389210aa2)) (q (w 0x67408086450d3d 0x1ae4102818d11a2 0x4a428f85928c8b 0x15143228a9b1526) (w 0x141c0ab85968b27 0x164c4a181290a3e 0x40434f4593868e 0x15e447481ab0352))) (q (q (w 0x191a322c6cf0aa6 0x2346091817d0a6e 0x23a628381630385 0x2344094818d026e) (w 0x1ae42c986450f86 0x243c582250136 0x2b2c1c2837f068e 0xff42eb86c10d9e)) (q (w 0x2b3c2d984bf0bb6 0x2b3417b84b511c6 0xc4418383ef0d9a 0xc3e17c84e7061e) (w 0x141a1bfc4bd0d81 0x63409b838582ce 0xfbe02a84e70252 0xd2c30b82f51175)))) (q (q (q (w 0xc9c18a84bd1262 0x48c0cd817d0c8e 0x27c10f822507de 0x151418784e7000a) (w 0x68409443ef80aa 0x164e28f86170b2a 0x164c468c1670a6d 0x18fc45d86630bb2)) (q (w 0x24c41a582f506c2 0xc3418988ad0a8a 0xc3c02a83ef0012 0x4044f8459389ce) (w 0xa2406782830c7f 0x59c094819d0336 0x176c1fe85d70d9e 0xbdc25a83d30b66))) (q (q (w 0xc3445685930686 0x1ae41f780090626 0x1540b5830f09ce 0x59c45643ef840a) (w 0x604189830d0252 0x139c1f7821d0f16 0xf721f7c055061e 0x222c9c315000a)) (q (w 0x164a4f8c31307b2 0x22566c2f70686 0xbc418688c307b6 0x16ec47189f1159a) (w 0x139c2a2805507de 0xd2400443ef861e 0x8a249fc93f07b6 0x2b3e0038053052a))))))) (q (q (q (q (q (q (w 0xd2c25b8a290d85 0x1b24094813b159e 0x8dc2af85670c1a 0x24fc2d985bb1176) (w 0xbcc184830d067a 0x152c18786bd05f2 0x28a627383ef06ca 0x2b3e00284bd0629)) (q (w 0x22b409189430a6d 0x2b3c0048313027a 0xf4c2d985db0bae 0xbdc2a5830f0692) (w 0x139c1f783651452 0x18142448ad0959f 0x1b3c2de83fd0c06 0xc541e889230b66))) (q (q (w 0xd2c001804900a6 0xbdc25a8acf0d82 0x152c1b285531452 0xfbe18784e707de) (w 0x248c2d985db1595 0x139c17a88e307a2 0x191c10c8a369453 0xe12565c1250a6e)) (q (w 0x4a42da82290276 0x15842b28acb0bce 0x62c18a8a2905ee 0xc3c00180070312) (w 0xfbc2a88921033e 0x255c45d438589ce 0x139c18989f11452 0x22ea514c3ef1242)))) (q (q (q (w 0x139c17b85930aca 0x8740e1818c9597 0x67c47e813d0b16 0xbd450785511242) (w 0x2342567c4e711c6 0x14045658acf0abe 0xe1451488ad062a 0xfbc490830f09ce)) (q (w 0x176c2eb813c870b 0x234617a83d30b66 0x224334839b0b01 0xdac364853702c6) (w 0x234417b892906e2 0xc542878a0f003e 0x154c18786bd115a 0xfbc2a88921033e))) (q (q (w 0xe1425e838509ce 0x28740e38088870b 0x11c35a81b90366 0x15440b587fd0312) (w 0xc3c194832307de 0x139c1c2833d0256 0x26c30584788653 0xf6c2d985bb1176)) (q (w 0x24a641e868491a3 0x1764514c1590251 0x139c2a88921033e 0x2446886630f1e) (w 0xc24186833d0652 0xfbc490838505e6 0x67c4b2432989ce 0xc3449f89210aa2))))) (q (q (q (q (w 0x174c18784e705e2 0x2a3a1c2c3290baa 0x22b41b289210a46 0x27c41c282f7159a) (w 0x17542e9830f09ce 0x22640c643858652 0x148c283802b026e 0xfbe19484e70252)) (q (w 0x141c323802b0ee5 0x48c0be85f711a3 0x174c17b836507de 0x139c2dd83290baa) (w 0x181423d863e87df 0x154c0d581a90c06 0x48c468817d0a96 0x24435c896509ce))) (q (q (w 0xc34004878b0136 0xe142dd83ef0a42 0xca427385bd0baa 0x8641eb43858d9e) (w 0x18fe27383ef8b6a 0x2b3423982f50695 0x139c2d98a51111e 0x234411183d691a3)) (q (w 0x22b4291863f0252 0x241868a0f0056 0x16cc2da89f1013e 0xca418784e7070a) (w 0x159c3cd87c2861b 0x16d410c88a70252 0xe1627385d1115e 0x17ec20b85210629)))) (q (q (q (w 0x1c00185b31592 0x60c2a8834906ca 0x139c1948385061a 0x92419e463f861e) (w 0x18fc2e988d185ee 0x229c094818306ca 0xca41c2830d0432 0x2a64094463f89ce)) (q (w 0xbdc29088a512ee 0x8a444c854b06ca 0xc27385d30baa 0xca41c2830d000e) (w 0x139c31f83d70c7e 0xc2449f463f8652 0xc3c2a8836505ee 0xca41c2830d0006))) (q (q (w 0x139c31f88e30b76 0xc3c0c18964861f 0xc3431f85b50baa 0xc362738329070a) (w 0xc3e2b0851d05ed 0xc3c29b82f111f9 0x238c2ea83298bb2 0x280409482190b6a)) (q (w 0x1540c481831242 0x139c286815d0006 0x220c1c30d0ece 0x16d40c6809f0286) (w 0xe162ea89e70b66 0x87400481430319 0x18fe2d985b5013e 0xe1431f85db0651)))))) (q (q (q (q (q (w 0x5740cf85450252 0xc343b384e70a1a 0x8ec31f43298306 0xc34273850d024e) (w 0x17dc2f343858306 0xc343b3838507e6 0x10b6216800887e7 0xfcc2da463f813e)) (q (w 0x17f40c081830c7e 0x14340ae83850252 0xfce186876709ce 0x10b400282251401) (w 0x11ec30b442d8a1a 0xca4490833508be 0xfcc36783c10336 0x10b42dd83db0d82))) (q (q (w 0x4a40c0818302fa 0x139c286815d070a 0x165231fc30d0ece 0x7440d948a78762) (w 0x2450780890cd2 0x14dc31f832d0662 0x1b3c2e888a70d92 0x10b42da85bb07e6)) (q (w 0x6740be81810d6a 0xca41c281290332 0x574095816b0306 0xc343b384e70a1a) (w 0xca611985b48307 0x5742b381290bb2 0x152c18687670a1a 0x8a21c2c4e70306)))) (q (q (q (w 0xfce09381411532 0x19a450e81d1036d 0x10b43fe83470112 0x1544186850d0256) (w 0x18fe35a84e70306 0x22433481d10b05 0x18fc1118a01141e 0x179c2da83f30d6a)) (q (w 0x14dc179832d0662 0x1d9c286815d0a1e 0x49c3648553061a 0xd942bc81ab034a) (w 0x139c0c1854b070a 0xbdc2e983d68c7f 0xd9418687670a42 0x191249fc4e70306))) (q (q (w 0x88c35c842d00a6 0xf4c1fa86c1127e 0x12d447185b307e6 0x18fc29082f70ba6) (w 0x14343b38579024e 0x15441b2854b061a 0xe161c284e70306 0xc3c094823311c5)) (q (w 0x14340ae83851286 0x60c2a5830d0ece 0x87c471438589ce 0x5744a1830f0252) (w 0x152c18687670a1a 0xfce1c284e70306 0x10b617985d31375 0x10b445d852105ed))))) (q (q (q (q (w 0x87c2d981290ace 0x1d9c286815d013e 0x60c1b2854b061a 0xe161f9838509ce) (w 0x21e409385d90af1 0x16d447182f70a42 0x152c1b283f3070a 0x1d9c286815d0306)) (q (w 0x13ea0c1c4e7061a 0x354231430d89c2 0xfce1968536870b 0x10b621484310d25) (w 0x10b434d842b0e89 0x1c9421d868e885b 0x18fe21d868489f7 0x1cb2322c3c10b75))) (q (q (w 0x1d52216c42d09f6 0x2fc00444fb8672 0x1a4e02681be8d1f 0xb1e16582c70251) (w 0x70a34dc1890f29 0x60c36546938d26 0x58c0ae81c28f2b 0x24fe29487e290f3)) (q (w 0x4a210dc21b0525 0x25de2748965826e 0x4a24f8c18710e5 0x114a0fcc1f303f2) (w 0x2302528c2f105ea 0x30453548c18bae 0x24fe091893e94d7 0x1ee03d800300f9)))) (q (q (q (w 0x15d203ec227148d 0x179c2da4a47833e 0x139c4554ac991c6 0x138427b48ab8ece) (w 0xac28089e49597 0x1c841cc8680959b 0x199c1cc86a4959f 0x1a4c0cf819095a3)) (q (w 0xbc42bb4ad3837e 0x2b5e1b0834a95ab 0x2b660a081330fad 0x23fa56acad50a69) (w 0xcf429b4adb80a2 0x4543344add8a0e 0xe5c1cd8adf8d86 0x2b8e0be86c695c3))) (q (q (w 0x632572c4bf0d81 0x2b9e2a5854900aa 0x1c52574c3fd014d 0x15e2575c6770736) (w 0x1432576c54b06ca 0xce42a04a3d947a 0x2bc60c38a2a95df 0x3a2453c56d114d)) (q (w 0x5f40df4af3812a 0x2bde198803a95eb 0xea61d583a90231 0x2221d5c37100bd) (w 0x22741494af980e6 0x2bf62a1859095f7 0x185a51bc223146d 0x17844c14aff8ada))))))))) (q (q (q (q (q (q (q (q (w 0x67c1484b018ada 0x2c1610b81289607 0x19f633e839b0e39 0x27ac14a805301d1) (w 0x2c2628885ee960f 0x702585c09d0b75 0x4243344b0d83e2 0x2c460ea8642961f)) (q (w 0x2682589c0e30d3d 0x29ac3474b158862 0x28c44cf85e28d1f 0xc4c285499f94e2) (w 0x8ec4cf4b1789d2 0x11c62388b069633 0x203a3e9c7d30b49 0x2c6e14882990096))) (q (q (w 0x1de258ec1a10d25 0x6942a54b1f8ffa 0x7443344b2195da 0x2b5656a87e283a3) (w 0x1b0c591c4b70d81 0x181a592c4910912 0x23fa477c46111de 0xbfc35e4b2781ca)) (q (w 0x1b3c248849c9653 0x1b0c15c869f0576 0x2cb621484cc9657 0x154c3044b2f8d7e) (w 0x124414d8b2b0b2a 0xae434f82bb0d9e 0xadc15a812903f6 0x16f43034b2b8d86)))) (q (q (q (w 0x2cc6266841f10a2 0x2cc436684c1165d 0x4a414d889f0d7a 0x1b0c24882b7056a) (w 0xae434f82bb0d9e 0x1b1a595cb2b0d92 0x2cc63658b2f8306 0x90a599c0af0489)) (q (w 0x9544b54b35841e 0x2ce615f8292966f 0x27aa46dc8db0b6d 0x13043894b3b82f2) (w 0x4bc36c4b3d897a 0x2a542ca4b3f8e2e 0x2d0e27087329683 0x260a5a2c2bb0c25))) (q (q (w 0xec42cc4b478bee 0x7d416686130bee 0x1a221d8c9b110fa 0x1a7a4d8c6f1138e) (w 0x55c0e24b4981aa 0x13dc2de88409697 0x19da420c5ef0482 0x29525a6c7150b0e)) (q (w 0x6840df4a558302 0x2d460e782e2969f 0x28225a9c3710af1 0x19ac3844a09878e) (w 0x4bc3a4466b9056 0x1b860db87890dc2 0x8a2101c15f0405 0x99c4aa4749800e))))) (q (q (q (q (w 0x20ae11185b68f13 0xf8241cc1271071 0x4d40e14b558282 0x2d66245863c96af) (w 0x4a2158c2ad0561 0x190a5adc1e303d2 0x15425aec48d0916 0x10dc44343498692)) (q (w 0x2d662468b58910f 0x17262df85c914c9 0x4c210dc0dd0435 0x21e456e4131802a) (w 0x61458d4a658a0e 0x2d7e06e80089637 0xbda5b0c08d0799 0xafc0944b6387a6))) (q (q (w 0x6240e04b658586 0x2da65078a3c96cf 0x16524c8c1371321 0x67c3f14b6b861e) (w 0x155429e4b6d9562 0x15841a0854c8a7b 0x16ec47183dc96df 0x2dce1cc84ce96e3)) (q (w 0x532353c6a70922 0x4ac1234b7582ae 0x2de622487ee96ef 0x19ca5bdc92d13d1) (w 0xe8c1df4b7d821e 0x2e0624884ce96ff 0x243a5c1c51f14c5 0x2e162b686171232)))) (q (q (q (w 0x2e1e0e183890a19 0x2792588c39d1621 0x8d44044b898046 0x2e2e2e886149013) (w 0x2e360b38a631549 0x133a5a0c9191681 0xdb417b4b8f8746 0x181a5c8c5950fb2)) (q (w 0x5c41414b938902 0x2e5605482448507 0x8a25cbc4e7115d 0x13f41c54b99813e) (w 0x16525cdc18d009a 0xfdc5c84b9d8abe 0x2e7e2738a3c9723 0x15325d0c17d0a99))) (q (q (w 0x25225d1c199034a 0x25262ca85970ade 0x2524563c3af158d 0x2e9e0fb811e974b) (w 0x184a5d4c3830385 0x7ac5c64bab8472 0x2eae11d8baa971b 0x15725d6c4e10b51)) (q (w 0xed42cb455d8cae 0x59c2c846578a3a 0x2ec629582f6975f 0x1c3a5d9c3391031) (w 0x18dc10a4a27944e 0x18de24086ce842b 0x120439d4bb58d82 0x224c3674bb78eb6)))))) (q (q (q (q (q (w 0x2eee1e385a69773 0x24e25dec8930d81 0x16dc3654939830a 0x10a41cc871e977f) (w 0x224a5e0c4cd099e 0x223434f4bc38852 0x67c14a4bc58852 0x1b3a5e4c1a9178f)) (q (w 0x70a5e2c6cd178a 0x70c35a4bcb80ee 0x71c030812b0362 0x2f3e2948596979b) (w 0xe2a540c0771501 0x75c1724bd185f2 0x2f5615882e097a7 0xe7c5e98bd78c86))) (q (q (w 0x224c26784270842 0x2f545ae439f8902 0x1344267842717b3 0x2f4c25f86bd0732) (w 0x40c334839f0d82 0xf1c230439f8d9e 0x15325edc6cb17a7 0xacc3524bdd8ad2)) (q (w 0x1fe617f87f897bf 0xe7c5f0c8590d9d 0x16bc2d883d6873f 0x2f96248869e97c7) (w 0x2f9e0d481a11561 0x10325f4c7db099d 0x2e925f5c2fb084e 0x6045ee4ba583ee)))) (q (q (q (w 0xe7e1cf86ba97bb 0x1b0a5f6c0770389 0x10a433f439f873e 0x266a5e0cbc1099a) (w 0x266a568c6b115a2 0x2b44248875b159e 0x9b45e24ad19782 0xe5c33d4bc1820a)) (q (w 0xe7a33dc8230ce2 0x142a1cfc6c31782 0x2cb436648238a46 0x3f407c8292965b) (w 0x12041cc87129783 0x7025e2c4cd09a2 0x1a125f7c17903c6 0x6044a14bf1815e))) (q (q (w 0x2fd620185a697e7 0x2fde0f481330385 0x2fe6099815f0385 0x3e44ae8b8b0455) (w 0x2225fdc2c501ba 0x4a40d28bfd893a 0x114428847b0196 0x17445c58a6f00de)) (q (w 0x2fec115811d01d2 0x99c25f828d0136 0x159402e406f873e 0x1c051818f0202) (w 0x2e2c30b822b033e 0x90c5fa86ca80bb 0x1e6c2de85d10d6e 0x1bc10282950252))))) (q (q (q (q (w 0x99c13781290586 0x1ba051c41f073e 0x1744331406f819a 0x99c444805c851b) (w 0x2fd608182c5052a 0x2fd4360887f0d3d 0x28c1cf84bf00de 0x67c4aa406f8d86)) (q (w 0x2f04148895d0c2e 0x214409440a3858a 0x2f6a5fdc5d117eb 0x9bc094879b0ba2) (w 0x99c1498291019e 0x2d443644bdb8d82 0x2ffe14d82c305ce 0x1b0434f848317b6))) (q (q (w 0x1b0c35d86b5097e 0x1be1cf806f0146 0x1ee2051c56d0b29 0x9840374947928e) (w 0x19a2037c4c10d7e 0x300635d8bdb8fbe 0x21fa601c6b50206 0x21fe366869f0852)) (q (w 0x1bc25f86c11806 0x11ec40585a680df 0x97412981289017 0x2c0e1618b029807) (w 0x184a602caa30d99 0x17c2603c2bf0476 0x302e3098c098b7a 0x130435f806f0d85)))) (q (q (q (w 0x257402e829280df 0x273c24f82c501c6 0x11ac14a405d823a 0x3036161819f12f2) (w 0x257e093819f12bd 0x303e53782c30f11 0x6640ce803517f9 0x185c14a847b0936)) (q (w 0x2bec14840358586 0x185c235829295f7 0x14a40fe85909823 0x174460687889827) (w 0x1e24161895e981b 0x249c364495f981a 0x1fc01a8788981b 0x8ac002800701ca))) (q (q (w 0xd64af8907181e 0x1b24450c1cf1141 0x241e2a98b0305ce 0xd44838bff1821) (w 0x17436186bb0d7a 0xe7c200806f0986 0xb0c5e340358d6a 0x241e33d84ce80bb)) (q (w 0x257e200806f0985 0x126a5e3c2c315fd 0x15140c7444f889e 0x18e402e847900aa) (w 0x38c30a82930c2e 0x273e4e7849f058a 0x13325ffc77f0d91 0x165a406c5f1101a))))))) (q (q (q (q (q (q (w 0x302430a4c0f8a56 0x3056214846b1823 0x222430a863908f1 0x305414a818f00aa) (w 0xb8231ccafb0852 0x1b3431c8c158536 0x1ad45ff856d0abe 0x10a460a8c0a8c73)) (q (w 0x1b0c35d86390d9a 0xd61cf803512be 0x18e602a85451249 0xd2492cc130251) (w 0x1745184c0b84c2 0x17614981290446 0x2032609c4291115 0x30663ab8c178852))) (q (q (w 0x30643bf8aa30e19 0x1d0c555873e9547 0x2b7455187030e8a 0x2c0c3be824909da) (w 0x25642de8553033e 0x11ac30a8617178e 0x94c5b2805d0252 0xd4605895f04ba)) (q (w 0x1b2201ac39f0d6a 0x154202ec6bd113e 0x27ac583822b0b5a 0x120439b422b8522) (w 0x120433a495f8eb2 0x300435a4aa38d02 0x302e3ef86769803 0x1abe35782b30eb1)))) (q (q (q (w 0x22460cc04b01d1 0x2f865f086ba9837 0x307e6008c1d8206 0x1af4610cb730cd1) (w 0x30965b9866e9847 0x159c0c0822b0c25 0x16541d784b08457 0x260c2b681f70bba)) (q (w 0x1dfc35d43af978e 0x1e241d78c278d92 0x2d4435d43af897a 0x2552615c6c91853) (w 0x1afc13383af0586 0xaac31143af8206 0x10dc1c782e10c86 0x133c0e481cb0866))) (q (q (w 0x1a7c24182e5101a 0x1ad425e86cd0d82 0x1af4361884b0d76 0x300408183af0d7e) (w 0xd403786b5183e 0x1be5ed86b4806b 0x2ef2155c5d10d95 0x12fc36686cf0852)) (q (w 0x30061028284875f 0x2bfa60fc8830d9d 0x7dc4534aff85a6 0x58c1004c2d85ce) (w 0x2afe0818abe8403 0x27e2617c1570b21 0x157c2a68b9d1232 0x30ce13086b69863))))) (q (q (q (q (w 0xd435c8abf00dd 0xd5423140358d76 0x3a2037c47f099e 0x1aba55fc003000a) (w 0x5fa61ac2e10efe 0x265c149417f8582 0x30de11b8128932f 0x30e6001800501dd)) (q (w 0x8062ca82010b1d 0x30ee16984ad1425 0xd2c20e8003062d 0x16545e48b04987b) (w 0x159c1698a6e987f 0x159c1a5854c9883 0x12f42608c3b0302 0x228e0b388a29887))) (q (q (w 0x36a622cae50d79 0x234000c0010c4a 0x18964ba8c0281b7 0x4a2623c12f0d89) (w 0x1c6a624c2c1057a 0x1bca625c7190aaa 0x5c45774c4d85fe 0x31461e385a8989f)) (q (w 0x56c32c4c53841e 0x1d54240873482b7 0x152c0cd8ae68cb3 0x16d404f87988eab) (w 0x2e642da4c558b66 0x243c2584b998b66 0x184c30b891907f6 0x316606c861e98af)))) (q (q (q (w 0x152a499c9330521 0x35c62c4c5b8352 0x31761e0847898b3 0x26ea44cc89906c9) (w 0x4ac5254c5f85e2 0xf0e1e1863a9497 0x1faa630c4690c2d 0x1b8435c4c6382c6)) (q (w 0x2b1436346e1943a 0x1af451186c498cb 0x31a60978aca98cf 0x1af4635c3990cd1) (w 0x282c35c4c6d89a2 0x2c061668b0098df 0x4a2638cacb0d8d 0x31ac1bc4c73856e))) (q (q (w 0x1af450e86c70672 0x12f41cc8ab898d7 0x1b0455cc6690d9a 0x31ac1368c758d7a) (w 0x31ae35a8035021e 0x1a9e33986a70e5d 0x1b0a63bcb730ce9 0x7443644c6b98d6)) (q (w 0x8d411e85b483a3 0x8f620f841c846b 0x2dca63cc10f0069 0x31ee367866917ca) (w 0x1a7a63ec16b0369 0x31fe26786c10906 0x30c45ce8919152d 0x157c08782eb0252)))))) (q (q (q (q (q (w 0x1fda54bc26304d2 0x1a7c36686cb164a 0x1b3c34f82a90d9e 0x1a845c086fa8fef) (w 0xe344fc89210fee 0x158c2ca89190fae 0x43c08282690f56 0xd46358a9704da)) (q (w 0x1b0c01a826311be 0x31d422d8c7e8fef 0x31e408286c30cf6 0x1fde01a826d0fee) (w 0x2c1c54bc9c30fad 0xadc0c0856312c2 0x2a5c4b04b818252 0x25140c0856308ee))) (q (q (w 0x98c5c08b2b0252 0x2a5e082826d04d2 0x21ca5c0c39f0d7d 0x157c309812918fa) (w 0x7d450e81c70576 0x1fdc0878a9703f6 0x2a5e01a8c6b0d6a 0x1f6c611cc230d85)) (q (w 0x1c4435387249863 0x2a5c1cf8c31097a 0x1a9e01a810f020a 0x1b0a54bc1050069) (w 0x1f6c0878c31920e 0x225a115c2630456 0x1cac396872705f2 0x32c1cf807b005a)))) (q (q (q (w 0x137c004810f018e 0x25644e185510fce 0x12f4235847701ce 0x6044b089eb0456) (w 0x2cac54b87a1128a 0xd4635826d04c6 0xd413486a70fee 0xd2065c03504b2)) (q (w 0x1dac267422b85d2 0xba63ed86c9021e 0xe942ca439f820a 0x12fc094856d18ae) (w 0x2854356426384c6 0x1b1c53086cb0906 0x176427686c10c8e 0x185c30a85530b16))) (q (q (w 0x10a4266847b0252 0x130435f86b50d9a 0x98c0fa8105097e 0x32c01a83b10456) (w 0x9b41d742638d86 0x1b0c1d2c4c10d7e 0x98e065803504c6 0x1a9e1368c170d99)) (q (w 0x1304356c6bf006a 0x8ae361822b0196 0x8ac36184bf073d 0x8ae065803504c6) (w 0x13ac1a08b9b16dd 0x4a408285d90962 0x2e743ce81f515ce 0x185c30983fb0fea))))) (q (q (q (q (w 0xe9425f855f1026 0x1b0c06580350456 0x98e40980348457 0x98c26086a70d7d) (w 0x98e36180350196 0x2a5c36184bf05d1 0xd4065822b04c6 0x130415d86ac8457)) (q (w 0x8ae01a822b0196 0x98e09385d914e1 0x2e02115c22b0d85 0x32e11580cb0982) (w 0x32a115cb2b05b1 0x3a2065c03504d2 0x1afa16cc2930f72 0x32a174c4c1075e))) (q (q (w 0x1b2201ac03504b2 0x10ec38f40cb8f0e 0xb34406439f8d1a 0x10ec12b82510252) (w 0xe96342825b0d9a 0xebe342843b09a1 0xe92353cc0d0d79 0xe9626281af006a)) (q (w 0x1992356c43b0df1 0xe7c1cc867f0876 0x1aea332c4cd099e 0x42455143a5874a) (w 0x116c26884cd0732 0x1cac17486bc8e57 0x100417484c28ed7 0x1a7421d875a8f43)))) (q (q (q (w 0x120408486648fcf 0x1dac21684c10fce 0x96c26281af006a 0x13143ed84cc8ed7) (w 0x1ab434447f788b6 0x5b42ad86088d5b 0xc7c1cb833907d6 0xe140378b93050e)) (q (w 0x1ab45a482a9099e 0x1a0c3f384c1073e 0x1f6c0d78035085a 0x5b63fb845b098a) (w 0x1c421c2c25b0ed6 0xe64587455b967a 0x1a0e1c28c4509a2 0x131421684bd14b1))) (q (q (w 0x1dae5f286ce8d5b 0x124635284910e41 0x1a0c3fbc76b0999 0x6bc01a83850d5a) (w 0x2b3a1c2c25b098a 0x1334240872f0982 0x116c26287a109a2 0x130424086648d07)) (q (w 0xd4341842d0fce 0x2ef2341c4c5035e 0x1afc36786850856 0x13342408ace8f43) (w 0x12f43394a1589a2 0x29862ad83990cea 0x1a1254bc42b1379 0x257a567c6bf0856)))))))) (q (q (q (q (q (q (q (w 0x19ec25f8aa30f0e 0x1f9a4afc4d1099a 0x1cba587c6650902 0x30fa34ec69d0856) (w 0x130c07182931192 0x257c530840115a2 0xe3412d8251098a 0x7cc09448c989a2)) (q (w 0x257e084876a83e7 0xd435684cd1192 0x96c1c284c5035e 0x28565878a149193) (w 0x1acc240872b0e41 0x2bdc60d472b899a 0x67c0d58abf13d6 0x246c2ca81291792))) (q (q (w 0x133c3b181f3071a 0x4241cf86b3113e 0x232422d8a150e56 0xe1426281af006a) (w 0x96c174825b04a2 0xba64e086cc83e7 0x1fda0f9c25703e5 0x13140d780350d5a)) (q (w 0x96c63982c702da 0x31b20b6c1f304a2 0xd412d86ad0212 0x96c34184c5035e) (w 0xd43d042c78212 0x12fc26084c5035e 0x48c092822b058e 0x5b60f984c502da)))) (q (q (q (w 0x133c1cf83970ec5 0x1aea0f9c4c5099a 0x224a0b6c3a502da 0x49c580422b8856) (w 0xe160108842858f 0x2a8c39e8a591789 0x12ba1d2c665142a 0x15c080468386d2)) (q (w 0x26d453840578596 0x18ce16686328e57 0x1f8a3b1c0f91289 0x48c0fd87a18a3e) (w 0x232608286848fef 0x24aa4a2c5550c05 0xb740b649b581f2 0x1a2421586ec942b))) (q (q (w 0x26c64d886f88ddb 0xeaa530c16915ed 0x6ac5a943ab8356 0x19ae0d7866a95ef) (w 0x86a580c4b70d85 0x37c0bf421b857a 0x5fe1d882c681bf 0x310a163c0970ec9)) (q (w 0x1284462476581be 0x231611388da8943 0x1282238c4710529 0xcac2f244a18bae) (w 0x17961698b848657 0x2a9a46dc39906f1 0x120c3334aa785e6 0x6640c746678cea))))) (q (q (q (q (w 0x2cae2aa8740961f 0x1b1259ec4310d09 0xe6c5114b299652 0x2bb60d48aec96a7) (w 0x223dec1330f79 0x50456e4b6f8442 0x1c9c21886949703 0x2b5656a87d68e4f)) (q (w 0x2e163a384290e5d 0x6fa5cdc6330251 0x2cf4366492d925a 0x1cea5e2c6bf167b) (w 0x120c44f4be58906 0x306e5a486c0982f 0x2d9a61fc1330d25 0x28840d94b6780da))) (q (q (w 0x20c641888429887 0x16da5e8c38d17a1 0x20440944c5787f6 0xa6415f82c30096) (w 0x31ae11181850efa 0xd225b7cb6f0525 0xf442db43498312 0x2dbe1628b6e98db)) (q (w 0x2c324fac16b13e9 0xf1c5d64b0d80da 0x1af433086c6975b 0x238647082f698e7) (w 0x6fa61fc1eb187d 0x27da63ac1eb0266 0x40c33a4c798ac6 0x31fe0ac827a98fb)))) (q (q (q (w 0xcca640ca410df9 0x2c2a426c52b109a 0x2b1435e4b0b8136 0x1b045da8c838d8e) (w 0x321e25a84ae990b 0x19121e1c3c90785 0x57c51943c9840a 0x233a322c1c3038a)) (q (w 0xa62467c2f10aca 0x175c6364c89830a 0x322e1ec85ba98db 0x2c4c1494c8d844a) (w 0x1afa589c29b0566 0xdb42a44c8f97e2 0x20fc2da4c9186c6 0x146c4a6483f90a2))) (q (q (w 0x324e0958a0a929b 0x28362e88a0d1715 0x230a64ac18513b1 0x2b4c2ca4c978abe) (w 0x326e63986c09933 0x27043814c9d8782 0x1a0a4e0c70d0d16 0xe7c2664c9f954e)) (q (w 0x1994361439f8e2a 0x328644186ba8ccb 0x118a651c89f0e6d 0x23ba652c3391692) (w 0x12ba06ac0d51802 0x22c2477c2f105e6 0xf043304c018baa 0x1bf46128702994f)))))) (q (q (q (q (q (w 0x32a63c686ba984b 0x22655c1c70f19 0x4bc0dc4cad804a 0x1dce0388772995f) (w 0x24c4273836d190d 0x308e23d8c22990f 0x165c2ca852910f5 0x218e1b4886290f7)) (q (w 0xe3c64280d70799 0x224c26783e7086e 0x166c23d86bd1936 0x1a0a1e6c6cd0d86) (w 0x21f21f3c8f311d6 0x1a0e431843783ea 0xf9c27484b5095e 0x328425c8401079a))) (q (q (w 0x224c21d88c8879b 0xdb441a48c98d9a 0x23242594cb186d2 0x232625c86c31942) (w 0x99443d8109154d 0x232421b8863095e 0x12e41e68ca10966 0x1404b8890879b)) (q (w 0x11ec0848c76886f 0xf3438987310966 0x1e621e6c4b91942 0xfec2db825b086e) (w 0xf34367479987e2 0x35615480d4879b 0x24344a285eb0ca9 0xf6411442a9872e)))) (q (q (q (w 0x193604b864c8bd7 0x23262fd84fd0b65 0x17aa486ca7b0d91 0x96c2d985b504ca) (w 0x1c6c5bf86708bd7 0x285435b4a7b8e2a 0x1b1436181d1144a 0x1c540848906944b)) (q (w 0x1b0c1cb88bc96ff 0x12e42598b7f0d92 0x1b3c65083cd08f6 0x22f644f8746879b) (w 0x1d0a5bfc4dd0799 0x13343984b2b9656 0x32ce23d8aba98ef 0xf345bf8cb5883e))) (q (q (w 0x2dfe19c8868879b 0x2222653cca71175 0x2d246324cb7883e 0x1332632c6bd0d82) (w 0x1cc265cc73114b2 0x32f63898cbb9946 0x133c52c839918f9 0x2d246414a59899a)) (q (w 0x184a65fc47b18fb 0x16b45aa879b169e 0x5045c08129049e 0xd412980bd04ba) (w 0xb9435d4b4f8972 0x165c661c1c71983 0xe5c364890f0a3a 0x32fc1e684cf071a))))) (q (q (q (q (w 0x11ec25c86c30d7a 0x331e0f88656998b 0x58c09481f70cd1 0x182c2ec89190b1e) (w 0x1b241e085b3121e 0xe341cb83991936 0x1b0c66284e9099e 0x12e41e6847b0d7a)) (q (w 0x29643984cbf997e 0x32fc3604a598972 0x33162af8918997f 0x139c1b689230961) (w 0x12e436149319262 0x2636178898c9993 0x332e35e83970d91 0x11ec2af849d1069))) (q (q (w 0x11ec02e84c5131a 0x33361e684c51262 0x333e02e8cc31989 0x333a668c5d90251) (w 0x12b425582f708f6 0xf3465f8cc9199a 0x333e130811a997f 0x1e7a5a6cb4d0e85)) (q (w 0xd2326c4190c9a 0x9c40d0879b037e 0xfc4503823905aa 0x315427f84fd083a) (w 0x232420e479f8972 0x17ec667879e9193 0x9f432685d110a2 0x684431479f8972)))) (q (q (q (w 0x12c450382330252 0x13a429989230b6a 0x1744428898d0f3e 0x2ffc0b6479f8972) (w 0x1cac0df86b50d86 0x8cc09482d30f36 0x13a42da8c550492 0x1e7c48785270a42)) (q (w 0x17442fd885104fa 0x1e7e25c83cd197e 0x1f741b1883b1879 0x157c5378bab0252) (w 0x21444c689310a66 0x1b0a41dc4b90ba2 0x243c2938c3d80ba 0x12e4326879f1076))) (q (q (w 0x11ec65f85d10bf6 0x31923cfc3cd04fa 0x10dc114483b88f6 0x2a541f88c6d0592) (w 0x157c65888350962 0x1e7c13e883b1262 0x20ee25c898d079a 0x1b0a63ecc7d1979)) (q (w 0x31f623d8c7d199a 0x16da41dc83b0972 0x4a42ec8233193a 0x11ec0f785e5171a) (w 0x9f41e6879f1076 0x219c30585b6971b 0x9c0618147012e 0x1474184841d0a16))))))) (q (q (q (q (q (q (w 0x1072433c4b9006a 0x16ec3058097122e 0x219c27485b313fa 0xf046394867921e) (w 0xf3423d8b8d10ce 0x219e13e883b0f3e 0x11ec4338a590e25 0x4140f948679076)) (q (w 0x12e423d88670d86 0x3342433c79f1076 0x331430981fb03ea 0x7cc36149178abe) (w 0x2e36082847b14b3 0xb3c48789170972 0x1e7c41d8867079a 0xf8454a8c989077))) (q (q (w 0x95c0a088130252 0x218c25884b509d2 0x12e44c681ef04a2 0x285650a86c290cf) (w 0x9f44338c738d6a 0x1b0a433c4b9079a 0x43c34286cd09a6 0x20d4258838d154e)) (q (w 0x219c4988cb10abe 0x12e44c683cd08f6 0x12e43cf883b18fa 0x9442f2812889a7) (w 0x2852433c25703de 0x20ec43386b50972 0x20ee1e6879f09a6 0x219e1678917121d)))) (q (q (q (w 0x20ec3cf8b8d09a5 0x193420e44d38972 0x148427e82f707e2 0x18cc53784e906da) (w 0x17ac13281291026 0x134c2e885fb10a2 0x134e1e6827d0f3e 0x32c2220c4410f51)) (q (w 0x1c2227ec98d1262 0x110436145eb8f06 0x134a1e6c3cd09a6 0x16da1e6c3cd196e) (w 0x327445d44418822 0x19365ef872089a7 0x251433085bd1171 0x12e425947838672))) (q (q (w 0x1e7e1e686b88967 0x1b1c36487830d79 0x20ee62586029027 0xbda033c067195d) (w 0x128e25184a7155e 0x1bac3368b730de1 0xfdc4798458894f 0x87451948b991de)) (q (w 0x3f45e0829511e7 0x147c35c891781f2 0x1e82432cc9f10ca 0x245c4d847a18246) (w 0x219408181f10f42 0x269a432c4a308f6 0xf3443249459272 0x1f2409448658966))))) (q (q (q (q (w 0x25140bc821d0626 0x21924d3c2950526 0x219625984a307ce 0x128c4d8c035023d) (w 0xfc462b4a158966 0x2abe476886305ee 0x4a45e48ab30b29 0x2abc10e88cb0f42)) (q (w 0x128c07c847b1382 0xf3450a86b90206 0x12cc25183e711de 0x1f7c33a49c190ca) (w 0x27043808cb90206 0x11ec1f388650d6a 0x1ae21f3c4b30946 0x3e407e83cd134e))) (q (q (w 0x224c33b48658966 0xa540b581b5039a 0x107c23d84a7184a 0x1ad450e8c770d6a) (w 0xda445c810310ca 0xf9c20f83f7095e 0x3e407e83cd08f6 0xf9e36784b30946)) (q (w 0x128e14a88f30525 0x326c642843316c1 0x50c4e944a78d9a 0x21963c587ec8cef) (w 0xe3c1c984a70999 0xf0445a44a78f76 0x22d619c866106fa 0x22e60a280c11085)))) (q (q (q (w 0x1df44bd805116bd 0x269e330874091e7 0xf9c27484b509a5 0x2dcc33644d388f6) (w 0x12bc378886303e2 0xf3423d86eb0972 0x27061f384e9096a 0x12e42578a9310c5)) (q (w 0x13a425a89c113ce 0x47a4e0c4d307ce 0x279c01a85951196 0x12e4257836d06d2) (w 0x13a425a84d30f3e 0x1b0a1f3c9c107ce 0x42461144d39842 0xf9e1f384b30972))) (q (q (w 0x251649c8b5f1289 0x1d1c3a087830e85 0x10042cd86bd094e 0x1e0e20c8842894f) (w 0x129a4e0c82b0276 0x129e1f384b908f6 0x139432881d5105d 0x20b41cb82ad10d2)) (q (w 0x1ba437b86f10672 0x13bc37586f50df6 0x21a626687148ca3 0x842918a330389) (w 0xc4c0a1841d0a16 0x614050800893a7 0x142c2d68a490836 0x4a409b852310a2)))))) (q (q (q (q (q (w 0x251407d80ff0582 0x1182050c97f13a6 0x312414980fb819e 0xf042d885ab10a2) (w 0x2d32050c47b0142 0x6b40f181c71842 0x143c291812902f2 0x3fe4a28143162e)) (q (w 0x21a220dc1371045 0x106c09482c101fe 0x104c1b6836f12fe 0x28420f84430822) (w 0x11ec2cd84b90ca2 0xc4c0a1850c8143 0xb044c8812881ff 0x2844f380ff128a))) (q (q (w 0xf342cd847b0ca2 0x12cc25384b907ce 0x1bec5bf86f68143 0x1c6a1b7c6eb0dea) (w 0x1d0a328c6fd0efe 0x13343a3874116fe 0x21a620f84df1047 0x1b224c8c90d1141)) (q (w 0x274e36786c716fe 0x2856428812704e1 0x1942519cb2b0e8d 0x16c42d688c910d2) (w 0x1e9c22b82930186 0x148c138486991e6 0x25fc20e80270a16 0x137c1b788b90626)))) (q (q (q (w 0x2bea557c035079a 0x2abc2d885ab142a 0x137c1b788b9006a 0x208c3284a15879a) (w 0x1ad44348a15083e 0x28426f836f006a 0xf9c25984a70972 0x142a1b7c47b079a)) (q (w 0x3f41b7465182b2 0x1554450436f8966 0x1ba437b86f10d6a 0x1bd637586f50df6) (w 0x2192411c0df0251 0x3e43f648698f4e 0x20fc013841d0b5e 0x1bd418988b90a1a))) (q (q (w 0xd4452882310d2 0x1bd625c86f513ce 0xdbc37a84b91969 0x12cc1e684a70142) (w 0x12e465d40a187ce 0xf9c23d80a10e26 0xdbe08486648143 0x129e0848a7b0e41)) (q (w 0x129c23d810909a5 0x12cc05086c10972 0x11ec64d40a187ce 0x13a425a88bb0782) (w 0x172c26644a78142 0x312c38d87170a26 0x1d62332c7150e42 0x199440986f5917a))))) (q (q (q (q (w 0x13a425a84af06a6 0x28425385e90972 0x1b0423d859b07ce 0x71c14d8a2a8143) (w 0x1efa1f3c2e505c2 0x165a253c36d06c6 0x244f2806d193e 0x7ac0df81c1026a)) (q (w 0x1c22332cc790252 0x233412147ed87ce 0x204e39f86dd112e 0xf9c434c89f0df9) (w 0x227c3a248139026 0x1fb63f688130e3e 0x1fb43d982b91455 0x81410e82270cca))) (q (q (w 0xfdc41585b709be 0x12bc1f883fb096a 0x61c25c8c87094e 0x1e7c05084b308f6) (w 0x199662382408573 0x1b7434389c50999 0x16dc10287ed8cca 0x32c425783f107f6)) (q (w 0xae423d86b5006a 0x28425c8c8711de 0x23c19d82149027 0x1e9c23084630016) (w 0xa6c1568293019e 0x1aec17082050b36 0xd41cf87ed0dea 0x12cc1e6847b0d6a)))) (q (q (q (w 0x12e464382b90f3e 0x6d2005c8130142 0x204c5c6408f943a 0x2e259800b0972) (w 0x8561f883fb1055 0x2c1118bc10965 0x227c37b400b8f3e 0x1d2c09786e28573)) (q (w 0xfec428891688c7 0x1bd625384af0886 0x9c2409c8ed10c5 0xfc41fd897f10a2) (w 0x12bc40986ba9143 0x249410048a19142 0x10445ee836d12fe 0x228441984430eba))) (q (q (w 0x23bc25986f5006a 0x28400584b90d72 0x110c4f74201879a 0x30f237ac8ef095e) (w 0x80625c847b0402 0x2c25784430f31 0x12e40508c8711de 0x19c35a47998402)) (q (w 0x218c08481ef0cda 0xd8c2a6816b0572 0x1b5c378879906da 0xf3423d86eb0de6) (w 0x28425c8c870966 0x25fc5fa40678402 0x1a0c25783f107f6 0x2e444bf88dc8573)))))))))) (q (q (q (w 0x1d8c15c875d0822 0x14cc5568bc08573 0xd8c2a48abb083e 0x19c15c86f506da) (w 0x2c259847b0402 0x28425c8c8711de 0xd8c5ee8b3680cf 0x2c3cf8215095e)) (q (w 0x1b0403380a10972 0x5401f81768017 0x2bbc56282af0362 0x22c1708241116a) (w 0x198417282430152 0xfdc26f82050d8e 0x204c25884b518da 0xf3435d869f08f6))) (w 0x5635e84b90016 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,9298253509369731408078),(8,15089796983700009967634),(10,330794508387156289723316559692603813748791),(11,98531217830747915955060808),(26,15033811097),(32,262470492258855283224249696326),(43,66498041301226114029617291),(46,131955220553820),(55,53332421484570),(61,113261375783055),(62,1099011912359174291),(71,927820691297132586),(81,1139543210835968173),(100,7748434236364347850899),(101,131947905613841),(106,8965680620359905665053),(109,3062420740409147867142),(111,102815948316811),(117,119859250954395),(118,1040432131183337622),(125,85218325913682),(127,1040455773166362759),(144,222104838832168),(152,10847144907794660253719),(158,623993417178057513059625566343),(169,108807751488354105707528262),(173,126455515504777),(182,100611824025647),(191,1139543762806513837),(193,16309379303),(232,131951059410991),(234,1842034374364004401),(249,9150666037730405523548),(252,106114953126033),(257,1080969475564880044),(262,17833685210871661313736710),(266,1094496219781619895),(269,102816485187731),(277,563003285842878489),(279,112434676557185976996888658),(282,133605830926517),(286,968389381894357081),(305,9335147007963584495797),(314,136352328237208),(316,136351657074840),(320,34760565358550211042435099),(321,481918149437308975),(326,76473745663672971553325268),(335,35738087718941),(340,37783396483988587696324687),(341,139104933027954),(344,1842040971433844776),(355,103366643605651),(364,8043627195683594010770),(371,139104932995244),(372,1116961433574924313),(375,220457719136328),(386,76473708765686172778922184),(390,517972787932479526),(391,8892398125847945208020),(404,134156727894197),(405,1135044011537080521),(407,1094503917571219657),(414,127008761258150),(420,1058470171944280203),(429,51132592922694),(434,129207784546474),(439,74961665885299667358646364),(447,1761370),(450,8965959893569615552647),(463,9150593980136367554638),(466,76171477202680176610246753),(468,1085482423054205080),(469,130302598029450),(471,83571004678224),(472,139104932995265),(478,1080987069898670224),(479,68725987041360),(481,34759827421229969580310534),(484,133605830058035),(487,102158438020457321854566470),(491,9187577560622870315190),(496,130303873360038),(498,73753441096000287909757084),(499,102816082640961),(503,9187577560622870315189),(505,1117024664621293736),(525,1121523314097250473),(529,1824024375511933004),(534,1117015867252736089),(539,569517707998579937309007175827),(543,119311441690777),(544,1099011914305560754),(545,136903762043084),(548,9187573055923462873301),(550,486447590205251631),(551,9335174019114981859481),(554,1117015867454570648),(555,1094478076094660755),(561,8855473083357954695207),(568,8154375214670621786268),(584,9298086840441269624910),(588,121510733349021),(589,139103053766856),(590,14026547292),(592,76473524289237686672859340),(593,8965964399368870363290),(595,1058467422225785007),(602,133605831188693),(617,123154966741071),(637,9298212923638247186507),(638,2821381868102298412940850185595832734234288284),(649,508966138433773641),(652,1121528814004240556),(662,1121530462063894697),(665,9187577558973267247304),(670,563012083009732650),(679,508960089509019662),(684,37783396502006285545832488),(685,113255738163278),(686,37480832969660159670714408),(703,544997683829080129),(707,508963937799503889),(708,136905372598441),(713,65894353330339971014918343),(740,37783396502000237560561704),(741,309521281802277595749064212552),(752,9150688575525389566132),(754,1139543208688459933),(757,8855301932278463569979),(780,213856219643910),(781,8633913992245169733770),(782,33851841631294956146851856),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,8966176069101918019737),(787,136355885326525),(788,3187015),(789,3186983),(790,846779546028261515),(791,218258695880776),(792,1139516821147066461),(793,1139544861915488429),(795,138544975421531),(796,130305953980587),(797,3099395317538511470598),(798,222656742391880),(799,83571004678233),(800,623996742093032377856596476104),(801,224306009833544),(802,842272098110193806),(803,8560329705972183711912),(804,186372858675272),(806,9298086840439994327101),(808,127558852591785),(810,563012083009781840),(811,1085494517279621265),(812,9298212975316300472413),(815,4362559517),(816,481935743771099215),(817,9003105606939157643476),(818,126447528591407),(819,8043483056850581823504),(821,1080969473349263407),(827,1040428282691068039),(829,1080977169931051089),(830,8929151952371149840465),(839,7932924208295196156042),(841,96768768655499),(845,1062978716488294539),(846,9298122867041077305433),(849,7084252354570109820987),(851,131955220553816),(852,1135026963334570077),(853,8264843975289668640829),(854,1116976276981891161),(855,9298239962829606625341),(857,1134992874514653275),(872,508960089509019718),(874,1080959577744744497),(880,579425459221082137794584117295),(886,7896044216647773003834),(915,8486466127797655748697),(917,9335151511563211866289),(932,837769598330101899),(938,8707921672960839467182),(943,9150621011627119288416),(944,9150621011629736509529),(946,9335110965419515945117),(947,1094503917638443206),(948,1040432131049119914),(949,138548934877277),(950,131951059804241),(951,3099395317540793450536),(952,100617260703894),(953,73448995856160250357997706),(954,9150666051479267770566),(955,71334740879533037279838348),(956,1058448728514674830),(957,76473524293741835720483018),(958,1094478076094898346),(959,7583834159),(960,8855419025868775497821),(961,8966086009753754329254),(962,129204092354606),(963,62128917250065),(964,16711516313),(965,1094477525801844870),(966,68723839295536),(967,138555110105300),(968,72846340956976084891861126),(969,1085497268139057325),(970,15772475506),(971,1085496714558021771),(973,139104596893867),(974,1139543212648366288),(975,8966113035201688486074),(976,9298244509318174343337),(977,1121530463808848073),(978,103914385932352),(979,102814874558598),(980,139103322218696),(981,12953419929),(982,136345952133207),(983,136354474958935),(984,869293696008708268),(985,106114953126063),(986,213310893555784),(987,1139516821147631770),(988,103366643826827),(989,15033139280),(990,8670811988390934077609),(991,1062978718233223343),(992,1139547611231699122),(993,1094504467595583658),(994,1572924),(995,1139547611231748312),(996,1085494517078286505),(997,1044962120432017583),(998,1134992872366907451),(999,544997684231585830),(1000,128650578813027),(1001,8929278100439850442802),(1002,9334975834338937225364),(1003,9150670557827942449320),(1004,132505715417264),(1005,1135030266030686301),(1006,129206173802669),(1007,4362461201),(1008,1135037413930442924),(1009,9298244509318241452204),(1010,9298244509314483323049),(1011,9298275989428407902297),(1012,12550840474),(1013,98967926169768),(1014,614087780985137541250629910575),(1015,132506252378321),(1016,66528238903321),(1017,138555109056627),(1018,132505379938511),(1019,9298244509318174482601),(1020,3800470679781707800623),(1021,129207784136843),(1022,129207784038539),(1023,66528037625944),(1024,1139543212648317098),(1025,1139531660124684353),(1026,1139544862318485724),(1027,517967838720778295),(1028,139102986346675),(1029,9334899241255139164210),(1030,1139514067938713688),(1031,103915594293390),(1032,96218677321870),(1033,132505983885377),(1034,1139544860908855477),(1035,517946946456313882),(1036,486447588594638895),(1037,139102986403949),(1038,139102985756733),(1039,56628540227631),(1040,132506722107441),(1041,842272097640358027),(1042,9298248997517256466510),(1043,1139544860908855483),(1044,544997684231725081),(1045,1099011913835569335),(1046,563012083009683516),(1047,563012083009585200),(1048,73450729886136376067539078),(1050,9150670557827942711496),(1051,136904298930380),(1052,136352328163480),(1053,72544183180914497052966990),(1054,66528238821401),(1055,616567893005251421378190950552),(1056,8965662612559271223334),(1057,1094477526070509718),(1058,1094477526070542490),(1059,869297544030929050),(1060,1139543212648243404),(1061,1573053),(1062,4888595568657767060404891605606545),(1063,53332488675353),(1064,136905573990569),(1065,118209782145162),(1066,1094498968359362743),(1067,68727597850712),(1068,10470006849),(1069,27506161805062804009533446),(1070,1099011915513651410),(1071,130304812941480),(1072,8389140509),(1073,132505983885488),(1074,73450877460084016599351430),(1075,76473524293741835787444381),(1076,7600923311625707683904),(1077,1121528813870252208),(1078,132502963167313),(1079,1085481867526471745),(1080,8892375597952793968813),(1081,134702725243050),(1082,544997684231807001),(1083,1099011914909311159),(1084,128104850071694),(1085,9187564045424129376432),(1086,16711688364),(1087,1116978476005154903),(1088,8966176068551893532811),(1089,8389140539),(1090,1085494518957400233),(1091,66526963687497),(1092,14831853656),(1093,463919145969901590),(1094,68725987016733),(1095,8670987639222433071242),(1096,569517707998579937309006938246),(1097,68725987041368),(1098,396364600662482969),(1099,544997684231815238),(1100,73450914529229594131062918),(1101,837765199746654355),(1102,1053937981860438171),(1103,62128917282895),(1105,15503999145),(1106,136904701657257),(1107,139104395591853),(1108,136900741759129),(1109,73450914556265487358607560),(1110,8560329705974331457736),(1111,9335174031210683580598),(1112,1121530463808970968),(1113,1139547611231781084),(1115,1121530463203893340),(1116,8966158069546815512711),(1117,9298276039463033012434),(1119,132506990682288),(1120,1139544312226996437),(1121,8707921672962785788108),(1122,9003105611335123452051),(1123,1139544312227045589),(1124,616567893005273939377871536278),(1125,132503232192657),(1127,1139544861915750605),(1128,8523413692131522830515),(1129,1121528814205984976),(1130,436896997308817433),(1131,981878737481195666),(1132,65893393987040003142942866),(1133,436892599530430478),(1135,132504104632497),(1136,76473708761179823500034248),(1137,133605831123122),(1138,9298244509318174605513),(1139,9335151511563212128460),(1140,8523413671788208767118),(1141,9187573055923462799573),(1142,1450049),(1144,5030639290387257434695406313472150),(1145,8965964399369407144070),(1146,11878801468),(1147,1139540462862344379),(1148,98414076256338),(1149,1139544860908806301),(1150,76171292834334579537576138),(1151,792729753094414482),(1152,225331384385924658206408327174),(1153,134697892724818),(1154,76473745650166570851860680),(1155,1080977169931051100),(1156,75264524642109967228846280),(1157,1139543212648267957),(1158,131957099831405),(1159,139103053611165),(1160,1139540462862213293),(1161,1085494518957662409),(1162,1121523315976626377),(1164,132506990485680),(1165,1085495067505336465),(1166,76171477315286115515269330),(1167,396364601266618375),(1168,1094504467595583690),(1169,1139544311555875029),(1171,62128917250127),(1172,83571004833879),(1173,1139516821147566234),(1174,8633913992795529773222),(1175,132506990739537),(1176,42041764574133294031844151901581590684),(1177,76473524271219437389439146),(1178,132506722107561),(1179,1139544311555645621),(1180,846779546028187787),(1181,1058449279075721355),(1182,118207768879242),(1183,9298280541963685331113),(1184,4243215057748501389391),(1185,1085496717980573866),(1186,8965964399368870273158),(1187,9334894773395344654475),(1188,9187564032779745624237),(1189,1121523315976511686),(1190,75264524642109967430238414),(1191,136903761952921),(1192,9298280542513911234761),(1193,8892389116998885998797),(1194,136901278662809),(1195,1139541013624946888),(1196,1139539913106481325),(1197,1139544860908806325),(1198,1139547609687875765),(1199,1135013218701025373),(1200,8929070911221921120426),(1201,842273746773524627),(1202,1040430481714544807),(1203,1139539913106366621),(1204,136904701190243),(1205,136901480054956),(1206,136905372827817),(1207,1139547611097555113),(1208,1139547611365474472),(1209,9335137998015416770772),(1210,8966176069101918019757),(1211,8634098642579275219111),(1212,139104597278893),(1213,1094478076094898330),(1214,4612194984016132972623),(1215,1121529911972421813),(1216,5132066197314388150353245138157755),(1217,1139544862318100653),(1218,76473745663681218024734920),(1219,1058462474557808840),(1220,16711655593),(1221,1085496716772614289),(1222,1008927827197239452),(1223,1139516821147631786),(1224,594281945629624966275196788783),(1225,1121529913046376658),(1226,1121529913046393045),(1227,73450914358082910672863366),(1228,1099011913835520147),(1229,66526963753040),(1230,9150666051479267909830),(1231,626472622208523650349258932396),(1232,517963990832963606),(1233,517963990832963654),(1234,544997684231667760),(1235,70730425021196976469459023),(1236,9335174027911947329752),(1237,1139547609687883957),(1238,139104597278901),(1239,1139544311153000629),(1240,123158188638352),(1241,819746951604134034),(1242,9335047902930104828061),(1243,94015492808802),(1244,74055672631994578025996458),(1245,74962367014719950362837190),(1246,53332220174353),(1247,1058448728716075162),(1248,73753441154561926472589481),(1249,1094503917571096746),(1251,66526963793945),(1252,123709890822301),(1253,1819489987075645487),(1254,102816485294234),(1255,9335169514413695025309),(1256,133605831155925),(1257,9298240005709620797519),(1258,1094503917571219669),(1259,1085463729074946190),(1260,8486322025257252274310),(1261,1139544860908757149),(1262,1044962122311000233),(1263,1094478076094881962),(1264,8670987648019868237962),(1265,139102986313901),(1268,1040428282691272873),(1269,103366643761299),(1270,1085497266528559277),(1272,1103511113872875695),(1273,124258908258418),(1274,130303604383842),(1275,9150670557827942441133),(1276,8265082710607321956496),(1277,9298023808193931911324),(1278,8966135548799832473746),(1279,1085495065357689003),(1280,8523413684433464967302),(1281,69823804979450584575099014),(1282,1040450824424702118),(1283,76473561110659443088392348),(1284,4280162589091381600311),(1285,63225878470694),(1286,76473745663669672883962008),(1287,127008760782983),(1288,1139547611231699154),(1289,1139531665762648237),(1291,9335174031210079281335),(1292,1121528814205796553),(1293,12886179965),(1294,113259361722383),(1295,9187487474335329288348),(1296,105560699969583),(1297,463918595744325646),(1298,72544035688064085943246862),(1299,9298140903428007329856),(1300,12081004711),(1301,846779546095444138),(1302,846779546095444141),(1303,6936818043812968784040),(1304,9335169527061367193780),(1305,9298240005718076661856),(1306,824256600088977543),(1307,9298276039463032807607),(1308,102816283992218),(1309,136352328212647),(1310,8523413693231168536710),(1311,1094503917571063974),(1312,8486466149785069477952),(1313,1094503917638443174),(1314,12550840490),(1315,1080994218401956011),(1316,11745444009),(1317,127008760193063),(1318,76473487157030168680571050),(1319,995415378779332754),(1320,1008925627905581208),(1321,9335169526511208620205),(1322,1139539913509134509),(1323,1139539913509036205),(1324,9150666047629634502748),(1325,1085495068646342832),(1326,100617462005910),(1327,39881627076877574323610770959315894412),(1328,128103306305670),(1329,1139543212648366256),(1330,74962256293718159898493070),(1331,481935193277063238),(1332,481935193277063182),(1333,968374537145409671),(1334,8929070911221920907410),(1335,1139547611231781052),(1336,9335151511563211866284),(1337,626471413208682846405227020459),(1338,71032730812578761746538634),(1339,1058470170803527855),(1340,129205167055017),(1342,995413179554291858),(1343,123709286932626),(1344,1040445325188653191),(1345,1040455770549117063),(1346,792729753027223687),(1347,6899893028269067485329),(1348,788210208870621318),(1349,1067481219825541326),(1350,96768768532615),(1351,130304208887976),(1352,1085466478122492072),(1353,132503232192687),(1354,1139540462124204220),(1355,436896997912551441),(1356,130304678682797),(1357,1085496717980590253),(1358,138553499271248),(1359,12483272769),(1360,698116772222091343),(1361,9298140877039728304144),(1362,128655344132265),(1363,1008923428546789520),(1364,138553499246672),(1365,4464621031976145002543),(1368,1121528814205984944),(1370,1139547609419653289),(1371,8597223194668955984042),(1372,1117013113775595599),(1374,53332421509149),(1375,119857237680263),(1376,15033106512),(1377,119853948723275),(1378,481935743771074586),(1379,132505379938449),(1380,9298276039463032750258),(1381,517972787999858726),(1382,128106460790951),(1383,117657945514073),(1384,76171477148609492753850455),(1385,8744810635517526139046),(1386,623996742093032377854448730280),(1387,981899631557959818),(1388,74962293209700666021634215),(1389,792729752087707787),(1390,9150666051479267508390),(1391,12952797200),(1392,106110456045647),(1393,96218878664810),(1394,1695834),(1395,8707921672960638042284),(1396,1103480874954039442),(1397,8265069165717538734161),(1398,76171182140359338062487722),(1399,481939042305957930),(1400,1058449279075877039),(1401,981870491076845706),(1402,1058442681200779430),(1403,138554573168781),(1404,62871780364736984255660168),(1405,8633923006042299809964),(1406,8892389116999019921579),(1407,1139543211641249949),(1408,1794144),(1409,1139541010403442861),(1410,842273747646120104),(1411,8043694750228364476572),(1412,66528239034471),(1413,133605830647955),(1414,1085463728873414795),(1415,1053939631262097546),(1416,279803768429039432424491483185),(1417,8080516175280025903165),(1418,4464630029828476837910),(1419,8634121186418619629703),(1420,626472622319213125292392939692),(1421,842270998598623371),(1422,851276548451647627),(1423,8670987630975357599883),(1424,9298240006267967250602),(1425,1843290),(1426,8389369885),(1427,8080516174183870578843),(1428,126457662332999),(1430,136345952157783),(1431,16309346410),(1432,15503081578),(1433,47832447107097),(1434,63225878470678),(1435,16711606444),(1436,1139513522210095258),(1437,846779546028318867),(1438,136349643120727),(1439,8486430115490425069607),(1440,1139543212715114672),(1441,8486484121854260568154),(1442,1139544861982597307),(1443,9335174030111037423789),(1444,85768014356507),(1445,797233352721899662),(1446,72543814246043467417124912),(1447,626472622245417136849222557849),(1448,62126769537071),(1449,4169428079254035374094),(1450,1067480117562171565),(1451,792729753027199111),(1452,1824026575072108616),(1453,98967926202513),(1454,1837537373954220104),(1457,1094495120135913672),(1458,139100906021032),(1459,1058442681200550027),(1460,8523413693231168536719),(1461,72846451650961772264423600),(1462,623997044324487282614945054891),(1463,76471457997153916479946886),(1464,8966135553199758000274),(1465,53332488609809),(1466,1035927981732978822),(1467,91812912316438),(1468,9187573055923462873297),(1469,579425760714622238660811366566),(1470,963876433397727248),(1471,4612194984015730270287),(1472,74962256293718160435437736),(1473,9335137998015349260457),(1474,9298167937122211668057),(1475,8523413689380864647334),(1476,1049465169229701263),(1477,1139547611231649980),(1479,62128917282833),(1481,563013731606028348),(1482,10133889062),(1483,9335174031210683621558),(1484,9003105606937009897652),(1485,9335151508811681267880),(1486,1139543212648169648),(1487,73450914551752541345202310),(1488,1062978718233125037),(1489,129206173704365),(1490,1121528812594897041),(1491,8892339555409530822808),(1492,941366133386502310),(1493,16980476085),(1494,4243233078744281964594),(1495,132506990280873),(1496,1085495617529675945),(1497,3984978655114472939567),(1498,138553095626845),(1499,9298276025712023183453),(1500,138544975405144),(1501,522480784801194034),(1502,119855156830296),(1503,134154512908402),(1504,121508585685149),(1505,563016480385097815),(1506,136353804386393),(1507,1139543211641364653),(1508,130304678666394),(1509,932341891634348167),(1510,3288653839),(1511,1121528812326486185),(1512,932356183070220359),(1513,517964540790104090),(1514,224858517020712),(1515,4612064362582361251880),(1516,4612122918723365904424),(1517,9664208943),(1518,1058458625931436205),(1520,16913006748),(1521,9187573052623585460403),(1522,9150566911255912357917),(1523,1121528813870096557),(1524,9298167939323382210640),(1525,436896997912944662),(1526,932341341542989959),(1527,842269349196734606),(1528,83568722632727),(1529,1085496717980688557),(1531,824254950418817166),(1532,100617059377294),(1533,9335174031209408135340),(1534,53198086258413181485195356),(1535,16106659887),(1536,9187573055923462799541),(1537,12282331289),(1538,136347227267159),(1539,139104060137653),(1540,16442663000),(1541,1008885487811174447),(1542,131947905613903),(1543,1085481872895901865),(1544,1139531664621248600),(1545,4464575989931483717654),(1546,1548353),(1547,508960090314367005),(1548,981870491076804751),(1549,119857236893723),(1550,138551351255185),(1551,16911966267),(1552,79171347513423),(1555,16107700271),(1556,105560700059695),(1557,131954280726575),(1558,139104932995217),(1559,1085497268139008167),(1560,1080987069696835676),(1561,16711360566),(1562,1135039057962213423),(1563,134702188298408),(1564,119859250946183),(1565,139101979648157),(1566,131956429406300),(1567,1085468127255666827),(1568,9335174031210683146397),(1569,864753254016565286),(1570,737358),(1572,103916399558813),(1574,8486339991271142645818),(1575,3948044634570407501871),(1576,517967839324987442),(1577,4243192539750297198647),(1578,1099011914909302966),(1580,1824007880823758854),(1581,1058470169930997930),(1582,990912328102002771),(1583,74962367014719950362878150),(1584,1139540462795317436),(1585,128105185681579),(1586,8634058124475004321851),(1587,1035941169832001550),(1588,4243233079294842822703),(1589,9335146978823103701131),(1590,1139544310817661106),(1591,102262299353126),(1592,1053905541703458854),(1593,123158255820974),(1594,1085468127255675049),(1596,9150670557278186627245),(1597,1134992877668802639),(1599,1116998272785113240),(1600,8486466157489234174016),(1601,1053955568677117978),(1604,842270998598467723),(1605,1094498968694833299),(1606,1094498968694874259),(1607,117657945169943),(1608,129207784677581),(1609,91816938922039),(1610,69520134529876093897367686),(1611,76473450479738995181469900),(1612,72846414644858892733243558),(1613,1053962173397303378),(1616,12885925947),(1617,8855418993431840243791),(1618,5755866086741151178811),(1619,5111781311830288920183047419813967),(1620,105561505357872),(1621,97315168198715),(1622,109411206029450),(1623,463901001343385614),(1625,15034196056),(1632,1572912),(1633,1573041),(1634,1139543212648112304),(1635,1085494517279613073),(1636,1761376),(1637,131955220553809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a01fc6930f15 0x260c094851f093a 0xb9417081c70536 0x12c41fd8c6d043a) (w 0x5438087311026 0x12e43cf800b08f6 0xf9c0b58aee802b 0x19841e085b309be)) (q (w 0x11ec00a8c3c80cf 0x238200ac6b70972 0x248c2588369131a 0x12e4005801509d2) (w 0x5623d84b9187a 0x22e00584b91261 0x2a9c1a581f116cd 0x2862af88350f7e))) (q (q (w 0x2840bbc0350235 0x2c4c684fd0962 0x6c60c383e68143 0x2840d88bff0d69) (w 0x12e400a808b0f3e 0xf8449940158d76 0x1494131812902f2 0x50c07f8b170a3a)) (q (w 0x134a050c2c5128a 0x2ffc17281c70cae 0x28435a8035073e 0x133c4d387308143) (w 0x2a341c6841d0782 0x14ac0f585970fb2 0x24dc23d8a530252 0x17ba100c30b09d2)))) (q (q (q (w 0x1d0c3af80670b7a 0x19e39887410e8a 0x1d3a157c0710059 0x10741e08661113e) (w 0xc2c0f984450176 0x251410080671946 0xb1448780a10d7a 0x1e7c00a800b0952)) (q (w 0xf243f6406788f6 0x13a436386c10cc2 0x19c35a8035073e 0x243c254847b0142) (w 0x19e00580150f3e 0xb140c388ed1455 0x2ffc4768cc48143 0x243c03380a10d6a))) (q (q (w 0x1aec00580150f3e 0xaec13c8a70802b 0xaec46c898e80cf 0x8061ec85af0143) (w 0xddc15ccac30d8d 0x142c1c682f90d7a 0x4a428f81591236 0x218c2588c6d043a)) (q (w 0x12e413c811905d6 0x1e7c00a847b14b2 0x29621cfc4b90016 0x248c258836911c2) (w 0x2c23d839f09d2 0x1eaa1cfc4b9131a 0xaec0f783c9945a 0x98c3d983c8879b))))) (q (q (q (q (w 0xaec1cf8035079a 0x12e4005879f002a 0x12e423d836e873f 0xe7c0828015073e) (w 0x2a5441a436f802a 0x8743d9439f8abe 0xaec0c3898f1456 0xf6416388908793)) (q (w 0xa4c0508459157e 0x2221e6c2bb18da 0x1534025836d0772 0x24ac58380e9008a) (w 0x2d121dcc98d0576 0x12c21fdc5ad0a86 0xee2222c9231922 0x4645cd81f902ca))) (q (q (w 0x87411385ad07f6 0x12e4222898d079a 0x22c1cf83c9006a 0x1e7c00a82bb131a) (w 0x22e1b784b90016 0x263c515821d0f61 0x2eaa0b2c2bb030e 0xb20fcc9370a86)) (q (w 0x104420c833302ba 0xfec461860b0b66 0x42449583bd00f6 0x4a4185803301f2) (w 0x12e45e0821d0f16 0x24ec433890f095a 0x22c3b281650576 0x2c3cf801506de)))) (q (q (q (w 0xce25c811a802b 0x5e453781a51455 0xd442881290586 0x12e4019844704ce) (w 0x2c00a85d10f3e 0x232455f80c28117 0x2634503853307e2 0x2a3c49589eb0972)) (q (w 0x110c428826504da 0xec415d8b4506da 0x542e8879f0116 0x28ac01a408b8016) (w 0x1cac52384e9107e 0x110c2fd85210a4e 0xa5a0b2c5d1058a 0x150c094821d01f2))) (q (q (w 0x14b40b288af0ace 0x243c2e884ad0952 0x2a3c4da4165858a 0x243c296816504ca) (w 0x12b425584a91302 0x1e7c00a85d10116 0x235c3be40158016 0x323443b862712f6)) (q (w 0x25ec028877c8117 0x7945d5812882cb 0xd4603827a852f 0x23842c7851f052e) (w 0xda425c821510c6 0x214c421429786da 0x27021b4c14118d6 0x88c3dc89470c1e)))))) (q (q (q (q (q (w 0x23c405f80e886df 0xda4603836f10ca 0x12c41b688b9169e 0x22a1b4c2150972) (w 0x12c414b836909d2 0x85400584b9131a 0x20e2045c0150f3e 0x29ac0c78297806a)) (q (w 0xb14479877d02ca 0x1e7c111808b0952 0x25d2045c0150016 0x4e441843698586) (w 0x62c09488531086 0xd8c253854d180e 0x85449884b106da 0x12e4005801506d2))) (q (q (w 0x4e40fc827a86df 0x1df406088430c4a 0x1e7c1b782c511e6 0x22e00a800b0116) (w 0x13a428184590839 0x2fc646896304b2 0x281c4c680a10402 0x2f0415d82150446)) (q (w 0x88c005808b0972 0xdba045c0150f3e 0x1e7c111808b1782 0xb0c59b408b802a) (w 0xf6445c800902ca 0x2cda05fc5d11056 0x285c05f84e906d2 0x2c00a808b0f3e)))) (q (q (q (w 0x17c4054823c8017 0x209438f40158486 0x2fe347824e8117 0x29240fcca450251) (w 0x85658e862c8403 0x1c6211ecc8f0d6d 0x7d44a4436985fe 0xee6600812886df)) (q (w 0xf262e887a31309 0x2921e6c23917f5 0xfee1ff85b90122 0x1ae2222c5d310a1) (w 0x1af436086c7194a 0x12a6011814c894f 0x12ae0df8b890381 0x12b615d826512c1))) (q (q (w 0x12b6256817910f9 0x12be0c38b070aa1 0x10e621a84390c85 0x13b2258c23b04e1) (w 0x19dc0df8a3d02fa 0x11fc26744b383c6 0x130421b44d3871e 0x13f60d58100886f)) (q (w 0x22c228ec56d13d9 0x69443545258bba 0x158c55845b991a6 0x132621484c88c4b) (w 0x3182313c00715b5 0x195e2b38ba30342 0x47a336c079101d 0x1b45f7468380e2))))) (q (q (q (q (w 0x8541248b1a8d1f 0x1bce0a0850c8daf 0x1c220b6c16d0e05 0x39426146f58da2) (w 0x29d449c84ae81cb 0x265a38fc4bb096e 0x292c207475d8f4e 0x26dc4b04763848e)) (q (w 0x1e6610282428ecb 0xeb44a9851f11c1 0x25ca3cfc2f105ea 0xf1c23247a39762) (w 0x1fb617386cc8f63 0x275a409c3630695 0x2582412c1e513fe 0x206435a482b948a))) (q (q (w 0x7360e6867e9033 0x13b22ccc9a90b31 0x14a43e388a512de 0x20ce0fb81169063) (w 0x19c40f287df0da5 0x4a42b68ba51562 0x177c41885250dfa 0x16e409448639162)) (q (w 0x20c42ef88630fea 0x25c2292c8b10a4a 0x163c2fd856d0b12 0x2d1a28cc5191063) (w 0x146641885190a3a 0x1464418c12705cd 0x218e1e3840e8a33 0x4a41d3856d1529)))) (q (q (q (w 0x1fd21d3c5191096 0x20c428c83a7156a 0x14662af8a94874f 0xd862a483611185) (w 0x9540948c151305 0x1f7c338483184be 0x219654d8ba50da6 0x15740e5812d0365)) (q (w 0x5c4226854106b2 0x179432f86a4825b 0x82c09686d303ca 0x219438c84e10b4a) (w 0x4b60c9857b0bfa 0x16620b8c1e51459 0x19c40fb8ac70bee 0x1b4c2b686170fbe))) (q (q (w 0x4b437582c302e2 0x17742e884eb0e3a 0x4a438b88310b7a 0xe9c37e825f04aa) (w 0x8142d2412d8a4a 0x101c20e87108327 0x13d412182f90152 0x16f41e085fb0a1e)) (q (w 0x1c5c10785a50b52 0xe9c292812d0db2 0xe3441082e486b3 0x12542938715099e) (w 0xe9c37e847b0936 0x182c49784ce889b 0x25b409444f588f6 0x1d92293c6170586))))))) (q (q (q (q (q (q (w 0x1bac29385530c1a 0x1c7409685df06b2 0x14a427a4527874e 0x5c425c81290e2a) (w 0x13d6388860f0bbe 0xc3417c8b950839 0x1c4427a86d3167e 0xf041ac86eb0e2e)) (q (w 0x1b6429285bd0b46 0x149c1d3871d025a 0x286424e871489eb 0x1c4c24d849d892a) (w 0x16f42d184f5078e 0x182c23d83a70e3a 0x27d430944f58a4e 0x1b4c170829b07ce))) (q (q (w 0x17ec28784f7167e 0x1c741ac86eb09ea 0x149409686fd0e2e 0xb0c1144359874e) (w 0x99c3c4809f1306 0x174441f85b30b6a 0x13841ac412d825a 0x14e4274812d0e3a)) (q (w 0x4b629283a70e2e 0x154402844d1025 0x1c64400855f0a92 0xbda1acc3a7025a) (w 0x11ec1b18813093a 0x14a447a8a6286c7 0x185c14d819b0252 0xd642ef85dd06c6)))) (q (q (q (w 0x1bf4400854900aa 0xe9c09687190abe 0x13ac60a8a6e86b3 0x4b438c855f06b2) (w 0x4b629283a70dfa 0xd6645683230a09 0x3521b1c1630a61 0x12ec35e40d58912)) (q (w 0x203c11a8964874f 0x278438f804f163e 0x12dc25d84e71386 0x2da4474444d830e) (w 0x1ecc0e1449d95ba 0x13de1618a1289eb 0x1b2c1e3880b1935 0x12dc1618b230d7e))) (q (q (w 0x316a292c4bb0972 0x163455b452782fa 0x157628f85968a83 0x1b0c3648c170d81) (w 0x28aa2ccc69f0d7a 0x177e0bc82b703c2 0x17ea2f2c0250629 0x2f9c0b844b18962)) (q (w 0x183e2aa86048c17 0xf72338c1130069 0x16ec471809d08ea 0x11d610e82350526) (w 0x12a60e084a9037d 0x1612352c14317d9 0x18c61d18b8f0c62 0x28c2288c5110ca9))))) (q (q (q (q (w 0xc8c2f246d39756 0x4dc2ae81c30a12 0x157c44e45e58a3e 0x1bae5d58a450fd2) (w 0x8742518a7d0b6d 0x14fa03ec07d024a 0x2b1c2cb44a38672 0x11bc04e83dc8a7f)) (q (w 0x61c27443f187e2 0xce4232446f8522 0x1b1c36583c70e3f 0x190a3b2c6bd0d82) (w 0x190a400c421084e 0x1b6a1c8c3950722 0xa8430443959342 0x16fe2df86028db7))) (q (q (w 0x18ca405c4e713c1 0x1b02410c5671372 0x90c36e48319346 0x48c2b687d6907f) (w 0x6d60e881b490cb 0x402433c4311129 0x58c3ce489187ea 0x3a414a479d973a)) (q (w 0x7040ab8778912b 0x21cc4b0489d830e 0x13ac53a48a18c2a 0x7a4039806d13d2) (w 0x306245ac89d030e 0x153c390409b8136 0xb8c35d454f8e8e 0x31d454881be917b)))) (q (q (q (w 0x268436048c9842e 0x14964ac8524919b 0x19a2047c66b011d 0x1c4246bc6c90b0e) (w 0x1c46389871d1776 0x1b3a38ec45b1889 0x236635e86c912fa 0x218a3e9c7d30d95)) (q (w 0x6740c748dd85fe 0x129427b48e18112 0x13de0e786c8894b 0x6d2464c1851191) (w 0x1abc17141b5943a 0x2ed461e46af8e12 0x30aa477c6c311d3 0x2ed436148f18536))) (q (q (w 0x1c6c5a886fc91eb 0x1aae35587028e37 0x245e33d8aeb0e85 0x1b0c35d89910d9d) (w 0x133a492c6c90d7a 0x208c08d492b91ea 0x85c01a825b04be 0x9240e2492f8976)) (q (w 0x24be497818500ea 0xedc498c2e102d9 0x4a44658bc90b2a 0x85c12f825b0d6a) (w 0xa5414d892f00f6 0x1f4a026c04d0096 0x17dc2c8850b0ac6 0xc541f183ff0b7a)))))) (q (q (q (q (q (w 0x20dc25c84b709aa 0x46c00183ad0fde 0x4a4102832b1066 0x92412d8823014a) (w 0x97c1308221125e 0x45a195c2170446 0x165453081ab0112 0x98412d80030b2e)) (q (w 0x4a4411832b1066 0x97c130825b009a 0x924464404d842e 0x1b5c100404d809a) (w 0x85c4b54117830a 0xcae61a86ba8403 0x80412d86b501be 0x152a026c04d022e))) (q (q (w 0x130400540df830e 0x10b4604400b897a 0x2eac2f082590016 0x198a08bc6130c2e) (w 0x80625a85b308ce 0xb241d6c2570251 0x45e08b83b7859a 0x135612b82510251)) (q (w 0x15b403a867b075d 0x17860f0819f0382 0x10b4199890f1821 0x13041c1838908aa) (w 0xe408c85e100f2 0x67c0e0856d0a62 0x332c1d745e183c2 0x4fc0e085e100e6)))) (q (q (q (w 0x15b45aa819f04b2 0x95c26a81e107c2 0x45e3668117076e 0xede366863f0999) (w 0x133421d82590d09 0x1ad408b86370d9a 0xe645be86ac89ab 0x2cb42ad84cf099a)) (q (w 0x156e36084bd097e 0x1e3c23c82f50699 0x89412785b7012a 0x143c2f9409587b6) (w 0x178601287cb069b 0x1aa425e80950965 0x178400480790212 0x6fc0be869308f6))) (q (q (w 0x49c0a084f503c2 0x137c29e8736812b 0x2e1c39e86590b2a 0x2d5404a84bf0706) (w 0x5f40b5812709ea 0x78412c86ad037e 0x2d8c23c40958282 0x1a6c02783330ad2)) (q (w 0x1e41de80390c4e 0x42460684908073 0x11ec35684550072 0x95c63c853109d6) (w 0x5f40df813f0632 0x25425e81e109d2 0x96408b86cd0ab6 0x1f5c33d84d08073))))) (q (q (q (q (w 0x15c1fa83de8633 0x11e412481191592 0x1c3498627009e 0x12f423d81e1024e) (w 0xc6202bc11704b2 0x15c03c813f07c2 0x96435681e104ae 0x1b342ad80950072)) (q (w 0xe5c3ac4039822e 0x15e30384cf0e42 0x2561c685951995 0xc663ed81090749) (w 0x13d40e0819f15b1 0x78409380390cf6 0x96418c86ad09a2 0x45c0d784d50ab6))) (q (q (w 0x156c572895f04b6 0x96c0d784d5022e 0x31cc12883ad0d86 0x45e19586b48073) (w 0x9660768b1b15e5 0x2e94475844b04e1 0x16e218cc123024e 0xe6c1bd432b96f2)) (q (w 0x5643f4812886f7 0x4a4099892c87bf 0x1156178834e8897 0xe12248c3a70071) (w 0x66c1ef43858046 0x88c127897b108a 0x1c2c5d687008967 0x135638387050dfe)))) (q (q (q (w 0x15d429ec1271499 0xabc08e455b948e 0x15a60a1833c855f 0x802096c3b10259) (w 0xbd425042018016 0x37e54c80de8943 0x1baa04fc09f086d 0x156c2b94437824e)) (q (w 0x15ce179884c8ab7 0x15ca2f0c1eb0bc9 0x43c34043b5876a 0x109421786428ae7) (w 0x21ac18c87e08bcb 0x1dc5ab46079562 0x18de0978b328c4f 0xa4c41383f10b6d))) (q (q (w 0x39c64446a98576 0x1b5e0f4811c81cf 0xbdc30a836d14dd 0x1744291852116ca) (w 0x1bae03d802c86db 0xe2385cb650c29 0xd342cb478f896e 0x1afc21884db05d6)) (q (w 0x44c34286cd0972 0xb34608434d8072 0x10c426b8251075a 0x1a1436684b90d7e) (w 0x17c21d6c0390226 0x161c28b85150ab2 0x145e36786cd0b0a 0x4a40df8b7f15c5)))))))) (q (q (q (q (q (q (q (w 0x2e040a0825109be 0x12443c786c10d92 0x1f3a128c257038e 0x1b145948b53179a) (w 0x145c0e886b504a2 0x1afc21883ad0d9e 0xd343648ae10972 0xdd43668adf0d0a)) (q (w 0x45408984c50922 0xb244d740398072 0x95e06a869e84a3 0xe21a6c18113c1) (w 0x96e4d8803984b6 0x1e21d6cb290811 0x1340044491958e 0x1204348404d8442))) (q (q (w 0x1344267842b0d3a 0x1f6c25342218802 0x1b0c4e386cc8803 0x22cc2b682e6894f) (w 0x1b0c44f84a70d92 0x145e01c86b6894f 0x1a7c24184a70d79 0xfea253c6c10d86)) (q (w 0xdbc27483d10ba6 0x237c435812910f6 0x133c364838d04d6 0x218435d8265113e) (w 0x1b3c17486bd0906 0x1a7c260800b094e 0x12f436084b90d86 0x1b3c449841f0d0a)))) (q (q (q (w 0x1a1436086c3094e 0x2c25c84bd0982 0x129e3fe889c87f7 0x2c842acc8090251) (w 0x1f0c0e0830f034a 0x2409b81890ffa 0x16d407f87670a1a 0x139c1ec841707a2)) (q (w 0x29d2187c00b10ba 0x147c4ee44a7894e 0x2b222c3ca9b0252 0x37c52b880b0e92) (w 0x161c0948b8102fa 0x2b5c2a6458789ce 0x5f43cb81e50b2a 0x31b417b47498ac6))) (q (q (w 0x2b4c349856b0f16 0x16443d083090626 0x147c0f587c9026e 0x1f2e2bc88c28f1f) (w 0xd842ca8c630b1d 0xfea1b0c3650ac2 0x7040808561806a 0x67c4f087fd0ff6)) (q (w 0x15e457b81a50352 0xff425c89230016 0x12f446183d10b66 0x1b3a1fec2f50982) (w 0x12e40b687cf953e 0x9420e47e18072 0x70c004824b0fdf 0x1ad40f58133187e))))) (q (q (q (q (w 0xf4449182230fc2 0xbcc4718183013e 0xff42b1812913a2 0x12f426082f51186) (w 0x1b0c17486ce8fc3 0xa52174c6850d82 0xba2419c9e10ff6 0x4a4253884d806a)) (q (w 0x1f844fe88c30ac6 0x13040c1809f07fa 0xbd417984b9097a 0x2654471892313a2) (w 0xac32243fd87a2 0x2ee05d841d004a 0x6143168b751455 0x191612186e68c5b))) (q (q (w 0x20fc3228b930d81 0x107431680a90536 0xd405d83170012 0x12f404f82050982) (w 0xe3432046458972 0x1b0c320c4cf03e6 0x13044fe864511ea 0x16f425c899505ea)) (q (w 0x12f41fe83d10b66 0xbcc471809f1246 0x1ab42f8409f93a2 0x1ab63f385f08c8b) (w 0x19045db86450902 0xac001861a8c83 0x2f420e8317004a 0x88c3618641006a)))) (q (q (q (w 0xbcc25c84c1013e 0x238c4ca89d105ea 0xff41e885b30b7a 0x2b7204fc923097a) (w 0x2412e86931522 0x3fc4ca8c8d0282 0x190604f84b9006a 0x28ec283816704e5)) (q (w 0x27c4ca88e30c82 0x191625c811e8c83 0x12f425c899505d1 0xfea320c6411246) (w 0x1fdc0f946e78212 0x265426088f504ee 0x27c25e83fd0972 0x1f8632080391246))) (q (q (w 0x14045478591120d 0x43c03c84f50382 0x1f6c09180350f66 0x6444f444f5820a) (w 0xd43d984f50252 0x1c04b841d0fc2 0x190401c89fd000a 0x274425c84bd0982)) (q (w 0xff41e888e31246 0x13d625c86c3013e 0x190614a80cf1905 0x6142408b930536) (w 0x1b0426086cf0f16 0xf442d985bd01fe 0x13d404f84bd07fa 0x3fe664892311c6)))))) (q (q (q (q (q (w 0xc4c28680270839 0x51c0ab87a0804f 0x1f8641183fa8f67 0x7cc3d985070a3e) (w 0xd447a80270f16 0x13d41118cc901fe 0x238c4ca83fd013e 0x13041e889d11246)) (q (w 0x1f82013c4b9097a 0x105c2868a01026e 0x88c01388bb0f16 0x27740b1803e813f) (w 0x30bc28340ff826e 0x2f1c2b581290a3e 0xbdc2538a0283e7 0x130452a88990252))) (q (q (w 0xff61118027097a 0x16bc184899d0839 0x13d600588e705ee 0x1b423d9c7f10d99) (w 0x1a5c34686990672 0xb144a2468d8d22 0x1a363d9868c8da3 0xbe420b85b30b7a)) (q (w 0x130427a82f10eea 0x89c11180c3097a 0x244c0f982f68f67 0x9c00583fd0f66) (w 0x17d420e409f813e 0x177c13841f38b66 0x88c45281291402 0x191c2ef84b087fb)))) (q (q (q (w 0x104c20b85b30bee 0x27c452812907fa 0x1a3c08e409f8446 0x12e401a85df1046) (w 0x3fc04f878b0252 0x27e25c809f006a 0x3fe4ee816313d1 0x27e25c809f0d85)) (q (w 0xff602c82c10201 0x143409582410d6d 0x814111809f0626 0x17d65508a38813f) (w 0x17d439e897d0e6d 0x196423045f58a1e 0x28e406785f50e6a 0x1c8424084608beb))) (q (q (w 0x2c0c30b47138e26 0x17d438947b38586 0x12f41e08a39019e 0x105c282851b0982) (w 0x17d600587b30b76 0x1f863fd81811015 0x1cc438a871f0e81 0x1ecc2f387e10bea)) (q (w 0x5740948a39019e 0xf0420b85050a1a 0x130404f85bb0b6a 0x9c00584b9097a) (w 0x1ae465486ce813f 0x143c46c8b2e8beb 0x105c282851b0f82 0x12e436184c10b76))))) (q (q (q (q (w 0x143c2f786cc8e3f 0x16f438f84170a0a 0x158238fc5bb0b6a 0x92428647c18972) (w 0x1c7c20b83d90452 0x93427a47e1813e 0x15b42b8856715ba 0x1da43e047e78246)) (q (w 0x185c169819b0342 0x1f0600585d10fce 0x14123f3c5f70a0d 0x9243f341f383e6) (w 0x228c09447f78b66 0x9c3fb85e70f82 0x1f063f085b30e3e 0x185a346c68d0d85))) (q (q (w 0x4a41398571059a 0xcf428382f702ce 0x17443e080270016 0x203a139c7e10b66) (w 0x4a40a3851d0922 0x124428f8c2e8923 0x244c17b856b0c2e 0xbe4405868c8923)) (q (w 0x4dc2828035031a 0x1662282c12302ba 0x51c52b84f50faa 0x9cc24885050252) (w 0x12e425e84c10ba2 0x16cc2de80270016 0x2445858007000a 0x1f843e089fd012e)))) (q (q (q (w 0xfea139c71f013e 0x2140d642cb8596 0xfea042c079037a 0x12460ce81bd8202) (w 0x130400580850382 0x2140d581bc810b 0x2c13881e10596 0x40c3364085828e)) (q (w 0x2142cc805b0202 0x2c25c84bd0982 0x5f4405405b828e 0x16c2b78792810b) (w 0x7cc3f381470a02 0x229448a812905ee 0x24404b82731176 0x27f400280071616))) (q (q (w 0x1c7c3f085b30f82 0x30f202dc027013e 0x23d404bc4c10972 0x51e25c809f897a) (w 0x4a40f9c17d0951 0xdc41b3854884e7 0xdc63fd80ee8597 0xc2c27ac3b5023d)) (q (w 0xd413582f70886 0x158c09480270972 0x13040a383611186 0x89c2dd4501897a) (w 0xed41d2450587b2 0x22ec18584110d86 0x1414004850105ee 0x4a401389e1031a))))))) (q (q (q (q (q (q (w 0x13041b088c30ac6 0x51c25c8035097a 0x105c13584f4831b 0x2e644fe85e70822) (w 0xbdc46185630252 0x1c260814706c2 0x62c25c8035004e 0x6f2185c4bd031a)) (q (w 0xc2c01c81bd85ae 0x1fec005818b008e 0x12e401a8007014e 0x230c2b18027031a) (w 0x51c25e84c106c2 0xe444081bc808f 0x1c05387fb0016 0x158c01384b9006a))) (q (q (w 0x12f426083611186 0x11c2a88049028e 0x12f41744047831a 0x9ac08f41bd8972) (w 0x104420b83b5037a 0x9c17b84b9006a 0xd8446185630252 0xb5e0a384bd0982)) (q (w 0x110c20e815f0f21 0x11c06182d71176 0xc00382f70a56 0x9c25c8035031a) (w 0x230c2b1812900b6 0x12f4260814706c2 0x2f3c563811e808f 0x2e642f3826f04d6)))) (q (q (q (w 0x129c0f580270972 0x230c2b18129008e 0x130425e814706c2 0x2412e8682831b) (w 0xe461f8c8d0972 0x7ac0c681330386 0x230c2b18129008e 0x51c25e84c106c2)) (q (w 0x48c0af87e4808f 0x112c49286b4831b 0x48c01c825f146e 0xc2e260892485af) (w 0x21521d2c4b90d6a 0x92c2dd45018f06 0x57c16b424b8832 0x11c25c84c1031a))) (q (q (w 0xe4023830a831b 0x32b40e142d78972 0x107416b86b50d26 0x9c2d988bb0bf2) (w 0x1a0c00442d7991a 0xe425c86930386 0x1ad401c89248617 0x11c26082610616)) (q (w 0x1dda185cc8d0972 0x14761de85078666 0x1c40c8819d0032 0x6fc56983510012) (w 0x14c401a86930386 0x104420b830b04f6 0x12e425e84c105ae 0x11c02d80270016))))) (q (q (q (q (w 0x14040c68c8d0072 0x1f5c569803485af 0xe4322427b84f6 0x9845d2811e8617) (w 0x9c16b812904f6 0xe425c804700b6 0x2e9a13dc501031a 0x79401a80390972)) (q (w 0x12c07742d78972 0x15be0e385f48a63 0x9ee280803904f6 0x9ea280c059023d) (w 0x5ec0e2424b8496 0x10642dd427b8c36 0xe4019424d849a 0x186e13085e68067))) (q (q (w 0x9242da4645804e 0x92c01986450493 0x1ccc28887368067 0x92412545118902) (w 0x3ba124c0270c36 0x203c0e0810102f6 0x47c544850103c6 0x2492077c039027e)) (q (w 0x3bc35a830b174a 0x2c25e84c10252 0x63401c84b9008e 0x92405380330496) (w 0x24920bdcc8d004e 0x4040d081a90fae 0x3bc35a814b1872 0x5ec09480390a02)))) (q (q (q (w 0x13040198249014e 0x16c013800b0972 0x63464684bd008e 0x164449240338496) (w 0x4fc0cf81990d6a 0x208c16080090efa 0x52a077c1290072 0x3bc0748abf1636)) (q (w 0x12cc2f381290bee 0x93401988770446 0x1304646818d0496 0x16c01384b9097a) (w 0x12044344033808e 0xb9438487010e1e 0x110c199850f169a 0x130425c83bd097a))) (q (q (w 0xd8c208833281df 0xdcc17b80ef1176 0x71c0d181a5077a 0x177c5168bef02e2) (w 0x203c00584b90982 0x6940f1851c8297 0x40c2cc417b8346 0x67c0ce8507077a)) (q (w 0x12c4091817b0952 0x2fa4361418d8246 0xe341de818d0212 0x12a40cf819d0a0e) (w 0x12e4260882502f6 0x5ee09184bd0016 0x1b0c0c6c67b1255 0x10442fb817a8493)))))) (q (q (q (q (q (w 0x52c5cc89fd0bce 0x74011802b06a2 0x5240a68003000a 0x11c02d80270982) (w 0x760918033097a 0x14c20a5c4b91551 0x1304200417b9616 0x92e02384b9097a)) (q (w 0xdbc1c684b90f75 0xcc5cc85e7012e 0x12e425e88f5004e 0x140038078812f) (w 0x40404885ba849b 0x6fc544819b07b2 0x2c0f1805900e2 0x52a0bdc4bd02f6))) (q (q (w 0x5ec0f286c30cf6 0x92c023801d04f6 0x245a185c4c10972 0xc2c0a5838d1932) (w 0x12e4260827b02f6 0x5ee125801d008e 0x29e05380911915 0x5ec01a8097023d)) (q (w 0xe5c389430b8972 0xf0436186c90296 0x13040678b0b13fa 0x179c5d284b9097a) (w 0xc2c01980271732 0x1c6c1cb814a86df 0x40414d86c30d92 0xc2c5d2805906de)))) (q (q (q (w 0x5ec01a86b5014e 0x2e642f3824b012e 0x9c00584b90982 0xff408d40598066) (w 0xadc2484097823e 0x2c25c8097108e 0x25e01380a700b2 0x320a053c4fb0e79)) (q (w 0x33c08dc6c111ea 0x11c25c84c1012e 0x3bc1b14097897a 0xdcc21f82f70a0e) (w 0x1e400c8025077a 0x7840d181e303ca 0xd4425481c5038e 0xd41f0821502f2))) (q (q (w 0x48c00e8059012e 0x9c00584b90982 0xcc25e804700b6 0x760af81288033) (w 0x28cc25140598032 0x25e39887150e82 0x1c843ac80a70a9d 0x1cdc28882a8814f)) (q (w 0x3be1bc83390e76 0x5ee32c8b730cf1 0x19ec05386bd01de 0x1840b58789012e) (w 0x130402c81c3037e 0x6425e804700b6 0x1c6202cc4b9006a 0x2f3c653409782f6))))) (q (q (q (q (w 0x4a4551867503d6 0x25c495838d0732 0x17fc2f740978d7a 0x1d1425183c10cc2) (w 0x24fc287816b1176 0x1d040f587e3037e 0x1cc438a81290e8e 0x9c2608059012e)) (q (w 0xd400c84bd008e 0x7a454340598972 0x4a425c8035014f 0x166282801900b2) (w 0x2341be83030001 0xce40b98c9b01e2 0x1b1c47a83fb0236 0x130465786bd0d82))) (q (q (w 0x36a000c4bd0972 0x1ac0348c9b01e2 0x1af447a83fb0236 0x425c84bd0982) (w 0x1ad435b80018d8a 0x4a4282827d014e 0x11c019801900b2 0x25c0c6406980b6)) (q (w 0x1a435b80010d6a 0x16c01384b90982 0x6401984bd008e 0x12e4361805904fa) (w 0x20ea000c0191452 0x144c3994059913e 0x1bbc15382a50ede 0x122c24685550c1e)))) (q (q (q (w 0x1b3c02c86590902 0x130409486c9029e 0x9ac3814059897a 0x1bc43a1860f0542) (w 0x16409487470e82 0x1b8435a40598972 0x24fc0e381eb03fa 0x16f42f380590252)) (q (w 0xcc00c80011732 0x16c01384c1008e 0xde400986188003 0xc8426387b514ce) (w 0x3643f685ef0be2 0xce423f847d01ae 0xce433084650d72 0x12ac29f824c8027))) (q (q (w 0x2eca00cc1eb0382 0x1be2019c283103a 0x1ad401986890fe2 0x1c0c88019006a) (w 0xf042dd89fd040a 0x1b0436386bd0026 0x12f4260800b0972 0x9c25c81290d86)) (q (w 0x16c0008b990ba2 0x21942b689108027 0x2c5cc85d10026 0x1f5a009c00100b6) (w 0x48c2b682d71166 0x66000805b0016 0xd436183af0d99 0x732019c595071a))))))))) (q (q (q (q (q (q (q (q (w 0xe3436182e3075e 0x105c29583b50b2e 0x16cc17b81290822 0x5b401a829b0c1a) (w 0xcc2b580390d6a 0x12e401380190896 0x2b1c60740478002 0x12e412d405985ee)) (q (w 0xcc2b5812900b2 0x12e400080270896 0x6400e80130032 0x14b409440338026) (w 0x6401985d1130a 0x4013800b0026 0x4a40af80468027 0x185420880190792))) (q (q (w 0x4c2de85b31732 0x4e00080270016 0x22f200cc0391261 0x6435a844b038e) (w 0x1ae200cc1230072 0x1af436086c71766 0x112c0f4811e8067 0x185c2a980330d6a)) (q (w 0x400580190536 0xe425c84bd0982 0x22ca00cc25d0246 0x1662019cb8b10be) (w 0x12e425e84c105a6 0x1b1c6658a68808f 0x18435e86c10d86 0x12f425c801300b3)))) (q (q (q (w 0x70414b40698982 0x2a3c01c84b900d2 0x4c0238617034a 0x6400580330252) (w 0x1d7c2f740198002 0x1b32023c7430e8a 0x1a636486c51612 0x174402d806b8b7a)) (q (w 0x4c00080191732 0x16c0358b988027 0x1ae1b08c968033 0x1c5c3a58761124d) (w 0x1b2443a8684811b 0x1b34361808d012f 0x230c2b3812904ba 0x12e426084bd00d6))) (q (q (w 0x16bc3f78bf8811b 0x97453580c108b2 0x66c1a281290012 0x185c30885490eaa) (w 0x23417883650aca 0x2c25c8019191a 0x4c035805b004e 0x6626084bd0002)) (q (w 0x64457825f0065 0x4e000800b0026 0x2844019841110a1 0x66000800b0ba2) (w 0xa2c1fd8a490069 0x12e42da8615058a 0xce00980010016 0x3a40258b4b11fd))))) (q (q (q (q (w 0xc4157406b8532 0x614004808d826a 0x4c28284bd00d6 0xcc2d784170832) (w 0x1b1a035c4b9006a 0x30636080a78946 0x154c0b580d78d7a 0x1ac16286170522)) (q (w 0xd425380010016 0x130425e80130972 0x282035c0330b5e 0x425e806b020a) (w 0xcc2d780130a0a 0x1a2c43a870880d7 0x28638187050e1a 0x36e2b584f505ed))) (q (q (w 0x1a14364843b124d 0x3be35e86c30d9a 0x36e162861701b6 0x1b0c36280970d99) (w 0x55c0b086ea812f 0x298c06b411b83ce 0x42408d8167012e 0x154c004816b01b6)) (q (w 0xb1430b87b90522 0x2c25c806b07f6 0x12f4000805b004e 0x6400985050982) (w 0xcc2d784170832 0x2b1c19183ba8067 0x1ae2c885970ad6 0x12e401a80bb007d)))) (q (q (q (w 0x12e404b85bb0026 0x12e4035801900b6 0xfe00084c1004e 0x81435b80150d99) (w 0x4c42a85bd0b76 0x59c01f85b30032 0x56019815f02b2 0xce2dd878b0025)) (q (w 0xfe0e0806d0239 0x289204bcbff0141 0x207c34340a1943a 0x1fc437240bb8d2a) (w 0x2ee36180bb0cca 0x6fc01f81350065 0xa2c16282bb0dae 0x4c00a84110b76))) (q (q (w 0xfec01a84b90002 0x4c00084b9058a 0x3a455f862c807f 0xce208803281af) (w 0x104c20a84b9011a 0x215406b8295030a 0x16c28280150822 0x236009803f097a)) (q (w 0x16206bc1230f55 0x4d4016843f0ad6 0x23449c80330062 0x104c20a84b901ae) (w 0x401f8617002a 0x12f400984a70016 0x7ac3ec40318982 0xc422c82f10aea)))))) (q (q (q (q (q (w 0x12e425e84c1094e 0x48c00c8013004e 0x401f8617002a 0x2ec35a40278016) (w 0x8142de8027006a 0x10442dd85b310aa 0x4c02d84b9002a 0x1ecc09440158032)) (q (w 0x9c1118276804f 0x6942544027806a 0xb0c0bc82230c2e 0x5401381290f66) (w 0x16c00080130032 0x922000c00b0972 0x28b40b8801383c6 0x12e425e84c1109a))) (q (q (w 0x42d6870b0252 0x4c09440158016 0x12f42608a2d02e2 0x16b438581290972) (w 0x2b5a009c00b0002 0x6b42ca854d008a 0xd2a00cc1f50ac6 0x6ac022854d06ce)) (q (w 0x1054209802c804f 0x424299807b007a 0xd2c583800905e2 0xa5425e84c100a6) (w 0x282016c4b9006a 0x107406180210112 0x14cc1988a8b064e 0x2e8c2a684430bf6)))) (q (q (q (w 0x64013802d17ba 0x1304273814904e2 0x89c2d88129097a 0xd400a82950446) (w 0x16b400986b50972 0x1b9c49240198002 0x130425e84b90492 0x9c40fa8870804f)) (q (w 0x9c458851b087a 0xd435a801909d2 0x4a425c80150026 0x42d6870b0446) (w 0x2bbc59740138016 0x130400ac6bd0d82 0x5ac0c084e9097a 0x409484df0026))) (q (q (w 0x243478c308027 0xd440781bf0046 0xa2c11384c107f6 0x1c2c25e87db13f6) (w 0xadc160800b0b5a 0x425c81290026 0x16442a085608033 0xa2c27480190b2a)) (q (w 0x16b438581a913f6 0x4c15b82c10016 0x6625c80010252 0x6427382730ac1) (w 0x4c15b82c113f6 0x12e42d682230e16 0x4e00081290016 0xc5c2f38a1f0839))))) (q (q (q (q (w 0xf6417882f50b6e 0x14c004834b15e6 0xadc16087dd157e 0x13040c084e70522) (w 0x2c3d984b9097a 0x409480131472 0x9e25c81768033 0x140c20e844707f5)) (q (w 0x2bcc0d083d9037e 0x5e458d82910012 0x2afc00c84e9004e 0x4a40098a39097a) (w 0x21c425840278002 0xa4455380350fd6 0x146c2dc83190c16 0x5e41d2402d97ce))) (q (q (w 0xb401382c10522 0x4c3d984b90982 0x64274800b0252 0x17e422040278002) (w 0x14840848a5e805b 0x16dc2fd80e907a2 0x28e400584b9118a 0x1ee41a885df09d2)) (q (w 0x6740cf84bd0982 0xc601682b70522 0x107428582c71365 0xc4c3d383fa8067) (w 0xc42d585f70066 0x67c3f58ab1005a 0x177c15b80350522 0x4c51c84b9004e)))) (q (q (q (w 0x400c84e90252 0x10741fc85e6804f 0x6fc1ec85030b6e 0xb040d080e915e6) (w 0x12f40bc8b1b0522 0x28e400587b30002 0x12f425c8027109a 0x2c09480130f66)) (q (w 0x9e000801909d2 0x22e43d382590ac1 0x12f451c84b9004e 0x6427481290026) (w 0x95c35c40138002 0x12f436086cf0033 0x23d461040278026 0x9c084802d8d7a))) (q (q (w 0x9e25c84bd0982 0x1b0a018c4e704e5 0x1072013c4b9004e 0x9dc0668309018e) (w 0x16ac2eb84e905ee 0x18545c585670ae2 0xe401382cd0c2e 0x9e00081290016)) (q (w 0xce5c581a91165 0x6fc27f85910b31 0x13a4169819b0352 0x3140808598807b) (w 0x23fc03683bd0666 0x50c20e80b70012 0xbdc0e084ff0a06 0xf842d585d7087e))))))) (q (q (q (q (q (q (w 0x15b42b88a8f0356 0x130401e86170c2a 0x13a425e84b9006a 0x278c00580010252) (w 0x1b0a01ec1290016 0xf460e802d805a 0x130425e84b9004e 0x68430b88ee807b)) (q (w 0xf40188749034a 0x12e425e84c1006a 0xc600081290016 0xf63678ca10d71) (w 0x200a01fc0270026 0x1aec34286cd0876 0xc401f80330d86 0x9c094800b0972))) (q (q (w 0x1ae46278b2e8063 0x14e35e80458d82 0x16600580331071 0x71c02dc5530129) (w 0x1ee3c686db099e 0x1b3c47a86b90d76 0x12e426086c3011b 0xb202cc4bd00b2)) (q (w 0x15bc349800900e2 0x9ec2d682250c22 0x139c5aa814101da 0xd400584bd0982) (w 0x19a2016c0bd0972 0x28635d86c903ba 0x68434d80c90011 0x16ac075861714d6)))) (q (q (q (w 0x25e44b385670b5a 0x2f401684e9007e 0x9c0188059006a 0x12e425e81290026) (w 0x93a009c0010016 0x4cc5fb88530ee6 0x7a454240278026 0xb540818274805b)) (q (w 0x61c2a186171166 0x9c091800b037e 0x4c0f48b670002 0x12aa018c01302b2) (w 0xfe2ca85970a86 0x24aa02cc43d0889 0x1b0c0f4803f071a 0x1b0c47484bd0972))) (q (q (w 0x7a45b380270062 0x4c25c84bd0982 0x255a013c00109ce 0x174445980590a5a) (w 0x1b240ee8cc08063 0x2de35d80598cd2 0xc6009800b0061 0x1ef205dc027016d)) (q (w 0x150c5d740bd82be 0x23d2061c1eb18ea 0x133c20f841d0ef6 0x12e400584bd09a2) (w 0x1e454680250d86 0x6fc34981c30a8e 0x2a72062c4b90982 0x3140ae80c794c6))))) (q (q (q (q (w 0x4c05d81eb097a 0xe3425c80270002 0x2ec0f580c3007e 0x9e00084e70026) (w 0x2ee25c84bd018d 0x14ac0a5884b073d 0x427380130176 0x185c14d88bc8177)) (q (w 0x2ec0e38a9d0abe 0x2ee25c800b097a 0x2ee05d80310295 0x30e2ca81630b1d) (w 0xd425e852905d1 0xe343ce84b9004e 0xe3449a80130176 0x25a05dc0130176))) (q (q (w 0x427381470062 0x12e401380350d6a 0x59c28540278176 0x13a426f80448063) (w 0x1af425e80270002 0x2a9435a40458982 0x1160138013008a 0x292400ac16b0029)) (q (w 0x4c26f84bd0982 0x25e000802709d2 0x25e04b8c270d69 0x23ec05dc5ad15f5) (w 0x7f461040c5858a 0xfec06287a111ea 0x48c00584bd0d86 0x13a404b878f006a)))) (q (q (q (w 0x12e400980270002 0x9e26086bd008a 0x14c41382bb0175 0x13a43d0878f0d6a) (w 0x137c00584bd0982 0x400981fb0246 0xb3c28c4045804e 0xba40fd879d198a)) (q (w 0x11425c84bd07f6 0x14e013801304d6 0x9420e841f1581 0x16ac43c893d00f2) (w 0x157c4028a630d36 0xe34087800b0982 0xe425c8035007e 0x14c000804509ce))) (q (q (w 0x2a74013801303f6 0x14c01a803f071a 0x12f40fd804509ce 0xe400980010972) (w 0x25dc5bd4001804e 0x4a01fc12309d2 0xfea009c02704d2 0x79c01f4045859e)) (q (w 0x1145c580ee80a7 0x9c00584b90982 0x27a009c0130002 0x625c80130002) (w 0x4e2ea85d90eb5 0x4143ed8b730ae5 0x2c40a86ce804f 0x9c35640458002)))))) (q (q (q (q (q (w 0x17542ec80130e42 0x12f426080450b7a 0x4e66480010972 0xba2013c23b0001) (w 0x107c5de40458bfa 0x4c1328044812f 0x11600084bd0972 0x27e10e82b507c9)) (q (w 0x41404f801906fd 0x11400984bd0002 0x8e416c4013804e 0x12f410e85b707b2) (w 0x18542fa40198002 0x400580190472 0x193437e40198026 0x133c3578057072e))) (q (q (w 0x642de85d90fb6 0x425e84c103e2 0x12e401a80131992 0x12e4009811d038e) (w 0x4c25c811c8033 0x400589ac804f 0x1b400a81c0808b 0x5627486770012)) (q (w 0x12a42a187d711d1 0x409284c1061e 0x11400c80351992 0x2662022c4b9097a) (w 0x5202bc00107b2 0xd425e84c1008a 0x15c01380190972 0xca200ac0010652)))) (q (q (q (w 0x99c000801509be 0x1ec35c40158002 0x8ec00a40198d9e 0xacc37d40158002) (w 0xfea013c7cd0d42 0x17644ed4015802a 0x6647a8018808b 0x12f4260821d0119)) (q (w 0x1140098cc90972 0x15e0058001002a 0x1b64bf83c108c1 0xba401a81871905) (w 0xa4c14880cf00da 0x1aec47a8019057a 0x2c02280570d82 0x46648013002a))) (q (q (w 0x4e26084bd0972 0x185412a82530379 0x4009823b0472 0x2a3c2a840018016) (w 0xbe4206400b8a92 0x5607e82d48027 0x6627388a50015 0xfba02bc1eb179d)) (q (w 0xd5c020406d8baa 0x63c3be404186ee 0x10c4445407b82ca 0x23634286bf047a) (w 0x1b3205dc10d0d75 0xb94383408d811a 0x1c14584870c818b 0x1c32063c2e50e12))))) (q (q (q (q (w 0xe6c3848705134a 0x326384866f0dfa 0x33617f84e1112d 0xa4206bc2c705b1) (w 0x1ea206dc2950136 0x174442840eb8a42 0x3f617f889681df 0x1ae208dc7330e76)) (q (w 0x47e34f86bb0cbe 0x1d8a099c43110dd 0xf1c01c8113047a 0x4d610784b90d7e) (w 0x1b0409a84df18a5 0x1b2c25c86bf096e 0x4d601c86b70d72 0x1b041e3823d081d))) (q (q (w 0x44c25c86bf096e 0x4d459486cb0072 0x12ec25c86bf023e 0x1364506808c826b) (w 0xe426b84b90226 0x60c36284bb0d7a 0x4a40298818811b 0x18444bc8b990aa6)) (q (w 0x1b1c12886b90072 0x121c211891e80a7 0x5bc6418121041a 0xa14143820702ea) (w 0xa6c1668129029e 0x1adc25c86b90d7e 0x1b0436383390072 0x1b3425d86bd096e)))) (q (q (q (w 0x51e5d986b48243 0x12ec35e86c1154a 0x154c36384b70d72 0x9e20a4c4d70c2e) (w 0x4840a481290226 0x1b1c19c80530ba2 0x2d2409a8251011a 0x1b0434f86bd0d72)) (q (w 0xe426b84b70976 0x4dc24e4053823e 0x3ba046c4e715ce 0x7ec2ae411f906e) (w 0x4d627185a28243 0x124c1f684251282 0x186430f864b0c9e 0x119423083370676))) (q (q (w 0x52605680ab078e 0x1854366823912d5 0x168c32185bd0b82 0x25044d184e305f6) (w 0x31fa0a5c5e5078e 0x17a430a824f0472 0x16a411785bd040a 0xd6c17f84e30b46)) (q (w 0x52c176833708be 0x3164310864f0cba 0x1b1c4b3814901b2 0x3c426b84c50bfa) (w 0xf1c25d86bd00a6 0x2ac05484b70d82 0x12e435f8685015a 0x1bcc35a41498072)))))))) (q (q (q (q (q (w 0xd6c1af82f91766 0x1ad44e582de8297 0x81413f820b01da 0x52c24983ed0b4e) (w 0x138430c86c50c96 0x13b414080d918b2 0x14e419c86610eca 0x3c426285fd0292)) (q (w 0xf1c25d86bd00a6 0x1aec36584b70d82 0x2b405580a90072 0x36625c86bf0d0a) (w 0x177417b84ed1295 0x4a44bc8c3b12ce 0xbe4594825f04aa 0x36458a840f0d9a))) (q (q (w 0x1adc34286cb078e 0x135c25b84bb0d82 0x36602984b90d7e 0x16f4076c83d0d99) (w 0x3b2078c9790066 0x103a0a4c5bd0ba2 0x20a4366414b9652 0x233c36286c9023e)) (q (w 0x58626b8183100a 0x584363844b028d 0x524308855302be 0x1adc34280f10252) (w 0x12dc25d86c10d7a 0x36402284b90d7e 0x1d4a06cc4d700a6 0x1cea078c697107a)))) (q (q (q (w 0x3c45d98691107a 0x91409583e10d6a 0x16f41d386170aa6 0x25e4019896705a6) (w 0x3645f884d7096e 0x3c602984b90d7e 0xbba0a3c0ed0d09 0x147c32d88e706a6)) (q (w 0xc741f5850b0b9a 0xf04207840b05f2 0x16f45cc85b709d2 0x814103812b028e) (w 0x8fc2fe8243048a 0x19420a4cbf10b36 0x13a4206852305f2 0x17444288b99083e))) (q (q (w 0x5265f8823f0292 0x135c4598565023d 0x222c2f8874c823f 0x596170870c82c3) (w 0x10c43938b090d31 0x23414d816102ca 0x15941d385bd0c2e 0x2fc425d879f119e)) (q (w 0x12e4094811f0d7e 0x14c08684d7008a 0x157c46387a2811b 0x1c243ff870482c3) (w 0x1a520b2c4311006 0x137c0b2869901fa 0xe9c03485bd1732 0x47c366808d02c2))))) (q (q (q (q (w 0x3c4094823f0292 0x14c08684d7008a 0x60c25c86bf01b2 0x11407881290292) (w 0x1afc06c805309ae 0x83c36540698972 0x1afc06c8bf10486 0x41c35c80690972)) (q (w 0x255c3b2405380a6 0x1b2c594886280d3 0x25a42d1408d8d82 0x1b04365808d078e) (w 0x12dc25d88510b7a 0x12e412f823d0d7e 0x25745fd812904de 0x36626c84d700a6))) (q (q (w 0xbe4364837b0cd1 0x4dc4f481630a16 0x129c44e84eb00c2 0x30a2078c187116a) (w 0x12c14a80fd8536 0x94018404b8d6a 0x13ac09d804b00fe 0x1841be83350aa2)) (q (w 0x12dc02983a701e2 0x142c27540258976 0xc09c89e102ce 0x434025807e821b) (w 0xe9c078802505f2 0x9625b84bb00a6 0xbcc2f180fd0c29 0x12e426b84bb062a)))) (q (q (q (w 0xc609d80308097 0x160c19680890cd5 0x143c0b181690a5e 0xdc26c833280ff) (w 0x19ac17180c8806f 0xde1d980368193 0x44405284d907fd 0x1fc0648037060a)) (q (w 0xa5414d82c50c1a 0x1c3fd804907c6 0x152c4f085510aa6 0x1ad4025803109d6) (w 0x36425d83a701e2 0x14c09480250972 0x1612018c4b709ae 0x42c02f40379442))) (q (q (w 0x314433a404b8112 0x814025867d0ce6 0x7c014877102be 0xc25b84b90976) (w 0x12c3354029871a 0x143c0b181690b06 0xe341cd80290a16 0xd2c2a68553006e)) (q (w 0x13ac26f8139074e 0x12dc25d800313c2 0xbc417a83048053 0x1ad401280310052) (w 0x14c1d3812901e2 0x9606c84b70976 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1990871),(5,1058470170803470504),(8,15089796983700009967634),(9,109407313256470),(10,8154325675624409497772),(11,98531217830747915955060808),(12,9187573052624927801524),(14,12081045676),(18,344405969339222423434117200665960751906929),(19,1135009371148263485),(22,96218610016391),(25,1139547611231649965),(26,15033811097),(27,864753258110517295),(28,1581239),(30,16913006778),(31,70730536107033769406750889),(32,262471399174598938029111967814),(34,1139544311152943261),(35,9150666050929377050720),(37,4564057205539679392541383278542984),(38,9298280512273448853638),(41,16980385978),(43,1121528812326477993),(44,131954281414721),(45,927838287577227345),(46,131955220553820),(51,5132063721736688653471193010454680),(52,5132048864339785288771005840023578),(53,626470506219332373586554446000),(54,1121529913650462901),(55,53332421484570),(61,73450877464594764998754476),(62,604188189569231917139658973359),(66,601709892007974833099011104906),(69,9298276038911934242894),(70,8929260079450310762518),(71,8855365002466603425834),(74,1062962773569052753),(75,119861331075169),(77,981883135527706767),(79,73753441096003036688851100),(80,131954281414705),(81,1139543210835968173),(83,1053901692540149802),(91,16107700368),(93,15100780608),(94,1058448729051619497),(95,7932924208295196278922),(96,1053962166820528170),(97,132506990543017),(98,128655746220080),(99,9150666050927229567024),(101,131947905613841),(102,36574249303445074409611343),(106,1094443435035156509),(107,8043627195683594010775),(108,139104932864172),(109,8043627195683057139855),(111,1058470169796796589),(114,8265105228604384698515),(115,986391134678147211),(117,9335174025712856998109),(118,136347227185177),(119,1139547611231617193),(120,4908937406334996835747127090290767),(125,85218325913682),(126,105565800767535),(127,1040455770481967273),(139,1135039060379025564),(141,614087780763465834304878862415),(144,1085494517749522601),(150,1139547611097399374),(152,10847144907794660253719),(153,8892267458776789426201),(154,13060817284972170494034),(158,623993417178057513059625566343),(163,136349643341911),(165,1035941169832017942),(169,108807751488354105707528262),(173,126455515504777),(184,1085470876840091821),(191,1139543762806513837),(201,98414076256354),(216,129205167054913),(218,1080977169930641450),(232,131951059410991),(234,1842034374364004401),(249,71032878224385271357874344),(252,102815881314472),(256,134156727894237),(257,1080969475564880044),(269,102816485187731),(272,9298140881437774766160),(277,563003285842878489),(279,112434676557185976996888658),(282,133605830926517),(286,117659959230487),(294,113259563843727),(305,9335147007963584495797),(316,136351657074840),(317,8633913992245639692430),(326,76473745663672971553325268),(335,35738087718941),(341,139104933027954),(344,1842040971433844776),(348,128657490829387),(357,129207784546445),(371,139104932995244),(372,1135043460573380760),(390,517972787932479526),(405,9187573055923462873261),(407,1094503917571219657),(414,127008761258150),(420,1058470171944280203),(422,71032730812578761746522250),(428,8560329705974331482318),(429,51132592922694),(434,129207784546474),(436,8634004026300337676359),(438,76473745663676820716421307),(440,8670987648018525937810),(450,1094477526070321287),(456,1837530776011939919),(458,65893172301802461796417558),(467,1843278),(468,1085482423054205080),(469,130302598029450),(470,1035941169899167826),(472,139104932995265),(475,136349643186268),(476,75264598474125007253766312),(479,68725987041360),(481,34759827421229969580310534),(486,9335174031209408209068),(487,102158438020457321854566470),(491,9187577560622870315190),(495,102815881289882),(496,130303873360038),(499,102816082640961),(504,121510397894811),(505,1117024664621293736),(525,1121523314097250473),(534,1117015867252736089),(539,1139543209426722990),(540,1837521980254421017),(548,9187573055923462873301),(550,8966176092743968186543),(551,9335174019114981859481),(554,1053962173196869770),(555,1094478076094660755),(561,8855473083357954695207),(567,8486524694388450672815),(568,8154375214670621786268),(570,1094498968627798197),(588,121510733349021),(589,139103053766856),(590,614090803558139187331616596134),(592,9335147007963584798933),(593,486447589735653418),(594,1139534414541709485),(595,71032730812578761746538665),(596,8486322025807343861928),(597,8597218666330316988586),(598,76473745659151227903459503),(599,71032730812568866141888668),(600,75264192533143952200892568),(601,1094477526070411414),(602,133605831188693),(612,544988887400505424),(617,53332421501005),(618,599233709661055685143686545458),(635,131945757810735),(638,71636972226331059042861204),(651,1581110),(652,9335137998013873062076),(658,76473487328187845711339570),(659,1058470169931014317),(670,9335142475223409205418),(684,1139531664017686696),(685,73148867591322213893497014),(692,1040455772226838663),(703,544997683829080129),(707,5030639291597622239972017665597608),(708,136905372598441),(713,65894353330339971014918343),(732,1121528813870252205),(735,563016481593196636),(740,37783396502000237560561704),(741,309521281802277595749064212552),(751,106115422871725),(752,72846304045474638944657577),(757,8855301932278463569979),(771,41875732788927864769848743848475754641),(773,9187564043223696793773),(775,563013732679901244),(782,33851841631294956146851856),(783,222652312666118),(784,224851335921670),(785,224853617901608),(786,9187564045425672847533),(787,932341891634372743),(788,3187015),(789,3186983),(791,218258695880776),(792,76471679376073006422294545),(793,1139544861915488429),(795,463918594066341913),(796,130305953980587),(797,3099395317538511470598),(798,222656742391880),(799,83571004678233),(800,70729761352793720747688027),(801,224306009833544),(803,8560329705972183711912),(804,186372858675272),(810,563012083009781840),(811,1139539913039290541),(815,4362559517),(816,481935743771099215),(817,9003105606939157643476),(819,8043483056850581823504),(821,1080969473349263407),(824,12953436313),(827,1040428282691068039),(829,1080977169931051089),(839,842269349196734603),(841,96768768655499),(846,9298122867041077305433),(849,7084252354570109820987),(850,1040445325121503367),(851,131955220553816),(852,76473561196225635710099634),(853,8265006121920630620221),(857,1134992874514653275),(872,9335146978822566682758),(873,1139547061408858300),(874,1080959577744744497),(877,563009333223759931),(885,510091144433862215064691474567),(886,7896044216647773003834),(890,72542633163494654481055808),(901,1139544860908806312),(904,73148055830984780174442546),(910,1794126),(917,9335151511563211866289),(932,8892389109301029232813),(938,8707921672960839467182),(942,8966176069101917806726),(943,9150621011627119288416),(946,8929278093848820244506),(947,1094503917638443206),(948,1040432131049119914),(949,138548934877277),(950,131951059804241),(952,100617260703894),(954,9150666051479267770566),(956,1058448728514674830),(957,76473524293741835720483018),(958,1094478076094898346),(959,7583834159),(960,8855419025868775497821),(962,129204092354606),(963,62128917250065),(964,16711516313),(965,1094477525801844870),(966,68723839295536),(970,15772475506),(971,1085496714558021771),(972,12012937238),(973,139104596893867),(974,1139543212648169641),(978,103914385932352),(979,102814874558598),(981,12953419929),(982,136345952133207),(983,136354474958935),(984,517963990765748250),(985,1139531664554606765),(986,213310893555784),(987,1139516821147631770),(991,1062978718233223343),(993,1094504467595583658),(994,1572924),(995,1139547611231748312),(996,1085494517078286505),(997,623994324019996184319509495980),(999,16912957505),(1000,128650578813027),(1001,1089999768120098866),(1003,9150670557827942449320),(1004,132505715417264),(1005,1135030266030686301),(1006,129206173802669),(1007,4362461201),(1009,9298244509318241452204),(1010,9298244509314483323049),(1012,12550840474),(1013,98967926169768),(1014,139104395559032),(1017,138555109056627),(1018,132505379938511),(1020,3800470679781707800623),(1021,129207784136843),(1022,129207784038539),(1023,66528037625944),(1024,1837521980254511180),(1025,1139531660124684353),(1027,517967838720778295),(1028,139102986346675),(1030,1139514067938713688),(1031,103915594293390),(1032,96218677321870),(1033,995415378242396298),(1035,517946946456313882),(1037,139102986403949),(1040,626471110792823555704424341674),(1042,1085495065290580110),(1043,1139544860908855483),(1045,1089974476467519658),(1046,563012083009683516),(1047,563012083009585200),(1048,981847946591658054),(1049,71032730812578761813745834),(1050,9150670557827942711496),(1052,136352328163480),(1056,8965662612559271223334),(1057,1094477526070509718),(1058,1094477526070542490),(1059,869297544030929050),(1060,1139543212648243404),(1061,1573053),(1063,53332488675353),(1064,136905573990569),(1066,1094498968359362743),(1067,68727597850712),(1068,10470006849),(1069,27506161805062804009533446),(1070,1099011915513651410),(1075,544983388365709337),(1077,1121528813870252208),(1078,132502963167313),(1079,1085481867526471745),(1081,134702725243050),(1083,1099011914909311159),(1085,9187564045424129376432),(1086,16711688364),(1087,1116978476005154903),(1089,8389140539),(1090,1085494518957400233),(1091,66526963687497),(1092,14831853656),(1093,463919145969901590),(1094,68725987016733),(1095,8670987639222433071242),(1096,66498779342142890883367052),(1097,68725987041368),(1098,65893393987035604089716874),(1101,837765199746654355),(1102,1058448728514699406),(1103,62128917282895),(1104,76473487305652255388516522),(1106,136904701657257),(1107,139104395591853),(1108,136900741759129),(1109,73450914556265487358607560),(1110,8560329705974331457736),(1112,1121530463808970968),(1115,1121530463203893340),(1119,132506990682288),(1120,1139544312226996437),(1121,8707921672962785788108),(1125,132503232192657),(1126,981847946591658006),(1128,8523413692131522830515),(1129,1121528814205984976),(1130,436896997308817433),(1131,1080943082386087984),(1133,436892599530430478),(1134,4243215057748434214934),(1136,4746598883509989897574609851596936),(1137,133605831123122),(1138,9298244509318174605513),(1142,1450049),(1144,131954281783343),(1145,8965964399369407144070),(1146,138553499271261),(1147,1139540462862344379),(1148,98414076256338),(1150,76171292834334579537576138),(1151,792729753094414482),(1152,225331384385924658206408327174),(1153,134697892724818),(1154,76473745650166570851860680),(1156,75264524642109967228846280),(1157,1139543212648267957),(1158,131957099831405),(1159,139103053611165),(1163,1080987069696835665),(1164,132506990485680),(1165,1085495067505336465),(1166,76171477315286115515269330),(1168,1094504467595583690),(1171,62128917250127),(1172,83571004833879),(1174,8633913992795529773222),(1179,1139544311555645621),(1180,846779546028187787),(1184,4243215057748501389391),(1185,1085496717980573866),(1186,8965964399368870273158),(1190,75264524642109967430238414),(1191,136903761952921),(1192,9298280542513911234761),(1194,136901278662809),(1196,1139539913106481325),(1197,1139544860908806325),(1198,1139547609687875765),(1200,8929070911221921120426),(1203,1139539913106366621),(1206,136905372827817),(1212,139104597278893),(1215,1121529911972421813),(1217,1139544862318100653),(1219,1058462474557808840),(1220,16711655593),(1221,1085496716772614289),(1222,1008927827197239452),(1225,1121529913046376658),(1229,66526963753040),(1231,626472622208523650349258932396),(1232,517963990832963606),(1233,517963990832963654),(1237,1139547609687883957),(1238,139104597278901),(1245,74962367014719950362837190),(1246,53332220174353),(1247,1058448728716075162),(1249,1094503917571096746),(1252,123709890822301),(1254,102816485294234),(1255,9335169514413695025309),(1256,133605831155925),(1257,9298240005709620797519),(1258,1094503917571219669),(1259,1085463729074946190),(1260,8486322025257252274310),(1262,1044962122311000233),(1263,1094478076094881962),(1264,8670987648019868237962),(1268,1040428282691272873),(1269,103366643761299),(1272,1103511113872875695),(1273,124258908258418),(1275,9150670557827942441133),(1276,8265082710607321956496),(1278,8966135548799832473746),(1280,8523413684433464967302),(1282,1040450824424702118),(1284,4280162589091381600311),(1285,63225878470694),(1287,127008760782983),(1288,1139547611231699154),(1293,12886179965),(1294,113259361722383),(1297,463918595744325646),(1299,9298140903428007329856),(1301,846779546095444138),(1303,6936818043812968784040),(1304,9335169527061367193780),(1306,824256600088977543),(1308,102816283992218),(1310,8523413693231168536710),(1311,1094503917571063974),(1312,8486466149785069477952),(1313,1094503917638443174),(1314,12550840490),(1316,11745444009),(1319,995415378779332754),(1320,1008925627905581208),(1321,9335169526511208620205),(1322,1139539913509134509),(1323,1139539913509036205),(1325,1085495068646342832),(1326,100617462005910),(1330,74962256293718159898493070),(1332,481935193277063182),(1334,8929070911221920907410),(1335,1139547611231781052),(1336,9335151511563211866284),(1337,626471413208682846405227020459),(1338,71032730812578761746538634),(1339,1058470170803527855),(1340,129205167055017),(1343,123709286932626),(1344,1040445325188653191),(1345,1040455770549117063),(1346,792729753027223687),(1347,6899893028269067485329),(1350,96768768532615),(1351,130304208887976),(1353,132503232192687),(1355,436896997912551441),(1357,1085496717980590253),(1359,12483272769),(1361,9298140877039728304144),(1363,1008923428546789520),(1365,4464621031976145002543),(1368,1121528814205984944),(1372,1117013113775595599),(1374,53332421509149),(1375,119857237680263),(1376,15033106512),(1378,481935743771074586),(1379,132505379938449),(1380,9298276039463032750258),(1381,517972787999858726),(1382,128106460790951),(1383,117657945514073),(1384,76171477148609492753850455),(1386,623996742093032377854448730280),(1390,9150666051479267508390),(1394,1695834),(1396,1103480874954039442),(1398,76171182140359338062487722),(1399,481939042305957930),(1400,1058449279075877039),(1402,1058442681200779430),(1403,138554573168781),(1404,62871780364736984255660168),(1405,8633923006042299809964),(1406,8892389116999019921579),(1407,1139543211641249949),(1408,1794144),(1410,842273747646120104),(1413,133605830647955),(1414,1085463728873414795),(1415,1053939631262097546),(1416,279803768429039432424491483185),(1417,8080516175280025903165),(1420,626472622319213125292392939692),(1424,9298240006267967250602),(1426,8389369885),(1427,8080516174183870578843),(1428,126457662332999),(1430,136345952157783),(1431,16309346410),(1432,15503081578),(1433,47832447107097),(1434,63225878470678),(1435,16711606444),(1436,1139513522210095258),(1437,846779546028318867),(1438,136349643120727),(1440,1139543212715114672),(1441,8486484121854260568154),(1452,1824026575072108616),(1453,98967926202513),(1454,1837537373954220104),(1459,1058442681200550027),(1460,8523413693231168536719),(1461,72846451650961772264423600),(1462,623997044324487282614945054891),(1463,76471457997153916479946886),(1464,8966135553199758000274),(1467,91812912316438),(1471,4612194984015730270287),(1473,9335137998015349260457),(1474,9298167937122211668057),(1477,1139547611231649980),(1481,563013731606028348),(1483,9335174031210683621558),(1484,9003105606937009897652),(1486,1139543212648169648),(1487,73450914551752541345202310),(1488,1062978718233125037),(1489,129206173704365),(1492,941366133386502310),(1494,4243233078744281964594),(1498,138553095626845),(1499,9298276025712023183453),(1500,138544975405144),(1501,522480784801194034),(1503,134154512908402),(1505,563016480385097815),(1506,136353804386393),(1507,1139543211641364653),(1508,130304678666394),(1509,932341891634348167),(1510,3288653839),(1512,932356183070220359),(1513,517964540790104090),(1514,224858517020712),(1515,4612064362582361251880),(1516,4612122918723365904424),(1517,9664208943),(1520,16913006748),(1521,9187573052623585460403),(1522,9150566911255912357917),(1525,436896997912944662),(1527,842269349196734606),(1529,1085496717980688557),(1534,53198086258413181485195356),(1535,16106659887),(1537,12282331289),(1538,136347227267159),(1541,1008885487811174447),(1542,131947905613903),(1545,4464575989931483717654),(1546,1548353),(1549,119857236893723),(1551,16911966267),(1558,139104932995217),(1561,16711360566),(1563,134702188298408),(1565,139101979648157),(1568,9335174031210683146397),(1569,864753254016565286),(1570,737358),(1572,103916399558813),(1574,8486339991271142645818),(1577,4243192539750297198647),(1578,1099011914909302966),(1580,1824007880823758854),(1582,990912328102002771),(1583,74962367014719950362878150),(1586,8634058124475004321851),(1587,1035941169832001550),(1588,4243233079294842822703),(1591,102262299353126),(1592,1053905541703458854),(1597,1134992877668802639),(1600,8486466157489234174016),(1609,91816938922039),(1610,69520134529876093897367686),(1621,97315168198715),(1625,15034196056),(1632,1572912),(1633,1573041),(1634,1139543212648112304),(1635,1085494517279613073),(1637,131955220553809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad401280fd1141 0xe9c26b812901e2 0x1b2425d84b700a6 0xe415d88a0804b) (w 0x9602984d7004a 0x7c0b1838d0095 0x22b45b48a3d006e 0x7e25c84bb0eea)) (q (w 0x1b34014caab0d89 0x310c095801f0d76 0xbcc36484bb011e 0x154c2b285430bc6) (w 0x1ad40c586170c2a 0xe9c26b812901e2 0x364012816b00a6 0x1ad447884bb096e))) (q (q (w 0x14c1d3812901e2 0x6d200fc4bb096e 0x5ac00f86b5022a 0x12ec09480f1004a) (w 0x7e1d384b700a6 0x7c15f823b0c29 0x1d3a00fc05309ae 0x1cd2012c7370946)) (q (w 0x1c8c39c811b1686 0x14dc4568025014e 0x21cc09282f102d6 0x18544cf85530aea) (w 0x14c42584ed0c2e 0x3641d3801f09ae 0x9625d84b9096e 0x202459c80cf00d1)))) (q (q (q (w 0x156c4cf82f105ea 0xe447b82bb0d7e 0x12dc25d801f004a 0x12e406c805309ae) (w 0x33c3b286be803f 0x12dc02984bb0526 0x2eec3a840258972 0xc636084a30e52)) (q (w 0x5ac4b088850fa5 0x156440487110062 0x14c25d8025040a 0x16f430b855309da) (w 0x7c25b84d70c2a 0x2f3418640258972 0xde15d884a8063 0x30a012c053004a))) (q (q (w 0x157c485812909b6 0x7e26b801f004a 0x24a2012c03700a5 0x16f406c86cd0226) (w 0x9430a84b90d7e 0xa4364403789ae 0x1dc2014c6cd165e 0x1ad2025c22301ae)) (q (w 0x14e42af81870052 0x185c2a980370d76 0x14c06c801f004a 0x16b4419402989ae) (w 0x12ec01480378522 0x9430a8053096e 0x1192014c01f09ae 0xce42f882430806))))) (q (q (q (q (w 0x1afc36086cd0d6e 0x12dc1d3805f8d8e 0x33c14882050972 0x9430a85bd052a) (w 0x14c06c802909ae 0x154c25b80c080d3 0xa426b8617074e 0x1a6012806902d6)) (q (w 0x12c479815f1519 0x1a4111877100f6 0x18542ec81290052 0x135c25b801f004a) (w 0x88c292401f80a6 0x14c00f87b3040a 0x2e2c02f402589ae 0x129425b84b90ab6))) (q (q (w 0x2f1c1d389790b7a 0x33c3d9820512b2 0x135c16186171792 0x7e0128053003e) (w 0x1cd439180cd0e65 0x8ec4d640258e76 0x12e2cd89508053 0x14e1aa835d0a75)) (q (w 0x17e558836b10d5 0xd2034c3cd1715 0x29041be407b8952 0x2963c589be80ff) (w 0x1fa034c03300d1 0x1fe38087070672 0x2bbc02183030c75 0x14c18d83cb078a)))) (q (q (q (w 0x19842708ac506fa 0x277a021c33914d2 0xcbc17b4053856a 0x120426440a793aa) (w 0x30e01c86ba8183 0x1b1a064cb0f11c1 0x1b1436080cd975a 0x93c0b38b0481af)) (q (w 0x3c636a82e481b3 0x2dc404e80990965 0x325204cc22310aa 0x1b6a07ec00300ea) (w 0x4363c684cf0afa 0x446507814314c9 0x1ffa08dc4290afd 0xfa4301411f8852))) (q (q (w 0xac432185c70be2 0x4e62c1851505be 0x4d209dcaed0a95 0x187c42d864f0b86) (w 0x2dc209ac33b0672 0x2c8457841498432 0x190a0b0c1870276 0x1334268847d0726)) (q (w 0xb920b2c4d30872 0x61c52241698396 0x5be662851882db 0x5ce091815d1259) (w 0x15420bac47b1005 0xd620bbc1c1070e 0x2db20bdc5b90a36 0x5bc5ce41838a36)))))) (q (q (q (q (q (w 0x62e218880282df 0x165a0c6c51f0251 0x3ac3e3417382e6 0x13845bf40eb80d2) (w 0x68e51f86ca833b 0x6b623e847f0f69 0x2be20decb1914e1 0x1f2463341cd8076)) (q (w 0x296c1c687f500d6 0x175c13b81670b2e 0x435f86a90476 0x1842ef887d0072) (w 0x1ae15d8a2b051e 0x16f443e80ed0d7d 0x177c578806b14e2 0x1ae00086850576))) (q (q (w 0x1edc10282430d6d 0x401c823d00d6 0x4a42ec86a880d7 0x3b61ef8159051e) (w 0x4076806b0385 0x1ae15d85df1456 0x3b61f885af104d 0x1ae2ef87ab00d5)) (q (w 0x4a402985d914e5 0x1ac0f781e703c2 0x18c4361406b8576 0x7b400f86690d92) (w 0x165a0eec1c703de 0x7d60b381591752 0x46455f83a90399 0xa407c898d0756)))) (q (q (q (w 0x12fc0fa81290fd2 0x6f40c286d30f56 0xe4256882b030e 0x12ec15d806b03ba) (w 0xa423584c2830b 0x29b2014c01f0fd2 0x130c08c824d01c6 0x5642cb81c3010e)) (q (w 0x7c014812902ce 0x1eac0c381bd030a 0xe40ee84ad1056 0x14f2014c06b0576) (w 0xe4035802902f2 0x1a1442786c28053 0x9b447b847b0d7e 0x14f4093819f1462))) (q (q (w 0x3ea035c2bb0072 0x23e43db408788f6 0x125436083c7010e 0x67c2de88f700d6) (w 0x1afc365853d0f36 0x174413c406b8072 0x51a043c0390f36 0x3ee35f85bd0ba2)) (q (w 0x19c50880eb09d1 0xf7401c84dd01f6 0x21c15d89eb0942 0x2e2c13c406780d6) (w 0x19c07dc2bb0072 0x11c4410406780d6 0x3ec24a80f900ce 0xaec04388470522))))) (q (q (q (q (w 0xec413c406780d6 0x19e01c811300ce 0x19c35f8c050d85 0x32c33440fb84da) (w 0x260c36184290197 0xaec35f80fb0b7a 0x9b4366810f00ce 0x26c01d8bfc81f7)) (q (w 0x11ec175898d157e 0x3e408c8a6f0356 0x48c09382771716 0x21c1488067108e) (w 0xe415d806b01f6 0x125c1b688b68077 0x18cc274847b0076 0x2e2c0768a110ba2))) (q (q (w 0x211c091812704ee 0x1ac07d80870522 0x19c36180390576 0x1b12033c87d0077) (w 0x1ad434286b70c6e 0x1ae01c80290d7e 0x21e2ec821d0d51 0x26e34c80af0dc5)) (q (w 0x2e0c076c79915f5 0x150c009850881f7 0x3b4521882b0da6 0xe415d815902ce) (w 0x1b0425f86a68027 0x21c36586c31342 0x10b411e80130252 0x19c0358517022a)))) (q (q (q (w 0xec01c86bf0052 0x8f40098129086e 0xa435f8115085a 0x1ac01c80670076) (w 0x273c46640138a2e 0x4c01486bf0232 0x21c3658067085a 0x4a40fd80fa810f)) (q (w 0xec01482bb010e 0xe411e806b0a2e 0x32c361403b803e 0x19c00f842d0026) (w 0x4e01486710076 0xf0426f85a113e5 0xa8c10582848053 0x19e1e0840a8077))) (q (q (w 0x1b2a035c0010d95 0x2b2436540879732 0x3b62dc83b88197 0x70207dc01f17c1) (w 0x1ff43ba88c30b16 0x2417982f50312 0x161c11b821f0cc6 0x2e7c566813709ce)) (q (w 0x317c3e541158002 0x2fcc0c6414789ce 0x6273800108ea 0x61601a80730985) (w 0x3ea0c6c12b04f5 0xdc0dec2c1056e 0xde25b84bb0302 0x73624285570c05))))))) (q (q (q (q (q (q (w 0x77648e85db10b9 0x1b2a0fac1e515e9 0x139c03641fb8f86 0x7f621d880c80db) (w 0x1b2a103c63f0d99 0x87c365420d843a 0x8662ea86ca842b 0x1b2a10ec5d90d95)) (q (w 0x139c365421f8b66 0x9263c586ca847f 0x1b2a125c59b09d9 0xf4436542518b56) (w 0x95e1e986ca84a7 0x1b2a12cc3d50d95 0xf64365425b87b6 0x88e11186ca84d3))) (q (q (w 0x1b2a138c5d30d95 0x8943654227844e 0x9ce2cd84ea844b 0x1b2a13ac8430d95) (w 0x11243654277923a 0x9ee3b386ca84f3 0x1b2a13fc4b50d95 0x2304365428191c6)) (q (w 0xa1e49086ca8507 0x1b2a14bc77b0d95 0x26ec36542998cc6 0xa964e886ca8547) (w 0x1b2a153c3d70d95 0x115c36542a991fa 0xace45586ca855f 0x1b2a15bc8770d95)))) (q (q (q (w 0x25fc36542bb8efa 0xb1e4fe86ca858b 0x1b2a166c9370d95 0x2e5c36542cf96e2) (w 0xb564e186ca85a7 0x1b2a16bc59b12c1 0x8d436542d998aa 0x98e13186ca846b)) (q (w 0x5fa16fc85d0d95 0x2c2c365417f8b36 0xbae4a286ca85c7 0x1b2a176c8f30d95) (w 0x210436542ef9882 0x35606a86ca8607 0x22a182cbe30d95 0x2114365408b8b36))) (q (q (w 0xc3e3ae86ca8617 0x1b2a146c28d0d95 0x1f1c36543179422 0xc7623a86ca8633) (w 0x1b2a194c44d0d95 0x166c3b2407d80fa 0xcbe30386ca865b 0x1b2a199c59b09a9)) (q (w 0xcac36542018402 0xcde25986ca8657 0x14f219cc3850d95 0x264c365433b8b36) (w 0xce01986ca868b 0x1b2a042c0850d95 0x6436543518da2 0x11602286ca8033))))) (q (q (q (q (w 0x1b2a04fc09f0d95 0x166c04640ef81de 0x14e02986ca811b 0x1b2a0a4c1490d95) (w 0x1a436540a7814e 0x29605286ca80d3 0x1b2a04cc0990d95 0x3ac3654353973e)) (q (w 0x3b607686ca81d7 0x1b2a08ac1150d95 0x43654147828e 0xde01b86ca8003) (w 0x1b2a0eec1dd0d95 0x17ac37b406d80da 0xd5e5f2874486ab 0x11921aec1230fc9))) (q (q (w 0xa84302435f8782 0xd8e1d08b1086c3 0x1344266829d08fa 0x222a1b3c2e505c2) (w 0x8145df436d847a 0xdce0b0864686df 0x1ac21bbc23f02c1 0xd5e267899b06ae)) (q (w 0xde609181790951 0x9021bdc39d0995 0xc62098c2430262 0xc94502437d8a42) (w 0x24e04989f2864b 0x5a1b7c5bd06dd 0x215c39d4017878e 0xdfe05789a10e7a)))) (q (q (q (w 0x17e228805f05ed 0x70c0c3824b16d1 0x302c3814385837e 0x21ac553805e8737) (w 0x8ec094405f8fb2 0x7ac0f288b1073f 0xe965db87448743 0x12e484894d0095)) (q (w 0xea601386a30e1d 0x1d6a1d5c48917a5 0x266c38643af970a 0x9c37443b38e06) (w 0x41434f40278752 0xed62368a4e8753 0xcfe17a833f07b9 0xb621aec35d15a9))) (q (q (w 0x72c5eb42d989d2 0x143c28586c48397 0x17cc09582f909e6 0x2cf43428b3310ce) (w 0x21f21dcc5e90d7e 0xef635c83bb8bbe 0xa4426f87f30325 0x1b1c3c2816100a6)) (q (w 0x1b240d786cf105e 0x19a431886b9056a 0x784364876d0252 0x71c0f781e703da) (w 0x14e1de86c30d72 0x12f435f8bd51001 0xb94334848d03ae 0xe6426884cf0d86)))))) (q (q (q (q (q (w 0x116c25b8c450d86 0x79417386cf0cd2 0x64e0f881ef0d76 0x25743678b1305c1) (w 0x1fa4593846b051e 0x78613e83bd0d76 0x2f4c23083c10589 0x7b6067835e83cf)) (q (w 0xae40f6832d0589 0x116c06784bb0d7a 0x11ec4ae88f483db 0x116c06781e703da) (w 0x27a457e89dc83cf 0x312457841ef8a3e 0x71c14d816e851f 0x4a215ac2e505c2))) (q (q (w 0x61c1668a5501fe 0x2e8207fc23f06ee 0x7ac0e142cd8ac6 0x30dc01b822886bf) (w 0x44474037846e 0xbcc17a82a30696 0x1ac16780370532 0x9ec0ae823f0976)) (q (w 0x140d18143028a 0xdc16742298006 0x8fc11482a70972 0x514002827b02ba) (w 0xc1408a40378346 0x45611f82c7059e 0x1b41408b6b028d 0x278409481bb042a)))) (q (q (q (w 0xca408a8007010a 0x1ac26d84bb003e 0x9ec0ae823f1402 0x402036c0370346) (w 0x1d5411282e30126 0x204c2a280090596 0x26444789e10696 0xed4448408580d6)) (q (w 0x41c574409394fe 0x14842f341158202 0x87c08a827f1392 0x1544a1813b0126) (w 0x52400581290092 0x3ec04280070ff6 0x8fc03584bb003e 0xe401b827b02ba))) (q (q (w 0xde0d1806d0282 0x12611f836511a1 0x9dc45280ed06e5 0xf7402482c7003e) (w 0xc241a58007059e 0xbdc1838323064e 0x8fc1b280a705aa 0x40407d4049806e)) (q (w 0xadc57b803906e2 0x4ec12c830507ea 0x9e41a2827101d6 0xa041b280a703f6) (w 0x1b611f804904fe 0xac00483470565 0x15e40918add0a6e 0xc18a4085847e))))) (q (q (q (q (w 0xb5412984bb0696 0x124179803706ca 0x1ac18a4093847e 0x7ec4a184bb027a) (w 0x124179803706ca 0x1b404981dd047e 0x24c03580848127 0xdc1b282d503f6)) (q (w 0x1b411f804905e6 0x1c25d834a8093 0x8fc1b282d50092 0xc1c4c34049803e) (w 0xa642fb82b280db 0x22042c23f0972 0x9dc2c9831304d2 0x1b446182f1010a))) (q (q (w 0x15400f8037047e 0x230a036c049050e 0x8fc03682f50976 0x40e1888e80db) (w 0xc507802b0b16 0xdc03583150566 0xbd415484bb05e6 0x1240368545003e)) (q (w 0x1ac2c94001847e 0x7c01b808504ee 0x26444d402b8002 0x6ec61b8647059e) (w 0xaa452d829902ae 0xbc419e83270612 0x151400f8037047e 0x4024806d033e)))) (q (q (q (w 0x425d802a8003 0xae17180e88003 0xd7a013c0270f89 0x2b1c2ca4037826e) (w 0x1b603584c28093 0xeda042c0f70575 0x48c0f9409388f6 0x1d1c17586aa81d7)) (q (w 0xf040a541018536 0x456121820513e6 0x136c0858589016d 0x130a09dc26b01f6) (w 0xfdc48285890702 0x2944285832508a6 0x4ec0ac816701de 0xa3209ec06b04de))) (q (q (w 0x13a20a3c06b054a 0x4f60778147027a 0x118c371809b0489 0x1aec03586bf0efe) (w 0x184c00a86108137 0x1ad45248a790a86 0x2124053825f0136 0xaac5288147027a)) (q (w 0x48c092806b01de 0x56135813b04de 0x1b3c09d80970d85 0x543674097802a) (w 0x29e1b3870e8137 0x3be2c4836b12d9 0x1bec3ac869d014d 0x220c37840a78e8e)))))))) (q (q (q (q (q (q (q (w 0x29c449813d8e06 0xa845c9414780d6 0x1afc376842b0d16 0x1ac0538147027a) (w 0x4f61df813c814f 0x4f43a3869d09a1 0x1ac0538589071a 0x2292053c8510b7a)) (q (w 0x8ac35f413d847e 0x734400414780d6 0x1a642668b930562 0x16f40a781470d16) (w 0x120403586bf10a2 0x16241c68220828f 0x25c03586bf028e 0x26c137826b002a))) (q (q (w 0xe6c35a41478d82 0x25b4563857714f2 0x3be091858901de 0x4040e38a85016d) (w 0x29e43a0860f05ca 0x3bc3a1877f0d6a 0x29c04d81470e06 0x25c42885bd04e2)) (q (w 0x9bc09d826b002a 0x15fc38740158d82 0x289a04bc747075e 0x1afc0d887030852) (w 0x25c3ac409b8d9a 0x25e35f84291126 0x4040e38bcb0e29 0x19542e383910256)))) (q (q (q (w 0x2f5418182e105ca 0x1cfc3af8741008e 0x1d1c36e87030e86 0x1ac04d814f012e) (w 0xe742e54047802a 0xefc4498555063e 0x1d141d287530eae 0x5404d80470eb6)) (q (w 0x1ac04b404780d6 0x20bc1d74097802a 0x13141d18787018a 0x4e4214837a8137) (w 0x1a0433f8aa30aaa 0x30204dc09b0cf2 0x1c04387866f0746 0x1ac35f809b0e1a))) (q (q (w 0x22741c384a68137 0xc7453b80df0252 0x5a431140a780d6 0x87416f40c182ca) (w 0x320437a40df83ba 0x79419a82e50dfa 0x12fc07581c71746 0x227c0088b5c81df)) (q (w 0x2a7a080c6c91996 0x1b3c0808a9306f2 0x40621384050162 0x1afc08084e90229) (w 0x1ac13384c5006a 0x4560bc83e68203 0x1aec62281010d6d 0xd436080ef097e))))) (q (q (q (q (w 0xc5a080c06b098a 0x13a4080806908ce 0x131401a86c101de 0x3be3c4841f00d6) (w 0x2442a584fd004d 0x924004817d0a4e 0xbdc4f98569186e 0x11a4239847704e2)) (q (w 0x6415383490686 0x275a00cc2d3047e 0x5f43a482cd070e 0xbdc1388bbe8123) (w 0x1f5c48c8273044a 0x11cc0a0813f0012 0x7d40f280910686 0x48c3cb82cd1536))) (q (q (w 0x266c36640918ac6 0x311455c8b008203 0x794051413988b6 0x28e13782670252) (w 0x2c020a3c76b099d 0x1aea0a4c71d18f6 0x1adc311803903a6 0x30ca0a5c20f0416)) (q (w 0xbc007814b048e 0x18840418081001a 0x1a406880d301e6 0xa22006c6b908f6) (w 0x52c3118285032a 0x1b240bf86ba801f 0x53c0ed81d70252 0x205c28b400f801e)))) (q (q (q (w 0x20c14f80f50d76 0x99c006803b001e 0x3635c847b00d2 0x84c01d85cf0b4d) (w 0x19431083c301a2 0x18f432e800d00c6 0x123c35c86691002 0x108423d80690d3e)) (q (w 0x1344267841f084e 0x17a458084bd0d7e 0x5242fe871d0272 0xe34051867a801b) (w 0xd425f8149001a 0x3609c8b01096e 0x1a12007c4b70232 0xbe3618c45152e))) (q (q (w 0x12fc6658c2d0d9d 0x18e087800e8077 0x3745b74065820a 0xc2a003c007000a) (w 0xdbc1214081810a 0x1ac18e40838be2 0xfe092803e80d7 0x1b0a042cb5b150d)) (q (w 0xd6c40040a3828e 0x4605884050022 0x17c4121859f0815 0x42c50e40b1815e) (w 0x1aec00f87ce81a3 0x42c33440d38072 0x1b3c01c87df1436 0xe1206ec01f0186)))))) (q (q (q (q (q (w 0x12ec06e86b511da 0x30c0a280d30972 0x30c4768a8c81bb 0x374069814504ea) (w 0x20e443580f081e7 0x3cc0c78b0f0192 0x4040801b0172 0x37413a833901f6)) (q (w 0xc01c81450186 0x6e06984db096e 0x264046c08d0d7d 0x2a404640b989d2) (w 0xbcc53f8bbe811b 0x57c3f588350476 0x32626d80390406 0x3242ca810b0369))) (q (q (w 0x5ac0c08543166e 0x88c04c80fb0102 0xe405480b9011a 0x12e426d84b7000a) (w 0x12ec00d81af01a6 0x310c2ca86c88173 0x5ac2a181b3038e 0x3ec040812b09d2)) (q (w 0x12dc01c82750132 0x6c06984b909b6 0x42c04740818172 0x57c2cb808f822e) (w 0xe412780d9160a 0x6bc06984db003e 0x3260b584bb0172 0x6e4068c0d101d1)))) (q (q (q (w 0x5ac064812b07be 0x34c002800313c2 0x6c25b808104e6 0x2ffc19940c98976) (w 0x1dc4102835d01b3 0x3240c781f902be 0x34c00f80030072 0x6c25c80b9035e)) (q (w 0xcca064c4b70102 0x2e4127820505ca 0x12dc04084b90072 0x40c37540dd8036) (w 0x14d407483270662 0xc2ca85971792 0x12ec26d84b7000a 0x13dc06e40f18246))) (q (q (w 0x20e40d780d301e2 0x81401c83330192 0x12dc04080b9049e 0xccc476801b0972) (w 0x2e401c824f040a 0x6c25b84b90102 0x3c608580e881bb 0x6840db80d10529)) (q (w 0x1400181c7161e 0x12ec25b81af01a6 0x42c0d3889481a3 0x5ac50e80f38112) (w 0x1400181b3036e 0x12ec25b80d309b6 0x13dc0d588be81eb 0x136c50e86bb0112))))) (q (q (q (q (w 0xc07940898976 0x34c26d84b7000a 0x165c2878c7081e7 0x6e40b580f30cd6) (w 0x8c06880f50112 0x1b1406e812b02b6 0x2040d784db0072 0x3241a680c90036)) (q (w 0x34c25d84b70006 0x22600d808104e6 0x2c3c0cf8595011d 0x136c00f803902d6) (w 0x22459b834d035e 0x34c00d808104e6 0x23e00184b70976 0x7dc2ca80f11791))) (q (q (w 0x136c25b80050006 0x36601c80d88193 0xccc06c80c917b5 0x2e401c824f040a) (w 0x22459b834d0972 0x34c00d808104e6 0x2e600184b70976 0x2b2c27c83690d7d)) (q (w 0x3cc33585970a1e 0x56c01180d101ea 0x1b1404780b90256 0x9cc0448b37069a) (w 0xc01c81af0102 0x12e425d84db096e 0x1fa011c01b01a6 0x6fc03081c705ca)))) (q (q (q (w 0xe40bc83a7038a 0x34c01186b5027e 0x1fe25b801b0972 0x2a412782050199) (w 0x1ca2040c13f11ba 0x94040872f033a 0x8c35a83a70d92 0x12e427480990d8a)) (q (w 0x2cdc00f84b70036 0x93a012c0d300fe 0x70c0f58b05011a 0x85c5494081827e) (w 0x204010824f06ba 0x26403f8b37004a 0x12ec25b801f09d2 0x4fc00d80d30972))) (q (q (w 0xce2010c0230d6a 0x8453a877904e6 0x6c01186b5027e 0xc25b84bb01a6) (w 0x86095830c8037 0x8e23d861711e9 0x961c685b91995 0x332c33481ff1981)) (q (w 0x130435e84cf0732 0x1fe0e384b90d86 0x2060d081a50045 0xe7a00ec2d10039) (w 0x11ec00e861502be 0x1b04241869f11ea 0x12e403f80810d86 0x24c401401d897a))))))) (q (q (q (q (q (q (w 0x97412f86cd040e 0x206a03fc4b90d86 0x120c34f85850f4a 0x1b2466584cf08f6) (w 0xea410340818bfa 0x1b0c26784d10906 0x43c0fe86848113 0x1b1409081290592)) (q (w 0x1b1c15c853b09c2 0x2545ce86690aa6 0x1b04044838d0732 0x1fb403686c30d7a) (w 0x204044c8a705ce 0x1b0426082e50d76 0x7425c86c3097a 0xef464983e08103))) (q (q (w 0x74410386b510fa 0x1e9430b8109020a 0x133c23d84830d3e 0x2243648ccb124e) (w 0x1b435d80390d6e 0x17f436186bd0d82 0x4c427885a48113 0x212046c2090482)) (q (w 0x11742d34007800e 0x1ae414e820b050a 0x8b404686b7000e 0x6b4321862b03aa) (w 0x154c2de85810642 0x11f423f80230c2a 0x2af4267869f08f6 0x76436186c1124e)))) (q (q (q (w 0x28460a81cf0d6a 0x1af403686c91996 0x20404482dd0d86 0x130425e84b9003a) (w 0x17c4219862e800f 0x18740ef82310c6a 0xb840cb84d3110e 0x154c2ce853a810b)) (q (w 0x2d0412086c70572 0x5540a882b50bde 0x1b0417080850536 0x1b42bd86c30d7a) (w 0x229c3f680890d6e 0x21403088da810b 0xd40b581af0382 0xae42a986850946))) (q (q (w 0xad45a081fd0d8e 0x1af436082e10536 0x229c3f680890d86 0x13843b486c4810b) (w 0x236251853b02d6 0x232047c2391681 0x154c2af86c70572 0x1a12047c6c1011e)) (q (w 0x1ad401a81c90182 0x1fc094822d011e 0x22436186bd0d82 0x1c042806d114e) (w 0x12f425c801d0102 0x8cc05f40078982 0x1da40a0818900ff 0x1b6c53a86b88103))))) (q (q (q (q (w 0x254334855316ce 0x20413983bf0732 0x130435e86c100da 0x12e436184bd176a) (w 0xe435d80070d9e 0x2f340214081803a 0x1a4c03f40439596 0x143c02186c50282)) (q (w 0x1b404086c70fc6 0x7426086bd0d82 0x1b0c25e8007176a 0x81c2f8407f8972) (w 0x97c12e86cd0fe6 0x12f400384c100da 0x232040c4b90d86 0xae435e83bf00b6))) (q (q (w 0x1af436080910d8e 0x21403f8128810b 0x12f4260806d0102 0x1b3c00e84b90d86) (w 0xab4060407f800e 0xd40e4868505c2 0x1af4360807f0d6a 0x12e436184bd0982)) (q (w 0xe435d80070d9e 0x12f45da84c100ba 0x1fe00384b90d86 0x282c3638a770d71) (w 0x12ac0a880430c72 0x21ac30e86c504e6 0x182436685c5032e 0x154c28785bf0c06)))) (q (q (q (w 0xe6466580950b2e 0x1af41df838d072e 0x1b0403686b50d6e 0x12f45da801d0982) (w 0x1c36784b90d86 0x262c43e404380fe 0x1b1435d8c690d8e 0x21ac33481cb0a1e)) (q (w 0xe6466584350b2e 0xba41c68393071e 0xd41df84cd0d0a 0x1fc35b8043035e) (w 0x130435e86c100da 0x1b0c25e8bb5003a 0x10e00386cf0972 0x6a463282d70d71))) (q (q (w 0x19a4084819f1316 0x25401c887d04ca 0xefc35d838d0732 0x1b435e86c105ca) (w 0x12f45da801d0982 0x1c36784b90d86 0x16c26740438086 0x10c02e405b8b7e)) (q (w 0x2ed4367805b0d9a 0x1b4361801d000e 0x1e26084b9097a 0x761c6886b1995) (w 0x10e0cc81a10529 0x70a02ec0cf1471 0x58c285407f96b6 0x21b42f9408182ae)))))) (q (q (q (q (q (w 0x1c35f408589a2 0x2360038ace8113 0x1b0a047c0070985 0x148424d408d811a) (w 0x2f12034c0690632 0x25612a8091800e 0xa4205cc0d30119 0xeac0c0869f1892)) (q (w 0x13451c80cf065a 0x97c36086cf0252 0x12ec00f80950172 0x12dc044801b0122) (w 0x2cd435b4095811a 0x1c04a823d0d72 0xc0410889008173 0xf1c3d8840f0486))) (q (q (w 0x12ec36086b70d7a 0x2fe00386bf096e 0x4a2060c41b0d69 0x81451c82931312) (w 0x33c3f486b70486 0x24421280b9017e 0x1c04a86bf047a 0x2ea04ac685011a)) (q (w 0x1ae406a869f1106 0x12dc00f86c10d9e 0x28e205cc08d012a 0x88c07d81290f4e) (w 0x4ec01c801b04aa 0x6f424286408177 0x1ac32781290c7a 0x128c26f84e502d6)))) (q (q (q (w 0x4598890d13a6 0x4ec26d84ef01da 0x7c36784b70d82 0xa205fc4bb0d7a) (w 0x1fe41238029840a 0x143c46b40c9825e 0x5c40e381e30962 0x32435a8a2f0bbe)) (q (w 0xf041628129037a 0x2fc3628b29081e 0x2ec11e86b70d7a 0x22421784250172) (w 0x107c00380910276 0x1a1404a808d0976 0x1b0c049818a811b 0x2c41ca409185d2))) (q (q (w 0x1cba049c6cd047a 0x224c04ac4cd02ea 0x1cb439287230dfe 0x24436640b9800e) (w 0x23401c80b90186 0x24404986be8123 0x1332048c007011a 0x215c04a409382ea)) (q (w 0x1c39687250dfe 0x4cc66540958072 0x2b0436686bb071a 0x25401c84bf0d86) (w 0x1ada048c091011a 0x24435f86cd0162 0xb82048c007011a 0x25626685f10c02))))) (q (q (q (q (w 0x254058c0930d9d 0x1b3435d808d012b 0x1ada05cc6c30072 0x8f420583c10106) (w 0x24400386bf011a 0x20a048c6cd0172 0x1b3a033c6cd00ce 0x24400f86cd10ae)) (q (w 0x222c3824083811a 0x222c36f40b98dfa 0xe9a05dc4bb0db2 0x1b3c2068883189a) (w 0xc3a05fc01f011a 0x3ec00d80bf182a 0x12ec00080390172 0x23405d808d096e))) (q (q (w 0x1b2205cc4b70002 0xe435d81330ffe 0x1b3405c823d0d8a 0x12dc00380830002) (w 0x234048808909b6 0x7c25b837e8173 0x23404880890172 0x22405c80af00ce)) (q (w 0x17244e94067811a 0xb84437819702aa 0x17cc2f8888b05ca 0x1b0436786bd0d76) (w 0x12dc00f84bb09b6 0x24404680890d9a 0xbb435c406780ce 0x8f417088830536)))) (q (q (q (w 0x1aec11e801b015f 0x20c07d80670d9e 0x19e0038091003e 0xe400383b90d6d) (w 0x19e34286cd00ce 0x19c4ae846b0fd1 0x24612a80668107 0x4a205cc2710fe9)) (q (w 0x2ee53b8387113a 0xd144f988d10031 0x8fc005834308e6 0x95411e400b827a) (w 0x19c04686c11342 0xea00cc0070d7e 0x332c334886b1956 0x1ae426889bd071a))) (q (q (w 0x1b0c35e8067011a 0x150c12540bf896e 0x38c02588d3139a 0x134434f838d1996) (w 0x2fc04186cf111a 0x23400c84b70d86 0x307a00cc00700ce 0x1ae405f84c3003e)) (q (w 0x1743d8404b800e 0x97c09a804d0252 0x2b436782fb0036 0x7c20480ab047a) (w 0x1b0426183c71342 0x1afc2778067011a 0x1342026c6bd000e 0x1b0c033808d004a))))))))) (q (q (q (q (q (q (q (q (w 0x2f642664025896e 0x1dfc17c80c080bb 0x1b3c17386c911aa 0x1adc11e8beb00ba) (w 0x94094814f04be 0x12c02684b70d86 0x1c35f8067011a 0x6b200cc0190d7a)) (q (w 0x268c18d80170c52 0x1b0c00bc4cd09a2 0xdd425d802595ca 0x13bc35f86bb0032) (w 0x1b0200cc08d000e 0x1afc36286bd1282 0x12e003808d0032 0x1b1444580910479))) (q (q (w 0x12c22d8c450d7e 0x1360038019011a 0x21ec32987d102a5 0xe4c01d88cb16b2) (w 0x249c334838d1996 0x2344de84cd09a2 0x116c62280670bd2 0x1b1459484b70d86)) (q (w 0x64026804b0d7e 0x259c59b404b800e 0x18f432e822f0fa2 0x120c4d1869f05fa) (w 0x1b3c23d847d08fe 0x268444984cd047a 0x1b1403385e9011a 0x1b0c00386bf078e)))) (q (q (q (w 0x6402584bb15ca 0x8140f682928033 0x220c121829b0d72 0x95435b823d05c2) (w 0x1b0400386bf00ce 0x1e62025c01f0d9e 0xaec14886b7047a 0xa6c150816b0d72)) (q (w 0xcac48682e10946 0x7c367804b0252 0x1aec35e86c10986 0x5400387951662) (w 0xca025c0670032 0x136033808d1112 0xb9426881c70039 0x12c25b86c30d76))) (q (q (w 0x222a00ec067011a 0x3ec00d86cf015e 0x1b1435e84c3003e 0x7404686bf0d76) (w 0xf3a00dc019000e 0xd6c24583930c92 0x3032025c4cd09a2 0x3114033808d05ce)) (q (w 0x17625b86c308b6 0x174041c04b0d9d 0x1b0c22d8c45011a 0x1c35f8b29096e) (w 0x174026808280bb 0x311436186bf1652 0x1c00d845b096e 0x6e00e8019011a))))) (q (q (q (q (w 0x234362836d0d79 0x26aa02ec0070d7e 0x234266847b182a 0x7402e408380ce) (w 0x20c367401b8036 0x4a4361808d1126 0x23444986cf009a 0x5425d86c315ca)) (q (w 0x1aec0338019097e 0x268457240198036 0x7613280668037 0x2b92026ccb30065) (w 0x74094804d1772 0x8f4261801b002a 0x19c00c80390d7e 0x763618007011a))) (q (q (w 0xbc28d891b0cd1 0x234268838d1996 0x6400386bf00ce 0x1b0c00e84bf08b6) (w 0x1c00d84c2805f 0x12fc594840c8037 0x8f435f808d0036 0x1b0a026c039000e)) (q (w 0x2341d88c45181a 0x2ca4025408380ce 0x1afc0468091988a 0x20c367804d000e) (w 0x64017845b097e 0x233200ec6c3003a 0x8f425b86bf011a 0x6401c8007003a)))) (q (q (q (w 0xa45bb850c805f 0x274c360402989be 0xcac1d386b70052 0x102c17c82650252) (w 0x1afc0468001081a 0xe4003823d003e 0x12dc017813b0032 0xe402e8067003a)) (q (w 0x600e84bb0032 0x1a1200cc257177d 0x1ebc04440018002 0x19a40f88084803b) (w 0x1af456083991996 0x401a86cd0d86 0xdd40124029803a 0x7427780890052))) (q (q (w 0xe841ac886a803b 0x22a2012c0070a36 0x413783a10c4a 0xbe13080008053) (w 0x2bc409482c30145 0x2cd435c81e1051e 0xa466582e5038e 0x1c26186c3006a)) (q (w 0x912014c00104de 0x19dc51e80398256 0x9417281c70142 0x1adc35d80290496) (w 0xd400e8007005e 0x7c433440258002 0xe34665839910d6 0x4401240298d7a)))))) (q (q (q (q (q (w 0xa426884cf083e 0xd435e802f0d6e 0x1afc361801d0002 0x1acc5e94011800e) (w 0x4a40678c490586 0x1e140b689bf0522 0x1ae400386bf035e 0x92c01c850c804b)) (q (w 0xbe4102820f004a 0x2b941e3840f0486 0x413780070d7e 0x18f462c806e804b) (w 0xa662984e30c9e 0x14e401481b10d71 0xa600386bf09de 0x31bc09480730319))) (q (q (w 0x16f44588267016e 0x1c35f86b91412 0xe6000826f15ca 0xe84096860b0fc5) (w 0x79c3f4404d8a36 0x1b3a02ec0070d7e 0xcec14d88f5105a 0x174094817905ae)) (q (w 0x1b1c01c804d0d92 0x1adc01280b30052 0x1084213826f005e 0x12fc5728017083e) (w 0x1b0c35f801106ea 0x401a80070d76 0x7ba008c01d09de 0x46c39b401783d6)))) (q (q (q (w 0x295c5908176803b 0x1f741c3880e804b 0xe660180008053 0x212026c7890001) (w 0x10a4033c2e5038e 0x1afc35d86c30d9a 0x9cc54d804d000e 0x13600080350022)) (q (w 0x133c21084270081 0x1b245948ccb124e 0x23c22d8c450d86 0x13429c80070d7e) (w 0x1eb45dc40418022 0x1ce12e800080df 0x1b22012c17d0049 0x1eb435d86cd0afe))) (q (q (w 0x22a2041c04d0112 0x83c2d385bd10a2 0x2241e380390d6e 0x9cc020804d004a) (w 0x21600080350022 0x23647a810d0d9d 0x15242b286bb0d92 0x1ae4042894f0682)) (q (w 0x9cc020804d097e 0x1b0404180010022 0x20e3618041097e 0xafc4ad80f9095d) (w 0x2ec0b089cd10e6 0x1340128083030e 0x401a8041097e 0x2972012c01104e6))))) (q (q (q (q (w 0x2a436381290042 0x1afc17f86cd1826 0x1b14622800700e6 0x44012808f08b6) (w 0x443624021805e 0x288c43684f88083 0x22c1b0404d85fe 0x10435c804d0dfa)) (q (w 0x67c09589d700c2 0x27dc367855307c2 0x4400386bf14a6 0x401a802103ca) (w 0x18428788248043 0x79417f804d09f2 0x41308020809b 0x1eb435f40218d86))) (q (q (w 0x1cd45e1875280e7 0x1b3c2cb850f1596 0x67c09589d70706 0x1afc52989f707c2) (w 0x401a81e5097e 0x98401280070022 0x10400080210072 0x9844fb40218d86)) (q (w 0xe400081710352 0x440108001006a 0x10a43c486cc8043 0x10600386bf0002) (w 0x13341d6847b18b9 0x1afc02880550082 0x14604780070022 0x7040e281eb0299)))) (q (q (q (w 0x11ec1e08479009e 0x38402084cd075a 0xc0288b0d001e 0x8435f8001006a) (w 0x14604780070022 0x12a2041c1eb02e5 0x13441c680831986 0xd402881910082)) (q (w 0x9400880210002 0x13445e8883080a3 0x1d44ec80550082 0x1afc00080350006) (w 0x12fc00380110042 0x201c35b400380a2 0x9435c80c509c2 0x6c41884070d8a))) (q (q (w 0x71c02884bf0d7e 0x13441c680830952 0x4401080070082 0xd401280030322) (w 0x288c35e40038002 0x13456587188037 0x70c030801a8083 0x1afc36280410256)) (q (w 0x16541c685910a1e 0x48c0f2807b033e 0x9400080350006 0x6e01080070022) (w 0x133c00d84bf0045 0x67c0cd8595071a 0xc09181e500f6 0x840088001006a))))))) (q (q (q (q (q (q (w 0x64c0f040038d86 0x1b34137801b8252 0x1afc00080350852 0x1aea011c0070986) (w 0x6a020c6cd00ce 0x13441c6804100ae 0xc00080350046 0xde200dc0070986)) (q (w 0xd400d802383ca 0x4400180210002 0x1b3402e89548037 0x1afc000842915ca) (w 0x200c3f64041800e 0x133423d86bb11ea 0x8c00d84bf0082 0xc0108001006a))) (q (q (w 0xe36180250022 0x2ca4511803105c9 0x1aec3628ccb0d8e 0x9400180890d7a) (w 0x984039401b8022 0x240a010c0070002 0x1d4c4bc83c709c2 0xc623d8bb70e76)) (q (w 0xc2020c11f0d91 0x84266804104c2 0x435f86c50072 0x94001801b097e) (w 0x8636180070022 0x1adc3e88c530d71 0x1b1400386bf15ca 0x8401280110036)))) (q (q (q (w 0x45409440318d86 0x1742d185bd10a2 0x1aec3e886cd078e 0xd420f842915ca) (w 0x1afc36280310002 0x4400d8025000e 0x8241b182e48063 0x1adc36480d708fa)) (q (w 0x13342688ae50d76 0xc00d84bf0062 0x8435f80250022 0x2162001c6c3000e) (w 0x435d86cf020e 0xe0018011803e 0x200dc10f0001 0x414000401f80c6))) (q (q (w 0x9608980008043 0xf1c60d848308c1 0x2b9436186b90d3e 0x41400386bf011e) (w 0xc03280010006 0xef403740318002 0xd435f86c30d82 0xc4009827d0002)) (q (w 0x1b3201cc0070006 0xef40298b2500b6 0x1b3c36181050d3e 0x9f40098039097e) (w 0x400380350062 0x400181130006 0xc613380008007 0x16e428d83831049))))) (q (q (q (q (w 0x1060f285948073 0xde01b83890f91 0x5401880390251 0x253c1be40398006) (w 0x40198c3b121e 0x2e4043404d8006 0x3ac54784e90082 0x401a81e500f6)) (q (w 0xbbc16c40418006 0x20b2028c0030556 0x224c05840538542 0x1b3421486c10d76) (w 0x15636180070d7e 0x152029c8f500a5 0x14c36740578062 0x4a432f869f009a))) (q (q (w 0xe459886c900ae 0x1aec0368001006a 0xc02a80150d72 0x1a7c028808c8073) (w 0xbc02086c90cbe 0x1b401c80310252 0x5435c86c30d76 0x21fa01cc00300aa)) (q (w 0x436186c1020a 0x9b401c80070d7e 0x178201cc0010072 0xfe00381eb007e) (w 0x8d410e82010c29 0x7c402440418006 0x87403e870a8093 0x1460018007057e)))) (q (q (q (w 0x79416180db0381 0xdc028812902f2 0x15659686be80a7 0x14c00380578fb6) (w 0xd401c800300da 0x14402b40538002 0xd401c8007024a 0x2fbc08e405b8002)) (q (w 0x4a40bc82c301b6 0x17600080350072 0xd4003818500fd 0x1e1c33340618002) (w 0xd5c02a8781098e 0x18402980070d7e 0x16c0008035026e 0x14c02e805680a7))) (q (q (w 0x17b2029c00700b6 0x16f402a83a50852 0xe2c1a7833f177e 0x50c285858d0a1e) (w 0xbac18880771502 0x14415e823f1272 0x1afc035820d0436 0xdc02980070072)) (q (w 0x401a800300da 0x4a4160817080a3 0xc036803700a2 0x14c00080350072) (w 0x14dc22a838a806f 0x1dc0a1850b07e6 0xaf449c82eb0622 0x14600180ff024a)))))) (q (q (q (q (q (w 0xb0402bc6a505d5 0x144001812902f2 0xc44040862680a3 0x25c00e870080bb) (w 0x14402e83510d9a 0x1b435f8053006e 0x401a8003000e 0x4133801d8072)) (q (w 0x4740c28bee806f 0xd400380370252 0x7400a80010072 0x15c03640378006) (w 0x401a82c102f2 0xe401b80310252 0x76001801d002a 0x2740748c0301f9))) (q (q (w 0x13a44f889bf177e 0x4093806b041a 0xa427440318006 0xc00380990576) (w 0x2cec074402982f2 0x3f425480430342 0xc409481790052 0x26405e84e8806f)) (q (w 0x2efa021c003000e 0x1efc16d809d0c1a 0x36c00480a50492 0x61c44e8077070e) (w 0x48c018800309d2 0xc601b804301fa 0xd4004802d0239 0x305415740518002)))) (q (q (q (w 0x3f4018802b00a2 0x1b435d80370086 0xe400080350006 0xaf4237402b803a) (w 0xc6001806b041a 0x12a401181e3016d 0x4a40bc806d0052 0xd400e802b0062)) (q (w 0x8e00180390002 0x227403b87a70149 0x16f4063402989d2 0x1cda01bc1c70e56) (w 0xa2c01b80470136 0xb40e381eb1022 0xb3c004862700ee 0x29c00a814f000e))) (q (q (w 0x8c02180fd0052 0xe400e802b00da 0xde00080350006 0x1411383510195) (w 0x10c07e8029006e 0xc0368023002a 0xe400e802b0062 0x163618001006a)) (q (w 0xc04f821900b5 0x15200ec0050072 0x177c00e8129002a 0x1f6c0018001006a) (w 0x1c01c80050026 0x1600280210d86 0x2408881f11505 0x8fc06f834904b6))))) (q (q (q (q (w 0x1400080350006 0x2b1c2ac8018802b 0x1f8c2cb849b043a 0x9a00cc1270006) (w 0x24b400c84ff0082 0xd40938cc703e2 0x14000800d002a 0x212c13180268033)) (q (w 0x3400180150032 0x41338001000a 0x661418048802b 0x401a80030ada) (w 0x8e094801d800a 0x1f141aa811b0d99 0xa600386bf0d76 0x400680270046))) (q (q (w 0xcba011c015000a 0x78c1308003003a 0xca00ec001006a 0xc0008069089e) (w 0x9c66580a2804f 0x4a4011800b003a 0x3425f8035002a 0x5600280030002)) (q (w 0x7a401683531259 0xc0038123026e 0x1425f8001006a 0x7400a86c2803b) (w 0x360028001001a 0xf4001849f0089 0x200ac005001a 0x127c57f80b70206)))) (q (q (q (w 0xe344724023800a 0x9e23d8499099e 0x1bf433783990765 0x12fc08186bf153e) (w 0x143678007001a 0x5409480230002 0x11e2011c6c3001a 0x94403c804f004e)) (q (w 0xf8445888ff0286 0x164402f8183049a 0x5ec28d81e5104a 0x12fc0008035000e) (w 0x2dc0268003000a 0xc00080350016 0x1400a8129001a 0x3400081030046))) (q (q (w 0x5c24e400b8d86 0x12fc0018007047e 0x401a8137000a 0xfc00e80b6801b) (w 0xd40068005097e 0x2c137800b0002 0x10a4048400b8002 0x12fc22d80030d9a)) (q (w 0xa5c07b8478801b 0x1e74662816f13f2 0x12fc000803503d6 0x127c02289670252) (w 0x560028003001e 0x245c00381010d7d 0x1b0c00284bf002a 0xc2af8018802b)))))))) (q (q (q (q (w 0x5e0028001006a 0x401a865701d5 0x5c0144019800a 0x5408186c3002a) (w 0x3435f40158002 0x54367800b000e 0xbc006c6c3000a 0x400c8788802b)) (q (w 0x3114077804a802f 0x116c00180011652 0x1b3c00386bf097e 0x2c0068015002e) (w 0x1b3a006c6c3000a 0xb8421480930542 0x1afc35c86bb0d9a 0x98400ac6c3000e))) (q (q (w 0x24436740178002 0x3bc1d683c1062e 0x1afc22d80030002 0x34003801709d2) (w 0x540058005097e 0x39419b400b8d86 0x39c51a8009016a 0xd400180070446)) (q (w 0x2600284bf0002 0x1afc36684290129 0x3636186bb000e 0x1c459382491471) (w 0x5e43478bef03c6 0x1400080350006 0x9bc094860b00b2 0x401a86bb04ce)))) (q (q (q (w 0x19a200ac00b001a 0x134402583990076 0x45948c4501de 0x1425f845b0006) (w 0x2400380150d7e 0xe361800d0016 0x26001801f0009 0x4c568801b0005)) (q (w 0x1425f80210012 0x1b0c00180070d7e 0x43c1dd800e800f 0x401a8021000e) (w 0x44000c003000a 0xc01280008007 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h80 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1229,Z2170,Z3196⟩,⟨(R (R Z375 u16 16) u136 136),Z1464,Z2332,Z3917⟩,⟨Z722,Z1764,Z2630,Z4069⟩,⟨Z1058,(R u111 Z1989 111),(R (R (R Z2880 u55 55) u64 64) u184 184),Z1058⟩⟩,⟨⟨(R u65 Z125 65),Z1273,Z2224,Z3327⟩,⟨Z455,Z1504,Z2367,Z3945⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z2681,Z4113⟩,⟨(R u82 Z1113 82),Z2028,Z2932,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2254,Z3639⟩,⟨Z558,Z1534,(R u127 (R u111 Z2425 111) 127),(R (R Z3971 u15 15) u79 79)⟩,⟨Z961,Z1881,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4136⟩,⟨(R (R Z1179 u95 95) u119 119),Z2064,Z2968,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u92 Z1430 92),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3866⟩,⟨Z653,(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),Z2499,Z4045⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z2782,(R u82 Z1008 82)⟩,⟨Z1210,(R Z2115 u97 97),(R Z3013 u114 114),Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1239,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z402,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2339,Z3924⟩,⟨(R u80 Z817 80),Z1780,(R Z2643 u119 119),Z4075⟩,⟨Z1065,(R u111 Z2002 111),Z2897,Z1065⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),Z2229,Z3489⟩,⟨Z512,Z1510,Z2371,Z3951⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),Z2691,Z4119⟩,⟨(R u82 Z1120 82),Z2045,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1369 92),Z2261,Z3697⟩,⟨(R u92 (R u80 Z603 80) 92),Z1539,(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z965 u81 81),Z1898,(R (R Z2747 u119 119) u125 125),Z4153⟩,⟨Z1184,Z2080,Z2978,Z1184⟩⟩,⟨⟨Z316,(R u92 Z1437 92),(R u111 Z2304 111),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z666 u79 79),(R u92 (R u80 Z1644 80) 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4050⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2789,(R u82 Z1012 82)⟩,⟨Z1214,(R u34 Z2128 34),Z3071,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R u111 Z2197 111),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),Z2345,Z3930⟩,⟨(R u80 Z821 80),Z1791,Z2652,Z4103⟩,⟨(R Z1074 u81 81),Z2014,(R (R Z2907 u119 119) u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨Z175,(R u18 Z1306 18),Z2233,Z3524⟩,⟨Z528,Z1515,Z2377,Z3959⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),(R Z2695 u114 114),Z4124⟩,⟨Z1135,Z2054,Z2958,Z1135⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1421 92),Z2270,Z3774⟩,⟨Z624,Z1545,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4019⟩,⟨(R u18 Z971 18),(R Z1904 u97 97),(R (R Z2752 u119 119) u125 125),Z4159⟩,⟨Z1192,Z2093,Z2992,Z1192⟩⟩,⟨⟨Z332,(R u92 Z1441 92),Z2311,Z3906⟩,⟨Z671,(R u98 Z1735 98),Z2598,Z4056⟩,⟨Z1038,(R u98 Z1950 98),Z2799,Z1038⟩,⟨Z1218,(R u98 Z2148 98),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1265,(R u111 Z2209 111),Z3317⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),Z2362,Z3936⟩,⟨(R u80 (R Z825 u79 79) 80),(R Z1798 u97 97),(R Z2673 u50 50),Z4109⟩,⟨(R u82 Z1103 82),Z2020,(R Z2911 u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u92 (R u82 Z1325 82) 92),Z2241,Z3613⟩,⟨Z546,Z1529,(R u127 (R u111 Z2414 111) 127),(R (R Z3965 u15 15) u79 79)⟩,⟨Z951,Z1866,Z2700,Z4130⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2058,(R Z2962 u123 123),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z287,(R u92 Z1426 92),Z2275,Z3823⟩,⟨Z638,Z1551,(R u111 (R u80 Z2468 80) 111),Z4038⟩,⟨(R u92 (R u82 Z998 82) 92),(R u34 Z1911 34),Z2768,Z4164⟩,⟨Z1200,Z2106,Z2998,Z1200⟩⟩,⟨⟨(R Z348 u79 79),(R u92 Z1445 92),(R Z2327 u125 125),Z3913⟩,⟨(R u80 Z701 80),Z1746,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4063⟩,⟨Z1051,(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z2805 u114 114),Z1051⟩,⟨Z1225,(R u98 Z2157 98),(R u92 Z3113 92),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1230,Z2174,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R (R Z377 u16 16) u136 136),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2333,Z3918⟩,⟨(R u80 Z814 80),Z1765,Z2636,Z4070⟩,⟨Z1059,(R u111 Z1993 111),(R (R (R Z2881 u55 55) u64 64) u184 184),Z1059⟩⟩,⟨⟨(R u65 Z126 65),Z1274,Z2226,Z3328⟩,⟨Z486,Z1506,Z2368,Z3946⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2682,Z4114⟩,⟨(R u82 Z1114 82),Z2031,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2257,Z3641⟩,⟨(R Z559 u79 79),Z1535,(R u111 (R Z2430 u79 79) 111),(R (R Z3972 u15 15) u79 79)⟩,⟨Z962,Z1886,Z2733,Z4137⟩,⟨(R (R Z1180 u95 95) u119 119),Z2067,Z2971,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z304,(R u92 Z1432 92),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3868⟩,⟨Z654,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4046⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2783,(R u82 Z1009 82)⟩,⟨Z1211,(R Z2116 u97 97),(R Z3015 u114 114),Z1211⟩⟩⟩,⟨⟨⟨Z88,Z1242,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3220⟩,⟨(R u1 Z421 1),Z1478,Z2341,Z3925⟩,⟨(R u80 Z818 80),Z1781,(R (R Z2645 u119 119) u123 123),Z4076⟩,⟨Z1069,(R Z2007 u119 119),Z2898,Z1069⟩⟩,⟨⟨(R u65 Z130 65),(R Z1285 u81 81),Z2230,Z3495⟩,⟨Z516,Z1512,Z2374,Z3952⟩,⟨Z917,(R u98 Z1836 98),Z2692,Z4120⟩,⟨(R u82 Z1121 82),Z2047,Z2946,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1370 92),Z2265,Z3742⟩,⟨(R u92 (R u80 Z608 80) 92),Z1540,(R (R (R Z2457 u16 16) u47 47) u176 176),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z966 u81 81),(R Z1900 u97 97),(R (R Z2748 u119 119) u125 125),Z4154⟩,⟨Z1187,Z2083,(R Z2989 u50 50),Z1187⟩⟩,⟨⟨Z319,(R u92 Z1438 92),(R u111 Z2306 111),Z3900⟩,⟨(R Z667 u79 79),(R u92 (R u80 Z1649 80) 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4053⟩,⟨Z1023,(R u98 Z1943 98),Z2793,Z1023⟩,⟨Z1215,(R u34 Z2131 34),Z3085,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1254,(R u111 Z2201 111),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R (R Z1496 u95 95) u125 125),Z2355,Z3931⟩,⟨(R u80 Z822 80),Z1792,Z2653,Z4104⟩,⟨Z1076,Z2016,(R Z2908 u119 119),Z1076⟩⟩,⟨⟨Z177,(R u92 (R u82 Z1316 82) 92),Z2235,Z3546⟩,⟨Z532,Z1516,Z2378,Z3960⟩,⟨Z948,Z1850,(R Z2696 u114 114),Z4127⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2055,(R (R Z2959 u123 123) u125 125),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1423 92),Z2271,Z3799⟩,⟨Z626,Z1546,(R (R (R Z2461 u16 16) u64 64) u176 176),Z4022⟩,⟨(R u18 Z974 18),Z1905,Z2753,Z4160⟩,⟨Z1196,Z2096,Z2994,Z1196⟩⟩,⟨⟨Z336,(R u92 Z1442 92),(R u111 Z2313 111),Z3907⟩,⟨Z680,(R u98 Z1736 98),Z2604,Z4059⟩,⟨Z1039,Z1955,(R Z2800 u114 114),Z1039⟩,⟨Z1222,(R u98 Z2151 98),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1267,(R u111 Z2214 111),Z3318⟩,⟨(R u65 Z449 65),Z1500,Z2363,Z3938⟩,⟨(R u80 (R Z826 u79 79) 80),(R u34 Z1800 34),Z2678,Z4110⟩,⟨(R u82 Z1107 82),Z2021,Z2912,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u92 (R u82 Z1329 82) 92),Z2242,Z3632⟩,⟨Z547,Z1530,(R u127 (R u111 Z2416 111) 127),(R (R Z3966 u15 15) u79 79)⟩,⟨Z952,Z1867,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4131⟩,⟨Z1156,Z2059,(R (R Z2964 u123 123) u125 125),Z1156⟩⟩,⟨⟨Z293,(R u92 Z1427 92),Z2276,Z3847⟩,⟨(R Z639 u15 15),Z1552,(R u111 (R u80 Z2470 80) 111),Z4040⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R Z2776 u50 50),Z4167⟩,⟨Z1201,Z2109,Z3001,Z1201⟩⟩,⟨⟨(R Z350 u79 79),(R u92 Z1446 92),Z2329,Z3914⟩,⟨Z707,Z1751,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4064⟩,⟨Z1052,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2859,Z1052⟩,⟨Z1226,(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128),Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2179,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z381 80),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2337,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u80 Z815 80),(R Z1769 u33 33),(R (R Z2641 u119 119) u123 123),Z4073⟩,⟨Z1063,Z1997,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1063⟩⟩,⟨⟨(R u65 Z127 65),Z1277,Z2227,Z3445⟩,⟨(R Z506 u66 66),Z1507,Z2369,Z3949⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2683,Z4115⟩,⟨(R u82 Z1115 82),Z2040,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2258,Z3642⟩,⟨Z593,Z1536,Z2435,(R (R Z3975 u15 15) u79 79)⟩,⟨Z963,Z1888,Z2736,Z4139⟩,⟨(R (R Z1181 u95 95) u119 119),Z2070,Z2972,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R u92 Z1433 92),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3895⟩,⟨Z663,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4048⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z1937 98),Z2787,(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1212,Z2117,(R Z3016 u114 114),Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1247,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3221⟩,⟨(R u1 Z424 1),Z1479,Z2343,Z3928⟩,⟨(R u80 Z819 80),Z1782,(R (R Z2646 u119 119) u123 123),Z4077⟩,⟨(R Z1070 u81 81),Z2011,Z2904,(R Z1070 u81 81)⟩⟩,⟨⟨Z139,Z1288,Z2231,Z3496⟩,⟨Z521,Z1513,Z2375,Z3955⟩,⟨Z924,(R u98 Z1837 98),Z2693,Z4122⟩,⟨Z1126,Z2051,Z2947,Z1126⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2266,Z3756⟩,⟨(R u92 (R u80 Z610 80) 92),Z1541,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z967 u81 81),(R Z1901 u97 97),(R (R Z2750 u119 119) u125 125),Z4156⟩,⟨Z1190,(R Z2088 u33 33),(R Z2990 u50 50),Z1190⟩⟩,⟨⟨Z329,(R u92 Z1439 92),Z2307,Z3902⟩,⟨(R Z668 u79 79),(R u34 Z1723 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4054⟩,⟨Z1025,(R u98 Z1948 98),Z2794,Z1025⟩,⟨Z1216,(R u34 Z2134 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1260 u17 17),(R u111 Z2203 111),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),Z2358,Z3934⟩,⟨(R u80 Z823 80),(R Z1794 u97 97),Z2664,Z4105⟩,⟨(R u18 Z1081 18),Z2017,(R (R Z2909 u119 119) u128 128),(R u18 Z1081 18)⟩⟩,⟨⟨Z185,(R u82 Z1319 82),Z2236,Z3547⟩,⟨Z541,Z1527,Z2379,(R (R Z3963 u15 15) u79 79)⟩,⟨Z949,Z1852,(R Z2697 u114 114),Z4128⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2056,(R (R Z2960 u123 123) u125 125),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1424 92),Z2272,Z3816⟩,⟨Z628,Z1547,(R u111 Z2463 111),Z4030⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z2755,Z4161⟩,⟨Z1197,Z2100,Z2995,Z1197⟩⟩,⟨⟨Z342,(R u92 Z1443 92),(R u111 Z2315 111),Z3908⟩,⟨Z691,(R u98 Z1739 98),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4060⟩,⟨Z1043,Z1958,(R Z2802 u114 114),Z1043⟩,⟨Z1223,(R u98 Z2152 98),Z3111,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1268,(R Z2220 u123 123),Z3321⟩,⟨(R u65 Z450 65),Z1501,Z2364,Z3939⟩,⟨(R u80 (R Z827 u79 79) 80),(R u34 Z1801 34),Z2679,Z4111⟩,⟨(R u82 Z1108 82),Z2025,Z2921,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1332 82),Z2252,Z3635⟩,⟨Z548,Z1532,(R u127 (R u111 Z2420 111) 127),(R (R Z3969 u15 15) u79 79)⟩,⟨Z953,(R Z1877 u33 33),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4132⟩,⟨Z1167,Z2061,Z2965,Z1167⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1428 92),Z2283,Z3848⟩,⟨Z650,Z1606,(R u80 Z2474 80),Z4041⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R Z2779 u50 50),(R u82 Z1000 82)⟩,⟨Z1202,(R Z2112 u97 97),Z3003,Z1202⟩⟩,⟨⟨(R Z351 u79 79),Z1447,Z2330,Z3915⟩,⟨(R u80 Z713 80),Z1754,Z2623,Z4067⟩,⟨Z1053,(R (R (R Z1984 u47 47) u55 55) u167 167),Z2875,Z1053⟩,⟨Z1227,(R u98 Z2163 98),Z3177,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1236,Z2185,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z388 80),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2338,Z3923⟩,⟨(R u80 Z816 80),Z1778,(R (R Z2642 u119 119) u123 123),Z4074⟩,⟨Z1064,(R u111 Z1999 111),(R (R (R Z2884 u55 55) u64 64) u184 184),Z1064⟩⟩,⟨⟨(R u65 Z128 65),Z1280,Z2228,Z3488⟩,⟨(R Z509 u66 66),Z1509,Z2370,Z3950⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2690,Z4118⟩,⟨(R u82 Z1119 82),Z2043,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2259,Z3661⟩,⟨(R u92 (R u80 Z597 80) 92),Z1538,Z2446,(R (R Z3976 u15 15) u79 79)⟩,⟨(R Z964 u81 81),Z1894,Z2745,Z4140⟩,⟨Z1182,Z2076,Z2977,Z1182⟩⟩,⟨⟨Z310,(R u92 Z1436 92),(R u111 Z2303 111),Z3896⟩,⟨Z664,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2525,Z4049⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z1938 98),Z2788,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1213,(R u34 Z2119 34),(R Z3017 u114 114),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1248,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3222⟩,⟨(R u1 Z426 1),Z1490,Z2344,Z3929⟩,⟨(R u80 Z820 80),Z1789,Z2647,Z4078⟩,⟨(R Z1072 u81 81),Z2013,(R (R Z2906 u119 119) u128 128),(R Z1072 u81 81)⟩⟩,⟨⟨Z147,(R u18 Z1297 18),Z2232,Z3498⟩,⟨Z522,Z1514,Z2376,Z3957⟩,⟨Z935,(R u98 Z1839 98),(R Z2694 u114 114),Z4123⟩,⟨Z1129,Z2053,Z2948,Z1129⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1393 u95 95) u123 123),Z2269,Z3773⟩,⟨Z618,Z1542,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R Z3980 u15 15) u79 79)⟩,⟨Z970,(R Z1903 u97 97),(R Z2751 u125 125),Z4158⟩,⟨Z1191,(R Z2089 u33 33),(R Z2991 u50 50),Z1191⟩⟩,⟨⟨Z330,(R u92 Z1440 92),Z2309,Z3903⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z4055⟩,⟨Z1032,(R u98 Z1949 98),Z2795,Z1032⟩,⟨Z1217,(R u98 Z2145 98),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,(R u111 Z2207 111),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R Z1498 u125 125),Z2361,Z3935⟩,⟨(R u80 (R Z824 u79 79) 80),(R Z1795 u97 97),Z2665,Z4108⟩,⟨(R u18 Z1087 18),Z2019,(R (R Z2910 u119 119) u128 128),(R u18 Z1087 18)⟩⟩,⟨⟨Z186,(R u82 Z1323 82),Z2240,Z3560⟩,⟨Z542,Z1528,(R u127 (R u111 Z2411 111) 127),(R (R Z3964 u15 15) u79 79)⟩,⟨Z950,Z1854,(R Z2699 u114 114),Z4129⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2057,(R (R Z2961 u123 123) u125 125),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z281,(R u92 Z1425 92),Z2274,Z3817⟩,⟨Z637,Z1548,(R u111 (R u80 Z2465 80) 111),Z4034⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2767,Z4163⟩,⟨Z1199,Z2102,Z2997,Z1199⟩⟩,⟨⟨Z345,(R u92 Z1444 92),(R u111 Z2317 111),Z3909⟩,⟨(R u80 Z700 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4061⟩,⟨(R Z1044 u17 17),(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z2804 u114 114),(R Z1044 u17 17)⟩,⟨Z1224,(R u98 Z2154 98),(R u92 Z3112 92),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1271,Z2223,Z3325⟩,⟨(R u65 Z452 65),Z1503,Z2365,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u80 (R Z828 u79 79) 80),(R u34 Z1810 34),Z2680,Z4112⟩,⟨(R u82 Z1109 82),Z2026,Z2922,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1341,Z2253,Z3637⟩,⟨Z554,Z1533,(R u127 (R u111 Z2422 111) 127),(R (R Z3970 u15 15) u79 79)⟩,⟨Z960,Z1880,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4135⟩,⟨(R (R Z1177 u95 95) u119 119),Z2062,Z2966,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1429 92),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3854⟩,⟨Z652,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2488,Z4044⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z1922 34),Z2781,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1205,(R Z2114 u97 97),Z3004,Z1205⟩⟩,⟨⟨(R Z352 u79 79),Z1453,Z2331,Z3916⟩,⟨Z716,Z1763,Z2624,Z4068⟩,⟨Z1057,Z1985,Z2878,Z1057⟩,⟨Z1228,Z2166,Z3194,Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
