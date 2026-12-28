import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577184 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1116998272785121432) (lf 1044962122311188646) (lf 3375481)) (node (lf 3691192343) (lf 1876169) (lf 1666395641519816754) (lf 786467)) (node (lf 1384611) (lf 63228026216531) (lf 8658034801) (lf 128655746220096)) (node (lf 132504104607917) (lf 121510733439131) (lf 3260741) (lf 15705350250))) (node (node (lf 13355835527) (lf 1548349) (lf 59930564976683) (lf 85772107743256)) (node (lf 963870386017198226) (lf 8486466157489772093634) (lf 68727329415253) (lf 117659421818926)) (node (lf 56628003266567) (lf 6241820755) (lf 3514795) (lf 15436636262)) (node (lf 133603213615283) (lf 53332555702301) (lf 3473751) (lf 133057014022256))) (node (node (lf 7453250302387237781643) (lf 139100906021045) (lf 68727060930667) (lf 136349643374616)) (node (lf 102814874558611) (lf 129207314800843) (lf 9298276040562678857908) (lf 12214640694)) (node (lf 58827831861259) (lf 119311441748167) (lf 3326245) (lf 128656685744206)) (node (lf 16443154611) (lf 6376087631) (lf 3342691) (lf 16443154611))) (node (node (lf 10403111059) (lf 12953559201) (lf 1974447) (lf 133051376877596)) (node (lf 19193348118) (lf 1062970472097464460) (lf 14020102025498287898684) (lf 15369453626)) (node (lf 15906349229) (lf 66526426865689) (lf 3391803) (lf 14630559834)) (node (lf 16711606453) (lf 958565) (lf 3342701) (lf 16711606453)))) (node (node (node (lf 1597575) (lf 1414163272303001626) (lf 66527500754985) (lf 3187075)) (node (lf 5838659603) (lf 1026937276964864194) (lf 134706483716275) (lf 15436374118)) (node (lf 1482921) (lf 120410953392339) (lf 8657969217) (lf 138551351017536)) (node (lf 1080969475564880040) (lf 120960977617050) (lf 3211591) (lf 16643981413))) (node (node (lf 891803995751956615) (lf 68723570860085) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 14563942553) (lf 15638012103) (lf 112434528969722038816768052) (lf 131953073193006)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3178773) (lf 16107724912)) (node (lf 133603213598867) (lf 139103053766861) (lf 3391835) (lf 138554706460786))) (node (node (lf 95667109314694) (lf 139101174472885) (lf 110016824881924623227781164) (lf 100066027552796)) (node (lf 120409073868947) (lf 8634004080183119200394) (lf 1693423836756607080) (lf 131953610063926)) (node (lf 129205167038635) (lf 118761685926086) (lf 3440943) (lf 138552290541646)) (node (lf 1499191) (lf 778319) (lf 3457383) (lf 1499191))) (node (node (lf 14161240211) (lf 680003) (lf 1892559) (lf 12214255651)) (node (lf 19193905174) (lf 13893197967) (lf 139104127525053) (lf 133053390143546)) (node (lf 166029410254886) (lf 136903762043081) (lf 3244349) (lf 131956025983066)) (node (lf 12282306713) (lf 2007269) (lf 3457393) (lf 12282306713)))) (node (node (node (lf 1335443) (lf 103916399648923) (lf 136904835915977) (lf 3416479)) (node (lf 100615582834835) (lf 12027664488512300269574) (lf 134156727763122) (lf 16241680498)) (node (lf 1876149) (lf 120410953375891) (lf 3195139) (lf 14362894422)) (node (lf 63225878454323) (lf 53332555817045) (lf 3440975) (lf 131956831289446))) (node (node (lf 5033517067) (lf 68723839311925) (lf 15906726059) (lf 117657945423896)) (node (lf 50031738724379) (lf 58829174317131) (lf 136905641320629) (lf 102266795671606)) (node (lf 1450153) (lf 16443449557) (lf 3359007) (lf 16644595832)) (node (lf 8929061900174174208146) (lf 139103053652125) (lf 3539291) (lf 8929061900174174208146))) (node (node (lf 1204243) (lf 139100905971869) (lf 139104396091597) (lf 113260167282716)) (node (lf 51131384569883) (lf 6241755211) (lf 16712114409) (lf 105565599039546)) (node (lf 8633859947400709554314) (lf 118211594469526) (lf 3277107) (lf 15369683030)) (node (lf 170427993604118) (lf 106993846205060452603936802) (lf 3309929) (lf 170427993604118))) (node (node (lf 46732801187861) (lf 1728707) (lf 1974385) (lf 12885426211)) (node (lf 352291) (lf 7584096335) (lf 139104060407996) (lf 13087801408)) (node (lf 166029410254886) (lf 1117012018828214424) (lf 3440961) (lf 1876064)) (node (lf 16711688373) (lf 1612345848116297766) (lf 3391859) (lf 16711688373)))) (node (node (node (lf 581639) (lf 103366643826842) (lf 8855486620552901755048) (lf 3441023)) (node (lf 118209782145171) (lf 118210990497927) (lf 2007157) (lf 105564793733166)) (node (lf 56628003282983) (lf 8043744303020015894674) (lf 3326211) (lf 1597536)) (node (lf 92484965266054652776169490) (lf 68725718605909) (lf 3277139) (lf 131957099724906))) (node (node (lf 11476787339) (lf 106115557187757) (lf 15772442795) (lf 126454038577176)) (node (lf 6107127819) (lf 99739700883462732043010058) (lf 139104933028021) (lf 113261912113206)) (node (lf 58827831877675) (lf 12617996333166656897094) (lf 3490079) (lf 13825212494)) (node (lf 7852171315) (lf 1135028616763637916) (lf 3490145) (lf 7852171315))) (node (node (lf 3422773267) (lf 175930450911292) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 121508719730843) (lf 7315628109) (lf 68727329235005) (lf 117660227125306)) (node (lf 12684992683) (lf 53332287348761) (lf 3424567) (lf 133055269191766)) (node (lf 12282290327) (lf 1876069) (lf 3457387) (lf 12282290327))) (node (node (lf 954862087250813074) (lf 1679555) (lf 132506990739632) (lf 13825761358)) (node (lf 1400995) (lf 925793) (lf 8658067577) (lf 12885688384)) (node (lf 792729753094504590) (lf 12765570287955625000986) (lf 3547567) (lf 16241279072)) (node (lf 16711688345) (lf 128108608643271) (lf 3539315) (lf 16711688345))))) (node (node (node (node (lf 1138823) (lf 1531963) (lf 1908841) (lf 3424633)) (node (lf 5838675991) (lf 1745101) (lf 1666395641519685682) (lf 1335392)) (node (lf 1417379) (lf 63227757748243) (lf 8658034785) (lf 131954281152576)) (node (lf 132504104607913) (lf 121510733373595) (lf 3293509) (lf 16107044965))) (node (node (lf 11208417415) (lf 35738222026781) (lf 58830516477995) (lf 10939990040)) (node (lf 963870386017198214) (lf 8486430125394151096454) (lf 68727329415221) (lf 11677728814)) (node (lf 100617059360903) (lf 7852433491) (lf 3547567) (lf 15704342595)) (node (lf 102816619585683) (lf 68725987057693) (lf 3490135) (lf 136355548954736))) (node (node (lf 95118293049483) (lf 103916399599773) (lf 62129722712109) (lf 138548666662936)) (node (lf 102814874558603) (lf 120410416439435) (lf 2039929) (lf 15369420854)) (node (lf 90067113590792198824411146) (lf 119311441748119) (lf 3244331) (lf 131955220676686)) (node (lf 1548469) (lf 778331) (lf 3359079) (lf 1548469))) (node (node (lf 12013723795) (lf 106115489988768) (lf 1925351) (lf 136349911810076)) (node (lf 157236471218198) (lf 1695823) (lf 139104664527069) (lf 126456320278586)) (node (lf 15906218125) (lf 66526963769369) (lf 3473723) (lf 15369715802)) (node (lf 12953510057) (lf 1876195) (lf 3285391) (lf 12953510057)))) (node (node (node (lf 1204363) (lf 1414163272302936090) (lf 13282160193960349040680) (lf 3219847)) (node (lf 3691175943) (lf 1630279) (lf 134706483585203) (lf 15704809578)) (node (lf 1876137) (lf 133605092925651) (lf 8657838145) (lf 13825065027)) (node (lf 1466419) (lf 120960977551514) (lf 3342663) (lf 16644874360))) (node (node (lf 1138699) (lf 33539064438813) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 1269787) (lf 15638143177) (lf 112434676543674628493180980) (lf 133052584837166)) (node (lf 1384489) (lf 14832804051) (lf 3424537) (lf 16241279043)) (node (lf 6863008549520194945170) (lf 121510733389981) (lf 3440987) (lf 138555109113976))) (node (node (lf 113259295359110) (lf 106115557073053) (lf 139104396091627) (lf 102265050841116)) (node (lf 120409073868939) (lf 8634058123378647646346) (lf 1693423836756607064) (lf 133053121708086)) (node (lf 102816082649227) (lf 118761685926038) (lf 3457327) (lf 119861129461846)) (node (lf 30239992635415) (lf 12987084341976450695256) (lf 3539303) (lf 30239992635415))) (node (node (lf 14161436819) (lf 811075) (lf 1892527) (lf 12215148598)) (node (lf 106113677893785) (lf 113813011087502) (lf 139104597410012) (lf 136351925076026)) (node (lf 166029410254886) (lf 119311441666201) (lf 3350935) (lf 136354072559706)) (node (lf 16711606441) (lf 1892455) (lf 3482023) (lf 16711606441)))) (node (node (node (lf 1597587) (lf 103916399583387) (lf 136905372803273) (lf 3359103)) (node (lf 100615582834823) (lf 12027736546106338197510) (lf 1099011914909499570) (lf 16643981347)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 3227907) (lf 14630469699)) (node (lf 63225475784723) (lf 53332555817037) (lf 3457359) (lf 133056342933606))) (node (node (lf 9597722763) (lf 68723839311901) (lf 130307900334251) (lf 119856968712216)) (node (lf 3959644179) (lf 58829979639883) (lf 139104664576213) (lf 105565330604086)) (node (lf 1908905) (lf 16443482325) (lf 3408159) (lf 16913031292)) (node (lf 1482805) (lf 1135028616763703500) (lf 3318163) (lf 1482805))) (node (node (lf 1812127763) (lf 139100905906333) (lf 139104396091565) (lf 117658213859356)) (node (lf 51131384569877) (lf 7315497035) (lf 16712114393) (lf 12482797626)) (node (lf 8633913991695749628042) (lf 1777753) (lf 3326259) (lf 126458199326806)) (node (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3359083) (lf 1396146124410372118))) (node (node (lf 10182981059645553156114) (lf 1859779) (lf 1657395039200706664) (lf 12886237248)) (node (lf 417827) (lf 794703) (lf 1139544861982818492) (lf 113262583201856)) (node (lf 11879702699) (lf 1794139) (lf 3473729) (lf 15435874400)) (node (lf 16711590041) (lf 1612345848116068390) (lf 3424627) (lf 16711590041)))) (node (node (node (lf 4764917767) (lf 103366643761306) (lf 9150634525732254580904) (lf 3473791)) (node (lf 118209782145159) (lf 127008023109831) (lf 68727597867123) (lf 11677491246)) (node (lf 56628540153895) (lf 8929188018558074372242) (lf 3350935) (lf 1876035)) (node (lf 92487031319405306755432466) (lf 68725718605853) (lf 3342675) (lf 133056611369066))) (node (node (lf 11476885643) (lf 106115557187741) (lf 129207851638955) (lf 128653061865496)) (node (lf 6107389979) (lf 120410416455883) (lf 9298276040563618513076) (lf 117659958689846)) (node (lf 32438747488267) (lf 12617996333166656897046) (lf 3522847) (lf 13825253454)) (node (lf 7852236853) (lf 6510338139) (lf 3514795) (lf 7852236853))) (node (node (lf 5570256915) (lf 175930450911292) (lf 1974507) (lf 126454307012636)) (node (lf 121508719763613) (lf 14832738507) (lf 14020102025498824900700) (lf 119859250413626)) (node (lf 15906218155) (lf 66526426882073) (lf 3506487) (lf 136353804124246)) (node (lf 100617260679318) (lf 827491) (lf 3506539) (lf 100617260679318))) (node (node (lf 1237015) (lf 1745091) (lf 1990771) (lf 14362632278)) (node (lf 1466531) (lf 1728595) (lf 8658067569) (lf 12885729344)) (node (lf 106114751783085) (lf 12765570287955624935450) (lf 3178821) (lf 16643981408)) (node (lf 16711491737) (lf 15504007367) (lf 3277173) (lf 16711491737))))) (node (node (node (node (lf 1204359) (lf 32439015923739) (lf 66528037642343) (lf 3449251)) (node (lf 47832447000599) (lf 1876173) (lf 1666395090623021106) (lf 1876003)) (node (lf 1482915) (lf 63228026183699) (lf 8658034753) (lf 133053792796736)) (node (lf 864788446912544936) (lf 120410684874907) (lf 3342661) (lf 16108003440))) (node (node (lf 13355901063) (lf 68723839311931) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 1253401) (lf 8486466154191170060422) (lf 68727597867093) (lf 15369355310)) (node (lf 127005875298439) (lf 5704933397) (lf 3383707) (lf 15705071722)) (node (lf 133603213631667) (lf 139103053766869) (lf 3539287) (lf 138554572243056))) (node (node (lf 112711552966797) (lf 139100906021037) (lf 68726792478797) (lf 10469269532)) (node (lf 120407060603019) (lf 129207314768011) (lf 66528306077785) (lf 126456051843126)) (node (lf 102816082665643) (lf 119311441649815) (lf 3359023) (lf 133054732320846)) (node (lf 2007221) (lf 6376054863) (lf 3408231) (lf 2007221))) (node (node (lf 14161207443) (lf 581699) (lf 1925327) (lf 138548935098396)) (node (lf 157236471218198) (lf 1504253957890457670) (lf 139104664527037) (lf 128655343566906)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 3506491) (lf 126458467762266)) (node (lf 12953510041) (lf 1908965) (lf 3375473) (lf 12953510041)))) (node (node (node (lf 1335435) (lf 1414162721943142426) (lf 13282196226605860028456) (lf 3375485)) (node (lf 5838659591) (lf 56630687948871) (lf 134156727894226) (lf 16107044899)) (node (lf 1482925) (lf 133605361361107) (lf 3162371) (lf 13826023502)) (node (lf 32439284441139) (lf 120410617757850) (lf 3195211) (lf 16913309820))) (node (node (lf 2885902347) (lf 68723570860077) (lf 15906726115) (lf 13087473688)) (node (lf 3959660571) (lf 127557845983430) (lf 112434676557187076642734132) (lf 136351119769646)) (node (lf 7046766631) (lf 16443416787) (lf 3244315) (lf 16241942642)) (node (lf 8929061901273753084066) (lf 139103053766813) (lf 3473755) (lf 8929061901273753084066))) (node (node (lf 113261375774858) (lf 139101174472877) (lf 139104127639757) (lf 105563585773596)) (node (lf 981870491076804746) (lf 1679437) (lf 1693423836756508760) (lf 136351656640566)) (node (lf 129205167055019) (lf 972895731106496662) (lf 3506479) (lf 14362083414)) (node (lf 170427993702438) (lf 1859683) (lf 3178857) (lf 170427993702438))) (node (node (lf 7748434236364146507923) (lf 1630403) (lf 1695919) (lf 12482723875)) (node (lf 10805805208) (lf 6510207053) (lf 139104597409980) (lf 138550948364346)) (node (lf 20267261994) (lf 136903762043033) (lf 3375425) (lf 138553095848026)) (node (lf 16711606425) (lf 56631493189671) (lf 3539313) (lf 16711606425)))) (node (node (node (lf 873787397950750854) (lf 102816351084699) (lf 136905372803241) (lf 3383707)) (node (lf 118207768879239) (lf 118211393167559) (lf 1099011914909499570) (lf 16644333688)) (node (lf 1368103) (lf 133605361344659) (lf 3260675) (lf 14631329882)) (node (lf 63225878470707) (lf 68725987057755) (lf 3490127) (lf 136354877866086))) (node (node (lf 10403029131) (lf 95509714830349899516968988) (lf 130307900137643) (lf 10201333784)) (node (lf 6107127827) (lf 58829174300683) (lf 139104664576181) (lf 12214362166)) (node (lf 1400875) (lf 1761367) (lf 3440927) (lf 117661569302606)) (node (lf 4094074931) (lf 995415378645057692) (lf 3375457) (lf 4094074931))) (node (node (lf 3422740499) (lf 9298023808193998979228) (lf 132507057627309) (lf 119857237147676)) (node (lf 1279072873654468628) (lf 761933) (lf 136905574121688) (lf 13087752250)) (node (lf 1417261) (lf 53332287348821) (lf 3359031) (lf 128657222615126)) (node (lf 12282388647) (lf 8634112179769926238370) (lf 3391851) (lf 12282388647))) (node (node (lf 86321931657363) (lf 1459221260487196738) (lf 16175177961) (lf 1597603)) (node (lf 811043) (lf 925775) (lf 1056863) (lf 117660629778496)) (node (lf 11745452199) (lf 51133398212635) (lf 3506497) (lf 15704342624)) (node (lf 12953395353) (lf 1612345298024710182) (lf 3473779) (lf 12953395353)))) (node (node (node (lf 10134610055) (lf 846779546229620890) (lf 1925227) (lf 3506559)) (node (lf 819738705199775878) (lf 118211393151111) (lf 66528306159701) (lf 13087653934)) (node (lf 30239724199943) (lf 8929206032956583854226) (lf 3449251) (lf 1876163)) (node (lf 102816619602099) (lf 53332555767837) (lf 3359063) (lf 136355146301546))) (node (node (lf 13624369291) (lf 139101174472891) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 50031738707987) (lf 129207314784459) (lf 9150688575524852891828) (lf 119858981978166)) (node (lf 58827831894059) (lf 12617996333166656798742) (lf 3178789) (lf 15369617486)) (node (lf 1482931) (lf 794719) (lf 3539297) (lf 1482931))) (node (node (lf 5570453523) (lf 175930450911292) (lf 1974503) (lf 128653330300956)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 14020102025498824900668) (lf 12483035194)) (node (lf 12685025453) (lf 66526963769429) (lf 3522871) (lf 138552827412566)) (node (lf 12953510069) (lf 860261) (lf 3539307) (lf 12953510069))) (node (node (lf 1677910035) (lf 1679561) (lf 63228563054643) (lf 14630469667)) (node (lf 1859747) (lf 63227757764691) (lf 8658067553) (lf 15369502784)) (node (lf 106114751783081) (lf 12765570287405265141786) (lf 3195205) (lf 16912449632)) (node (lf 864791196094234776) (lf 15504007335) (lf 3309941) (lf 864791196094234776))))) (node (node (node (node (lf 1335431) (lf 1414163272303001642) (lf 62129454243881) (lf 3539321)) (node (lf 3691175955) (lf 1876181) (lf 134706483716307) (lf 15435874339)) (node (lf 1417385) (lf 102157552558725185994768402) (lf 8657969249) (lf 136352327729216)) (node (lf 1080961229026328744) (lf 120960977617098) (lf 3162439) (lf 16242221170))) (node (node (lf 13356032135) (lf 33539064504349) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 1261056275853262868) (lf 14564270279) (lf 68727597867061) (lf 126455514972206)) (node (lf 6715398561535624495238) (lf 7852466261) (lf 3490067) (lf 16107044931)) (node (lf 133602945163411) (lf 121510733455517) (lf 3359067) (lf 136355683172466))) (node (node (lf 113811198697611) (lf 139100906021021) (lf 68726792478765) (lf 10940022812)) (node (lf 120409073885339) (lf 8634058124478226456770) (lf 13872528070710125199448) (lf 128655075131446)) (node (lf 102815948431499) (lf 118211661586583) (lf 3408175) (lf 136353267253326)) (node (lf 16443220149) (lf 778327) (lf 3424615) (lf 16443220149))) (node (node (lf 12013756563) (lf 614467) (lf 1925295) (lf 11678277678)) (node (lf 19193905178) (lf 13893198023) (lf 139104664395965) (lf 131953878499386)) (node (lf 1433647) (lf 119311441764505) (lf 3522875) (lf 128657491050586)) (node (lf 16711688375) (lf 1941733) (lf 3441009) (lf 16711688375)))) (node (node (node (lf 1597579) (lf 103916399648939) (lf 136905372803303) (lf 3391869)) (node (lf 5838921751) (lf 56630151012359) (lf 134156727894194) (lf 16107462768)) (node (lf 1876141) (lf 133605361377491) (lf 3187075) (lf 14362001475)) (node (lf 63225610018867) (lf 1810525) (lf 3244363) (lf 128658296356966))) (node (node (lf 5033385995) (lf 68723570860061) (lf 15906726091) (lf 113259898847256)) (node (lf 6107144219) (lf 1663051) (lf 139104933028083) (lf 138550143057966)) (node (lf 1384615) (lf 14832836821) (lf 3391773) (lf 16643981379)) (node (lf 8929043885775664726162) (lf 139103053717661) (lf 3490139) (lf 8929043885775664726162))) (node (node (lf 113261375774854) (lf 139101174472861) (lf 139104127639725) (lf 13087506460)) (node (lf 1286173) (lf 630859) (lf 136905641238745) (lf 138550679928886)) (node (lf 129205167022219) (lf 118761685827734) (lf 3522863) (lf 14362124374)) (node (lf 170427993702422) (lf 63229100089443) (lf 3211625) (lf 170427993702422))) (node (node (lf 46731190542357) (lf 1663171) (lf 1080992568866095278) (lf 12483584058)) (node (lf 319523) (lf 7583948877) (lf 139104597278908) (lf 12885450816)) (node (lf 20267261990) (lf 977398781112287384) (lf 3408193) (lf 827488)) (node (lf 12953493657) (lf 1612345848116297798) (lf 3359091) (lf 12953493657)))) (node (node (node (lf 1105927) (lf 103366643826858) (lf 9150666052579048063144) (lf 3408255)) (node (lf 118209782161559) (lf 127008023060679) (lf 133605831098546) (lf 16912769148)) (node (lf 30239724216359) (lf 8929206034056162730178) (lf 3293443) (lf 786499)) (node (lf 63225878437907) (lf 53332555816989) (lf 3162451) (lf 138553901154406))) (node (node (lf 10403045515) (lf 106115557187765) (lf 15772442827) (lf 10201374744)) (node (lf 3959644171) (lf 58829979607051) (lf 139104933028053) (lf 13087719478)) (node (lf 58827026571307) (lf 48934106587159) (lf 3473695) (lf 119860592590926)) (node (lf 3557187605) (lf 1135028616763703452) (lf 3440993) (lf 3557187605))) (node (node (lf 5570224147) (lf 1581121) (lf 139104127393965) (lf 10469769244)) (node (lf 121506840682651) (lf 893005) (lf 2072701) (lf 113262180548666)) (node (lf 11879686315) (lf 66526963769431) (lf 3408183) (lf 131955757547606)) (node (lf 12282388631) (lf 8929278099347788546210) (lf 3441003) (lf 12282388631))) (node (node (lf 99516339658901) (lf 1646787) (lf 16175177905) (lf 13825064995)) (node (lf 1368227) (lf 7584096333) (lf 25636634718) (lf 119859653066816)) (node (lf 11745452175) (lf 12765570287955625001034) (lf 3522881) (lf 16107044960)) (node (lf 16711688361) (lf 15638257891) (lf 3506547) (lf 16711688361)))) (node (node (node (lf 11208351879) (lf 102816283967642) (lf 59930565173323) (lf 3539327)) (node (lf 963853893275631750) (lf 127008023044231) (lf 66528306159669) (lf 113261375242286)) (node (lf 56628540203047) (lf 5973385299) (lf 3482023) (lf 15435874371)) (node (lf 133602945179827) (lf 68725987057741) (lf 3424599) (lf 138554169589866))) (node (node (lf 13624500363) (lf 103916399665309) (lf 1941613) (lf 133051108442136)) (node (lf 85232590957988797898440714) (lf 120410282221707) (lf 9298262528114529304756) (lf 12214599734)) (node (lf 58827026554891) (lf 12617996332616565440534) (lf 3227941) (lf 126457662455886)) (node (lf 12685058227) (lf 6376087639) (lf 3309923) (lf 12685058227))) (node (node (lf 82814444134824463330082835) (lf 21475885121) (lf 1974479) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 14020102025498824769596) (lf 12483076154)) (node (lf 15906250925) (lf 53332287332377) (lf 3359035) (lf 14630518874)) (node (lf 12282405017) (lf 893029) (lf 3178861) (lf 12282405017))) (node (node (lf 1677910023) (lf 1745097) (lf 1666395641519816786) (lf 14631067738)) (node (lf 10773348927599370633250) (lf 63228026200147) (lf 8658067521) (lf 126456722931776)) (node (lf 132504104607919) (lf 121510733439179) (lf 3227973) (lf 15436914790)) (node (lf 1116992775226982552) (lf 127008828350631) (lf 3252619) (lf 1116992775226982552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d1a3d6c30f0691 0x1e8c3d7c77b05e2 0x3bc07a83f08f63 0x14c630a85308f67) (w 0x1ede07287b58ada 0x1dea3dcc6050a91 0x18e23ddc773080a 0x18542b647bd86c6)) (q (w 0x1f063da825c8f7f 0x1e8c3bb83630c79 0x1f1605d80e48f87 0x97c2bbc5230aed) (w 0x1e543de87728f8f 0x97c29085748f7b 0x2ac10c47c98a72 0x1f3630286028f97))) (q (q (w 0x18142f345718ae2 0xdac14445e78c06 0x151630a854486d7 0x16de30186050b6d) (w 0x1b8a301c405098d 0x16d23e7c7650176 0x184c27b47d18a62 0x185430045258a4a)) (q (w 0x1f5630a86128fa7 0x157a3ebc4f70b6a 0xbe43c8455f8c2a 0x172628f85c88fb3) (w 0x1f5430047db87ea 0x180c3eec4f70fab 0x1f4e3e985548fbf 0x5aa3f0c5230a75)))) (q (q (q (w 0x4d410d47e3823e 0x1dea3f2c16d0156 0x1fa63d187e785f2 0x17923f5c2f90ed1) (w 0x69410b45458a8a 0x1da41cb865e8fdb 0x1fc630e84f68fdf 0x14ec27b85230c3d)) (q (w 0x152c2f585368a77 0x1fd617c86e68fe7 0x1fde1fa811503b5 0xd3a3fcc2f90e05) (w 0x2ec07347fb812a 0xcc0c481648ffb 0x340898039008e 0xef41e1875e8067))) (q (q (w 0x62609e816c808f 0x1ffe07d81a90029 0x1302400c22504b1 0x179c2394803838a) (w 0x8843e545e7899a 0x20160de81aa8f97 0x201e0ac815b09d9 0x1242404c54902dd)) (q (w 0x1ed4074480b895e 0x7bc089480d84ba 0x204620984d4901f 0x204e388867b0029) (w 0x15d42dcc5bb0b71 0x20562f585928aeb 0x205e315850b0c69 0x15622cac5bb0b29))))) (q (q (q (q (w 0x18442b7451d8a3a 0x169a2b7c25d0c1e 0x20662da85a78c2a 0x15822b2c5210ac9) (w 0x2076299881b8c22 0x1b722b2c5650b5d 0x1df240fc6d10a16 0x142c37b482189fe)) (q (w 0x19fc00a48238ebe 0x169c306467f8e2a 0x1a5c39980148e2b 0x1bc433980148e67) (w 0x1a0c38c80148ce7 0x1b5433780148d07 0x9d428d85848cdf 0x186427b46d58a82))) (q (q (w 0x203e0fa880e8c33 0x20961d482bb0715 0x152a1b5c36706d5 0x20a60b788278a3e) (w 0x11b434c45738ae6 0x9c41c346998de6 0x18542aa482b84de 0x1f4e3e981d08aab)) (q (w 0x15b2416c5710995 0x14842ad45558aaa 0x13aa417c53903a2 0x167a418c3e707d2) (w 0x20d629a88338c0a 0x18542ce4837867a 0x20e628e85348b3b 0x19ae35b866b0029)))) (q (q (q (w 0x13dc2a585eb0c35 0x153a41ec16f1077 0x5ec131454f8a46 0xea4144483f849a) (w 0x1aec1ab86cc9083 0x184430748438d7e 0x14862908538908b 0x8f43c68697101d)) (q (w 0x20dc07148478472 0x1d4433d811281c7 0x21262bd82748cf7 0x212e07c80fb042d) (w 0x21361f383e909d9 0x44a407c84b101e 0x203c34bc78d0d2e 0x1502425c1ef03ea))) (q (q (w 0x123a28dc0ff0a36 0x213e1f1854187d2 0x972428c23d0431 0xc441a548538aea) (w 0x3dc07d81da90ab 0x9b4138835090af 0x216e257848e90b3 0x16a242ec57304b9)) (q (w 0x20e4070485f8c22 0x13fc27c870681c3 0x218e25784d490c3 0x219628085090e0d) (w 0x1dea433c8150a6d 0x1dea434c4fd09f2 0x1c1a435c5010a0e 0x1dea436c6f90a06)))))) (q (q (q (q (q (w 0x21b6436850b0a0a 0x21be35f85030d99 0x98a2acc7b90ab1 0x21c612687b98302) (w 0x3a2152c26d0549 0x152e2a5851f0a6e 0x164241bc83701d1 0xb0c1c348738c0a)) (q (w 0x9743df861290eb 0x10141f9461389ee 0x1f263e480e88f7f 0x199e333869d0029) (w 0x215e42c88570029 0x19e638686790029 0x21de1e383bd0e99 0x1dd243cc3bd0ee5))) (q (q (w 0x21ee1de8779079e 0x1d7a43ec3bd0ee1 0x1e5243fc657015e 0x1232440c7730a06) (w 0x5ba441c3e307d2 0x3dc094454b8a96 0x14e42dd861c8253 0x187629d80e88a73)) (q (w 0x21ac3bb85030f45 0x8dc0ce821690d7 0x147e28f85e8910b 0x195c3be839b0ebd) (w 0x174e30a85d28bd3 0x221e117813d0415 0x2226083810d03fd 0x47c27a857304bd)))) (q (q (q (w 0x15162a284728ae7 0x3b22f9c6050be5 0x18542f7488b818e 0x61609881848bdf) (w 0xa222b7c56f09bd 0x1332446c2ad0612 0xbe43ab488f8c02 0x6f40e182189123)) (q (w 0x5c42ac81cc9127 0x22560ca813d0ab3 0x86410f815902a1 0x2266304850c912f) (w 0x226e07f80010a7a 0x17c244ec137027e 0x4f40b845f18c22 0x12601b8048913f))) (q (q (w 0x1436287850d0001 0x151a287c49b0905 0x15862b088a18c22 0x1ab2451c22104b5) (w 0x159a452c6eb027a 0x126c26f45238a46 0x229e08f83f48acf 0x1b72454c55f0c19)) (q (w 0xbd43bb48ab843e 0x22be17c8742915b 0x1332447c405111d 0xf2439c48b1880a) (w 0x11c16088b3877a 0x22de24c84ea916b 0x22e624c822109dd 0x18f245dc44b09d5))))) (q (q (q (q (w 0xef431a48bd85f2 0x23061de86be917f 0xe1c420c3a51081 0x231645787389187) (w 0x13d4351854502d9 0x231e1de86828a8b 0x73a464c3310979 0x3840e745558aaa)) (q (w 0x11fc21f88b681c3 0x232e1c0821a916f 0x13ba466c3bd0d45 0x23461c788cf8932) (w 0x1dd2469c0c90711 0x17ac2ec48d5877a 0x10a22b1c56311af 0x18442ea48d9827a))) (q (q (w 0x13b22abc55711b7 0x109a46ec43f0932 0x10aa2b1c20b0ac6 0x148c10348df879e) (w 0x175645085d491c3 0x732450c42b02da 0xbe43d048e3823e 0x239e19984f091cb)) (q (w 0x23a613782710719 0x1d222cbc6090b2d 0x3e444b48eb8936 0x13ba476c21f112f) (w 0x13d445848ef847a 0x23c622084e09163 0x1be2479c295069d 0xbd438148f5877a)))) (q (q (q (w 0x23e6187838c91ef 0x4a247dc6050b8d 0x9c1a848fd825e 0xcbc14448ff8046) (w 0x7c01382ea9203 0x2416013834e9207 0xd42483c2a70695 0x62c0ed4909853a)) (q (w 0x243608382009217 0x12fa487c2db0711 0x2022488c4d5038a 0x62c10f480991f6) (w 0x1bfc1e787009227 0x22de45b8424922b 0x245e26a81330831 0xbaa48cc8d70851))) (q (q (w 0x209c0b6491b803a 0x247e47e81da923b 0x188e31686230029 0x9d400088990af5) (w 0x11ac23383d48af7 0x139c0e384c09133 0x40608080149243 0x248e131813103fd)) (q (w 0x249626a83e91221 0x1da2493c13d0ac5 0x6940ed492985ea 0x24b60d2821e9257) (w 0x3fa497c2390435 0xcc427546d58daa 0xf561f183d49263 0x24ce27e850b0e11))))))) (q (q (q (q (q (q (w 0xee2429c8530795 0xd2a1dbc3b70506 0xbd435443b9861e 0xdac3fd49358d3e) (w 0x24de199848c8ff7 0x135249cc30d0712 0x241c1a8493b8266 0x3943e883ca920f)) (q (w 0x243e487838c927b 0x14ca49fc1a5092d 0x142c3bb49418c22 0x13dc3ea84ca9287) (w 0xf2a4a2c49b0fab 0x217c30b49478fae 0xe544a4c4f706ee 0x82a4a5c3bb09fa))) (q (q (w 0xf4164494d903a 0x3a24a7c389070e 0x96a4a8c1cf1072 0x12f24a9c4ff0466) (w 0x96a4aac1c10916 0x1212416c505105a 0x87a102c42b040a 0x1104212443b8876)) (q (w 0x25064a085a892af 0x256605d837b0f8a 0x256e15980af06f5 0x185630a85e508e5) (w 0x17662ec85eb0b59 0xf2a4aec0ad01c9 0x257e1bc88199032 0x14e627b853901cd)))) (q (q (q (w 0xb924b0c1a5091d 0x16462cf86050b22 0x1a7c2cfc2f30d45 0x259641c81ce92c7) (w 0x259e19d883501d1 0x24b24b4c53b01c9 0x161413a496b829e 0x25b61b183ca8b0b)) (q (w 0x13da4b7c38f128d 0x183c30886178c2e 0x25c629d87c48c1f 0x251a4b9c3a3128d) (w 0x183c26d4975872a 0x25e617c86a892ef 0x170a2d1c5bb0b45 0x148c30f45c38c2a))) (q (q (w 0x25ee27b820d0c2b 0x164e2f5859305c9 0x15dc4a945eb8c36 0x25f6178869e92a7) (w 0x187c2aec5790ab9 0xd2a2bcc4f7039e 0x13da4bfc349004a 0xa8c1a445eb8bd6)) (q (w 0x1f44073498192fe 0x186e30d84f69307 0x17f24c2c08f01c9 0x9d425585830b66) (w 0x261e20283ee8957 0xdda2bfc57f04e9 0x71c10c48199032 0x262e25784ea9313))))) (q (q (q (q (w 0xdea4c6c0bb0419 0x25c1b8498f8176 0x9d24c8c34906a2 0xaf41c345838b06) (w 0x125c0e084c0857b 0x11944be4993891a 0x10324bec6a90d46 0x4b61f783f5025a)) (q (w 0xe1a2d7c5bb0b5d 0x32c1c64995865e 0x185630a84f6932f 0x8224ccc353128d) (w 0x21cc2e346158c2a 0x21ce11d82188b8f 0x39a4cdc29b0691 0x16a62d486110a66))) (q (q (w 0x6c21eac0fd07a9 0x3dc09341b181f6 0xc661388318824f 0x12fa25ec3e90979) (w 0x3f41eb44bf87d2 0xa8613682a087af 0xc720d7c0fb035d 0x3e40a8431d84e2)) (q (w 0xc5e138831682a3 0xa8a18dc2710635 0xfa425d42a384da 0x6b607d81ac8977) (w 0x200a0d5c0fb0355 0xfa4260480387d2 0x54e07c81528983 0x1162165c26f0595)))) (q (q (q (w 0x9bc164445987ce 0xb1e13782c68593 0x106220bc3e5082d 0xf9420d441987ca) (w 0x201607d88048837 0x2262464c3e91191 0xfa44aa489981fa 0x2486199892092ab)) (q (w 0x180a4a1c5091285 0xf7420546038a02 0xae613382b88817 0x12b2206c3dd0819) (w 0xf8425444ad87c2 0x66e079819a8953 0x11220ccc0f30331 0x9a4183444987be))) (q (q (w 0x50e0788142860f 0xa42149c2650525 0x3d41e8429184ca 0xf4e07a83d287a3) (w 0x212a3e2c3c30f89 0xef43fe4847908e 0x2276078889c9097 0x25d24cec50b10a5)) (q (w 0xeec4af49758776 0x145e28b800092bf 0x228cc5190001 0x144c00045118a22) (w 0x628a80008a27 0x3fa02fc52700bd 0x14fc07f45158a7a 0x149e2be827481ff)))))) (q (q (q (q (q (w 0x13da13ac58104e9 0x184429744f78c3e 0x14ae302852a8a5f 0x161a02fc5bb00bd) (w 0x182c2c6453d8c12 0x144630585108a7f 0x144a293c60b0a4d 0x17fc07f45138bfe)) (q (w 0x15f62ff857e81ff 0x9d2000c5e30001 0x16cc28b42758bc6 0x15fe2d985828a2f) (w 0x14622a9c56b0aa5 0x3dc00a45198ad6 0x416082801481ef 0x5207ec0fd0029))) (q (q (w 0x3ec00a40f981f2 0x40e081801481f7 0x522b5c6890029 0x1a3c00a45818d22) (w 0x161e32380148b07 0x522c6c6950029 0x1c08940158d16 0x360068112800f)) (q (w 0x44a008c0110225 0x9ac1e841138cea 0xf4e13583d287a3 0xf4a1e8c3db07a1) (w 0x9cc1ea43d387b6 0xf5e1f183d687ab 0x25522d9c3e31131 0xfa449045bb865a)))) (q (q (q (w 0x3f613980fc8bc7 0x15aa089c71d0225 0x1cb42c0456b8e42 0x160e39485828b03) (w 0x16322c3c64f0b0d 0x1c9400a458d8e62 0x17fe27f8800802b 0x2612302c23d101d)) (q (w 0xf0c4ac4609878e 0x184627e89748c17 0x201230fc57704b9 0x147c239464783ae) (w 0x19d6035848e8c9f 0x1a26006800701f5 0x19d624686750631 0x2522345c85f0c2d))) (q (q (w 0x2044a8468f8566 0x1a5620486d48d23 0x247a38ec03b02a1 0x332400c00500ca) (w 0x226610c880f8076 0x2486005806911d9 0xde24a4c5250ad9 0x183442f84df0f96)) (q (w 0x1ff23e5c5250c2e 0xf0c4aac7f10a42 0xacc2d4837c92b3 0x25d605682088b53) (w 0x24da4c2c08301d1 0xcb424b49378656 0x23c4a8499f891e 0x164e2c985ac9343))))) (q (q (q (q (w 0x268e172886701cd 0x125a4d2c0830c39 0x252412f49a7879a 0x97c2b884cc9293) (w 0x4400386668ae3 0xbec2484667801a 0x39a4d5c18b1353 0xbec4d349ad8a42)) (q (w 0x8f427849a78316 0x26c616e84f0935f 0x225e0d288971259 0x137a4d9c31306a1) (w 0x107c26d49b58c1e 0x26de422837708fe 0xd3a4dcc0af0a71 0x126423f49bb80f6))) (q (q (w 0xd6c0418966937b 0x109446b85a092cf 0xacc14683cf0672 0xa3407145a18602) (w 0x26fe05680e681c7 0x27060c0823904c5 0xe1a4e1c4b709d5 0xd2a4e2c2fb055e)) (q (w 0xe6c1bc49c785f6 0x1ac40049c9815e 0x272e0e384f09003 0x16aa4e6c1c70979) (w 0x841a845ab8be6 0x13ac4e684f0939f 0x199e3528666939b 0x27461d783b10511)))) (q (q (q (w 0x24c22f0c51b0bc1 0x27364e68931865e 0xd224e9c44109b5 0xc724eac28b05f6) (w 0x275e1a7834900ca 0x2766259830b0919 0xb224edc4b5091d 0xb4421242dd85ba)) (q (w 0xa5c1a442d185b2 0x15d62ba83ca93bb 0x5424e9c49b13a5 0x86a4efc21f048a) (w 0x122c10c49e1847a 0x23c07449e389de 0x279e111899c93cb 0xf2a4f4c0c70431))) (q (q (w 0xa7c1a749eb8746 0x86c0df81ae93db 0x62c0e749ef843e 0x53c061821a93e3) (w 0x27d6112861293e7 0x24824fbc28d0671 0x52410d492180d6 0x1ec4e349f98472)) (q (w 0x62c17d848293f7 0x27fe10c834b13fb 0x26b63f880ab1359 0x2c03482c90715) (w 0x96a500c94f0636 0xa2245cc7d51172 0x13aa501c3ab074e 0xabc45b4a0588a2)))))))) (q (q (q (q (q (q (q (w 0x22de1c4838b05f6 0x281e0ed81bd0361 0x28261818089067d 0xa22505c28d05c9) (w 0x27b21b2c36906ca 0xccc4884a0d8136 0x284603d861c941f 0x8c09781d9024d)) (q (w 0x49e14b834f0802 0x76625c824109dd 0x85c10d8067035d 0x2856110880c9427) (w 0x285e30c85f308fd 0x68c0ed4a19879e 0x287605589689437 0x287e20c8109097d))) (q (q (w 0x123a4fbc30113ed 0xc5424b4a2189a6 0x28960b084ee9447 0x3923e3c7c70b79) (w 0x69410c4a278102 0x12c40d084909453 0x13b412383b49457 0x13b2516c4af1316)) (q (w 0x11444c54a2f88a6 0xc3618688410512 0x39a518c3cd0879 0x6e42564a338156) (w 0x13b2256c47f090a 0x117c4bc4a35889e 0x21044e1828892f3 0x28de501838a9387)))) (q (q (q (w 0xf2a279c5bb09e5 0x16dc1e549839306 0x28e629385888b6f 0x85a51dc27f0769) (w 0xa2c1f74a3d847a 0x15fc2fe84a8947f 0x290616d89008953 0x6ee0dd83270951)) (q (w 0xc9e18980990695 0x6ee27081bb09b5 0x87a254c1bf0355 0x15440cc44db8352) (w 0x1546141845889c3 0x1a8c2cf89790d3d 0x1a7e180833a8b3f 0xd22351c3010671))) (q (q (w 0x223a4bcc2950626 0x1594105488f8a4a 0xc3c14a83489487 0x291e1108612948b) (w 0x6660cc85530b09 0x182a266c7dd0999 0x57c276460b8102 0x42408681869493)) (q (w 0x292e0588378830f 0x2936011806501ed 0x1afc527c2f30d71 0x294e14e834e94a3) (w 0x1b2252ac2f90d7d 0xe5c4f34a5785f2 0x296617886b893cf 0x5b252dc2f50d91))))) (q (q (q (q (w 0xbd435c4a5d826a 0x298652a86c894bf 0x1462429c36310a5 0x145a531c0b3016e) (w 0x87a28bc0b50172 0x19aa532c21b037e 0x299e3618011001a 0x86a534c0c70435)) (q (w 0x1c5334a339466 0xcc4194848c94cf 0x29b6194831894d7 0x29be1c58069070d) (w 0x20da538c25109dd 0x16444fb48378106 0x68410b4591851a 0x299e3618a6693ef))) (q (q (w 0x15c2539c1a90431 0x1f343014571880a 0x19ac3ff8a2294eb 0x12c42474a238d6e) (w 0x841a74a778342 0x86c033821694f3 0x29f62a7816c94f7 0x39a53fc0b1110d)) (q (w 0x231a540c0af0786 0x242c4604a83806e 0x2a1e0ed88c0950b 0x5bc242811f1509) (w 0x17b42f2854f0bde 0x17be11789268bdb 0x246e14e891b1211 0x8bc44388a911e1)))) (q (q (q (w 0x13bc2f989bc9153 0xe22478c2210bae 0x1f4c45849279082 0x11b443c88cd023e) (w 0x231a3e9c8b308d2 0x22c643b80990136 0x26f646d85f1116d 0x175e2eb88fb07e1)) (q (w 0xe34175891b0091 0x283c26a404988da 0x244450f8916941f 0x287e21f84269223) (w 0x22ca542c45f1165 0x7040d74a8988ca 0x244e48984849517 0x29361a48a4d069d))) (q (q (w 0x1b7406580c9118d 0xe3c50186571152 0xe341c3877d0156 0x242414a82e71186) (w 0x21dc43e84f506a2 0x117c3bb8719008e 0x235423688cd077a 0x231a546c8b308ca)) (q (w 0xe0c03080cb1236 0x2a3402388b310ee 0xd943e9877a9237 0xd2446087d386a6) (w 0xe3416182e71162 0x11c43b887d121e 0x22cc22f87770e32 0x2a3e546807b077a)))))) (q (q (q (q (q (w 0x22cc43b83450091 0x2a3c0238383151a 0x195c454877c8093 0xd2414a8a031082) (w 0xe3c48d86dd0092 0x11c43b887d09ea 0xef422f87770e32 0x119446a846d119a)) (q (w 0x12654780ab1166 0xaec46087d312fd 0x21d41c388b1118e 0x1ec54780610092) (w 0x21f422f8777151a 0x1c6402388b310ee 0x27343be4049877a 0x11ca1a2c43f0882))) (q (q (w 0x1eec1a289030bda 0xef43bc82fb09ea 0x11b446683850686 0xc3c232887b11aa) (w 0x21e443b80470092 0x23d22f6c8b308d2 0x7ac0fb88c10ae6 0x13bc22b81c3000e)) (q (w 0x21e423688cd09d6 0x21f41b288b308d2 0x21dc2f683bd0e32 0x1f40c9805e8ae7) (w 0x15f407f851300de 0xae4063858f0cae 0x4f409f81370dba 0xdcc1718425084e)))) (q (q (q (w 0xbec340876f0e2e 0x233405583bd0ef2 0x119443d88d508da 0x21dc0238049061e) (w 0x17dc459846910f2 0x15ca02fc5f511ae 0x193a037c5ed09a6 0x47c54340ff89ea)) (q (w 0x23342348879022a 0xfc22b9c8b308da 0x12140c585730b86 0xbec27a80ff0bea) (w 0x119443d83bd0ef2 0x21dc0238049061e 0x163e459846910f2 0x109c2e1c5d502d5))) (q (q (w 0x161428d81370bab 0x62c0dc84a10ae6 0x101c02f848508fe 0x1bc3be84410b1e) (w 0xd941b682cd117e 0x1c5c43e80170bda 0xbec340876f0e32 0x23341a183bd0ef2)) (q (w 0x119443d88d508da 0x21dc0238049061e 0x17e459846910f2 0x17c463803705d5) (w 0x21dc1a083111166 0x17e0238049070a 0x1be02388b50715 0xe2a203c4691165))))) (q (q (q (q (w 0x17c02388b305d2 0x109408a85d685d3 0x231c3dd83450052 0xabc15d82c306ca) (w 0x21e443d82e90716 0x17c03788d5080e 0xef438c88b310fa 0xd04023830f0622)) (q (w 0x17e02488770686 0xef402f8a850eed 0xbac00e8a8280bf 0x22cc14a834f00df) (w 0x21dc02380490622 0x22cc1a3806e85d3 0x21dc02380490622 0x158c478877c80df))) (q (q (w 0x10fc09e85ef084e 0x31417086dd0cae 0xa7446380350196 0xc4417d806f069e) (w 0xa2405588cd0ef2 0x2354187887b05d2 0xe2c234887908ca 0xc2402f88b308da)) (q (w 0x21f402388770092 0x1df201ac3bd0e32 0x171446d89bd12ae 0x233443d811f07e2) (w 0x11b4201877710f2 0x2304156845f08d2 0xa2414a834f1162 0xaec161838511aa)))) (q (q (q (w 0x17c01a82af116a 0xc2438c88b310fa 0x11c024830f0ef2 0x1b7201ac3bd10ee) (w 0x11b4466813d13de 0xc3c18883bd1166 0x12401a838110ee 0xfd202fc135008e)) (q (w 0x1352037c11f1012 0x126420187bb06ca 0x17c447d847f07e2 0x20943f185470a92) (w 0x1de417d871910fa 0x117c3bb8381061e 0x11b4466811f077a 0xd4459846910f2))) (q (q (w 0xb8643b80470092 0xb843be84410ba9 0x117c3bb81c900be 0x11b4466811f077a) (w 0x17e459846910f2 0x22cc02f84650ee9 0x139c019405f877a 0x79c0f588b109c6)) (q (w 0xd940f0834f09aa 0xe0441284030f76 0x11c42082950092 0x22cc01a871910fa) (w 0xce1de877710ee 0x4d409e818b1155 0x153c2f88171090a 0xbec1f885cb0b8a))))))) (q (q (q (q (q (q (w 0x235401a83810ef2 0xc3c1de8a8910f6 0x21e443b80470092 0xba60c486dc85c3) (w 0x15cc4588039043e 0x153c2f884850316 0x1de417d85cb0b8a 0x21ec46a80350702)) (q (w 0x11c024830f1512 0x23341de887910ee 0x17e21a2c8b308da 0x8f424288f50c3e) (w 0x144410d81930442 0x4dc09f86dd0a36 0x1c5c27a8135027a 0x1de417d86810ede))) (q (q (w 0x2a2443d88d50702 0x11c43b8049061e 0x48408c83bd006a 0x1c406a419390f2) (w 0x149c28d852f005e 0xb4c22185470572 0x64c2a2816d1142 0xa442c4858b0a7e)) (q (w 0x464090834507de 0x1ddc466803305c2 0x195c175845f08da 0x21f442083ad052a) (w 0x1c5c1b982e3078e 0x23541c786810ede 0x2a2443d805f1182 0x21e418783bd0e32)))) (q (q (q (w 0xd41bf88b308d2 0xce43b80470092 0x4f42fa89130db9 0xbec2a280ff026a) (w 0x235401a83810ef2 0xc3c1de8a8910f6 0x21e443b80470092 0x254c2fc4071919a)) (q (w 0x62c0f3848511ea 0x7ac09440d583b6 0xeac32b80d51206 0x1eec507834306ca) (w 0xbec43e80710806 0x21ec02f88c10ef2 0x1df42208879061e 0x11a454488d50066))) (q (q (w 0x11c01a837f1166 0xef438c804910ee 0xcc22f87768067 0x22cc23683bd1166) (w 0xd603180fa8067 0x125c24681c10355 0x12615382a2808f 0x1ce202fc3510696)) (q (w 0x3563bb807185ea 0x125a07fc30f092d 0x64e187848d0382 0xc3c0c981ab092d) (w 0xb8609e87748573 0x1b721a2c7bb0eed 0xf3421542e185c2 0x87c11b81ae8757))))) (q (q (q (q (w 0xa5c14443bd8436 0x110e47e8a06880f 0x128609081191135 0x13bc27682df0769) (w 0x14461e7847e89eb 0xa461328a390521 0xd3a297c5f10905 0x265229fc2ab0552)) (q (w 0x58c0204437886e 0x84024404182b6 0x13b2010c3510696 0x86c10c84310b76) (w 0x58e24d84c88093 0x8622a2c4af0919 0xcac1c5456393be 0xc6a2b9c9970636))) (q (q (w 0x47c3b9431b8656 0x63411482068b13 0x4f41e78426831b 0x162e08a890a8453) (w 0x1202152c2a70549 0x12bc4b0458f879e 0x10f410781aa8b8b 0x13ac27682db037e)) (q (w 0x83c21e444d889a 0x83e27584ed06fe 0xe2a1bfc4e91195 0x10c41bf84ef0422) (w 0x19d4402820f085e 0x1ac226827106ca 0x29ac257848f091a 0x6ac1078a2c86ff)))) (q (q (q (w 0x29ac1bf811107ce 0x123c246806b089a 0x914276420f895e 0x6f41f28689089e) (w 0x83c49d84d5100a 0x123c246827100d6 0xbc4379420f895e 0xbcc3bb437f8df2)) (q (w 0x20430e444d8e86 0x5ae41d816a8baf 0x1c0a2f6c11f1079 0x162435f45ef85e2) (w 0x17de04087c88b13 0x167a30fc50904bd 0x296c35c464f91c6 0x1b5c05686508f93))) (q (q (w 0x1b9c056865e8fa7 0xdfe1bf87028fc7 0x202638182f90df1 0x254241dc7d90ee5) (w 0xbc439a483d8066 0x238427b48778eae 0x34003858090f3 0x5ec003487b8f0e)) (q (w 0x5ec344487d82fa 0x1c337489b82fa 0x1b5a337c6e1001a 0x4433748a185e6) (w 0xe04195831c8cdf 0x13b419984bc9153 0x4433948ab89e2 0x22c637e8007001a)))))) (q (q (q (q (q (w 0x22ce247899f1005 0x22d637c82f30de5 0x1bd22dbc5b70995 0x85a45fc6ff051a) (w 0x91450948c18386 0x232e47384bc918f 0x54416f846108b1 0x233640384ef09da)) (q (w 0x1b7246aca2509d5 0xbe43c248e19142 0x23c6179874891cf 0x230247ac2f30e89) (w 0x4bc0bc48c1837a 0x232c25d490b8262 0x22be17988ae8977 0x1992465c2f90cbd))) (q (q (w 0x13b2332c395072e 0x16cc247491388ae 0x254617887689237 0x254e33183630c41) (w 0x26563b583630c65 0xb224dec53f0835 0x164a164c38d121e 0x1df22c9c3770516)) (q (w 0xbcc38c49df91e2 0x289609181da941f 0x7c4516c1f7000d 0x1fae3f5875e9473) (w 0x2314541c8af1159 0x2a1e2688478950b 0x18ba544c2f30e6d 0x1d1a546c36305e2)))) (q (q (q (w 0x2a365468a8f85e6 0x1f0a548c3a30ed9 0x2a4432a4a93951a 0x23ac3a246658cca) (w 0x2a4617c87a291d7 0x54254ac47709d9 0x11741ea4a9788b6 0x12bc2764a9988b6)) (q (w 0x2a761e786c49537 0x18ba54fc1570435 0xb7c22c4aa185ea 0x13bc276814d1547) (w 0x2a9e179862e954b 0x1cd24d4c4991351 0x2a243af4aa985e6 0x1da417a87369557))) (q (q (w 0x17a633285e8955b 0x13ba557c2f30e81 0x714551c4ed1546 0xd2c4bf809c9563) (w 0x2ad620284729567 0x22ea55bc24714d1 0x11e245dc44b1396 0x117420d49cb8826)) (q (w 0x904276441b88f2 0x142c4a34ab98972 0x11e255ec0331577 0x236c2134abf8262) (w 0xdea560c13d0c2e 0x31c1c44ac38566 0x171e2e383ee958b 0xc744eb80050545))))) (q (q (q (q (w 0x29b61b28a6c958f 0x1eaa564c13d084d 0x21a6434877d0a06 0x208649988210df1) (w 0x186a499c50b1291 0x189a3edc3cf0fb6 0x1632565c6cd06b6 0x18d2566c62306b6)) (q (w 0x1dea567c35706b6 0x2b46567864106b2 0x2b4e3a683630c61 0x704245806b0361) (w 0x2b44569875a8363 0x2b56547877a95a3 0x260242bc8571025 0x5256bc3490552))) (q (q (w 0x1e0451c800d0022 0xf5a51cc1f703e2 0x9cc2d943d784e6 0x22a603488a88b67) (w 0x2902567cacf15a5 0xf0c4c74a4184de 0x1a260088688931f 0x1a7a2b3c4f90acd)) (q (w 0x26c512469f877e 0x256e1e0895a944b 0x39a4e4c3c31391 0xf0c3fe4ad38792) (w 0x28261e38a0895b3 0x29b24f2c3c713c9 0x140455a4a6d84e2 0x2b6e285825a956b)))) (q (q (q (w 0x253a3fdc0090ff5 0x220c4c9494f9056 0xc36138830c9327 0x25123efc5010fbd) (w 0xf1c4b3494589f2 0x15be27f856e92cf 0x1282429c50310a5 0xf7434a44a181de)) (q (w 0x20de1e388368d2b 0x2802071c3c501c5 0xf242f54a019056 0x2b76282825e8bd7) (w 0x1360268003009d 0x13e05080050145 0x1a8a050c1130d11 0x14044e940a3877e))) (q (q (w 0x1a261dd89e6877f 0x1642347c3c10d1d 0x13fc4fa4591878a 0x16861e285a08d47) (w 0x19ba2b8c5090ae1 0x1304247466f8dc2 0x744e749d3933e 0x279e1c78388939f)) (q (w 0x19424fac3cf07e1 0xa341f94adf85e6 0x1d24146879687e7 0x2b8e17a873e95c3) (w 0x2b963cb84050f55 0x2b9e3c984050f4d 0x21f400680110ad5 0x163243ec17d02f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c003800d0022 0x1d6424d875c95d3 0x2bb6159842a95d7 0x137a577c32d0695) (w 0x3b238ac9c90e2a 0x18410c4af181ae 0x2bd638e821895e7 0x2bde11b810d110a)) (q (w 0x10aa57cc1a51165 0x114c27845d98bb2 0x114c25d8a2e95f7 0x1e1c24d878c95fb) (w 0x126c43d478d8f16 0x34008858d0e66 0x85a57fc78d000e 0x1d12580c17903aa))) (q (q (w 0xbd43a44b0385ea 0x3400880fc960b 0x282583c3e3000e 0x4407b4b09833a) (w 0x12fa585c113001a 0x126c3d0432d865a 0x126c36644bf8f4a 0x24461998910961b)) (q (w 0x1232587c069092d 0xc3c4bf4b11861e 0x2c5603f85189627 0x265a58bc0c70715) (w 0x4345584997858a 0x16ec45484ee9563 0x216415389008b77 0x1612480c34b06a2)))) (q (q (q (w 0xe0418c4b1985de 0x22ac2a884bc9637 0x18410f45519546 0x15440af88aa963b) (w 0x279e17d89e6963f 0x159e27c860f0acd 0x183e1bc89a909bd 0x73a4d4c357128d)) (q (w 0x7c45834b21832a 0x7ac5834b2383ee 0x10c40a84b2583c2 0x862593c15b08d6) (w 0x26244b04b298482 0xec01f88f89313 0x3400380149657 0x29ea00ac7810022))) (q (q (w 0x1c07c4b2d828a 0x2c1c4e94b2f8022 0x19e2598c1e703c6 0x1cf4008800d000e) (w 0x1cfc08f86b89667 0x2cde2a78188966b 0x195259cc8270311 0x39c56c8b3b815a)) (q (w 0x12042f98534967b 0x4f4056865c967f 0x14cc40d82070412 0xacc3af4b41967a) (w 0x2ec59d4b438e72 0x2b242ab81cc9677 0x11843334557823e 0x7dc0f884530ccf))))) (q (q (q (q (w 0x6541e78556968b 0x155c51e866e8aaf 0x3e45a2845d0ad6 0x1c00a885b0b02) (w 0x44c00680a10022 0x112c2298a67160e 0x79c0f883e7087e 0x47c44a455783ee)) (q (w 0x225422d8a38912b 0x21ec51e866f1473 0x3ec07c856b10b6 0x44c58381e714ce) (w 0x21ea5a2c1f103ee 0x28e6402885b1472 0x2c1c0f38a670406 0x13b25a3c1f103ee))) (q (q (w 0x2d1c3708b49847a 0x2d1400383e90efe 0x2d162ab81f703e2 0x1dfc5a48a390cdd) (w 0x155c5a2800d07d2 0x7dc58381e714ce 0x2c443c34a3983e2 0x542758895076a)) (q (w 0x79c533824f08b6 0xdbc3bf8285160e 0xa041f284d5050e 0xfa45a4866f03f2) (w 0x7dc2ab8a390022 0x441f484ed03e2 0x7dc0f885571472 0x7dc0f8866708ba)))) (q (q (q (w 0x23c04086308503 0x60454384ec86df 0xa062ab8281049a 0x161c34183970cfd) (w 0x4400386828aaf 0x20c35d4631801a 0x18e21b7c36f0c4e 0x2b62333c11f0102)) (q (w 0x18c2341c16d0fe6 0x1c2b546318ee2 0x28e63bf800d0022 0x152a43dc01110f5) (w 0x47c0b54a87823e 0x1b3408f8794968b 0x1a0e09e8682968f 0xc3c48789010711))) (q (q (w 0xaa415587ac9697 0x3ec1618ad68553 0x1eb424883f900c6 0x290419989371626) (w 0x2d2c47c82a90512 0xc3c1c4890f11d2 0x268e1e489a2969b 0x289a5a7c4fb0c35)) (q (w 0x47c2ac4b51815a 0x2d560d089da96a7 0x152a5abc1490fd9 0x12e4436454b8066) (w 0xcc0744b599042 0x247648e853696b7 0x135229cc0330a71 0x1e3a5aec3e907ca)))))) (q (q (q (q (q (w 0x5bc0c486c7023e 0x142428287a296bf 0x9c413d899296c3 0x51c3f64b6384e6) (w 0x13fc38a4b658472 0x1242119c2330736 0x18c1a544ff834a 0x16cc21c81508e2b)) (q (w 0x2436086890c96cf 0x1d321bdca4306f5 0x1f742644a4385f2 0x2da62bb8ada8fbb) (w 0x1d5a1cfc39f0d29 0x1540cd4b6b9486 0x2de05b850c8337 0x2db624b899f0631))) (q (q (w 0x183e422885f0c1d 0x14325b7c4fd0e99 0x24cc37a4b718116 0x25225b9c0330e9a) (w 0x23742394b758a0a 0x2b443ea48dd8992 0x2de61cb8a4a96ef 0x2b725bbc03316ed)) (q (w 0x116c3aa4b7b8ada 0x12bc2774b7d8eae 0x18560ca861496ff 0x2daa5c0c4e309a9) (w 0x1f845694b6b88c2 0x2e0e126867a95a7 0x2da206c40d07e1 0xcc2f640b78166)))) (q (q (q (w 0x45c05b8514970b 0x6340b8822d023a 0x148c2a7897b040e 0x21c5b840b789ee) (w 0x6361e983f0823b 0x184a116c13d10f1 0x21e628583d38066 0x13ba4bdc2491705)) (q (w 0x4f41034b718966 0x7140e184ec840f 0x2e1e01989489707 0x204a5c4c3cf0909) (w 0x67c4ed4b8b8122 0x2e361c784ee833f 0x10aa2f0c5e10891 0x2e3e1e7861711b6))) (q (q (w 0x177246cc2b311b1 0x17bc3794b91966e 0x87c0ac82549727 0x14b405f4b958432) (w 0x1fcc0b840bf8a26 0x1fce09a852d81d2 0x18225cbc2fb09fd 0x229a304c08f12ca)) (q (w 0x2bc49e48a7851a 0x36c06b821892cb 0x2e6627d877681b7 0x2e6e1e583951511) (w 0x1e624dac3951369 0x23c25cec74105e2 0x345974b9f9736 0xf9c27641138226))))) (q (q (q (q (w 0x2e862578674965f 0x2e8e008800d0199 0x2744144845109e1 0x9141208630974b) (w 0x233e4678482974f 0x13b25d4c9b90cb9 0xe5c4b24bab838a 0x297652e821692cb)) (q (w 0x85a41ac83513c9 0x1e1c43d4af595ea 0x21ee1228afa8f0f 0xb7601f843505b9) (w 0x1da25d6c3b51061 0x1da25d7c7a5072a 0x177a5d8c65f015e 0x26e43b445df8a1a))) (q (q (w 0xe742c24bb38cbe 0x142c37a439d8742 0x14641ce43a18e9a 0xd561aa8584873b) (w 0x194257dc25315f5 0x131a5dac7370162 0x3321eec3e107ba 0x194a5dbc003000a)) (q (w 0x2ca25dcc74b1372 0x19e25ddc00d1612 0x3725dec0cb0192 0x1e7203bc07704a2) (w 0x2d1c0b740dd914a 0x22961228b5684a3 0x268a5dfc2f10f41 0x29725e0c26504ce)))) (q (q (q (w 0x297629b818b104e 0x39a5e1c86d12a9 0xacc32e4bc5923a 0x2efe5df8744978f) (w 0xfca5e4c2f10dcd 0x11043a143f3823e 0x442c34bcb8e82 0x1b5a2c3c00d000e)) (q (w 0x442c14bcd9792 0x1b525e7c00d000e 0x1b5634687830e4e 0xe4c5e8c3910b09) (w 0x1e7c1ca876697a7 0x2f5e12280a097ab 0x2f6610b818b03a5 0x48417ec2fd0af5))) (q (q (w 0x1f6c19c82b50562 0xa341ab8a0b1412 0x1864419861b102a 0xad609e898c8563) (w 0x176609e85d9131d 0xade05c82b706f9 0x27d24c6c1570225 0x2cf436d49f5823e)) (q (w 0x2f6e1268afc9413 0xba627b854f05d1 0xa043ce4bdd8eea 0x22b25efc79f0f32) (w 0x1b92456c7390502 0x60457447fd8ffa 0x9341248b0697c3 0x9341248ae897c7))))))) (q (q (q (q (q (q (w 0x4341248aa297cb 0x71e0e3848e97cf 0x1eac3318a7f0ed5 0x221a53fc6eb0f3a) (w 0x1bac3d58663015a 0x2fa65408a08910f 0x1e925f5c4fd11e1 0x1e625f6c50709fa)) (q (w 0x1bb25f7c6e7027a 0x25c43b4bf195b2 0x192e5f4864a97e7 0x1d245f4c2f50f49) (w 0x1ff63fe876697eb 0x19625fbc3971351 0x2b643144bf99372 0x1c33f4bfb8c66))) (q (q (w 0x2f3a008c011001a 0xa343c8467f8f0a 0x18bc1b18746979f 0x425ffc2f317fb) (w 0xd8c37540118ec6 0x26545fd8ad91803 0x2ffe5ff83ca97f7 0x2c24601c1131479)) (q (w 0xd8c3d54c05909a 0x17a44a34c078c86 0x300660086289813 0xe8e32883a30e91) (w 0x302e1e5839511e1 0x301a5d7c2f9175d 0x302e6058bff072a 0xf2a606c0af0ca1)))) (q (q (q (w 0xbc45994c0f9526 0x2f2c3a44c118cfe 0x1e1e4a287869797 0x1d743ad8aeb09bd) (w 0x305622e88ae9827 0x19d260bc0a110b5 0x10e444b467594d6 0x200403084db127e)) (q (w 0x20da26dc09f0016 0x4345ed4c19851a 0x306e54c8af897b7 0x24aa60ec23916ad) (w 0x774089401d803a 0xa045ed8b09042e 0x264a60fc23d109a 0xcc44c04c2194d6))) (q (q (w 0x8b2611c80304fe 0x1d543ea894709b2 0x1d7436c875b15a2 0xc3c6118b10845b) (w 0xf544e9818b045a 0x2d8c0ee845d08b6 0x269405288af03ce 0x136622f8890845b)) (q (w 0x24dc3d682e7070d 0x264a173c30f14d6 0x11a41ea82e703ce 0x136423282e7861e) (w 0x2df2116c9a5045a 0x14cc42f8ac305e2 0x1cd405d839515b2 0x13663a5875d0db2))))) (q (q (q (q (w 0x1a3a36cc45b115d 0x2ccc00a8697072a 0x16d45cf4b7d8022 0x10405580e70a62) (w 0x9f423c80fb058e 0xd4c1a083710052 0x1db44ca8b9a8083 0xecc06f42c79816)) (q (w 0x3ec151804304fa 0x115402281648087 0xc14c81530512 0x1f8407380ab0086) (w 0x1041a782c70b7a 0x43c0b3824b009a 0x25b453f40418302 0x14cc298881b0b6a))) (q (q (w 0x2ec4af40438bd2 0x10c5fd864b1412 0x1db2021c0a50bd2 0x26f4020404597e2) (w 0x7540eb8b7d00f2 0x11bc1ea88b303ba 0xc4c1858043182a 0x79c5b180a505f6)) (q (w 0x8b44d284d90db2 0x29ac4c0404182ce 0x30541ea899304fe 0x1b640f38b630082) (w 0x78c4d2822d09b2 0x10e5d783ca8083 0x254a026c2f90f85 0x13203ccc0112ba)))) (q (q (q (w 0x117c020404d814a 0x1f5c02680428083 0x1060f38041045a 0x2cc2021c28306e1) (w 0x69406fcc1d03ba 0x3f404d887682a7 0x8e45b2821900c2 0x79c60d89d3160e)) (q (w 0x5960d2815315ee 0x79c57c83fd07a9 0x11a41ea41d59256 0x7540f3816513a6) (w 0x54e0d2815315ee 0x59604c809b01f9 0x59c02081e302a5 0x1e1c5744041934a))) (q (q (w 0x221c3ce41538d2e 0x2b444a2875883ab 0x17a116c75d0eb6 0x14035845d08be) (w 0x54a141ca0703b6 0x2a3a0a9cae906c6 0x117c47888f5128a 0x4a4013834f06a6)) (q (w 0x59c116828308ba 0x26940208a1103ce 0x25143d04129814a 0xb1e17c82838f4a) (w 0x79c02684559522 0x1e7a026c1290082 0x132094c6ed027a 0x56c519404d83c6)))))) (q (q (q (q (q (w 0x8e43f8852108f2 0x8b40a989bd0302 0x26940528a1103ba 0x104026845d03ce) (w 0x54e0ce8af6809b 0x22ba116c469115d 0xa0c3d144d9809a 0x136623484d88507)) (q (w 0x10402681e708a9 0xbc2bd404d83c6 0xd3c14582e5059e 0x1ec03e807f01ce) (w 0xd7c1a98bfd0c3a 0x1a4c39780a515a2 0xd3a22ac3630f12 0x11943ce429b8536))) (q (q (w 0x247c0c58485079e 0xd2c1a782fb053a 0x16542f884551422 0x1e9c3f886170a42) (w 0x13640f38ad10f7a 0xd4c02080a502ce 0x1060f1804d06c6 0x114c026c18108f1)) (q (w 0x1d6c57489bd08ab 0x126451744d98502 0xa044bd867b16ee 0x284003891e8c97) (w 0x2a640cf84550cf7 0x1b6622e8281137a 0x2c44276824f0769 0xfa414283e71062)))) (q (q (q (w 0x136432589d90db2 0x67c22e81671422 0x2eda325c1e31532 0x19ea376c0d70702) (w 0x78c1408bdb1062 0x251c1c78a1103ba 0x104325816708ba 0x307a325c0a5134a)) (q (w 0x284426c476d83c6 0x117454c819f03c6 0x4b44ea84ac89b3 0x149c13a85cf0bf6) (w 0x23ec215842705a6 0x185c30c88db0be2 0x1e9c22e87bd079e 0x135c0b380dd09b2))) (q (q (w 0x1cbc568835308e2 0xa0422d879d0f12 0x265417d85a8825b 0x86407f84970156) (w 0x117c0d28a9917fa 0x1e74096823d0eda 0xd7c1b18ad108b6 0x269405282810c96)) (q (w 0x27641b8412d8082 0xd2c1a882a707f6 0x8b6096822c84eb 0x28d226cca491545) (w 0xa9c1b84527849a 0x240a2d4c34b06a2 0x29341b8827d0596 0x22ba165c003053a))))) (q (q (q (q (w 0x223c3ad45cf825a 0x247a2fdc7530eae 0xb2e42c81db0596 0x1ff42de8b370fe9) (w 0x13bc1c7853b0796 0xa145d6453b849e 0x14ec27a824d0142 0x16a418782cb0362)) (q (w 0x11941ea85fb13b2 0x7740f381e30b9e 0x2940b3822d1422 0x14ee020812d134a) (w 0x11a4325c1e71525 0x15f42b4476d814a 0xde40da82350726 0x217c15a820b16f2))) (q (q (w 0x2ec3e285331036 0x125c0aa899505f6 0x3743ce8ae901fe 0x2b44600872f0f12) (w 0x67c0f381e303ae 0x1ec325846507aa 0x8d626b825702ce 0xb2c14481b11225)) (q (w 0xd2c4ec8295061e 0x1cc45f28ae9069e 0x79c0f18ad10f16 0x192c23283d5033e) (w 0xd7c1b1876d046a 0x2940b3853b06a6 0x149a0d8c12d0082 0x8d6126844f0976)))) (q (q (q (w 0x12b417d8a110695 0x10ac169857f0bfa 0xf3c46d85f11592 0x1e2406e879d0c2e) (w 0x30043de87a70e5e 0x2232165c46515a2 0x20941c483470686 0x20ac03d89690156)) (q (w 0x232457784bc8687 0x19ec12684ef089f 0x421a1c8310686 0x93c126867b17f2) (w 0x187403d844f171a 0x22444a3838f0686 0x78c20b81dd02ce 0xd8c165434383ce))) (q (q (w 0x79c1a1835306be 0x59c0d8822d0b9e 0x10426b89a5014a 0xe3c4c141b1825a) (w 0xec0558b27135e 0x8f43f681a50432 0x67c0f18112845b 0x21342378c1d0872)) (q (w 0x1632165c23d0fda 0xd8c5688327141a 0x2c9c1168a9b06a6 0xec05281670596) (w 0x8f43f681a50432 0x98c37680f8845b 0x9c44008343935e 0x54449f815b02ae)))))))) (q (q (q (q (q (q (q (w 0x8b4232846907aa 0x6943f682190076 0x6c411e812d02ce 0x2404277422d8082) (w 0x16ec1a54417889e 0x56c10b89e103ae 0x12b62a888ab15a2 0x75c2dd84170bf5)) (q (w 0x115c0ad821713c2 0x54c0f385511156 0x11a411e884d08ca 0x79c25644bb82ce) (w 0x12ec1a9846502a6 0x6c411e822d0b9e 0x59c4d28041025a 0xf5457c4041814a))) (q (q (w 0x56c0348342825b 0x1fb449f821902ae 0x6c611e81a516ca 0x163a116c45f154d) (w 0xd0e3d08799097e 0x8b2256c7e301cd 0x79445e804103ca 0xbc43a040418082)) (q (w 0x12ee1a9896e845b 0x161a29dc3cf116d 0xd643ab45698cb2 0x10dc535457d8c7a) (w 0x10de1878b130b52 0x1ee22c3c30f139d 0xf945a6424b8496 0x173e3bf887c8b1b)))) (q (q (q (w 0x2de22fdc1c31561 0xf0c15b45fd8776 0xf0e1408bda856f 0x2bca11ac10d0469) (w 0xf14505464b80c6 0x6760ce89888cb3 0x2682376c10d15f9 0xf144c243c7878e)) (q (w 0xf7e1ef85e0878b 0x26d22f0c8e9146d 0xeec4b2476d89fa 0xf261e4861c8f0f) (w 0x2b0a3c4c3bb1371 0xeec3b643c18782 0x1db6175846e8777 0xd0e3d183430f21))) (q (q (w 0x99439580a30e1d 0x1cae0ad81128147 0x1d0a3c5c0a11805 0x10b41ea47b985e6) (w 0x1fd60ab81508fc7 0x10de187843700bd 0x78c1308b2f0cf5 0x113e1e181dd089e)) (q (w 0x1642400c4410ee9 0x164639c875f1686 0x206e42f85f1136d 0x13dc3f089850c69) (w 0x1043a6804103ca 0x21f6063887290ef 0x1caa443c5250bc9 0x22ac42689e103c6))))) (q (q (q (q (w 0x118c3b9488d847a 0x2a8431e48918eea 0x22f6138848c916f 0x221e22088871569) (w 0x78c4e081dd0c61 0x29ec06180fa9193 0x2b92478c92f042e 0x2b12481c4cd128a)) (q (w 0x8ec534491385f6 0x1fc42908b3c92a7 0x257e2208ab492bb 0x2b3c4b2c7bb0999) (w 0x98c0ab8c0492db 0x25ee0ee823d0fda 0x260e32d80b10ec9 0x1de43ba85910ee5))) (q (q (w 0x222c10d45918e9a 0x4270488b828a 0x13344818ae689c3 0x2616230859e9207) (w 0x21dc2cf498990ee 0xa0e48182829343 0x25b2481c5b315f1 0x2b4426684050fb2)) (q (w 0x5541cf894692db 0x19fc3bb84a7094a 0x1a3439387a50f22 0x2b4426687d512da) (w 0x7740f281e30fd2 0x1df41ab875c873f 0x167c235839e894b 0x116c096439f90ee)))) (q (q (q (w 0xe7e4c4839e825b 0x1dec3be88870ee9 0x167c02087770ee6 0x126c3dd87dc899b) (w 0x1de43bb877b0efa 0x1324202877e8fbb 0x19fc5748aff0cf6 0x3a4055807b13f2)) (q (w 0x1fc4300852101ce 0x13340ee81e30a4a 0xf540a989d2899b 0x13340d280df034a) (w 0x9b413d899081bf 0x544af867e899b 0x173e0bd817d0b9e 0x2bfc26484051471))) (q (q (w 0x29e4025467b8cfe 0x24bc10b803703ae 0x2c040a2823908da 0xd4c2f2839f0b9e) (w 0x19ec0a282390506 0x149430081dd03c6 0xa2c4dd404b81be 0x2b941e783ef01d2)) (q (w 0x1ea43d2879f0f2e 0xe7c14183530096 0x186447d84f70fc2 0x14c03f85128097) (w 0x50c2a180e701d2 0x5544ab84270062 0x1e7457483cf0882 0x1eac3d187950c82)))))) (q (q (q (q (q (w 0x12c3d386930e5e 0x1f8446d81dd03c6 0x59c10184f70c2e 0x119c1ea8af901be) (w 0x1f72018c1e501be 0xa0c24d863f06c6 0x12e29286010992 0x10140258c070fb9)) (q (w 0x1ef43e1828303ca 0x12e3f481e50506 0x18ec44783630ee9 0x11206fc1e5110e) (w 0x180426484991622 0x37c27b85250fc2 0xc41ea839f080a 0x1da2018c83b0096))) (q (q (w 0x1f0c457861105ce 0xc43d2839f0eee 0xc63f4804b03ca 0x146c2df81190319) (w 0x132425385850afe 0xd842e4860105de 0x223c0aa8b4f0a4a 0x1eec39c87170d02)) (q (w 0x1dcc3b786310c6a 0x8244d58a4a808b 0x1dda06fc55f0b4e 0x7740f281e3008a) (w 0x104232847b083a 0xc402584670b3e 0x116018846517ea 0x11401884650f61)))) (q (q (q (w 0x11618783868063 0x352025c22f12e9 0x2774144411988d2 0xc402081188287) (w 0xc6018846b0b3e 0x1df208cc353138d 0x3b20c6c6af0082 0xd4c4ff422f83ca)) (q (w 0x1ec055849b128a 0x14842f8861d01ce 0x1043bc87f10c2e 0x8bc11d818d0b3e) (w 0x104464422f873e 0x8be018822f130a 0x132431a83610d29 0xb4c0c881e5128a))) (q (q (w 0x2b2422384810856 0x1dd424d83cf027a 0x1dcc38b86810ef2 0x180402086dd031a) (w 0x185c2f888db0a4a 0x8bc018845b0b3e 0x1ab4020877a831b 0x636018845d031a)) (q (w 0x2b640558b4b0ebd 0x1874290807b01ce 0x10436e87710fe2 0xe7c0c6812d0b3e) (w 0x1184018845d0062 0xd6c2f340318062 0x22ac21f81e50c4a 0x1aa4202823d02a6))))) (q (q (q (q (w 0x21dc350897d0d5a 0x4b643b86a70062 0x28f40eb85bb082d 0x22ac08384570e56) (w 0x21340a9888d0aa2 0x78c6024153847a 0x54c11a81dd031b 0x4b6018823d025a)) (q (w 0x24fc0c8c2710361 0xec23283d502a2 0x6943f682cb0432 0x4b6018823d025a) (w 0x78c37681dd1809 0x6440a8422f847a 0xf5410c84970076 0x8bc22d81a50fda))) (q (q (w 0x4b6018823d025a 0x8f458f81731109 0x222c457859082e7 0x78c602846d15a2) (w 0xc411e81dd03ca 0x16ec0104191825a 0x1cac51e8b0103ae 0x7740f188ab111a)) (q (w 0x8f4426846d02e6 0x77458f402188ce 0x8f4010819104c6 0x86018812d08ce) (w 0xf544ed81450319 0x8423381a50fda 0xc411e812d08c2 0x167c0208bdc8043)))) (q (q (q (w 0x26fc2b4412d8042 0x78c3f885210cde 0x179430088dc82e7 0x28e45748525080a) (w 0x8d40ee81e30cfe 0x5ca0c6c031025a 0x8d40c6824f0492 0x4b60108031025a)) (q (w 0x1d7c0b9c18b0569 0x132424c8b11091e 0x13dc30c85230f9a 0x1ddc3bd87750f76) (w 0x21dc02083d50dba 0x63609680210b3e 0x3a43af807b086d 0x132430387e115b2))) (q (q (w 0x18c43dd85270932 0x78c36e87770ef6 0x63423281dd03ca 0x842cf88770082) (w 0x1dda010c031025a 0x4b63d1875706ae 0x1cfa0c6c88f0ee5 0x1f9c0c682f1111e)) (q (w 0x11b4226802108da 0x162c1fa418d8042 0xd3c17d828b090a 0x79454641918696) (w 0x84236807108da 0x7943e14021831a 0xf02010c18d0042 0x117c39c40718162))))))) (q (q (q (q (q (q (w 0x1b620c6c07b0792 0x1dc40c6844f03c6 0x104010803110ee 0x21c4318418d8b3e) (w 0xc40c681e303ba 0x11842cf80410042 0x21dc49a40218042 0xc4234846302a6)) (q (w 0x121c1a841538042 0x1c640d883fb02ca 0x23344d0859f0082 0x1fb410c803b02a2) (w 0x118c11e8153034a 0xba2018c0310042 0x104448859f0082 0x841f580310b3e))) (q (q (w 0x54e0f1897a8063 0x1174010846b0061 0x51408940218042 0x9dc13884cc8063) (w 0x6c61e78190831b 0x180431f840502c5 0xd8c3de8c070f86 0x16a20b1c2830a4a)) (q (w 0x69c04c84910662 0x21520ebc313064e 0x15c42c1422f8132 0x22ba11ac56b0ce6) (w 0x6744e942838586 0x6760d2896b07aa 0x136c15ac8fd1255 0x2b6a169c1631206)))) (q (q (q (w 0x1c0c3d286e7044a 0xb9e292856d05f2 0x247a169c02105a6 0x24f2174c1a30132) (w 0x2ac06580c30cca 0x67211ac235033a 0x8d41b18623143a 0x240c0eb891f00f6)) (q (w 0xb4c0108163034a 0x8d601082e682c7 0x23f450d416382c6 0x27f448f42d38122) (w 0x126c173c0970696 0xbbe38487050dea 0x15b41ab83530c3e 0xd8630b85f10a4a))) (q (q (w 0xbba1cfc09710ad 0xd82177c35706a6 0xb9c09643618042 0x17c41b084bf0f42) (w 0xb1c1a981630c2e 0x1c244af870085cf 0x25c0d843618dfe 0x119c4a483608363)) (q (w 0xd8629285e50042 0xd2c3cc82fb1431 0x1e840968467012e 0xb9c1b08791097e) (w 0xb1e0b182c706a6 0x3022173c0fd15f1 0xb9c0ce80c30196 0xf542328bf306ae))))) (q (q (q (q (w 0xb9c0ce80cb16da 0x240c15a82d3012e 0x58e0b182c7034a 0x126c12d82250dd1) (w 0x31606285e0858f 0xe2a0b1c1630469 0xfc4b08b6d09ce 0x25ac10c821f07aa)) (q (w 0x86c1228bba846b 0xdc4858ba285a7 0x87c12082450196 0xd860d2814b0fda) (w 0x2eea11ac1a50469 0x8d20a3c2d3028e 0x1e2431942358016 0x1e243b242d38c42))) (q (q (w 0x209414444178cb6 0x68c07c4437852a 0x51a223c21b0432 0x25c5c5444f83d2) (w 0x236c1ba88de88af 0x185c55d89690f42 0x8643cc8135034a 0x197c12389f30436)) (q (w 0x2f4a253c7690f0e 0x1fc55d84bf8a32 0x1a343b484a700fa 0x1fe01587830e4e) (w 0xfc1c5838f1575 0x13361108878894f 0x18f403f84a70436 0x8438181630f86)))) (q (q (q (w 0x217203fc2f90f22 0x7a403f44a78442 0xbe43c28163028e 0xe2c21a84ea80ff) (w 0x20b41c787ef0932 0x7a431e443590a6 0x91c1228113086a 0x87c594812d0442)) (q (w 0x68c17484470ac6 0x58c03f85830026 0xbe43c280210e06 0x30c0658bb280ff) (w 0x3240608bb2886b 0xbe403f84350b06 0xd5c1a58b7280ff 0x212c3b4443586a6))) (q (q (w 0x1fc429086e709b7 0x5c41f682e48a27 0x1e645f787430856 0xfb615782c50586) (w 0xfb41c583ad0959 0x16542a788db0a26 0x1fc427b86170a42 0x1e4403f81630b3e)) (q (w 0x2e3a0b1c9ad05f2 0x1d0c232879917de 0xc545b987a10cb2 0xe2c1c482af0622) (w 0x1fc42ca8947071e 0x115c188843487db 0xfb41ab87c3025a 0x26b42c180210a26)))))) (q (q (q (q (q (w 0x1e4403f859f02c6 0x25c03c407f85f2 0xf3c102407980f6 0xbec187863b0c7e) (w 0xe2c1c482af058a 0x1e460083ad12d2 0x1fc4290807b012e 0x58e30b85f111b6)) (q (w 0x8021cfc39f0c45 0xe7c0808105014a 0xe22052c335031a 0x91c2234105875a) (w 0xe7e523821a831b 0x148426d43ed8296 0xfb428944ad8fe2 0xe2a289c0210e06))) (q (q (w 0xa0e4a3838f0506 0x6441e784670f31 0xd4c0968b4b0f42 0x23ec50885130506) (w 0x1e1430b86190be2 0x133422342838f22 0x160c00980210e06 0x81407344cd85f2)) (q (w 0x1d0c1608799079e 0x1d5c3d08339051a 0xabc17d8311062a 0xe3c2568a6f0712) (w 0x1fc42d18521128e 0x81630b85f111b6 0x115c21a831109b5 0x8141ab87c3025a)))) (q (q (q (w 0x160c01087f10a42 0x1fc14184cd0dce 0x2a444d682f90f22 0x251c08c837880ff) (w 0x672102c7f10b5e 0x1ec1024283846a 0xe3c4ce445792d2 0xac422f8650895b)) (q (w 0x28c1ee86450cc2 0x251c2d187cd072e 0x186420b8ba906ae 0xac62cf8bb90fe2) (w 0x133637a8bf70c99 0x8422d82b107da 0x12fc1e542b18506 0xd5c34f808d0112))) (q (q (w 0x1bec33887050dea 0x12fe2dc85a30dde 0x146407980f50909 0x1a7c04680890b0a) (w 0x10fc21440f38602 0x86c2788375026a 0x1ea43cd824701ce 0x17cc2d1852101e6)) (q (w 0xf74308861711b6 0xe441c786190f9a 0x1fc42dc83cb0726 0x3d609a8a1e81e7) (w 0xf3c123821b09e2 0x1d4c3ac87550eba 0x1844051838f01e6 0x1fc42dc85a30796))))) (q (q (q (q (w 0x662079c61711b6 0x25dc240830505ae 0x129457582311036 0x18642f986171826) (w 0x1d3c38785250c1a 0x3d445542318eb2 0x51c123821b0212 0x12941ca823081eb)) (q (w 0x1d643aa83cf01ea 0xd5c1ae87530ea2 0x185c46d84bf01e6 0xac10181c90fe2) (w 0x12fa079c2830042 0x88401587f10c26 0x8415880f313e6 0xe72079c28300fe))) (q (q (w 0x251c30e808d0112 0x1d84389802b0caa 0x3cc3a583570cfa 0x22405f80e68213) (w 0x1c4c015861d011a 0x1d2c3f885210cfa 0x3cc08480cf0406 0x10fc4e681908057)) (q (w 0xacc1e4842500f6 0x19841e7845f0ca2 0x2fe1c783970cca 0x2bc16981b10cc1) (w 0x251c22b835306c6 0x23ec2f988db017e 0x186430b84171752 0x2fe015807f08b6)))) (q (q (q (w 0x1c0438483cf01e9 0x3ce37e86ff0e0a 0x185c46d86111292 0x135c17740f58042) (w 0x25241b180f30c56 0x185c2f988db01ea 0x3d605f80210c32 0x8430883ed01e5)) (q (w 0xa8a079c61711b6 0xd3c18e827f08da 0x3cc1a98a110696 0x2fc07a802b0016) (w 0xd8c177862a8057 0x1fc22d802a817f 0xf2460689688057 0x52c15a845f00f6))) (q (q (w 0x67410c821f048e 0xae03f802b034a 0x3ce01089490ded 0xf3c118402b8056) (w 0xd743a9875501eb 0x4262f4894706ae 0x51e2ab89a91025 0x4244a383570eb1)) (q (w 0x51c0d185630bd2 0x42610181c9099a 0x18420a3c2e90149 0x6620d8c709017e) (w 0x14450b8485093e 0x1e5c39983cf0602 0xe4c5ea875d0f52 0x184405183dd0722)))))))))) (q (q (q (q (w 0x1f343f885a3128e 0x3d2028c6190be6 0x1d4c3ac8755072a 0x1441ab835d094a) (w 0x17cc01081c90362 0xc045c440518c32 0x1cb40c5856b0147 0x158c00987110e4a)) (q (w 0x80c0848051031a 0x18642f98021028e 0x118403f845b0056 0x118454b405180fe) (w 0x69410c821f02b2 0xae015807f00a2 0x1bdc028c52516f5 0x1b42015c02b0042))) (q (q (w 0xac4aa802100a2 0x14942b688b88057 0xae01580f280a3 0x15ca079c45b0e01) (w 0x244a07ac03f0016 0x251c50b864d071e 0x1bfc38083cf12e6 0x1fc22d80210e0a)) (q (w 0x84382849b0056 0x1bfc50c87008213 0x25c1a582fb08b6 0xd5c1b186f50c56) (w 0x1c2424d810906a6 0x42603f80210e0a 0x86a0c6c03f073d 0x3d6474844701ea)))) (q (q (q (w 0x3d20ccc9450b01 0x252408440f5948e 0x23ec2f981908213 0x14ec38041b1879e) (w 0x116c1c785f311b6 0x1c144a386190c2e 0x3ec2b142318dfe 0xe241c58921031a)) (q (w 0x8c44748947071e 0x8403f802b0212 0x1862141c07f08b6 0x18ac07980970362) (w 0xd4c37f87050dea 0xf3c0f4863a81e7 0x21340c58b09090a 0x15b445182190dda))) (q (w 0x6c630c85f30a4a 0x6c43bf844f0f79 0xd8c1c682fb11ea 0x51c0c6845f08b6) (w 0xd5c1b180f301ea 0x42401580210506 0x3ce03f846100fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,981883686357368922),(10,1053941280395296874),(14,8965959893569615552647),(16,1116998822741934174),(21,41210733363338403111089423306722123870),(24,8412557569709665771688),(25,95),(26,873796744135131270),(32,7121267441558950232111),(33,1117012018358452376),(34,1094495670428688586),(35,8966135548799832473746),(36,76473708734147778764562586),(37,1414199006430904349),(38,1085497268139204781),(39,117659959230615),(40,76472675234545006568734785),(47,8486470663288824971398),(55,463924642386993199),(56,104576031414278396255363101),(59,76472675473257231524511897),(60,47524931419262886766112815325792419929),(63,614090803521052000414520320094),(80,1026919683100868776),(81,111829881547431942942285874),(82,74961333780850447507079302),(91,174245343079428345645767602044337928880162),(95,4125980906567833889282113863485790916201619520),(98,8412701696994047139979),(106,16107815008),(109,995398333932773533),(110,9150639005139001606187),(111,68626344792006845190309010120823250970),(112,30239925420054),(113,3800425643785433858070),(121,337600321797860703189438328563281831927902),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,1094498968963571890),(128,873791246241448070),(129,873793445264703622),(130,1139531116342124698),(137,1026919682631098536),(140,118207567044691),(142,14351864157160289263626),(147,70126220951342823417389230),(148,9298212957725321977899),(150,1117024663345430617),(161,571997214891525551191091675330),(168,1053937981860438154),(169,9335146982121907085472),(177,1551071082994882497663654960908858750553176015706255990808),(178,1022435325195247754),(181,576512432504389670),(185,11585361481452877209647),(194,105564995961004),(195,131953543487662),(196,166033436925999),(200,7505377983709173572520184189345890),(201,1094498968963571893),(204,599207109898444902437554471000),(205,11289920815357093109783),(206,623996742166801316111747072139),(207,1139544311555612853),(213,837769598330101906),(214,1089973376620331187),(215,1089971177462849682),(221,517250467903357363642553964616033355006018),(227,1094498966950027442),(234,777502516148493539412450148399),(235,9150679553479170785427),(236,1139547609687875765),(258,532359556333752450517396316186),(259,11585037196439035723823),(263,9335174031210683580598),(276,109412029912708484048576559),(278,1053955570086527073),(279,986407080079843475),(280,2821373700992962165342102792046458634546905152),(281,4612208486017445404701),(282,626471110608410154864590667915),(293,1085473624679514269),(296,11142950439684209049647),(314,626472622245376595656147402902),(320,139104932995265),(328,30226318708691662163992582),(329,1468229558850871302),(333,1040450275608486038),(336,1035945575865450695),(338,1035947225669755014),(340,1094502817254269129),(346,73450729886136376067539078),(347,1558304301049856011),(348,73450582456316567458594962),(350,1058466873409683661),(355,792354772017495385900363718721),(356,8634062630277010899082),(357,5132051341127000919071551087108270),(360,1630361895557636173),(366,130305953980587),(368,1053944573828915243),(371,623996742166607659126263726214),(382,19109680895795185690650148076645335046),(387,12470404365078758055954),(390,626472924476876542457144828104),(395,1089990970954121427),(396,981902380739747986),(397,1089992620221554834),(403,1094493471136735379),(406,1135041812513841332),(417,7505115550093248009750285254524978),(418,1117024664419115104),(426,123314123386405015691821122),(432,626471110534501579180253347979),(434,9187505488733838868674),(437,8412692696941886718105),(439,117659959230487),(445,232760536037143348928926007322),(447,131955221332032),(464,117660630130774),(465,9298086840441269624910),(469,1630427866859126826),(475,138553297944732),(476,1094495120471548054),(477,563013731606028348),(478,73147133372170714242826386),(479,114852565094406983399596124),(480,12765628834750780792858),(481,1139543762806513837),(482,157236001890329),(483,5838921778),(484,8590581782),(488,194620672491619),(489,8590467132),(490,15705358563),(491,16242262243),(495,307042983687456028022492430370),(505,108202698242195238399959087),(515,69823878766432928203858114),(517,1621357445551800360),(518,891425031574052344718489354278),(524,1080992019110232232),(525,9150670557825929183400),(538,7748497284557959864409),(539,5132014196578408429393584810639514),(541,8670992143371883397274),(545,599232499111764944048062873734),(548,13429788193594314162220),(550,16107815024),(554,1139543212446720173),(555,64984485607670034861875226),(556,1080994218401956012),(592,2089335797133173826439968242941962),(595,851250702679662630),(596,851282596369686674),(597,307044495029306091031446962228),(598,8153897781426429370428),(605,995414823251222622),(606,1117027414004367540),(608,1135043461982617780),(620,9335151511563211866289),(624,1338782651207984607975840436797446),(633,76473708738656327737770163),(634,9335151499467107565724),(635,28992077918),(639,1099011913835569335),(646,14351864145614343323654),(647,13651153631026661179442),(648,13651113095330943262802),(650,14315123789751604543522),(651,14942272563556993163270),(652,15089733908562725388294),(654,3449143),(655,3481969),(656,3514655),(657,3547451),(658,27717009502),(659,1139544861915488429),(661,3449113),(662,423364206314962966),(663,1878064824006098994),(664,3383583),(668,1048602),(670,3187015),(671,128107534688406),(672,133606032556210),(674,1139547611231699154),(677,3154427926),(679,3547439),(680,626472622208523650349258932396),(681,3350835),(682,176475307655190),(684,247725470450532390),(686,3547447),(687,3383611),(688,2580783),(689,76473192009122789901680778),(690,2842939),(691,4612231017210527318076),(695,563013731270271036),(697,599229175598864247485581377675),(698,11843386209406458495064),(699,3547457),(700,576512433041326102),(701,247613398103490317664657686534),(702,8855401009271242760281),(705,1080944184179867760),(706,1837523629186318402),(707,1094495120403849351),(708,1035927976296177703),(710,1094502817254269082),(711,13651113095330943262770),(713,60147527928094857838059594),(715,3187027),(718,3383639),(719,1425454),(720,284758853980834210783664201807),(721,3514711),(723,3383643),(725,3039579),(727,3514715),(729,1859759),(731,38690090862204860700000344),(732,3514721),(737,199564514902054),(738,9335174031210079281335),(739,1508763056686776390),(740,3481959),(745,3383659),(746,3984978658960616013862),(747,70375052861465),(748,32342381650910975959195695),(751,13466420430076284846086),(753,136355885326525),(756,138553096110173),(757,70374046384198),(758,576517383460937775),(759,1080969470195392576),(760,3416435),(761,3449203),(763,576512433712455705),(765,139104328958133),(766,12765583798204147130397),(767,175930249584699),(769,13872496542763753201752),(770,1139516821147582617),(772,47832447205402),(773,3394610777814538313753),(775,69290938346567771454956415572857290778),(776,68725987041368),(778,38689869402176441069002778),(779,27918336094),(780,28186771550),(781,28455207006),(782,8590704662),(783,21475762241),(785,684627416971264024),(792,98967590600800),(803,102266595106962),(805,103366643605651),(807,1396211548909133874),(819,8486186851289478258711),(821,819735405792378934),(825,864771402066083904),(826,9003105606939157668054),(828,927821796849270862),(831,1080962878159519856),(833,58829979476015),(836,3579078226248617910301),(837,23287824478),(839,4722848418613416312911),(840,51680737902617),(843,1135006073687965820),(844,105558351282222),(849,68725785501755),(874,72539681625894415052931112),(876,42041764588987667476736490867946487958),(886,9335169527061702738093),(906,972895731106341011),(910,1053937981860438171),(917,1067478468093370536),(921,1134987379708313724),(950,72544183289043224811126926),(965,76472970675220451356410024),(966,1135043461781430389),(982,1094495120471548102),(983,136353267253361),(985,196819561537571),(986,2629919),(987,176477924704278),(988,131955220676705),(990,1117019161626460249),(991,13208413754460270542886),(992,157788509052988),(993,1117024659184681049),(994,157236270161942),(995,23690477633),(996,131955221250102),(997,3793251341227086400811801053454418),(998,3449209),(999,1035947773545725979),(1000,2892063),(1001,927843788289327131),(1002,576527280542302296),(1003,23690477662),(1004,131956831207521),(1005,38689869460746878073749542),(1007,4464634545523806421080),(1008,3547423),(1009,15906685155),(1010,1360190454108643355),(1013,16107913306),(1014,1094478076094898346),(1015,8855419025868775497821),(1016,28723642462),(1017,770167216481288214),(1018,1053939631262097546),(1019,108205613165563492789141574),(1020,131954281029696),(1021,8412683683694915035271),(1022,10552591572333918765150),(1023,8965991420966902775942),(1024,1053911039865626720),(1025,138555110105300),(1026,102266796662930),(1027,139104596893867),(1028,16107700288),(1029,1139547611231568050),(1030,576512433712496662),(1031,981878737481195666),(1032,1121530463808848073),(1033,963850593868234838),(1034,3481935),(1035,105563317870616),(1036,316941969976585272188461531210),(1038,2580767),(1039,105565599572026),(1040,16913006721),(1041,119859653386330),(1043,3481903),(1044,28521652262),(1045,14765744323),(1046,544999332492353596),(1047,157783609884694),(1048,16980418780),(1049,3449175),(1050,23019053111),(1051,48384350666777),(1052,2547999),(1054,3691397142),(1055,1139516820342284448),(1056,9335079443522806939842),(1057,1117010367546597430),(1058,3416445),(1059,869297543963680892),(1060,1747451636638908482),(1062,16980418748),(1063,16309330098),(1064,1139516821147631770),(1068,14430003350),(1069,1139547611231699122),(1071,3416411),(1072,136352327803005),(1073,1139547611231748312),(1074,136352327802993),(1075,2744607),(1076,16913465473),(1077,16644964481),(1078,16644571265),(1079,136351656714294),(1080,1139543209829310624),(1081,869297544366366874),(1082,990912328639307915),(1085,1139543211641364653),(1086,986394433817034909),(1087,119857237196827),(1088,136354877939814),(1089,16309330130),(1092,136351657074840),(1095,4722911480553876996184),(1097,12550840474),(1098,4243233078742134218799),(1099,73450877460088965743984778),(1100,65893393987040003142942866),(1101,564559297937638673671957897362),(1102,2170465435547780508135207559380998),(1103,1360145915297783846),(1104,113262180704314),(1105,175934545068097),(1106,9335147005211651268781),(1107,108202661326189092844003375),(1108,133055739748507),(1109,9335169527061367193780),(1110,1139547608748400736),(1111,16107815009),(1112,864790096045736000),(1113,1135043461848514738),(1114,13825998912),(1115,131955221004312),(1117,1139543212648267957),(1118,134156727894211),(1119,8486466149785069477952),(1120,12550840490),(1121,76472970792326687528386754),(1122,16107814990),(1123,76473487157030168680571050),(1125,131951865110556),(1126,9335151508261589835914),(1127,111834973357749775526150194),(1128,139100838338653),(1129,990912328639144083),(1130,139104597278893),(1131,3481963),(1132,109411771653779054783848495),(1133,3416427),(1135,13355960682153647882282),(1136,13825949754),(1137,1396172513025081391),(1138,133057014022241),(1139,16108003425),(1140,14698438810),(1141,9298248997517256466510),(1142,8633918497494601515146),(1143,1139544860908855483),(1144,480379072850341992482815058054),(1145,972895730905194646),(1146,133054732320865),(1147,131954280882240),(1148,1094495120404332698),(1149,3449191),(1151,118211594215559),(1152,8412710711340798935190),(1154,972895728220422279),(1155,118211594494102),(1156,968389382498336903),(1158,136352328163480),(1159,120410617782426),(1160,41875732793879927379801613684080050376),(1162,8634112159971199967296),(1163,75264635363109006095352008),(1164,1914089222441615402),(1165,1099011912761753775),(1166,19260629034),(1168,1053958323832209555),(1169,74960522106096258303393944),(1170,9298280542513307254996),(1171,76472970792326687394119834),(1172,131956025802831),(1173,1094477526070509718),(1174,1094477526070542490),(1175,869297544030929050),(1176,139104060383445),(1177,6510329921),(1179,133605831188693),(1180,1094498968963555482),(1181,136905573990569),(1183,1094498968359362743),(1184,2842911),(1185,16107184193),(1186,563016481593081944),(1187,576514084926357592),(1189,563003285842837578),(1190,1292566082363932698),(1191,8634067138824709456076),(1192,1080983763846643791),(1193,986394433816969373),(1196,8590680123),(1197,12765628834750780792861),(1198,981870489264439355),(1200,1099011914909311159),(1201,13825851438),(1202,614087777443087938080918454360),(1203,66526292623385),(1204,70375052623894),(1205,8966176068551893532811),(1207,995365892903387224),(1208,576512435457318934),(1209,4722929486155689426973),(1211,4722929496601989464156),(1212,8966090515553747280019),(1215,118761685926023),(1216,69521204589670402503540930),(1217,8486484144393913065499),(1218,1974318),(1219,13208413754460270772294),(1221,1139547611231781084),(1222,1026919682966642856),(1223,1558296054712582203),(1224,74961333870937287085834423),(1225,9298276039463033012434),(1226,9150566928848098377817),(1227,1058466323049701515),(1228,977351494393905244),(1229,1040450275608510671),(1230,3579091739248066830396),(1231,133605831123122),(1233,43435675926554),(1235,133597307232307),(1238,10402922590),(1239,1139540462862344379),(1240,1139531665762771132),(1241,1094492920239800467),(1248,1085473625619144864),(1249,626472924218563573681246240962),(1250,120960976576587),(1252,1558314196654506013),(1253,1121528814205739184),(1256,9335079443521531822237),(1257,9298276039463032750258),(1259,8929206035155875692742),(1260,1139544311555875029),(1263,16913121404),(1264,1139516821147566234),(1265,76473524199153047258488986),(1266,19193847863),(1267,120406858768467),(1268,986391685037965469),(1269,106390195055573523063570461),(1270,1040450275608019079),(1271,8929066404872709161106),(1272,170436315242518),(1273,1058449279075721355),(1274,108203104088588605979025455),(1275,1094478076094881962),(1276,1058452027854921882),(1277,118761684885527),(1280,599233709292125307270466224332),(1281,8412710713539151020189),(1282,1139544862318362829),(1287,1597519),(1289,8929070911221921120426),(1290,851250704625967126),(1291,4722888963654916227154),(1293,842273746773524627),(1296,1121529913046409394),(1297,601707171482019217629267410998),(1298,968374537145409671),(1299,1288081174165667865),(1300,1094478076094898330),(1301,1121529911972421813),(1302,9187505475537350262919),(1303,1139544862318100653),(1304,1062978718233084003),(1308,1035926881885814886),(1309,995415378108162204),(1310,1139516821147631786),(1311,1612398074985767010),(1312,1026942225639629000),(1313,14362222678),(1314,8966104026902922125513),(1317,104575551798932480008347677),(1319,113261912268854),(1320,13825916982),(1321,972895730904776839),(1322,12214738998),(1323,131953609941046),(1324,927841586380546102),(1325,131953609793590),(1326,1292636459698118703),(1327,113261912399926),(1328,16107618358),(1329,15089733922307694616582),(1330,102816485294234),(1331,819754099772031030),(1333,133605831155925),(1334,75264044968212307621019794),(1336,1139544860908757149),(1337,1094478076094660755),(1338,15532703509397612847192),(1339,1121529913046163637),(1341,103366643761299),(1342,29058523178),(1344,19193880605),(1345,16107814991),(1346,1966286),(1347,463922442357039126),(1348,119860592648282),(1349,1103514961828012178),(1354,1139544862318100657),(1356,1974499),(1357,1139547611231781052),(1358,8486321992267675230262),(1359,846779546162536602),(1360,113259899133976),(1361,9335151511563211866284),(1362,626471413208682846405227020459),(1364,117661569392726),(1365,14631419994),(1366,131956026753114),(1367,128656685744225),(1369,7969961829223346929810),(1371,1139531114798727325),(1372,1139547610761617589),(1373,436900847076180033),(1374,53332488683585),(1375,132506990739625),(1376,38689611206327097360867375),(1378,990912328639144093),(1379,4908912642396202648349303235002568),(1381,9150404799260976144438),(1382,74959009283906837427200087),(1384,136353804386393),(1385,29058785306),(1386,16644685944),(1387,70428415467721786926940354),(1388,19193880635),(1390,21475827777),(1391,113260167438364),(1392,9298194954321929101383),(1393,126457662546022),(1394,9298276032309361516649),(1396,1116991675178483832),(1398,13355924648408021327914),(1400,121506840666264),(1402,8633923006042299809964),(1404,9298276039463032807607),(1405,1139543211641249949),(1409,133054732320881),(1410,138552290541681),(1411,124806650757288),(1413,8412526040113757872262),(1414,9150404784419448447030),(1415,1094498966211616915),(1416,1099011914909573335),(1417,1094495120471548039),(1418,123615100178949695544115210),(1419,990912328102273181),(1420,15053052125886106165314),(1421,8154424767462272884882),(1422,842270998262898835),(1424,1396179110363324438),(1425,136904432951468),(1426,136904432869548),(1429,1094495120404078731),(1430,846779546028318867),(1433,927840490828922958),(1434,8486430115490425069607),(1436,233653402034223),(1437,119857236893723),(1438,1288149350665142331),(1439,1292596872448065586),(1440,579421830598534488294473220143),(1441,981897975645864011),(1442,4722830405312002252842),(1443,9150620988537844391975),(1444,1139544861982597307),(1445,8966144560948835467414),(1448,10551960980966120595481),(1449,463901001544753194),(1450,1139544311555645621),(1451,8966176069101918019757),(1452,134703060787329),(1453,2342934),(1454,16711983320),(1455,11142887389289425362991),(1456,136355549028417),(1459,124806113878154),(1460,238050777505852),(1461,14362730582),(1462,8966135553199758000274),(1463,117656402239574),(1464,1139544311153205436),(1465,14362869846),(1466,8120942657),(1471,1139547611231649980),(1472,9335174027911947329752),(1473,16980476085),(1474,70375656841263),(1475,1048641),(1479,38689869460746878073782314),(1480,199568541573167),(1481,1080977173152276544),(1482,76169411027718040785748122),(1483,1099011912292032595),(1484,131950053400672),(1486,1080992567254663265),(1488,76473745663672971553325268),(1490,626470506071704371203474423965),(1491,1139514622124294240),(1493,139104060145845),(1496,1080983767806246939),(1498,8043708243427744768027),(1499,119857237680263),(1502,8080601748622762098766),(1503,1090003065044353121),(1504,5302149146),(1505,1116998267013128251),(1506,51680200966170),(1507,8633778838071021232156),(1508,1080966171660509242),(1509,9298240005716868702286),(1510,1080977172749623354),(1511,8855473044873370263623),(1512,123314123386407214983512130),(1515,76472970657206052846985384),(1516,93698687838172068329078806),(1519,8633945489401927565418),(1520,74962293016044232844312696),(1521,1139535513248047272),(1523,9335151511563211907253),(1524,138554572243023),(1525,138552290582625),(1526,138554572284001),(1527,8855491099955487432747),(1530,138554572914812),(1534,9150512885652569923662),(1535,871584748658466996424765325404),(1536,9150422813660022513722),(1543,7140022271288023457899419850752092),(1544,8855364995871413698657),(1547,626472924476817994559859818664),(1548,463919145969901593),(1552,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577184,get4 s2577184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1438480bf1289 0x1e7a05fc6190be6 0x3d64a28129171e 0x42637185ff0f2d) (w 0x3d437486a30f51 0x3d6292856d0212 0x3d20a3c1990e65 0x251c1c7838b055e)) (q (w 0x8407980bf0b3e 0x25143a240f58056 0xce45708109051a 0xe241c582fb0582) (w 0x251c2b685a3071e 0x6365b985250fe2 0xe2c18882c5028d 0x3d40c6896f0712))) (q (q (w 0x8401580f3017e 0x1ba428886e481eb 0xb1c26f82250dc6 0xd3c2628a3e828f) (w 0x190c1e78097142e 0x51c3cb87a90f3e 0xe341c582fb071e 0x1494306856d06a6)) (q (w 0x51e30c85f311f6 0x11fc1e786a30dc9 0x66635186e8831b 0xb1c0cc818d0211) (w 0x18642f985250ada 0x4a446f879e8213 0x30020c6c7970f52 0xe3c04b8567044a)))) (q (q (q (w 0x42417d8389086a 0x51c157818d0332 0x2dcc1b1861711b6 0x188a084c02106ae) (w 0x10d41c68097058a 0xd5c5b9822f06c6 0x116c084414786a6 0x3cc05f859f01ea)) (q (w 0x1184010807f0056 0x1a8c45040bf80fe 0xe3c02840f58586 0x2fc0158231128e) (w 0x1ef2084c02100fe 0x294221809702c6 0x58e1a9822f0042 0xe2421a83ad00f1))) (q (q (w 0x2dca0c6c35716e6 0x4241ab836302c6 0xac05f80f30042 0xb9a05fc07f08c2) (w 0x22fc37940f3833a 0xb0c57080f50213 0x3ec45940f596e6 0x168c19c80f501fa)) (q (w 0x3cc5b988e90fe2 0xc3c5b983570042 0xe241c582fb062a 0x3d601580bf0042) (w 0x86418a85e309fd 0x264a079c1a501e6 0x51c03c83d5074e 0x14845b9830f0696))))) (q (q (q (q (w 0x251c3f8835306ae 0xe3c01580bf01e6 0x8d203cc02101ea 0x24b422d85631656) (w 0x14408440f3834a 0x2dcc19c838b0586 0x8418787f10b46 0x19ca07ac38905f6)) (q (w 0x2dcc1ab80f500a2 0x1e41c48315061e 0x146010802b017e 0xd5c5b9830f0319) (w 0xe3c3f889470a42 0x1e403f80f300a2 0x1184010802b017e 0x204a015c9ad00fe))) (q (q (w 0x8a43824051814a 0x1e638086ff0da2 0x2c3a05fc3950409 0xf3c57640f380ce) (w 0x1c1437b87010de6 0x42618182fc81eb 0x51e1e08ad30b61 0xbaa0b1c0991695)) (q (w 0xc4c24b418d870a 0x32c2b94199834e 0xafc1c3419d8016 0x9c413683488363) (w 0x3f40b289b2840b 0x6c44a7416587ae 0x8a648889168363 0x82a117c329129d)))) (q (q (q (w 0x8142034231976a 0x42c0fe42058f5a 0xccc24942358222 0x4c02342838656) (w 0x3e2151c27304e2 0x2a1c359414f829e 0x1872158c0330dfe 0x2ec1bc42bf8066)) (q (w 0x1f144a082c58066 0xb4e5ba877a858f 0x1dd431a8b430c15 0xcc3f842e78d7e) (w 0x54341801085d3 0x2043db40118306 0xeca00ac03304b6 0xdda177c27d04fe))) (q (q (w 0x4f4103842b134e 0x174c2d3855f0566 0xacc1bd42fd8066 0xc460198b448607) (w 0x1dd218ec68b0589 0x2ec1c78739028e 0x2ec1c784568653 0xca21bac3290066)) (q (w 0x18c2194c37509fa 0x92e0fb824b03e2 0xc42194c45b0651 0x2aaa1bac6bd027a) (w 0x50a194c9df0652 0xc4c0d541439106 0xcc6078738872f 0x1e645f78302873b)))))) (q (q (q (q (q (w 0x191a181c0330406 0x2d7448b439f80c6 0xfb6019852487bb 0x101e26a83f90919) (w 0xf342918173091d 0xacc1e085d90b62 0x7c41cb41738176 0x105e0f3848d091e)) (q (w 0xd22194c3291509 0xd4c2564435880e 0x111e01984438dee 0x251a227c8010eed) (w 0x2b643af44578066 0x1a3c525865c8927 0xcc30b885f0066 0x21945b08702894b))) (q (q (w 0xa6614c87fa895b 0x1bdc3af89951575 0x1c432b44bf8066 0x2c4111837a80e3) (w 0x1dd432b8b43027a 0x17f432844c58066 0x263a266c7390e6e 0x125a26dc7751686)) (q (w 0x14461a5804700c6 0xd2c0a1809707aa 0x136c60782c505f6 0x185c3f8885f0b72) (w 0xec41c780330406 0x2572289c329075e 0x20bc072451b8066 0x1a2c26d45258066)))) (q (q (q (w 0xcc5e144db8066 0x28ea2a1c75f0a77 0x14ec544455784fa 0x142412d453b8a86) (w 0x216c1ea840f0eee 0x15b429182090316 0x88c1e080df0b62 0x1ce437c86570162)) (q (w 0xcc25787750ebe 0x150c20788ae8a87 0x14ec1c784af09aa 0x2d042cf45438652) (w 0x13d40c5822108c2 0xf541ee89d9091e 0x14ec2ab84af0a86 0x191a2a1c0330652))) (q (q (w 0xf5456b848f0626 0x150c4e884110a7e 0x12bc26a8b5d0406 0xf722a1c3290a76) (w 0x118c257855708b6 0x141c28587028abf 0x15ae2098a848ad3 0x2d742a1855f13a2)) (q (w 0xca429d84af09aa 0x101e203834c8a77 0x1dd43af81730e71 0x1d1c0b98bde8a87) (w 0x150c281876b0a06 0x1ff409e820c82e7 0xde42d887e10a46 0x157e01982030176))))) (q (q (q (q (w 0x2cec59e881d0419 0xbec2af8767027a 0xf54247848d0316 0xe3c230859f08ba) (w 0x21ac28d420d8066 0xe5c246420d841a 0xe5e23583d51236 0x12340a1c14307a9)) (q (w 0x1d9228dc27f04fa 0x16bc162876706ea 0x11741bac0330fe2 0x167c2a181730082) (w 0x135c1c7847108c2 0xf9c4e8851b05f6 0xca429d824f09da 0x144a2a1c033041a))) (q (q (w 0x144e2a1820d10d6 0xf342898ac10ecd 0xe5c0d5859f091e 0x150c5f3886b0042) (w 0x10fc4e8851b0626 0x83412784ed07ce 0xcc101853b0652 0x1ce428187468357)) (q (w 0x4ce0998478841b 0x140c57445138836 0x604008451b8c62 0x6ac25a84e30a26) (w 0x14ec19484610b3e 0x1a2c26645438aae 0x21ac15f45718066 0x15fe1a5807b0ae7)))) (q (q (q (w 0x15c4494886b0949 0xe3c435857f05f6 0x50c28844a58a86 0x37428187748287) (w 0x1446101859f027a 0x150e3b585030ebd 0x5c42a3885f058a 0x2204437811f0a22)) (q (w 0x118422e859f06ea 0xcc18e8736858b 0xcc435831c86eb 0x21ac1ba8929063b) (w 0xe3c0a182fb058a 0x12941d884b30406 0x2820a1c1ab0652 0x117424b8ad7009a))) (q (q (w 0xbec1638542809b 0x78c36c807b009a 0x844358a9908c2 0xfa427184b50286) (w 0xca429d838f0356 0xcc4b8404d8066 0x21ac1a5807b155a 0x1faa0a1c04d08b6)) (q (w 0x116c0a182fb063a 0x303a026c04d071e 0x50e3eb803310d6 0xfe4144832b0691) (w 0x2a6c1ea82df0822 0x7c45838be30a4e 0x2d7426a893b082e 0x80c29d804d095e))))))) (q (q (q (q (q (q (w 0x131437c404d8652 0x6ac43689988357 0xe3c02684610b3e 0x88c22342c58066) (w 0xb1437b875f0caa 0xeaa162c04d08b6 0x12642cf848d027a 0x1f5446d846105f6)) (q (w 0x2d0c39c86170d1e 0xe3c3bd80330eea 0xc76436804d06a6 0xc74019886d0975) (w 0xdac25f431d809a 0xec422d831d0ec6 0x134194838f058a 0x1dd40388738858b))) (q (q (w 0xcc1c7861710be 0x1c04344865c80e3 0xdd61c784da863b 0x22ba1d5c2c501a9) (w 0x106a162c3ab058a 0xf7c09586310302 0x13d446b84b511b2 0x88411582270b5a)) (q (w 0xb7c058837b0782 0x195c2888b43059a 0x1ce43ba8557076a 0x11842cf80710d02) (w 0x13419784d7071e 0xcc2388329058a 0x78c0cf863080e3 0xe3c22e82e707aa)))) (q (q (q (w 0xdac14482ab08aa 0xcbc03883b10ee2 0x1c619482c5009a 0x1c6038886b06e9) (w 0x1dec1a9846312c9 0x1c422d877710d6 0x132038c033009a 0x67e01980710976)) (q (w 0x144c25a818317c1 0xacc1bd822109ea 0x834331879d0162 0x11840cf85030a22) (w 0x155c19482c5071e 0x13419783b505be 0x115a0cfc03300e2 0xe3c0cf822790d6))) (q (q (w 0x67e038804d06a6 0x11e2115c0330975 0x5cc27184b50022 0xdc415584550456) (w 0x13419784d7071e 0x11842cf847100e2 0xec41b582c50652 0xca4162824f109a)) (q (w 0xe3c113804d033e 0x46038804d06a6 0xd4c1c7845b044d 0x460088071009a) (w 0x1dac3af85030975 0x46019804d0022 0x62c42d846b07a9 0x4f4291859f0412))))) (q (q (q (q (w 0x2c41e0837b0b62 0x1ce43ba86571686 0x157c2cf40718066 0x12340c582fb08c2) (w 0xe3c22e83d510b6 0x5ce0088329095e 0x16d429182fd0461 0xf2a0cfc13d0b7a)) (q (w 0xc72104c0330ad2 0x2f1c2664227833e 0x123417d8a4b06ee 0x89c2cf846b07aa) (w 0x5cc10485b50b4e 0x13d4110807106a6 0x13400884af065e 0x5ce019838f0652))) (q (q (w 0x1974113c0b101bd 0x67e01985b5033e 0xc0a115c0330795 0x141c3a1865f0162) (w 0xe5a0cfc19f0456 0x12bc1408be703ce 0x5cc140819f0b3e 0xd4c101838f00e2)) (q (w 0x12bc19784f50442 0x1c602680110652 0x110a0b9c99d0ded 0x12bc19784f50442) (w 0x44038875f0652 0x25420cfc033009a 0x1d7c0cf82318502 0xca400880710e6e)))) (q (q (q (w 0x1bf45b485b080e3 0xacc110824f06ee 0x220c3c0884d05f6 0x27443b887630e7a) (w 0xda4194838f00e2 0x1c6019804d0022 0x15b422d894304b9 0x195c37c80b101be)) (q (w 0x37e0198221095e 0x19320cfc033044d 0x8242da819f133a 0x12bc1a980df08b6) (w 0x22b206fc0330442 0x37e06f8281115e 0x1d7c110835302e5 0x12bc19784f501be))) (q (q (w 0x441c7832900e2 0x1d7c1188033009a 0xe3c27a80df0e6e 0x4419484af065e) (w 0x1bf2038c071009a 0x2134110824f133a 0xda403889d10ee2 0xca402683530022)) (q (w 0xeca008c033071e 0x2642026c27904f6 0xa8c246804d095e 0x9dc138826d04f6) (w 0x46101801104e6 0x21843d585050e11 0x1c64018960809b 0x37e49589050569)))))) (q (q (q (q (q (w 0x1aca0b9c9c90ca1 0x2820cfc6ff0622 0x2aca104c1a1028a 0x4447042278e2a) (w 0xcc5ba87468463 0x22d416982f304bb 0x82410c42778066 0xbec2c942098436)) (q (w 0x9e6019834b069e 0x9ee092809b1255 0x28a401d80c101f1 0x1a3c3ba42a38fda) (w 0x97612e86f2858b 0x9743478b870e01 0xf544c982fb009a 0x11741ea8937071e))) (q (q (w 0x1ce449986f2809b 0x1084188425d8066 0x6ec4c082fb1296 0x185c4a3884506a6) (w 0x1d243a0873f0d72 0x208439c873b0e16 0x62c32742d38066 0xbec30c84970a3a)) (q (w 0xf543b986bf058a 0x11ec16982f30066 0xb4e2cf88210986 0xcc3b985ed0d7d) (w 0xbbc1c782d285cf 0x24dc02683b3059a 0xb4e230845d07aa 0x364121800d11d9)))) (q (q (q (w 0x7ac06f809b0546 0xa1416981a51442 0x11841188a770766 0xf5449b83b7009a) (w 0xde2026caab08ba 0x186c42f88270fca 0xbec434859f0c2e 0x11741ea89371326)) (q (w 0x11841c782310476 0xb4e01983b7009a 0xcc35c85d70c5d 0x1afc2eb863485fb) (w 0xbf617e82f30066 0xc0e39c84fd0e91 0x47c04087f30435 0x1dcc35f863501ae))) (q (q (w 0xcc0fc823b0496 0x7e42cf82fd17d6 0x44230845d11c2 0x79c02683b705a6) (w 0x136555804d05a6 0x85c10d80c30ffd 0x1d0c2ba861e8497 0xb4e01987390de6)) (q (w 0x19e217ec44f0ef9 0x18d218ec0c30182 0xcc37c86bf0bee 0xdd60d28a208653) (w 0x7fa026c04d1509 0x52c07c437781d6 0x260424583dc872f 0xf2e04e805e8757))))) (q (q (q (q (w 0x26021efc4670099 0x2f221fcc32b065e 0x4436b86dd08b6 0xcc5ba4417809a) (w 0x110e3d187030843 0x946413842104a1 0x111e36786110d7d 0x274a227c45b0099)) (q (w 0x86410f823f0872 0xbec21c8992847f 0x2ac06c8379042e 0x1296019838f047e) (w 0x14740e68b75168d 0x167c0c580330c32 0x1f2430b885f094a 0x129601983f910d2))) (q (q (w 0x47c09a8a3107e1 0x1c1c359819f080a 0x23ec25287030dfe 0xcc2cf88690c32) (w 0xfe41d982df05b6 0x118c1778417076e 0x67e1ef844f009a 0xde417d88030921)) (q (w 0x8ec1c782190156 0xb9a1f8c03307f2 0x1fc42dc859f181e 0x2fc3cb44a58066) (w 0x14740e6811f05ce 0x2ac53080330c32 0x2540fa800713f2 0x62c0d087ff094a)))) (q (q (q (w 0xe3c30b885f07e2 0x167c11d89f310d2 0x118c22782ef0066 0xedc20b819f009a) (w 0xa1c1d940bf87be 0x3643f6419f850a 0xfe4038823f0872 0x13423182ef076e)) (q (w 0xccc27f4071834a 0x1c405f423f8656 0x5aa038c417033e 0x2fa205fc033166a) (w 0x10f409a80bf0f96 0xeac17d8499090e 0xcc410898107ba 0x1e4408f86c8817f))) (q (q (w 0xdb422b832887bf 0x20841c780bf06a6 0x121c1ee40bf8b3e 0x116c05f43299302) (w 0x119c16d82df00e2 0x118c1fc83b3082e 0xb9a05fc04d05de 0x52451642e785e2)) (q (w 0xc4c258821701f2 0x116c4c083dd0756 0x1ce21d5c23b13e6 0x115c3bb43f188ae) (w 0x1df2173c3f105ce 0xb9c227cbed1732 0x116c2cf83ab06a6 0xe3c05f8467082e)))))))) (q (q (q (q (q (q (q (w 0x118c1778071076e 0x7f205fc19f009a 0xcac1998a2b1276 0x26c0a7843c833f) (w 0x53e06f8329064e 0x10e43f680d91259 0xbbc1db814f06ea 0x116c23382db05be)) (q (w 0x118c05f823f0766 0x1c620b804d00e2 0x13439b845b12a1 0x18ca026c0710ebe) (w 0x20bc07440718d22 0x1ec4f840bf8066 0x13dc48084970aba 0xcc1c7868f05f6))) (q (q (w 0x53e113849681b3 0x1dd205fc081017d 0x18d206cc75f01b2 0xb143af42db817e) (w 0x50e0198142858b 0x18ec05fc11f017d 0x2edc07c42e78f1e 0x122c51e82190296)) (q (w 0x98a177c23d0626 0xdc40d4889b0152 0x13d41778981092e 0x11ac2d983f916aa) (w 0x8c413b823d109a 0x117406a40a9809a 0x8f44448aa285df 0x117445782ee864f)))) (q (q (q (w 0x60c0c0878a85df 0x2d541da82df0a26 0x21341ea83f908de 0x2a4177804d047a) (w 0x9e2054c23104ee 0xab417383470566 0x28f2156cb4908ea 0x2a2173c23d1132)) (q (w 0x12245a440a98aae 0xca621c842d147a 0xb9a1bac45b1509 0x2a21d5c3130916) (w 0x23fc20040a986ea 0x9d4113809d0556 0x29cc10c84890916 0xc9c25a892301ae))) (q (q (w 0x9d622e8297047a 0x98c30281570495 0xec413a80eb0532 0x92e11e884d13a2) (w 0x1ce41068bfd07e1 0x9d417982c484eb 0x21bc1568070852f 0x53c17d848b052e)) (q (w 0x167c13a818b07aa 0x1902038c03308c2 0x47c34882db0a06 0xbec14b888110de) (w 0x11540a880030796 0x11842cf80710556 0x2784539884d13a2 0x248c06b82190316))))) (q (q (q (q (w 0x92c11e83d516aa 0x13413b82310152 0x1afa038c033071e 0x3620a1c86b0286) (w 0x1c44358143115e 0x8f4426838f04ea 0x2a412583d50762 0x1c6118804d04ee)) (q (w 0x98c302815711e1 0x36611e80eb0532 0x16d42638bff0689 0x2d1c29a85310f9a) (w 0x126403d852d01d2 0x89c246890106a6 0x278410c8049026a 0x21ac5aa892301ae))) (q (q (w 0x119c22d83290b3e 0x274406c807108c6 0x21341c780a90762 0x1341188277047a) (w 0xcbc0cf40498066 0x1ce42b482d280e3 0x28420a8abe8153 0x36622e83d510b6)) (q (w 0x24ec1a98a830151 0x30445d340e9895e 0x36407482450482 0x13d42748241048a) (w 0x8c41c7823500e2 0x1c60268049095e 0xfe442d8bd709e9 0x124257823107aa)))) (q (q (q (w 0x305a06cc557009a 0x13d412280e9960e 0x7cc06c84350656 0x1c41b68b5d1276) (w 0x13402484af0462 0x3544ce85ee80e3 0x88401983530152 0x2c1c49d838f08b6)) (q (w 0xfe427a8241048a 0x83c11884630aae 0x12402684af00e2 0x101c5db809c80e3) (w 0x155c27a83dd0656 0x7e439589e114f6 0xb7c1b2893b03e2 0xa0411e8b49109a))) (q (q (w 0x124257823100e2 0x15ac26a4071809a 0x274425783b106ca 0x1240388247109a) (w 0x1fb2024c04d0462 0x25842f18a29101e 0xe72038ca990332 0x27643686f30f8e)) (q (w 0xee514803b0fd9 0x340f48a830139 0x14401d8241048a 0x1341c7833504f6) (w 0x1c411f83b5050a 0x142006c0490462 0x258451285e30076 0xcd400683d508de)))))) (q (q (q (q (q (w 0x1241188071034a 0x5941fd805e801b 0x75c18980910332 0x12400680050016) (w 0x54414c890c801b 0x213401d8a250512 0xec412382a30fda 0x8c40d2823f001a)) (q (w 0x392006c049009a 0x14601986f30f82 0xea038c0331019 0x1fc05286f9142a) (w 0xdc406f807b0136 0x1fe01984ad03ae 0x77c0f480070569 0xa14233807f012e))) (q (q (w 0x8fc2ab8463076a 0x34026845b114a 0x258a03fc0490462 0x1fb40558135178a) (w 0x1fc12384671452 0x134024800d0462 0x140c36e400d8066 0xffc1b8834c80ff)) (q (w 0x66450d81e507aa 0x155c17383ab0132 0x8f411f81a509ea 0x24406d81528123) (w 0x8c40d2804d001a 0x118c16540918092 0x69451e814d08b6 0x13400682310122)))) (q (q (q (w 0x914592400d8092 0x171413d80fd0076 0x24625784ff0626 0x2441ea88a51649) (w 0x12400682310b8a 0x283c386400d809a 0x1d1a006c00d0093 0xcc2db404d91d6)) (q (w 0x25e01980e48123 0x39a04cc0330671 0xcc1bc409d8066 0x2a6019833c814b) (w 0xcea06ac033067d 0xcc1be40d98066 0x37e01982e481b7 0x2512072c0331339))) (q (q (w 0xcc2bc40e78066 0x53e01987d48287 0x18620a9c03309ed 0xcc30b41658066) (w 0x67e019861a8333 0x292a0ebc03312d1 0xcc3ed41df8066 0x8d60198a168463)) (q (w 0x289a11fc0330fbd 0xcc4bb42418066 0x9d60198b3c8497 0xdea13bc0330acd) (w 0xcc5a8427b8066 0xa66019860e852f 0x2e3a05bc033016d 0xcc0b542a38066))))) (q (q (q (q (w 0xab6019869082d7 0x223a162c0330c29 0xcc5e242cb8066 0x106019804085a7) (w 0x27aa16dc0330a59 0xcc4b942e58066 0x86019802085cf 0x2062015c0330055)) (q (w 0x9cc45e40338066 0x12bc22882890653 0x2a219cc8311316 0x1f845ad433b8b46) (w 0x74a19fc5a5067b 0x15841034345966a 0x204419c42078312 0x171c06f4339895e))) (q (q (w 0x2c413d434d851a 0x1cd41e386b884f7 0x1d4c1e386c486f3 0xdf61e3862686f7) (w 0x2a21cec52116b5 0x77a19fc28d067e 0x5ca0efc20b0aca 0x1cd43a487370602)) (q (w 0x82e3f0809c82e7 0x2aca1cec39d0ab5 0x284a1d5c34b0c96 0xc21d9c23d03e2) (w 0x7dc1d981f1109a 0xd7c2c24031847a 0xf2e03d8b5a876f 0x294a1f8c7b50139)))) (q (q (q (w 0xcf42de43f98136 0xffe29f841887f7 0x2d6a203c0ad0139 0x16c2bd4417923a) (w 0x1f840a9405b8642 0x106642281988643 0x2c72216c08f0a95 0x16ac06d44358346)) (q (w 0xac3834475890a 0x18042ce80a88057 0x122624c8b96890f 0x105a252c16d0b3d) (w 0x20d406a44ad826a 0x12ce10585b08963 0x18c2224c5df0891 0x1be225dc8b10a16))) (q (q (w 0x12fe2b487770a12 0x225435944c588be 0x133637f87010e0a 0x1dd43bc88950d7d) (w 0x142c26644db8ee6 0x43c25d44cd89b6 0x1bc226dc1110216 0x12ea27bc7190a16)) (q (w 0x208455c84ed048a 0x88c05881de89ff 0x142c3bc86570602 0x141620a84fe83bf) (w 0x14263b9850b0dfd 0x77e0ef827b0c99 0x9ee3ba850b0e01 0x1de2289c8c11425))))))) (q (q (q (q (q (q (w 0x109c03c83cf0a16 0x207c13d813d0a12 0x1afc28586b280f3 0x23540e184ba8a4f) (w 0x1c12296c4ef1276 0x12ea29dc7790a16 0x156e26681eb03c2 0x2c42ed85af0781)) (q (w 0x142c32686f301ea 0xd9400883b10356 0x136c43684c51042 0x4f41c7882309ee) (w 0x142c39c401184f6 0x11d207ac4c50de6 0x11220cbc305032e 0x65a09cc1410272))) (q (q (w 0x142c32640bd817a 0x80c5c880788283 0x12bc33a407984f6 0x208441185a10a76) (w 0xe8407a886d06a6 0x67601f819c832f 0x6ae25784e31401 0x1ac25d81eb1009)) (q (w 0x208442d848d037a 0x7ac25d444990da 0x21b4224855a88eb 0x167c54c845b08ba) (w 0x138e40f84bf08c2 0x284a0cec19d1199 0x13a40ce88c108ea 0x116c0d584531402)))) (q (q (q (w 0x2084262886d097e 0x15743278526833b 0x62c17d80990b4a 0x67442d848d12c2) (w 0x208422981ab09c6 0x116c4368353098a 0xe8414684611532 0x3d425f845d0a12)) (q (w 0x21b409884fe833b 0x2ac59f809c8357 0x11d610b821b0316 0x67443684d30355) (w 0x13fe0ae84e289d3 0x207c03c84af1536 0x65c0ce847909d2 0x9f413f82ab06d2))) (q (q (w 0x142454c886d1042 0x167c22d827b08ba 0x138a03cc4bf08c2 0x136c410884111aa) (w 0x44502419d89ee 0x20840ce819706ca 0x2a6427b84db10da 0x116c13d845d0a12)) (q (w 0x207c25f84610b3e 0x67603c886d09a6 0x6aa271c4d310d9 0x11e20d5c4bf08ee) (w 0x11de25f886d0a0a 0xa240cb832f045d 0x6ac23b845106ca 0x208403c819d09c6))))) (q (q (q (q (w 0x13dc26d886d098a 0x9ec22e85091532 0x77a03cc4bf08b6 0x4415983a11742) (w 0xea440f8823027a 0xa24110838f0762 0xaac27684eb08ee 0x136c4368479099e)) (q (w 0x142454c80f509ee 0x167c22d827b08ba 0x10fc49884bf08c2 0x13b2008c82100f2) (w 0x134c41081ab09fe 0x21b403c843f0022 0x1e61fb83d48023 0x65e228844b129d))) (q (q (w 0x11e20cec01109a9 0xea40d5c4f102ba 0x139c26a41df9042 0x12dc5638316845f) (w 0x2e0423c42ab89d6 0xa242098185062f 0x13dc26d83a9074a 0x208400884bf10da)) (q (w 0x284c266881e830b 0x194c1e28620865f 0x17c447d85210322 0x15242a6807b015a) (w 0x62420b82d30a8e 0x6261e78011027a 0x7b40c48475103d 0x55c5178499065e)))) (q (q (q (w 0xf3c0c2810d045e 0xeb42cf845d0a12 0x218c22d827b0a76 0xe941448413062e) (w 0x21b427b84db0752 0x11844108011097e 0x116c5004185897e 0x131413e827f0672)) (q (w 0x4443681851042 0x77c1444189897e 0x135425d84b708a6 0x614418882b03c2) (w 0x4443681eb1042 0x271406f4191897e 0x14dc419881501aa 0x77e4f2808f0a6a))) (q (q (w 0x249c15780ab1345 0x272117c82b070e 0xe2c3f082d38156 0xd341f782af0b96) (w 0x14ec22d827b079e 0x644201822f061a 0xa340ef85270312 0x12fc19a845d0a12)) (q (w 0x20840c2883110da 0xa242688a048313 0x6442078ad70612 0x614418882b098a) (w 0x208443684bf0022 0x12ec22981aa8323 0x7ac0c8841303c2 0x614410886d097e)))))) (q (q (q (q (q (w 0x37a0c8c1890742 0xd3c1c5828b055e 0x2d6c04e807b0156 0x17e42fa87e1102a) (w 0x77e22d827a8357 0x8be22e8509079e 0x2082186c4bf08fe 0x12fa197c0110a5a)) (q (w 0x27ec241422f845e 0x234c5594339907a 0x12ec23f81fb05f6 0x65440f8245045e) (w 0x6ac0c885270672 0x14ec25c84990022 0x6241d0832f095e 0x6464368821030a))) (q (q (w 0x13c40cb82fb0619 0x1264257853b0322 0x6241d081ab065e 0x21b425f8011098a) (w 0x149a0c2c821030a 0x62643681eb13ca 0x116c41182b304f5 0x62429b881501be)) (q (w 0x142425f8185051a 0x62625f845d0742 0x6465ad886701bd 0x149c13d80810566) (w 0x275c40b828b1046 0x116c49d84b703f6 0x218c0f581850312 0x21b400884bf082a)))) (q (q (q (w 0x2d6453841899042 0x2bec25d41979042 0x62425f8821032e 0xb443d98138832f) (w 0xa3c05e84250856 0x268c1e788db11f6 0x14cc29a8bc1028e 0x112413a80bb0a76)) (q (w 0x9ec1ea881f0566 0x4345ac88bb03b2 0x208c238882109ae 0x14242018197030a) (w 0x2f643684bf081e 0xd341d082ab1301 0x116c13d82b3079e 0x12ec229898b0a76))) (q (q (w 0x104c2078509017a 0x4426288210806 0x13dc0c4886d097e 0x21fa05ec1851046) (w 0x4e641180af0282 0x36c18089d70741 0x14ec41189a30516 0x21b400880bd10c6)) (q (w 0x274299885f1042 0x5060c281970272 0x12dc0a082b303bd 0x12fc410845309d6) (w 0x5060c2882310da 0x207c0cbc1950559 0x7840ec88170a4e 0x14ec0a084bb03e6))))) (q (q (q (q (w 0x4441080bd10c6 0x21b205ec18910da 0x51c0ef4141833a 0x104c09cc9d10272) (w 0x21b425f88210282 0x61441184f709b6 0x12fa0a0c0bd071e 0x208c27b84db0272)) (q (w 0x208405e838f030a 0x67622d84be8273 0x139c0088a9f062d 0x104c0c484b90976) (w 0x20840a084bf0272 0x2ec40f80ab10da 0xe3c0ce827b028e 0x3d40c28823017a))) (q (q (w 0x1b8c5c286b08023 0x4415f40bd96be 0x4e622f825c81eb 0x50624085f302c9) (w 0x3620a3c011170d 0xa62041c35b0106 0x106426e41858736 0x67600882e88313)) (q (w 0x6620d5c0ab0a71 0x2bc12041df8a5e 0x7ce00883d283c3 0x8be12b801104bd) (w 0x67a12ec2c10719 0x1f0404b425f9232 0x9ee1ca822a84eb 0x86a14cc7b516b5)))) (q (q (q (w 0x235c0cf42ab8476 0x110427d81888583 0xb4603581ae8313 0x55c0af8a9b0a25) (w 0xc3621f8b4882af 0xc5e08684b91545 0x1d4a197c5030e99 0x1aec350845d170a)) (q (w 0xce65b58a430eae 0x2304449844b0e39 0xcbc3ad434d9706 0x1d5c5b7875d0502) (w 0xcbe19c80111486 0x1d5c3a6845f1551 0xacc12f43399486 0xe1e11081f284bf))) (q (q (w 0x86424b80f31635 0xe0403483188743 0x71c57a40698656 0x684086845b1532) (w 0xc660568538838f 0xe9613181311319 0x7ca1f7c2810d9d 0xba20f9c2570446)) (q (w 0x92a19dc28d0676 0x30c2c143f78936 0x4412c40c18182 0x104e4358020881f) (w 0x51c381441583ce 0x17ec2a84419882a 0x112e00881d68893 0x21aa160c2c10855))))))))) (q (q (q (q (q (q (q (q (w 0x10ae00888690786 0x3b223acb39033d 0x95c0a34477875a 0x32449082c8896f) (w 0x2045ad42c98016 0x12fe23487928977 0x25a262c1bd0749 0x23c25844cd8fa2)) (q (w 0x5061e781408963 0x1dcc3a68c190c69 0x115c4f380d8899f 0x197206cc1651066) (w 0x140c04844db8b1e 0x138e03d80968123 0x18c2273c3190cad 0x144403f44e983c6))) (q (q (w 0xa04181407f81ba 0x224c08940dd841a 0x214054420d825e 0x12bc26c430386b2) (w 0x12e625c8be689d7 0x8227bc45f0829 0x77428d44fb90d2 0x13fe14081e310e2)) (q (w 0x13dc39c80dd0081 0x105423084150b3e 0xe841c0800c8083 0x91422984f11452) (w 0x10560d2899f127e 0x1fb40ad898d08f1 0x274c24784d10e7a 0x41c0e38a99082a)))) (q (q (q (w 0x11e622f8461034a 0x88412183a30add 0x1ce420a874908f2 0x1264020845f0de6) (w 0xe8e0d28a99091e 0xe8c22d838715e9 0x10437981a508c2 0x94495438788be)) (q (w 0x7c00e4027804e 0x10d40ac864a803b 0xe8e1ad882c803f 0x5641068b070a81) (w 0x70c09781a5125a 0x2740c2853282b3 0x96c32686f70e12 0x24fa0c2c01107e2))) (q (q (w 0x3e607c80fd04e2 0x19400f8b67127d 0x28a200fc00b086a 0x1960d281db02b2) (w 0x3cc2d983fd0569 0x1400f81db00ca 0x129c3f6401f834a 0xf5423284390de6)) (q (w 0x442d983fd0b3e 0x6940ed81150082 0x83621e876c82b3 0x134c1a78b6d070a) (w 0x84c122816115f2 0x9c49f8065003e 0xfa40038125003a 0x76c097848f038a))))) (q (q (q (q (w 0x6345b6425b834a 0x9c0d28385927e 0xec45db43f1803a 0x8044e987fb09e2) (w 0xfc41fc830f09a6 0x1fb45ab872b08de 0x9c092800704b6 0x76c0978065003e)) (q (w 0x123c0e283e9127e 0x8cc3284007834a 0x91439b86f30e92 0xec06180cb08d2) (w 0x1c07b82b51616 0x19400f83870082 0xbec13881db025e 0x7141f48499127e))) (q (q (w 0x1e0d28159091e 0x91439b82330e91 0x2c2c18e8bbd0ca2 0x48c23686990fda) (w 0x714003816702ea 0x123c17d849907d2 0x1940978159127e 0x1e0d2804103b6)) (q (w 0x25c298856d1145 0x2e5405580110de6 0x43412281a50486 0x6345db403b8082) (w 0xf5449f8027003a 0x40c065818481ef 0xf5449f827101ee 0x7c01d846508d2)))) (q (q (q (w 0x2e54055822100f6 0x43412281a50486 0x1c4339403b8082 0x7c03d80410022) (w 0x1c603886f281ef 0x32c5b683d508ca 0x7c020801101ee 0x694003822100f6)) (q (w 0xf54232805081ef 0xd8410640518022 0x123c1a383e909ca 0xdc12a8051127e) (w 0x1ec02080c3007a 0x70c1c3803b0442 0x3dc10980ab034a 0x9d43394037800e))) (q (q (w 0x10400880ab006e 0x884003807b003e 0x27c1a382ea806f 0x123c1f4811303d2) (w 0x52c1ea846f127e 0x3e401c803f12d6 0xec00f8037125a 0x6940e18387000e)) (q (w 0xdc2348070806f 0x88403d80410022 0x12240414037800e 0x15b41ad859d105a) (w 0x1cd40f582590e8e 0x443798b330c5e 0xe1444b403f8082 0xfc232846907aa)))))) (q (q (q (q (q (w 0x9c001801f034a 0xe8c3a3401d803a 0x18bc39a849903d6 0x11b448d86991666) (w 0x26c0e1801d02ce 0xec01b80090126 0x1c0d280410442 0x1ec020844a803b)) (q (w 0x1c00e8a290156 0x1c1405186f6800f 0x7638086ff0dea 0x1c0437f81410e09) (w 0x434463401f8022 0xde1ab822a804f 0xee13f8309124d 0x27a201fc3e70e55))) (q (q (w 0xa0409c4051848e 0x24e23081c680e3 0xb9204fc0dd0021 0x13f413d40a389fa) (w 0x37627f80108187 0xea07bc8750361 0x9b421b403b850e 0xae008802a81f3)) (q (w 0x55a081c10d0699 0x13f4173411382ba 0x16e134805a8247 0xe82084c2690211) (w 0x2d7411441258506 0x50612b840e8273 0xfda0abc5010595 0xa34258415989f2)))) (q (q (q (w 0x23bc034849082eb 0x2420c2c23d0432 0x2d1c2a5418d86ae 0x7bc07583a48363) (w 0x71e2e184288387 0x13c40ee845309d1 0x7a413080dc83d3 0x13ec010886b0a06)) (q (w 0x1dec179804083d3 0x7a423b80dc83d7 0x13ec0f5802103ca 0x2b4426740dd8826) (w 0x8362ab841a8403 0x79406e800d0401 0x10417186310856 0x8428181dd03d2))) (q (q (w 0x78c209845d03d6 0x101c056894c8043 0x8f4426878a8083 0x198c280865e815b) (w 0x1b9c28086ea81bb 0x78e1718a8283bb 0x672010c1e70041 0x12cc05241e58a42)) (q (w 0x18cc04086bc814b 0x18d4040814283cf 0x20416d41e98d7e 0xc4c0d4849683d7) (w 0x1dd417e825e8403 0x84e227875f0e72 0x262a114c4b70df1 0x262119cb7f02c2))))) (q (q (q (q (w 0xc6c1c64099851a 0xb0c06242438716 0x9565e78742818b 0x86a12bc7d10139) (w 0x12bc49d425982ee 0x14d428e8b2084b7 0x3a612d80e884bf 0x14a2130c815033d)) (q (w 0x6dc03982930a7a 0x17429580a7064a 0xd6c5ad89670a6a 0x6604082ad0032) (w 0x86410d81a10749 0xb3c16b842480e7 0x139c18c88ca8343 0xd9c1a541b7889e))) (q (q (w 0xebc5b842758616 0x1b941e786e284f7 0xa0e54e86c684ff 0x86c1c080d709e9) (w 0x216c195806b100a 0x239411984af0a8a 0x1f8c0fe888904c6 0x56c2298107021a)) (q (w 0xed20afc16102be 0x13bc246832b0702 0x1b34421823e82c3 0xcbc3ec86090d92) (w 0xad630486be8527 0x201410d80ab0526 0x2e12149c32f0316 0x23ec45342cb8022)))) (q (q (q (w 0x37c18881650846 0x15ea130c28d04c2 0xbfc576802d051e 0xf0406f81a1060a) (w 0x2054159868f079e 0xba42d7819f11ae 0x68616586b281bf 0x28211bc23713ed)) (q (w 0x12bc0c2823703ee 0x4423a86d0851f 0x1a6401082cb8e02 0xb3e232802105c6) (w 0xafc19b822b0df1 0xe3c00883ed0b6a 0x121417d83890042 0x148416988ed0316))) (q (q (w 0x440cc85f1033a 0x1c1423486ff079e 0xb8c37a82cf000e 0xb5e01084650e02) (w 0x138402c8089012d 0xc0411a81b9056e 0xf3c16b801d0dee 0x16bc2f884690dfe)) (q (w 0x1c140ce81990a42 0x440e482e3000e 0x19cc00b86710dde 0x1c0437a82cf0406) (w 0x76236802108ca 0x8ba02cc021028d 0xaec17540898aee 0x1be422f87f8833b))))))) (q (q (q (q (q (q (w 0x2f7a15bc0590042 0xb3e008850309fa 0x25fa16bc2f90cad 0x178c10d42e59842) (w 0xc3c1c480471622 0xbf604087c485cf 0x1de217fcb85097d 0x8436582ff0a0e)) (q (w 0x1de217fc6ab1606 0xbfc3d0845f11ea 0xc061ab80a285ff 0x2c5a182c1f10749) (w 0x2f4422b4309875a 0x1c12188c2ed076e 0x2efa0a3c2ff028e 0x1de40a3846108da))) (q (q (w 0xbfe0108326828f 0x21220c4c49b0311 0x2da189c3910726 0x3fc0a3431b827a) (w 0x1904140863c863b 0x13f432185030a0e 0xab456580e2864b 0xdbc1be837b06f2)) (q (w 0x96410b80ab0316 0x11ac236832f02ee 0x116413e82a081c7 0x49408089af0052) (w 0x2b411e821501e6 0x2b2c41b410196aa 0x84197837d055a 0x62c3ff80290516)))) (q (q (q (w 0x84027810110a2 0x2a8c25784d7108e 0x8f45aa80ad025e 0x4bc07181790296) (w 0x211c55180ad095e 0x11b411e846709ae 0x11ac2d98b5508c2 0x1a42a240298042)) (q (w 0x122c477404f96fe 0x126414940e380d2 0x85c02780e3091a 0xa40a28b2d125e) (w 0x8423584610b66 0x62c3044029847a 0x51410482170156 0x13e01086b7020e))) (q (q (w 0x126414684870c05 0xca4390870d0e52 0x11ac2368461010a 0x13c423862d159a) (w 0x4c35b85450e62 0x9cc0048271001e 0x135c010832f0052 0x2a92004c23d109a)) (q (w 0x5ec0568237096a 0x8f4004817f02fa 0x53423084488013 0x2401080310a26) (w 0x5140134029847a 0x2601080090052 0xa636485070d7d 0x105a027c3250c69))))) (q (q (q (q (w 0x22ac0fc859f06de 0x84013813502b6 0x9e0868009047a 0x8440384af1111) (w 0x98c089892281c7 0x406086823d0042 0xd5c265820b0c0d 0x21aa089c2b50a06)) (q (w 0x23c24b81d71532 0xe3c034818d0d7e 0x86410b815b135e 0x8f419781130316) (w 0x1a601081f9004e 0xe3c0c683c70d7d 0x21440ad818b135e 0xcbc03480ab13c2))) (q (q (w 0x95c01b40698042 0x62c49780ab056a 0x614403838f10d6 0x1a424c88ef145e) (w 0x84013823d065e 0x297441e406983f2 0x1b34047811396b6 0x8f419781f900d2)) (q (w 0x1a600480210b3e 0x4340ff8af116fd 0x38c080892f020e 0x8411e802700d2) (w 0x83c219828e804f 0x842578a9b1546 0xa04013823d109a 0x9c0fb80ac80d3)))) (q (q (q (w 0x2bc41824101837a 0x21340808219042e 0x141c3af4101847a 0x12b450941258ed2) (w 0x842cf823d03b2 0x1a4010800906de 0x126418640698202 0x1f3428f84c708e6)) (q (w 0x101428085350a6e 0x1b3436486c516b6 0x167c1b781131596 0x1a4004823d065e) (w 0x14745ec41018042 0x2d6c16d8535026a 0x10c45514113823e 0x40c0e28b831182))) (q (q (w 0x2411e80211246 0x952081c069004e 0x841b7412f85e2 0x1e5400c88368297) (w 0x8f407680cf0226 0x1a456881030b3e 0x52c0048021065e 0x33e44082be8033)) (q (w 0x2a42d287e10975 0x2b4400c80cf051a 0x52c010832f00d2 0x6408986388033) (w 0x52c004859f047a 0x6622f81008013 0x2b4400c833b0d71 0x1a4437814b065e)))))) (q (q (q (q (q (w 0x117401080090d8a 0x241b785728013 0x10b2004c02100d2 0xf7a00cc6bf0b12) (w 0x1814004406985f2 0x141c1704009804e 0x167c03f828117de 0x1fe2cf8417004f)) (q (w 0x2c82054c507059d 0x2a43ba40cf873a 0x1b7427e81288153 0x4f40b38011004e) (w 0x13f434b40278152 0x7dc080c1f10c62 0x40e00889c10502 0x98c46081310159))) (q (q (w 0x27040818869047a 0x13ac50941038022 0x21ac11e831704c6 0x840138103089e) (w 0x218a081c1350022 0x35c1b2816100f2 0x2a6c5bf832905be 0xc5c4268a13095e)) (q (w 0x21ac11e800913c2 0x1e60088021089e 0x35e0138103026a 0x40e3b984fd0f2d) (w 0x840e8845d0b11 0x44e06b851d0022 0xa04089845f17d5 0x20f2089c01101ae)))) (q (q (q (w 0x21a451e81298316 0x4d45ad85350226 0xfba089c011004e 0x8435f886f09fa) (w 0x7e432141318022 0x18d20a5c8690022 0x52c27e814d83f2 0x2720a5c01110d2)) (q (w 0x220408f81cd1072 0xa040c580ab08ba 0x2040a58a3d13c2 0x4d406b81310226) (w 0x42013c0270022 0x13f4367404f809e 0x35e00880210d7e 0x6040c1810110d1))) (q (q (w 0x70454a81018022 0x84047886e8227 0x44c28d41318022 0x60c0c081010502) (w 0x44e22781018022 0x1fd20a5c1870359 0xc5c5098a8b0016 0x13ac008802109b2)) (q (w 0x8443584eb0296 0x44c08081670022 0x1eb422f800c8203 0x11745a988808227) (w 0xa04008802110de 0x52e008818b004e 0x21419783650695 0x109c2ee855d039e))))) (q (q (q (q (w 0x20140358545079a 0x10fc01f8079073e 0x2a6c426832905be 0x6f40c584af16fe) (w 0x7dc01080290152 0x4443581f9009e 0x201c269834a807f 0x241d980ad0c96)) (q (w 0xfc0d681af05a2 0x840a5886b03ee 0x440de8263004e 0x1174081403f8202) (w 0x35c042c559023e 0xfc0c58027089e 0x62c0138084807f 0x1512042c14b01ae))) (q (q (w 0x12a40d6806b1646 0x21ac227823d049a 0x2140df80110042 0x7ac027403f807e) (w 0x35c08f802703f2 0x1174081801110d2 0x2b624b8146810b 0x434083837710e1)) (q (w 0x1fa06bc2810042 0x117c04f407f8102 0x40611e8af4813f 0x4412682490a35) (w 0x47c1e785d48207 0x440c181328297 0x7d456880988267 0x3fc197849705f6)))) (q (q (q (w 0x152415988330a86 0xfc0138171038e 0x4cc21f80a9013e 0x214140886f023e) (w 0xfac1ea80110042 0x5de22e888082c3 0x214008828102c2 0x51c0a5817682c3)) (q (w 0x9c099843f02c2 0x214140886f0152 0x352099c0110042 0x12d424a82fb0262) (w 0xfcc20184550a36 0x150c07f832f051a 0x1524159883311f6 0x52c0b881c7028e))) (q (q (w 0x9c1ea8881023e 0x21bc054809f007e 0x4414081330042 0x146a054c45d010a) (w 0xa0408183c31756 0x32098c47b0022 0xbec0ba832f01fe 0x117454c84971102)) (q (w 0x10fc098814709e2 0x21bc09981030152 0x214140803f0042 0x21604f82e30022) (w 0x84014816700fd 0x21443581f9009e 0x22a41d5407f8022 0x201c07184f109a6)))))))) (q (q (q (q (q (q (q (w 0x28f44288af502b6 0x21ac0fc807f0012 0xfc0b380110042 0x141c36e403f810a) (w 0x141c32b407f8dce 0xfc227409f8cbe 0x11f4056403f810a 0x113a054c2fb079a)) (q (w 0x141c31840e3810a 0x2140fb80ff8cfe 0xfc0718249049a 0x9c02041038022) (w 0x8f40ee824f01ba 0xfc110801101c6 0xbf2013c0850206 0x1c6201fc08104be))) (q (q (w 0x3fa020c7290a0e 0x202c0a3408583e2 0x38e22d802681bb 0x21600881f70109) (w 0x9c23280e31509 0x167c230886a804f 0xc5c07f40e3804e 0x9c2cf817b03ee)) (q (w 0x40e00880e30502 0x11ec01f803100fd 0xa0401480270b3e 0x202a018c0110042) (w 0x14d417d851d13e2 0x1e403f82fd058e 0x12bc5bf8807071e 0x13c0408031028e)))) (q (q (q (w 0x7dc01080ff0052 0x38c0fc81f10502 0xc6008810304c6 0x73c257818b1235) (w 0x14d412f851d028e 0x204020807f052e 0x9c2cf81f9009e 0x8407182810052)) (q (w 0x51403c403f8022 0x51a020c0270b3e 0x27c1d68233032e 0x13c020807f007e) (w 0x12e407f883f03f2 0x840188029024a 0xa04013859f03ee 0x212014c01101c6))) (q (q (w 0x119c01440318502 0xc2014c0270b3e 0x4401480e3049a 0xa64e981468023) (w 0x2612018c48f028d 0x46008844f004e 0x440d540278642 0x10600883d2807f)) (q (w 0x4415f404f8442 0x14e203fc08100f3 0x23c03c40858022 0x1b9c4c386e2813f) (w 0x4403d814281c7 0x53c468845681ff 0x51a081c01106c6 0x12440a34125861e))))) (q (q (q (q (w 0x4ce24a81468263 0x51a0a1c47b0979 0x11ec1eb41458ffe 0x58623d81ae8297) (w 0x51a0b8c0110455 0x442654175895e 0x5e600884c882ef 0x51a0bec30b028d)) (q (w 0x122c0a3417f862a 0x61600884dc8307 0x51a0c3c01109bd 0x6a40a34197834a) (w 0x69e0d38146834b 0x24920d4c8f9028d 0x4422b41ab88f6 0x6be49c8146835b))) (q (q (w 0x51a0dec993028d 0x442f541bf93b2 0x71e00883ec838b 0x54a0a7c011029d) (w 0x440b241538022 0x666008819882cb 0x67a0e7c01105d1 0x44347419f8022)) (q (w 0x77649b814683b3 0x6ea0ebc01103ad 0x1eb40a341bb8022 0x7fe4f1814683d7) (w 0x51a104ca6b028d 0x29140a3420b92f2 0x85615c8146841f 0x51a0c9c193028d)))) (q (q (q (w 0x11ec1de422b94ee 0x9265118146846f 0x51a118c0110461 0x4411a425594e6) (w 0x9665898146846b 0x1e3212fcb11028d 0x11ec376428f88f6 0xa5e4b081468527)) (q (w 0x22aa150ca9b028d 0x11ec2a842b588f6 0x92e008824a8573 0x51a023c047028d) (w 0x16340a342bf9656 0xb3e5a58146858f 0x51a154c2a9028d 0x4405b42db96fe))) (q (q (w 0xa8e00882a2816f 0x2e120b5c01102d5 0x441e442e18022 0xbf623d8a1285d3) (w 0xf0a162c0110589 0x11ec1a1430588f6 0xce00880328617 0x51a0b1c163028d)) (q (w 0x4400a40f381e6 0x360068146802b 0x51a022c045028d 0x11ec09c4205840a) (w 0x13623d804c8273 0x51a05ec0110179 0xca40a3430d8a8a 0xc564318146861f)))))) (q (q (q (q (q (w 0xb0218bc47b0659 0x24c0a342c18022 0xc6600883188127 0x36201bc011006d) (w 0x1c0a340d98022 0x7e23d801e800f 0x27ba032c065028d 0x440ef432188f6)) (q (w 0xc96427814683bf 0x51a121c47b0485 0x3a40a342338466 0x1ce039814681d3) (w 0x25620f4c01103d1 0x96c0a343278022 0x806100814684b7 0x37a13dc27b028d))) (q (q (w 0x4413040df8022 0xc46008831084c3 0x51a194c3b9028d 0x11ec168427584ea) (w 0xb96172814685a3 0x51a173c2e7028d 0x4418d432d8b0e 0x4600884748637)) (q (w 0x86a089c113028d 0x18d20a3c255072e 0xe3c0d6425585e2 0x1acc0ca801e866f) (w 0x1c044fa86b28677 0x119452c43438dfe 0x10e13e8042868f 0x1aca05cc0b90139)))) (q (q (q (w 0x8bc383427d896e 0x71c0d6856d06ae 0xd6e22f8ad4869b 0x1dd439c82610ee5) (w 0x9841ab81ac84c3 0x118422e835b0b3e 0x724197845b08be 0x15541174261871e)) (q (w 0x11840c5859f0562 0xc7422e807b08aa 0x98409289010552 0x43c0e488411532) (w 0x47c29242618752 0x118405587210d3a 0x24040d4807b08ba 0x9bc13883a9021e))) (q (q (w 0x914254426f84c2 0x9c41398a2f0266 0x12640c641338026 0x1c64137832f0266) (w 0x7241c782610e62 0x11c07983888267 0xd5c0a086f8808f 0x15dc0e4832f029e)) (q (w 0x227c375414f82a6 0x153c0e4879d168e 0x11842cf814f02a6 0x116c54c8047024a) (w 0x235424c824d0442 0x4cc27881c910f6 0x270a023c45d08a6 0xea4187815d1396))))) (q (q (q (q (w 0x11c11981750542 0x8a2023c453021e 0xc14038813385e6 0x104368414f808e) (w 0x81c471878e82bb 0x54c2ae815d032a 0xc14230845b0b3e 0x53c14982450442)) (q (w 0xad2023c45d008e 0x4ca0a7c10d048a 0xa4a099c0710502 0x44a0c6c13304a6) (w 0xd4c197800d052a 0x1be45d281ad006e 0x16d413d810f0de2 0x634278838f038e))) (q (q (w 0x724023825308a6 0x12dc38340378842 0x67a01bc133006e 0x35c01b41138b92) (w 0x41c10684f0806f 0x9340c0828108a6 0x1be206bc037008e 0x54a083c4b7069a)) (q (w 0x4d417e413394fa 0x1bca0c0c70115da 0x9141e7818108be 0x12dc37b86d10e02) (w 0x235c08681c908b6 0x60602380d7033e 0xa4c0a7822102b9 0x256c3b2414f88a6)))) (q (q (q (w 0x914278838f00e2 0x604371878f0cb6 0x66442f814f08b6 0x11c06b803708a6) (w 0x1bfc11182c480e3 0x1c20a7c9830cb6 0x126419d415d83e6 0xb14110845b09da)) (q (w 0x7240ae86f70162 0x1c402380d708a6 0x126422d84da8163 0x1934027845309da) (w 0x5942f9814f0162 0x35c01b8071032a 0x22d201bc45d008e 0x1c606b804108be))) (q (q (w 0x117c0068107065d 0x88427882a1071e 0x11c06b803700e2 0x1b2201bc1c908a6) (w 0xb3a023c45b068e 0x85418e80f300c6 0x1b3404886be80e3 0x126435b835306ca)) (q (w 0x243c1ea86c304be 0x2c60928389071e 0xa24058820f14a1 0x49435b81af121e) (w 0x1b22058c6c307aa 0x25c22f853514ea 0x1b14278842f129e 0x10c1b882a90802))))))) (q (w 0x1ec24c830d0d9a 0x1140f5820906a6 0xc7410880ab04be 0x32c12480950046) (w 0xd4436180710712 0x23824a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,102816619053134),(4,139102583791803),(6,995415378846400626),(8,7181131823),(10,292766964819116057),(12,1035927976296505391),(14,7896138809285666750528),(15,70730646814484620961644594),(16,1581239),(17,5132009245120630330234582122512438),(19,287),(20,9298276030114096889970),(21,74961887183172657987985472),(24,134155586650226),(25,3579082731499056414794),(26,873796744135131270),(27,139104395567159),(29,9335038907827223019674),(31,155),(32,532540),(34,990912328974811250),(35,129204830871606),(36,1687747),(37,1414199006430904349),(38,9298276019114752237646),(39,1548353),(40,1139531114798792861),(44,1499201),(45,247616118444883903609112182790),(47,8486470663288824971398),(50,842273745968218226),(52,8855473083356948062247),(55,463924642386993199),(56,68917110632761708053446770),(57,68915893008025859866706034),(59,76472675473257231524511897),(60,22),(63,450585),(65,1540297598853333017),(66,26),(68,3547201),(72,544999333096554584),(73,132503701987442),(75,19193348118),(76,12618036865563303231567),(78,2342938),(79,712759),(80,1026919683100868776),(81,1585335794821431325),(82,50583642456090),(84,97863179329587),(86,124258908258418),(88,579425459700828088100897833014),(91,2535548808413768866215935795871778),(92,19193880587),(94,11142887389289694806063),(95,56628540203033),(96,8855279414832968810608),(97,1585335794821455960),(98,8412701699742826209419),(103,63225878470678),(106,1540278906820018198),(108,8080367511959618904086),(109,1558295504352788506),(110,1139547609016713330),(111,2332742054721878788405404268773410),(112,30239925420054),(113,886437612163849164542370693178),(114,436899747295928380),(115,68727597850712),(116,76473745596113477034147954),(122,1572886),(123,1053963273782313099),(124,626466576730762747728709083290),(125,873796743799586950),(126,124804368777350),(127,10133889074),(128,76473192036149335736828076),(129,1139514067938713625),(130,1139531116342124698),(132,284756435391235138334423597062),(137,359),(140,118207567044691),(142,14351864157160289263626),(145,68725987016733),(146,120410953375858),(147,70126220951342823417389230),(148,12012937238),(150,1117024663345430617),(151,72544035606946512267501639),(152,134154512908402),(153,385066),(156,623997044287575774020696080499),(160,21475369020),(161,1117027411990839411),(162,7158178972145177116786),(163,58639839069350577686233202),(165,15705333875),(166,136902150455320),(168,1053937981860438154),(169,432),(171,66528037625944),(172,563016481593196636),(175,626469297219536610034090655841),(176,819754100241612915),(177,68916852360312683276427378),(178,420),(181,3154460710),(184,193520556802136),(185,856730677555863171585989828686),(186,139104933027954),(187,206716307144792),(188,206716307144808),(190,118211795902578),(191,120410684416114),(193,134704335839346),(194,1711436585663037500),(195,1711436585662906428),(196,4612231017211802509372),(200,43435675926550),(201,1017933926738862194),(203,102816619585650),(204,416),(205,11289920815357093109783),(206,986402131606552718),(207,424),(208,864791190926000175),(210,102816350888050),(211,100617327632498),(212,986406529451376754),(213,9298280537014675341427),(214,6510313560),(216,9150620988537844391958),(219,138554572505147),(221,63140865398124028221031242144504447042),(222,9298276030116244635762),(223,1139534964968824946),(225,8412584595705207955609),(226,5302206534),(227,413),(231,428),(234,777502516148493539412450148399),(235,213014),(236,481935743771099215),(238,124259646742642),(239,63779392602162),(240,1288079524898250777),(241,1966159),(242,2351296),(243,981884784526180375),(244,100065759461426),(245,986407080079966322),(255,76472675608380615521681522),(256,1017931725836279922),(258,571997215002210520882378014834),(261,7969961827575354515570),(265,76171182126839191988600874),(275,7969961829223347151000),(277,1121520564580032626),(278,1053955570086527073),(279,2621505),(280,517972787932479526),(282,63779392733266),(283,58337570698438026057629811),(287,544999334170386520),(288,157233853972505),(289,8080637785666051260531),(292,559615093345517799776568885302),(293,68727262249052),(296,15680849481816758296623),(298,83570467659800),(299,2891802),(300,986407080079450226),(301,1139547609419292786),(302,1058466323049865370),(303,1099002568590942322),(314,968391028141899890),(315,563016481593065532),(316,65289927034732198289334346),(318,12886392886),(319,8634112156672665083962),(320,139104932995265),(321,8634112154473641828406),(327,1135043460908097651),(328,30226318708691662163992582),(331,1099002566443196530),(332,2629654),(333,1040450275608486038),(336,1139547610761625714),(337,517972787932512298),(338,1035947225669755014),(341,869297543829495962),(342,3691397145),(344,8486367065094702358550),(346,9335169523759611019379),(347,1695927),(348,626472622134709627167352127603),(350,1058466873409683661),(351,986406527370879090),(352,58830449360938),(355,1049459124130234482),(356,8634062628076712738963),(357,1053947878403735599),(359,8412701704137785655410),(360,950359589014364275),(361,2343067),(363,10469908508),(365,1139547609687883890),(366,130305953980587),(368,6912663599),(370,76171477238713925323776114),(371,5030597196799992800624416151191666),(372,647190),(375,1892558),(382,6936818044912748806259),(383,626472622282310626644432740504),(384,12987070844371909402653),(385,12618009843414642122777),(386,1139543209829310579),(387,12470404365078758055954),(388,1139531115805499549),(389,7505115550093174195750185911320626),(390,1139547610090717298),(392,123314123386406114666496025),(393,14315123814493904920642),(394,1139547610493419634),(395,1135041810433212531),(396,483357),(397,2535566149850446600698311792255010),(398,1017933926738837618),(400,6899902032168378056819),(402,15369388146),(403,745531),(404,986407080079573106),(406,986406525491798130),(407,14362787926),(411,14831853656),(412,1753174),(414,3547158),(415,463919145969901590),(417,7261682063566002567025611843829807),(418,6288116491816483782657345130455062),(426,123314123386405015691821122),(434,9187505488733838868674),(437,8412692696941886718105),(439,117659959230487),(442,1925326),(447,131955221332032),(475,123314123386405014953541657),(477,563013731606028348),(479,114852565094406983399596124),(482,157236001890329),(485,2343063),(488,194620672491619),(490,15705358563),(494,9187577558973267247304),(495,8855473083357954695207),(509,2891798),(511,8855486620552029077654),(515,19193618461),(517,1621357445551800360),(518,891425031574052344718489354278),(524,16107626608),(528,991297),(541,8670992143371883397274),(545,136355549544560),(547,1135007167763120182),(550,16107815024),(585,157244793290811),(592,2089335797133173826439968242941962),(594,20268302378),(597,307044495029306091031446962228),(603,65),(605,19193585689),(608,1135043461982617780),(610,8412584595705744941216),(614,23689642006),(624,1338782651207984607975840436797446),(625,19194372122),(633,76473708738656327737770163),(646,14351864145614343323654),(647,13651153631026661179442),(650,14315123789751604543522),(651,14942272563556993163270),(652,15089733908562725388294),(654,3449143),(656,3514655),(657,3547451),(661,3449113),(664,3383583),(671,128107534688406),(677,3154427926),(679,3547439),(681,3350835),(686,3547447),(689,76473192009122789901680778),(702,8855401009271242760281),(705,1080944184179867760),(708,1035927976296177703),(715,3187027),(719,1425454),(727,3514715),(740,3481959),(756,138553096110173),(761,3449203),(776,68725987041368),(819,8486186851289478258711),(821,819735405792378934),(831,1080962878159519856),(843,1135006073687965820),(874,72539681625894415052931112),(983,136353267253361),(988,131955220676705),(991,13208413754460270542886),(993,1117024659184681049),(996,131955221250102),(998,3449209),(999,1035947773545725979),(1001,927843788289327131),(1008,3547423),(1015,8855419025868775497821),(1019,108205613165563492789141574),(1028,16107700288),(1043,3481903),(1044,28521652262),(1049,3449175),(1051,48384350666777),(1054,3691397142),(1056,9335079443522806939842),(1058,3416445),(1060,1747451636638908482),(1064,1139516821147631770),(1068,14430003350),(1081,869297544366366874),(1085,1139543211641364653),(1086,986394433817034909),(1087,119857237196827),(1092,136351657074840),(1102,2170465435547780508135207559380998),(1107,108202661326189092844003375),(1112,864790096045736000),(1114,13825998912),(1115,131955221004312),(1121,76472970792326687528386754),(1122,16107814990),(1127,111834973357749775526150194),(1129,990912328639144083),(1137,1396172513025081391),(1139,16108003425),(1142,8633918497494601515146),(1143,1139544860908855483),(1145,972895730905194646),(1147,131954280882240),(1149,3449191),(1151,118211594215559),(1152,8412710711340798935190),(1155,118211594494102),(1156,968389382498336903),(1159,120410617782426),(1162,8634112159971199967296),(1168,1053958323832209555),(1169,74960522106096258303393944),(1171,76472970792326687394119834),(1172,131956025802831),(1175,869297544030929050),(1189,563003285842837578),(1191,8634067138824709456076),(1193,986394433816969373),(1218,1974318),(1227,1058466323049701515),(1229,1040450275608510671),(1233,43435675926554),(1240,1139531665762771132),(1264,1139516821147566234),(1266,19193847863),(1270,1040450275608019079),(1272,170436315242518),(1274,108203104088588605979025455),(1277,118761684885527),(1281,8412710713539151020189),(1308,1035926881885814886),(1312,1026942225639629000),(1319,113261912268854),(1320,13825916982),(1322,12214738998),(1323,131953609941046),(1325,131953609793590),(1327,113261912399926),(1328,16107618358),(1329,15089733922307694616582),(1330,102816485294234),(1331,819754099772031030),(1334,75264044968212307621019794),(1344,19193880605),(1346,1966286),(1356,1974499),(1360,113259899133976),(1366,131956026753114),(1367,128656685744225),(1369,7969961829223346929810),(1371,1139531114798727325),(1374,53332488683585),(1378,990912328639144093),(1390,21475827777),(1391,113260167438364),(1393,126457662546022),(1394,9298276032309361516649),(1402,8633923006042299809964),(1410,138552290541681),(1414,9150404784419448447030),(1418,123615100178949695544115210),(1420,15053052125886106165314),(1444,1139544861982597307),(1453,2342934),(1481,1080977173152276544),(1486,1080992567254663265),(1496,1080983767806246939),(1509,9298240005716868702286),(1510,1080977172749623354),(1523,9335151511563211907253),(1527,8855491099955487432747),(1530,138554572914812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8c36784cd0145 0x2b141c486490156 0xd4c092835100f6 0x1b0c03881eb0d7e) (w 0x19ac4cb80b08047 0x243c1b28259040a 0xc740d281250d6e 0x5c2021c6c300e2)) (q (w 0x92412c835304ae 0x6f402180ab0196 0xe3c3618071024a 0x1f8427140a383ba) (w 0x5c41d485bd1202 0x9641a986bf0146 0x1c409280cb0492 0x2c2051c38f0d86))) (q (q (w 0x23fc0128401008e 0x1afc36182cf058e 0xafc1734025824a 0x69402180250cd6) (w 0x7743618071063a 0x9405580a2804b 0x92414e8a50804b 0x941c480230196)) (q (w 0x8e09286c300e2 0x1b22012c9a30d71 0xf5435f82f108b6 0xd44484829f0d72) (w 0x75a021c023024a 0x2ac021804780f6 0x92021c1250712 0xa9c19882890576)))) (q (q (q (w 0xd4419481310516 0x10c335806100ce 0xe2415780ab007a 0x49436186b7008a) (w 0xe0c1e582ce804b 0x1afc0b885bd0fc2 0x941c783530d86 0xf416981a8807b)) (q (w 0x1afc0b885bd0fc2 0x96012838f06a6 0x4944cd846507a9 0x296a012c0250046) (w 0x8c01286b91532 0x295422f86c88047 0x9635f82f30d72 0x66201ec5f302c9))) (q (q (w 0x1044584043908a 0x10608781110216 0xf9c1f484ed0442 0x186236859e808b) (w 0x167c51c851d11c5 0x19e230845d02ca 0xc9414b818b0d86 0xfa408583e30222)) (q (w 0x13c57a40a3821e 0x43c088810b1162 0xe3c1a98abc809f 0xbec147894f0356) (w 0x13c0c584850902 0x28e41e781650be6 0x118422e845f0f02 0xf94143828508b6))))) (q (q (q (q (w 0x42c05187711162 0x1cf2027c111021e 0x1a141ec845f01be 0x13c3b183950e36) (w 0x43c08586970ee2 0x116c3c0404f8222 0x11743bf404f809e 0x42c033404f809e)) (q (w 0x62c361810f0222 0xf8c0278325052e 0x894020404f87d2 0x43c088810b1162) (w 0x42c34b804f0dc2 0x239c022810f0222 0xb8436140418ee2 0x117451c80410042))) (q (q (w 0x1a94088810f0216 0x1063b888e708c2 0xf72022c07b00f1 0x57c5a4404f82ea) (w 0x96c11580e903fa 0x1622033c04102ea 0x153c05e40a380d2 0x8ec0e1821a8163)) (q (w 0x10414440bd8082 0x37e020836a81af 0xd92074c0411081 0x10450140f38082) (w 0x28602080a0820f 0x249a085c0411185 0x104536410f8082 0x53e0208a408223)))) (q (q (q (w 0xb3a0aec0411201 0x1040b1415f8082 0x3e602080f882c7 0x70a0bac0410409) (w 0x10403941818082 0x31602080c480e7 0x1c20c6c0410989 0x118454240418082)) (q (w 0xd04152407188da 0x167c09e82c0834b 0x4f6369826b04ce 0x7120d5c0450535) (w 0x6be385826704ca 0xfd2019c3950065 0x47c132826b0226 0x1184037869a8227))) (q (q (w 0x9ac132845d0e3e 0x6f623481ae80df 0x44e34d81130e3e 0x44a0e1c2f50e15) (w 0x1bc39381c308da 0xf601e848480df 0x1bc35a82f1000d 0x11b409e41138e2e)) (q (w 0xbc438584650e46 0x117c39387170226 0xd4c0194113835e 0x9a4135803c8067) (w 0x23ec3fb403d8226 0x11401e81650316 0x1ad413582650e3e 0x3d201ec1bd00de)))))) (q (q (q (q (q (w 0x2c52037c6b3011e 0x1f603c803d00fa 0x1bec31583110172 0x54c3f086f90ce2) (w 0xe442554113807a 0x67a09ec03d0726 0x10843d141af84a2 0xcbc25b806e837b)) (q (w 0x2e408e83128387 0xf40e781ad0a42 0x91c05581fe83d7 0x7642d787ef01b6) (w 0x27b401987a5039e 0xa7c022835105f6 0x118c3cc87690566 0xce3bb82e3001a))) (q (q (w 0xce01984690e85 0xcc2cf82e10f21 0xbf40bd80c1018e 0x7bc0c0867f0556) (w 0x8ec075826303ea 0x732019c0210d92 0x85c2cf818b07be 0x524364823908ce)) (q (w 0x324065858281b7 0x1e8c04887768193 0x2461c7835306d2 0xd243a1828b0321) (w 0xccc06b80910416 0x1ec03181310932 0xabc487801302be 0x5fc01f8389071a)))) (q (q (q (w 0x52404f87568293 0x10c0c341498d92 0x1c0c09882250932 0x1e940bf8021034e) (w 0x4b40d640438dce 0xe3c02180dd0eee 0x69c01f81630712 0x2b2021c17f0292)) (q (w 0x4c00281450876 0xfc0bf838d0086 0x11ac47640dd8016 0x51406e80ad07aa) (w 0x5fc0218013000a 0xe22021c00b007e 0x4c01a890f02ba 0x1ac01f80050016))) (q (q (w 0xa8c5f78060806b 0x10c12e87990f22 0xfc035838d055e 0x1b22035c44d08d2) (w 0x1ac3ab81a3013e 0x443cc4035806a 0x11b42328920815b 0x1194056859e81bb)) (q (w 0x2b606e86e708da 0x20437380cf0085 0x1ac03680750c7a 0x33a035c03f015a) (w 0x1b9c021806b00f6 0x197c18c86e68087 0x106436440438086 0xd447640438086))))) (q (q (q (q (w 0x97423680430016 0xd6226803f015a 0x5c406181b90279 0x14c43e685b502ee) (w 0x10e04b80e10a6a 0x2035c03d1139 0xf428c4001807a 0x1d601e884880db)) (q (w 0x6ea04bc03d0a19 0xf428b40ad807a 0x33e01e8a628187 0x2da06ec03d0941) (w 0xf408e40b7807a 0x47601e83b681c3 0x2c62096c03d06a9 0xf4188413d807a))) (q (q (w 0x57601e84e08293 0xc6a0b1c03d0625 0x394381403d807a 0x884123823d0fde) (w 0x39419b82da81cb 0x39630883730f4a 0x7420bdc4690f71 0x1b5408d81cd0336)) (q (w 0x46c0da82ac8237 0x92c222811d0aa6 0x8436487830776 0xe540a9855d06be) (w 0x62c07f853e8237 0x126401883dd09aa 0xf5403387a50236 0x54c2ae80db0f32)))) (q (q (q (w 0x8436482030f22 0x3942be863d02aa 0x19fa018c17b03f2 0xc60f8803103ee) (w 0xc6018835301c9 0x292033c0c902bd 0x36e3b48bb10fde 0x1fbc06d81190359)) (q (w 0x19c3bb803301ff 0xf7c0e9411b808a 0x21cc0a3818b0b3e 0x2040f0865f0476) (w 0x1b24394811b0c7a 0x15740e785210ed2 0x84022806702a6 0x30407f87768237))) (q (q (w 0x19e02280670236 0x19e03384690899 0x19c09289090899 0x1400180cd008e) (w 0x10a023c0ab00ce 0x1e0c01887a30f86 0x204018c0210d92 0x1da43bb80330c7a)) (q (w 0x843648047018e 0x2f406d40338156 0x78c3a1890905f6 0x19c04a87770066) (w 0x2ec409488728087 0x18f43b480810062 0xcc3bb80210d92 0x15744f840318086))))))) (q (q (q (q (q (q (w 0x5c424c85bd0262 0xe3c0a787770122 0x57c1c4835300f6 0xc40928259071a) (w 0x8436480670066 0xe3c1fd81708063 0x4940af838900f6 0x5c2019c25906a6)) (q (w 0x14ac2da80a701a6 0x5412085350a62 0x26c0ed40158102 0x24243dc4043832e) (w 0x197c00a863d012a 0x1c0c01980ab018e 0x9641a987770062 0x49447f80430d92))) (q (q (w 0xe3416187b8802b 0x1ddc00a80c90b06 0x2b200ac035024a 0x1e941ca894b083e) (w 0x6f426180e5009e 0xf7c1fa84650f32 0x5942cf884511f6 0x35c23682cd0332)) (q (w 0x6ac14a80070f22 0x1c0c394878305c6 0xc43bb80150ed2 0xbec0be8a850516) (w 0x110a019c34b069e 0x1da4019835301ca 0x1140188777002a 0xc60108922802b)))) (q (q (q (w 0x2222019c021046d 0x9fc07140438042 0x31409c81d5036e 0xa2c14a81a501f2) (w 0x11b42cf800305d6 0x148c00582430656 0x11940b288fb02a6 0x117c1c5838d08d2)) (q (w 0x11b425240478586 0xc8409a81530a9e 0x11e15b800b008e 0x298200cc0190b3d) (w 0xcbc0e7852113ca 0xadc22f8047024a 0x54a023c2c3071a 0x1194190804f8162))) (q (q (w 0x167c15b800b08d2 0x6a4023803908da 0x13c2cf40398586 0x23c034854a808f) (w 0x117c234801914ae 0xadc197846d0b3e 0xe2200cc03f0072 0x8040204039824a)) (q (w 0x13e414819e8083 0x1452033c1350265 0x96c1ff406981c2 0xd6441b4091862a) (w 0xa340e2409b851a 0x2c603f86b8814f 0x19a4360807d0291 0x1f60e785210172))))) (q (q (q (q (w 0x30603a835d0359 0x3840f5835d00e9 0x3160e785210172 0x32613b839b05ad) (w 0xa2066c2d70cbd 0x35a014c0fd01f6 0x292069c859120e 0x2aba052c1d713f6)) (q (w 0xb8436340db88be 0x8b2071c78f0042 0x38c2cf879908da 0xbb406240db81b6) (w 0x11742348b9c81c7 0x2ac06c40db81b6 0x2d605a81d681cb 0xb6016802f0581))) (q (q (w 0x229c0e9818b0151 0xeb432b40a9823e 0x3ee0108a4e81f3 0x29a06dc0db0ee9) (w 0x264084809d005e 0x2343f0883305aa 0xcfc0a98165035a 0x3c40778168805f)) (q (w 0x26604f8338811b 0x4f204fc06d0b81 0x31435840a780da 0x1b7417686df0dd6) (w 0x3be14c8adc818b 0xe2078c03d0b3d 0x6b40eb838f0156 0x3fe0458b5a81fb)))) (q (q (q (w 0x2e4a072c0e503ad 0x292084c6f908ba 0x46e1ca861106a6 0x35a08ec04502bd) (w 0x49a06bc0df11e6 0x4b4017412786d2 0x14841798492805f 0xc9c39b412d839e)) (q (w 0x3ec35f412d825a 0x46a098c02101f7 0x79c31a86430176 0x2ab205dc02103f2) (w 0x20405d8281064e 0x2ee03c808f0672 0x1e404081f90c51 0x58c06040bb8176))) (q (q (w 0x2e406280b5012e 0x1b6c36b82ed01fe 0x1b7c33686eb0dba 0x73c29080bb025a) (w 0x2d601080fb0042 0xaf403880f10ee9 0xd2c483810701be 0x143c02582fb0cae)) (q (w 0x6543b786810e32 0x93c17d88ce8097 0x2ac32b80f9020a 0x12c3be8085080e) (w 0x65403d808f0672 0x17cc2918b5b0dba 0x5940a981e90a42 0x1dec36e8195039e)))))) (q (q (q (q (q (w 0x12e17980b50042 0x12041e8813b013d 0x1d24026803d016e 0x17cc0ca86770e76) (w 0x1dc0a1403d82ca 0x93c07583ad09de 0x21405587d30076 0x18bc235859f007a)) (q (w 0x21c04580810672 0x1c3405a83eb011e 0xee03c804b0dae 0xec05a803f02bd) (w 0xf603d808f0672 0xd5c072404b85d2 0xd4c1d3817480ef 0x49407e8039121e))) (q (q (w 0x2ac3e980770672 0x12c3a3873903ae 0xe605a803b007a 0xe404082f30299) (w 0x7e4317403b80f2 0xe401d80790102 0x36a01cc4690262 0x46038859f0022)) (q (w 0x12142408323060d 0xf617b80ac8077 0x262025c4670021 0xba41a24071823a) (w 0xec17083d08133 0x23406785c10b36 0x153c2f9841d0166 0x23c045837302a6)))) (q (q (q (w 0x65400884650132 0x12c2cf81650a3a 0x148404e80210072 0xb843e74011839e) (w 0x27401c859f0133 0x12c0e785210022 0x21405580708023 0x27401c809880e3)) (q (w 0x14842cf801100e2 0x84530804b039e 0x11a025c4610023 0x11e02580390042) (w 0x46023845b0021 0x4436e846d1799 0xe417086e2808f 0x167c01080398d62))) (q (q (w 0xe2023c011008e 0x11c4c280210022 0xe602280d68023 0x542023c4691509) (w 0x59c237404b82ce 0x2660b3892080e3 0x2bd204fc1670ac5 0x59c16440b382ce)) (q (w 0x2de0b38100816b 0xe205cc167024d 0xf6c240403984ea 0x4416540bb87c2) (w 0x3161b681aa8183 0x184202dc2d900b5 0x18201ec395007a 0x30625b84650182))))) (q (q (q (q (w 0x22d205cc4110171 0x4625b80110182 0x1ce432881230e91 0x33e10180108183) (w 0xeb408282dd09e5 0x31c123830900a2 0x254c00840518022 0x37e0a2801081af)) (q (w 0x42065c0cb0021 0x84400840c7818e 0x3c611d801081cb 0x4207cc21d0021) (w 0x87c00840fb8432 0x3fe11e801081fb 0x42080c2390021 0x24bc0084105848a))) (q (q (w 0x26604c8010820f 0x4208dc8d30021 0x278400840338066 0x27e04f8010823b) (w 0x42093cac50021 0xbfc008412d956e 0x4e617e80108263 0x4209dc8ef0021)) (q (w 0x2cc008413d8556 0x2d605a80108167 0x42049c0930021 0x1940084007800e) (w 0x50e190801080cb 0x42039c0730021 0x214400841458402 0x33e067815c828f)))) (q (q (q (w 0x420a4c87d0021 0x24008414d90f6 0x53e53280108013 0x4205bc0b70021) (w 0x5400840bd817a 0x15c14184848023 0x192200ac08700aa 0x15636686cf0602)) (q (w 0xa202bc0611509 0x494020819305ca 0x3a44d8810a8053 0x3da020c90701a6) (w 0x49401484c103ba 0x15a014c19304be 0x2c3423f4057930a 0x272030c2830d9e))) (q (q (w 0x110405640e990fe 0x1b0436486c705ee 0x1b3c0c486c8815b 0x1afa07bc6cd0d8e) (w 0x2bc052405580aa 0x19c02b40a586a6 0xe3c13b8b04815f 0xd601a811b0f5e)) (q (w 0xd40b98a811251 0x3340e785210b5e 0x14168806300be 0x50c07e84650442) (w 0x2bc08e8139027a 0x6240648766800b 0x17e1708794806b 0x1e5c3cf8ae513e9)))))))) (q (q (q (q (q (q (q (w 0x9dc1c7811a80c7 0xc2c02f8063006a 0x88404c818b01ee 0x4f409c814301fa) (w 0x67c2e480af023a 0x15c00281650be6 0x3f40fb80a0800b 0x160578005020e)) (q (w 0x14740e686671079 0x56c15c403582ca 0x68437f405f856a 0x18a04cc05700c7) (w 0x1625b8057000a 0x58422d800b0095 0x2e08e8147060a 0x7a025c45b0009))) (q (q (w 0x22c035818f093e 0x10240b58079002a 0x1bec3808343023e 0x172437f87070d66) (w 0x12dc0b285f3033e 0x15c002800b0096 0x103407085cc80c7 0x5ac0958079027e)) (q (w 0x245408f80371162 0x1bfc35986710e02 0x12dc0cf85c908e2 0x2c03184c308b6) (w 0x15a005c00500ae 0x30c183406385c2 0x102c2e685d10b2e 0x39c0bc81df063e)))) (q (q (q (w 0x71c30081170396 0x1ae0b7808b0936 0x1e44f2809d002a 0x67c41381cf0a42) (w 0x1e5c34381650be6 0x11c402b80630f2a 0x9dc02d81848143 0x16e02e80cf036a)) (q (w 0x16c090801b0461 0x148403c809d005a 0x17cc240860d039e 0x1b1c00dc1c702ca) (w 0x1b3c14186cd161a 0x19a436086c500c2 0x12c0b285f30142 0x16e005800500ae))) (q (q (w 0x100c0fc84b70685 0xdb41a5831709aa 0x1ec040832f0c72 0x73c290807913ca) (w 0x18c02b819f0b92 0x12e02d800b0096 0x504359810101f5 0x128c240818b036a)) (q (w 0x15b4360815501ba 0x1760b285f3038e 0x299c0fb80890d65 0x54016816f00ba) (w 0x54c3678079013a 0x67c41381cf0a42 0xa0c36281650be6 0x16c025845b0d8e))))) (q (q (q (q (w 0x1600280570016 0x15c0028067029d 0x2dc0e08be6800b 0x45c034400b821a) (w 0x5bc03c8137027e 0x560cf88270266 0x352002c03f0009 0x13c02b403f8152)) (q (w 0x22c408280f88097 0xdb41a581fb05a2 0x120c08c8176809f 0x6cc0278707093e) (w 0x18040b68015026a 0x153c046807b038e 0x54c3f0809d0156 0x17cc05d808f065e))) (q (q (w 0x1e4040862b02ca 0x1e402581cb00ae 0x12dc3804015896e 0x7ac31a4015802a) (w 0x43c1a9836d03ce 0xb4405c80bb0696 0x4740a3805f0316 0x2ac00a80ff0016)) (q (w 0x23c046809d065e 0x1f842f9807b0102 0x54c0b280790a9e 0x1422e814b00ae) (w 0x2e0028463004a 0xca00ac4630009 0x952012c0b500ce 0x7e431e403383f2)))) (q (q (q (w 0x20425b88f70066 0x7e4379403380f2 0x204019862f096e 0x9402b403380f2) (w 0x4fc1cc80a6804b 0x84c3b7875f077e 0xbc401280db0ef6 0x153c04681c70c1a)) (q (w 0x1e4045808702a6 0x73c290809d0156 0x1ac3d1402580ae 0x12dc5fa88f7004a) (w 0x54c2a7808d07d6 0x2744f28079010e 0x9602b81cf0a42 0x61406880bd0ca1))) (q (q (w 0x1d1c379862f02b2 0x943a48bcb009a 0x1e404e80810156 0x71c30681cf0a42) (w 0x2c0028033096e 0xd4c13c400b802a 0x1422e800a802b 0x11a4528800508d2)) (q (w 0x1440964005800a 0x14010837e8017 0x6c11a4025896e 0xce22e80248037) (w 0x166401781130075 0x403681ed0316 0x5bc08a812103b6 0x17cc03d8053005a)))))) (q (q (q (q (q (w 0xba404282ed0a9e 0x1bfc48a815302ca 0x19c437d87010df2 0xcc02c80210de6) (w 0x15c002802508b6 0x1d424e801e8003 0x5c04f80970316 0x19c401582ed0006)) (q (w 0x1be401087070df6 0x21401680ab00a6 0x116c380891505d2 0x8437980570e12) (w 0x1c0448a801a8007 0x1c1c001849b08b6 0x72433886fb0dfe 0x15c01280050042))) (q (q (w 0x625b80010066 0x600082b70009 0x52406b80f10319 0x16146803e8007) (w 0x5ba00bc2e10c71 0x6e0a9854f0146 0x27403d80ab00c9 0x9c00fc00116b6)) (q (w 0x18ac04082b0804b 0x20400b40278d66 0x15c0848026802f 0x34a012c025096e) (w 0x62c0c1883d00f6 0x13c427780b308a2 0x402b8037037e 0x18ac03f86b2804f)))) (q (q (q (w 0x401282e3000e 0xcb40ce4025896e 0x2acc06f80f3053a 0x1c0928145063a) (w 0x6600c800105c6 0x5e02b801700f1 0x2e018800b01d9 0x54c3f084bb1541)) (q (w 0x8422e801114be 0xae01280090002 0x24c07f82810015 0x1b32005c001004a) (w 0x89c1a9803502ee 0x126405b818b0306 0x71c09d814d0c02 0x1c4140800b001a))) (q (q (w 0x2401080570056 0x2e1ba80250002 0x2b8c55080bf00ad 0x422d801108c6) (w 0x9422d80210f92 0x20cc09783028057 0x1dca016c3c50a6a 0x20cc47d802d000a)) (q (w 0x15c1e285350a3a 0x94010832f118a 0x26c35f4005916e 0x1435c86270d8a) (w 0xac1b7832f08b6 0x1623180250042 0x1f2422e807f116d 0xae012802108ba))))) (q (q (q (q (w 0x49412f84d31565 0x1842016c1450042 0x18d41ca82b3002a 0x1ec04081e70c86) (w 0x2c010802d05d2 0x36c01583d50002 0xba200ac025000a 0x94010801506de)) (q (w 0x5403f862e802b 0x56012802114a2 0x190431a80e303cd 0x20404680290c6e) (w 0x67c03c882706de 0x9401083d50002 0x1f435f402d80ae 0xba41b780230d7a))) (q (q (w 0x2c000802d0c4e 0x8400a802b000a 0x2c43174005804a 0x160128021000a) (w 0x31c197836f01b1 0x48c35e86490046 0x2e35f86cf088e 0x24200ac4690009)) (q (w 0xc3416f80450222 0x3fc16d82a10032 0x11941ea814508be 0xae00080250012) (w 0x18e43ca81030ee5 0x3fc002802b00c6 0x2da016c015004a 0xbe01280570086)))) (q (q (q (w 0xb4362823f0d99 0xbc0c18ab306a6 0x51401581310932 0x119422f801107aa) (w 0x9401080010012 0x18ca015c015000a 0xcf41b78019007a 0x190c31a863d0882)) (q (w 0xac010807f0c6e 0x541ea845f0986 0x54c002846501b6 0x401281c70c1a) (w 0x1af41ca80ac805b 0x1afc1ac832f0032 0xf5422f84c30016 0x18343678627002a))) (q (q (w 0x1194010802d038e 0x4012802b000a 0x2e00a8016800b 0x8c17d8083065d) (w 0xe3c32486bd024e 0xd8c0d681230c22 0x1b3c35f81651066 0x1400586270d9a)) (q (w 0x9401080010056 0x2e22e8046800b 0xcba00ac0ff004d 0x6c402b401780de) (w 0x6604780ef011e 0x118c011c4b70131 0x15b4117837e804b 0x1c171801f0a62))))))) (q (q (q (q (q (w 0x1e22d80250002 0x1ec047815f065d 0x140628b92804b 0x117425b86f9002e) (w 0x12dc40440178046 0x1bcc07180f48047 0x8a013c6fb0ce2 0x1dc383402388ba)) (q (w 0x394020402b8df2 0xc72012c07b004a 0x1c1ea80010252 0xc740df8125004a) (w 0x8c00383d50002 0x64047802a804b 0x5c0118025065e 0xa40e1401984fa))) (q (q (w 0x1c1ea80010032 0xa42003c0170046 0xb340ab87bf06ba 0xcbc22f80390022) (w 0x23ec03d808f0116 0x9c0b2807905c6 0x1c1c37f86f7023e 0x1400086fb0df2)) (q (w 0x1c00b802300ae 0x1c0d78056800f 0x1e13e80170046 0x1e00381e5003d) (w 0x406582bf0239 0x37a00bc0070012 0x5c18e8041012a 0x6fc07f8005024a)))) (q (q (q (w 0x5e00380090002 0x5c006801514a1 0xbbc1ba83d500e2 0x4004802100ae) (w 0xb4c039400d800e 0x40a987e101fe 0xbe40744015800e 0x44002801501d6)) (q (w 0x117c0a987e10012 0x119423483d5002e 0x260038001001a 0x1c00280eb0005) (w 0x364f28a508007 0x4600381f90009 0xc29089e500a9 0xcbc0e381cf0b6a))) (q (q (w 0xbbc1ea80110052 0x8400483750002 0x29439b4001800e 0x212001c5e90182) (w 0xbcc001401190fe 0x2ac05e801115be 0x40e78521013a 0x600380050012)) (q (w 0x1484000800d065d 0x60038021039e 0x84005801b00ad 0x6000845f000e) (w 0x9b4000400384e2 0x1e0078000800b 0xd42004c0130001 0xc388807900f6))))) (q (w 0x2001c001000a 0x7435b40058092 0x148419a89e5096e 0x1c0048003039e) (w 0x1000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h92 h95 h112 h119 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577184 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 Z1446 92),(R Z2644 u123 123),Z3858⟩,⟨(R u15 Z518 15),(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨(R u82 Z901 82),Z2076,(R u63 Z3269 63),Z4074⟩,⟨Z1223,Z2309,Z3637,Z4144⟩⟩,⟨⟨(R u65 Z127 65),Z1500,Z2710,Z3918⟩,⟨(R Z561 u79 79),Z1793,Z2971,Z4023⟩,⟨Z936,(R u34 Z2122 34),Z3337,Z4092⟩,⟨Z1268,Z2344,Z3721,Z4162⟩⟩,⟨⟨Z244,Z1533,Z2755,Z3938⟩,⟨Z650,Z1892,Z3017,Z4042⟩,⟨Z1043,Z2198,Z3496,Z4109⟩,⟨(R u82 Z1323 82),(R u63 Z2396 63),Z3774,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u92 Z1644 92),(R u127 (R u119 Z2841 119) 127),Z3958⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R Z1955 u104 104),(R Z3201 u61 61),Z4058⟩,⟨(R u82 Z1120 82),Z2239,Z3591,Z4125⟩,⟨(R u92 Z1424 92),(R u34 (R u18 Z2561 18) 34),Z3817,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1470 u31 31) u61 61),Z2656,Z3866⟩,⟨(R u15 Z525 15),(R u98 (R Z1745 u66 66) 98),Z2947,Z4006⟩,⟨(R u82 Z907 82),Z2091,(R u63 Z3273 63),Z4078⟩,⟨(R Z1233 u72 72),(R (R Z2325 u111 111) u125 125),Z3644,Z4149⟩⟩,⟨⟨(R Z139 u68 68),Z1507,(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R u92 Z610 92),(R u98 Z1828 98),Z2989,Z4030⟩,⟨Z966,(R u98 Z2145 98),Z3412,Z4096⟩,⟨Z1280,Z2363,Z3735,Z4166⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1539,Z2779,Z3944⟩,⟨Z663,Z1901,(R (R Z3093 u28 28) u59 59),Z4046⟩,⟨Z1058,(R (R Z2217 u111 111) u123 123),Z3539,Z4113⟩,⟨Z1341,(R u63 (R u15 Z2402 15) 63),Z3789,Z1341⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2849 119) 127),Z3983⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),(R u119 Z2000 119),Z3223,Z4062⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2257,Z3601,Z4129⟩,⟨(R u92 Z1428 92),(R u98 (R u82 Z2587 82) 98),Z3829,(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1479,Z2681,Z3875⟩,⟨Z541,(R Z1768 u36 36),(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨(R u82 Z914 82),Z2103,Z3319,Z4082⟩,⟨Z1242,Z2330,Z3683,Z4154⟩⟩,⟨⟨(R u1 Z213 1),Z1513,(R u119 Z2730 119),Z3929⟩,⟨Z628,Z1855,Z2995,Z4034⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2157 98),Z3460,Z4100⟩,⟨Z1286,Z2375,Z3741,Z1286⟩⟩,⟨⟨Z406,Z1545,Z2793,Z3949⟩,⟨Z681,(R u34 Z1910 34),(R u92 Z3112 92),Z4050⟩,⟨Z1072,(R (R Z2222 u111 111) u123 123),Z3559,Z4117⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z2511,Z3799,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z478,(R u98 (R u65 Z1694 65) 98),Z2859,Z3987⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2019 40),(R (R Z3227 u125 125) u128 128),Z4066⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2275 u112 112),Z3616,(R Z4134 u112 112)⟩,⟨(R u92 Z1433 92),(R (R Z2616 u55 55) u59 59),Z3835,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1496 u95 95) u125 125),Z2696,Z3883⟩,⟨Z554,Z1781,Z2965,Z4019⟩,⟨Z924,Z2112,Z3327,(R Z4086 u112 112)⟩,⟨Z1256,Z2335,Z3703,Z4158⟩⟩,⟨⟨(R u65 Z232 65),Z1528,(R u119 Z2739 119),Z3934⟩,⟨(R u15 Z633 15),Z1874,Z3004,Z4038⟩,⟨Z1032,(R Z2191 u59 59),Z3465,(R Z4105 u112 112)⟩,⟨(R u18 Z1297 18),(R Z2379 u112 112),Z3762,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1628 u24 24) u28 28) u31 31),Z2802,Z3954⟩,⟨Z707,(R u34 Z1922 34),Z3196,Z4054⟩,⟨(R u82 Z1107 82),Z2230,Z3575,Z4121⟩,⟨(R u92 Z1375 92),Z2541,Z3806,(R u92 Z1375 92)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1731 98),(R (R Z2911 u104 104) u128 128),Z3994⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u8 Z2031 8) 40),(R u63 Z3265 63),(R Z4070 u112 112)⟩,⟨(R Z1176 u95 95),(R Z2299 u61 61),Z3620,(R Z4138 u112 112)⟩,⟨(R u92 Z1439 92),Z2623,Z3841,(R u92 Z1439 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1447,Z2647,Z3860⟩,⟨(R u15 Z519 15),(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),(R Z4000 u112 112)⟩,⟨(R u82 Z902 82),Z2080,(R u63 Z3270 63),Z4075⟩,⟨Z1226,Z2311,Z3639,Z4145⟩⟩,⟨⟨(R u65 Z128 65),Z1503,Z2719,Z3921⟩,⟨(R Z563 u79 79),Z1795,Z2972,(R Z4025 u112 112)⟩,⟨Z960,(R u34 Z2125 34),Z3339,Z4093⟩,⟨Z1273,Z2345,Z3722,Z4163⟩⟩,⟨⟨Z281,Z1534,Z2757,Z3939⟩,⟨Z652,Z1893,Z3071,Z4043⟩,⟨Z1044,Z2200,Z3521,Z4110⟩,⟨(R u92 (R u82 Z1325 82) 92),(R u63 (R u15 Z2398 15) 63),Z3784,(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1656 u95 95) u128 128),(R u127 (R u119 Z2843 119) 127),Z3959⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),Z1958,Z3220,Z4059⟩,⟨(R u82 Z1121 82),Z2242,Z3594,Z4126⟩,⟨(R u92 Z1425 92),(R u98 (R u82 Z2577 82) 98),Z3823,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1471 u31 31) u61 61),(R Z2670 u36 36),Z3868⟩,⟨(R u15 Z529 15),Z1746,Z2948,Z4008⟩,⟨(R u82 Z909 82),Z2093,(R u63 Z3274 63),Z4079⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3651,Z4150⟩⟩,⟨⟨Z194,Z1508,(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨Z618,(R u98 Z1839 98),Z2990,Z4031⟩,⟨Z970,(R u98 Z2148 98),Z3434,Z4097⟩,⟨Z1282,Z2364,Z3737,Z4167⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1540,Z2781,Z3945⟩,⟨Z664,Z1903,(R (R Z3094 u28 28) u59 59),Z4047⟩,⟨Z1063,(R (R Z2219 u111 111) u123 123),Z3540,Z4114⟩,⟨Z1355,(R Z2458 u16 16),Z3792,Z1355⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2850 119) 127),Z3984⟩,⟨Z815,(R (R Z2006 u104 104) u111 111),(R (R Z3224 u125 125) u128 128),Z4063⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2258,Z3613,Z4131⟩,⟨(R u92 Z1429 92),Z2594,Z3830,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1481,Z2690,Z3880⟩,⟨Z546,(R Z1769 u36 36),(R Z2962 u123 123),Z4013⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,Z3321,Z4083⟩,⟨Z1245,Z2331,Z3684,Z4155⟩⟩,⟨⟨(R u65 Z221 65),Z1516,Z2733,Z3930⟩,⟨(R u15 Z630 15),Z1866,Z2997,Z4035⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2160 98),Z3462,Z4102⟩,⟨Z1288,(R Z2376 u112 112),Z3756,Z1288⟩⟩,⟨⟨(R u1 Z417 1),Z1546,Z2794,Z3950⟩,⟨Z690,(R u34 Z1911 34),(R u92 Z3113 92),Z4051⟩,⟨Z1075,Z2223,Z3561,Z4118⟩,⟨(R (R Z1367 u31 31) u59 59),Z2513,Z3801,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z484 u2 2),(R u98 (R u65 Z1695 65) 98),(R (R Z2881 u24 24) u55 55),Z3988⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2020 8) 40),(R Z3228 u125 125),Z4067⟩,⟨(R u119 Z1159 119),Z2276,Z3617,(R Z4135 u112 112)⟩,⟨(R u92 Z1436 92),(R (R Z2619 u55 55) u59 59),Z3837,(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1497 u95 95) u125 125),Z2697,Z3884⟩,⟨Z558,Z1789,Z2966,Z4020⟩,⟨Z926,Z2114,Z3328,Z4088⟩,⟨Z1260,Z2339,Z3706,Z4159⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z2745,Z3935⟩,⟨(R u15 Z634 15),Z1880,Z3013,Z4039⟩,⟨Z1037,(R Z2193 u59 59),Z3467,Z4106⟩,⟨(R u18 Z1306 18),(R u63 Z2385 63),Z3763,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1629 u16 16) u28 28) u31 31),(R u127 (R u119 Z2834 119) 127),Z3955⟩,⟨Z713,(R u98 Z1936 98),(R Z3198 u61 61),Z4055⟩,⟨(R u82 Z1109 82),Z2233,Z3578,Z4122⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3808,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1732 98),Z2912,Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,(R u63 Z3266 63),Z4071⟩,⟨Z1210,(R Z2300 u61 61),Z3632,(R Z4139 u112 112)⟩,⟨(R u92 Z1440 92),(R u119 Z2632 119),Z3847,(R u92 Z1440 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1464,Z2652,Z3861⟩,⟨Z522,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨(R u82 Z903 82),Z2083,(R u63 Z3271 63),Z4076⟩,⟨(R Z1229 u72 72),Z2320,Z3641,Z4146⟩⟩,⟨⟨(R u65 Z129 65),Z1504,(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨Z565,Z1796,Z2977,Z4027⟩,⟨Z963,(R u34 Z2126 34),Z3341,Z4094⟩,⟨Z1274,Z2361,Z3724,Z4164⟩⟩,⟨⟨Z293,Z1535,Z2761,Z3941⟩,⟨Z653,Z1898,Z3085,Z4044⟩,⟨Z1051,Z2205,Z3536,Z4111⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u63 Z2399 63),Z3786,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2846 119) 127),Z3960⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R Z1984 u7 7) u55 55),Z3221,Z4060⟩,⟨Z1126,Z2252,Z3595,Z4127⟩,⟨(R u92 Z1426 92),(R u98 (R u82 Z2583 82) 98),Z3826,(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1473 u31 31) u61 61),(R Z2673 u36 36),Z3873⟩,⟨(R u15 Z530 15),Z1763,(R (R Z2959 u123 123) u125 125),Z4009⟩,⟨(R u82 Z910 82),Z2096,Z3317,Z4080⟩,⟨Z1236,(R (R Z2328 u111 111) u125 125),Z3663,Z4152⟩⟩,⟨⟨(R u1 Z211 1),Z1509,(R u119 Z2727 119),Z3927⟩,⟨(R u15 Z621 15),(R (R Z1850 u68 68) u104 104),Z2991,Z4032⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),Z3445,Z4098⟩,⟨Z1283,Z2365,Z3738,Z1283⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1541,Z2787,Z3946⟩,⟨(R Z666 u79 79),Z1905,(R (R Z3096 u28 28) u59 59),Z4048⟩,⟨Z1064,(R Z2220 u123 123),Z3542,(R Z4115 u112 112)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z2488,Z3793,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z455,(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2852 119) 127),Z3985⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u40 Z2013 40),(R (R Z3225 u125 125) u128 128),Z4064⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2259,Z3614,Z4132⟩,⟨(R u92 Z1430 92),Z2610,Z3832,(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1490,Z2691,Z3881⟩,⟨Z547,Z1777,(R Z2963 u125 125),Z4014⟩,⟨Z917,Z2109,Z3323,Z4084⟩,⟨Z1248,Z2332,Z3686,Z4156⟩⟩,⟨⟨(R u65 Z225 65),Z1526,Z2736,(R Z3931 u112 112)⟩,⟨(R u15 Z631 15),Z1868,Z2998,Z4036⟩,⟨Z1023,Z2170,Z3463,Z4103⟩,⟨(R u18 Z1293 18),(R Z2377 u112 112),Z3758,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1552,Z2795,Z3951⟩,⟨(R (R Z693 u6 6) u16 16),(R u40 (R u34 Z1916 34) 40),(R (R Z3118 u123 123) u128 128),Z4052⟩,⟨Z1076,Z2224,Z3572,Z4119⟩,⟨(R u92 Z1369 92),Z2537,Z3803,(R u92 Z1369 92)⟩⟩,⟨⟨Z486,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u119 Z2886 119),Z3992⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2021 8) 40),(R u63 Z3235 63),Z4068⟩,⟨(R u119 Z1168 119),Z2285,Z3618,(R Z4136 u112 112)⟩,⟨(R u92 Z1437 92),(R (R Z2620 u55 55) u59 59),Z3839,(R u92 Z1437 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1498 u125 125),Z2700,Z3885⟩,⟨(R Z559 u79 79),Z1790,Z2968,Z4021⟩,⟨Z934,Z2115,Z3333,Z4090⟩,⟨Z1262,Z2342,Z3716,Z4160⟩⟩,⟨⟨(R u65 Z238 65),Z1530,(R Z2751 u125 125),Z3936⟩,⟨Z637,Z1886,Z3015,Z4040⟩,⟨Z1038,(R Z2195 u59 59),Z3488,Z4107⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u63 (R u15 Z2392 15) 63),Z3764,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1630 u16 16) u24 24) u31 31),(R u127 (R u119 Z2837 119) 127),Z3956⟩,⟨Z720,(R u98 Z1937 98),(R Z3199 u61 61),(R Z4056 u112 112)⟩,⟨(R u82 Z1113 82),Z2235,Z3579,Z4123⟩,⟨(R u92 Z1421 92),(R u34 (R u18 Z2557 18) 34),Z3809,(R u92 Z1421 92)⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z1735 98),Z2932,Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),Z2067,(R u63 Z3267 63),Z4072⟩,⟨Z1213,(R Z2302 u61 61),Z3633,(R Z4140 u112 112)⟩,⟨(R u92 Z1441 92),(R u119 Z2633 119),Z3848,(R u92 Z1441 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u31 31) u61 61),Z2654,Z3864⟩,⟨(R u15 Z524 15),(R u98 Z1742 98),Z2946,Z4005⟩,⟨(R u82 Z906 82),Z2086,(R u63 Z3272 63),Z4077⟩,⟨(R Z1231 u72 72),(R (R Z2323 u111 111) u125 125),Z3642,Z4148⟩⟩,⟨⟨(R u65 Z130 65),Z1506,(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨(R (R Z588 u16 16) u28 28),(R u98 Z1827 98),Z2978,Z4028⟩,⟨Z964,(R u34 Z2131 34),Z3408,Z4095⟩,⟨Z1277,Z2362,Z3733,Z4165⟩⟩,⟨⟨Z342,Z1536,Z2762,Z3942⟩,⟨Z654,Z1899,(R Z3092 u59 59),Z4045⟩,⟨Z1057,Z2211,Z3538,Z4112⟩,⟨(R u82 Z1332 82),(R u63 (R u15 Z2401 15) 63),Z3787,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2847 119) 127),Z3982⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R u119 Z1996 119),Z3222,Z4061⟩,⟨Z1129,Z2253,Z3596,Z4128⟩,⟨(R u92 Z1427 92),(R u98 (R u82 Z2586 82) 98),Z3828,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1478,Z2678,Z3874⟩,⟨(R u15 Z531 15),Z1765,(R (R Z2960 u123 123) u125 125),Z4010⟩,⟨(R u82 Z912 82),Z2102,Z3318,Z4081⟩,⟨Z1239,Z2329,Z3665,Z4153⟩⟩,⟨⟨(R u1 Z212 1),Z1510,(R u119 Z2729 119),Z3928⟩,⟨(R u15 Z622 15),Z1852,Z2992,Z4033⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2154 98),Z3452,Z4099⟩,⟨Z1285,Z2374,Z3739,Z1285⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1542,Z2788,Z3948⟩,⟨Z671,(R u40 (R u34 Z1906 34) 40),Z3111,Z4049⟩,⟨Z1069,(R (R Z2221 u111 111) u123 123),Z3543,Z4116⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z2499,Z3794,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z472,(R u98 (R u65 Z1692 65) 98),(R u119 Z2855 119),Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2014 40),(R (R Z3226 u125 125) u128 128),Z4065⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R Z2271 u112 112),Z3615,(R Z4133 u112 112)⟩,⟨(R u92 Z1432 92),(R (R Z2615 u55 55) u59 59),Z3833,(R u92 Z1432 92)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1495 u95 95) u125 125),Z2695,Z3882⟩,⟨Z548,Z1780,(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨Z922,Z2111,Z3325,(R Z4085 u112 112)⟩,⟨Z1254,Z2333,Z3697,Z4157⟩⟩,⟨⟨(R u65 Z231 65),Z1527,(R u119 Z2738 119),Z3932⟩,⟨(R u15 Z632 15),Z1872,Z3003,Z4037⟩,⟨Z1027,Z2174,Z3464,Z4104⟩,⟨(R u18 Z1296 18),(R Z2378 u112 112),Z3760,(R u18 Z1296 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1606,Z2799,(R Z3952 u112 112)⟩,⟨Z701,(R u40 (R u34 Z1917 34) 40),Z3177,Z4053⟩,⟨(R u82 Z1103 82),Z2229,Z3574,Z4120⟩,⟨(R u92 Z1370 92),Z2539,Z3805,(R u92 Z1370 92)⟩⟩,⟨⟨Z497,(R u98 Z1730 98),(R u119 Z2889 119),Z3993⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2025 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4069⟩,⟨(R u119 Z1171 119),(R Z2297 u61 61),Z3619,(R Z4137 u112 112)⟩,⟨(R u92 Z1438 92),(R u119 Z2621 119),Z3840,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1499 u95 95) u125 125),Z2706,Z3886⟩,⟨(R Z560 u79 79),Z1792,Z2969,Z4022⟩,⟨Z935,(R u34 Z2119 34),Z3335,Z4091⟩,⟨Z1265,Z2343,Z3719,Z4161⟩⟩,⟨⟨(R u65 Z239 65),Z1532,Z2753,Z3937⟩,⟨Z643,Z1887,Z3016,(R Z4041 u112 112)⟩,⟨Z1039,(R Z2196 u59 59),Z3491,Z4108⟩,⟨(R u82 Z1319 82),(R u63 Z2394 63),Z3773,(R u82 Z1319 82)⟩⟩,⟨⟨Z429,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31),(R u127 (R u119 Z2840 119) 127),Z3957⟩,⟨Z722,(R u98 Z1948 98),(R Z3200 u61 61),Z4057⟩,⟨(R u82 Z1115 82),Z2236,Z3589,(R Z4124 u112 112)⟩,⟨(R u92 Z1423 92),(R u34 (R u18 Z2560 18) 34),Z3810,(R u92 Z1423 92)⟩⟩,⟨⟨(R u15 Z517 15),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨(R u18 (R Z900 u2 2) 18),Z2070,(R u63 Z3268 63),Z4073⟩,⟨Z1217,Z2307,Z3635,Z4142⟩,⟨(R u92 Z1444 92),Z2636,Z3854,(R u92 Z1444 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
