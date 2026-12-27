import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2082559 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136351119769646) (lf 286727) (lf 286727)) (lf 3288670217) (lf 7047094345) (lf 16980517101)) (node (node (lf 1140973575) (lf 1876064) (lf 1140973575) (lf 1140973575)) (lf 35737416622097) (lf 1728595) (lf 9298262528114529304756)) (node (lf 5838921751) (lf 2007221) (lf 66526426767385) (lf 3260741)) (node (lf 180238) (lf 68723839311917) (lf 13060754226330580041762) (lf 10201333784))) (node (node (node (lf 2617434119) (lf 12482797626) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 12175256454401242972170) (lf 62129655578672)) (node (node (lf 95667109314694) (lf 131956831289446) (lf 95667109314694) (lf 95667109314694)) (lf 132503030849681) (lf 133605092909203) (lf 68726792364093)) (node (lf 10805780631) (lf 12953510057) (lf 51133398278171) (lf 3318163)) (node (lf 1466531) (lf 139101174472861) (lf 57181517430822) (lf 119857237147676))) (node (node (node (lf 92919001391241) (lf 15369502784) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 13758980237) (lf 63779392602162)) (node (lf 1204243) (lf 63225878470707) (lf 16443482325) (lf 3227907)) (node (lf 3959644171) (lf 1116992775226982552) (lf 1810525) (lf 3252619)) (node (lf 1482925) (lf 614467) (lf 66528037642281) (lf 12886237248))) (node (node (node (lf 10403045515) (lf 14362124374) (lf 10403045515) (lf 10403045515)) (lf 26391433527334) (lf 6510223437) (lf 68727597867061)) (node (lf 7748434236364146507923) (lf 6863008549520194945170) (lf 14430134471) (lf 3326245)) (node (lf 981886983751221386) (lf 103366643826858) (lf 139103053766813) (lf 15369109520)) (node (lf 96218610196615) (lf 6912811079) (lf 9150634525732254580904) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 14564270279) (lf 16980484269)) (node (node (lf 3154239499) (lf 16643981408) (lf 3154239499) (lf 3154239499)) (lf 35737416572945) (lf 63228026216531) (lf 66528238960728)) (node (lf 100615582834823) (lf 30239992635415) (lf 136903762043081) (lf 3211591)) (node (lf 106113677893777) (lf 106115557187757) (lf 827491) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 12550774955) (lf 119860459298954) (lf 132506789224625)) (node (node (lf 360314359609671692) (lf 133057014022256) (lf 360314359609671692) (lf 360314359609671692)) (lf 106114751733905) (lf 1744981) (lf 68726725247036)) (node (lf 10805780617) (lf 16711606441) (lf 50583642456090) (lf 3342691)) (node (lf 434211) (lf 9298023808194401697964) (lf 127558852821190) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 136352327729216) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 15906611405) (lf 134706483585203)) (node (lf 5570224147) (lf 92487031301390908245950482) (lf 1761367) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 33539064487979) (lf 53332555816989) (lf 85771570872336)) (node (lf 1368103) (lf 827465) (lf 136905372803303) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 97318524477583) (lf 7584096337) (lf 139104933028083)) (node (lf 117108525703317) (lf 8929061901273685835922) (lf 53332287348821) (lf 3162411)) (node (lf 121506840682651) (lf 1548349) (lf 995415378645057692) (lf 136349106503696)) (node (lf 127004935774343) (lf 98531217821732469624815622) (lf 15906463915) (lf 100067235512366)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 1384585) (lf 15638077641) (lf 132507057627309)) (node (node (lf 122887) (lf 16107044965) (lf 122887) (lf 122887)) (lf 106114751783085) (lf 102157552558725185994768402) (lf 136905641238745)) (node (lf 118209782145159) (lf 30239925518358) (lf 136903761928345) (lf 3293515)) (node (lf 105563922071696) (lf 139100906021045) (lf 1876195) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 11745452171) (lf 7315497035) (lf 132506990543024)) (node (node (lf 114910844559503) (lf 138554706460786) (lf 114910844559503) (lf 114910844559503)) (lf 7084346957107568115856) (lf 6241853525) (lf 139104597410012)) (node (lf 1269787) (lf 16711590041) (lf 14832853195) (lf 3178861)) (node (lf 827445) (lf 4362567728) (lf 127008761233574) (lf 138548935098396))) (node (node (node (lf 2885804043) (lf 786499) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 5436432455) (lf 134156727763122)) (node (lf 10403094675) (lf 133602945179827) (lf 48384350765126) (lf 3211543)) (node (lf 120407060603019) (lf 32989308665898) (lf 68725987057741) (lf 100065222246416)) (node (lf 30239724199943) (lf 1745097) (lf 136904835915945) (lf 827427))) (node (node (node (lf 86321394720907) (lf 14630559834) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688270) (lf 62128917192777) (lf 139104664576181)) (node (lf 1677910023) (lf 4094074901) (lf 53332287348761) (lf 3162419)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 1786070) (lf 10939990040)) (node (lf 127005875298439) (lf 117661167575174) (lf 15839346858) (lf 117659421818926)))) (node (node (node (node (lf 4764803079) (lf 133053121708086) (lf 4764803079) (lf 4764803079)) (lf 32438747504683) (lf 8560262142083443769480) (lf 62129722695761)) (node (node (lf 96216999387271) (lf 16643981413) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 118211795902611) (lf 2072701)) (node (lf 13745371906056) (lf 100617260679318) (lf 1117012018962432152) (lf 3293523)) (node (lf 417827) (lf 106115557138589) (lf 1892455) (lf 102265050841116))) (node (node (node (lf 9740205152083657170950) (lf 117660629778496) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288703019) (lf 6241755149) (lf 64329148555315)) (node (lf 7674638247921714299016) (lf 1466419) (lf 14832804051) (lf 1139544861982818492)) (node (lf 6107144219) (lf 16711491737) (lf 14698569931) (lf 3285391)) (node (lf 1482915) (lf 12953559217) (lf 62129454243881) (lf 12215148598))) (node (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 5369315342) (lf 66528306159701)) (node (lf 14161207443) (lf 102816619585683) (lf 14564384979) (lf 3178789)) (node (lf 837755303000948874) (lf 103916399648939) (lf 139103053766869) (lf 117657408552976)) (node (lf 88858040197222780681601030) (lf 1876181) (lf 132506789159081) (lf 16107044899))) (node (node (node (lf 112710479126669) (lf 133055537627226) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 131955422757064) (lf 136905641074869)) (node (lf 3691175955) (lf 12148170901) (lf 66526426865689) (lf 3350935)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 6510313560) (lf 105563317338136)) (node (lf 8486322021408760414342) (lf 5436416071) (lf 68727060930637) (lf 15369355310))))) (node (node (node (node (node (lf 286739) (lf 138550143057966) (lf 286739) (lf 286739)) (lf 7046832169) (lf 7047159881) (lf 16175177933)) (node (node (lf 3154255887) (lf 15435874400) (lf 3154255887) (lf 3154255887)) (lf 62126769446959) (lf 50033618231379) (lf 9298276040562678857908)) (node (lf 84023517546404981246148614) (lf 12685058197) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 1745010702) (lf 68723839311901) (lf 13060808269526108487714) (lf 10201374744))) (node (node (node (lf 4764917767) (lf 117660227125306) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 14698520779) (lf 62129655382064)) (node (node (lf 1187857) (lf 133056342933606) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 133605361344659) (lf 68727262249052)) (node (lf 10805780629) (lf 12953510041) (lf 51133398212635) (lf 3162467)) (node (lf 1859747) (lf 139100905971869) (lf 56631426072614) (lf 10469769244))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 14832771277) (lf 63228495937586)) (node (lf 1812111379) (lf 63225610002451) (lf 14832803989) (lf 3260675)) (node (lf 6107127819) (lf 1116998272919339160) (lf 53332555817045) (lf 3187075)) (node (lf 1876141) (lf 680003) (lf 108807456308923179341512744) (lf 1335363))) (node (node (node (lf 11476787339) (lf 15369683030) (lf 11476787339) (lf 11476787339)) (lf 26391433527310) (lf 7583965261) (lf 112434528969722038816768052)) (node (lf 10182981059645553156114) (lf 8929061901273753084066) (lf 14430134423) (lf 3162407)) (node (lf 1286173) (lf 103366643826842) (lf 139103053717661) (lf 126453501706256)) (node (lf 127005338443943) (lf 6912925767) (lf 9150666052578913616040) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 1450153) (lf 15638012103) (lf 15906480301)) (node (node (lf 122891) (lf 16912449632) (lf 122891) (lf 122891)) (lf 62126769446953) (lf 50033618214931) (lf 8121122920)) (node (lf 118207768879239) (lf 3691397158) (lf 119311441666201) (lf 3342663)) (node (lf 106113677861009) (lf 106115557187741) (lf 860261) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 15369453626) (lf 10134610055) (lf 10134610055)) (lf 11611234443) (lf 1679437) (lf 132506990739664)) (node (node (lf 360314359609671688) (lf 136355548954736) (lf 360314359609671688) (lf 360314359609671688)) (lf 132504104607913) (lf 5973385299) (lf 139104664527069)) (node (lf 14563942553) (lf 16711606425) (lf 50583642390554) (lf 3178857)) (node (lf 434217) (lf 9298010295745849426076) (lf 127558852821158) (lf 131951865233436))) (node (node (node (lf 900812294652559497) (lf 138551351017536) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686285) (lf 14832738445) (lf 133605898215603)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 48934106587207) (lf 3211529)) (node (lf 102814874558611) (lf 33539064487963) (lf 68725718605853) (lf 9663963152)) (node (lf 30239724216359) (lf 827469) (lf 132506789404873) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 6510223377) (lf 136905641320661)) (node (lf 954862087250813074) (lf 1482805) (lf 66526426882133) (lf 3309867)) (node (lf 86322065875085) (lf 35738222026805) (lf 1135028616763703452) (lf 138548129792016)) (node (lf 100617059360903) (lf 127008023060679) (lf 15235375275) (lf 102266258800686)))) (node (node (node (node (lf 89070240874630) (lf 15369420854) (lf 89070240874630) (lf 89070240874630)) (lf 1908905) (lf 14027399305) (lf 139104127393965)) (node (node (lf 3154239495) (lf 16108003440) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 16712114409)) (node (lf 819738705199775878) (lf 12282388647) (lf 1117012018962530504) (lf 3342667)) (node (lf 105563922038928) (lf 103916399599773) (lf 1908965) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 12550758539) (lf 6241787981) (lf 132506722107568)) (node (node (lf 114910844559501) (lf 138555109113976) (lf 114910844559501) (lf 114910844559501)) (lf 8855301943827497320616) (lf 7852466261) (lf 139104597409980)) (node (lf 1946378259) (lf 12953395353) (lf 14832853147) (lf 3195245)) (node (lf 10773348927599370633250) (lf 532540) (lf 1908841) (lf 11677319203))) (node (node (node (lf 5033287691) (lf 15435874371) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 5436432399) (lf 133605831098546)) (node (lf 12013707411) (lf 102816485367955) (lf 48384350765078) (lf 3277079)) (node (lf 120409073885339) (lf 32989308665882) (lf 53332555702301) (lf 102264245534736)) (node (lf 56628540203047) (lf 1876169) (lf 128108608430249) (lf 1876003))) (node (node (node (lf 95117487743115) (lf 15369715802) (lf 95117487743115) (lf 95117487743115)) (lf 96768768655502) (lf 62128917192721) (lf 134706483601589)) (node (lf 3691192343) (lf 7852236853) (lf 66526426882073) (lf 3277107)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 53332555800657) (lf 95667712540696)) (node (lf 6715398561535624495238) (lf 126457260597382) (lf 129757540335786) (lf 119858445107246)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 1663051) (lf 62129722695729)) (node (node (lf 79174434898054) (lf 16644874360) (lf 79174434898054) (lf 79174434898054)) (lf 132503030849705) (lf 133605361361107) (lf 68727329366109)) (node (lf 48380189523988) (lf 12953510069) (lf 1117012018828214424) (lf 3342675)) (node (lf 811043) (lf 139101174472885) (lf 57731273482279) (lf 105563585773596))) (node (node (node (lf 84122371432583) (lf 119859653066816) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 14027432139) (lf 64329148424243)) (node (lf 7674638256168252850316) (lf 32439284441139) (lf 16443416787) (lf 3162371)) (node (lf 50031738724379) (lf 864791196094234776) (lf 14698569883) (lf 3277173)) (node (lf 1417385) (lf 12953460897) (lf 66527500755017) (lf 12482723875))) (node (node (node (lf 10403029131) (lf 16912449603) (lf 10403029131) (lf 10403029131)) (lf 26941189349391) (lf 5369282574) (lf 66528306159669)) (node (lf 12013756563) (lf 133603213631667) (lf 119311441748167) (lf 3195173)) (node (lf 981870491076804746) (lf 103916399648923) (lf 121510733455517) (lf 119856431841296)) (node (lf 88859811084653856798556166) (lf 125358554317000) (lf 136904835670185) (lf 16107462768))) (node (node (node (lf 918828891648401546) (lf 136354072559706) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189365777) (lf 114912656949392) (lf 139104664330421)) (node (lf 5838659603) (lf 16443154611) (lf 66526963769417) (lf 3178821)) (node (lf 1812127759) (lf 68723570860061) (lf 6510313552) (lf 10201096216)) (node (lf 1384489) (lf 5973286983) (lf 68727060930605) (lf 126455514972206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102266795671606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 5973286921) (lf 16175177901)) (node (node (lf 139279) (lf 16107044960) (lf 139279) (lf 139279)) (lf 62125695688721) (lf 63227757764691) (lf 2039929)) (node (lf 100615582834835) (lf 16443220149) (lf 136903762043093) (lf 3342661)) (node (lf 88521223381137) (lf 95509714816837451367415836) (lf 16309346531) (lf 15369175064))) (node (node (node (lf 9597689991) (lf 119859250413626) (lf 9597689991) (lf 9597689991)) (lf 11745468587) (lf 13758980235) (lf 62129386946608)) (node (node (lf 44533509398543) (lf 136354877866086) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607917) (lf 981902380739747986) (lf 68727262249020)) (node (lf 10268876937) (lf 16711688375) (lf 50033349713947) (lf 3260771)) (node (lf 335907) (lf 139100905906333) (lf 128108608643239) (lf 10469810204))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 11611234445) (lf 15906513101) (lf 134706483716307)) (node (lf 1812127763) (lf 63225878437907) (lf 16443416725) (lf 3293443)) (node (lf 6107389979) (lf 1116998272785121432) (lf 53332555817037) (lf 3219847)) (node (lf 1876149) (lf 811075) (lf 108807751456828358694338600) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 126458199326806) (lf 13624270987) (lf 13624270987)) (lf 26391433494542) (lf 6510223433) (lf 112434676543674628493180980)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 972895731106496662) (lf 3309863)) (node (lf 51131384569883) (lf 103366643761306) (lf 139103053652125) (lf 131951059927056)) (node (lf 100616656707719) (lf 5839052807) (lf 15906660555) (lf 16912449571)))) (node (node (node (node (lf 1204363) (lf 119858981978166) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 13490512009) (lf 139104396091597)) (node (node (lf 3154239499) (lf 15435874405) (lf 3154239499) (lf 3154239499)) (lf 62126769446929) (lf 63227757748243) (lf 8121122904)) (node (lf 118209782161559) (lf 3691397142) (lf 136903762043033) (lf 3162443)) (node (lf 88521156264080) (lf 139101174472891) (lf 893029) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 5436448843) (lf 132506990739632)) (node (node (lf 79724190736521) (lf 138554572243056) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 6241820755) (lf 139104664527037)) (node (lf 14563877001) (lf 12953493657) (lf 50033282596890) (lf 3211625)) (node (lf 827433) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 15906480269) (lf 134156727894226)) (node (lf 5570256915) (lf 102816619602099) (lf 48934106587159) (lf 3326217)) (node (lf 120407060603027) (lf 33539064422427) (lf 68725987057749) (lf 10939924496)) (node (lf 56628003282983) (lf 11953940565911115726914) (lf 132506789404841) (lf 786467))) (node (node (node (lf 7453250302387237781643) (lf 138552827412566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 7583965201) (lf 136905641320629)) (node (lf 1237015) (lf 4094074931) (lf 53332287348809) (lf 3178801)) (node (lf 121508719763613) (lf 35738222026797) (lf 1135028616763637916) (lf 85772107743256)) (node (lf 127005875364007) (lf 118210990497927) (lf 15839543498) (lf 105564793733166)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 15638143177) (lf 9298240007367613317292)) (node (node (lf 385039) (lf 16241279077) (lf 385039) (lf 385039)) (lf 132503030849709) (lf 102158438020455122562727954) (lf 16712114393)) (node (lf 963853893275631750) (lf 12282388631) (lf 977398781112287384) (lf 3162451)) (node (lf 319523) (lf 139100906021037) (lf 1941733) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 6862972516324592599178) (lf 7315529805) (lf 1085497268139327664)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 7852499029) (lf 139104597278908)) (node (lf 1946378251) (lf 16711688361) (lf 121510733439179) (lf 3244397)) (node (lf 1384611) (lf 4362567728) (lf 66528037642343) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 5436399631) (lf 2007157)) (node (lf 10403111059) (lf 133603213615283) (lf 48384350666774) (lf 3244315)) (node (lf 120409073868947) (lf 32989308600346) (lf 68725987057693) (lf 105562780467216)) (node (lf 56628003266567) (lf 1745101) (lf 136905372803273) (lf 15435874339))) (node (node (node (lf 112711552835723) (lf 126458467762266) (lf 112711552835723) (lf 112711552835723)) (lf 96218677297294) (lf 132505178579089) (lf 139104933028053)) (node (lf 5838675991) (lf 1482931) (lf 66526963769429) (lf 3309875)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 53332488683600) (lf 100065759117336)) (node (lf 8486322024707362447522) (lf 126458200121478) (lf 15168258218) (lf 11677728814)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 10994466657705893576714) (lf 6107537483) (lf 62129454063665)) (node (node (lf 95667176464522) (lf 16912449637) (lf 95667176464522) (lf 95667176464522)) (lf 106114751783057) (lf 120410819158163) (lf 68727329366077)) (node (lf 48380189523976) (lf 12282405017) (lf 1794139) (lf 3211609)) (node (lf 1368227) (lf 106115557073053) (lf 57181517660230) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 12885688384) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 14832738507) (lf 63779392733266)) (node (lf 7674638256168252850312) (lf 63225610018867) (lf 14832836821) (lf 3187075)) (node (lf 3959644179) (lf 1116998272919437480) (lf 14698504347) (lf 3309941)) (node (lf 1482921) (lf 106115489988768) (lf 66527500754985) (lf 12483584058))) (node (node (node (lf 11476770955) (lf 119861129461846) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 4966629390) (lf 68727329415253)) (node (lf 14161240211) (lf 133602945163411) (lf 14564384967) (lf 3260709)) (node (lf 981886983818403986) (lf 102816351084699) (lf 139103053766861) (lf 9664462864)) (node (lf 88859811120682653817520134) (lf 1630279) (lf 9150666052579048063144) (lf 16241279011))) (node (node (node (lf 918828892453707914) (lf 138553095848026) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688749) (lf 131955422757008) (lf 9298276040563618513076)) (node (lf 3691175943) (lf 1548469) (lf 53332287234073) (lf 3195205)) (node (lf 213014) (lf 35738221977629) (lf 6510280784) (lf 117657945423896)) (node (lf 3288670247) (lf 7047028807) (lf 13429734148748914294828) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 105565330604086) (lf 1138823) (lf 1138823)) (lf 1384615) (lf 14027399367) (lf 16980484301)) (node (node (lf 3154255887) (lf 16241279072) (lf 3154255887) (lf 3154255887)) (lf 62126769446957) (lf 63228026200147) (lf 66528306077785)) (node (lf 118207768879251) (lf 1499191) (lf 119311441764505) (lf 3162439)) (node (lf 106113677893785) (lf 106115557187765) (lf 1089997568963535010) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 12483035194) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 14698504331) (lf 132507057856689)) (node (node (lf 360297316978098184) (lf 138553901154406) (lf 360297316978098184) (lf 360297316978098184)) (lf 132503030833297) (lf 1089988771796639890) (lf 68727262117948)) (node (lf 119307280490633) (lf 12282306713) (lf 50583642456138) (lf 3309923)) (node (lf 368675) (lf 7084401006900703232156) (lf 128108608413863) (lf 15369207836))) (node (node (node (lf 756688309946753158) (lf 133053792796736) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906218155) (lf 14027432077) (lf 134706483716275)) (node (lf 3422740499) (lf 92484965266054652776169490) (lf 9003002018649834406036) (lf 3326211)) (node (lf 50031738707979) (lf 1531963) (lf 68725987057755) (lf 83572547584016)) (node (lf 1026919682631073954) (lf 630857) (lf 108807751488355205353373736) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 25841342136334) (lf 7583965257) (lf 112434676557187076642734132)) (node (lf 99516339658901) (lf 8929061900174174208146) (lf 1777753) (lf 3326247)) (node (lf 103914654638235) (lf 102816283967642) (lf 1135028616763703500) (lf 133050571571216)) (node (lf 127005875314855) (lf 6912794631) (lf 15906660523) (lf 16912769148)))) (node (node (node (node (lf 1335435) (lf 12214599734) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 14564335817) (lf 139104396091565)) (node (node (lf 3154239495) (lf 15436914790) (lf 3154239495) (lf 3154239495)) (lf 91882494582086001678942224) (lf 63228026183699) (lf 8121024600)) (node (lf 118209782145171) (lf 3691298838) (lf 136903762026649) (lf 3244363)) (node (lf 105563922071704) (lf 103916399665309) (lf 958565) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 12550791339) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 114908697059469) (lf 136355683172466) (lf 114908697059469) (lf 114908697059469)) (lf 132504104607889) (lf 7852433491) (lf 139104127525053)) (node (lf 7969714099905612644488) (lf 16711688373) (lf 14832853203) (lf 3309929)) (node (lf 827437) (lf 1581121) (lf 127558852591782) (lf 136349911810076))) (node (node (node (lf 1812062219) (lf 14630469699) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 8707854109071898132620) (lf 134156727894194)) (node (lf 5570453523) (lf 100617462112403) (lf 48934106488855) (lf 3178773)) (node (lf 102814874558603) (lf 32439015923739) (lf 53332555767837) (lf 95667175669776)) (node (lf 56628540153895) (lf 1679561) (lf 136904835915977) (lf 1335392))) (node (node (node (lf 1155085) (lf 14630518874) (lf 1155085) (lf 1155085)) (lf 96768768688294) (lf 62128917192781) (lf 139104664576213)) (node (lf 1677910035) (lf 7852171315) (lf 66526963769431) (lf 3211569)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 1794263) (lf 10200834072)) (node (lf 127005338427527) (lf 127008023044231) (lf 15839543466) (lf 11677491246)))) (node (node (node (node (lf 1006706695) (lf 131953610063926) (lf 1006706695) (lf 1006706695)) (lf 1400875) (lf 15638012041) (lf 1974385)) (node (node (lf 96216999387275) (lf 16242221170) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783081) (lf 133605092925651) (lf 136905574121688)) (node (lf 1253401) (lf 12282290327) (lf 1117012018962530456) (lf 3277139)) (node (lf 352291) (lf 139100906021021) (lf 2007269) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 7315628109) (lf 1990771)) (node (lf 7674566190327676371080) (lf 8855301943827363070096) (lf 14564368595) (lf 139104060407996)) (node (lf 3959660571) (lf 16711688345) (lf 121510733439131) (lf 3309933)) (node (lf 1417379) (lf 532528) (lf 62129454243913) (lf 12214255651))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 5369315398) (lf 68727597867123)) (node (lf 12013723795) (lf 133602810945683) (lf 47834259308566) (lf 3326235)) (node (lf 120409073868939) (lf 32438948806682) (lf 105181121517887267174711324) (lf 9664225296)) (node (lf 56628540137479) (lf 1876173) (lf 136905372803241) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 131956025983066) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 132505178546321) (lf 139104933028021)) (node (lf 47832447000599) (lf 12685058227) (lf 53332287332377) (lf 3277117)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 53332488683600) (lf 102264782405656)) (node (lf 8486285992611741450374) (lf 1646665) (lf 1941613) (lf 11677769774)))) (node (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 10994520700901422022666) (lf 6107521035) (lf 62129655578704)) (node (node (lf 95667176464518) (lf 16913309820) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607919) (lf 133605361377491) (lf 68727329235005)) (node (lf 10268893333) (lf 16711606453) (lf 51133398278219) (lf 3244381)) (node (lf 1400995) (lf 139101174472877) (lf 57181517660198) (lf 117658213859356))) (node (node (node (lf 110512261111943) (lf 12885729344) (lf 110512261111943) (lf 110512261111943)) (lf 7315365933) (lf 15906480331) (lf 63779392733234)) (node (lf 7674638256168252833928) (lf 32439284424723) (lf 16443449557) (lf 3195139)) (node (lf 6107127827) (lf 1116998272919437464) (lf 990912328639266970) (lf 3342709)) (node (lf 1876137) (lf 581699) (lf 66528037642313) (lf 12885426211))) (node (node (node (lf 13624254603) (lf 14362083414) (lf 13624254603) (lf 13624254603)) (lf 25841409253391) (lf 1712209) (lf 68727597867093)) (node (lf 14161436819) (lf 133603213598867) (lf 14564384919) (lf 3309861)) (node (lf 981886983818403978) (lf 846779546229620890) (lf 121510733389981) (lf 9664503824)) (node (lf 100617059377319) (lf 5839069255) (lf 8855486620552901755048) (lf 16241680498))) (node (node (node (lf 1171471) (lf 827488) (lf 1171471) (lf 1171471)) (lf 35737416622121) (lf 131955422724240) (lf 9150688575524852891828)) (node (lf 5838659591) (lf 1482901) (lf 66526963769369) (lf 3227973)) (node (lf 213006) (lf 68723839311925) (lf 1859683) (lf 119856968712216)) (node (lf 7046766631) (lf 5973352521) (lf 13429788191944442740780) (lf 133052584837166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d63ae82850fe9 0x22de142828d0fd9 0x22dc3a782830ea9 0x22e62348456916f) (w 0x22ee1df83c50b39 0x222245ec40f07b5 0x1e1a45fc8830b6a 0x230e2da88c189fe)) (q (w 0x22ac44284ff0f11 0x231e0a2817c918b 0x230645288c11105 0x16a2464c13106c5) (w 0x142c1ed48cb8b0a 0x23362da86888a17 0x178a467c22f06c1 0x1d0439a48d18412))) (q (q (w 0x17fe1e685ff0dfe 0x982469c22f04e9 0x85c1b248d583a6 0x236632285ec91af) (w 0x1eaa46dc283076d 0x134246ec8770a92 0x72418c48df87ba 0x5140bf48e18b46)) (q (w 0x68416f801291c7 0x1b643a186f091cb 0xec2378c1b30592 0xc0434148e786e2) (w 0x23ae20383f291d3 0x23b613880650be1 0x23be11282950c0a 0x602478c3691191)))) (q (q (q (w 0xbd417048f381e6 0x90c12386b291eb 0x23e6300862a91ef 0x194247dc1ed0b55) (w 0x18042f648fd8cd2 0x212c1c5883491ff 0x240e19681c69203 0x24041d08397103d)) (q (w 0x24162ea86969203 0xc42483c7c70025 0x5440094909869e 0xe5c445490b829a) (w 0x1f2c009490d904e 0x243e3f380128f97 0x4a3e0c7c10025 0x1ef400949118f9e))) (q (q (w 0xf3436487048f7b 0x9341de49138dc2 0x240a48ac39f0d6e 0x141c28549038666) (w 0x245e0f6826e8a17 0x5760af800d02b9 0x1ac20afc2b906a5 0x4a48cc5950b2e)) (q (w 0xa441de491b8f72 0x247e0f68318923b 0x206a490c55d07b5 0x248e407880b09de) (w 0x1fc41c38297038d 0x92441188630f8e 0x227c3f38902924b 0x71a493c389071a))))) (q (q (q (q (w 0xe2448149298522 0x1ee640288130f72 0x1f1e43187c7038d 0xd82495c6fb0799) (w 0x1aca496c19f0342 0x240c497c5950b2e 0x1f9c0e34903925a 0xccc48187e7913e)) (q (w 0xe7c1de492d865a 0x6cc36486e09263 0x1b8603082748d93 0x193a494c2971251) (w 0x24d62c889338b2e 0xd8249bc38d06c5 0x24ee1b1893980ce 0x17c249ec22f04dd))) (q (q (w 0x19a4327493f845e 0x250e2c285ee9283 0x22b24a2c5850ca5 0x1a5a4a3c8a70b92) (w 0x172443249498cd2 0x1834318494b90ce 0x71c4948930929b 0x1f3c440888b0fea)) (q (w 0x24a615283bc8f9f 0x9d2498c1ed0b5d 0xdbc3d8494f83da 0x16d4422495186e2) (w 0xe0c40149539092 0x16d42d049558f2a 0x8b4370836492af 0x25663da80128dc3)))) (q (q (q (w 0x256e3d1813910dd 0x25762c885970c99 0x18ca4afc22d04e1 0x6740fb48eb91d6) (w 0x18b420885e083ef 0x4dc3d449618c62 0x105431947a9905a 0x1a42f84963881e)) (q (w 0x1fc4277880092cb 0x222c2a5886e92cf 0x9442f849698f46 0x111430a496b8486) (w 0x6f419f496d8b2a 0x7041a0433f8686 0xa041db43438376 0x25c6109896092df))) (q (q (w 0x25ce0dd81c10679 0xeaa4bac20703e9 0x18c4454497785fa 0xbd417e836292f3) (w 0x25f63a186ba92f7 0x25fe0d980050db2 0x1a324c0c5b30d15 0x13fc34649838cb2)) (q (w 0x261e1b486a4930b 0x1aee35e86bb0009 0x7d235ec6570c81 0xda446b41f5833a) (w 0x26260e9826691af 0x161e0d185910b0d 0x19c4c5c0690be9 0x263e2cd830a931b)))))) (q (q (q (q (q (w 0x11ea4c8c5f70d49 0x264e31686310822 0x265603180650be9 0x1ac24cbc6010bdd) (w 0xdbc1d949998caa 0x267626085689337 0x1ad24cfc22f04e1 0x1ac24d0c65506d2)) (q (w 0xb0432149a38c02 0x24862ac8920934b 0x1ad24d3c4bf0cfd 0x26ae2a089a98caa) (w 0x26b635b83050d61 0x26be121824904e1 0xd4a4d8c39b0d69 0x172c31549b38582))) (q (q (w 0x26de0e485ac936b 0x1ada4dcc1d30615 0x1d0c38a49bb8982 0x16724dec6fb0e2b) (w 0x1d0c38649bf8b66 0x270e1c686b49383 0x21124e2c2770c45 0xa043b249c78c66)) (q (w 0x95c14189c98ffa 0x272645b89c89397 0xf6a4e6c37b0f35 0x1a5c42449cf897a) (w 0x17824e8c6550cae 0x274e3158631041e 0xd124eac249074d 0x12e41ed49d78376)))) (q (q (q (w 0x1a5c180868093b3 0x1a5c10985de8d03 0x7de10381f68bbf 0x1dc400949db8632) (w 0x277617e83bc8ee3 0xf34002897d0df5 0xaec15f897e92fb 0x6d60da801293bf)) (q (w 0x27861de820b0681 0xc624f1c57f0c9d 0xb6c1b349e585b6 0x244e48981b293cf) (w 0x1ada4f4c2770c69 0x12fc35849eb86d2 0x6fc02283da93db 0x15ac1ea856c808b))) (q (q (w 0x15b6239857c8ad7 0xbf41148207038d 0xb6c1b183670632 0x27c6260864c93df) (w 0x176e2ed85090d2d 0x200a4f9c2130d2d 0x44400949f58d6a 0x3d40be49f7821e)) (q (w 0x27ee16d865293f3 0x149a4fec6570d19 0x107c4be49ff8a8e 0x101c2d74a01883a) (w 0x16143264a038822 0x281e09b89f8940b 0x71a504c2510d61 0x27cc35882fd04a2))))) (q (q (q (q (w 0x28361c183b29417 0x283e17d86490cfd 0x18b2508c6550d11 0x10340244a138556) (w 0x1724319440d8052 0x285e0a2852a942b 0x2866245848312f9 0x168c2ce85b903b1)) (q (w 0x16e62d9863283b3 0x286e1db868f04ee 0x287617d830506c1 0x5f250fc08502fd) (w 0x13fc3474a21826e 0x940244a238b6a 0x14aa512c0bf0176 0x2540bf4a278a8e))) (q (q (w 0x28ae30385ec9453 0x187a516c2db0c9d 0x1852238c5b708e2 0x8141b286330d5a) (w 0xbec0f982e10376 0x16ac32686530626 0xf442058407094a 0x16de2c285ef07e2)) (q (w 0x19ac0e386050bc5 0xc4c3274a2f8ce6 0x28c610483db145e 0x1fd4519c4690c3d) (w 0x7cc51885cb0ffa 0x16a42d885b30412 0x17dc2c287f90f6a 0x28d62a386a29463)))) (q (q (q (w 0x28de32a866f1006 0xfac32687f507b6 0x1fcc51885b709c2 0x109c21280690bee) (w 0x1fe43da85f50bde 0xb822dbc00d0b0a 0x193432982330ce6 0x343da85850b6e)) (q (w 0x139428387729463 0xc3251cc0ed01e6 0xbd43284a3b8572 0x194251fc301147b) (w 0x139425f8a419476 0x13cc26a4a4381e6 0x3cc52187f107c6 0x28c43fd800d0226))) (q (q (w 0x5f2521c7e90ee6 0x2902522c7950272 0x291403881710982 0x29063f4811f0242) (w 0x1d3c522c0850301 0x141c2728a391482 0xfcc3f98a430fd2 0x18044014a419462)) (q (w 0x290652085709487 0xbd4523c605038d 0x1dca524c9f30bbe 0xf8c26a850f01ee) (w 0x139c28287f11497 0x1ed433586511492 0x29363fd87e90ff2 0x259c527c10109a9))))))) (q (q (q (q (q (q (w 0x1fc43fa8a5187c6 0x29344008a410ade 0x29063f48a310ff6 0x19ac2828a490ca1) (w 0x294e51c817c949b 0x5f252ac0f709a9 0x29660988a578202 0x4c43f48a530fe2)) (q (w 0x28c651883f31482 0x29063358a051499 0x1fc3ca807100d9 0x287c0bf85490e9e) (w 0x19340a285e70af2 0x13944f784bf0fd6 0x15bc3f987f90f6a 0x8cc4f349ef8fea))) (q (q (w 0x139427389ee949b 0x1fac0a2817d01da 0xfcc2b787f3149a 0x17342d549ef9462) (w 0x185452dc1e714a7 0x8ac339866f038e 0x1ed42c285b70c9a 0x15f252ec3d50ff2)) (q (w 0x1c141e68a5f88ca 0x1b1c2bc86f90a8a 0x1dcc07880ef000a 0x3b427284e70a0e) (w 0x12a43fb87b30fde 0x5f43fa856f0fe6 0x1341f989ef0262 0x1ff2283ca3114ba)))) (q (q (q (w 0x18044f7c57d08d2 0x29862bc85471006 0x292425e853f0ae1 0x1fe43da866b0ca2) (w 0x298e5188a5d0a0e 0x15e2532c51d0ae1 0x1fcc29f8a678a82 0x1fd44b38a6514d3)) (q (w 0x1dca531c50714c6 0x29242878a6b93f2 0x1fe43da866b0ca2 0x1342536ca5d0262) (w 0x1b1c37c871b092a 0x1fbc07f80fb000a 0x15c428e817d0f66 0x1fc41f18131009a))) (q (q (w 0x12a431b87f512ce 0x298c5368a5d0ff6 0x141e51885070fe2 0x1ed4170898706c9) (w 0x139407688c6930f 0x5dc3ca4a318fd6 0x29345188a6494bb 0x12fc3378803130e)) (q (w 0x194c1f986550ce6 0x17943f985b70c9a 0x141c213806b00d2 0x1352283c5f7001a) (w 0x139c52545b787c6 0x1fc42c28a490ff6 0x19ac520864d0ca2 0xd9a4c3c7b50ff2))))) (q (q (q (q (w 0x4c447286530bce 0x28e4463817d0fd6 0x141c2b783f30fe6 0x28e65308a689463) (w 0x15e2525c7f512ce 0x29a63ca8a638aaa 0x259c53287f31216 0x19bc40187f50f6a)) (q (w 0x28c452580db0ca2 0x261c3da85070026 0x239412382349217 0x13924c3c6530bea) (w 0x29b64fb8a4b87e6 0x1fcc29f814d14d1 0x29b43fa8967146a 0x19ac33784c11006))) (q (q (w 0xb743288655097e 0x261c2c2890b0fd2 0x1ed428380130bee 0x28c452887f09217) (w 0x4c16e87e90ff6 0x194c33587f50f6a 0x141c48585e50c9a 0x16c41048a2e930f)) (q (w 0x261c2b783f10b52 0x242c2f2864d0852 0xf543fc87b50a0e 0x242e1cb87948a0f) (w 0x261e2a385491006 0x27e24fac54713ea 0x29943f9853f0262 0x143c25e87730fe2)))) (q (q (q (w 0x19ac52086511492 0x15e2518c7f90f6a 0x15044fa4a418a8e 0x292653087f293eb) (w 0x21423c80b90e9d 0x5fc302824d04a6 0x1fac1688145038e 0xbc19389e50632)) (q (w 0x13943b98029006a 0x27dc52484e709fe 0x1c1ea87f90f6a 0x1fd42b787f30a0e) (w 0x2f40c2807c93ef 0x18140e382ad0172 0x11a423587fd0e9e 0x27d416a857b08be))) (q (q (w 0x194447a87f90f6a 0x1394014802f146e 0x139c27f87730216 0x1fcc3fa89f714c2) (w 0xf542fb87b50ade 0xa62838009000e 0xeb203ec7050799 0x25ac0a981c70642)) (q (w 0xd841b386730cde 0x27ec16d85e70ca2 0x27de32a868c8e0b 0x71c4b5825302f1) (w 0x1d3c19380e9030a 0x14cc4fc8a1f0ee6 0x1ed451c813102b2 0xb4400480070ff2)))))) (q (q (q (q (q (w 0x15c438289f70ca2 0x1fc43fc87b50fd2 0x1c16098817c82b3 0x20044b38a4f02b1) (w 0xa43fa87f107c6 0x1fec2838a311002 0x5661ea84288053 0x193433589f71001)) (q (w 0x5642b787f512ce 0xa42f2864d0cd6 0x294a014c507000e 0x5660e3861503d2) (w 0x28bc2d480350b55 0x19cc33781590376 0xa41ea85850c9a 0xa63fc87b50a0e))) (q (q (w 0x16720acc57f0be9 0x291c2ef45078b6a 0x1fc0c04a2f93e6 0x28de22f857a9463) (w 0x177a51cc5b51465 0x8cc4724a4789ce 0xb8400682349493 0x294e4b387f494a3)) (q (w 0x29a62738a410fe9 0x8d2536ca391001 0x291c2ba4a6f86ba 0x19543514a478ff2) (w 0x29ce234862294e3 0x29d64018a710c99 0x291c40085b50c3d 0x1ff453a864708d2)))) (q (q (q (w 0x17dc40185470ff6 0xa41ed86070c06 0x11a42bd4a758ff2 0x29d4538865094ef) (w 0x181c40185f70a8e 0x29d63fc802907b6 0x71a53cc14506ad 0x1fd253dc66d0652)) (q (w 0x19c5374a7594ea 0x1fa2537c6530bea 0x145452c8a7d8656 0x1fc43fc86470bbe) (w 0x29ec52c87e894ff 0x28e44008a7f0ca2 0x15bc3f887f514de 0x1ed453a87f30a7e))) (q (q (w 0x182c224843f0bee 0xf6c30187fb0ffa 0x2942537c7f90052 0x16ac01a81e71492) (w 0x71c34185d10b52 0x193432985f505f6 0x181c3058a6f0b0a 0x1ed401483db087e)) (q (w 0x29c452340298ff2 0x151c3fe85f708d2 0x177a523c6071006 0x291c1ed84b70976) (w 0x28ca523c0290ff2 0x20042da8a518bee 0x1fec3fe87f5148e 0x1dcc2788a60948f))))) (q (q (q (q (w 0x1fe43da8a2f0662 0xf8c2684a2f8fe2 0x1fc4517896714c3 0xf6c24b84b70976) (w 0x12043fc8a470c06 0x28be3fa87fb0052 0x1dcc3368339038d 0x134427384f10bbe)) (q (w 0x12043fc87b507c6 0x180c30587fb0052 0x1fc43fc849b07b6 0xa451787f3093e) (w 0x180c3fe8a6d0fea 0x28bc3f9849b07b6 0xa42fb87f90fea 0x81c2d54a2f8ff6))) (q (q (w 0x71a536c5d1148f 0x12ec33683db0c16 0x29c611a85f494df 0x193a53ac1e70b55) (w 0x1ad253fc66d05a2 0xf6c25b84b91416 0xf32505c6070cd2 0x29b453746ff8dfe)) (q (w 0x1fe40148a2f0b0a 0x106c2934a818f6a 0x71c12385f51507 0x2a04536864f05ea) (w 0x28bc2c284810a8e 0x1fe40148a0b1006 0x2972540c7f50f6a 0x155432782f905ee)))) (q (q (q (w 0x17442bc8a6f038e 0x120426883dd0b52 0x282c4018a2f0b0a 0x282e3da87f90052) (w 0x29b43b98331038d 0x182c2268a0b09e2 0x14bc3f883db0fea 0x1fcc29d849f0936)) (q (w 0xa43fc87b51502 0x15d2505ca2f0b0a 0xd41f84a5d88d2 0x2a062d48a6f8b56) (w 0x23462d488d10b61 0x13843f8896709a1 0x23441ee80290902 0x1fe451785851416))) (q (q (w 0x172434b4a0b8fea 0x29c62148a70950b 0x1c1f881f30b61 0x71c16882d514e2) (w 0x193c2c28a810b9a 0xf6c24d84970976 0x1ed450586050c06 0x28bc2c280290ff2)) (q (w 0x19a453386b08053 0x28be33486b09417 0x1fb2538c4e70ae9 0xf742724a87864a) (w 0x2a2e2a3857a9513 0x1504546c4e70af1 0x19a451785df151f 0x1fcc2348a8b1006)))))))) (q (q (q (q (q (q (q (w 0x1fe4014856f0fea 0x742d14a918ffa 0x1c9c372858303b2 0x13a41e687030e42) (w 0x1fbc2ba845b09da 0x11a41f187f70f66 0x19b41688650803b 0x139c52e87f483b3)) (q (w 0x19a451785df0a82 0x15fc2ce4a939006 0x2a5e5488a64952b 0x116c38680530841) (w 0xf3437d87431172 0x11a452784ed09d2 0xf8c3fe87f70fde 0x29ec32846fb8ff6))) (q (q (w 0x2a1a386c2db0452 0x14fc098835506e2 0x1c343f5801d0a82 0x17c410b86fb0fd2) (w 0x2a5c3f984230fea 0xf6c21586370f6a 0x1ff454887f10ff2 0xa454987fb0052)) (q (w 0xf3200ec7fd0ff2 0x15fc32646fb8e06 0x16d4466859d0caa 0x194c17d86828e07) (w 0x1c0c3fd470d8c9a 0x15044cc47038ffa 0x1c0a4ccc575119a 0x1fec4b3870387c6)))) (q (q (q (w 0x2a2a53dc7f11002 0x8f42ff4a8788d2 0x189427d84f50bff 0x1fdc3f789990c3e) (w 0x1ff423488030b6a 0x1fcc54387fb0856 0x1ff4400856f0fea 0xf6c00e87f514f6)) (q (w 0x171a00ec0290ff2 0x7fe2ce85a303fe 0x25ac31585d7038d 0x1acc21e844305ee) (w 0x171e3348a2f0ca2 0x2666235808508b1 0xa9c2f8874f0836 0x18c42eb81c70482))) (q (q (w 0x29ee3fc87b50c56 0x117c53d866d1479 0x742e388031516 0x1ed43fc802907b6) (w 0x242c3f545c78fea 0x1adc0bf81450272 0x1d3c0428a8b1006 0x117c22184750fea)) (q (w 0xf6c01485c713a6 0x18aa2e3c01d0ff2 0x21422d490b937e 0x242c22f84750e9e) (w 0x15fc2b787f107c6 0xf32485c4230bda 0x242c3f949bd937a 0x1fe41ed801d0b8e))))) (q (q (q (q (w 0x1fb200ec7fb0052 0x117c54545c7876a 0x177c0148a7b1217 0x141417a87f50ff2) (w 0x28f600e866b0ca2 0x25ac3f5841b142d 0x28bc3598541072a 0x194417a81c70052)) (q (w 0x74335850513e6 0x200a53dc7f90f6a 0x28f65328a7b147a 0x1dcc532c0f509a9) (w 0xc3253dc4e70a1e 0x26fc34b4a918202 0x15bc3f883e314f6 0x19342bf8a3d0fe6))) (q (q (w 0x28f600e87fb0cd6 0x29ee3fd88cd0ff9 0x274c549c45f0af9 0x15662ac86b0952f) (w 0x17bc2f6806b0851 0x28e434d88cc9533 0x1c0c3fd48cd8af2 0x2a6e35888028e07)) (q (w 0x15d454ec5410a8e 0x1fec4df862c953f 0xb4408087e8937f 0xab415381c709aa) (w 0x1c0c4e9847b137e 0x1ed41f187f512ce 0x20043fd83d50ff2 0x19342bf86510fe2)))) (q (q (q (w 0x1c0e014801d147a 0x1fe44668a970ff9 0x200c3fa89670ff6 0x7440087030cde) (w 0x1ff2381ca3d0052 0x3b427249bf950e 0x15042bd4a9787ba 0x2a8e40186b11543)) (q (w 0x2a963fe8469137e 0x274c22f8a8b1545 0x274a551c7f9154a 0x19bc40189bf1216) (w 0x15bc3fa87f31546 0x1fe400e8a3d0e06 0xe2c1b1401d8052 0x242e1f188b88e07))) (q (q (w 0x28f61ac82430469 0x2a044b385b30d11 0x10a42b78aa39002 0x1fd41ea866b00d6) (w 0x17b44a1864d0caa 0x2a9600e80290b0a 0x4c53682dd03e5 0x1a4c2d485ab006a)) (q (w 0x28f432686b70e1a 0x1ed44a1865300d6 0x1fe455283db087a 0x7401485850bda) (w 0x1ed62e4862a803b 0x1faa552c3dd08b5 0x1a42144aa786aa 0xb9e0d082e69553)))))) (q (q (q (q (q (w 0x19fa0f9c19d03e5 0x684172467f8b2e 0x8d60cf823485cb 0xba20fcc19d03f1) (w 0x165c33e42e98342 0xb8e0d082e28cfb 0x23a2170c1a105c1 0x165c34148e98b2e)) (q (w 0x17762c985dc8d07 0x18522f1c5930bc5 0x164c2f046158b2a 0x23d60d088f48bc3) (w 0x25d24e4c3af1391 0x165c4d34975833a 0x283e2cb8a0e934f 0x87251ec1a11479))) (q (q (w 0x162c2e1421d832e 0x19962c786648b87 0x10821f4c3bf07d1 0x65c10f44218782) (w 0x17162c585c4843f 0x198a333c58f0ccd 0x66416546638b1e 0xb260cc82c88597)) (q (w 0x17f2163c199058d 0xf0c24a45fd8b1a 0x12461e18490892b 0x772249c3c30925) (w 0x6540ed41dd832a 0x16060cd858083b7 0x1ee22c1c19b0b05 0x249c49647b98646)))) (q (q (q (w 0x1bc60cc86f0924f 0x2862496c3c11401 0x13c452a4a018786 0x1b1636280049433) (w 0x12363c6c70009 0x1b0400246bf8d7e 0x1636180048d83 0x6ca361c6d90365)) (q (w 0x1b740d946d98db6 0x6ce36f81b28db7 0xf3236ec6fd0799 0x1d0c39143cd8e02) (w 0x1bf63a187068dbf 0x1ba2371c7430dc5 0x1d1439946e98e86 0x1afe3a286be8e03))) (q (q (w 0x1b7236cc7450db1 0x1d0436046dd8e8a 0x1bfe3a086fe8d83 0x12383c7390e49) (w 0x1ce436d40058e72 0xf3639c83cc8db7 0x1c62388c7210e21 0x1c8436247198e42)) (q (w 0x1bee39086fa8d8b 0x1b5a366c6f90d99 0x1be437346d78df2 0x1b1e37c86c68dcf) (w 0x4a0cec19d0025 0x68c00941b98372 0x67e0cf80128347 0x4a0d0c1a10025))))) (q (q (q (q (w 0x1f0c00941b7836e 0x1c863eb80128df3 0x4a391c7df0025 0x1e4c00947258fb6) (w 0x1ce63f180128e67 0x71a009c74d0025 0x3c0e3400b8016 0x4600881c6801f)) (q (w 0x160a0e3c3c50b01 0x16240e34581878a 0x16062c48580838f 0x240a2c1c4bb141d) (w 0x19c4b24741871a 0x1d1618a88f48e87 0x1d36007800b0341 0x244a3c9c4490c61))) (q (q (w 0x56a3e1c5bb0b7a 0x1bd23ebc36300ce 0x4e452b47db8d8a 0x1f8e25c89f08fbf) (w 0x240e32784bb0ca5 0x60407f80fb0d8d 0x27c61c086c892cb 0xef2507c3dd11a1)) (q (w 0x37c2524a55873a 0x2ab634186509557 0x237a557c2030d91 0x9dc1da48df8902) (w 0x2ace13b83b69563 0x1b1c38d4ab58c62 0x440058958956f 0x12043284ab9801e)))) (q (q (q (w 0x2af623684589577 0xae44f14abf810a 0x1724558863293c7 0x2b0e1c686b69583) (w 0x2562562c1010301 0x123c496495987de 0x2b26294852b158f 0x5f2565c5f70d45)) (q (w 0xcd455c4acd81e6 0xef2567c7f9065e 0x2ce1c581750166 0x17b2568c0e902e5) (w 0xe5c35a4ad38bee 0x2b5e123861495ab 0xb40ce4ad98bea 0x1164027852c95b7))) (q (q (w 0x2b7e37d872e95bb 0x1cda570c6011531 0x170a571c5fd0df6 0x244a572c6d90e5a) (w 0xef2573c5fb0bf2 0x116a574c2a50712 0xbf455c4aeb87c6 0x27cc35886b50c12)) (q (w 0x1ac2576c7f90cea 0x18143164aef8cea 0x4e42a5852895e3 0x195432b8a9a95e7) (w 0x2bd618286b69537 0xef257bc3050cfd 0x2bdc35b4af984ee 0xa454e4af78d62))))))) (q (q (q (q (q (q (w 0x15d43fc83db0cde 0x2bee3fe84690ffe 0x2a8e3ff85851545 0x17b4468842512b1) (w 0xa400e85850942 0x20043fc8a7b1546 0x25663f98afb0ffe 0x11a42ba86071539)) (q (w 0x10f42f64a7b8ffa 0x256432a8a7a9547 0x18b24acc7f315f6 0x8d42f74a7b9562) (w 0x1e543228987074a 0x15042a48a9d0d6e 0x274c22f8a9e95f7 0xa43fc85850c8a))) (q (q (w 0x2bec5414a9f803a 0x2a7c54c85ed084a 0x1fcc014801d0902 0x2ae254fc8030ffe) (w 0x173453d4ab98ff2 0xe841d287ed1572 0x2a7435b867106d2 0x15243ca85410c1a)) (q (w 0x26f64de849294f7 0x25664018a9f12b1 0x261e2a089870d6d 0x31c4968add0d8d) (w 0x1f439381c70c86 0xf942a285430df6 0x134c2ba83e307be 0x1fdc3fe846909a2)))) (q (q (q (w 0x1fc424487b30fde 0x2a6e54d868c953f 0x2b7640086010a82 0x134429384510ae9) (w 0x122454f8add15f7 0xfa254fc7f50fe2 0x116445c8afd803e 0x8e41aa4aff88d2)) (q (w 0x1ad40d987eb06d2 0x1fdc32a865b13ea 0x18f24fac5410f66 0x148c0e389f50a3e) (w 0x1bec384872715fe 0x16d42e085bf0dba 0x1fbc3fb861f0c46 0x27d623485430a8a))) (q (q (w 0x20044fa85f71535 0x25f254dc5410992 0x2b743fe4aff8122 0x15e454f87f51536) (w 0x2bea54dc8030fea 0x2a6c4ac4a9f8912 0x1fb24acc7f30fea 0x1adc1b483a10766)) (q (w 0x15243ca85411537 0x2c0630087fc95bb 0x200456e85f713ea 0xf6a4fac80109de) (w 0x1adc581c5630aca 0xabc1db87ec960b 0x18c43a78b0784ee 0x2c262bd845f08d6))))) (q (q (q (q (w 0x29dc3fe8b0b8c02 0x17b24fac7f313ea 0x16142408b0d9506 0xa45844b0f803a) (w 0x27d43ff8a770ffa 0xda41d94b119006 0x1ffc0148adc9627 0x1fd44ac89f51622)) (q (w 0x27b24acc8030fe6 0xa9c55c49ed897a 0x1c2457e49f5855a 0x15cc36e845908ae) (w 0x1704345470989f6 0x1a2c2da81c69623 0x2c440d982ed0c7e 0x17ec2fc86fb0e4e))) (q (q (w 0x13ec27a86a30d4e 0x2c562a3865714ba 0x1a34244851f0e11 0x6cc0e3865b0c7a) (w 0x16fc14386fb0e4e 0x187c31185b50b82 0x1c262a1854508d2 0x200458a851d12b1)) (q (w 0x25663fb87ef0f66 0x6143f688b7076d 0x13fc3ca8773030e 0x2c5e2bd857d0a92) (w 0x9dc3f683a10779 0x2bdc2fb86230e12 0x2c5c4ac83d10c6e 0x15243ca854108d2)))) (q (q (q (w 0x200458a880314ee 0x1c263fb87ef0f66 0x1a8c353823f0bf9 0x2c2c4018657047f) (w 0x15ec23086ff0e6a 0x13ec3fe87ef0fee 0x2b2239ac80109ea 0x16a24acc17f0036)) (q (w 0x2c2e1f58ac98b96 0x1cd258ac0910d8d 0x14a239ac5790e12 0x25644634b178902) (w 0xabc1de4959828a 0x290e2a38a429633 0x200a58dc08511c5 0x1cd4521854715ba))) (q (q (w 0x16a2384c7090ffa 0x2b762c2873587d6 0x187c2d985b50ff6 0x2c7e53b87fc963b) (w 0x2c2a590c3cf1531 0x3342494b0b8b0a 0x167422889ff144e 0x1bec38b87270b02)) (q (w 0x1a1c2bd8461079a 0x17dc3f787f70d46 0x2c2c3fd86011006 0x13ec27784f50052) (w 0x101c31544938ffe 0x124c5844b0b8816 0x20043848967163e 0x18c4208862c8927)))))) (q (q (q (q (q (w 0x116457e84569613 0x16145908b0e95fb 0xabc3194b0f8a3a 0x124e24985789643) (w 0x1172591c5850e19 0x24b435d852b009e 0x160426a85a30042 0x118437d892b0e4e)) (q (w 0x2bec241848b0aea 0x1172241c7fb07c6 0x122e1f284d50036 0x17dc2b98b1d0051) (w 0x2c062a388031602 0x2a6a58ec5850bd9 0x15243ca85411602 0x1ffc4b385471006))) (q (q (w 0x2c0624988010e12 0x187c2d98add0051 0x22e256ec7fb0bee 0x2a6420d83cf141e) (w 0x1fec56e85850bda 0x1ff4234851d0ff2 0x2b762da868e941f 0x1ffc40087fd141e)) (q (w 0x1932507cb010e12 0x27a2592c66f092e 0x16cc2be83b508be 0xe8432a87ed0d12) (w 0x290c35b8a9d06d2 0x1e542a08801141e 0x124c2a388030a92 0x147c45c49e99602)))) (q (q (q (w 0x232c3fd4a0f89a2 0x16cc1f187ff1487 0x2c9e50783dd0d1e 0x1fec53d858515c1) (w 0x2c9c3fe87ff0a3a 0x1c2458089e90fe2 0x124c2a388031002 0x261c1b48aa694f7)) (q (w 0x280402886010d6e 0x122c22b845d08ca 0xf8c268851f0a42 0x1fc459387fd14f6) (w 0x20043d987f713d2 0x151c40185450a82 0x124e58087090926 0x193a384c3eb0b5d))) (q (q (w 0x27a616889878ce2 0x1fdc1e685bb0d1d 0x3d43b94a018fde 0x1c5c4fe849494f7) (w 0x180440185511402 0x134426a80c9095a 0x10bc22b4aa787c6 0x27d423d4b018866)) (q (w 0xf544fac62b0c5a 0x1a242d98af707a2 0x1adc3588655060a 0x2043634b279002) (w 0x116c22b874f00a6 0x1fbc315845f08ee 0x117c4e940818f66 0x1b1a594c5990ff2))))) (q (q (q (q (w 0x116c22b80530036 0x2cac0408b289657 0x259c26a84d10192 0x1fbc3d987f107c6) (w 0x1a242d985bb00fa 0x18dc59388030cae 0x2c045008717092a 0x135425680c9154e)) (q (w 0x1fbc3fb83e309a2 0x1fc42a084931002 0x1994346408192ce 0x1cf434785c30356) (w 0x6ae36e86fb0e5a 0x172c59188df1195 0x32424a45bb87a2 0xa246fc4d109aa))) (q (q (w 0x1fec3fc87ff0b76 0x2004300880313fa 0x16ee04089670fe2 0x32424a8b2b0e35) (w 0xf7c500c4d109aa 0x1a7c1da4aa788ca 0x9dc15786890fda 0x1d3c31586310b66)) (q (w 0x6ac2be845f08d6 0x1ecc55386170fee 0x10cc2be41ab8fde 0x27f440141ab8356) (w 0x20040d58637164e 0x259c3f885410926 0x2ae20d5c5bb0102 0xe941d185af040a)))) (q (q (q (w 0x1adc1ee85b30c5a 0x1e5440184d10d12 0x153c2a684ad096a 0x150440085bb0356) (w 0x2043fd89670fe2 0x741fb83cc8103 0x134446f84810e2e 0x6ae3ff87ef0fee)) (q (w 0x1fe41ed849b0039 0x16ee124862c879b 0x18aa38bc1890779 0xe8c55c48019526) (w 0x2c9e234857c954f 0x2064b3808113dd 0x155e37f871f0aad 0x18fc31e80cf0921))) (q (q (w 0x180c21185ec8e3f 0x115c02984209653 0x15bc0404b2d88b6 0x17fa040c4930fe6) (w 0x17fe30f8625086e 0x2042bc4b2f8b6a 0x2cc621183cc8103 0x1cde37d8737047d)) (q (w 0x124c3f9856f12cd 0xf3c30a40818102 0x2c742fa8029048e 0x102c2d544938b0a) (w 0xe341b249678b62 0x2cd630086b69667 0x236630088d91345 0x2a6259bc08b12f9))))))))) (q (q (q (q (q (q (q (q (w 0x2ce62c28b1d087a 0xd9459dc2f705c9 0x105447c4b3d86ce 0xb543274b3f881e) (w 0x53c1b24b418ce2 0x3825a2c2331687 0xa2c4734b4781ca 0x4fc07f892c9693)) (q (w 0x2d2e29484d70a4e 0x197c573828b0761 0x2d3635486a70cc2 0x17d42f682290c29) (w 0x2d461148364969f 0x17e430f4b538712 0x172c47c446388c6 0x2d5e4d083b296ab))) (q (q (w 0x2043fa4b598d1a 0x2d6e2aa857a8103 0x157e2af855b07b5 0x17b42fa844915ad) (w 0x2b0651b8ac095af 0x2c2450982770b8d 0x90c1ed8ab90baa 0x19d433b83690846)) (q (w 0x268c35b85ed0bde 0x24aa2e3c7f90c02 0x10bc5aecb2d1382 0x11a448584ed07c6) (w 0x175447c4b5f8962 0x2d8622f84690ffa 0x15342a88adf0b89 0x15ec2be82030806)))) (q (q (q (w 0x18c22e2c61f0c46 0xd40f94adf855e 0xb9a5b1c5ab0b52 0x18d25b2c31905ea) (w 0x175434b86ab160e 0x11ac27387fd0e9e 0x15ec2bc845f08d2 0x135a5b3c0810a82)) (q (w 0xf6a5b4c48d01f6 0x118459b4b6b8baa 0x115c22e848508ca 0xf8c2458b6909a2) (w 0x142428283da8917 0x2db6273857c966f 0x71c59684cb0c79 0x1a6c49586df1382))) (q (q (w 0x15f42bd84e909da 0x171623485c50bf2 0x29aa34dc5cf0e69 0x2ae429f83390262) (w 0x2a044fa86050bca 0x19e41e883d50976 0x1fe42e48a850d02 0x13a42ba44bb8fe2)) (q (w 0x17143fe47358a9a 0x1a143f787f70976 0x2042cc88030fea 0x1ffc3f9856f0fe2) (w 0x16a42048a808977 0x1fd42f288008b8b 0x143c1ed4a6b89ce 0x29f43b9450f8a22))))) (q (q (q (q (w 0x14fa53ec0f50202 0x12042694b6f8e0a 0x29f45b7cb6f16e3 0x29ac273856f0fe2) (w 0x15bc04085c90b8a 0x1fcc25d84e713de 0x22c57f44bb8fea 0x2da4245845d09d2)) (q (w 0x122e230846507c6 0x15c4b287130841 0x1184245845302fe 0x1fc43d987ef0fee) (w 0x15ea245c7f30ade 0x1b043878b2d0aa2 0x122c22d808b0122 0xf8c5b487b30fde))) (q (q (w 0x1fec3f9856f0fe2 0x1fd43ff84bb0917 0x2a3434044bb9006 0x1fb456089550ab6) (w 0x11ac319874f055e 0x17242a087f908be 0x130434049558102 0x22f24f7c5c9150a)) (q (w 0x27ba45ec4bd0886 0x15043fc895514e2 0x175434049558102 0x255458f4a6b87a2) (w 0x200c25d848b0a82 0x122e3f987f50ffe 0x19dc124820b1571 0x268c2e486b70c5a)))) (q (q (q (w 0xbf455c44bb8c02 0x18f4265857c92ab 0x1a5c2d486550afe 0x115c1ed83dd0b9e) (w 0x1fc43fc841b0846 0x25ac35b44cb8ade 0xce455c4a7d8c12 0x17fc2d986970cee)) (q (w 0x12c427884ed0ee6 0x1fbc3fb857b0afa 0x2b0653e85ff8d32 0x1ffc2b787f10996) (w 0x12ec3fe846915da 0x181c1ed44cb8102 0x2dce2738b2695ff 0x139c30085c91001))) (q (q (w 0x20045b987fc9003 0x2b02265c0810996 0x15bc3f8890b0836 0x1fcc2e387fd08d2) (w 0x171c3fe8b730102 0x20426587fb0b0e 0x132e24587f30fea 0xedc55c82a50fd9)) (q (w 0x171e58482770416 0x122c2658b671241 0x122e3fa87f30ff2 0xeca265c3710765) (w 0x108c51549eb93d6 0x18241ca86b69457 0x19dc1c886b49583 0x1dcc50c87e896cf)))))) (q (q (q (q (q (w 0xb923b9c3390652 0xd8450cc36501b6 0x1dce3b98ab896eb 0x2dde1e884110d01) (w 0x2445bcc6c70e25 0x2da422d8b2d0116 0x4fc4964b7b87c6 0x27fc5a5852907ca)) (q (w 0x13b424487b30fee 0x200c2a38a9f09d2 0x2d2e3fa87ff0916 0x19e41ea8acb13e9) (w 0x172454286810caa 0x2b4a33cc8030ff2 0xb6418c46818836 0x11a459584d693eb))) (q (q (w 0x2a1449687fd07ca 0x18f432186550196 0x12243d98599038e 0x107437d872700fa) (w 0x28521f2c7ef0fee 0x29ac33c4ad388be 0x1fd440185470ff2 0x2d4233cc0810916)) (q (w 0x12042724b7d8726 0xe3c166836296ff 0x200c33c89be9703 0x1c1233cc48b0fea) (w 0xbd43f4836301e6 0x140c1b48ab9063e 0x1c743f586a913e6 0x25642fb86050caa)))) (q (q (q (w 0x12a454c87370dba 0x1ecc3f787f707aa 0x122c28e80810d0a 0x18c239bc7fd0ffe) (w 0x1cdc1ed8603160e 0x117c2a387f91482 0x11a43fe846108ca 0x122c545846b0e9e)) (q (w 0x2a2c23487fd14d6 0x1fe45a586790b0e 0x1fd424588030102 0x18241d286b68cf3) (w 0x90454185f08e6f 0x150433b820b1572 0x12ec2e48a850c5a 0x17fa4acc4890c02))) (q (q (w 0x15042a487950e6e 0x17fe4ac87fd08d2 0x149c27684e907c9 0x12242ff8a9f0a52) (w 0x1fd43ff848b0102 0x150451b43e58cf2 0x180425d85c90c56 0x2a9a25dc0810fea)) (q (w 0x27aa2ffc6b513e6 0x16bc1f583db0c0e 0x174456782070fda 0x1cdc2ff86771572) (w 0x15042a48aed0f2a 0x12ec3fe8a770ff2 0x1fd433c83e50fe2 0x2ae21f2c0810916))))) (q (q (q (q (w 0x12ee304831f0652 0x18042eb820b0c59 0xbb44c7863e92b3 0x1fb414383b30366) (w 0x187c3f486fb066a 0x17dc25d84710c46 0x7ec3d987ef0fee 0x11a454d89590ffa)) (q (w 0x19dc55c89590ffa 0x1e5439b85ff0caa 0x15042a285430a92 0x122c33c80810fea) (w 0x11c61f287fb0ffe 0x268c12086771571 0x17bc21d843d0c62 0x18044ac85ed1532))) (q (q (w 0xf942c38471163e 0x147404087f50cf2 0x121c56343e58916 0xf942738a4088e3) (w 0xf9225dc48b090f 0x20043fe45ff96e6 0x200c1f280810bfe 0x23e43fe44bb8976)) (q (w 0x18ca2ffc45f08d2 0x12ec3fa467988be 0x122c24387f48977 0x181c54e8578890f) (w 0x1fd427387f9166e 0x121c40186910916 0x2982400c08107ca 0x20043f8498f8912)))) (q (q (q (w 0x139c25d87fb131e 0x122e1f287ff0916 0x121c40185ff0af9 0x122c1f284e70fea) (w 0x171426d801c87cb 0x121e46585850812 0x1d3a245c45f0c61 0x117c2358631054e)) (q (w 0x136e11483608977 0x29b45b145ff85b6 0x173c59884928e9f 0x200625186528927) (w 0x173c0148b39145d 0x27ae4908a2e931f 0xd8a535c7f90052 0xfdc2414a8385b6))) (q (q (w 0x1fbc3fb801d090e 0x12041f286370f66 0x120e27387f515f6 0x20424f85090039) (w 0x2a6e1f28a690fe6 0x108c58e8a610ff5 0x7401483cd0902 0x29a427384150fe6)) (q (w 0x29a654d87f107ca 0xf8c52e854d1401 0x144453d4a0188d2 0x134426a8481003a) (w 0xb54328451189ce 0xf8c2884a7b8cda 0xf9404084870ff6 0x200c5348a9b0fe2))))))) (q (q (q (q (q (q (w 0x2cdc3038a0a8a23 0x20427387f50ff2 0x29823fcc3e50a22 0x263c00e87fb0902) (w 0x263e3f884e7082a 0x139c3fa8a0f0905 0x263c24387fb07c6 0xf9404085110a3a)) (q (w 0x1ff2505c7f90fe2 0x120c50585411346 0x14440408669131e 0x14743fc87f107ca) (w 0x182417e87728907 0x15d42a08a2f0d6a 0x2d8424387fb07c6 0x120c3f98a6b082a))) (q (q (w 0x139c3fa87f90fe2 0xf9428880810cd2 0x121e2fb8b0e8907 0x17243fe84690c3e) (w 0x151c1f280810b66 0x121c35145118fea 0x2041f286970caa 0x14443fa85470906)) (q (w 0x200c4df87f4890f 0x1674228857a8a23 0x149c20d85ed0afe 0x175400e80290902) (w 0x151c04083e50a22 0x200c24387fb0fea 0x191458640298b66 0x1fd200ec01d0902)))) (q (q (q (w 0x72243c803150e 0x20433685470b8e 0x17dc24387fd07ca 0xa434b86550d46) (w 0x200c2a384830102 0x15bc3f9401d8fea 0x2a545944029803a 0x17543fd83cd07c6)) (q (w 0x1fea1e6c5b30b92 0x1c3c59683e30926 0x118c39a84ed0dfe 0xf343fe846914ba) (w 0x1fd404087ef0fee 0xf9400e87f31006 0x121e2d980290fe2 0x14461ee83e31485))) (q (q (w 0x195435185f916b9 0x297439a84ed0d2e 0x2043f787f708d2 0x7440184830fea) (w 0xa43f884870a22 0x28dc315402987ca 0x1a5c32a86a30bee 0x1fd404080290ffa)) (q (w 0xa624388030906 0x124c3fd8b5f1401 0x1ecc3f787f70c2e 0x1fc440187f50c6e) (w 0x1fcc04080290ade 0x1fc2243c3e5003a 0x743f9856f079a 0x20424387fd07ca))))) (q (q (q (q (w 0x1c3c27686fe879b 0x1fdc2888b2d0356 0x6aa243c6370fde 0x18dc28884870ae6) (w 0x15442b787f1079a 0x1fcc01488030a9a 0x761f287f5003a 0x2d2014cb790841)) (q (w 0xe5c2b441ab80ee 0xf363348a2f0d66 0x1aca243ca770fe9 0x12ec4aa44938c1e) (w 0x1ff42bd86010d66 0x19a44f987f5090e 0x2041f28483003a 0x1ad41288954890f))) (q (q (w 0x27cc2438541145e 0xf94241801d0cd2 0x2aac327401d8102 0x91c11a40818c9a) (w 0xa3c36c86ee87cb 0xf4433a85de8907 0x190c1778666890f 0x182435942ef8c7a)) (q (w 0x181415386308977 0x171e195874e8a23 0x187e4908aef07b5 0x1b660bf813512c9) (w 0x180459f89ed0a25 0x1bfe32b86a68ddf 0x1b22387c3d10ad1 0x167a3a7c2870516)))) (q (q (q (w 0x198a2dec5bd039e 0x273a331c6fb0e7a 0x12cc3314773887a 0x19ac32647b385e6) (w 0x1a8a3fcc4970fef 0x19323d9c6a90f66 0x27b41ed47fb8936 0x18ca3fec601167e)) (q (w 0xf5428948038416 0x17345094955879e 0x26fe16f8366931f 0x276216bc2d70ca1) (w 0x1bcc16349cf887a 0x27b62e485c693b3 0x2bda500c4ef0af9 0xeda505c3d50c1a))) (q (q (w 0x18762be868f0c3a 0x1342507c48909a5 0x23941b14a438912 0x29ae33b86b494d3) (w 0x129a54ac0f30619 0x1a4431544a781be 0x2b9a348c60d0d62 0x1ea54dc6610cbe)) (q (w 0x4ec2944a9d8882 0x20741cb8796953f 0xd92553c5470a92 0x85c1314aab845a) (w 0x2b3e1178366958f 0x17d2576c4ff1481 0xa741394aef8b0a 0x2bee10b827095ef)))))) (q (q (q (q (q (w 0x2b9a583c4ff1035 0x9c22dfc5bf0b82 0x2c3e04b8b0d8462 0x2c7e04b82a11619) (w 0x2cc609e81410d8d 0x1b0a5a5c37f0765 0x1b125afc27904fe 0x15e25b0c13f0286)) (q (w 0xdac1d94b798a92 0x253623a894c9707 0x2e1613c827f0365 0x2e1e1b282f706cd) (w 0x204c008800f1235 0x2e2e0a983649713 0x19325c4c00b1711 0x9ca25bc4bf096e))) (q (q (w 0x8bc1b24b8d8132 0x2e462c284b6971f 0x1ad25c9c29504e1 0x3d40c04b9585ee) (w 0x2e660f185aa972f 0x10a25cdc2d506c1 0x17d45cec5ef087e 0x145c1e88518973f)) (q (w 0x14664098b888a2f 0x5e252ac2a314a9 0x2892068c17501a2 0x2e2605f8215082e) (w 0x2b625d0c20903f1 0xf6a56ccb1d0b0a 0x16145c885c5082a 0xb54336864e8b8b)))) (q (q (q (w 0x1a1e34386a29723 0xd825d1c1e304dd 0x18c25d2c36501b6 0xccc28c4ba78492) (w 0x4e40bf4ba9865a 0x2eb6160863e9757 0x2ebe0dd829512c1 0xeb25d8c43b08f5)) (q (w 0x6825d9c24905ee 0xbec1704bb581ae 0x2cf25dbc6530c9a 0xd8c4114bb9845a) (w 0x9d25ddc36906e2 0x7ca5dec19f033a 0x2efe2d485b10412 0xf942f64bc187d6))) (q (q (w 0x7344bf43e58bea 0x11242b441cd83aa 0xc2a0eac6b50d66 0xbec3594bc38582) (w 0xf142c4897e978b 0x2f261288614978f 0x2f2e016802f0b61 0x220a5e6c5b30c41)) (q (w 0x17242d54bcf83a6 0x16e622f85b897a3 0x2f4e15d837506a1 0xb825eac6691459) (w 0x10f417b85f306b2 0x2f5e30386b10d66 0x1acc29a83590be5 0x14bc35a45358d62))))) (q (q (q (q (w 0x23d429c85f506b2 0x37c5eb8b370102 0x12dc334864f0c9a 0xb8429a83cc97b3) (w 0x12dc5ec81c50b2a 0x193c32680df17ae 0xe5435945358cd2 0x164c3a68bd78c12)) (q (w 0x27cc34b88f505ea 0x193c32680df0a6a 0x10fc2fa45358cd2 0x23cc3c04bd98bde) (w 0x2540c04bdb901e 0x1e045efc0f317bb 0x290441d4be1901e 0x2f3e5e7880e97c7))) (q (q (w 0x17ca5f2c2830769 0xce43a6860b0452 0xf3c1eb84230a2a 0x25456245f385ea) (w 0x2d3a5f4c01d17cf 0x14d424f85f30a72 0x193406f88f5096e 0x2c9c40745f38c9e)) (q (w 0x13640404b4f902e 0x17ce25b864d0be6 0x2fae41781370f55 0x1d341ed820b12c5) (w 0x17d45c882290b2a 0x2ca429c88f50bda 0x12dc2f984d90102 0x17ce327864d01be)))) (q (q (q (w 0xd925f6c6050bdd 0x9442fa8aa99552 0x2f641ed849b0bde 0x27cc17a874d0452) (w 0x164c32780df11ea 0x2fbe32685f30d2e 0x2fc632685390101 0x2aa25f9cbdd0039)) (q (w 0x2fbc1e88bf1093e 0x2f642fa85ef04a2 0xbd43a688f50452 0x17cc34b859313e6) (w 0x17ce327864d01be 0x74554c0ed17b9 0x2fc6234845897df 0x205a5fac3e308b9))) (q (q (w 0x236c41c4bf79522 0x17bc5e4836497f3 0xa744234bc997b2 0x2c3914bfb8ece) (w 0x2a5fec897001e 0x1d325ffc2970522 0x1ef2600c2970522 0x1ef6415800f0016)) (q (w 0x2c0cf819d04dd 0x18456d4c03801e 0x1ef256dc27104de 0x2e9456d47bd8022) (w 0x300e0088c02980b 0x884602cc0506c9 0x1acc260867e980f 0x1f02605c6b71813)))))))) (q (q (q (q (q (q (q (w 0x9342f74c0d8022 0x2c0078c0c981f 0xa5456d4c0d9082 0x7ac08483189823) (w 0x193c48188e89827 0x305e235857a982b 0x30661b3824306c5 0x81c17a83130679)) (q (w 0x30764b383f09837 0x20e260fc5850b61 0x16aa610c84307c6 0x19a41724c238b0a) (w 0x309e17e8360984b 0x82c614c20704dd 0x18246048ac09857 0xe545ba4c09872a))) (q (q (w 0x26ee4dd867e985b 0x17ba617c22504e9 0x30ce1128c318c12 0x30d611089af06c9) (w 0x19f2613c2f5184d 0x15243d8467d9376 0x13fc3b649bb8a8e 0x13fc3bf4c378f5e)) (q (w 0x15243cc4c3990f6 0x18043164c3b904e 0x30fe0f58318987b 0x21f2620c46b0af9) (w 0x310e4dd87a10aaa 0x31163b586570ecd 0x233a623c6690d65 0x8bc61348cf85aa)))) (q (q (q (w 0x312e1178b9e9893 0x2aea626c22f0be9 0x30ac6014abb8caa 0x2a02627c389070e) (w 0x25a2628c3d30b26 0x8bc61549699886 0x15b627f856c98a7 0x31565e581ef04e5)) (q (w 0x9ca62bc1e11719 0x15a2018c02b0062 0x130458184431242 0x91c35b88f718b3) (w 0x8945f64c5b8486 0x11f41e7847e98bb 0x11fe1ea847a88fb 0x317e123824d04dd))) (q (q (w 0x4ba630c6470b0d 0xe5c5c54c638086 0x101400c80389717 0x11ac055857d08b6) (w 0x180457a89a28033 0x1acc62c86b68157 0x2bd62e4862c880b 0x316633b83910d65)) (q (w 0xf6a632c6010d65 0xe8c35a4c6788ee 0x105420488ca98d3 0x31ae2e885aa882b) (w 0x31b630185cb07b5 0x1ae22e7c5cf07b5 0x14aa637cb03074a 0x10442f14c718276))))) (q (q (q (q (w 0x13bc279878098e7 0x1e34278888898eb 0x13fc3be4c7798ea 0x37c1734c7990be) (w 0x21aa63dc2fb0c92 0x221a63bcc7718f2 0x9ba63ec78b09e2 0x8c44764c7f80c6)) (q (w 0x31fe63f827291db 0x9ca640c44d00f5 0x1a5a641c20f0412 0x165c1ec85930a2a) (w 0x8b45da4c8587a6 0x98a643c36306ca 0x151c4e0842100b2 0xf0439a85751256))) (q (q (w 0x1894311858b0bf2 0x11a422c845b07be 0x10861178a1c80b3 0x1cd615582a50a31) (w 0x1b1a4e0c6070d6d 0xf6a644c07d0112 0xdbc1da467b8cf6 0x2a7602f8a9c9917)) (q (w 0x31e25d4c3231751 0x19bc2ac4c7598ea 0x1d36008874c8ab3 0x2f1a61fc111187d) (w 0x7046044bc78336 0x31b62ca8c6c9813 0x26f2386c95d0e19 0xf6424349bd8786)))) (q (q (q (w 0x198e2c78662890f 0x31ba532c4f114c9 0x16345734c6f8386 0x16fe2c585be95cf) (w 0x73254dc58d1535 0x162c3e141cd832a 0x274003809e8f87 0x27e0e18bae813b)) (q (w 0x2ca5d7c00d1771 0x21c22d40b38312 0x1ef25dcc3e308d6 0x1a0c32747bd9056) (w 0x28a43f54c799206 0x32360f58b648fd7 0x29ba647c3830d4d 0x2e82537c8cb0b0a))) (q (q (w 0x1daa2d3c0350b4e 0x11ac3a44c9188d6 0x325618d8c029927 0x7241394c978642) (w 0x1ca42c04c9980fe 0x327621d84289937 0xf5c64fc5951531 0x2ae2651c5911943)) (q (w 0x18b2652c3210636 0x2582653c5930b2a 0x6da654c1ed03be 0xb4416e8c0d0446) (w 0x32ae0338ada8447 0x178e2d589670bc5 0x8d2656c22504dd 0x32be2f785ed00d6)))))) (q (q (q (q (q (w 0x2c7403582410469 0xee43594cb19286 0x32d6236875c9967 0x32de2f78bd90c29) (w 0x32e645185b5115d 0x3c65dc0111779 0x32f6148829717fe 0x2c00780110e71)) (q (w 0x16c2660c89b197f 0x195c4364c1d983a 0x151c4254cc390d2 0x331e1178c04998b) (w 0x122664c0d502b5 0xe1c6014ccb882e 0x181404f4ccd8712 0x333e06a8362813f))) (q (q (w 0x3052668c5e70c59 0x183c35b4cd385b6 0x183c33e849299ab 0x3366123836099af) (w 0x227a64bc591192d 0x336e44d88970cae 0x1ce4487865717f9 0x336c005800f0022)) (q (w 0x3c00881a299bb 0x1d3266fc5910016 0x440ce4ce1859a 0x22b432b88a899c7) (w 0x1bde36d86f699cb 0x2e941b2806902b5 0x33a62da868a99cf 0x1b1a24fc49f0c99)))) (q (q (q (w 0x24ec0ad4ceb81e2 0x33be1c98b4499db 0x3382678c2a104e1 0x33ce1b383650726) (w 0xd8267ac09904e9 0x1d3c03e4cf785b6 0x8a467b8c0899f3 0x1844d74cfb8712)) (q (w 0x7ac13a4cfd86ce 0x33f667e836099ff 0xd82680c24918fd 0x26544694d0385b2) (w 0x341e6078cb69a0b 0x1a9a0f3c1e71839 0x2e8a55dc5291576 0x55456d4d09852e))) (q (q (w 0x34361f185a29a17 0x3422687c55514ed 0xb041864d09845e 0x309c6158cde9a23) (w 0x34561978cde9a27 0xca466f4d17866a 0xe441b14d19863e 0x3c00887709a37)) (q (w 0x34763c2800b0f0a 0x2e92504ca090d69 0x2c0cf4d1f8442 0xbf41038d218022) (w 0x337c63c4d238632 0x18cc306847a9a4b 0x10143184d278c5a 0x34ae09b87a09a53))))) (q (q (q (q (w 0x2d8a696c17f11c6 0x67c4cb4d2f8b92 0xabc23d4d3199be 0x164c2ca8ca70c56) (w 0xf6a699c3d307ae 0x5146954d3588ea 0x34de1558c3c9a57 0x34c269cc38d06c1)) (q (w 0x265a698c32f066a 0xcd466f8347046a 0x1aca69dc257065e 0x34ec4158d3d871a) (w 0xcbc698800b0b2e 0x30f2698c601066a 0x3c2cb85931966 0xcbc19a86011a62))) (q (q (w 0x164c1dc8c3c9967 0xcbc19a8cb30022 0x32cc00885970d66 0x32ce19a832f0c02) (w 0xa7c698cca71805 0xcd41978cb31572 0x34ee0fc8c7e9967 0x1df269fc6931879)) (q (w 0x1aca6a0c10101e6 0x32cc1cf82a51a7e 0x1a4c3164cb38c02 0x350e27f85789a7f) (w 0x1e2a6a2c8270eee 0x24426a3c8871a86 0x352600780110016 0x5e40b9805b00f5)))) (q (q (q (w 0x353609c87989a97 0x353e3bb80f51045 0x35043ba80f51015 0x74c07987869a83) (w 0x354e00780129aa3 0x1c826a4c8811a91 0x223c00780110016 0x355e0088bfc9aab)) (q (w 0x20c6acc1d304c9 0x22926adc753105a 0xed26aec81b03a6 0x25422e4d5f8502) (w 0xc3a6b1c3e31ac3 0x4dc5664d658202 0x167c32a89e29acf 0x30c24f1c68b0616))) (q (q (w 0xe542ff4c318452 0x31415f83109ad3 0xd4c02a821c9ad7 0x113430a421d86a2) (w 0x41c085819e9adb 0x35c604486c49adf 0x35ce2b7810110bd 0x209a6baca0d0f45)) (q (w 0x166c5e14d7791c6 0x4dc1a94d798d16 0x165c2c986969af7 0x272c45b88449afb) (w 0x272e00682e0916f 0x2ec05b820d0565 0x35fe14e83bc8567 0x36061b0831304dd))))))) (q (q (q (q (q (q (w 0xef26c1c2db0ca1 0x7044eb4d858546 0x361e0f68c5e93af 0x1bea6c4c08302fd) (w 0xdfc4f84d8b8a9a 0x11bc597857a93e3 0x2cbe27a84fb00fa 0x19946c6c74f0e7d)) (q (w 0x1a3c34584f505e6 0x153403e4d8f8766 0x109c2fa4d918aa2 0x365627d8a5e9b27) (w 0x1bea6c5c5511b15 0xa0c3f8465f8cbe 0x366616983629b2f 0x178a6cdc02103b5))) (q (q (w 0x15d26cec5ab1906 0x25413146878d0e 0x368621389069b3f 0x33f26d1ccc30d15) (w 0x52c4834cfd845a 0x369e24d83da9b4b 0x36a64348cc31759 0x36ae36186e303b5)) (q (w 0xfc2586c9951619 0x36b64b385b11796 0x36424afc09712bd 0x15543cf4daf8d8e) (w 0x36ce26588389b63 0x208a6dac1410d75 0x2c9c4334db79b66 0x31ae0f18c6a9b73)))) (q (q (q (w 0x1f1a6ddc1370f3d 0xd4a6dec29b052a 0x370642e8dbf828a 0xc426e1c20503f1) (w 0x1fc57d4dc58392 0x1f1a57dc17f06aa 0xef41ce8dc78666 0x372e03f82729b93)) (q (w 0x2141968d410301 0xa7414887590f8e 0xcb46e44dcd852e 0x81c3e34dc9830e) (w 0x6241de89dd073a 0x1fc04282730eb2 0x37246a081811b9f 0x208c09b879f1b9a))) (q (q (w 0x287c3ac4dd19b6e 0x374457d829d1ba7 0x5fa6eac8231b6e 0x36dc6e88dcd1b9e) (w 0x3754411837b0f3e 0xa5c14887c69b6f 0x9b26e6cdc9065a 0x9b6188807f0392)) (q (w 0x2a2a6e7cc770d19 0x11cc5ad4dd188e6 0x3f435d4dd590be 0x37661bd8d7a9baf) (w 0x376e1d183a50f8d 0x2c0a6eec5cd1879 0x377e30786b71612 0x37863e3867118c9))))) (q (q (q (q (w 0x26026f1cab31071 0x2cd44364de58caa 0x18045844de79b6e 0x218c6f38b031bd3) (w 0x19426f3cdb710da 0xecc41c4b17962e 0x27cc303850e9bd7 0x37be1b48dea9bdb)) (q (w 0x21940f1858512cd 0x181c1ed8ce91be3 0x18243e3866f10c6 0x1adc32a866910d6) (w 0x21b435a867110ce 0x11bc67c4df39b6e 0xecc2bd84f506d6 0x21ac32a868d076e))) (q (q (w 0x21844268c470d66 0x1f267cc8390f8a 0x15e43a7846f09ea 0xcc443583b70af6) (w 0x1f14430884d05d6 0x37de03f88e29beb 0x37e63e388f704e2 0x37c41db85b51b1d)) (q (w 0x37d46fc8ded10d6 0xfdc42f8cf90d56 0x15042b08b0310ba 0x37bc6f388671be6) (w 0x1f1443188611bc6 0x20e46db886d1046 0xdbc6f54cf98c6e 0x363e41c88230f3e)))) (q (q (q (w 0x24826f3c99b0f3d 0x18243e34ded9612 0x37ce0168ba09be3 0x363a6fac54114ed) (w 0x373c4354cf999f2 0x21726c7c6550cd2 0x1ad46fcc561118e 0x21b44118def1b1e)) (q (w 0xc326c7cd411b6e 0x33e46c74dfb8696 0x363c6b3879e9b1f 0x202c4118cf90efa) (w 0x363e61e886699f3 0x20e26fec0430179 0x380613b8dff876a 0x1aea257c4af0ccd))) (q (q (w 0xd5c07c80fd00a2 0x199e0a288c711c6 0x344401081fd1b55 0xdac1b682c10616) (w 0x218443583b71af2 0xb0431f88390f8a 0x1f1a6d5c80b10d2 0x19dc3048e038672)) (q (w 0x195435b82571b56 0x36dc43683690d6a 0x36ae67c8deb1046 0x1f1a702c2470d6d) (w 0x6146404e078c1e 0xbec0b981770d72 0x3406d80d30382 0x3202171c2e905c6)))))) (q (q (q (q (q (w 0x5cc0bb818504a6 0x2edc00680db01a6 0x1ad435b864718f6 0x33e443442e385c6) (w 0xba640588230582 0x202c6d58d410619 0x15846e046b985d2 0x31ec6bd879e98f7)) (q (w 0x61423b8dfc98f7 0xa24145875910ce 0x5fc333807f0d86 0x5143e28861109a) (w 0x2c0c42e83b704ee 0xdbc1b5879f0ac2 0x202c4318c7b06da 0x37e46f342899072))) (q (q (w 0xba435c82891a82 0x20e46db886d1046 0x51e0a383568513 0x1ad2174c4bf0d69) (w 0x4dc50f44bf8cd2 0x1ae618086b48ccf 0x373a63dc2131879 0x21b41d08dcd1352)) (q (w 0x3206144886b1b6e 0x2bea35cc39b0d71 0x381a57dc823026e 0x2b343be4cf998f6) (w 0x202c35b8df10666 0x32043cf81370d72 0xa244118db710da 0x150463b85788d73)))) (q (q (q (w 0x34a26e0c85f1b57 0x34a6431860f1612 0x37c61cf839b1b8d 0x359c3be4dfd90da) (w 0x320435c879f1bfa 0x208c6db82891016 0x32062398aa08d73 0x1d6414f886710be)) (q (w 0x11cc2bd4d67853a 0x1d643e38d2910ce 0xef40c5832d0666 0x359c2a08dc11be2) (w 0x36dc43682890d72 0xe6c53546b990be 0x34a614b82910f8e 0xda41d08afb0f3d))) (q (q (w 0x36dc43686b91a52 0x35046884afb8512 0x12fc19b88691a53 0x1ae4411880b15f6) (w 0x2bee1448db710da 0x1f1a6b3c5490af5 0x28843cf4dc1873e 0x208c19b8d411bf2)) (q (w 0x21b457d82890d72 0x182462342899b6e 0x208c6d9886c8d73 0xafc6b5835295f7) (w 0x1c9c2c085bc9ad7 0x36ce35d86c50d86 0x18c44b1844907b5 0x37c615787589b6f))))) (q (q (q (q (w 0x21946fcc5851829 0xd4413382b903a6 0x60c07e8db29bfb 0x35ac18582bb069e) (w 0x35ae10c821b03a6 0x2efc0bf80151661 0x1aa41fc83dd1b22 0x106c2fb845908ba)) (q (w 0x21942c28aef1286 0x2546fe82171ad6 0x202c3e28861109a 0x21b442f886b0fe2) (w 0x9dc6e44d6b8c6e 0x2bec14487f104c6 0x37f60e5830a9b67 0x3e407e86bb0d86))) (q (q (w 0x86c1a683490306 0x254479877d1b66 0xdec1bc83750f3e 0x1f14430884d1ad6) (w 0x21b414487f11016 0xafc1ab4d6b9046 0x5ec1884db3827a 0x72c5e34e0784ce)) (q (w 0x5041bc8e0703a2 0x2f4c6d9835706a2 0x1a942fb85ee86f3 0x1b240e58bc297a7) (w 0xdd46bc81c70e52 0x15fc3e2886117a6 0xb041bc8219042e 0x35ac4348cc31b52)))) (w 0xa243f8880b10d6 0x1bcc86d1046 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,79792682979110599140712462),(14,1425454),(20,222852179429249994760906686470),(24,96768768532615),(34,954875282531164297),(44,309519165554813896897805541390),(62,15052993570294320398402),(64,9003105606939157643476),(78,11678122127),(79,1117025214175502509),(85,139104395952309),(89,66498631687124958158471313),(104,8117414157133615882380),(163,409860005039521803),(172,13557383267),(174,119859250954395),(175,98410317701146),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(213,53199119357155448965939336),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,23757373539),(230,2089335797133173826439968242941962),(234,9335151499467107565724),(236,1121529911972389045),(237,10847144907794660253702),(238,10847144912192706764806),(243,8523413693229625057414),(249,819750800968704134),(250,1035927981531660455),(251,126455515504774),(252,1035927981128999046),(255,891353100192596835057327996998),(270,10994529716347483832364),(271,1342104577746755594),(273,4929100957977402469016370397888576),(282,837765199746654346),(287,13429792699393166245964),(310,53199193189111658608508943),(324,963872587053916246),(345,4868293345967603203088656224075916),(355,11289668611578937106450),(356,11289920813158069854226),(357,11289920815357093109778),(363,1099011913835520147),(368,837769598330101906),(369,626464157735294765016619917465),(370,1089971177462849682),(371,1089973376486105234),(372,1139531666568159420),(375,112434676557185976996888658),(415,136352328237208),(417,136351657074840),(444,9298276023517429809238),(486,626472924476854018960980017339),(498,1017924578943811722),(500,12027736550504451858438),(514,9335115476167445512380),(518,109412682498185),(522,133606166700233),(528,134702725243055),(561,68727060889677),(568,284756435538809090376894529542),(574,16107839632),(575,117112015749264),(577,2271877479334687806636249575604240),(579,9335174029561080512725),(581,132506990280785),(584,12470404365078758055954),(585,1139544862318100653),(586,12470512453668838203410),(591,1099011914909573335),(595,1089988771796639923),(599,13724936103172250427444),(603,133605831155925),(605,139104597016749),(607,1139547611231649980),(613,8389140539),(621,103366643826861),(643,544997684231815238),(645,1026940026482163865),(647,1121521666105114777),(648,132505111208081),(651,136354006220952),(652,819754099772031030),(666,1139547611231699126),(683,2515266406971510306941989988876316),(684,1139544312226996437),(687,1026942225773822109),(693,138553297944732),(694,544997683828563985),(704,23757471843),(705,136355885244595),(707,16242229475),(723,128106460790951),(731,56630755123222),(732,132502963167313),(733,1085497268139172013),(734,544992186337779753),(735,2535600816102142132265419658395682),(737,13282160193960348811304),(738,8966158076695654613196),(739,9187523510829667696793),(743,9187528014429429596364),(749,1121530462063894697),(750,1117024664621465768),(751,75264635363109006095352008),(752,1117020816129196200),(753,9150666051479267508390),(761,1121530463943147702),(766,1639371844329504812),(767,1094478076094898349),(778,1135039063399170220),(782,544997683829080129),(783,76473745632148873740386504),(815,1002769215217660021804796280898),(817,297140974714950986839901093940),(818,13724936101522781667380),(819,3959660561),(828,132506721845329),(829,9335156008563756302517),(830,9150688575525389566132),(831,1117027414004367540),(832,15167496267),(833,1135043461982617780),(835,37783396461469490047844432),(840,76473745654662473696542925),(845,1121523315976626377),(860,1139547611231387821),(861,14351864145614343323654),(862,563016481592983602),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(870,3350793),(875,3350811),(876,15089828501748160110606),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,846779546028261515),(881,3186983),(883,3350823),(884,3186987),(887,1139547061341593814),(888,282280554095039643588122443794),(891,11695686131284848214050),(892,80273610948675),(893,14942313105852063088706),(894,3187015),(895,563016481593065532),(896,3219821),(897,869297544366366874),(898,1269782),(899,3285347),(900,1044962121573015718),(902,9298276039463033012434),(903,995415378108162204),(904,3318091),(906,3187027),(907,869298093987963025),(908,3318099),(911,102158511920029105136517204),(912,1035908187906162790),(913,1089951383434608754),(914,1080944184179867760),(921,702641815480746012),(922,8892199938323725557814),(923,139102986281117),(924,1116972981198831736),(928,1139516821147582617),(929,15838961803),(930,102266595106962),(934,1026919683100868776),(935,123616834470152191827386402),(952,684627416971264024),(953,1026942225639629000),(969,1085489020191482032),(980,1035930179346415643),(985,20771621605574722358532351492748804162),(986,1121528814205984976),(988,869298642199461942),(990,837768498281513018),(992,864771402066083904),(993,2454431560583041301546289728946210),(995,963869287847886934),(997,981864992377716826),(999,58337312380965099768905774),(1003,65893393987040003142942866),(1005,11326598117525976858630),(1007,50033617985565),(1009,133605831188693),(1011,1135006073687965820),(1013,102266258800666),(1019,1121529913046376658),(1020,1121529913046393045),(1021,1099011914909573333),(1022,1139543212178481356),(1024,1094498968963268755),(1025,132506722107561),(1114,783705507583754289),(1115,8855301942176215605295),(1116,62128917135430),(1117,6980165699),(1118,125359158403281),(1119,1117019159009239136),(1120,1117019161626460249),(1121,69518842983037269615321177),(1122,1117024659184681049),(1123,6107389974),(1124,103366643826715),(1125,133606233923782),(1126,4612231016111619711064),(1127,1094478076094881967),(1128,74962256293719262832951494),(1129,102816082608270),(1130,463901001410535466),(1131,102814672461867),(1132,9335147008512400974026),(1133,7583834159),(1134,8855419025868775497821),(1135,102158438020457321854566470),(1136,6752310054181652938822),(1137,6107389966),(1138,1094477525801844870),(1139,68723839295536),(1140,138555110105300),(1141,8892375605098747134086),(1142,129754184671371),(1143,132502896615563),(1144,102816283074587),(1145,3691192334),(1146,102266796662930),(1147,139104596893867),(1148,139104396050640),(1149,1044962122311065775),(1150,1139547611231568050),(1151,139104396001482),(1152,851266649557827642),(1153,133605831123122),(1154,1121530463808848073),(1155,963850593868234838),(1156,2176963522319282823190),(1157,508963389251969098),(1158,851266649558089786),(1159,1134987379708313724),(1160,80273610948704),(1161,2028448957264014187371642338213922),(1162,1139531664957218976),(1163,1040432131049119914),(1164,16980418780),(1165,819735405792378934),(1166,869298093920985248),(1167,1040432131183337622),(1168,1139536064883155144),(1169,1117010367546597430),(1170,64684652643872754857623598),(1171,869297543963680892),(1172,1085473625686253728),(1173,14315123807345938333762),(1174,247615514018863101733507317766),(1175,16980418748),(1176,1044962120432017583),(1177,133606032556210),(1178,16309330098),(1179,1139516821147631770),(1180,846779546229497995),(1181,103366643826827),(1182,102816149790886),(1183,129755929600175),(1184,1139547611231699122),(1185,133606502359210),(1186,133606166642866),(1187,9298280537558256320614),(1188,1139547611231748312),(1189,9187528005075795230806),(1190,1139543210634641553),(1191,1040432130981970062),(1192,1134992872366907451),(1193,9150666030030670061632),(1194,136354006221005),(1195,544997684231585830),(1196,139104932995241),(1197,119857237196827),(1198,16309330130),(1199,842269899086766219),(1200,74962293209726508034556072),(1201,132505715417264),(1202,15089828501748159987722),(1203,127008761258150),(1204,138553096110173),(1205,13557538989),(1206,1135039063399211180),(1207,4362461201),(1208,74962293209728157436641456),(1209,136352328237229),(1210,126456052433063),(1211,1135011022429847708),(1212,8929287095548503801968),(1213,12550840474),(1214,2028448957264014187361744988487686),(1215,2028404384168011861222355525255174),(1216,15637356660),(1217,66528171720789),(1218,66528238903321),(1219,1139544311555596466),(1220,463901001343385614),(1221,124256223715467),(1222,15167873163),(1223,1085497268072095913),(1224,130300517449788),(1225,1085497266260017296),(1226,15167774859),(1227,139104396001450),(1228,6510166033),(1229,4362559517),(1230,1103503419372044444),(1231,102816149790862),(1232,139102985822269),(1233,139104597450972),(1234,517967838720778295),(1235,1117027414004408500),(1236,139102986403957),(1237,139100838338653),(1238,139104060407989),(1239,103915594293390),(1240,1139544860908855477),(1241,517946946456313882),(1242,1085497268072218825),(1243,1044962122311188519),(1244,56628540227631),(1245,1134992874514653275),(1246,282280555275775397087943393298),(1247,1094477525197996179),(1248,139102986543292),(1249,1139544860908855483),(1250,97314363244624),(1251,8560226104488653357120),(1252,1080959577744744497),(1253,837769598330101899),(1254,7084252354570109820987),(1255,1026942225236975816),(1256,70125667395848190443806784),(1257,74962293209726508034818248),(1258,7084401006900703273116),(1259,136352328163480),(1260,14757656497436332810258),(1261,8486326530506415587462),(1262,106115020226720),(1263,16616688732438838669006218255830958086),(1264,74960522106096258303393944),(1265,8965662612559271223334),(1266,1094477526070509718),(1267,1094477526070542490),(1268,1139544311555612853),(1269,76473745663678469782593736),(1270,9187564043226314031257),(1271,623997044361412295409798979800),(1272,123617277192009961460531234),(1273,136905573990569),(1274,842273746773524627),(1275,16442663000),(1276,5838684185),(1277,1094498968359362743),(1278,68727597850712),(1279,563003285842837578),(1280,66526963753040),(1281,127007620407462),(1282,134156727935186),(1283,47832715468825),(1284,139104597278893),(1285,9335169527061703000269),(1286,8389140509),(1287,517963990832963606),(1288,134698295427160),(1289,1085497268139204777),(1290,1121528813870252208),(1291,50583642390587),(1292,73146948904729977818603690),(1293,1085481867526471745),(1294,134702725243050),(1295,213009),(1296,3959660566),(1297,544997684231807001),(1298,515043509127709532471063355532),(1299,563003285842771994),(1300,385050),(1301,139103389311181),(1302,1099011914909311159),(1303,1139547611231781084),(1304,1171478),(1305,62129655578721),(1306,563013732344275035),(1307,14026547292),(1308,544997684567400545),(1309,12012937238),(1310,851278747542053002),(1311,16309174453),(1312,68725987041368),(1313,517963990832963654),(1314,180241),(1315,127558852821161),(1316,1094477525802115206),(1317,69521204589670402100478086),(1318,1094477526070411403),(1319,48384350666807),(1320,130299712045153),(1321,1117010367009726510),(1322,869289846577012881),(1323,5838921754),(1324,10402586679),(1325,1085494518957400233),(1326,62128917282904),(1327,6510280777),(1328,56630755123282),(1329,68725987016733),(1330,53332152991769),(1331,14831853656),(1332,8965964399367460831366),(1333,1139547609687883957),(1334,136904701657257),(1335,1094502268303753416),(1336,119303521927248),(1337,62129655521328),(1338,1044962122311065769),(1339,7584096348),(1340,50031738896426),(1341,1121529911972421813),(1342,139102986518701),(1343,1121529913046130869),(1344,1044962122311319752),(1345,1094478076094898330),(1346,1121530463808970968),(1347,68727060832347),(1348,972895731106103367),(1349,68725987041360),(1350,14563418204),(1351,14832836705),(1352,5838921778),(1353,14026547288),(1354,3691397145),(1355,972895731105456151),(1356,129757540466892),(1357,2535600817311215543840439949131810),(1358,111611974123661),(1359,414381199000559645),(1360,14831853648),(1361,129757540491469),(1362,13355319310),(1363,57128644878783260614418486),(1364,1237039),(1365,846779546028163211),(1366,76171477315273469722001586),(1367,123616539322239865447612450),(1368,11878801468),(1369,1450049),(1370,132506990542913),(1371,12507189738243388162054),(1372,810743601982406702),(1373,73448811145479500027363354),(1374,62127373164558),(1375,7583907857),(1376,139102986395821),(1377,1139540462862344379),(1378,5838921742),(1379,94011465785358),(1380,1085494518957547718),(1381,130300517449820),(1382,3691200537),(1383,102816284008602),(1384,66498779238544706291056793),(1385,1121528813869989969),(1386,1139544860908806301),(1387,1135039062661112010),(1388,9298253519815964197066),(1389,792729753094414482),(1390,66528037625944),(1391,1085497266528592017),(1392,1139543212044271820),(1393,277331515718236839119298248748),(1394,2271889873848535090615370251567138),(1395,2535581007851665260734022372622370),(1396,1085473625619144864),(1397,56630687957006),(1398,563016480385097753),(1399,133606166577322),(1400,132506721845421),(1401,68725584314397),(1402,1121528814205984944),(1403,869290946491195534),(1404,106115489857585),(1405,1135024766727962710),(1406,12027736550504988753992),(1407,1139541013155184840),(1408,6241755206),(1409,1139536064882999453),(1410,9335115476166841434269),(1411,9150404769024406110233),(1412,132506990485680),(1413,132506990485703),(1414,124256626532491),(1415,96768768483467),(1416,66528239034409),(1417,1548353),(1418,15089733908562725429258),(1419,9003105580542421852186),(1420,1085473625686147217),(1421,6107389969),(1422,133606502359242),(1423,132502896386187),(1424,1085495067505336465),(1425,76171477315283916290687186),(1426,1139544311555875029),(1427,7584096344),(1428,132506319544525),(1429,123615616849935886723506194),(1430,1486237360424845382),(1431,8275530163993799778707588111867970),(1432,15089733922307694616582),(1433,1139516821147566234),(1434,139104395952316),(1435,1121521666105204940),(1436,1094504467327066330),(1437,1089975025887764626),(1438,8929066404872709161106),(1439,139104395927753),(1440,1139544311555645621),(1441,846779545692643467),(1442,103366643654795),(1443,63475173277808086433841299),(1444,563012080190840873),(1445,8389140533),(1446,20771641885506027784754795814830178338),(1447,131953609867318),(1448,103366643785882),(1449,106115422855322),(1450,1139543212379734217),(1451,139102985822273),(1452,1139531660124684353),(1453,68725986951197),(1454,247615211787430718275924312130),(1455,117269494144196338226946082),(1456,14942272563556993163270),(1457,8560329705972183711912),(1458,8929061901822569136274),(1459,1139547609687875765),(1460,63227757641747),(1461,9187564044325960188108),(1462,14563418192),(1463,8117553791807177547798),(1464,116004383023126),(1465,14563549281),(1466,8929070911221921120426),(1467,76171514204266814009647305),(1468,53332421574685),(1469,284757342196298330348913704994),(1470,102815948316826),(1471,972895730300797011),(1472,842273747780214938),(1473,4362559541),(1474,122105197422654854925770786),(1475,102816485294234),(1476,70427603630808318149271692),(1477,1139531114798727325),(1478,792729752825897095),(1479,103366643802266),(1480,1121529913046163637),(1481,1085463729074946190),(1482,1139544860908757171),(1483,5838675982),(1484,1044962122311000233),(1485,1094478076094881962),(1486,1017933376177651850),(1487,124259445063818),(1488,1049465169229701254),(1489,1040428282691272873),(1490,103366643761299),(1491,1085497266528559277),(1492,106114416058422),(1493,6107144206),(1494,522480785270726711),(1495,8929066404873044705419),(1496,114912589840528),(1497,9298023808193931911324),(1498,98416425255046),(1499,8966135548799832473746),(1500,463924093771964433),(1501,64684099083895969310842941),(1502,788210208669253766),(1503,8523413684433464967302),(1504,69823804979450584575099014),(1505,63225878470694),(1506,1139540460714762419),(1507,29922832695026112912244742),(1508,9298240001317547622554),(1509,127008760782983),(1510,128100688822320),(1511,1035927976296177703),(1512,1121528813870399654),(1514,9335174031210079281335),(1515,139104597008557),(1516,15168282794),(1517,100065759461390),(1518,385046),(1519,3691372569),(1520,100065759461423),(1521,8043645175991806656576),(1522,62126769537071),(1523,5838921775),(1524,11677655095),(1525,1080966175620202523),(1526,132506319167658),(1527,1425559),(1528,62128917135374),(1529,1425430),(1530,56630687907854),(1531,1080963973643952178),(1532,963875880957558831),(1533,8929021365024385925136),(1534,8929034874177625145458),(1535,8412584591307564245127),(1536,68915892971992665942253714),(1537,8412526042313250930856),(1538,846779546095444138),(1539,846779546095444141),(1540,1139547061408456877),(1541,9335169527061367193780),(1542,864790096045736000),(1543,124256693625002),(1544,8892118868581959295122),(1545,824256600088977543),(1546,1135043461848514738),(1547,6510313489),(1548,102816283992218),(1549,136352328212647),(1550,1040455773099180166),(1551,133606166544550),(1552,1035945574924869696),(1553,133606233923750),(1554,76473745672655979001831570),(1555,12550840490),(1556,96768768688297),(1557,11745444009),(1558,76473487157030168680571050),(1559,96218878623886),(1560,139103389049005),(1561,139103388950701),(1562,842269349196808334),(1563,9150287705671201398812),(1564,9150566928848098377817),(1565,837755298839748666),(1566,139104396050608),(1567,968374537145409671),(1568,6510280721),(1569,1135026963334570077),(1570,9298248963432396005392),(1571,1139547611231781052),(1572,12550840495),(1573,1017933375103950986),(1574,124258371461295),(1575,68915893012529460567990442),(1576,127008962789590),(1577,12550791337),(1578,1040455770549117063),(1579,792729753027223687),(1580,1139547610761617589),(1581,9335079436924461883563),(1582,132506319184045),(1583,130303873360038),(1584,134705611301043),(1585,65289410570967669760229521),(1586,139104597450940),(1587,8892357580805304320145),(1588,1139544860908757149),(1589,1121523315976298665),(1590,1085497817962438868),(1591,9335151509361906786461),(1592,414381198463688733),(1593,1117024664621293736),(1594,117657945710681),(1595,136353804386393),(1596,9298276039463032750258),(1597,139104395591849),(1598,1089954680358510679),(1599,96768768655499),(1600,121503618965521),(1601,128104850071694),(1602,136904567341208),(1603,6936818041062713122950),(1604,16617053857906804222925970537476907014),(1605,35738087718941),(1606,73146875099735434166681735),(1607,563013731270271005),(1608,1134986279256858705),(1609,702640713217220636),(1610,68915892985501815422681256),(1611,8375691104809345474732),(1612,96768767614991),(1613,27381350499),(1614,119860794843274),(1615,125909249769676),(1616,15369781466),(1617,1876186),(1618,869295345074798638),(1619,16175112368),(1620,614091105974070521880817033383),(1621,792729752087707787),(1622,96768768712870),(1623,1062973769357050028),(1624,8966180596340978229422),(1625,139104932995265),(1626,79172421288017),(1627,1135039062660710570),(1628,9150675058121249792105),(1629,564555066033151200969620537478),(1630,8412584591307564245134),(1631,9150611980242568675448),(1632,1116991675178483832),(1633,9298249001915302977622),(1634,9298023757610624966720),(1635,103366643810479),(1636,981870491076845706),(1637,1049431082355728518),(1638,68915893012529460567990440),(1639,846779546229465235),(1640,1085495068780265643),(1641,9298276039463032807607),(1642,1139543211641372845),(1643,76473708765689468830515373),(1644,1067456478330634413),(1645,1135043461781430389),(1646,76171477310752275358351477),(1647,124806650757288),(1648,8412557571359201657000),(1649,68915413320611904489603206),(1650,9298249016208954138736),(1651,8043694750228364476572),(1652,66528239034471),(1653,123615100178949695544115210),(1654,65893393987040002136301714),(1655,102815948316811),(1656,1085463728873414798),(1657,68915671624569631903293594),(1658,788223404419457159),(1659,1094478076094898346),(1660,76473450488739594816061526),(1661,9335169500120043937965),(1662,842270998598623371),(1663,824254950485901447),(1664,851276548451647627),(1665,846779546565165203),(1666,1017916331868340363),(1667,1135039062660751530),(1668,1040437629345456297),(1669,8080516174183870578843),(1670,56631426211878),(1671,68727060832285),(1672,63225878470678),(1673,1022419931495760042),(1674,1121521114738426024),(1675,136904432951468),(1676,136904432869548),(1677,1139513522210095258),(1678,810742502202212376),(1679,846779546028318867),(1680,8412526040113959207050),(1681,564557786411420262863350186122),(1682,76171477315255875388407976),(1683,9335137996364001443984),(1684,7896026202250471235639),(1685,119857236893723),(1686,119857236893710),(1687,75264524642109965081100456),(1688,8892141388229699272872),(1689,16175112385),(1690,8892357580805304287377),(1691,1139543212446720169),(1692,1139516821147631786),(1693,69519950035413760782459014),(1694,1139544861982597307),(1695,1121531013564825776),(1696,117659959230487),(1697,66526963793945),(1698,837753101695549498),(1699,1089954680828477532),(1700,98967590600800),(1701,544755279439118145865691332752),(1702,837755298705260571),(1703,963872585039691799),(1704,8486186851289478258711),(1705,564555065922452710034360025104),(1706,1035926881885814886),(1707,8929251051358054056050),(1708,463901001410535438),(1709,69520097465186833368743983),(1710,9150620988537844391975),(1711,35738154819601),(1712,4966629423),(1713,56630687907887),(1714,5838921766),(1715,53332421509149),(1716,1139544308938367149),(1718,1135039063398908045),(1719,968367938397724810),(1720,122406174417886808991981574),(1721,120402966142999),(1722,85770296361025),(1723,102261024579598),(1725,32989308665885),(1726,16711983320),(1727,869298093920878737),(1728,6936818045462236225706),(1729,1099011913835569335),(1730,869298093786661009),(1731,1067480117562171565),(1732,3154329617),(1733,122408351372412926619615298),(1734,112736502093620529255030818),(1735,9335097454070139322454),(1736,123315045737123898500644930),(1737,124259512172683),(1738,8120967241),(1739,7895990152011029422129),(1740,846779546430816403),(1741,10847144907794660253719),(1742,74962256293718159898493070),(1743,3221610538),(1744,8080637786215270105174),(1745,9298249001915302871126),(1746,64684431138816591129526358),(1747,8966144560948567441608),(1749,1117014217985294433),(1750,1040455773099180175),(1751,20771215915288153484462596383238602758),(1752,7895909093815544946774),(1754,117570471193471488425607174),(1755,72846193342493848220860592),(1756,1080981564823371862),(1757,963856087936098331),(1758,8892294512816187367510),(1759,50031806079026),(1760,76472454166387487000559702),(1761,1035927981732978822),(1762,91812912316438),(1763,7896075757243361075286),(1764,7896075755043331186774),(1765,96768768655375),(1766,7896075754493575372886),(1767,1117010365533593716),(1768,563012082338586641),(1769,117657408552986),(1770,7895769475629287972881),(1771,117570471175457089647689738),(1772,68723436568605),(1773,9335016375532414804054),(1774,1139543212379472041),(1775,76473450448192904250106013),(1776,626471111014238525035218534486),(1777,117660630523990),(1778,16443580537),(1779,963856087936147515),(1780,139104395796656),(1781,117660629778492),(1782,76473450484243694521901232),(1783,117660630622294),(1784,8892294519963012218896),(1785,1049465169229701263),(1786,14831984737),(1787,9597313083),(1788,1135043461848555698),(1789,274752016553828374),(1790,30239925592105),(1791,963875879145406512),(1792,963875885252526140),(1793,9187442417995204468822),(1794,1139531664621674667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082559,get4 s2082559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25447983370ef9 0x99c184818297a7 0xa245e987f09ad7 0x36d25e9c80b15f6) (w 0x2f4c1bc4d79827a 0x2f4e07c8dd686f3 0x1a9a6d4c4fb0ae9 0x326c2de4db38a8e)) (q (w 0x16f615f89df0d8e 0xf6a64dc5850a69 0x326c4324db58c1a 0x18fc25786429baf) (w 0x1b7c39f81c7095f 0x21a2703c6c30d92 0x2244ef4e099936 0x98400d827f1c17))) (q (q (w 0xc2c187834904ce 0x383e1b681d31c1b 0x1f14430884d1c19 0x37942d54e0d86da) (w 0x31da6f2c5850c9e 0x16cc581868f05c6 0x16146f285ab12ce 0xdbc3cf836910c6)) (q (w 0x21ac41c88231bd6 0x219470681c906f2 0x1fc441c8deb1c1e 0x1f14411880b0512) (w 0x51a171c84d10c2 0x32424886c50436 0x1c6431f86430cb2 0x1b0c36f81c7028f)))) (q (q (q (w 0x2f0c6fe81d10366 0xb8c43482c1061a 0x1f14430884d1c1e 0xdb414487f11016) (w 0x20e44118deb06d6 0x236c43342e390d6 0x383662386010e33 0x3834707cbc310d1)) (q (w 0x202706c36903a6 0x12fc2b185610b0a 0x381a708c8650cd2 0x21a41608bc30396) (w 0x1f144308e0d1c22 0xdac1b683690d32 0xb8c342836f0f3e 0x202c41188391bd6))) (q (q (w 0xb8e1bc82890fe2 0xd54133817b061d 0x363a708c1d31c1b 0x168413b85b30b6a) (w 0xc3c00d802304ca 0x384410d82190b7a 0x74c3e28861109a 0x37022dec9b90582)) (q (w 0x128c6d04d8f8736 0x14b44b3885d03d2 0x182420d83db0f8e 0xd3c4a18aef17b2) (w 0x240c2408e0d042e 0x218c15c89870ca6 0xd3e2de88650b0a 0xc2a4c3cbd30d85))))) (q (q (q (q (w 0xae46f2434f869e 0x219a6d0c1c910ca 0x265c2fb85b30c42 0x9642c289430b56) (w 0x36841a88621842e 0x16f4432834f0392 0x71c32d863e869f 0x1b126e0c7270366)) (q (w 0x2f0c0e88dc1027a 0xd446fe821b0432 0xd3c43482c11366 0x1f14430884d0b7a) (w 0xa243f8880b1046 0x34d21a7c86b06f2 0x18043188b090ab2 0x9f413d88670eb2))) (q (q (w 0x219a13dc27710c6 0x9f62d985b51a6e 0x9f44338d8f1bc1 0x1cec332427d8b6a) (w 0x1a3c2c084f50e0e 0x30f22dec59f0d16 0x16d413e8867054a 0x9dc132427d8b66)) (q (w 0x382c04787f08e77 0x2134133826104f6 0x202c41187c510c2 0x9ee1bc82890fe2) (w 0xcd46c786b90f8d 0x202c0e98e0f065e 0x34d61cf8d168d73 0xde417186b91bad)))) (q (q (q (w 0xd3c41182890fe2 0x1acc3048d169a6f 0x15fc31f86551a6a 0x16ac2fb8bcc9a2f) (w 0x72412c8d170bde 0xb041a882171786 0x1ae44328d3710d2 0xa243f8880b1046)) (q (w 0xde41a78cb310ce 0x23c6b8425985c6 0x74c15d85bc869f 0x8ec10c82608577) (w 0x1a6413e82ba86a3 0xc2c42f886b0c6e 0xcd43e3427d83a6 0xb8215dc609065e))) (q (q (w 0xaec62345bd81be 0xb8c1bc882304fa 0x1fc4405825906d2 0x208c0e98e0f0512) (w 0x9f614487f11016 0x277c42e80530a59 0x1204345820304f6 0x161432786530caa)) (q (w 0xae43e28861109a 0x202c187801b04c2 0x208c14487f104ce 0x21ac1a8834b0692) (w 0x9f44328bc310d2 0x202c14487f104b2 0x9ee405830b1046 0x24841ed866f0d69)))))) (q (q (q (q (q (w 0x259c0a2885d1456 0xda41ab88630b0a 0x21946d0862110ca 0x50436242bb8392) (w 0x314131823b1b82 0x1f14430884d02f6 0xd5c6fd82c106ae 0x1b221a4c8690582)) (q (w 0x71c32087290cb6 0x60c6e081470192 0xd3412f8dc10d8a 0xb041a4821b0432) (w 0x7440e582bb10d2 0x2184426886b04f6 0x1fc440588230f8a 0x9f412c83790512))) (q (q (w 0x202c1608e08828f 0x51c64d837884bf 0x350213dc27d10ca 0x202c1ab8dfb066e) (w 0x344215dc86504be 0x71c39486c70192 0x381c179863f0c82 0x72c15d821b0432)) (q (w 0x9ec434830b03a2 0x1f14430884d04be 0x96434c880b1046 0x1fc413e868510ca) (w 0xb8c1bc81470512 0x86e3008630828f 0x261a12cc4bd1b6d 0x51455d425f8432)))) (q (q (q (w 0x161460e427b8a8e 0x5140af827a84fb 0xc7c19487c684f7 0xaee11285f08513) (w 0xb8e36e871d0a05 0xd26120824d0be1 0x18c4319861116d5 0x140e23a8c6686a3)) (q (w 0xa9c3e3462186a2 0xbf435946b9855a 0x1c7614d8c7a8dbb 0x261e1128ca904dd) (w 0xc0436e4a2b852a 0x180451587c70dbb 0x219c0a3871d10c6 0x2dae58484049457))) (q (q (w 0x2f360de83a70809 0x379a515ca2b15f5 0x18b4584869318de 0xc7c1448dbd19f2) (w 0x5f2633c1471046 0x319c4334c6f81da 0x28ae57d88391456 0xc74633c3270f8d)) (q (w 0xc746d586b499f3 0x217c0a3830105fa 0xdac3648b2e9a2f 0xecc347828b050e) (w 0x213443285b5076e 0x217c41187c510c2 0x2c9a597c86b0d32 0x345c3e3832718ee))))) (q (q (q (q (w 0x2cbc0f6826f044a 0x2cbe0a38ab310be 0x20e268bc105120d 0x1fc45158afb165e) (w 0x10f447684289457 0x311c51782490a62 0x2cbe30482250be2 0x7b469acab304dd)) (q (w 0x8942f78b2f0b0e 0x28ac0a382890c12 0x28ae57d88390fe2 0x218c55989711879) (w 0x92466b49718c02 0x1b741058cb10f8e 0x2c4c2024b2f8c02 0x25c4597821b1612))) (q (q (w 0x25c612b88630c02 0x1c6253ac21314e9 0xda41da497192e2 0x32c655086b6965f) (w 0x28ac57d89711071 0x27a62c289e892e3 0x28a24dac4771369 0x150435a4d37826e)) (q (w 0x1a3c25986649ae3 0x11dc31946658d16 0x2cbc6234da18b96 0x9046ef4db78c02) (w 0xda41b782350f3e 0x265c2f683b500d6 0x208c4318db70b0e 0x359c3cf406b8c02)))) (q (q (q (w 0x101430f8ddb10ba 0x1d6422f84750bae 0xa0410d8c3d1612 0x218c300806b04ee) (w 0x924144406b84ae 0x23e461e845f1962 0x51c03585c90c02 0x90c4a1406b90be)) (q (w 0x25c403587188c3f 0x1ae515883915f6 0xf6a4b8c9b51609 0x846bc49b595a2) (w 0x254133817f0302 0x2b461f0859c9457 0x238a582c2130c59 0x195c3d84db7812a))) (q (q (w 0x2f8c4254dd78f5a 0x1f6e3ed82ca97c7 0x376e459854710f5 0x15c26f0c0851589) (w 0x54c2b84de58992 0xed446b82629bcf 0x381e098817e91af 0x2032704c0831589)) (q (w 0x8846704e0b9482 0x8b45a14e0d99e6 0x383e07681809687 0x38465628c991ac9) (w 0xae4709cb1306c5 0x40452b830d0262 0x294a70ac7550ea2 0x1fc5598083133e))))))) (q (q (q (q (q (q (w 0x13246208923158a 0x21242778c4094a7 0x1a32529ce1514a6 0x27941108e1599ba) (w 0xc4c7094e1784de 0x385e5598de71c2e 0x385c70cc96f0039 0xe4c6c04e178322)) (q (w 0xc6270dcc030442 0x44005800f033a 0x13bc70b4e1d99c2 0x379c6794e178992) (w 0x9140bb4e1f8442 0x3862711ccf31c43 0x385c44d8cc11c3e 0x387a70bc1910992))) (q (q (w 0xe4c7114e199082 0x740418e071c47 0x385c4208c0d1c32 0x385270bc4c90322) (w 0x330466f84ef19a6 0x48c0908e169c2b 0x385e529831d064e 0x64471181531bc9)) (q (w 0xc7470b87611c3a 0x4840918a53064e 0x385e04b891a94a7 0x1e5a70cca630f2d) (w 0x90c1d64e23941a 0x267a712c36306ce 0x29dc4554e2780fe 0x1e6c2778a629c53)))) (q (q (q (w 0x3862715c84b1092 0x1b540a44e1989de 0x32c52086c18d82 0x1e743c881d10112) (w 0x3594186818102fa 0x13bc70c810114c6 0x38665f3881c8dab 0x15e2716cbe71035)) (q (w 0x4c45144e2f92d2 0x38ce3628b849c63 0x94471ac24706c9 0x38e60988c6e9c6f) (w 0x1e5c3ca8ab31c21 0x13bc53183470daa 0xecc1b48b508dab 0x22c2328dae8f2b))) (q (q (w 0x3fc07d85790afa 0x1e54098817d02fe 0x1b54193831d1c3a 0x1e743d287910f4e) (w 0x1b5671584ef14c6 0xae43cac97b1c49 0x4040be830d0262 0xa9c71b86309b5f)) (q (w 0x15f422f8469115a 0x1b1c045817e9c23 0x153c2a9846500fa 0x3fc07d85790afa) (w 0x3874708813102fa 0x36bc40e8327063a 0x227444f87e50f62 0x1b5627786d510b6))))) (q (q (q (q (w 0x36be4598a0d0f5d 0x384609086d51092 0x384a529ca53030a 0x203c6f381011476) (w 0x1fd251dc83d0992 0xc746a48e1f12de 0x20f42648a3b064e 0x644529875d1102)) (q (w 0x35d66ba883c8feb 0x1fd40c28de79116 0x175c40b47f594a6 0x1b5c38d4a538a32) (w 0x52606684950292 0x135a36bc46b0ea1 0x7270fc3bf0786 0x9cc00e4e2b845e))) (q (q (w 0x9dc03f81c904ba 0x66406587da84bb 0x38f611485189c77 0x1d4440680a51515) (w 0x5f408083b702fe 0x1ea052c1530262 0x91402e874d07ae 0x384c589836502ee)) (q (w 0x38841b240a5814a 0xce409180a49c27 0x2960c287f50662 0x1daa1c2c6f70709) (w 0x29440e81851bc2 0x1bde1148cf2814b 0x1fd2710c3270016 0x2960528e3f8656)))) (q (q (q (w 0x17c2720c58517b1 0x191c2fa4e438c16 0x4c452b8e229c8b 0x296440e4e47814a) (w 0x9442f74a599c8e 0x33d61178cf49c8f 0x388c724c2b91521 0x2943fa83311c4a)) (q (w 0xbdc5c74e4b94b2 0x9441248af49c9b 0xf7c27684d49c9f 0xcc47248e2487bf) (w 0x29452c8e4b103a 0x28a400e40a58fea 0x392e153862094b3 0x2963fa832b0149))) (q (q (w 0x201a3fac2291c85 0x390e0c287551bc2 0x24423084e912f9 0x15ec2bc81350266) (w 0x20fc1ef817d0302 0x1e6c2aa88370f7e 0x201c72181011096 0x1d72052ce3f014a)) (q (w 0x203c0808133948a 0x389a721c0a5026b 0x741da818104ee 0x222c3d1838317ce) (w 0x203c72181850202 0x29671f80a5107a 0x2d6a71fc6eb043d 0x60408087970dae)))))) (q (q (q (q (q (w 0x386600e80951c32 0x305c2bc84ef0ed1 0x1ebc6498a009c87 0x22cc6488a009ca3) (w 0x390e7218e510aaa 0x394619b818b030e 0x1d92729c6d70af5 0x116a72ac46b08d2)) (q (w 0x15f40c08e57899e 0x396e72880a49cb3 0x168c20d821702b1 0x74c1f18d6304ce) (w 0x62c72d813482b3 0x4c450f4e5b814a 0x2941918e5a9cbb 0x20c1408262814b))) (q (q (w 0x397e2e885ae9cb7 0x39860b6816906c5 0x38f61b28e491c79 0x2940c8816d02d2) (w 0x201a731c3390662 0x2072732ce491c46 0x398c0c28e651522 0x14cc2b54e638572)) (q (w 0xcc47318e611c4a 0x248c2bc4e63814a 0x2942a084c91522 0x1e52731ce630572) (w 0x1e56730856b0a66 0xcac731c0a51cc6 0xb341148cc09ccb 0x39a627785789ccf)))) (q (q (q (w 0x5b41b285411cce 0x399419380a502d2 0x38440c84e639cc6 0x2943ca8e651cc6) (w 0x28ec6f34e119ca2 0x2d144884a3b9c22 0x5b40b488811c42 0x28ec16c82cd1bce)) (q (w 0x2943ca80a51c22 0x62c1918134814b 0x9c2052ce11014a 0x1e5611081358526) (w 0x2f7251dc07907b5 0x388600e8e119a82 0x3842731cb27102d 0x13c42be4e658992))) (q (q (w 0x3994629801c9ccf 0x399605282f50676 0x2fb2735c7c90d81 0x1bdc3a64e6d8452) (w 0xb342b881530652 0x132473284f10f0a 0x9fc0ee46f7814a 0x1546b1826304ce)) (q (w 0x1f436086e700ae 0x15342a8846502fe 0x3fc07d85790afa 0x386a373cbdd012a) (w 0x1e2415086330bae 0x742be845f08d2 0x1e0c3bd87790dce 0xb3418383470ede))))) (q (q (q (q (w 0x1bdc0b18c851cca 0x15c428e80a50326 0x3d45f94e1b8992 0x39bc1948e0c9cdf) (w 0x39942b881531c36 0x321626480a5190a 0x10cc2ab848509a5 0x3d41ef85790afa)) (q (w 0x216c26485710a3a 0x22c4052878f113a 0x1bdc6428e6505b6 0x3d45ee46f782c6) (w 0x29437b818e990b 0x1e3c37387788def 0x39bc3b787830ef6 0x31dc2b8851d003a))) (q (q (w 0x386e0c781630992 0x39c614c81df04e5 0xb6c3c689fd0f15 0x3d45188e709ce7) (w 0x39d616d88971c1a 0x24f273bc9fd1135 0x383414c8e7983be 0x39ce7398e751cee)) (q (w 0x39c463f8099121d 0x227c706829903be 0x15c40a98e7305b2 0x132463b8193031e) (w 0x399418386f71c36 0x9ca37bc347014a 0x3482487c1df0416 0x12fc1724d21801e)))) (q (q (q (w 0xe5c0a5816916ce 0x5dc303807a9c1b 0xb94123800d01ca 0x1d3270dc4bf0d6e) (w 0x39966be83310672 0x56a739c9f319bd 0x352273ac011001e 0x24aa73bc3950722)) (q (w 0x12ac216808917a6 0xffc294852b1756 0x15240be857b0af2 0x23c6444e7b8272) (w 0x2eac24784ab085a 0x15e41ff85290a56 0x23e09c85490af6 0x322608186bf0da1))) (q (q (w 0x39f615382ad0e99 0x1d9273fc6011155 0xc7470e4e818c02 0xe5466c4e83864e) (w 0xe4418086b299b3 0x3a1e4ae88969d0b 0x1d72744c9f70d65 0x3a360c28e8b92de)) (q (w 0x386c1b14e8f803a 0xe5c0a98b671c37 0x3a460c88b8b0ac2 0x28660e082471431) (w 0x1824303850f1cc9 0x143a749c0a50b2a 0x14bc2ae8e6512ba 0x15766238a2f072a)))))))) (q (q (q (q (q (q (q (w 0x39925a8c39516a1 0xb940aa8b510256 0x15c47498c590aba 0x3482095c0a50992) (w 0x14cc5b3855d8672 0x13242b8836106c6 0x205a749ccd90b2a 0xda45f28e9597ce)) (q (w 0x29400e86011d26 0x14cc1b14e938256 0xab43164e978d6e 0x225c6ab4e998bae) (w 0x337c69085ee9d37 0x17b429889189d3b 0x3a5474c8cdf1d3a 0x3a5c1b4839517ca))) (q (q (w 0x3a440958e9318b2 0x29400e84c90ae2 0x25456288068257 0x4ae00e812b17cb) (w 0x38d262ccbe7101d 0x2dac1a84e35872a 0xd9424982410cea 0x33525b5c3951c6a)) (q (w 0x3a562998e93872a 0x17a429f4e9f96d6 0x1ad41b186b70b06 0x2e2c2b0839702a6) (w 0x2e2e277868c8bd3 0x2c4c35a4ea19c5a 0x14cc5ab8ea09d47 0x2a4446d881696af)))) (q (q (q (w 0x2d5c58983630572 0x1a344d5857896af 0x743008b569357 0x13bc5898e8896af) (w 0x2f9400e8b571c5a 0x4ac6f28c59003a 0x29ca095c01d014a 0xcac0954a738506)) (q (w 0xb6c71a8c0a96af 0x2f9649783630e9a 0xf5c1ec85691231 0x38741ca8be49c6b) (w 0x2b02744c327063a 0x2f9470e8ea18a66 0xecc6064ea5925e 0xc747528369072a))) (q (q (w 0x2d5c6f28121064e 0xb92090c0a50256 0xd845d28ce71c8a 0x2d5e718801c8257) (w 0x37963b585470eb5 0x1eac722c0951755 0x2eac3cd4ea590ee 0x3aa641d80951d4f)) (q (w 0x3aae141862110cd 0x11ea756ce550af5 0x3ab458486310886 0xd94120824502ee) (w 0x3abe1c98b571c6e 0x3ac60bf81311c25 0x2541c98eaf0a82 0x3a2c41e4eaf803a))))) (q (q (q (q (w 0x48c00e8eaf1d67 0x28343cf4eaf8322 0x3ade41c886d1d6b 0x3ae63d583831159) (w 0x3aee05c806102b5 0x18c41238253174a 0xda413b845f1d72 0xecc46d83b70af6)) (q (w 0x1e6c73d88069d7b 0x20fc3df88371076 0x122a75ecebd1d7f 0xedc2bd8eb904ee) (w 0x21da245c3b311b6 0x122a760c7ab0272 0x3adc2b78ebd1c6e 0x15bc4b48ea9003a))) (q (q (w 0x6146f3801d1d6e 0x4a609081291d5e 0x18c2757ca8b10ed 0x2b2e2bd845f1596) (w 0x3af63a68d2106cd 0x1d54761c547182d 0xd9a762c84b1076 0x1d34690836102ce)) (q (w 0x14346be83310672 0x1d620b3c1290ae2 0x3b2641c8ec792de 0x4840b38ecb8ade) (w 0x38920b3c191003a 0xcc419c8e750e9a 0x3b362b8850d1afa 0x3b342b783311c05)))) (q (q (q (w 0x4840948167030a 0x59e37d8b848253 0xecc1db84f506fe 0x1d7c3b4875b1482) (w 0x119423087570e96 0x1daa701c57b08d6 0x3792701ce0312de 0x3b147018ecd92de)) (q (w 0x1e82701cecb1d66 0x39ec3d74eb3941a 0x3b1642c88990fc2 0x1e743d2879102cd) (w 0xdfc27a84fb08c2 0xecc5208a8b0706 0x388c7598ec5076e 0x21f45d587b082cf))) (q (q (w 0x15bc75f809502ce 0x380c0c28de71d6e 0x4a600e81210252 0x59e0948e910ae1) (w 0x9dc0e98a150ec5 0xd9410b826304ce 0x15ec22f817f0262 0x394c00e8ead12de)) (q (w 0x1d52701c01d012a 0x380e7018e23982e 0x386e1cb8e1b06c9 0x33642aec55d06c1) (w 0x150435b8e1b1c1a 0x35f40c883971c06 0x4a40b3850d0662 0x17343848d2682cf)))))) (q (q (q (q (q (w 0x74c3b18ddf0e9a 0xbac176830b0392 0x9fc098838506c6 0xecc0bf827704f2) (w 0x25bc3a5875f076e 0x58c34c83471ca6 0x3ab47118397125e 0x17a42b88095003a)) (q (w 0x21c42ab4709803a 0x25bc46d8e809a4f 0x1162701c5410d6e 0x11ac0bf8e0d8a46) (w 0x1c24701883b0eaa 0x64404a83970bd2 0x59e0948167003a 0x59c41e8e8b0039))) (q (q (w 0xce474f87c682cf 0x5fa384c8630662 0xed453b8e0382ca 0x219c70dc283012a) (w 0x20e42b8879f0e12 0x8a409586b28e13 0x39942ae412b8c12 0x15a22aec50d0662)) (q (w 0x1572711c63108ea 0xcc42b78e350256 0x348473a83668abb 0x39964ad817e9ca7) (w 0x183c1538ded1d25 0x37b66f686b69ceb 0xedc13b8e918c02 0x744318e1b10ce)))) (q (q (q (w 0x154c2a7807c9c37 0x1e7c5898e1a8a9f 0x386e42f88390ae2 0x3a7e4068bab0f2d) (w 0x183c74984c11c45 0x11d44ce4e238926 0x180410d86b70d66 0x15bc1db8277133b)) (q (w 0x388e1538e229d67 0x99a75fcbab10f5 0x3a920cbc197032a 0x742b788db1d66) (w 0xdf61be86c89d4b 0x742b78ea51d51 0x3ace75f87ae9d4b 0xecc7544ebf812a))) (q (q (w 0x742b78ea506d2 0x59c0c28e1b1d4b 0xcac094c1210252 0x484764801c82cf) (w 0x3b26506886c9d8b 0x219c13b88631d21 0x319a748c01d0506 0x219c73a8e910722)) (q (w 0x7443183b70506 0xed404a8e0298cf 0x15c46338ec89c07 0x20e476281850f3e) (w 0x37e2090c1210252 0x25bc3b44c6785b6 0x85c0e482669bf3 0x2b2a748ccf713ca))))) (q (q (q (q (w 0xecc1b48e91188a 0x9dc4e482810ed6 0x7404a810d076e 0x37e400e856f1d9a) (w 0x2b2e00e8e8b003a 0x1a2a622c10d1d21 0x18cc36485b30cb6 0x13ec22f846100fa)) (q (w 0x1d9c2bc857b09ea 0x9fc3ab874b0ebe 0xedc13b82790502 0x7404a8c451d5a) (w 0x387430789c89d17 0x1adc193831d076e 0x24bc0868e8b0a82 0x2b2c6fc8e8f072e))) (q (q (w 0x4840c881670252 0x2a2c41d4acb803a 0x3a0a745c56f1bf3 0x2a942724e8f99b2) (w 0x1adc35a8e8f0b06 0x15ec2be854109ce 0x11ac745884b1202 0x2b2c420883d0eaa)) (q (w 0x741a38191012a 0x4a4090810d02ce 0x2a965898c448b07 0x2b2e3d08a0d10f9) (w 0x375c35185f70915 0x22c2245c3b30706 0x22743f287b1011e 0x23e565848b10b6)))) (q (q (q (w 0x222c3d183830dfd 0x3acc552808f110e 0x23e2b78969012a 0x3a0a245cebf0039) (w 0x21dc4ce8aa5872a 0x38d41db82770506 0x85c0108266933b 0x3140a183650d8e)) (q (w 0x11840bf807d0262 0x15ec0c084f509f6 0x1e743d287910af2 0x2a9404a8bab012a) (w 0x3a0a4cece35133a 0x380c14188771d26 0x38d44ce85410f42 0x1172552c56f021a))) (q (q (w 0x148c03e86c70046 0x5fc6ca80c50286 0x1e743d287910302 0x2a942a485450a86) (w 0x15bc04a810d133a 0x15bc04a848b1cca 0x59c00e808f003a 0x160c0c281290242)) (q (w 0x15bc2c181851d52 0x357a047c01d0242 0x2b14402412186e2 0x1d44090881c8253) (w 0x1ac04a812917ce 0x2f9c36b8e588243 0x59e62c8129812a 0x122e047801d00d6))))))) (q (q (q (q (q (q (w 0x5fa2c1cbe71009 0x34dc3cb46d7826e 0x267600e858317ce 0x23c035848b030a) (w 0x15e4232854e8917 0x122a552c6d90afa 0x324472c448b8656 0x2b2e04a83b506e2)) (q (w 0x1e8a622c3a519a9 0xac266ac1850dae 0x31043a94dd7841e 0x13bc04a8aa49c07) (w 0x61455287989ccb 0x20a427780951c06 0x1ac41987bb1042 0x3a2e2358e589c07))) (q (q (w 0x1ad432a8b8b0ed2 0x15841da809506d2 0x35e45af4acb9596 0x2a4c10d4e8f82fe) (w 0x1da427784cb0ed6 0x2b2c13b82811392 0x380c2b8806b0322 0x646047801d0916)) (q (w 0x27260bf834d04c5 0x26aa565c3b5012a 0x25441b787af09de 0x162c3444e9186d2) (w 0x3a441d94ea98b1e 0x747018191030a 0x646245808f00d6 0x122e1b78e8d0f45)))) (q (q (q (w 0xed2701ca1f0eb9 0x33543ae448b8916 0x209c04a848b0502 0x646047801d0322) (w 0x122e41e8e8b0ea9 0x122c0c286d70f35 0x207c035801d012a 0x2ec20c8c08f0322)) (q (w 0x18042f8821b1612 0x33564b787528917 0x15bc4b78db70eb5 0x23c00e8cd5003a) (w 0x36dc4374cd58322 0x209472287989d17 0x3a4604a8d2c9d1b 0x23c00e8eb39d1a))) (q (q (w 0x33540c281910ade 0x254471883a99ab 0x15bc66a881f1d7f 0x23e047801d0322) (w 0x64642e81011019 0x33561b08cd91a41 0x24bc66a8a190e99 0x3b161988cde9433)) (q (w 0x180410d82a71d39 0x3b361148b749d97 0x286664d8a191d3a 0x14aa767c60112e1) (w 0x3b462a2857b085a 0x2e14769cb6102fd 0x3b561d983b706fe 0x369276bc22706c9))))) (q (q (q (q (w 0x1dc0ba4da5829e 0x1c004815a9db3 0xecc46d8eb89db7 0x3c6708d1a9d73) (w 0x394e3a68e529dbb 0x5ba094c1290039 0x3b7e1c98365048a 0x4a600e81291d8d)) (q (w 0x13bc6208ac50ea1 0x2b1428c4e2d9c5a 0x3aaa770c09516fa 0xd941db80e90482) (w 0x218c3e383931dbe 0x744bd83391dc2 0x54c5be4eab82a6 0x207449186e696fb))) (q (q (w 0x2f9c40887b71012 0x58c28e801d068e 0x3b862b88eab0bd2 0x11dc23a855f1369) (w 0xedc14188670c66 0x82c58989b582a6 0xcf477081bf0426 0x23c0948eab12f6)) (q (w 0x4a62b88153003a 0x1da4755c4ef13f9 0xedc140876b0ece 0x54c00e836305b6) (w 0xe4c70a4ee18bd2 0x17a40a98b811dc2 0xcac00e8ec7064e 0x2ff2770c5710252)))) (q (q (q (w 0x3aae1148cc11d56 0x38dc584855f02e9 0x227c3f388ad00ee 0xb6413b82831d56) (w 0xd8c1b283b705b6 0x740a985e91702 0x157a44fc3271626 0x49405f89b50822)) (q (w 0x1dc76f824102ea 0xc9c3e38cf30726 0xcac770889f10c6 0x23c0a981291702) (w 0x354a094c571003a 0x3af244fc00b0022 0xd8a4dac391072a 0xce47038b131c7a))) (q (q (w 0x354e00e80950662 0x746a987091d6d 0xbec3a647098252 0x1e5c4918aa49aa7) (w 0x2fa440887b71012 0x1c24094801d012a 0x1c2470d8eb68e13 0x2ec431847098252)) (q (w 0xcac3844aa59612 0x390c36a8dae97d3 0x2d5c18e8e25062a 0x1b56094870917d2) (w 0xc9c18e8b1317c9 0x1c245f48b570daa 0x1d6473a8cf88dab 0xedc141828110ce)))))) (q (q (q (q (q (w 0x1b54431879f1d92 0x742b881290e12 0x1c00481608253 0x1c261b482548dab) (w 0x337c0078d2f0e41 0x2bc25f4c00b0022 0x143c6314cf9854e 0x39406885651606)) (q (w 0x318e03b83a50386 0x113a697c3a51db1 0x2f9c409444f8c06 0x1dc58981749b5f) (w 0x22b4265882e9c37 0x15042ad8a771c96 0x746d785711c36 0xce45f385188ab7))) (q (q (w 0x4845ab855b0662 0x4a4035801d011e 0x250416087228243 0x3c0058101061a) (w 0x146466f80110e9a 0x2d5c69783390f7a 0x158448c81670662 0x7404785710242)) (q (w 0x18aa090c12900d6 0x1ada0b3c6311bae 0x156e1d285650c26 0x1c8e07383a302e5) (w 0x1aa090c32b0241 0xcac0908129133a 0x2f9c265881c8243 0x160e035801d0b06)))) (q (q (q (w 0x26761d983691355 0x745f389231036 0x1b9a2c1c58300d6 0x1b9e277830714c6) (w 0x39941c282f30d19 0x13bc41488210f76 0xedc1d9827f04f2 0x208441488330dce)) (q (w 0x72373c51d0f76 0x39fc6f64acb9596 0x226c1b483711166 0x7414188ab04ee) (w 0x743738acb0766 0x32e065834e9597 0x1a3423084b50aad 0x36542778e590af2))) (q (q (w 0xdc44d5885b113a 0x13bc28e836906de 0x1b9c56583b3012a 0x1ac09085830ae2) (w 0x235a090c01d0252 0x254094c17f0262 0xfa22c1c01d069f 0x117422c81d307f2)) (q (w 0x1c2c10b805704ce 0xe0c4f883651cd6 0x21c41a384c906d2 0x4c42b7884f0f92) (w 0x3f40bf83b30dcf 0x235e04a818101f2 0x15c43a8ad308b1 0x58c1338e6b03a6))))) (q (q (q (q (w 0xd1c1b2855d042e 0x4c42b7880d109e 0x157419c89b48abb 0x3f443e817f0262) (w 0x21dc0c088d701f2 0x14346be856f101a 0x157600e80950242 0xa0c44888551c65)) (q (w 0x22344298e3291af 0x163c45d81cc9357 0x17dc2d986a31356 0x235c3188633142a) (w 0x85c13381950042 0x4c40a1813f06ca 0x117c1b4837f02fe 0x9dc0c08a8b0766))) (q (q (w 0x73604a854704f2 0x348447b8c631849 0x22b476083310672 0x2fa245dcd7d116e) (w 0x18cc71b85d70662 0x15ea4d5cd7d0c62 0x26ac45d4acb9c1a 0x322245dc13104ee)) (q (w 0x8445d81d31012 0xd8c10b8267032a 0x15bc264811706ca 0x2c4c09880ed0a1a) (w 0x50c09f8acb08be 0xa0c04a818102fe 0x9dc2ae81cd003a 0x4842c1827f0506)))) (q (q (q (w 0xfca0e6c01d011e 0x157621484e5000e 0x3b4a0e6c32b0399 0x2e1445dcbdd01fa) (w 0x1f8444c885906fe 0x18ca4d5c3b3012a 0x117c6ae8ad38b9a 0x2540bf8acb0616)) (q (w 0x32fc1d982ed1036 0x377c45d8b8505d6 0x22cc3b48ea5072e 0xa0c45589ab0502) (w 0x226c42c834f04ee 0x15bc43d87e11132 0x206c00e8121012a 0x38dc67048bb839a))) (q (q (w 0xd8c19389ab8c62 0x5fc565813108be 0x21ec44d836916af 0xd3c14188ab04ee) (w 0x48445d80950ade 0x7361d981cd003a 0x21d245dcddf1c45 0x3a9413381d31d9e)) (q (w 0x1b9c1b2887d042e 0x3e407e817f0262 0x2541d98bdd06d2 0x15bc4068873003a) (w 0x36846da89708dcf 0xa04373875a92e3 0xedc13f828310ee 0x1b9e090801d0ade))))))))) (q (q (q (q (q (q (q (q (w 0xa0c46b8b4b1159 0x27fc1e18ed491af 0x163c179892d070a 0x254347868b09ea) (w 0x1cac42a8bd2984b 0x30942d985c30c66 0x85c133819703a6 0x50c565836508be)) (q (w 0x2eac0bf8d950262 0xd1c5ee80f901fa 0x1a2a0cbc369012a 0x9fc0cb45b98b72) (w 0x160c13b828304f2 0x65e0e6801d0dce 0x841b2821704cd 0x5fc0c0813116c2))) (q (q (w 0xda404a837f170a 0x5fc2dc8aca8b87 0x58c1c282f30b73 0xd1c2e1881d1d4a) (w 0x9fc13c8277012a 0x205c40487b71022 0xa040cb87510506 0x73409086e70b06)) (q (w 0x26241f44197803a 0x1b1c375870b043e 0xefc09f814316c2 0x1b4636881028b87) (w 0x1b6a0cbc1970765 0x3a24369887d06fe 0x85c13380210206 0x5fc09880c506ca)))) (q (q (q (w 0x4a45ee827904fe 0xda41838095022e 0x1a143e4887110e6 0x235c6538b568db7) (w 0xd9410b82670042 0x5fc0988143027e 0x1a6413b809517ba 0x13242b786db0252)) (q (w 0x7404a810d06d2 0x2f9442d80048dcf 0x8408183270da6 0xd8c10b82cd04ce) (w 0x4c40a1813f06ca 0x25408b8bdd02fe 0x1b6c34286e7060e 0x4341b484c90ade))) (q (q (w 0x2d5c3ec4103803a 0x9dc14181030fa6 0x2541b486db0252 0x74264856f021a) (w 0x4840e681970766 0x272407e8e8e8207 0x4a61b5809517ba 0x1f244388825003a)) (q (w 0x20341d9856f109e 0x15bc43d832b0ade 0xe042fe86a2832f 0xcc44ac8eca839b) (w 0x15e425981cd106a 0x20bc49587310a86 0x1184232875317a6 0x25bc0a1845f08d2))))) (q (q (q (q (w 0x1eec4108829100a 0x2f746db817f1596 0x65c2868d7d012a 0x73600e81210206) (w 0x22643f081291035 0x40c0e6883310b2 0x311a094c3b3003a 0x20ca0e6c609074a)) (q (w 0x65c094832b1b6e 0x4a60818121003a 0x2d7c0bf834d1455 0x21c41b580951392) (w 0xecc2b7884f0f92 0x197a0cbc56f104a 0x36545c2838508c2 0x1fac2dc82f31596))) (q (q (w 0x25441488210f76 0x20bc13f827904ee 0x99a1a6c01d0506 0xd341db421f843e) (w 0x65c2b78e8d02c6 0x4a40cb8db7003a 0xecc00e81210206 0x217c62c801c8207)) (q (w 0x40c444832b0206 0x2d7c37181dc8243 0x15c5a582671ac6 0x17a4360888b00aa) (w 0x21443e6887f02c6 0x25428e8685068e 0x379a094c01d04fe 0xedc09881291d12)))) (q (q (q (w 0x3fc07d880f02fe 0x2545ee80ed1ae6 0x1a14440801d0ae2 0x486081885f0242) (w 0x4a66bc8b830d85 0x9e413f80ff02fe 0x1f3443f83b717ba 0x484413809510a2)) (q (w 0x48600e810310be 0x6ca0cbc58503cd 0x3f40bf8b611696 0x9e413f809517ba) (w 0x1f3443f888b0b06 0x4842b7886f10a2 0x79e081880f003a 0x25c21a6c34f104d))) (q (q (w 0x74c097888301d2 0xbac6a482670082 0xd945c288bb042e 0x1e8c0988b61121a) (w 0x3b407e8bab02fe 0x21443e6887f17ba 0x209c04a886f1102 0xa0c44282770d32)) (q (w 0x253428582810eba 0xa0c14088850eba 0x203c0f3834d04ee 0x4842b78881011e) (w 0x79e0818827003a 0x2d843748021043d 0x2d2c0a18b8516be 0x1f3443f8bdd02fe)))))) (q (q (q (q (q (w 0x9e404a886f10a2 0x741db888b0ade 0x22ea010c1030242 0xc9c74180211cee) (w 0xa0c14088850eba 0x79c08683b704ee 0x4842b78881003a 0x17c2010c103104e)) (q (w 0x156c11486090852 0x179c1b041e78ade 0xd361098a46843f 0x484010856f1d15) (w 0x302a010c01d0206 0x17fc7414103978a 0xd3e2328da88243 0x11c629584710a51))) (q (q (w 0x86c30084110809 0x22f40b84411987a 0x16e61c787c68b07 0x3c00580110e65) (w 0x2c00887248bd3 0x215448945fd801e 0x5c232fc7d91122 0x32ba369c3a9049e)) (q (w 0x23d236dc5ef0486 0x1b9e326864f01be 0x1ba632685bd0c9d 0x1ada395c24d0169) (w 0x2a6436d85ed087a 0x1cce480879a8e63 0x1a642a085490d6a 0xd245018bb08fa7)))) (q (q (q (w 0x2f0c5f481c919f2 0x2bd42e485990672 0x28623f5c6010f6a 0x22ee2cc8be9072a) (w 0x210c403809502b1 0x235e5f8884482b3 0x24362fa89970836 0x254a4a4c50d1291)) (q (w 0x167c2d98949187a 0x210c486857f0b0e 0x11941f385c29293 0x289c22c845d142e) (w 0x1a1c3d9494d8a8e 0x18dc1fe84510aea 0x161c2fb859f0b46 0x10742fa85f10afe))) (q (q (w 0x212c2a3894d0836 0x9dc10b82391292 0x25441d8d5904ce 0x20fc0ac88390ade) (w 0x74c41e88370f7e 0x843f688071086 0x18c4153875482b3 0x2f2228c45f08d6)) (q (w 0x2f2c01381c90e76 0x11ac3aa8bbf0b62 0x117422c83dd08be 0x150429f40278fda) (w 0x15d622c85750836 0x1a0601386811465 0x171c4f685b3108a 0x2540ac883d011e))))) (q (q (q (q (w 0x207a2e3c0210fda 0x201c42088bb0fd6 0x19545d6881e8d0f 0x106c2f888f70452) (w 0x1824343884517e2 0x201c41e8331181a 0x3b3440f46878672 0xcc41b482c1181a)) (q (w 0x211c4e88db30c7e 0x170a39dc50d100e 0x99c0e88471028a 0x17dc2fd85f1042e) (w 0x28cc22d841b07f6 0x21142348bf114ba 0x151c39d85b30b92 0x132419c86871096))) (q (q (w 0x1efc41f851d0ae2 0x15fc3f68095107a 0x5642e38585108e 0x20e20e8c021100e) (w 0x170e41d856f158a 0x201c3f6809503a2 0x1fec41d41d18042 0x195432b8547108e)) (q (w 0x6cc11d86a50d52 0x12a460686fb05d6 0x180463685cd1096 0x116c422846108ca) (w 0x16c42d983dd0d02 0x99c0e481cb0b56 0x85c2fb824704c6 0x9c20d85f50bda)))) (q (q (q (w 0x1fb441b87bf107e 0xda43594027900e 0x51431f89b30caa 0x35ac31f41cb8582) (w 0xd8432a8131042e 0xe4408186b31a36 0x240473d879a8207 0x72c40f81031816)) (q (w 0x20f441b87bf107e 0x170c3008699108e 0x60c32d825e8207 0x5146fe863f06ae) (w 0x28443e941cb8582 0xfa427d834f07fa 0x3e407e86c70e16 0x15c426481cb17e6))) (q (q (w 0x1efc41f851d083e 0x1fb404a883d106e 0x4c424085748397 0x404277818309a6) (w 0x72c41d856f1072 0x21142348bf108b6 0x2542cc883d0206 0x40e42388490fda)) (q (w 0x4c40c180fd08e1 0x36cc1a7836906c6 0x207c2e186570a8e 0x195c31f82b90582) (w 0x161442381031096 0x1efc41f80270afe 0x1fb404a8807107a 0x29245ec40279092))))))) (q (q (q (q (q (q (w 0x23c0e880268207 0x20ea013c1590042 0x25f2047c8390ade 0xcac0134159890a) (w 0x3a0c02683e48397 0x211403e86050d8e 0x3b407f84850bda 0x106c234846108ca)) (q (w 0x116c5b484d509a2 0x1efc41f88411ac6 0x2541f187ed106e 0x211c42187ed09de) (w 0x28d20e8c8490b0e 0x212c2fb825f8cae 0x207a1f4c90d0bde 0xc743a6822914f2))) (q (q (w 0x72418c82b9064e 0x20ec1f4821704ce 0x20e42b7810d012a 0x161c0e5884903a2) (w 0x9c41e8841108e 0x30320e8c0210fda 0x21142888327063a 0x2bac3aa845f08d2)) (q (w 0xfa642187ed1772 0x1b6c1fec5310d6d 0xfa441e44858bda 0x843f68027012a) (w 0x20ec6db87ec87d3 0xd9a2bac8390ade 0x8a44ed83931db6 0x15d440f82db0bfe)))) (q (q (q (w 0x4342b78327181a 0x7441f48839063a 0x1e6a0e8c021004e 0x11a472c43e98a92) (w 0x16cc18985aa8aeb 0x1a3432a868f0c9e 0x183c2dd84928b87 0x171e59388448b77)) (q (w 0x195434785b30b76 0x183c22845bb8d1a 0x2dfa228c469108a 0x27f44ff83dd09ce) (w 0x1a06424884708ba 0x27f460685bb1095 0x20e42778327063a 0x211c4248027107a))) (q (q (w 0x207a2ddc1cb0042 0x1c2e604868791c6 0x2b8c2f8861b158d 0x1a8c20d841d0bee) (w 0x1a041a784f50d16 0x212c2a389fd0cae 0xc7460682370e16 0x43404a883b064e)) (q (w 0x20fc42385bb0ade 0x9c3f6883d106e 0x107601081cb1092 0x1824242c4850e61) (w 0x16144f48c0d1862 0x20e427785c28b77 0x72c4248027107a 0x74420e85850042))))) (q (q (q (q (w 0x2bbc20d8a268b87 0x186c10b83568c37 0x305440f82b9028a 0xc9c2dd884b18ce) (w 0x16142e1856f1076 0x744013883d083a 0x3482010c0210396 0x72e10780278482)) (q (w 0x190a0e8c39f19ad 0xe24690441d8a4a 0x17a2292c36306ce 0x3a4441245bb826e) (w 0x15bc71681468b87 0x20ca30dc0950b86 0x1a06416882f19d2 0x1c2e1cf839b19bd))) (q (q (w 0xcb4385892919bd 0x2c0f947318666 0x335474b473b8bc6 0xc1432747d3925e) (w 0x165c3a647eb85ee 0xccc66f8c150dce 0x1fee19683bd073a 0x349245dc8e31069)) (q (w 0x15bc3e348f78e9a 0x199c3d149019ca6 0x1cc4242490d830e 0x2d8c39047318c02) (w 0x35640058011001e 0x324a4a4c5950c4e 0x2542bd861b1756 0x254e2b78d2c929b)))) (q (q (q (w 0x1b6c65b85951a41 0x3564450495999be 0x17c42fb8623102e 0x106c1ee82170b5e) (w 0x25c622c845b04c6 0x25aa4e4ce55012a 0x2ff24e8c605154a 0x165435680110dd2)) (q (w 0xe6c1cf870b0db6 0x170c6968c3a93db 0x106c55f45c38af6 0x209c486875c93ff) (w 0x86c5848c5a921b 0xeec2c88cdf0916 0x180439884850316 0x2642242c32d0666))) (q (q (w 0x1fec3f38e9d19ba 0xcb41998337073a 0x1162398c3bd06d2 0x117c20d87fb812a) (w 0x1cc44bb851112d6 0x62c15783bd194e 0x274439883aa92ef 0xeae653832d077a)) (q (w 0x1f9c2f485551299 0x17a619b832d0666 0xde670c895306f1 0xde43cc8b5b1069) (w 0x17a4302863108be 0xeac0c38ca7012a 0x84242801d12ee 0x337c4a48cae86f3)))))) (q (q (q (q (q (w 0xde413b82a50e6a 0xcb4199801d012a 0x2c7444343798042 0x1164345841b0cae) (w 0x18b44b0845f0b66 0x25415286050c62 0x222c44088891a92 0xcdc00e848506f2)) (q (w 0xde6010832d0666 0x2d421d804308f1 0x16542dd40438176 0x1ef428c86db1366) (w 0xe7c1d0870b13da 0xf4455643ab86d2 0x10a423c85870a72 0x2fc639843b0b5e))) (q (q (w 0xb4012802f05c2 0x10c03280a10012 0x944127896b0db6 0x62c1de83ab12b2) (w 0xcdc1bc832d0666 0x27fc00940258042 0x4400785f50e4a 0x32bc2ca8d210016)) (q (w 0x3ab4486401399be 0x4c30486b70a82 0xcb419983ab077a 0x4e012802106f2) (w 0x1d72021ce550ff5 0x28641387a30cce 0xe744b5841b0086 0x170a1d5c01d12b2)))) (q (q (q (w 0x395404a861b0a3a 0xeac1de81870142 0xccc00e80250026 0x8419b8379065a) (w 0x15bc48581468027 0x1c843928b9f0836 0x44007873b0bea 0x32bc2ca8d210016)) (q (w 0x961518cdf1a92 0x1162021c0430039 0x2540218885196a 0x9415a83490836) (w 0xde400e8337065a 0x4e00980210666 0x394c2fa853d0a49 0x337c1c58d210e9a))) (q (q (w 0xcb457483bd194e 0x960c582af0666 0x10e1c581870779 0x943a082290915) (w 0xad65778960804b 0x8a43028b7519ce 0xde66538e530712 0x181429e82b516e9)) (q (w 0x2943e38b530452 0xad62b78ca7077a 0xe243dc8be71201 0xccc1968379056a) (w 0x329c0218025066e 0x32847294025868e 0x2b143e342b599be 0xeae15a83798ade))))) (q (q (q (q (w 0x337c5cf8ca11a41 0xeac5a28379090b 0x25419683b91752 0x7401282ab054a) (w 0x1e9a012c0130042 0x32dc69088931a1e 0xe2466f8d490fce 0xde61c5838d070e)) (q (w 0x1f1c44984ef00b1 0x32dc04a856f1a42 0x330466f8d49090a 0xcb419b8741124e) (w 0x221465a897080b3 0x2544ba85dd1392 0x9341518b751286 0x10c13b80590452))) (q (q (w 0xcdc1968379168a 0x8400e8013004a 0x1647288af88087 0x32dc2b782330f8e) (w 0x1d0466f8d49056a 0x380a02cc32d06f2 0xd241de818b1d5a 0x4c40958ce712d2)) (q (w 0x4ae114832d16a6 0x21ac42f8a3910c9 0xef42fb80a510ce 0x2b041a48aef0be2) (w 0x4ac2b785330a7a 0x1645a9822916ea 0xcdc19683790086 0x940098021003a)))) (q (q (q (w 0x9604387588027 0x4a021cdd50eb1 0x208a009c0210666 0x2c6c43740599b76) (w 0x4ae21381b4814b 0x4e01083230025 0xd8a010c3891b09 0x36dc3bb437999da)) (q (w 0xc6c66043ab8efe 0xef415182a90917 0x2c3e545258312 0x17f22ddc011001e) (w 0x34dc3bb45c39126 0x95c0098c850eda 0x17f61f188a08bd3 0xe7c6c78c851a39))) (q (q (w 0x338230dc2570026 0x2f943e985331582 0x186c2b885e9125e 0x17a618d83250642) (w 0x5fa30dccfb0f8d 0x17a404a861b00b2 0x16618d83250642 0x15bc71a8cfb1ca5)) (q (w 0x17a6190831b00b2 0x17a430dc56f1d65 0x21aa02cc32500b2 0x31dc346878d190a) (w 0x1ad432a82570026 0x17a62b885610742 0x199e48a81891ca9 0xc6c1d08e3117c9)))))))) (q (q (q (q (q (q (w 0x199a390c321064a 0x199e2bc857d0a82 0x20ca398c1891b09 0x21cc2dd4735828a) (w 0x199c59385c28b77 0x183c15289928ccf 0x1cee1d0855b0e62 0x1cec3de88e30b75)) (q (w 0x17a42b780950cce 0x1cee27f88328ccf 0x199c61c83ab1b6e 0xc842f4856f0e42) (w 0x95c009831b064a 0x13fc3a3405980b2 0x15e42bd846b0ed2 0x15ec2a087368757))) (q (q (w 0x207a228cc0d08a2 0x11a44e345e993ca 0x212427f857d08be 0x1de4194820b0426) (w 0x350a333c2570026 0xc7c35a88490a82 0x199c22882fd0602 0x95c00980590ef2)) (q (w 0x2e04343883a88a3 0x5fc41c81310ade 0x2eac0474667990a 0x254228879b190a) (w 0x95c00980590ef2 0x23e6908d3880b3 0x227a228c3dd0b5d 0x1cc43f347218ec2)))) (q (q (q (w 0x15e42358de50a8e 0x1d1a3b0c51d0afa 0x22ca3dccd1d0e62 0x34723e5c78f09fe) (w 0xc6c398852509fe 0x151c1d58525864a 0x95c00987610f96 0x38ba44fc3250636)) (q (w 0x1cec3bb490d8a3a 0x86457186a88e77 0x11a41e0858f0966 0x3b446d9835507fe) (w 0x5141bd857b18e2 0x4c61b87cb0e76 0x243428e896904ae 0x12ce192889f0433))) (q (q (w 0x227e2dd87310eb5 0x15bc3e387310eb1 0x227e6208731913e 0x1ee2486cc850f1d) (w 0x227c2be846b190a 0x95c009831b0966 0x31dc2b78c38913f 0x15bc6d8886c9293)) (q (w 0x254e2bc894d92d2 0x24342aa8c850ed9 0x1eba4acc2570026 0x144445649718aaa) (w 0x254c4ac857892ef 0x12cc4a4889f12a7 0x12ce19282570026 0x15f42bc85471921))))) (q (q (q (q (w 0x1f2c2a383aa913f 0x15bc3ac489f913e 0x15f24c8c46b0eb6 0xc8425949939caa) (w 0x1e3c278886c8967 0x26ae65389aa938f 0xd8c4d582a51c29 0x1324721857102a6)) (q (w 0xc9418d89931322 0x170a4c8c57d08be 0x32143984993855e 0x28c12b80130f72) (w 0x1cc615189928147 0x25323dcc9711165 0x15e44c880a312b2 0x12cc12b80131292))) (q (q (w 0x26ea051c3250636 0x3aea3b0c5790ec2 0x94c76d8ba51996 0x18c47298e37048e) (w 0x1cc422f8b21194e 0x26ec53b857b118a 0x147444f87610a4a 0x12cc12b80130146)) (q (w 0x1d62051c3250636 0x32143e344b39b12 0x14962dd8d1d0ade 0x254a051c3210145) (w 0x86412b80131292 0x1ef46db85248433 0x86412b8013073a 0x1bfc2a385248433)))) (q (q (q (w 0x337c6608cd31d36 0xc9410c83890fce 0xda412b80130636 0x21da051c3210146) (w 0x11a4462421994ee 0x992292c5790af6 0x23dc6ab4285850a 0x15bc7378afa8e63)) (q (w 0x3afc12b80130ef2 0x14443aa4761903e 0x29dc22f846b108a 0x28c3b048f78af6) (w 0x321441c476180b2 0x95c00987790ade 0x2543338ea692a7 0x28c3bc89531076))) (q (q (w 0x199e12b801300b2 0xd9437b824502e9 0xe4c0a9883906c6 0x155441d879b0ade) (w 0x23dc42585410a8e 0x1640518667181a 0x130c07546678ec2 0x1de237bc16f02ea)) (q (w 0x4c02c80a3190a 0x29dc422476184ae 0x13fc194884891ef 0x1d8441c856f17c6) (w 0x4c02c80a30ef2 0x2c6202cc66704ae 0x1d344a040a38312 0x7460e081d08ccf)))))) (q (q (q (q (q (w 0x27923b0c3890bfd 0xebc02c49538056 0x25c62a38a1692b3 0x31024c8c9690a49) (w 0xeac44f8de51872 0x227e45d887c8757 0x264e41a814510f9 0x29524d5c4430acd)) (q (w 0xf5428d49c98312 0x43c08881a293a3 0x27fe235876693db 0x224133805502fd) (w 0x1d3400589da80ab 0x3c0058ce28113 0x12ee1cf84ba93b7 0x2092501c2fb05cd))) (q (q (w 0xc840444a119876 0x286609c88248113 0x231c3d04a2b8f32 0x83c2d54a359442) (w 0x1d0e3a18364948f 0x29263c484f110cd 0x29563bb84f11045 0x12253ccd451065)) (q (w 0x12605a80bb0826 0x35b2209c39d1251 0x95c45b492984a6 0x74665981d0916f) (w 0x79a552c0d7199d 0x329c4b041e799de 0x2ab61e98b7692c3 0x2daa55fc2431a45)))) (q (q (q (w 0x213c6934ac78386 0x277e0cc89de95c7 0x18821a8c1c306a1 0x70c6ef46218386) (w 0x2ab62078aac95f3 0x188212ccca704b1 0xe9457c4621854e 0x2bee235845895f3)) (q (w 0x11fa58ec46b15d5 0x91c690447f87a2 0x23e3a6808e96af 0x2261c6892f0111) (w 0x2eaa381c1530e05 0xe1c6604b5b8106 0x31dc4fe4b698712 0x256444488871116))) (q (q (w 0x2dde1908d4896d7 0x32da5d4c8bf0d1d 0xb640d04bad84a2 0x2f160f685e29773) (w 0x208e41184ef104d 0x1eaa002c00513b1 0x34c24ecc789140e 0xc8400e829f13ba)) (q (w 0x219c4ec882e97c7 0x10e021879e93b3 0x2f9e44584ef10d9 0x24725f4c9dd0b85) (w 0x22fc345491d873a 0x309661b87a297fb 0x1d4a61dc22504e1 0x2d6e412879916b6))))) (q (q (q (q (w 0x193a5bbc31b16ed 0x1acc66f85950e9a 0x13bc6a44c598976 0x221262dc7c71982) (w 0x318e455886709de 0x20ca633c3211805 0xe7c6c24c719046 0x45406a8c8698e7)) (q (w 0x32261108d20990f 0x32b2650c1df18fd 0x7dc4f24caf83da 0xc6406f8b6483ef) (w 0xd941ca8edc997f 0x332c1138edc9997 0x333e04a845a9997 0xd941b182d9033d))) (q (q (w 0x33560868d1699a7 0x199266bc1df1a09 0x8c46c946659b1a 0x338e24b865099bb) (w 0x5ba4fac10f13e9 0xb641b34ced830a 0xfa441d4cf9845e 0x33ee2a48a7687d3)) (q (w 0x33c2400c2dd1001 0x6841b34d05812e 0x328267cccf9045e 0x33c43b34ca18536) (w 0xa6c0ef826e9a1f 0x2aae5558cd29a2f 0x106217dc2fb1729 0x352a022c5d9008a)))) (w 0x1f8c2b34b958326 0x56624681589a37 0x691c37104f5 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1425561),(12,79792682979110599140712462),(14,1425454),(16,869297544030847121),(18,963849490866233359),(19,1026919682966642856),(20,222852179429249994760906686470),(24,96768768532615),(33,7895909104262784622678),(34,4888595568657767060404891605606545),(36,435805674616520401644369838214),(42,3154427915),(44,100611824025647),(53,117660630597718),(62,15052993570294320398402),(64,9003105606939157643476),(68,5132019140479514595132232758034582),(71,76472970675220451356410024),(78,11678122127),(79,1117025214175502509),(80,102265051545696),(81,1085473625686122641),(82,119853210361873),(85,139104395952309),(89,66498631687124958158471313),(101,122406174435908355400884239),(104,8117414157133615882380),(129,8966135546051120488582),(144,73450656103665880483963030),(148,2028404388097574195309809747845126),(149,986399930166952070),(153,9664462870),(154,788225053955334286),(163,117660227911766),(164,282277532887434866873424109578),(172,19109680895795185690677187267669344262),(174,119859250954395),(175,98410317701146),(179,72846488431838485972091024),(200,981902378725490711),(203,8966158068996791148678),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(213,53199119357155448965939336),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,23757373539),(229,1049464069583937707),(230,1139547611231264925),(232,1139543762806513837),(234,9335151499467107565724),(236,1121529911972389045),(237,10847144907794660253702),(238,10847144912192706764806),(243,1139528915775496349),(249,819750800968704134),(250,1035927981531660455),(251,73450729886136376067539078),(252,1035927981128999046),(255,891353100192596835057327996998),(268,1080983763846660186),(269,139104395854000),(270,10994529716347483832364),(271,1067477918874558642),(273,4929100957977402469016370397888576),(282,837765199746654346),(287,13429792699393166245964),(300,1085489020795486384),(302,3288653839),(303,4612231017211466883163),(310,53199193189111658608508943),(317,8965680623108684742715),(318,1094501717406695558),(322,508932598966394894),(324,1121513967241756758),(345,4868293345967603203088656224075916),(346,8043622688235273388188),(349,129755929501869),(355,11289668611578937106450),(356,11289920813158069854226),(357,11289920815357093109778),(363,1099011913835520147),(368,837769598330101906),(369,2434136767347830231678982132613144),(370,1089971177462849682),(371,1089973376486105234),(372,1139531666568159420),(375,112434676557185976996888658),(381,139102986346675),(415,136352328237208),(417,136351657074840),(420,13557440685),(422,15503999145),(423,66526963793993),(424,9187564032779745624237),(444,8043627195683594010770),(446,1012665177679282903948303024157),(450,2515266397298923014271456770277404),(469,9298276025714171052129),(486,626472924476854018960980017339),(495,53332153016342),(498,1017924578943811722),(500,8043645193034236928064),(510,1139540462795317436),(514,9335115476167445512380),(518,109412682498185),(520,1139543212178243760),(521,1085473624679514269),(522,133606166700233),(526,4243192539749491818523),(528,134702725243055),(551,8892321549808993648780),(552,127558852329543),(561,68727060889677),(568,284756435575738605669514952710),(574,16107839632),(575,14295900304),(577,2271877479334687806636249575604240),(578,981883686357368970),(579,9335174029561080512725),(581,9150454355904878149752),(584,12470404365078758055954),(585,1139544862318100653),(586,12470512453668838203410),(591,1099011914909573335),(595,1089988771796639923),(599,112434676557185976996626482),(601,963849490866233370),(603,133605831155925),(605,139104597057709),(607,1139547611231649980),(613,8389140539),(621,103366643826861),(641,1085492868750647441),(643,544997684231815238),(645,1026940026482163865),(647,1121521666105114777),(648,132505111208081),(651,136354006220952),(652,819754099772031030),(658,1117024659184558172),(666,1139547611231699126),(679,123314123386407213708361757),(683,2515266406971510306941989988876316),(684,1139544312226996437),(685,139101979648157),(686,4665494015986939928317479913848982),(687,1026942225773822109),(693,138553297944732),(694,544997683828563985),(698,62128917241870),(704,23757471843),(705,564566249851307184059699069068),(707,16242229475),(723,128106460790951),(731,56630755123222),(732,64684505060910222651138134),(733,981883686357368922),(734,950361788171845811),(735,2535600816102142132265419658395682),(737,1080962878159519856),(738,8966158076695654613196),(739,1080969470195466304),(743,9187528014429429596364),(749,1121530462063894697),(750,1117024664621465768),(751,75264635363109006095352008),(752,1117020816129196200),(753,9150666051479267508390),(756,73449327915563028171980858),(761,1121530463943147702),(766,1080990361923018823),(767,1094478076094898349),(778,1135039063399170220),(781,118209983512623),(782,544997683829080129),(783,1094504467326804141),(784,1121528812594897041),(815,594245071879327059109264850984),(817,297140974714950986839901093940),(818,20605488388512722830974286034878472226),(819,626472924476817994559859818664),(828,132506721845329),(829,9335156008563756302517),(830,9150688575525389566132),(831,1117027414004367540),(832,9150666050926826913850),(833,1135043461982617780),(835,864793389143949326),(840,76473745654662473696542925),(845,1121523315976626377),(860,8892294512816187121750),(861,14351864145614343323654),(862,563016481592983602),(863,14499438098204019736582),(864,1825580289944514897476308764278790),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(870,3350793),(872,118477903405421912725274630),(873,41875144472763757057525538908229812372),(874,119859250946183),(875,3959660558),(876,15089828501748160110606),(877,1062973769558474926),(878,16980476085),(879,3187043),(880,846779546028261515),(881,3186983),(883,1099011914909302966),(884,9003105606937009897652),(887,1139547061341593814),(888,282280554095039643588122443794),(891,465519862336850895076083253388),(892,80273610948675),(893,14942313105852063088706),(894,3187015),(895,563016481593065532),(896,3219821),(897,986394433817034909),(898,1269782),(899,3285347),(900,8707655931444491026493),(901,1139535513248047272),(902,9298276039463033012434),(903,995415378108162204),(904,3318091),(906,3187027),(907,869298093987963025),(908,1080981564084985903),(910,139104395583657),(911,102158511920029105136517204),(912,810742502202146832),(913,76472675473257231524511897),(914,1080944184179867760),(917,71635238106271946609098888),(920,76171477247701880575164530),(921,7084400972808057208860),(922,1116994970223075355),(923,139102986281117),(924,1116972981198831736),(925,9150422813660022513722),(928,1139516821147582617),(929,1062952878703198347),(930,102266595106962),(934,1026919683100868776),(935,123616834470152191827386402),(944,1094480824873967789),(952,684627416971264024),(953,1026942225639629000),(969,1085489020191482032),(970,842269349196734606),(980,1035930179346415643),(985,20771621605574722358532351492748804162),(986,1121528814205984976),(988,9298275991627162722397),(990,837768498281513018),(992,864771402066083904),(993,2454431560583041301546289728946210),(995,963869287847886934),(997,9298275989428407902297),(999,58337312380965099768905774),(1001,76472638611309126447677608),(1003,65893393987040003142942866),(1005,2312358120432819174024336059219974),(1007,50033617985565),(1009,133605831188693),(1011,1135006073687965820),(1013,133605830926517),(1018,112713499369645),(1019,1121529913046376658),(1020,1121529913046393045),(1021,5369315375),(1022,1139543212178481356),(1024,1094498968963309715),(1025,132506722107561),(1041,963872582959571002),(1103,1135026965348057102),(1114,783705507583754289),(1115,1080969473349263407),(1116,62128917135430),(1117,1135009369000992782),(1118,125359158403281),(1119,1117019159009239136),(1120,1117019161626460249),(1121,69518842983037269615321177),(1122,1117024659184681049),(1123,6107389974),(1124,103366643826715),(1125,133606233923782),(1126,4612231016111619711064),(1127,1094478076094881967),(1128,74962256293719262832951494),(1129,102816082608270),(1130,463901001410535466),(1131,8855301899840320438286),(1132,9335147008512400974026),(1133,7583834159),(1134,8855419025868775497821),(1135,102158438020457321854566470),(1136,6752310054181652938822),(1137,6107389966),(1138,1094477525801844870),(1139,68723839295536),(1140,138555110105300),(1141,8892375605098747134086),(1142,129754184671371),(1143,132502896615563),(1144,102816283074587),(1145,3691192334),(1146,102266796662930),(1147,1080969470195499072),(1148,139104396050640),(1149,1044962122311065775),(1150,1139547611231568050),(1151,139104396001482),(1152,68915671611059932532801622),(1153,133605831123122),(1154,1121530463808848073),(1155,963850593868234838),(1156,2176963522319282823190),(1157,508963389251969098),(1158,1134990677303287855),(1159,100617059377294),(1160,80273610948704),(1161,2028448957264014187371642338213922),(1162,1139531664957218976),(1163,1040432131049119914),(1164,16980418780),(1165,819735405792378934),(1166,869290946961080477),(1167,1040432131183337622),(1168,1139536064883155144),(1169,1117010367546597430),(1170,64684652643872754857623598),(1171,869297543963680892),(1172,138554573168781),(1173,14315123807345938333762),(1174,247615514018863101733507317766),(1175,16980418748),(1176,1044962120432017583),(1177,133606032556210),(1178,16309330098),(1179,1139516821147631770),(1180,846779546229497995),(1181,103366643826827),(1182,102816149790886),(1183,129755929600175),(1184,1139547611231699122),(1185,133606502359210),(1186,133606166642866),(1187,9298280537558256320614),(1188,1116976276981891161),(1189,9187528005075795230806),(1190,1134992874514653270),(1191,1040432130981970062),(1192,1134992872366907451),(1193,8965959893569615552647),(1194,136354006221005),(1195,544997684231585830),(1196,106115153797167),(1197,119857237196827),(1198,16309330130),(1199,842269899086766219),(1200,9150670557827942449320),(1201,132505715417264),(1202,15089828501748159987722),(1203,127008761258150),(1204,138553096110173),(1205,13557538989),(1206,1135039063399211180),(1207,4362461201),(1208,563003285842772027),(1209,136352328237229),(1210,126456052433063),(1211,9298095856989594681456),(1212,8929287095548503801968),(1213,12550840474),(1214,2028448957264014187361744988487686),(1215,2028404384168011861222355525255174),(1216,15637356660),(1217,66528171720789),(1218,66528238903321),(1219,614091105974070521880817033389),(1220,463901001343385614),(1221,124256223715467),(1222,15167873163),(1223,1085497268072095913),(1224,76171477301765965750665313),(1225,1135026965348057115),(1226,15167774859),(1227,139104396001450),(1228,6510166033),(1229,4362559517),(1230,1139477232688496705),(1231,102816149790862),(1232,139102985822269),(1233,139104597450972),(1234,517967838720778295),(1235,1117027414004408500),(1236,139102986403957),(1237,1135028616763703505),(1238,139104060407989),(1239,103915594293390),(1240,1139544860908855477),(1241,517946946456313882),(1242,9335079425928473149594),(1243,1044962122311188519),(1244,56628540227631),(1245,1134992874514653275),(1246,282280555275775397087943393298),(1247,1094477525197996179),(1248,139102986543292),(1249,1139544860908855483),(1250,97314363244624),(1251,9298122867041077305433),(1252,106114483200145),(1253,837769598330101899),(1254,7084252354570109820987),(1255,1026942225236975816),(1256,1117012018358452376),(1257,74962293209726508034818248),(1258,7084401006900703273116),(1259,136352328163480),(1260,8855401027965893673072),(1261,1026919682631073959),(1262,106115020226720),(1263,2028404386284037923462673126735878),(1264,74960522106096258303393944),(1265,8965662612559271223334),(1266,1094477526070509718),(1267,1094477526070542490),(1268,1139544311891157173),(1269,76473745663678469782593736),(1270,1022435325195247754),(1271,623997044361412295409798979800),(1272,123617277192009961460531234),(1273,136905573990569),(1274,968376736504135827),(1275,16442663000),(1276,5838684185),(1277,1094498968359362743),(1278,68727597850712),(1279,1089950282312065105),(1280,66526963753040),(1281,1103514962096447634),(1282,134156727935186),(1283,47832715468825),(1284,139104597278893),(1285,9335169527061703000269),(1286,8389140509),(1287,517963990832963606),(1288,981886983817895994),(1289,1085497268139204777),(1290,1121528813870252208),(1291,50583642390587),(1292,981886977240703003),(1293,1085481867526471745),(1294,134702725243050),(1295,213009),(1296,3959660566),(1297,544997684231807001),(1298,515043509127709532471063355532),(1299,563003285842771994),(1300,385050),(1301,981886983817609243),(1302,1099011914909311159),(1303,1139547611231781084),(1304,1171478),(1305,62129655578721),(1306,119857236893718),(1307,14026547292),(1308,544997684567400545),(1309,8412670170694258139277),(1310,851278747542053002),(1311,16309174453),(1312,68725987041368),(1313,517963990832963654),(1314,180241),(1315,1040455770616176806),(1316,8855401009271242760281),(1317,69521204589670402100478086),(1318,1094477526070411403),(1319,48384350666807),(1320,130299712045153),(1321,75264229273503114548084790),(1322,7896044216647773003834),(1323,5838921754),(1324,1425434),(1325,1085494518957400233),(1326,62128917282904),(1327,6510280777),(1328,56630755123282),(1329,68725987016733),(1330,53332152991769),(1331,14831853656),(1332,8965964399367460831366),(1333,1139547609687883957),(1334,136904701657257),(1335,1094502268303753416),(1336,119303521927248),(1337,508966138030858287),(1338,127008761110697),(1339,7584096348),(1340,1116994972370567226),(1341,1121529911972421813),(1342,139102986518701),(1343,1121529913046130869),(1344,1044962122311319752),(1345,1094478076094898330),(1346,1121530463808970968),(1347,68727060832347),(1348,972895731106103367),(1349,68725987041360),(1350,14563418204),(1351,14832836705),(1352,5838921778),(1353,14026547288),(1354,3691397145),(1355,972895731105456151),(1356,129757540466892),(1357,2535600817311215543840439949131810),(1358,111611974123661),(1359,414381199000559645),(1360,14831853648),(1361,129757540491469),(1362,103366643605651),(1363,57128644878783260614418486),(1364,1237039),(1365,6936818045462168944774),(1366,1135044011537080521),(1367,123616539322239865447612450),(1368,11878801468),(1369,1450049),(1370,132506990542913),(1371,12507189738243388162054),(1372,810743601982406702),(1373,73448811145479500027363354),(1374,62127373164558),(1375,68915745411550324989280394),(1376,139102986395821),(1377,1139540462862344379),(1378,5838921742),(1379,9335174030107950293146),(1380,1085494518957547718),(1381,436899197002932238),(1382,3691200537),(1383,102816284008602),(1384,57181517660233),(1385,1085494517749383337),(1386,1139544860908806301),(1387,1135039062661112010),(1388,9298253519815964197066),(1389,792729753094414482),(1390,66528037625944),(1391,1085497266528592017),(1392,1139543212044271820),(1393,539779337260333621221463228444),(1394,2271889873848535090615370251567138),(1395,2535581007851665260734022372622370),(1396,1085473625619144864),(1397,56630687957006),(1398,563016480385097753),(1399,133606166577322),(1400,132506721845421),(1401,68725584314397),(1402,1121528814205984944),(1403,869290946491195534),(1404,1139543208688459933),(1405,53331280142350),(1406,12027736550504988753992),(1407,1139541013155184840),(1408,6241755206),(1409,1139536064882999453),(1410,132506990280873),(1411,9150404769024406110233),(1412,132506990485680),(1413,132506990485703),(1414,124256626532491),(1415,96768768483467),(1416,66528239034409),(1417,1548353),(1418,15089733908562725429258),(1419,9003105580542421852186),(1420,1085473625686147217),(1421,6107389969),(1422,463924093771718670),(1423,132502896386187),(1424,1085495067505336465),(1425,76171477315283916290687186),(1426,1139544311555875029),(1427,7584096344),(1428,132506319544525),(1429,123615616849935886723506194),(1430,1486237360424845382),(1431,12684107824),(1432,15089733922307694616582),(1433,1139516821147566234),(1434,139104395952316),(1435,1121521666105204940),(1436,1094504467327066330),(1437,1089975025887764626),(1438,8929066404872709161106),(1439,139104395927753),(1440,1139544311555645621),(1441,846779546028187787),(1442,103366643654795),(1443,63475173277808086433841299),(1444,563012080190840873),(1445,8389140533),(1446,20771641885506027784754795814830178338),(1447,131953609867318),(1448,139100771688602),(1449,106115422855322),(1450,1139543212379734217),(1451,1067478468093370536),(1452,1139531660124684353),(1453,8043618171439626534959),(1454,247615211787430718275924312130),(1455,117269494144196338226946082),(1456,14942272563556993163270),(1457,8560329705972183711912),(1458,8929061901822569136274),(1459,1139547609687875765),(1460,9150454359204419666040),(1461,623996742129835773668824907823),(1462,14563418192),(1463,8117553791807177547798),(1464,116004383023126),(1465,14563549281),(1466,8929070911221921120426),(1467,106115154411616),(1468,53332421574685),(1469,284757342196298330348913704994),(1470,120409074016413),(1471,972895730300797011),(1472,842273747780214938),(1473,4362559541),(1474,122105197422654854925770786),(1475,102816485294234),(1476,70427603630808318149271692),(1477,66528238903383),(1478,792729752825897095),(1479,103366643802266),(1480,1121529913046163637),(1481,1085463729074946190),(1482,4462635250374772020399927075176592),(1483,5838675982),(1484,1044962122311000233),(1485,1094478076094881962),(1486,1017933376177651850),(1487,124259445063818),(1488,1049465169229701254),(1489,1040428282691272873),(1490,103366643761299),(1491,1085497266528559277),(1492,9150620955002270384216),(1493,6107144206),(1494,9298240007367478976682),(1495,8929066404873044705419),(1496,114912589840528),(1497,9298023808193931911324),(1498,98416425255046),(1499,8966135548799832473746),(1500,842273747645841542),(1501,64684099083895969310842941),(1502,788210208669253766),(1503,8523413684433464967302),(1504,69823804979450584575099014),(1505,63225878470694),(1506,74962256293718160435437736),(1507,29922832695026112912244742),(1508,9298240001317547622554),(1509,127008760782983),(1510,42041622579928257942573642439449714844),(1511,1035927976296177703),(1512,1121528813870399654),(1513,14351864157160289263626),(1514,9335174031210079281335),(1515,139104597008557),(1516,15168282794),(1517,100065759461390),(1518,385046),(1519,3691372569),(1520,100065759461423),(1521,8892199938872944361518),(1522,626472620216036571570293244058),(1523,1135024762164027481),(1524,72542670412818306062090352),(1525,1080966175620202523),(1526,132506319167658),(1527,1425559),(1528,62128917135374),(1529,1425430),(1530,56630687907854),(1531,1080963973643952178),(1532,963875880957558831),(1533,8929021365024385925136),(1534,9150620955002471850080),(1535,8412584591307564245127),(1536,68915892971992665942253714),(1537,8412526042313250930856),(1538,846779546095444138),(1539,846779546095444141),(1540,1139547061408456877),(1541,9335169527061367193780),(1542,864790096045736000),(1543,124256693625002),(1544,8892118868581959295122),(1545,824256600088977543),(1546,1135043461848514738),(1547,6510313489),(1548,102816283992218),(1549,136352328212647),(1550,1040455773099180166),(1551,133606166544550),(1552,1035945574924869696),(1553,133606233923750),(1554,1116978479696125980),(1555,12550840490),(1556,96768768688297),(1557,11745444009),(1558,76473487157030168680571050),(1559,96218878623886),(1560,139103389049005),(1561,139103388950701),(1562,842269349196808334),(1563,9150287705671201398812),(1564,9150566928848098377817),(1565,96768768712846),(1566,139104396050608),(1567,968374537145409671),(1568,6510280721),(1569,1135026963334570077),(1570,1139543211641249949),(1571,1139547611231781052),(1572,12550840495),(1573,1017933375103950986),(1574,124258371461295),(1575,68915893012529460567990442),(1576,127008962789590),(1577,12550791337),(1578,1040455770549117063),(1579,792729753027223687),(1580,76473561196214090502406312),(1581,9150548929847785488473),(1582,132506319184045),(1583,130303873360038),(1584,134705611301043),(1585,1117024663345430617),(1586,139104597450940),(1587,68915892985504014513070252),(1588,1139544860908757149),(1589,1121523315976298665),(1590,1085497817962438868),(1591,1237018),(1592,1117010367815032890),(1593,1139516820207960209),(1594,117657945710681),(1595,136353804386393),(1596,9298276039463032750258),(1597,139104395591849),(1598,1089954680358510679),(1599,96768768655499),(1600,121503618965521),(1601,128104850071694),(1602,5838856217),(1603,64684468167423723425685638),(1604,8412557569709665771688),(1605,35738087718941),(1606,73146875099735434166681735),(1607,563013731270271005),(1608,1134986279256858705),(1609,702640713217220636),(1610,68915892985501815422681256),(1611,8375691104809345474732),(1612,96768767614991),(1613,1139547611231740086),(1614,119860794843274),(1615,125909249769676),(1616,1085468127255666827),(1617,1876186),(1618,869295345074798638),(1619,16175112368),(1620,614091105974070521880817033383),(1621,792729752087707787),(1622,96768768712870),(1623,1040432131049119917),(1624,1139540460714074192),(1625,139104932995265),(1626,79172421288017),(1627,1135039062660710570),(1628,9150675058121249792105),(1629,564555066033151200969620537478),(1630,8412584591307564245134),(1631,8929174493463661822102),(1632,1116991675178483832),(1633,9298249001915302977622),(1634,9298023757610624966720),(1635,103366643810479),(1636,981870491076845706),(1637,76472970648196653763477643),(1638,68915893012529460567990440),(1639,5369282607),(1640,1085495068780265643),(1641,6936818045460759527558),(1642,6752197464743073595478),(1643,8338770595064094990475),(1644,1139541010403442861),(1645,1135043461781430389),(1646,124259512213643),(1647,124806650757288),(1648,8412557571359201657000),(1649,1099011914171326642),(1650,9298249016208954138736),(1651,8043694750228364476572),(1652,66528239034471),(1653,123615100178949695544115210),(1654,56825306493165181198278796),(1655,102815948316811),(1656,1085463728873414798),(1657,68915671624569631903293594),(1658,842269348726972551),(1659,1094478076094898346),(1660,6899906538516784431238),(1661,62128917274653),(1662,842270998598623371),(1663,824254950485901447),(1664,851276548451647627),(1665,846779546565165203),(1666,1085463728873414795),(1667,1135039062660751530),(1668,1040437629345456297),(1669,8080516174183870578843),(1670,56631426211878),(1671,73148904205551995882192912),(1672,63225878470678),(1673,1022419931495760042),(1674,1121521114738426024),(1675,1085468127255675049),(1676,136904432869548),(1677,9298253512118711828684),(1678,810742502202212376),(1679,846779546028318867),(1680,1026919682631098536),(1681,8965680623108684783675),(1684,7896026202250471235639),(1685,119857236893723),(1686,119857236893710),(1689,16175112385),(1690,96218677297217),(1692,1139516821147631786),(1693,69519950035413760782459014),(1694,1139544861982597307),(1695,1121531013564825776),(1696,117659959230487),(1697,66526963793945),(1698,837753101695549498),(1699,1089954680828477532),(1700,98967590600800),(1701,544755279439118145865691332752),(1702,837755298705260571),(1703,963872585039691799),(1704,8486186851289478258711),(1705,1103507265045233832),(1706,1035926881885814886),(1708,463901001410535438),(1709,69520097465186833368743983),(1711,35738154819601),(1712,4966629423),(1714,5838921766),(1715,53332421509149),(1716,1139544308938367149),(1719,968367938397724810),(1720,139104597016669),(1722,105563586273376),(1723,102261024579598),(1724,14351864159359312551942),(1725,32989308665885),(1726,16711983320),(1727,869298093920878737),(1728,6936818045462236225706),(1729,1099011913835569335),(1731,1067480117562171565),(1733,122408351372412926619615298),(1736,123315045737123898500644930),(1738,8120967241),(1739,7895990152011029422129),(1740,846779546430816403),(1741,10847144907794660253719),(1742,74962256293718159898493070),(1743,3221610538),(1744,1085494517279621265),(1745,9298249001915302871126),(1746,7896048723000072126550),(1747,8966144560948567441608),(1749,1117014217985294433),(1750,1040455773099180175),(1755,6107389999),(1756,1080981564823371862),(1758,8892294512816187367510),(1759,50031806079026),(1760,8194393096125162813400294109806626),(1761,1035927981732978822),(1762,91812912316438),(1763,7896075757243361075286),(1764,7896075755043331186774),(1765,96768768655375),(1766,7896075754493575372886),(1767,1117010365533593716),(1768,563012082338586641),(1769,117657408552986),(1772,68723436568605),(1773,9298276025712023183453),(1774,1139543212379472041),(1776,5838921745),(1777,117660630523990),(1778,9298140877039728304144),(1780,139104395796656),(1781,117660629778492),(1783,117660630622294),(1784,8892294519963012218896),(1785,1049465169229701263),(1786,14831984737),(1787,9597313083),(1788,8043645175991806591040),(1789,274752016553828374),(1791,963875879145406512),(1792,963875885252526140),(1793,9664462874),(1794,1139531664621674667),(1795,1269774),(1796,47832447180817),(1797,8043600139995532951606),(1799,1237006),(1800,117659959230511),(1801,66497856896844568011686036),(1803,55012581810496695578968118),(1806,68915671624575129729958038),(1807,5839020054),(1808,117659959410840),(1811,102816149790735),(1812,1117024657037074524),(1813,12550758446),(1816,1269807),(1818,139103590629532),(1819,130304678666394),(1820,1269911),(1821,282270278373146871828672757766),(1823,1819486138248028170),(1824,133606166601898),(1826,6107291677),(1827,124257498931370),(1828,12013199415),(1830,842272648134516890),(1831,1121528813870096557),(1833,68916815340722098231640220),(1834,131951059804241),(1835,400868200960679950),(1837,35737282363409),(1838,1269777),(1839,1121523314097201318),(1840,995398333932773533),(1841,1080963972637327414),(1843,53332153073689),(1844,66526963794007),(1846,132506319282349),(1847,11677655065),(1848,824254950418817166),(1849,9187577551825501847724),(1851,1139514622124294240),(1852,842273747444818089),(1854,8892357563211104788625),(1855,1139547061072363632),(1856,1139541007517220880),(1857,8412557571358731739286),(1858,139104060137653),(1859,15369650290),(1861,119853210361903),(1864,119857236893743),(1865,1139543211641364653),(1866,9335137989216303423643),(1868,1121528814205477009),(1869,1089970077414260850),(1870,1062974868466008232),(1871,981884784794320910),(1872,1139531114798751899),(1873,139104597278785),(1876,8121000024),(1878,131951059804252),(1879,8855419008826345267280),(1880,66497856896844568011636750),(1882,963856090553565249),(1884,1135039057962213423),(1889,68725987041297),(1890,1121521113329107097),(1891,963849490866380847),(1893,76473450448203899634778257),(1896,53332421484570),(1899,846779545893945483),(1901,119857237680263),(1903,6899861494274374975636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc13a820b1911 0x349611683669913 0x194a671c66f19c5 0x18aa693c2dd0942) (w 0x11a697c5930b2a 0x8363198419041a 0x72698c0850e91 0x2bde03f809515ee)) (q (w 0x34de40980f30f09 0x1daa6abc1450a51 0x11fc4d54d5d810a 0x358e04a8d589357) (w 0x23ca6b5c0f3118d 0x57c55d4d6d810a 0x2aee2c88c9e82bf 0x327e1e783d10acd))) (q (q (w 0x67a6b9c66d1509 0x346a6c2c09905ba 0x346e59c85850892 0x15046c4c14502bd) (w 0x114c50b4d8d86e2 0x2a2c6c9c8e31b1f 0x363441e85411b53 0xab415385ba9b1b)) (q (w 0x1e4e2218792854f 0x36346d7c4cb1075 0x110c22489d29b1b 0x159c64b87e29b63) (w 0x7414f809f0f26 0x28c3ae4c9792b2 0x5140af8369143e 0x10f41a487929b67)))) (q (q (q (w 0x15ac2a08db29b6b 0x36ce2a08da91b1a 0x36ee00480d71495 0x62431a83371711) (w 0x112c2248443055e 0x112e6dd88f48887 0x12e426086358ca2 0x327c64b8db10ace)) (q (w 0x36cc4378d1b10e6 0x2b7a47ac3471b1a 0x11ac3d9875b0bee 0x15e422f846108ca) (w 0x1a14438884f0af6 0x36346d9886f11ea 0x227a47ac6370a82 0x21f41a3857b1b1e))) (q (q (w 0x23d647a888b0a82 0x130432883250895 0x1a74588444b8972 0xd3c51984f515ce) (w 0x210c41e85b514ba 0xdd43df8837108a 0x21221bacd8906e2 0x346c1ba88891a46)) (q (w 0xb821bac8f50a82 0x73c187469d8942 0x2b9e2408d5695bf 0x6240c383ab1c05) (w 0x82c51f8cde9623 0x2b5c58883bd0692 0x14ac1b484810836 0x15ac2a0815f0a52))))) (q (q (q (q (w 0x57e47a8375028a 0x2cb21bace291111 0x6cc43a871107c2 0x17dc2fd86611672) (w 0x1aa435383c708ce 0x213c2a08b49169a 0x21dc1b887c910e2 0x2a6c34541b390f6)) (q (w 0x1b7c2c0859f03fa 0xd3c31284f51256 0x21bc23488cd1466 0x213c31b854108c6) (w 0x21d42da87c910e2 0x21ec47a88771a36 0x100c568415f82be 0xf1e2a08ae6869f))) (q (q (w 0x12ac067834f1379 0x5146ab8a5d06ae 0x210c41e857f042e 0x10f42f685f1108a) (w 0x17dc2c683710856 0x130435186a70ace 0xf1c4ae85df0caa 0x15042648d1b193e)) (q (w 0xd3e0af88f50c6e 0x177a06bc0d70e89 0xcbc34e43c79afa 0x119e192864d0c9e) (w 0xe761ce83490779 0x6240a28da91c05 0xe7474e45df8a82 0x112421e85df066a)))) (q (q (q (w 0xf1c22583db0cda 0xd1c68d856b193e 0x57c1a78d7d11ea 0x21dc6fa886e82bf) (w 0x222a0afc8f502be 0x57c1a7c8ad14ee 0x36220afc54111ea 0xe76520883d06e2)) (q (w 0x21ba2efc4e70a82 0x139c2a085df0af2 0x11a443b45df82be 0x1c466b5880e8d3b) (w 0x337a3a2cb1b0eb9 0x61c196891d0666 0xe740d9883a91eb 0x4c47a8d1b1b62))) (q (q (w 0x139c2a0851b0e1a 0x327c26c895d0ad6 0x6ce0af84bd0ace 0x21bc1cec7110f01) (w 0x14342ef83250af2 0x57c27385410366 0x57c547888a8367 0x30e42bc415f8366)) (q (w 0xa8413941b390de 0x1c461508da08bbf 0x164c4ae84e10b51 0xa84584495d8b22) (w 0x394083812e947f 0x221445f86649537 0xedc1b582771bd2 0x1f3443f86990766)))))) (q (q (q (q (q (w 0x2c942b44ad19112 0x2b5e59c85850892 0x2812588c99b0f45 0x150459c86ab15ce) (w 0x2c445818ad102be 0x57c31b8881107a 0xf3c3874ad190de 0x20ec4cd87a08e1f)) (q (w 0x14ac2298d2c95cf 0x2c462a081450af6 0xa844e98bcd12c1 0x2b9a59cc601013e) (w 0x2dfc6ab4ae79622 0x15ea5a4c8c701da 0x19c466f4b4d9b26 0x2b442a08b4c96ff))) (q (q (w 0x21dc1508de8969b 0x4c23584690eb6 0xf6c5a681b30af6 0x2b9c2b285631576) (w 0x2b460af854115a2 0x23f2573c3b71079 0x157206bc4e301ae 0x3a744b5843d139e)) (q (w 0xf1c3008c470dba 0x27cc6be870f15ae 0x2d24437455d8cd2 0x273c5a48218939f) (w 0x157458185d50816 0x19a46be869701ae 0x57c1a3854115a2 0x273e2bf859e81af)))) (q (q (q (w 0xb82568c21910dd 0x12e4671839b1b76 0x36c44e98569080a 0x35c1a38ad70c02) (w 0x2d36387815f1c6a 0x203c5c4cacd0f01 0x1f3a5e6c1451622 0x1a640c58333065a)) (q (w 0x5145e68b111c06 0x1504568825702be 0x4c5e68ad08f9f 0x35c2a08b4d0f9e) (w 0xaac1528b7e8f9f 0x18046f48a990d66 0x1504292839c969b 0x2a6435586e6873b))) (q (q (w 0x2d341a3839d11ea 0x15941d08abb1606 0x3cc0c1439d82be 0x203c3c08145012a) (w 0xe7400e80130a4a 0x2aec5818b4d0a82 0x2b440af85650742 0xe8455d8b03169a)) (q (w 0x57c2a087cf0aca 0xc84385439d81ae 0x18044e98a99080a 0x57c71a8ad71b62) (w 0xd457b46e78e1e 0x287c1f9875d1756 0x2c440a287a31692 0x35c56b870f0a82))))) (q (q (q (q (w 0x15043738ad102be 0x2c0a01ac39d01ae 0xe842b28abb169a 0xd406b815f0dcf) (w 0x1f3e0c48d7e8e17 0x3ab40af83a10e8a 0x57c1d085410f9e 0x1d146db801c8e8b)) (q (w 0xd638580d7006a 0x21bc43b894914b9 0xe74191870b006a 0x337a01ac0d70a82) (w 0x27cc233832f0976 0xd1c06b80350cd2 0x2b5c6d8403582be 0x297444940d78e1e))) (q (q (w 0x1ff42b280d6873b 0x139c56b8ba888cf 0x220423388851112 0x220a385c15f006a) (w 0x1c2c581841515ba 0x22044448467110a 0x10560af803509ce 0x105620a8a8f0069)) (q (w 0x17c4233c21706a9 0x139c2bc87a30276 0x2a34437413b86d2 0x15a4224843d0276) (w 0x57c33484bd03aa 0x4ee01a84150a82 0x4ec58185791101 0xd427384150a12)))) (q (q (q (w 0x2b3201ac54102be 0x1ebc40d813b8272 0x2544c4415f8f1a 0x14260438988882b) (w 0x2544218989100d 0x1e2447988168e17 0xb54110874c8e8b 0x5b4730836514bb)) (q (w 0x2d0c534416d82d2 0xd9452e836294d3 0x2b460f78b8c94bb 0x53c0a5819f15b5) (w 0x2a262408a8895ef 0x7c4588c11113c9 0x19c0a5819e83e3 0x203a5a4ccf71506))) (q (q (w 0x1b025a6c8831ac6 0x2f740bf80f901fa 0x58c0e9809500aa 0x68a02ac7c9109e) (w 0x78c72f46c18296 0xfbc0f785b096ff 0x52c0cf8360971b 0x2d0c5348ba991ca)) (q (w 0x1b060a786c094d3 0x2ea20f8c1f11691 0x33bc0074b43829e 0x205c5ef87889753) (w 0x30e6116819e979b 0xedc2c081fd0b3d 0x24ac03e86df13e2 0x11841c084f50f86))))))) (q (q (q (q (q (q (w 0x36541d985791696 0x346c413882d0af6 0x1eec31b8541103e 0x20d441988211052) (w 0x325c31a46df806a 0x209c25c84c1097a 0x1e4c2b38c9f1a36 0x18d601a86df053e)) (q (w 0x20bc2a08a77104d 0x351231ac0350c6a 0x150401a88330026 0x23cc3bb46358c6a) (w 0x9dc1b48c048dbf 0x24fa64bc3b70766 0x18ca691c449087a 0x6745d080971356))) (q (q (w 0xa6c137827103c2 0x21124d5c09f0e9a 0x2a5c1864ba1992e 0x29dc441880f0a0e) (w 0x2a5c53b8888952f 0xe2c6024a979742 0xb7c4d58a971802 0x19442bf82b905aa)) (q (w 0x13043f184bd1b06 0x348c2b38abb0972 0x15ac2a0822f1a36 0x35441854a978c6a) (w 0x2c1c2bc4ba1861a 0x2c1e5d0880f0eea 0x12e426086510572 0x740098db10ace)))) (q (q (q (w 0x346c64f8a970a82 0x205c53b880e9743 0x33c20f87da9a8b 0x14a429580150786) (w 0xdfc1b181311686 0xae40cc863706d2 0x29dc41e40cf8766 0x2c1c1a780cf108a)) (q (w 0xd42a0801d0026 0x346c54b86350ad6 0x22d45a640cf9742 0x27840c48bcd0a4a) (w 0x4c41808b16869f 0x1504730836313c2 0xb541a7441f8716 0x741c58541083e))) (q (q (w 0x15ac5d080cf0026 0x33e68d8a970c6a 0xd3e1eb83d90acd 0x107e25c84c11b05) (w 0x8cc55f8e311505 0xd3c00e85f109c6 0x360c2b3843d0892 0x1f6e16d841f11d2)) (q (w 0x18d454b834f019e 0x18d653b882e819f 0x2a5e4508415102d 0x2c1e54b8a7717c1) (w 0x22d258bc5791109 0x15e45a682770e2e 0x2ad238bc38b162e 0x119441787b30bee))))) (q (q (q (q (w 0x15ec53b845f08c2 0x20d440f88270af2 0x3b7a45ac8291042 0xb7c0b68cdf1822) (w 0x1f8c53d865113e6 0x2cdc25c84c30982 0xd3c1178d230ace 0x29ec4f9833a82db)) (q (w 0x367a261c4b90982 0x17c410b879304ee 0x232258bc449087a 0x2c5c2b348c985aa) (w 0x3a646904b178986 0x112453d81670be2 0x2cdc45e84d90fea 0x4c00e8b170ee6))) (q (q (w 0xd3c64f856b02da 0xd40678685116a 0xf1a0b3c5410c6e 0x327c2b38b370982) (w 0x85c5834b17869e 0x348c2f88013003a 0x59c58b8449087a 0xd431b8541116a)) (q (w 0x59e68d80cf0d0a 0x33c2b38b370895 0x59c1a78d1b193e 0x1d4c284801c8897) (w 0x18d43c98443053e 0x112421e85f1042e 0x20b440288270896 0x33c2b580350a82)))) (q (q (q (w 0x3452221c1671a36 0x1e4c2f687f50556 0x104a225c449087a 0x39ca209cb5302d2) (w 0x12e426087e314f6 0x3a72225c44b0ace 0x9642248a7b0556 0x112c59b88bd09b2)) (q (w 0x337a12cc34f0826 0x139c1e3866d066a 0x17b43fa801d0e2e 0x2c5c224843d1a46) (w 0x15040b3844304b2 0x346c64f80cf0ad6 0xd2451b863082cf 0x13941f980070852))) (q (q (w 0x12e42608651062a 0x1ef43028db50ace 0x327c2a0831f0652 0x337a209c035104e) (w 0x18ac0ec85ed0bae 0x22f426c84491b6a 0x33c2098773166e 0x59c1a78d1b193e)) (q (w 0xd42a088270c6a 0x36d468c85ec869f 0x3462209c43d0892 0x112421e85ed0fea) (w 0x33c1a7841f0ace 0x8bc4d540cf82ce 0x4c54a877e82cf 0xae416a82df02ce)))))) (q (q (q (q (q (w 0x159c25c84c10ca2 0x327c40688731b62 0x150443782191a36 0x59e0678035104a) (w 0x209469180550fe5 0x130c0b6801280ab 0x1542b38b37162e 0x21cc2b58d1b10ea)) (q (w 0x33c4068035104a 0x96443b405582ce 0x59c02a886f14ee 0x33c412856b0a82) (w 0x104c43b4055806a 0x21bc2a087db14ee 0x15420f85671a46 0x1560678035104a))) (q (q (w 0x18d2067ca8f104d 0x209c415854101ae 0x18d20b3c03500aa 0xb8417b86b30c02) (w 0x130467184bd1b76 0x2b5c0b385690972 0x209c02a85410e1e 0xbcc1c24167806a)) (q (w 0x8665598de882db 0x207c0b38b030c6a 0x209c41580550a82 0x391400e4259806a) (w 0x59c3738634869f 0x209c02a854104b2 0x2c4c6234167806a 0x1c3c06783c70c02)))) (q (q (q (w 0x18d2067c81f0cd2 0x2c0c59b86970baa 0x20ac2a080cf0aca 0x33e64d8669104e) (w 0x15043878a71078d 0x32cc41784690cd2 0xcbc62c4259904e 0x96458183a10bb6)) (q (w 0x59c3348c9b019e 0x33e02a80351056 0x22c04880f90d8d 0x2b5c02a416780fa) (w 0xe162da89e284b3 0x24fc23f8b1f0851 0x2d2209c60113a6 0x854214805f00ca))) (q (q (w 0x4c61e85f1031e 0x104c73e82b506b2 0x11fc1c8839519c6 0x35c4e984050ad2) (w 0x15471a870f0c02 0x8561178c9681af 0x21dc3d5813b0f11 0x85400e801311b6)) (q (w 0x33c2a080d71a8a 0x35c47b42b584b2 0x33c15a883d0a82 0x74c1c240d784b2) (w 0x301215ac883110a 0xe161cb822f1566 0x232c5a085d30909 0xad21f5c3eb0b0a))))) (q (q (q (q (w 0x8646a283750a4a 0xe1400e801307d6 0x2c0c2a08b4503ce 0x35c0678397125e) (w 0x180447b42b580aa 0x2f7c3bc4375927e 0x10a41ba801d0026 0xad4403883d168a)) (q (w 0x35c1cb85650a82 0x34e206bc055019e 0x240215ac38d0fae 0x274a1bac291052e) (w 0xe164978601080a 0x34e460282d506e9 0xdd61c6892f045e 0x3b6c2508aa51495))) (q (q (w 0x338c1b182b50a36 0xa8c72943eb871a 0x11e405c42a38552 0x16c2f880610892) (w 0xe345998ce702b6 0x179c69e44138e1e 0x11242f644438c8e 0x112e5928569087a)) (q (w 0x316415182110825 0x27843238443031a 0x24bc1f582d505be 0x4c225870f071a) (w 0x1c3c12c838506ea 0x33c06b838d0992 0xa5c3a6418d80aa 0x8bc69c8c0505aa)))) (q (q (q (w 0x1b72151c38d125e 0x27841bacb410bce 0xfae1c68d391cc2 0x138c20c8209006d) (w 0x2a64355864d09b2 0x2ccc23e809d0886 0xfb401f81690312 0xb54472874d13c2)) (q (w 0x24bc581856507d6 0xa8c1c68b450dce 0x33c06b818d03ce 0x79c151801300aa) (w 0x35c0678055031a 0x5a666f866681af 0xd644f984d911f9 0xe5421e85f11202))) (q (q (w 0x7542b486af0722 0x124a0c6c6690992 0x27cc1e38e53072a 0x63425c84bd14f6) (w 0x96429a85910e1e 0x15406b8669019e 0x179c6138cde831b 0x19a42ed85350c12)) (q (w 0xf341cb892f1606 0x35c0c685650ac6 0x33da067c055019e 0xd3a033ca8300ce) (w 0x18d43cc882b1672 0x1c3c56b8c170ea6 0x209c41280550a82 0x86402a40d7806a)))))))) (q (q (q (q (q (q (q (w 0x209c06b8b030c6a 0xd42a0882b103e 0x22dc13140d780aa 0x7940fb418d812a) (w 0x8cc48089ed13ca 0x10f469185f11d0a 0x112c56b85690892 0x35a420f84c91c6a)) (q (w 0xd120f3c055019e 0x279409081e506ea 0x2aec5a48cf70222 0x35c0f38565072e) (w 0x15e206bc0cf00aa 0x35c41383230e76 0x4862a08035019e 0x2d2418d81110111))) (q (q (w 0x1d8411781e703e2 0x48416d838d1a72 0x226067805501ae 0x2c0c2ed831f0f79) (w 0x35e4158669039a 0x23b445e89ed0ab9 0x22406782a10436 0xd3c02a86010896)) (q (w 0x35c3cc88251056 0xd402a80cf0112 0x25ac0ec83a68243 0x12f43b984d903aa) (w 0x305c3a98121078e 0x35c413870f15ae 0x33c01a85411056 0xd602a80890cd2)))) (q (q (q (w 0x35e5ea8d691a31 0x22406b83250069 0x67a01ac055019e 0x15618c8c3f021e) (w 0x30ac044cc271c39 0x35e0158cfe819f 0x72087cd010dc1 0x9c400e41219912)) (q (w 0x7566ad8804839b 0x38ea0ecc1d30621 0x19ac4f941e78122 0x7de01681f883e3) (w 0x86619a832f1805 0x9661378df304e1 0xd3e0be88c71a99 0xdd61178ce70be9))) (q (q (w 0x9521e6c469110d 0x331c41843eb8442 0x13dc27e807c8827 0x10f6228845a883f) (w 0x63a221c20b1cf1 0x188a05cc0b900ee 0x10de237857b086e 0x112623085450af5)) (q (w 0x5da225c4691151 0x3bc363425384a6 0x364402b86c688a3 0x33ca237c57b08b2) (w 0x3408a44bd82a6 0x3344be4115800e 0x183c5d344c3895a 0x2e605c80bc8a13))))) (q (q (q (q (w 0x323a2aec6751509 0x93450a45638aaa 0x181457a45678f6a 0x46c061817c8ad3) (w 0xcb474d40c381de 0x4c40c1456b8666 0x174e0068caa8b6b 0x1e40b88127017d)) (q (w 0x18d618e8e9a824f 0x18241a4824907f9 0x199e507883a87fb 0x43e087831319f9) (w 0x312a355c5871315 0x4443e046af8b0e 0x1c5e278883c8dcf 0x211202cc0591079))) (q (q (w 0x5542b847619172 0x1fc04a81208ee7 0x1e4e2eb88028243 0x1cca3dac13714ad) (w 0x14b2399c1450272 0xbf435a47d78912 0x2fa3f9c6770fb7 0x32ea401c249049e)) (q (w 0x2e4a45ac00f0016 0x348245ec8b5044a 0x2dd247bc3390662 0xb044174901984e) (w 0x262e1db8754927f 0x86a4d5c2c10621 0x127426349e38542 0x2092181c3030372)))) (q (q (q (w 0x20f224eca35069e 0x10ec54c44c78766 0xa54603443b8bda 0x292e2f38b74946b) (w 0x29c654084070b51 0x16aa540c2251a41 0x2a962f18dad1906 0x9ca09ac2250269)) (q (w 0x23c44fc4abb997a 0xc4c4b348f18766 0x2c1e1128e4695af 0x2c5e3b680f51489) (w 0x27f4078850108e1 0x152e2a5813902fa 0x8bc14f8c4f1809 0x25bc10a801c963f))) (q (q (w 0x18a42d2826e9667 0x169457887c68c53 0x8bc6de826f1746 0x26401d80bc95e3) (w 0x241c6d28d989673 0x1fc44ac885e9687 0x2d1603581471b9a 0x2d361b4838b1bd5)) (q (w 0x139c5a9ca4110bd 0x1b0c0458bd29727 0x21841d98b4b0702 0x7ec405884d0f8a) (w 0x20e4098817f02fa 0x2c0c17485128703 0x5ac09742e98812 0xdc6e980b505d2)))))) (q (q (q (q (q (w 0x4c4431817f00fe 0x2d146d2803d169a 0x38e419c82070416 0xf6199838110da) (w 0xba643386b9017d 0x1f1a1c0c07f02fd 0x1026073816b0e56 0x144e34a83010679)) (q (w 0x217c2898a670d69 0x2e4c436472b89ce 0x54c42e872b1727 0x1cae5a2803d169a) (w 0x1fc0768409025d 0x1026098817f02fa 0x2f40b5802b025d 0x219a5d0c03b017e))) (q (q (w 0x1cac2044ba79b2e 0x2d146d2803b007a 0x1cae1db88388813 0x2fc1f58503174d) (w 0x3a4073816b0f8e 0x9dc6d2803b10c6 0x144c3598b9287d7 0xf4204815310ba)) (q (w 0x4ba289cb45169a 0x1cac1f5851318de 0x2d3409888390812 0x2d146d2803b007a) (w 0x272419687c687d7 0x16e201ec03d07d6 0x61401e43eb8726 0x2be05785828813)))) (q (q (q (w 0x144e03f8e0f025d 0x1fc42c1c5030e31 0x1c404b820b017e 0xccc41c8863036a) (w 0x10428980e501d2 0x106451d45b9830a 0x82c1098583017e 0x16e404c802f0fe2)) (q (w 0x614431851301d2 0x144e19988390082 0x2fa2c1c3330e55 0x140a23ac07908ea) (w 0x2be0c280af01d2 0x18cc2dcc5b30d1d 0x143c43580af1477 0x1040c2886308ea))) (q (q (w 0x2be28984e70812 0x1e4287861d10d5 0xccc41c885f10c6 0x2bc433851309ce) (w 0x2bc54980be815f 0x139c020885f030a 0x9dc2c140af8a26 0x2a840b940af815e)) (q (w 0x2f422f83b306d2 0x10442f81850416 0x2bc20483331072 0xf6c203803688eb) (w 0x2d40388079036a 0x61408f820b040e 0x218c07280e90082 0x2f208fc475015e))))) (q (q (q (q (w 0x614057811f0416 0xfac5c740af8082 0x61401e8147015e 0x39476b8906817b) (w 0x2bc1f5807702de 0x47e0c2803d028e 0x39c0b780711685 0xfac0c2803d0f8e)) (q (w 0x47e08f8147015e 0x3b423acbdd0fe1 0x29dc43340bd817a 0x5d405b85410a06) (w 0x3a407387c700ee 0x4ba05bc18510c6 0x2f405b8173151e 0xfac42f811f0076))) (q (q (w 0x61401e8147015e 0x2b4546812e807b 0x6140b9816f0a82 0x51c05783eb10be) (w 0xba2056c0bd007a 0xec2bd845f08d2 0x241c0318364816f 0x1dc0ba8541016e)) (q (w 0x2b407280e70f8e 0x2bc1f5803d0812 0xf60a3818510be 0x3012056c4e71525) (w 0x2be11083890522 0x1f1a05bc02f07e1 0x2e4205ec3870712 0x187a074c1470b0a)))) (q (q (q (w 0x161453687c704a2 0x1614536411f81d2 0x390433585ce82df 0x161411485f316c6) (w 0x5bc3e38863028e 0x9344a1417581d2 0x347c1108adb05d3 0x5bc3e3817514ba)) (q (w 0x51c43180e9023e 0x47e12e830e81d3 0x30c45a0834d0f8d 0x4c3be416f8b0a) (w 0x161463c82b9152a 0x14ec252416f82de 0xd8c329890301ba 0x5bc0bac2d50fd6))) (q (q (w 0x236c3f8416f8b0a 0x3a40b7880a87e3 0x93466340e9828e 0x291c5d1416f84a2) (w 0x5bc3e3840983c6 0x5d4074822f1286 0x20e2074c1470b0a 0x8bc65b82a3192e)) (q (w 0x144e0dd8617028e 0x7de13881f704dd 0x144c3e38221181e 0x144e074814702ea) (w 0x2f5c4368dd110bd 0x1d6429e8c6110ba 0xa4c1a48a5d06c2 0x51c11788630492))))))) (q (q (q (q (q (q (w 0xda41c38dfe8b07 0x51c11782d506c2 0x30ac2c187c68b9f 0x144c11782770b9e) (w 0x7da289c14701d2 0x8bc28985839852 0x82289c0e9028e 0x302a30ec9270316)) (q (w 0xa12523c901048e 0x1874142c759004a 0x21940e98e110d32 0x20e43f8880b01d2) (w 0x11d230ec14707e2 0x291c49344759a82 0x187423a8337065a 0xfc441c838d0d32))) (q (q (w 0xcb46e343f1828e 0xa160c5828488eb 0x9dc30ec02504c9 0x1fc414283bd0042) (w 0x10a142c475028e 0x9c1de8dc90316 0x74c43280e91202 0x202c1968333050a)) (q (w 0xfc443687f110c6 0x31d44fe4043828e 0x249e6a0830e850b 0x10e3f880431c21) (w 0xe2423a89271015 0x21a2493c1470086 0x74c43280e9050a 0xcd423a886b124e)))) (q (q (q (w 0x51c0218389017a 0xfc443687f11016 0x20e2021c7f117f2 0x3a60a38043042a) (w 0x161a142c5130085 0xe3405e8cb71a12 0x2e3a1f8c0af045e 0x301414e87591cba)) (q (w 0x10c14283f1045e 0x10e07481470c2e 0x3a61c88a1d0d65 0x302a142c22f132d) (w 0x9ac60243f18dba 0x144e1018ae484d7 0x9cc2d68407016d 0x2de2e681e315a6))) (q (q (w 0x10c4338285028d 0x8bc61387c68b5b 0x219c4358c6b18ba 0x1caa493c1470086) (w 0x18cc523c277053e 0x2976538804310ce 0x291e0218a4710cd 0x249c661898114b9)) (q (w 0xa7c2c145ad8b5a 0x10c4338147045e 0x20e410a81468b07 0x2bc22c1c5ad0b06) (w 0x10c4338587184e 0x160e0a38583045e 0x37744c783691c01 0x3a461687c716ea))))) (q (q (q (q (w 0x219c30081470b0e 0xac46f445ad8086 0x218c55a84050a06 0x1acc35b84c11072) (w 0xac602188670c02 0x20e41568e5b0eb1 0x1f1c1c882b0880b 0x10146ee42b1828e)) (q (w 0x219c2c187f10562 0x8a410b85870086 0xfc2202c1470b5a 0x18042028cb3071a) (w 0xfc60218867028e 0x1016342832d1b9d 0x1012259c1310965 0xcbc43544059986))) (q (q (w 0x1f1a202c3f1080a 0x2dd411485e7131e 0x161c0218867080a 0x330c3524405828e) (w 0x263c19a85f710d6 0x51c2028369017a 0x21b42c3804310ce 0xf4763440587e2)) (q (w 0x160c3f8868d18ea 0xfc466184051072 0x21b442f85630f3e 0xfc466184051072) (w 0x20e4599875887e3 0x2bd2260c147080a 0x161c26086b91496 0x10c43384051bde)))) (q (q (q (w 0x13061f8886b028e 0x1caa1f8c3f110d5 0x2db45424405880a 0x18cc22f830110be) (w 0xfc42e4840504ee 0x10c43385870982 0x107c4f883b287e3 0x15543cf803d0efa)) (q (w 0x21343e288610aa2 0x130633a8ea2880b 0xf43cf837d0a9d 0x21ac63b8d950766) (w 0x9e4202886d0982 0x21343e2886104fe 0x217c43185030fe2 0xedc2a0804310ce))) (q (q (w 0x117c42f857d0af6 0x1d0463b437d8b06 0x2ca202ccb303a2 0x155442e879f02a6) (w 0x20e4202886d0a8e 0x15ec2be854106fa 0x10c433814710be 0x129c29f437d88be)) (q (w 0x1e7c1c5815306c6 0x15042a3855510ba 0x117c42f847f0af6 0x21c22c841b10da) (w 0x219c202845f0eb2 0x129e4db8864880b 0x15f4202896f1071 0x51c1be875910be)))))) (q (q (q (q (q (w 0x117c2c187f10086 0xac40438df086fb 0x8a413b820f04c6 0x265c10d88f9042e) (w 0xfc40218867028e 0x98a043c5830fe2 0x98e13b82af004a 0x1f1c1978da310d5)) (q (w 0x18cc158c5b30426 0xb0c185426384c6 0x24c13f8279178e 0xbac130859f011a) (w 0x252c3e381d31312 0x16cc6d1886b0bae 0x21a402188671016 0x23641c85830fe2))) (q (q (w 0x234049cab30c65 0x8a41318839011b 0x10c4338147042e 0xdf42c187f1010e) (w 0xdf4043808c84c3 0x984021886717da 0xc2a046c83907e2 0x1bec21986a30c72)) (q (w 0xedc12d8b8508b2 0x16842cf84a907c2 0x1f1c0e983db05d6 0x21ac2eb894b0baa) (w 0x1f1443085b31b46 0x219c431880b109a 0x160c3f888690086 0x234049883910da)))) (q (q (q (w 0x2fb41be80871072 0x106c5ec804310ce 0x9842f785f70bea 0x3564253408d87e2) (w 0x24e22e83dd04ca 0x9dc0498b210049 0x106c04682b10c66 0x21c1308bed0bea)) (q (w 0xfc402188671016 0x962c187f106fa 0x219c3e382ab18f5 0x4c1a140878086) (w 0x32cc0a3838d146a 0x34f2046c04310ce 0x23404386710c02 0x51c012804310ce))) (q (q (w 0x19c46de8cc6810f 0x219c0a3802518ca 0x21c6f5408d8086 0x3b1a046c08d06d2) (w 0x24e4318ab50a06 0x24a12dc5030c65 0x10c433866f0c02 0x1fc40438839004a)) (q (w 0x2c4c632408d811a 0x10c43380871072 0x3742524087811a 0x1bca046c4b90a6e) (w 0x31c16585810e0e 0x74c185830f0b3e 0xd1c405868b0cc2 0x21c43680250c6e))))) (q (q (q (q (w 0x51c2eb886b0b66 0x10c43385cd10ca 0x24e0a38def017a 0x2f42e6822f04b1) (w 0x10c4338347124a 0x3760a38093003a 0x9dc6de85cf0049 0x8bc021886703ee)) (q (w 0x9860a38093003a 0x161458387eb0759 0x21c01283eb04c2 0x3740a38093003a) (w 0xa6c104826e81bb 0x24c00e822f01ba 0x24e0218867028e 0x219c23a8a350025))) (q (q (w 0x3760a380930086 0x35041a0870512f5 0xc3206ec14701ba 0x2e140be81810196) (w 0x21846a08b4b076e 0x21b4405884d0f8a 0x3ad2065c839010e 0x21b44b78759007a)) (q (w 0x32e41c80cb010e 0x32c130ccc70039 0x84c049814701ba 0x98e4e785f281bb) (w 0x18141a8844704a9 0x19ac3e383db0452 0x9413188630cda 0x175c04985b3028e)))) (q (q (q (w 0x202c0e988670baa 0x98402180dd1296 0x36f206ec093028e 0x16140ba4261919e) (w 0xd8410b88d510ca 0x32c15287c705aa 0x10c43380251016 0x83c13b8093028e)) (q (w 0x98400e40cb81ba 0x9404980dd0196 0x24e0a3804310ce 0x2354432858516c5) (w 0x1f1c16a8361042e 0x202c15582a5017a 0x51c0218867004a 0x291c3f882770126))) (q (q (w 0xae44dc40bd9bc6 0xf470840cb9016 0x1d64140861c807b 0x3ad440581d3007a) (w 0xf6043886d1072 0x384423a818b15d1 0x3760a3804310ce 0xd9c10b808304cd)) (q (w 0xf406e87590966 0x32c40581d3028e 0x18cc2c28a70807b 0x24c05e803d10ca) (w 0xf60218867004a 0x2c7c1b3814b0759 0x7840de88e5120e 0x11dc5378b0f03ee))))))))) (q (q (q (q (q (q (q (q (w 0x1814663863310c6 0x24c117826f0c5a 0x219c05e8025010e 0x51c01e87f10086) (w 0x9c42e9809a8107 0x15c4550853e810f 0x2654032864b10be 0x117c0438acf11ca)) (q (w 0x9c401680830c66 0x94049822f04de 0x1fc405e804310ce 0x300a012c147007a) (w 0x25f201ec393071e 0x285c06484ab00a6 0x5fc00d8ed1153e 0x15e41ff813702fa))) (q (q (w 0x13b403e40438af6 0x82c013408389d2 0x25fa049c3bd010f 0x80400b823b05e2) (w 0x4741db80c30236 0x195c35140bd8302 0x3262c28b9e8187 0x2e9467b86ab0e49)) (q (w 0x8bc0f58aab03da 0xe441ca85c28197 0x170a065c1df0196 0x22b206ec1df05fa) (w 0xe2442280cb141a 0x32e06e83930f56 0x37606581eb1555 0x1c940ab814f06e9)))) (q (q (q (w 0x161c0f580dd01b6 0x46e0658cf703da 0x51e0a5814f0e49 0x8841b082210235) (w 0x8bc681411b8196 0x46c67089390e4a 0x37406581df1126 0x9242e140cb83d6)) (q (w 0x37617e826f1856 0xb6460080af18cd 0x34d208dc893059a 0x8bc08d88450196) (w 0x170a065c0cb0632 0xeca08dc31d064e 0x110c2e140bd817a 0x9d404b82b6829f))) (q (q (w 0x98e116826198fe 0x32c01589f5190d 0x8b4030835e84cb 0xc5c01582650372) (w 0x234c17e80cb062a 0x46c0658317029e 0x88406e83608237 0x32c18b83150236)) (q (w 0x290c0c884d48197 0x46e080880681bb 0x53e43b8145105d 0x2582132c0530d75) (w 0xd5a158c1bb0c1e 0xa6c5d142b78582 0x8841c48d808597 0xdac36142f18522))))) (q (q (q (q (w 0xc340bd8bd306a6 0x83c47c431793be 0x81446943518436 0x2dd21afc22f04e2) (w 0x33521bac6b5143a 0x2e8c357437d8212 0xd7c1178299012e 0xfae0328c9c87c3)) (q (w 0x10ea1f8c2950e99 0x3214434440592da 0x111e27887468887 0x20e223ac6c70105) (w 0x2212252c8470cce 0x89c12a44a79492 0x22b4141884a8967 0x395465a88848973))) (q (q (w 0x8cc4c68bc88983 0x1c03980488a6f 0xca44b5874c8093 0x1841b28065059a) (w 0x2c4697406180c6 0x18604e8061194e 0x18e6538ab31081 0x89c124824d0e85)) (q (w 0x1b41ad84b280e7 0x11ec5d8861100ea 0x2ab4039818f0092 0x2ea43a6822700c2) (w 0xca4195832500c6 0x2fb2024c2cd05b6 0x89c02485670b0e 0xca419280630e9a)))) (q (q (q (w 0x34ba024c2db059a 0x1861e983d708f6 0x341403088ef019d 0x12618a8049045a) (w 0x6fc192831304c5 0xc54116810f019e 0x1b646d884080c3 0xc942e1874d1572)) (q (w 0x162039c2cd0652 0x33bc192801d1d72 0x126024806100e6 0xc9400e801316d5) (w 0x3022030c2f105b6 0x1172039c2db064a 0x13e449686bd1512 0x1a3407784e70a02))) (q (q (w 0x244432b8bdd002a 0x221c445878110de 0x254444887f0f9a 0x1a346128ba912b2) (w 0x1e0443786570a96 0x21fc3e688871116 0x15bc00e89591112 0xb6416d82b900c2)) (q (w 0x4c0e181bb059a 0x1cc192831505e2 0x1ce11785ee80c3 0x35242ca8959194a) (w 0xb34190874d19be 0xa7c653406180c2 0x1d456e889280eb 0x13fc65288fb111e)))))) (q (q (q (q (q (w 0x226c440878512b2 0xc942c881c30b26 0xee41b040b18646 0xc6c1788c951a42) (w 0x2564652410f8642 0x89e190831b1a92 0x43c113838909b5 0xd2030c0610162)) (q (w 0x31dc4fb40b18ade 0x1b7433e83230162 0x202087c6b30d6e 0x2063f1864d0a5e) (w 0xe72113c3b91805 0x24642a0826380ea 0x316c1cf839b044e 0xc841138e350ade))) (q (q (w 0x43c1cf83a10736 0x1c842b68d1c821f 0xa7c14e83230b86 0xc842ca831b1806) (w 0x43e0878609021e 0x1acc33e80b11b55 0xe7c30486b70382 0xc8424542278646)) (q (w 0x1e32087c10f044e 0x21ec2b7886b140e 0x247466042278646 0x3102166c31b0642) (w 0x6240c387691292 0x89e11387af059a 0xb340c48c170ed1 0x18441982270a8e)))) (q (q (q (w 0x10a166c10f1166 0x151c3f088591132 0x18441987af1166 0x1844198227059a) (w 0x305c3904227821e 0xa741318c02859b 0xc8c68e84ff059a 0xc6c19087e70a8e)) (q (w 0x98e00e810f044e 0x15e403083230e75 0x7408788350a8e 0xa4461d42cd80c2) (w 0x7413182cd1bee 0xbc61488cae859b 0xd6e2bc83231291 0x10643058da70a7d))) (q (q (w 0x11c2e988ed00ca 0x11e0e1809b08fa 0x11c4e48b2713b1 0x161c2a089490a2e) (w 0xfd4190809f0bba 0xa44112826f03d6 0x1841ad82f10ade 0x7ac04d40478646)) (q (w 0xa441128cdd04de 0x11a42534047808e 0x20d436b87b080cb 0xe7603f86d685e3) (w 0xee64b489c90755 0x2aec13882471951 0x70c0e080471caa 0xee44a4857d0522))))) (q (q (q (q (w 0x95c166835b0646 0x1db2023c325021e 0x25341788555172e 0xd6c19180471392) (w 0x95c1668061021e 0x1fc61d4047864a 0x11e148804706b7 0xd6e413835b0dad)) (q (w 0x1a3c63a856f0149 0xd6c3d189c90eba 0xa444448827117e 0x15bc5cb885e814b) (w 0xc8c65780a486b7 0x1840238291110a 0x70c4c34047864a 0x181419280470522))) (q (q (w 0x2965bb8047808e 0x316c3f388cd1aa9 0xc940878227178a 0x95c5f185c319be) (w 0x294023831b0642 0x16ec1928262821f 0x95c190810f0ade 0x43e18d80a5008e)) (q (w 0xc9416683210b75 0x29402382570ade 0xeec60142278636 0xb36593889284c7) (w 0xc8462d826300ea 0x43c18d80a5008e 0x3a2a023c325044e 0x1e04413809506b6)))) (q (q (q (w 0x744ac801d0026 0x72023c061008e 0x11b422d40618526 0x743ca875080eb) (w 0x29603f8095010a 0x3482087c07f06bd 0x30ba113c20712f6 0x98e0f68c1d1796)) (q (w 0x24ca18dc02d12a5 0x279c121822719be 0x2a0c17e820705b6 0x30b2113c2db0632) (w 0x7bc4b343218382 0xc9615086328647 0x2d5a1adc5d70c65 0x19a432643b98b2a))) (q (q (w 0x20605880808777 0x274a0b7c16f00e5 0xd4476543d39a5e 0x37e06f8dba86a3) (w 0x2e821ebc58b0a25 0xf4402243f5830a 0xc0e1828302808b 0x49a182c3c30985)) (q (w 0x132406e4127830a 0x2de14d80b681bb 0x1120acc3c302b1 0x234328404588ee) (w 0x11de1c683631386 0xe461ca839119bd 0x1ad2245c1571a49 0x9746b244b38722))))))) (q (q (q (q (q (q (w 0x136e1dc86b68987 0x9a289c2771b95 0x2d40bc829901ce 0x142c09740b5830a) (w 0x2d40b5851780f2 0x61401d836106c6 0x1fc04a875b003a 0x2d6085817f143e)) (q (w 0x5ae19681870125 0x1fc04a8c3b0039 0x225c01a86b08a97 0xef201ac5970b2a) (w 0x23a2b1c291135e 0x3a047c38d125e 0x28622b6c4851946 0x15f441345819a56))) (q (q (w 0x167e4ca835e8b07 0x93468382fb0e99 0x26544a1827118da 0x16c40d081e30462) (w 0x125c3278b8d1196 0x28142c284a109c2 0x16b62b78ca30162 0x2e622cfc59f1895)) (q (w 0x173e62e856d0b9a 0x30cc06489cb18f1 0x15b45e2822502de 0x30aa2e9c5850b9e) (w 0x17c22eec62d0bce 0x23bc14a8631193a 0x312a305c605044a 0x185454c46118a6e)))) (q (q (q (w 0x18e668382708c3b 0x72c3154661932a 0x2f64301843b0c62 0x2b4c22f8cce8397) (w 0x308c465820507ba 0x181400e856d0b9a 0xf542b78a990b9e 0x2e445b83b68b9f)) (q (w 0x740238059081a 0x14dc2e982e10026 0x6ec126800d132a 0x2b6430a84790852) (w 0xf641e885cf11a2 0x2a6459287f91206 0x139205cc3d50ade 0x26541f9827117de))) (q (q (w 0x9341238b9f000e 0x2a6424b8b250c2a 0xf4405c83d50ade 0x2aa427243d9896e) (w 0x11e600383f3081b 0x8d22e7c56f173e 0x11e612b85cf08f2 0xc542e7c02f09c9)) (q (w 0x77c6508273033e 0x11e400e829b1a2e 0x2e406f849705b6 0x15b425b83d11206) (w 0xf5454c83d90c0a 0x2f3c13343158ade 0x203223cc6a30a8e 0x207230ac77f01e6))))) (q (q (q (q (w 0x11e4315c78f01e6 0x85c04a8bdd0c2a 0x2e7c4c6836488f3 0x4c2fb84790ccf) (w 0x18142b6859f003a 0x44c27244799532 0xd645cf800707e6 0x2edc2cf801308f2)) (q (w 0xf64302856d062a 0x15bc54c80b901be 0x2c9425b83d507a2 0x125c32686551206) (w 0xc5654a87808173 0x8b43708dc31809 0x20f41b88dbe87a3 0xf66445886f104e))) (q (q (w 0x227441a80430f61 0x10e43e885b0fca 0x5e223cc07702ed 0x125e0b0815d00b6) (w 0x247225bc6d302e5 0x16b45df466f830e 0x2e4386868309c2 0x40c1ed46a585b6)) (q (w 0xf6c2cf8bc08d57 0x15bc61881030ada 0x1a9416d895d0172 0x40c34d86aa8207) (w 0x384a081c95d0172 0x5fc3cb81310726 0x2f7c40680a51756 0x29616d80b10ade)))) (q (q (q (w 0x1db234dc3931d61 0x1dfc04a869b1756 0x2e407580b1014a 0x25740f4874d05be) (w 0x4c00e83ef0b62 0x2962b78103171a 0x40e1ca8cd90d6d 0x30644c682290191)) (q (w 0x16a42d8820913b6 0x15bc052865309c2 0x239c3b540a592ba 0x193a0f4c7530eaa) (w 0x194c27085a90d26 0x182436d86b687df 0x276c1f78c790ba6 0x13842d485b10412))) (q (q (w 0x2574058856f0ca6 0x3a445ad43ef814a 0xb8418985b08b53 0x2941f784e10942) (w 0x182430f86b685c3 0x1a4c2d545d38162 0xc4e32683130c3f 0x1a0c2e9834d0e99)) (q (w 0xfbc4ae80b90626 0x203a189c2e10c9a 0xe7c35b4315862a 0x84c3a6833d0c26) (w 0x2c44b385ab07b6 0xfbc189895d0172 0xe7e170864d0cd2 0x6ec0f182350191)))))) (q (q (q (q (q (w 0x1d3461981f28ba7 0x25742b7839f0ba6 0xc4c5db800d0012 0xe7e1f780a505c2) (w 0x15bc0f982250191 0x1c34536874d0c3e 0x2edc004800d073e 0xfbc170864d0626)) (q (w 0x29605c895d014a 0x7ce4418415101d 0xb8603c89291531 0x21dc4178d6b0f11) (w 0x35ac4134313902e 0xe7e437880f0f02 0x15b41f7c22503ed 0x21dc471882e882b))) (q (q (w 0x113422085ec8ba7 0x328c0438d068883 0x11a418940878ade 0x128406f8652889b) (w 0x184e4b4857a81bf 0x37c075816102ee 0x113430e83cf0882 0xce419a83a9073e)) (q (w 0x6ec65b82310d2a 0x15bc3088087082a 0x17cc05280b90162 0x1c2c46d8a96810f) (w 0x6ec65b8217066a 0x37e043801d014a 0xc4c226c09517e1 0x106c00e80130ade)))) (q (q (q (w 0x8a411581f307ca 0x15b400e80a5042e 0x11341cf43e58ade 0x17d429b841b0626) (w 0x7406f83e5173e 0x21e2b780870026 0x187422081771321 0x8a41ae80eb03e6)) (q (w 0x28f4009801d042e 0x128429b8611173e 0x31e4341870d0dd2 0x2e4058856f010e) (w 0xca46904087814a 0x28b45cf88e90452 0x63206fcca30a6e 0x26540bb818f0566))) (q (q (w 0x8d41d48441131a 0x7405884050c3a 0x37c00980eb008e 0x15bc05c80871a4e) (w 0x28940c642b3842e 0x10ec54c818f079e 0x914123816102ee 0x6ec12082430456)) (q (w 0x7405882170566 0x37c00980eb008e 0x15bc05c80871a4e 0x256c539814e831b) (w 0x9440bb809502fe 0x17bc4c6805f0bee 0x63465b8b9f0bea 0x74075805901be))))) (q (q (q (q (w 0x2e4058856f0026 0x37e04380471a4e 0x6366968a2b02fd 0x243c2b682250c71) (w 0x1844043818d00fe 0x5820c7c56f01be 0x2c1c1d44161931a 0x64c17081768567)) (q (w 0x2c4075818f096e 0xacc69381610172 0x11c06f856f0c22 0x19845cf4161810e) (w 0x584193856d044a 0x21e2b7808701be 0x37e51683290d05 0x194c51e8d4b0c25))) (q (q (w 0x64c22f803709c6 0x11420c8975013a 0x2cdc01f83ed03e6 0x24075833507b6) (w 0x7400980a50162 0x2e7c11a80df042e 0x18142b685d70172 0x21c65181cb1532)) (q (w 0x2f7c3b8403f8ade 0xb7c32941619236 0x1141d5418f8942 0x1c341f684d903e6) (w 0x63c0b0803f07b6 0x2e7c11a821701be 0x18142b680a50172 0x15bc65181cb1532)))) (q (q (q (w 0xfe043801d0026 0x1141d48b950b51 0x1a0c26c84e1066a 0x15b405886e9176e) (w 0xf6c00e8a990c0a 0x3ac65180870396 0x8cc00980b9001a 0x16a206fc56f007e)) (q (w 0x58626c84e1008a 0xca438641f38ade 0x11c1d4817703e6 0x2c4119805d01be) (w 0x34075898d003a 0x2e401f83db0026 0x72c54c86050ada 0x176043856f1946))) (q (q (w 0x5dc19481610e19 0x2c40238a4d0752 0x34075898d003a 0x15b405c83db0026) (w 0x328c0e58a990c0a 0x17d402f80870ade 0x1fea02fc03f00ba 0x1384022820d08be)) (q (w 0x1764009801d09b2 0x18142b680b907b6 0x15bc65181cb1532 0x1742fa841b010e) (w 0x23aa022c03f000e 0x1c3459b84e50416 0x176402f8113008a 0xfc003800d07b6)))))))) (q (q (q (q (q (q (w 0x15b405280b90026 0x328c0e58a990c0a 0x184a01fc56f010e 0x64c00486d50dee) (w 0x8c4139809b00f6 0x81c22f8503073e 0xcd41ad82b31856 0x2e437486830672)) (q (w 0x15b401f859f0536 0x328c0e58a990c0a 0xf62022c56f010e 0xc9c04c82b90756) (w 0x349c194819f00aa 0x167c0238ca11a2e 0xa6c02281df04e6 0x2a64302856d007e))) (q (q (w 0x21c2b78ca30396 0x11630a8180807f 0x176004800d0135 0x25400e822104e9) (w 0x3b0c3a8405f80fe 0x172043c80d103a 0xa6c138825904b6 0x28bc128874c81bf)) (q (w 0x1a2a0b0c941097e 0x1e320f9c68d1186 0x7cc40d887b1ad6 0x7ce340839f0626) (w 0x8364428bfd1111 0x11244718167118d 0x21d442987d5102a 0xccc619856c846b)))) (q (q (q (w 0x15bc0f9425b8026 0x195412d81f28567 0x15bc052803f0dd2 0x21d4674887a84b7) (w 0x3654446823485c3 0xa1c18b423599d2 0x216444c8849076e 0x22c11a881b0fc2)) (q (w 0x7ec17088e30122 0x4c2588c330ada 0x1a040f98b270af6 0x3b440b341f388d2) (w 0x231c34684fb09ea 0x2154455814f11c6 0x205c44887d910ee 0x1ba432a81f3105e))) (q (q (w 0x29401f856f04b6 0x1ba432a80a5041a 0x72e0e58ae082cf 0x238c00e807f121d) (w 0x21bc41381f39b6e 0x8d651c8876841b 0x7cc417873b15b9 0x23045934235846a)) (q (w 0x8d610682351142 0x8d441981f310f5 0x17dc304856d064e 0x7ce2b781cb1532) (w 0x146c32485cf121d 0x6d41938c3f0222 0x1b6c12184250ada 0x181c35b86b10bda))))) (q (q (q (q (w 0x349c0f983cf17b2 0x29405c80b102ce 0xfc31b80350396 0xca40b041118ade) (w 0xd405881110a6a 0x4462b78637007e 0xeec0b084d913e5 0xfc01a80b10cd2)) (q (w 0x1de20b0c56f0c6e 0x4c1d98807152a 0x193c15c856f0b3e 0x270c35a8369145a) (w 0x59e01f81110162 0x106c1d9809511ad 0x1ab426381cb0bda 0x167c00e837906d2))) (q (q (w 0x18dc01f8035056a 0x7ce088818f0ade 0x21243bc8a231089 0x7211ac83d1086) (w 0xd8c0988a290b3e 0x33a4460425b872e 0x287c3b442878d1a 0x231434642b5850e)) (q (w 0x7ca15ac2b51156 0x4442b7803f04b6 0x4a0b3c1670c92 0x2b0c1ac833f1856) (w 0x8cc33341f38d6e 0x23941f68afe84b7 0x18dc01a80b904b6 0x1ab408886530ade)))) (q (q (q (w 0xad212dc64d007e 0xad60988cc90312 0x2cc090830d1d3d 0x181c1ed841908fa) (w 0xd405c80b1056a 0x4442b78637007e 0xcfc4f080ed014a 0xd408581cb02c2)) (q (w 0x194c15c856f0c6e 0x1ab408889fb0caa 0x96c272864d007e 0x2cc186891a8167) (w 0x27ec32982b9031e 0x96c27280ed0222 0x1b8400981128167 0x96c27280b3000e))) (q (q (w 0x84c10881f30d5a 0x63c01f80b1040e 0x27ec326865302c2 0x167a059c11102ce) (w 0xf4205cc1110ade 0x762089c15b1db6 0x206c452878d01e6 0x195415c84e70d1a)) (q (w 0x29408889fb0c9a 0x4c26c8653003a 0x29605981610172 0x15b2059cac10e99) (w 0x44405280b30206 0x15bc31b803f006a 0x64c0bc40358162 0x2bc19e403f81d6)))))) (q (q (q (q (w 0x29616d803519be 0xb6c05280130681 0xf1c286803e814b 0x1a421483cf07aa) (w 0x92c2c283490226 0x301c0578a350526 0xb6c16f8cdf0ade 0xd9405880350c8e)) (q (w 0x16c64e403f814a 0x181412a86310be2 0x137401b405b854a 0xf1c04e804b09be) (w 0x339c0d183cf1392 0xd942b780690852 0x102c20640378026 0x1fd459b8697078e))) (q (q (w 0x7d419d805b006e 0x337c2c8856f0b0a 0xd9416d82df0c96 0xfc00e8013014a) (w 0x252201bc0350c8e 0xda01fc57d1516 0xde01a8cdf0452 0x1054025c0130675)) (q (w 0xe241c98bb30b0a 0x191c16d84b3006e 0xd466f80b10ade 0x1a0c34a84e4806f) (w 0xf3c1ea865107e6 0x68c2148cc90942 0xe4c4b58edb00d2 0x15bc114858506c2)))) (q (q (w 0xdc60c80b10206 0x105201bc03519be 0x337c148805b8b0a 0x1a62b78047006a) (w 0x201204ec61517b9 0x11c052c8e30dbe 0x15bc0238095013a 0xdc0348013003a)) (w 0xd3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1425561),(12,79792682979110599140712462),(14,1425454),(16,869297544030847121),(18,14362787926),(19,1026919682966642856),(20,222852179429249994760906686470),(24,96768768532615),(26,133605831139508),(27,1094492919501848744),(30,68915745429563624255717533),(31,1116976278860996688),(33,76170370253893076291166300),(34,981884784526180366),(35,1581239),(36,9298280512273448853643),(37,864791196094283944),(42,64986515114354248252702858),(44,105565397712943),(45,601707473676558114044043976872),(46,9866182799),(47,102815948390415),(48,97318390079534),(49,16175112384),(50,8855401009270236061777),(51,1094478076094898315),(52,1094492919904501928),(53,117660630597718),(54,125906967207983),(57,129757540212911),(58,62127104729102),(62,15052993570294320398402),(64,134156727894237),(65,123314123386405015691821122),(67,9298140897933603381302),(68,68915671624570731549229206),(70,121510397894811),(71,9334921798841533825192),(73,8412584595705812050080),(78,981884784526180399),(79,1117025214175502509),(80,102265051545696),(81,1085473625686122641),(82,837769596450332686),(85,139104395952309),(86,14564335713),(87,106115422871725),(88,16309264599),(90,2542584437341205532708640919624350999159455770),(91,8892371099301103132841),(94,247614606660370547220483850250),(97,563016481593196636),(100,1094501717675163786),(101,1080966727188471920),(103,68915671624572380950904982),(104,8117414157133615882380),(107,824254950485975175),(110,8043600134497370824774),(111,4888630235814717804370207823962259),(116,1139540460647653546),(135,102816082632719),(138,117657945956491),(141,864791189852258327),(143,30239858278415),(147,4462667441652123926058495919726737),(148,2028404388097574195309809747845126),(149,986399930166952070),(153,9664462870),(154,96218878451854),(157,50031470288921),(163,8855279414832968810608),(164,282277532887434866873424109578),(167,1080983769819512859),(172,2332724718724998253256490438705158),(174,119859250954395),(175,9150404801464227528795),(180,76473745663674068514472104),(181,8412584595705207955609),(182,2515308499047396165929477815418908),(183,124257364730029),(186,1094498968627798197),(198,119859250954254),(200,981902378725490711),(203,8966158068996791148678),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(213,53199119357155448965939336),(217,1117012564556611674),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,23757373539),(229,9335137994166723362996),(230,96768432914478),(232,1139543762806513837),(234,69520097636370898410143791),(237,10847144907794660253702),(238,10847144912192706764806),(243,282270278373146871828672798730),(244,9298023806542314602512),(248,1121529912375287977),(251,8486322025807343861928),(252,1035927981128999046),(255,891353100192596835057327996998),(262,981886985630457952),(266,12550791233),(268,9187505475537081852076),(269,139104395854000),(270,10994529716347483832364),(271,1067477918874558642),(273,4929100957977402469016370397888576),(275,1094477526070411414),(282,9150666050927229861952),(287,13429792699393166245964),(297,71636972226331059042861204),(300,8597218666330316988586),(302,3288653839),(303,4612231017211466883163),(304,594269253753459172555980325003),(305,8523413693229625106605),(306,117570803266390011985125382),(309,6936818041613878354063),(310,53199193189111658608508943),(317,8965680623108684742715),(318,1094501717406695558),(322,1139543212044017839),(323,9150620972045237649521),(324,1121513967241756758),(337,9335146982121907019948),(339,8892312527214696603738),(344,9335169526511208628397),(345,614090803521196144193522827380),(347,517946396431958042),(349,129755929501869),(355,11289668611578937106450),(356,11289920813158069854226),(357,1085494515534741673),(358,131956764057688),(363,1099011913835520147),(369,2434136767347830231678982132613144),(370,1089971177462849682),(371,1089973376486105234),(372,1094501714923724970),(375,112434676557185976996888658),(376,1135009371148746766),(381,139102986346675),(385,544759813944144032382082695302),(386,2028471242300489109506482273075206),(393,8855419042366147985520),(394,100065759461426),(395,136123914217843328727649065152279419633670),(397,1094477526070321287),(400,9335142475223409205418),(401,1040455772226838663),(402,1085495067505189009),(415,136352328237208),(417,136351657074840),(420,13557440685),(422,15503999145),(423,102265051111446),(424,9335137994165515092113),(431,102816082632846),(442,76473487305652255388516522),(444,8043627195683594010770),(446,824242854582894678),(448,1171482),(450,9335169526511208825020),(456,1139535512979595432),(462,9597050909),(469,9298276025714171052129),(476,130304208887976),(486,133048558297169),(489,9150670557827942711496),(491,277330306866150144393750085666),(495,53332153016342),(496,8929206019210272383121),(500,8043645193034236928064),(501,119860794843279),(503,8486322025807343886504),(504,72846193157825370428661928),(506,534852967607865303783185719431),(510,139102919205037),(516,1040455770481967273),(520,1139543212178243760),(521,8929070905174136864826),(526,4243192539749491818523),(527,123314123386405014953541657),(528,134702725243055),(539,62128917159984),(542,1044962118283689998),(545,1089988765218627609),(547,5608458770086332391440),(548,6510305357),(549,1090003058870198353),(551,8892321549808993648780),(552,123615100178949695544049670),(561,68727060889677),(563,94012271190042),(567,170157800778008366903696169689291595825158),(568,284756435575738605669514952710),(570,16617317561422626556905373725637033990),(571,76473561196225635710099634),(572,66497856833785376934101137),(575,14295900304),(577,2271877479334687806636249575604240),(578,981883686357368970),(579,9335174029561080512725),(581,986391134678147211),(584,12470404365078758055954),(585,1139544862318100653),(586,12470512453668838203410),(587,544759510679549847462451773586),(590,119859250954262),(591,1099011914909573335),(594,73148055830977081713885206),(595,1080981568514555993),(599,112434676557185976996626482),(604,9298239982621621100591),(605,139104597057709),(606,68916852234211894783967389),(607,1139547611231649980),(608,16107307089),(609,47832447197199),(613,8389140539),(621,9335043396581228634280),(641,1085492868750647441),(643,544997684231815238),(644,1139543210836074669),(645,1026940026482163865),(647,1121521666105114777),(648,132505111208081),(649,96218407903247),(651,37887358994123156042020519912664047752),(652,819754099772031030),(658,1117024659184558172),(666,1139547611231699126),(677,11812577295),(679,123314123386407213708361757),(683,2515266406971510306941989988876316),(684,1139544312226996437),(685,139101979648157),(686,9335174030110903435477),(687,1026942225773822109),(689,869290946961080462),(691,1121528813870252205),(692,1121528813869990061),(693,1089977224239718514),(694,119858848432296),(698,62128917241870),(704,981886983817371675),(705,102260487618618),(707,16242229475),(719,1017933375103951017),(723,128106460790951),(726,1099011915245084847),(730,10402054158),(731,56630755123222),(732,15637356632),(733,981883686357368922),(734,950361788171845811),(735,2535600816102142132265419658395682),(737,1080962878159519856),(738,8966158076695654613196),(739,1080969470195466304),(745,1080983769819512846),(749,1121530462063894697),(750,8892375603447936180393),(751,1085463728604979342),(752,1117020816129196200),(753,9150666051479267508390),(756,73449327915563028171980858),(761,1121530463943147702),(766,1080990361923018823),(767,1094478076094898349),(773,132505782313133),(778,981884784526180375),(781,118209983512623),(784,1121528812594897041),(788,72846377854976078946623658),(789,1135007171857055767),(794,8929048384976507314290),(796,9298240001316742316174),(815,594245071879327059109264850984),(817,297140974714950986839901093940),(818,20605488388512722830974286034878472226),(823,869290946961055897),(828,132506721845329),(829,9335156008563756302517),(830,9150688575525389566132),(831,1117027414004367540),(833,1135043461982617780),(835,864793389143949326),(840,76473745654662473696542925),(846,1080983763846643793),(861,14351864145614343323654),(863,14499438098204019736582),(864,1022419930287661190),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(870,3350793),(872,118477903405421912725274630),(875,3959660558),(876,15089828501748160110606),(881,3186983),(883,64986847178252377344000064),(884,9003105606937009897652),(887,1139547061341593814),(888,282280554095039643588122443794),(892,80273610948675),(893,14942313105852063088706),(894,3187015),(895,563016481593065532),(896,3219821),(897,986394433817034909),(898,1269782),(900,8707655931444491026493),(903,121510666248348),(904,1085494517279613073),(906,3187027),(907,864740062561566745),(908,1080981564084985903),(910,139104395583657),(911,102158511920029105136517204),(912,810742502202146832),(913,76472675473257231524511897),(914,1080944184179867760),(920,76171477247701880575164530),(921,7084400972809869197339),(922,1116994970223075355),(923,139102986281117),(924,1116972981198831736),(928,1139516821147582617),(930,1080963976328511502),(934,1026919683100868776),(935,123616834470152191827386402),(944,8855301899840320487488),(953,117660294799507),(969,136905372598441),(970,842269349196734606),(980,1035930179346415643),(985,20771621605574722358532351492748804162),(986,47832715681821),(988,9298275991627162722397),(990,837768498281513018),(992,864771402066083904),(993,2454431560583041301546289728946210),(995,963869287847886934),(997,9298275989428407902297),(999,869298093920854161),(1001,76472638611309126447677608),(1003,517963990765748250),(1005,139104597278901),(1007,50033617985565),(1011,1135006073687965820),(1013,133605830926517),(1017,139104932823221),(1019,1121529913046376658),(1022,1139543212178481356),(1024,1094498968963309715),(1025,7674696810111240904840),(1041,963872582959571002),(1103,1135026965348057102),(1114,8412526041763293757582),(1116,62128917135430),(1117,1135009369000992782),(1118,8892357563210836279438),(1119,1117019159009239136),(1123,6107389974),(1124,1094478076094881819),(1125,133606233923782),(1129,102816082608270),(1132,9335147008512400974026),(1133,7583834159),(1134,8855419025868775497821),(1135,102158438020457321854566470),(1136,6752310054181652938822),(1137,6107389966),(1138,1094477525801844870),(1139,68723839295536),(1141,8892375605098747134086),(1142,129754184671371),(1143,132502896615563),(1144,842270992692158489),(1145,3691192334),(1146,1022423230030520473),(1147,1121521663084945561),(1150,1139547611231568050),(1151,139104396001482),(1152,1089974476467519658),(1153,133605831123122),(1154,1121530463808848073),(1155,963850593868234838),(1156,2176963522319282823190),(1157,508963389251969098),(1158,1134990677303287855),(1159,100617059377294),(1160,80273610948704),(1161,2028448957264014187371642338213922),(1162,1139531664957218976),(1163,1040432131049119914),(1164,16980418780),(1165,819735405792378934),(1167,1040432131183337622),(1168,1139536064883155144),(1169,1117010367546597430),(1173,14315123807345938333762),(1174,247615514018863101733507317766),(1175,16980418748),(1176,1044962120432017583),(1178,16309330098),(1179,1139516821147631770),(1181,103366643826827),(1182,102816149790886),(1183,8855274888140710928435),(1185,133606502359210),(1186,133606166642866),(1187,9298280537558256320614),(1188,1116976276981891161),(1190,1134992874514653270),(1191,1040432130981970062),(1192,1134992872366907451),(1194,136354006221005),(1195,544997684231585830),(1197,119857237196827),(1199,842269899086766219),(1200,9150670557827942449320),(1201,132505715417264),(1202,15089828501748159987722),(1204,138553096110173),(1205,13557538989),(1207,4362461201),(1208,563003285842772027),(1209,136352328237229),(1211,9298095856989594681456),(1212,8929287095548503801968),(1213,12550840474),(1217,66528171720789),(1218,66528238903321),(1220,463901001343385614),(1221,105562780336144),(1222,15167873163),(1225,1135026965348057115),(1226,15167774859),(1227,139104396001450),(1228,6510166033),(1229,4362559517),(1230,1139477232688496705),(1231,102816149790862),(1232,139102985822269),(1233,139104597450972),(1234,517967838720778295),(1235,1117027414004408500),(1236,139102986403957),(1237,517946396431925270),(1238,139104060407989),(1239,103915594293390),(1240,1139544860908855477),(1241,517946946456313882),(1242,9335079425928473149594),(1245,1134992874514653275),(1246,282280555275775397087943393298),(1247,1094477525197996179),(1248,139102986543292),(1249,1139544860908855483),(1250,97314363244624),(1251,9298122867041077305433),(1254,7084252354570109820987),(1256,1117012018358452376),(1258,7084401006900703273116),(1259,136352328163480),(1261,1026919682631073959),(1262,106115020226720),(1265,1139543210835959953),(1266,1094477526070509718),(1267,1094477526070542490),(1268,1139544311891157173),(1269,76473745663678469782593736),(1270,1022435325195247754),(1271,623997044361412295409798979800),(1272,123617277192009961460531234),(1273,136905573990569),(1276,5838684185),(1277,1094498968359362743),(1278,68727597850712),(1279,1089950282312065105),(1280,66526963753040),(1281,1103514962096447634),(1282,134156727935186),(1283,47832715468825),(1284,139104597278893),(1285,9335169527061703000269),(1286,8389140509),(1287,517963990832963606),(1288,981886983817895994),(1289,1085497268139204777),(1290,1121528813870252208),(1293,1085481867526471745),(1294,134702725243050),(1295,213009),(1296,3959660566),(1297,544997684231807001),(1299,563003285842771994),(1300,385050),(1301,981886983817609243),(1303,1139547611231781084),(1304,1171478),(1305,62129655578721),(1307,14026547292),(1309,1085481871217729624),(1310,851278747542053002),(1311,1085497266058682513),(1312,68725987041368),(1314,180241),(1319,48384350666807),(1320,130299712045153),(1321,75264229273503114548084790),(1322,7896044216647773003834),(1323,5838921754),(1324,1425434),(1325,1085494518957400233),(1327,6510280777),(1328,56630755123282),(1329,68725987016733),(1330,53332152991769),(1331,14831853656),(1332,8965964399368870273158),(1333,1139547609687883957),(1334,136904701657257),(1336,1044962122311319761),(1338,127008761110697),(1339,7584096348),(1340,1116994972370567226),(1341,1121529911972421813),(1342,139102986518701),(1343,1121529913046130869),(1344,1026919682832425128),(1346,1121530463808970968),(1347,68727060832347),(1349,68725987041360),(1350,14563418204),(1352,5838921778),(1353,14026547288),(1354,3691397145),(1357,65289927079803932852248712),(1358,111611974123661),(1360,14831853648),(1361,129757540491469),(1362,74962256293718162515812518),(1363,57128644878783260614418486),(1365,6936818045462168944774),(1367,123616539322239865447612450),(1368,11878801468),(1369,1450049),(1370,132506990542913),(1371,12507189738243388162054),(1373,8412584591307429953678),(1374,62127373164558),(1375,68915745411550324989280394),(1377,1139540462862344379),(1378,5838921742),(1379,9335174030107950293146),(1380,1085494518957547718),(1381,436899197002932238),(1382,3691200537),(1383,102816284008602),(1384,1040428282691068039),(1385,1085494517749383337),(1386,1139544860908806301),(1387,1040455772226904243),(1389,792729753094414482),(1391,56628540153878),(1392,1139543212044271820),(1393,539779337260333621221463228444),(1395,12885688368),(1397,56630687957006),(1398,563016480385097753),(1399,133606166577322),(1401,68725584314397),(1402,1121528814205984944),(1403,6899875013319594303622),(1404,1139543208688459933),(1405,53331280142350),(1406,12027736550504988753992),(1407,1139541013155184840),(1408,6241755206),(1409,1139536064882999453),(1410,132506990280873),(1411,124257498947757),(1412,132506990485680),(1413,132506990485703),(1414,124256626532491),(1415,96768768483467),(1416,8966085996559346221191),(1417,1548353),(1418,15089733908562725429258),(1419,702645110592208913),(1420,1085473625686147217),(1421,6107389969),(1422,463924093771718670),(1425,76171477315283916290687186),(1427,7584096344),(1428,132506319544525),(1429,123615616849935886723506194),(1430,1486237360424845382),(1431,12684107824),(1432,15089733922307694616582),(1434,139104395952316),(1435,1121521666105204940),(1436,62870636662092568835793031),(1437,1089975025887764626),(1438,8929066404872709161106),(1439,139104395927753),(1440,1139544311555645621),(1443,63475173277808086433841299),(1444,8965964399369407144070),(1445,8389140533),(1447,131953609867318),(1448,139100771688602),(1449,963839045841649750),(1450,1139543212379734217),(1452,1139531660124684353),(1454,247615211787430718275924312130),(1455,117269494144196338226946082),(1456,14942272563556993163270),(1458,8929061901822569136274),(1459,1139547609687875765),(1460,9150454359204419666040),(1463,8117553791807177547798),(1464,116004383023126),(1465,14563549281),(1466,8929070911221921120426),(1468,53332421574685),(1469,284757342196298330348913704994),(1470,120409074016413),(1471,1121523314097250473),(1472,842273747780214938),(1473,4362559541),(1474,122105197422654854925770786),(1475,102816485294234),(1476,83569326612506),(1477,66528238903383),(1479,103366643802266),(1483,5838675982),(1484,1044962122311000233),(1485,1094478076094881962),(1486,1017933376177651850),(1489,1040428282691272873),(1490,103366643761299),(1493,6107144206),(1494,9298240007367478976682),(1495,8929066404873044705419),(1498,98416425255046),(1499,8966135548799832473746),(1500,842273747645841542),(1501,64684099083895969310842941),(1502,788210208669253766),(1503,8523413684433464967302),(1505,63225878470694),(1506,74962256293718160435437736),(1509,127008760782983),(1510,1080963976328511535),(1512,1121528813870399654),(1513,14351864157160289263626),(1517,100065759461390),(1518,385046),(1519,3691372569),(1520,100065759461423),(1522,626472620216036571570293244058),(1523,1135024762164027481),(1524,72542670412818306062090352),(1525,1080966175620202523),(1528,62128917135374),(1529,1425430),(1530,56630687907854),(1531,1080963973643952178),(1533,8929021365024385925136),(1535,8412584591307564245127),(1536,68915892971992665942253714),(1537,8412526042313250930856),(1539,846779546095444141),(1540,1139547061408456877),(1542,864790096045736000),(1545,824256600088977543),(1546,1135043461848514738),(1547,6510313489),(1548,102816283992218),(1549,136352328212647),(1550,1040455773099180166),(1551,133606166544550),(1552,1035945574924869696),(1553,133606233923750),(1555,12550840490),(1557,11745444009),(1559,96218878623886),(1560,139103389049005),(1561,139103388950701),(1562,842269349196808334),(1563,9150287705671201398812),(1564,842269349062525062),(1566,139104396050608),(1567,968374537145409671),(1568,6510280721),(1569,1135026963334570077),(1570,1139543211641249949),(1571,1139547611231781052),(1572,12550840495),(1573,1017933375103950986),(1574,124258371461295),(1576,127008962789590),(1577,12550791337),(1578,1040455770549117063),(1579,792729753027223687),(1582,132506319184045),(1583,130303873360038),(1585,1117024663345430617),(1586,139104597450940),(1588,1139544860908757149),(1590,1085497817962438868),(1592,1117010367815032890),(1593,1139516820207960209),(1595,136353804386393),(1596,9298276039463032750258),(1597,139104395591849),(1598,1089954680358510679),(1599,96768768655499),(1600,121503618965521),(1601,128104850071694),(1602,5838856217),(1604,8412557569709665730702),(1605,35738087718941),(1606,73146875099735434166681735),(1608,1134986279256858705),(1609,702640713217220636),(1612,96768767614991),(1613,1139547611231740086),(1617,1876186),(1622,96768768712870),(1624,1139540460714074192),(1626,79172421288017),(1627,1135039062660710570),(1628,9150675058121249792105),(1631,8929174493463661822102),(1632,1116991675178483832),(1634,9298023757610624966720),(1635,103366643810479),(1637,76472970648196653763477643),(1638,68915893012529460567990440),(1640,1085495068780265643),(1641,6936818045460759527558),(1643,8338770595064094990475),(1645,1135043461781430389),(1646,124259512213643),(1647,124806650757288),(1648,8412557571359201657000),(1650,9298249016208954138736),(1652,66528239034471),(1653,123615100178949695544115210),(1654,56825306493165181198278796),(1656,1085463728873414798),(1657,68915671624569631903293594),(1658,842269348726972551),(1659,1094478076094898346),(1660,6899906538516784431238),(1661,62128917274653),(1667,1135039062660751530),(1668,1040437629345456297),(1669,8080516174183870578843),(1670,56631426211878),(1671,73148904205551995882192912),(1672,63225878470678),(1673,1022419931495760042),(1675,1085468127255675049),(1676,136904432869548),(1678,810742502202212376),(1684,7896026202250471235639),(1685,119857236893723),(1688,85771570872335),(1689,16175112385),(1691,125906296438807),(1693,69519950035413760782459014),(1694,1139544861982597307),(1695,1121531013564825776),(1696,117659959230487),(1697,66526963793945),(1699,1089954680828477532),(1700,98967590600800),(1703,963872585039691799),(1705,1103507265045233832),(1706,1035926881885814886),(1707,50583642456123),(1708,463901001410535438),(1710,138548129792015),(1711,35738154819601),(1712,4966629423),(1715,53332421509149),(1717,50031738937369),(1718,3691192337),(1719,968367938397724810),(1720,139104597016669),(1721,9187573055923462799541),(1722,105563586273376),(1723,102261024579598),(1724,14351864159359312551942),(1725,32989308665885),(1726,16711983320),(1730,601694174053664785226502627466),(1731,1067480117562171565),(1733,122408351372412926619615298),(1736,123315045737123898500644930),(1737,50583642447931),(1738,8120967241),(1740,846779546430816403),(1741,10847144907794660253719),(1742,74962256293718159898493070),(1751,981890280272379963),(1755,6107389999),(1756,1080981564823371862),(1760,8194393096125162813400294109806626),(1762,91812912316438),(1772,68723436568605),(1773,9298276025712023183453),(1774,1139543212379472041),(1776,5838921745),(1778,9298140877039728304144),(1786,14831984737),(1788,8043645175991806591040),(1789,274752016553828374),(1794,1139531664621674667),(1795,1269774),(1796,47832447180817),(1797,8043600139995532951606),(1799,1237006),(1803,55012581810496695578968118),(1806,68915671624575129729958038),(1807,5839020054),(1808,117659959410840),(1811,102816149790735),(1812,1117024657037074524),(1813,12550758446),(1819,130304678666394),(1821,282270278373146871828672757766),(1823,1819486138248028170),(1826,6107291677),(1828,12013199415),(1830,842272648134516890),(1831,1121528813870096557),(1833,68916815340722098231640220),(1834,131951059804241),(1835,400868200960679950),(1841,1080963972637327414),(1843,53332153073689),(1844,66526963794007),(1846,132506319282349),(1847,11677655065),(1848,824254950418817166),(1851,1139514622124294240),(1852,842273747444818089),(1855,1139547061072363632),(1856,1139541007517220880),(1857,8412557571358731739286),(1859,15369650290),(1865,1139543211641364653),(1866,9335137989216303423643),(1869,1089970077414260850),(1870,1062974868466008232),(1872,1139531114798751899),(1876,8121000024),(1879,8855419008826345267280),(1890,1121521113329107097),(1896,53332421484570),(1903,6899861494274374975636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce25f8251145d 0x174c22c8bf11969 0x2e404281e88173 0x9241a486b70836) (w 0x182c13b8293049a 0x2c42b7801300b6 0x1a401b803519be 0x106c04280b881d7)) (q (w 0x9c12681e90be2 0x16c66f8591052a 0x754471809c8173 0x2e400e80950b0a) (w 0x3ac01b80350ade 0x29404e40b980d2 0xdc2b7809d812a 0x16c00e410381d6))) (q (q (w 0x15bc05c82770206 0xa4c02d40b9806a 0xd42b780b919be 0x2e604a80a480b7) (w 0x15bc02d809d0039 0xaca02dc0eb006e 0x1ac412486550562 0x2c405986090d6e)) (q (w 0x40e27f8b58813b 0xd466f85850139 0x16e01b80eb00b6 0x275a04ec2770a95) (w 0x239a075c0b10166 0x1ddc3c788e3013a 0x1daa04ec7790efe 0x254042801d0526)))) (q (q (q (w 0x324423489768223 0x239c088845908be 0x239c445411184ee 0x7a2088c2770222) (w 0x20f400e82931332 0xd2420d811100b2 0x14443a9411184ee 0x29dc22f846b105e)) (q (w 0x1843ad41138af6 0x5fc50f80950a96 0x1bd4164821c80c3 0x1aec3628b5f0dd6) (w 0x9dc2a5818101e2 0x2e0c09e8141046e 0x20ec03088e706e2 0x213c438887d104a))) (q (q (w 0x4442a540618f92 0x151c089411191c6 0x4460888827106a 0xc1c31b809d00c2) (w 0x20ea030c56f01d6 0x444412409d8222 0x1a42b7809d0996 0xd402d8cdf006e)) (q (w 0x3ae1498b0e813b 0x16c04e811110f9 0xd466f803700d2 0x48c401409d8ade) (w 0x67404d80e1024a 0x9244d788ed07d6 0x57435b8c3f0632 0x1cdc30486470c8a))))) (q (q (q (q (w 0x43404e8a0914fa 0x1a402d80610026 0x2c42b78cdf006e 0x36141374037806a) (w 0x77c73889ed0632 0x16e01b8299006a 0x382030c29918ad 0x1fc19f80e51c0e)) (q (w 0x191c707829904e6 0x1adc51786b1074e 0x9cc11785e700fe 0x16c0dd80b104de) (w 0xd403081b50942 0x81c01b8299161e 0x331c0c64069806e 0x1b044df409d875a))) (q (q (w 0x35dc43740e1845e 0x11647180448223 0x15bc02280a51049 0x2a6c03c850a808b) (w 0x114020818501a2 0x15bc04e80e10752 0x16c0dd85910162 0x2c3c01a8061036a)) (q (w 0x10603480370532 0x1fc022c20704e5 0x10601b82990082 0x18c431985e704b1) (w 0x21f46d7882480b7 0x27628281f080d3 0x28bc04e85db15fd 0xd42c880b10cd2)))) (q (q (q (w 0x1ccc50f40a5806e 0xda41d9883b0eaa 0x207a068c6990d6a 0x38641d87551636) (w 0x20bc089c28d076d 0x2c6c08988768243 0x1d92089c0e10242 0x44c3b4876319d2)) (q (w 0x16142f386ad06c2 0xed2089c6470caa 0xe5c1f44121851a 0x20f43aa80e1182e) (w 0x34408986b71626 0xd4058856f014a 0x37e442540d18082 0xda45c74113907a))) (q (q (w 0x287c1da88270262 0x2214042828d11c6 0x2e3a091c86f0eba 0x20d459781259c0e) (w 0x1dac042828d11c6 0x1040918a8b115a 0xda409241238ade 0xa3447388250242)) (q (w 0x21f443b875b010a 0x15bc06881130246 0x288c43d40d18082 0x10426080d08243) (w 0x345c2f38b0481a3 0x132c41241238536 0x139446c889f1516 0x2c42b7857d09ce)))))) (q (q (q (q (q (w 0xbc088822f024b 0x26c03f80e10062 0x31fc139822f0bd6 0x209a018c56f04de) (w 0x44643788e3042a 0x192c27280ed0621 0x138c092415b8572 0x21c0ad8acf0ca2)) (q (w 0x2b6c03f840f0222 0x180c06f827108f6 0x44c34185e70bca 0x78461e862d11d6) (w 0x15bc01881c90412 0x48c02d847f0b22 0x161401b80d10536 0x1772018c041006a))) (q (q (w 0xdc14d80350bae 0x10422f80308083 0x34414d812300b6 0xc601a8585006e) (w 0xfe2be803f0f95 0x30f4020cbe10026 0x18aa043c013003a 0x72068c6151516)) (q (w 0x37e00980418082 0x19541d9868b1091 0x37c1c289a306d2 0x2c404385b30bb2) (w 0xc401a8585006e 0x1b040f28b10810f 0xeb41d485e713ce 0xd41098c3d0c5a)))) (q (q (q (w 0x252206fc0370376 0xfc106411191c6 0x30f431685e719ee 0x15bc04380df0426) (w 0xc40098035006e 0xda043c0370416 0x383c27240df8416 0xf6c4f984070c8a)) (q (w 0x18b43018095166e 0xd42c880df0c66 0x2742eb8031003a 0x18ca043c087006e) (w 0x117c105809d8426 0x2212043c037010e 0x44c25c82831d5e 0x1d1206fc113076e))) (q (q (w 0x15bc06f8bdb08d2 0x236c5e640df812a 0x161406f80a5046a 0xc4009801d006a) (w 0x4c411340df810e 0x20bc5ee817f01da 0x236c04a887711c6 0x37c04380590ade)) (q (w 0x72018c031003a 0x102043c181021e 0x18cc2f3845f04de 0xaac10382131426) (w 0x11c01a8037066a 0xdc1558c7b0062 0xc401b83330062 0xc419980368083))))) (q (q (q (q (w 0x1adc1d0818c81bf 0x30ac13985e700fe 0x15bc14b82a3040e 0xd401b81bb0162) (w 0x1cd430a410f8062 0x2545ee817f050e 0xe8435a86550626 0x37c058856f0c36)) (q (w 0xd42c280a50082 0x43c0188047003a 0xe34323821e814b 0x2c405289c31586) (w 0x1dda052c031006a 0xcd4292410f84f6 0xc406f80410a8e 0xcd40904113806e))) (q (q (w 0x48643a88770efe 0x229c51183351165 0x48408988ad0f1e 0xc406f80410ade) (w 0xd42c28037014a 0x24b44de852c8227 0x13e41f38145057e 0x141c23188270a02)) (q (w 0xc5445f838b0d1e 0xcd40c483bd1112 0x4ec3d181330552 0x22143c0888b01e6) (w 0x1f34437880f1106 0x2942c2811310fe 0xc4023804101be 0x132401a857f006e)))) (q (q (q (w 0x5ca018c56f0c6e 0x7417f80950b6a 0xd61cc81890f9e 0x20f41db825d0301) (w 0xc3c09987a3006a 0xd63c080f30276 0x9d4473822f104d 0x724445807f04ba)) (q (w 0xde41e830f0302 0x5fc41383691191 0x145a020c4cb0766 0xe3c53481790076) (w 0x39c00981c50162 0x322052c1850062 0x85c0fb8271012e 0xdc40a2835504ee))) (q (q (w 0x6f4052882711ce 0x4c01b80ed107a 0x2c4018880f006a 0x222c2b7886f1aea) (w 0x1d740428040806f 0x222c018883d006e 0x2c44078035065a 0xd62b7886f0062)) (q (w 0x2d2400e81eb00a9 0x209c04a8cf700ce 0x35d4265804106d2 0x11c41e82d10766) (w 0xd644580350062 0x2c401a86710fb5 0x2c43f940358062 0x50c0f340378062))))))) (q (q (q (q (q (q (w 0x35ac0be830d0302 0x19c4459404181e6 0x1c141b140678cda 0x35ac41a82d5070e) (w 0x1e3a064c87d01e6 0x26c440e80c9065a 0xc0401880b10ade 0xc0401840c98062)) (q (w 0x44e1578e2881bf 0xef40c4813b0f5d 0xe1c1cc849c8243 0x3cc1d581130242) (w 0x21ec40d8ddb0f1a 0x25a40d941138d32 0x1f3c5f941218732 0x2904090857912d2))) (q (q (w 0x48634c80f309fe 0x1db4328848115e5 0x149458c818905ea 0xe1c08741238a8e) (w 0x4843bf812306d2 0x2bb43ba410f8226 0xeac089810f101a 0xc42b7832f0d32)) (q (w 0x32606f80c9006a 0x289a06fc32d0061 0x12740c6817b08a6 0x37c064410f8af6) (w 0x1a644b4810e8193 0x209206fc56f006a 0x37c41d87a11916 0x37e13b80c90ade)))) (q (q (q (w 0x44e01880b10fb5 0x44c4b48a771159 0xa8401a856f01be 0x43c34e40df8026) (w 0x25a4021c0430af6 0xc42b780df0ce2 0x37e00982a1006a 0x43e00984210061)) (q (w 0x194425082fd06f1 0x15bc06f82d5021e 0x322c3a940df8062 0x15ec2358c930eaa) (w 0x15bc4b480c9006a 0x43c2508378821f 0xbf417a81130ca2 0x15bc13b80df0602))) (q (q (w 0x258402140df8062 0x16b40fb822f0bce 0x4c01a8031037a 0x15bc089896901be) (w 0xc425082d68087 0x10c17a864e81bf 0xc0401883310062 0x13fc3bc40438062)) (q (w 0x1f2c61b8a0d02be 0x32401a81b30af2 0x43e2b789690086 0x6cc1d987330a51) (w 0xecc1f4411386d2 0x19441b484810226 0x1a6433882fb0d6a 0xc4058856f021e))))) (q (q (q (q (w 0x43e02180c9006a 0x25443cc83831069 0x44c16a83788227 0xdc2b783b306d2) (w 0xc4087866d01be 0x1de409d879a806f 0x10c01b88071076 0x31a201bc0c90ade)) (q (w 0xbd401840438ce2 0x48624b8172821f 0x114c51380b50c29 0x14ac43e40b582fe) (w 0x5f42bd8453016a 0x286c45640b582fe 0x117c2b984690247 0x29430a803f0a8e))) (q (q (w 0x5f40768a1f1bca 0x24ec0dc80b51bb6 0xe3c1b181310296 0xdc02181c5021e) (w 0x15bc01a80b10062 0x294662883a814b 0xd406481c5016a 0x10c0dc81310ade)) (q (w 0xd8c0a5893b0162 0xdc0878031071e 0x14b4229817e814b 0xcc40be861501a2) (w 0x4c40528a7b0902 0x10c087838f06c6 0xc401a80370162 0x37c09040a58ade)))) (q (q (q (w 0xd546ca836900ce 0x39c0c282171256 0x9dc00e827117a6 0x1fc045878f1bca) (w 0x5f450f83b71b6e 0x264c41a889f1ad6 0x216c3f2889d1096 0x151c2a18545103a)) (q (w 0xdc02180c9014a 0x15bc01a80b10062 0x2c4021806880cf 0x15bc01880c9006e) (w 0xa8402d4069814a 0x11ac0a787530b0a 0x12046ab852914ee 0x15ec22f864f0ca2))) (q (q (w 0x2d63e183d680b7 0xedc27a868b047a 0x20cc2248a770d46 0x207c3dd8821106a) (w 0xbac32a866d1b26 0x3462bc857b07fe 0x16c00980b90039 0x43c034806701a2)) (q (w 0x32401b80b10086 0x2942b78031006a 0x7404a8266806f 0x2245a4821703d6) (w 0x7240e281c1037a 0xb4427182fd0632 0x15e202dc031006e 0x2acc58740678222)))))) (q (q (q (q (q (w 0x25400e8c3f0372 0x128418e8a7900ce 0xdc018831f05a2 0x1a7c0914067806a) (w 0x117c2b984690d1a 0x19c6ed83b3007e 0xc0417e86b5063a 0xdc018831f0162)) (q (w 0x1de201fc56f006a 0x20ec425884915da 0xc7401a856f007e 0xbf435a831f008e) (w 0x2c401880370602 0x4840c9805b007f 0xc74023856f00b6 0xdc17e82ff0942))) (q (q (w 0xeaa02dc0b10062 0x1ad402d8379007e 0x128418f830105fa 0xb4401a80b10ade) (w 0xd601b8031063a 0xb4401a83010ca1 0xfc2018c031006e 0xee42fa40358536)) (q (w 0xae448f40378bda 0x18dc2bf85870c86 0x16e0808814807f 0x19e03580470049) (w 0xda034c1f70025 0x17ca035c58514da 0x2d72044c66d14fe 0x115c052c42f0782)))) (q (q (q (w 0x13441f1805a8163 0x8c413040b989a6 0x15f42328d908193 0xec0d540d18af2) (w 0xbfc097403b8132 0x43e6958a2a81bf 0x21a088c66913e5 0x1043c54087990a)) (q (w 0x10640c887910ae 0x48603f80950399 0x5f40808a1f0ea1 0x4962798a1a8247) (w 0x211a097c2ab15a5 0x34c0b8413b8766 0x5a20a5c2e701b6 0xc043ed415b8222))) (q (q (w 0x18c431485ee82bb 0x13b42a7415f8c5a 0x24a0b0c57b0afa 0x24e1b1836505aa) (w 0x59e57a84451429 0x4446be82fd02d1 0x295c4074111897e 0x5c6610845c82d3)) (q (w 0x50c5b081451c7d 0x26246ac81830472 0x201c0a285e882f3 0x1efc41b81790306) (w 0x201c4f2868682f3 0x1fc00e81790202 0x20e441d802b002a 0xb40178c1f1086))))) (q (q (q (q (w 0x291418d811a82f3 0x5e404c875501c2 0x270208dc0311072 0x2c743aa4179872e) (w 0x2e5c3bc80130132 0x15bc421883900fe 0xb40178c1f0236 0x2594041402d907a)) (q (w 0x15c21680288237 0x3ec07f817f15d6 0x20dc03f81710302 0x1664264851d0f7e) (w 0xae40808dc48053 0x20043298807183a 0x16144ca87c10946 0xb426480291086))) (q (q (w 0xa42b788388053 0xb605981108053 0x4463008aa315c1 0x1d320b8c3871735) (w 0x19a423b8171066a 0x64e27784d0831f 0x164c18c821319c1 0x6ce0048c8c8357)) (q (w 0xedc1d982770e11 0x88414a826e836b 0x2b3c00e41cd83d6 0x2f2c0f78d9c83ab) (w 0x16ac10985e283b3 0x79608481b283bf 0x79e2bb86190185 0x1c7a0f4c9fd0f5d)))) (q (q (q (w 0x1c9c38a8ce9038e 0x13bc27d8d8b1256 0x26ec2a6855103d2 0x195c34c879d0f4a) (w 0x37020f4c7a30f5e 0x33a42e085bf05da 0x1bec2fd86570d16 0x1e9437f80c30bf2)) (q (w 0x13d427d879d0f22 0x7c60f487a30f5e 0x7a40f881e70d11 0x79e3d786570f46) (w 0x2f420f4cbad0bdd 0x10f20f8c9db19be 0x331a0f9c07f04d2 0x7a611781e91a0e))) (q (q (w 0x20620facc7d1881 0x4c3c5804711e6 0x28a106c7ff012a 0x118405a42118716) (w 0xbcc11d84b50802 0xedc346868f0afa 0x215c3ee83b31a8e 0x2d63c584ff108e)) (q (w 0x1e2c3ff856f0885 0x15041cb8b34843b 0x151c45885490f5a 0x211c3ff88db1152) (w 0x107c52f421f841a 0xdac5c286c90df6 0xedc1d9827904fe 0x150c2a2821f1062)))))))) (q (q (q (q (q (q (q (w 0x1ffc44a88570fba 0xc2a10fc20d108e 0x228c36481d305da 0x9e413f8a1500fa) (w 0x13f422f846104ee 0xedc1d988af09ee 0x1f7405a85790af6 0x236c454889510ae)) (q (w 0x834423878b0ffe 0x87443c878b043e 0x211c46d87fe843f 0x27c420f4235841a) (w 0x1a4c24942399482 0x35c211ec60f0c5e 0x117c281857b0cea 0xda411c88b1047a))) (q (q (w 0xecc74d827704fe 0x1f7418f8329076e 0x1ffc44b889510ae 0x1f211cc20d108e) (w 0x15e42be854308ca 0x8e211ec449083e 0x2d445788790892 0x87410f88190c2e)) (q (w 0xeda05ac20d0f16 0x8d4454421d84fe 0x25bc3ff40b5816a 0x2d43b3820d108e) (w 0x38ea05ac013110e 0x13c17980170696 0x26140be811d061a 0x13fc42b80f311e6)))) (q (q (q (w 0x8bc6248b74802f 0x1f74332411d808e 0x37ec0be420d912a 0x2ed4567421f81e6) (w 0x8e61da8846846b 0xdec05a846704e1 0x20c445887ad026e 0x239c50f8bfa8497)) (q (w 0x92c09b8277016a 0x92e41887ad1162 0x20c4125839d0f59 0x9dc14f82388497) (w 0x9561b883548473 0x62412dca1f0ecd 0x1a641a383bd0496 0x15ec35086228497))) (q (q (w 0x92c13b829f1152 0xdec3d687cf13fe 0x954423835506d2 0x2d2125c887016a) (w 0x225c20842398472 0xa8412d425586d2 0x22c41aa8255016a 0x87c3c542558496)) (q (w 0x96e1db8846843f 0x11cc4e2426184ee 0xebc5fd82551152 0xa4474d89ad0bee) (w 0x22c405a8261052e 0x32e431242698496 0x221c640826884f3 0xebc5fd82551152))))) (q (q (q (q (w 0x87a130c0b504c2 0x22c18b421f866e 0x5f40bf828b01fa 0x87c423836d076e) (w 0x22a444a88570fba 0xa2c378421f84aa 0x22540be825b01de 0x11c42382551152)) (q (w 0xdb4195878b1032 0x87c40c8047108e 0x87e1ab835505da 0xbb410683cd04f1) (w 0x22a44578cb906aa 0x92c12a821f06ae 0x100c528420d908e 0x133c5958160843f))) (q (q (w 0x21e42b7886901f6 0x11a4593857b0a92 0x221c44a88570fba 0x11c0f6820c82c3) (w 0x295c03f881904e6 0x20c413080b502fe 0x1adc10f807c841b 0x6c04585410d8e)) (q (w 0x3b44471857b0962 0x11a459380c706d2 0x5f41ab835510f2 0x22a410688690ade) (w 0x20c412582551162 0x221c44a88570fba 0x6e05a8217045e 0x33c4a7858702dd)))) (q (q (q (w 0x4040bf881900fe 0x2d444b817d01da 0x30ac74d40cf8036 0x22c2106c0b5184e) (w 0x2a2c2a087ad15aa 0x11a453b8161143a 0xa643ca88a91d36 0x1fc090876719e2)) (q (w 0x5f443c817f143e 0x2d406788690ade 0x2fea067c01b110e 0x48413b8161876e) (w 0x15bc43c88e3143e 0x33c418801b016a 0x2cac5808082819f 0x29dc0be80fb099e))) (q (q (w 0x215c3ee8469164e 0x1fc687421f912a 0x92e05a817f143e 0x21a4125821f1151) (w 0x6e443801b019e 0x104a067c5f712f1 0x21a42b7887911c6 0x6c0bd80b50202)) (q (w 0x20641938634843f 0xecc1b4821f0497 0x22c210fc56b108e 0x21e42b082558996) (w 0x25ec0b98831028a 0x98609882fd01ce 0x9a61038a3104e5 0x211c10f82611d36)))))) (q (q (q (q (q (w 0x6c05a81850ad6 0x8bc106421f8ece 0x6c09b8831016a 0xc3a106c21f0f5a) (w 0x1fc10fc2730392 0x305a130c0b50302 0x15bc43c8afb0a46 0x9840bd810110d2)) (q (w 0x83412588870036 0x92e7268ace841b 0x6212dc33704b5 0xedc2e08bfb010a) (w 0x1f4366825b115e 0x215c21b86250806 0x9dc08b80b5112a 0x221c2bd857d0962))) (q (q (w 0x1bc04280a88033 0x3a6c3d680e702ee 0xa6c3b3836902ca 0x6445482a10472) (w 0x4c405a857b0a82 0x221c10682770036 0x1be4ff88868033 0x2d403782a10895)) (q (w 0x6600c8887041a 0x211c0238d6d1031 0x1bc2bd420d8f16 0xedc106406f910e) (w 0x9dc0b082770032 0xc7c4574161816a 0x40c457420d9a8e 0x15bc020410394d6)))) (q (q (q (w 0x15e41068c7d10d2 0x643c581030a82 0x106443836905d6 0xcbc40c8017115d) (w 0x221c0208847008e 0x21a200bc0190f16 0x151c43c856f03ea 0x106443876700de)) (q (w 0x134c0c0804f0291 0x21a41b88c7d01ea 0x21e43e7856f108e 0x5942a3854d0f5a) (w 0x1041b4878b016a 0x1eca037c8870036 0xffc2308a77019e 0x15ec2bc8d4708be))) (q (q (w 0x215c00b88b100de 0x58400c8887112a 0x13dc21a8662802f 0x351c35386a907fe) (w 0x1e2c42b857b0af2 0x115426a406f910e 0x3d4067c57d0302 0x21e42b7886918fa)) (q (w 0x1e2c443806f0a8e 0xbac00c88b100df 0xcbc09d4103802e 0x5742a08d47115e) (w 0x5e00c80170206 0x81c479807f1575 0x2d444b80471032 0x13fc2a08b588207))))) (q (q (q (q (w 0x4ee3c588871a8e 0x3cc479811f076d 0x4ec45783291032 0x643c58103108e) (w 0x1e2a08fc0171d36 0x5c74d80190206 0xae454a88188207 0x4ee05a83631556)) (q (w 0x20c41b88b8300dd 0x2d402080610276 0x643c5801b0262 0x47c45880171d36) (w 0x211c5898103108e 0xf441840178206 0x225c09c81450f5a 0x18cc4544019816a))) (q (q (w 0x168422f84690b66 0x7b445183e315d6 0x15bc43481011032 0x7240c0801910f2) (w 0x924121807f04de 0x221c00d80b5135e 0x395a00cc0170376 0x952020cb2708d2)) (q (w 0x211c02088a915f2 0x5ec07a878b0cde 0x15bc43481370f5a 0x301c418814510f2) (w 0x6c00c80b5002e 0x152c0c04041910e 0x22c2020c0170082 0x514473887907fa)))) (q (q (q (w 0x90442383651062 0x6402082770522 0x2d400d8131002e 0xb2c2e68cd0802f) (w 0x17245384019816e 0xa6c00c401b8ace 0x10617a891e8033 0x94a037c451083d)) (q (w 0xbcc48940b5898a 0x1a2c11d83ff09ea 0x331a05bc3b30d1e 0x7bc67a4103871a) (w 0x4ee1248d12823f 0x5260be8dfb0765 0x30320b0c62704b1 0x11c1658295184e))) (q (q (w 0xd820b2c1ed04de 0x4ee0f6826f0276 0xa4c20d8abd0ea9 0x21041058ce10692) (w 0x7b413788d300fe 0x11c1178165108a 0x7d6522875482cb 0x35406b898d0f81)) (q (w 0x59448f8acf0276 0x7ca09dc047045e 0x28c44a741658b66 0x20f20f9c91f01da) (w 0x212429f85411cd2 0x89460e8d190bd6 0x3640f680551072 0x7cc11887c101aa))))))) (q (q (q (q (q (q (w 0x20e2106c047123e 0x129211cc0470e2e 0x3b41068239128a 0x1de406c81ed00aa) (w 0x7cc11887c1020a 0x1a3a06cc047123e 0x16cc68c884909e6 0x16bc2d887791072)) (q (w 0xac0848c3f185e 0x11c48f80d90066 0x16e42d7402b83da 0x7b45b287c10066) (w 0x2e5a019c0470276 0xd14105827300fe 0xac0f68047059e 0x45401940d9822e))) (q (q (w 0x4ec0f680d916ca 0x1a1408b80471072 0x11b40b286248067 0x211406cc75504ee) (w 0x30bc13780350526 0xb3c1948c0d044a 0x212401581ed1082 0xb9a084c0470066)) (q (w 0xcc4248109063e 0x1c5c023813b0056 0x362019c0471072 0x3034422894f0526) (w 0x21041678035004e 0x11c3f6820b0056 0x15fc32b863e81b3 0x319460e88491096)))) (q (q (q (w 0x70417b80c9063e 0x36450182e70342 0xac15c81ed0416 0xcc3bc81e5002e) (w 0x32602387ed0276 0x9bc17a83271501 0x210401987790192 0x11c3f6802b03da)) (q (w 0x315410982228067 0x3260f6804704de 0x83c01382e91819 0x308c2c282d10192) (w 0xac0f680471082 0xb3c7078b648193 0xac0f688410e9a 0x1fc023813b0192))) (q (q (w 0xa4c02e82e681b3 0xac4a780d90382 0x36609d80c90416 0x9c16786e716c9) (w 0x210410580d90462 0xac09d81ed008e 0x107422e40d98192 0x15bc1ee883b06ae)) (q (w 0x29d4109857f1262 0x85c112807f0e9a 0x364137827305ea 0xae406480170066) (w 0x210409d881f0056 0xae02387ed03da 0x1712019c28d11cd 0x5a064c5851652))))) (q (q (q (q (w 0x151449540d9983e 0x2143a841098a86 0x4ee0428768822b 0xa44047822f02e1) (w 0x472081c103052e 0xc82081c103071a 0x206a08ec0470452 0x5960b48b8b14ae)) (q (w 0x93409886b30caa 0x941de8093066e 0x11c08e838d125e 0xcdc0b280248127) (w 0x2a444074165808e 0x4c449b82b91716 0x596023802502ca 0x5960b286550975))) (q (q (w 0x59440d8e090ed1 0x11c00e8025066e 0x24e049818b0206 0x24c1a086690975) (w 0x11c0e081bb023a 0x14d42f3818e8127 0xe344978047188e 0x40c710411d8126)) (q (w 0x24e0498741008e 0x5a081c5971aa5 0x23f400b41658ca6 0x5c6018801682d3) (w 0x9dc60083b51091 0xda41b389bf04de 0x63e44d8b8706ca 0x7ce080803110d5)))) (q (q (q (w 0x257c3b4881b148a 0x279c00381f9040a 0x784137418f831e 0x6020fccbff16d2) (w 0x9dc137420584da 0x9dc0f98204841b 0xae440d8369076a 0x21244f3836506ce)) (q (w 0xd945c3889b03f2 0x63e1b3818f11ca 0x7ac424820d0769 0x63c1b48b3b008e) (w 0x21aa0f9cb8f0012 0x1fc22e83e30ade 0x106c1288cc106be 0x22946268c4b00e6))) (q (q (w 0x1ce4169818f0b0e 0x7a20f9cb8f03e6 0x226c4ca859f117a 0x7e466b8cca83f3) (w 0x2ebc5c385871136 0x7cc66e81f3031e 0x63e567818f0b0e 0x7241b382b90615)) (q (w 0x92413781ed1036 0x2e1c0c78cc106ca 0x63e1178c2b045e 0x171a0f9c9bf002d) (w 0x243c3bc831d117a 0xc441c884101ea 0x15c4610802909aa 0x74018883d1072)))))) (q (q (q (q (q (w 0x1de20fcc0590056 0x13bc27888490656 0xc441e883903f2 0xd7c510881e83f3) (w 0x303409a81f4840b 0x4dc125881e841b 0x814106817d0262 0x1f7c5f9883b0052)) (q (w 0x1e6c0fc88070202 0x12a0fcc0311072 0xe44359824d180e 0xc6018811d19be) (w 0x2aec2b1833513b5 0x72448481828097 0x85c138826f00fe 0xa6414988b4823b))) (q (q (w 0x2c0421886a28307 0x2443638713165a 0x81622b845b00a6 0x83659186731409) (w 0x5a107c2951959 0x161404442139286 0x88e16880168113 0x5a114c671002d)) (q (w 0x194400b42398c9a 0x9262c280168487 0x5a125c6370cfd 0x18dc172425591ca) (w 0x96e334801684b3 0x5a130c49b002d 0xb6c00b426d8946 0x9ee335801684f3)))) (q (q (q (w 0x161a143c2dd002d 0x18dc4d3428d8c6e 0xa8e4fd8016852f 0x5a152c8cb002d) (w 0x156400b42a99206 0xac631b89ee8557 0x2d92159c6371415 0x17cc00b42b58c6e)) (q (w 0xb4631b8bae8593 0x3022169c6370cf9 0x305400b42d58c6e 0xb6e63c801685af) (w 0x336a16ec49f002d 0x18dc67242df8c6e 0xb9667b801685c3 0x5a173c5ff002d))) (q (q (w 0x2edc00b42e994f6 0xbde4f5801685e7 0x5a17dcb41002d 0x326c00b42fd93d2) (w 0xc4e577801685ff 0x5a18ac63716e9 0x1fac00b43178dd2 0x65e0cb80168633)) (q (w 0x74218dca05002d 0x200400b41d18c6e 0xcd631b8cbe8643 0x5a19ecd73002d) (w 0x18dc480433f93ce 0x5d60ba80168683 0xdd21acc63707c1 0x308c00b435b8c6e))))) (q (q (q (q (w 0x206040801686bb 0x2cf2113c227002d 0x24d400b43618c6e 0xdd63fb801686cf) (w 0x5a059c0b3002d 0x1ac00b415b82b6 0x10e021801680d7 0x5a0a5c6370295)) (q (w 0x18dc0d940298052 0x79631b81e48367 0x5a016c02d002d 0x32400b427d84fa) (w 0x7e60fc80168193 0x5a018c031002d 0x22400b420d841a 0x1ad4306867a802f))) (q (q (w 0x209a044c1c50d6e 0x20721bcc82f164e 0x203c273879714c6 0xe0e5b9880e86f7) (w 0x139c2b78b791019 0x398a1c2c797101e 0xf3c4e843898566 0xe161c286ee871b)) (q (w 0x205c1c286910ff9 0x15f422f85411026 0x2a342738b2709ce 0x206a1bdc37b101e) (w 0xe5e273838593fa 0x50c0bf80530fad 0x15e41fc81090d76 0x283c07d80ff0afa)))) (q (q (q (w 0x1edc408802501ba 0x203440784e71012 0x20742a0838880a7 0x142c2868a410af2) (w 0x203c273881300a6 0x26a4346439d901a 0xeda1cfc4e70742 0xecc03e836d155e)) (q (w 0x205a1d4c6590cb6 0x15f422f8b270c62 0x394a1d6c4e7101e 0x861998021065a) (w 0x7a21d7c2b90485 0x2c2c56443b58492 0xc346cd830a8777 0xebe32a83ae878f))) (q (q (w 0x13b42bd8b0116b9 0x2024408857d09d2 0x11a40b880250a3a 0x6c1038518879b) (w 0x237a00dc33d17a2 0x207219ec92b0e2a 0x12a42a683db16aa 0x15f4219845f067a)) (q (w 0x20244088e691b2a 0x5c4012851d1026 0xf6a1e8c2491652 0x2ca430082ab0776) (w 0x248c1e843bb8492 0x924064801b1036 0xcf200dc1711026 0x248c5008d9508c2))))))))) (q (q (q (q (q (q (q (q (w 0x147440488111036 0x298219ec171004a 0x248c19e8e69095a 0xcf60b880251036) (w 0xcf419b84cb100d 0x6c40a8d41103a 0x20140b883cd102e 0x96c59f890487a3)) (q (w 0xf4419e860105ee 0xf3440b801b102a 0x2d3a00dc80f1026 0x6c0b88025099e) (w 0x2462e8bbe85ef 0xaa418d82f30206 0x2ca42e583db04c2 0x364152820905ee))) (q (q (w 0xf741f188150492 0x5c401288130036 0x2b6056880e8037 0x9440a8d410b6d) (w 0xedc40340d989ce 0x36450a8277055e 0x204c2878b37015a 0x11ac3a88469102e)) (q (w 0x2b640784e70afa 0x15e42a0839f06f5 0x290440e80ad1036 0x366273880d101e) (w 0x8ec20083a902d9 0xecc347868d0406 0x206c06c8807076e 0x15f40568a410a8a)))) (q (q (q (w 0x2044273880d0af2 0xdec0b188090f6e 0x10042ab40d9901e 0x20441cb89830d1e) (w 0x10cc1bd81631012 0x139c40785790afa 0x2b406c851d1036 0xe846af8806815b)) (q (w 0x159430386b706d2 0xeb206cc81d0fd2 0x1adc1d18519055a 0x11a440b8c450c1a) (w 0x2b41bd8565101e 0x20741bd80d90ea2 0x203c273857d015a 0x1e4211844e81b3))) (q (q (w 0xe0c40b846b0ea2 0x15f4406854108be 0xdec2738a410af2 0x36606c80ad101e) (w 0x382c40e856502f1 0x203c1bd84e70ade 0xa840b3416d815a 0x11a423588170ea2)) (q (w 0x203c273857d02cf 0xe720bcc0d9015a 0x2b44aa838d0ade 0x1d4415086308407) (w 0x2c9c235843f102e 0x2e40a984810a7e 0x117c0b6802500a6 0x5e42bc857d0a82))))) (q (q (q (q (w 0x203c1bd84e70406 0x246a029c0d9015a 0x49c59c814d02a2 0x205c3a882a1030a) (w 0x15e42a08b2708d6 0xdec273857d08be 0xf3c28a80b981b2 0x49e40780ad07aa)) (q (w 0x3ec49582650fad 0x150c0a283f90046 0x203406e8a0f11c6 0x942bc857d024e) (w 0x20243db881109ce 0x2014056842b101e 0x22c471402380a6 0x374363823c81bb))) (q (q (w 0x204446380f101de 0x201440788090f6e 0x8c286877500a6 0x2c9c59488168047) (w 0x20342be8167051a 0x2b440784e70046 0x2e41c6402381b2 0x14e4078023015a)) (q (w 0x203452083891039 0x8c2bc854100a6 0x8e056880f09ce 0x2ce405d80710339) (w 0x22d2029c2a10bbe 0x34c12c40719906 0x2b61b1817305f2 0x2e60f68cad1805)))) (q (q (q (w 0x32444a383251159 0x164462840d988be 0xae02c802a81bb 0x2e2093c4470eb9) (w 0xc040f840b981ba 0x37614d8295150a 0x54608989cd1095 0xe9a0b3c1c90b55)) (q (w 0x1644039416d8ac2 0x16f474341798b2a 0x2462101c1c506ce 0x70c0e2892f02da) (w 0x132c606416d9946 0x70c415816d0fce 0x5b60bc81c5037e 0x224c0b6806d0039))) (q (q (w 0x4dc3d3406380c6 0xb041b483a106a6 0x20ac4098203125e 0x70c0318047011e) (w 0x1f9a036c1bf038a 0x70c0df806d150e 0x2a443e3408f838a 0x16440c380ad05ba)) (q (w 0x54c02388130b2e 0x18c1c587030572 0x2b60e281c3037e 0xae40568d370619) (w 0x15042aa87a70e06 0x204c047887314ee 0x1b43f38063008e 0x224c0e281c3037e)))))) (q (q (q (q (q (w 0x35f427382cc811f 0x2f0c0b3888e815b 0x2b444d82df19d2 0x224c047882b0406) (w 0x11c40985930b22 0x18c699806d00c6 0x2f9c45940639102 0x544089881e80db)) (q (w 0x25a40878528811f 0x44e0a289b2815b 0x546031866f1805 0x142a0b3c06307b5) (w 0x18c490416d80c6 0x46031801082f3 0x2a007c063001d 0x18c158400b80c6))) (q (q (w 0x6fe031855e830f 0x1d320e1c0631605 0x18c60141c580c6 0x9660318ce08407) (w 0x3332130c06319e5 0x18c55f426580c6 0xaa60318e1c854b 0x26d2157c0631d39)) (q (w 0x18c74142b180c6 0xb760318350859b 0x332a16fc0630e61 0x18c64442f780c6) (w 0xc9603188bc85f3 0x140a19ec06311ed 0x18c45a435180c6 0x866031821886cf)))) (q (q (q (w 0xf21bdc0630979 0x18c013403d80c6 0xe0e03189da804f 0x56a0b5c06302d5) (w 0x18c01a415b80c6 0x72e03181ca806b 0x60a0f8c06303e1 0x18c025418380c6)) (q (w 0x836031820c8097 0x3221c4c0630821 0x18c01040c980c6 0xe3603183ba8043) (w 0x372038c06300e1 0x2adc24a406380c6 0x16dc26b84ab019a 0x5f4027809107c6))) (q (q (w 0xd2c54840cd8302 0x54206ec3b313f2 0x54614f8333065a 0xd2e14f85690685) (w 0x2e8c1a6c5e70699 0xe6410185cd1426 0xd2c6b687570146 0xc1c14f81510ef6)) (q (w 0x2e8c6688b988147 0xf4663434b8b9a 0xdc41c4885a872f 0xe5c41083b306d2) (w 0x35b43ab82a10696 0x213a1cbc0a3106e 0x1adc2a085610a4e 0xe661e183c10c02))))) (q (q (q (q (w 0x2b14427856f1099 0x5340b9439d91c6 0x25c4072884f037e 0x7bc0c287110df2) (w 0x48413987570462 0x2ac41ce807f010a 0x28c41b83c106e2 0xe6442d83970ef6)) (q (w 0x305c2a3884e8147 0x2e3c15081530eae 0x216c0518821198e 0xb2c2b640a38732) (w 0x182c117838f02e7 0x6fc0898820837f 0xda428e857102e2 0x387a051c8510146))) (q (q (w 0x6fe42681138202 0x28e051884f0ade 0x213c2a481390a51 0x1e74089884d0ade) (w 0x28e42883c30146 0xefc0518d610fdd 0x99466340a38782 0xf0c1e289a48227)) (q (w 0xf041df8d608463 0x6fe0b881be84cb 0xedc41b42318462 0x5843198277053e) (w 0x8c4410822f00e6 0x28c0df828d060e 0xf041df845680e7 0x168a039c07308be)))) (q (q (q (w 0x1fbc0e983bf078a 0x1ce051885300e6 0xefc2d18c9908b9 0x64a051c3c50782) (w 0x21420c9c3c3077e 0x21541e083bf1172 0xe0c2f1407380e6 0xbfc17d8c310812)) (q (w 0x6fe12483b5045e 0x1dea0e9c6050575 0xefc26884f10656 0x214403988090786) (w 0x2132118c56f109a 0x64e428856f0326 0x15c40c9823110b1 0xf14321419382e2))) (q (q (w 0x35ea0c9c1930786 0xa843ab423186de 0x214c0c080a3010a 0x28c45c88548147) (w 0x28e42883c1077e 0x3b40c982b911c1 0x20241e283bf0146 0x1fba051c85300e6)) (q (w 0x602051c0a304ca 0x1d5a0c9c3b70a26 0x11ac03f88550bbe 0xefc22b845d1172) (w 0x20240f688510782 0x28c13287ef00e6 0x33e40aa819c80e7 0x7e2051c1eb19ba))))))) (q (q (q (q (q (q (w 0x26a132c08f0766 0x109c0f783bd0316 0xc4c137827104a2 0xa4411281f70426) (w 0x11c0dd83430026 0xa4661084d484e3 0x9041ae801700e1 0x5fa038c27504e6)) (q (w 0x33aa0a1c08b0286 0x2c52120c07301de 0x9040be8181027e 0x20fc3bc823d0286) (w 0xaee039883d0f7e 0x1fc0908b870305 0xbee1c78d988597 0x15c21a1c3290015))) (q (q (w 0x7bc146436f82e2 0xe3e4698bbd189a 0xd7c61a8b8706cd 0x6ec1f7435f845e) (w 0xd762e8835c872f 0x209a1ccc24914d9 0x1d7444588850066 0xca46a04033907a)) (q (w 0x874364439d82e2 0x30e417d81c4843b 0xe7e1b18365186a 0xe8632c865b0cbd) (w 0x265a088c1110155 0xc7c1a142338466 0x834114831a8687 0xedc6108760841b)))) (q (q (q (w 0x9dc1a482950836 0x34343ea431b872e 0x4a1a4c1950336 0x355218dc1710636) (w 0xcc408080cd0672 0x3321d3c0730692 0x205428c8c530036 0x1cc0b880250f6e)) (q (w 0x32dc150809a8753 0x337c0058203001e 0x56c629822f06ce 0x5c41d38024801f) (w 0xcc41b7831b0752 0x94c132415b8026 0x89458380d30bde 0xc8c0818255036e))) (q (q (w 0x14f413d816702ca 0x337421185310a72 0xbfc124806b0592 0x59c13d824280d7) (w 0x2584584828d050e 0x14e40f681eb033a 0x83c14a860b0846 0x6ec47781d318ba)) (q (w 0x30cc31c40d38c0a 0x8e40b28103044a 0x178c04d819d04da 0x40e12481d919ba) (w 0x74e57587a902fd 0x2c9c5f58a1f0ec9 0x318c09d8574841f 0x15bc033820f09de))))) (q (q (q (q (w 0x11fc284420f8142 0x6435b82af0496 0x39fc4d180ab071a 0x1ee40e986170ade) (w 0x4ec2358c170a82 0x4c2b780670ed2 0x2820e9c20f0142 0x15bc03381d31402)) (q (w 0x11c4cd875483a7 0x1d4c09b8a570ea2 0x19c0e98c9308d6 0x34c20e9c0a10ade) (w 0x18c2107cd5d0aaa 0xcc439082950c1e 0xcac08a42398672 0x1d4c09b86d714ae))) (q (q (w 0x15f2125cc9308d6 0x1e440bf81410236 0x15542a887a50f32 0x92c2bd820f05e2) (w 0x74c050856f00ce 0x1b2c01c411b80e6 0x2a405386bf0402 0x10e4062814101fe)) (q (w 0x155c0428a1f148a 0x1e943cc87910e92 0x46c34c81170a3a 0x15f427484ed0af6) (w 0x1cc2b780670142 0x1d2c3af84748073 0x287c07f80fb0116 0x1cc09b8a210dae)))) (q (q (q (w 0x20c04286d8814f 0x29c41487530f76 0x15ec01c855300e6 0x2842b780670afa) (w 0x395423582388073 0x4c08d803908be 0x353a01cc1d30142 0x2c5c0428a450dae)) (q (w 0x28601c856f00ce 0x1d1c3a98a070e91 0x15bc03380390142 0xab43f981f08143) (w 0x422053c567142a 0x1194054c14317a6 0x316039857d0af2 0x46e625898d05a1))) (q (q (w 0xd7a088c1110395 0x295c0e5c07f0262 0x3a8400541d3958a 0x2212107c329063e) (w 0xd0211cc5411cd2 0xe2c023817102d6 0x2e1c1c9848482d7 0x51c1ac836505a2)) (q (w 0x32c117811f0ade 0x47e14e88448197 0xccc14e891517d1 0x1e2405085330316) (w 0x22b20a3c131159a 0xb043d581471bb2 0x51e0aa814d105e 0x1eac0a382311089)))))) (q (q (q (q (q (w 0x55441782c1029a 0x266c4224147902e 0x1eac0aa882f008e 0x73c5e14231829a) (w 0x3f402886bb0d86 0xddc1b9817d0dae 0x3041608353056e 0x20bc09888910fb2)) (q (w 0x22840a687ab02aa 0x1460398231102e 0x4c40b88a5710cd 0x144118c231102e) (w 0x35448f814680a3 0x8c452c805101b6 0x318c34640518262 0x362c11f40d59156))) (q (q (w 0x7fc396872f0e02 0x22b4102846108ca 0x17f406a868502d2 0x15fc32a82491142) (w 0x1f6406081650486 0x219c136851d1122 0x30603988850ade 0x3041438e49102d)) (q (w 0x219a060c56f10ce 0x15f206ac56f1c92 0x129c0a3c4d508aa 0x219c3c480f50302) (w 0x6140a54169910a 0x1eac260854100ee 0x318c4cd8a010af2 0xc9c19585c31156)))) (q (q (q (w 0xb3c422882f02d2 0x35440b80471772 0x3042b78867110a 0x1a3206ac009001a) (w 0x52e4558c6305c2 0x219c64280130f11 0x1440ea82570ade 0x2c042bd405181aa)) (q (w 0x20c0ed846107c6 0x51c36286c70dca 0x5f40c081410122 0x20ba06ac07317ba) (w 0x8e45ac41d59a22 0xcac4558c630296 0x5a44338047108a 0x34420a5c0c10ade))) (q (q (w 0x52c40b81db8202 0x144417856f10ce 0x1cc05440c18182 0x52e03986c68153) (w 0x24aa0ffc0730df5 0x1cc03e420580e6 0x8c603986ba80fb 0x2caa11cc0730d7d)) (q (w 0x1cc5bd423f80e6 0x94e0398b608497 0x364212ac0731661 0x1cc5e9427b80e6) (w 0xabe0398d78855b 0x11ba164c073083d 0x1cc05e42cf80e6 0xb4603982e2817b))))) (q (q (q (q (w 0x342041c0730105 0x1cc11e40d180e6 0x4a60398128847b 0x2da002c0730009) (w 0x1cc08440b780e6 0x1be039806e8213 0xc32039c0730199 0x19a066c68d075e)) (q (w 0x5c40ba42e1868e 0x166023805882eb 0xaa0b1c1630b01 0xac45f2402b808e) (w 0x5c60b8819685c7 0x16da043c0f5010d 0x494459419781ea 0x3645f9412588be))) (q (q (w 0x11a445681250b6e 0x3d44e380471096 0x15f406cc0670f1e 0x212a092c347138e) (w 0x40441a83370292 0x51a0a4c86d103a 0x222c0c08149138e 0x15bc436881d0202)) (q (w 0x74009890c828f 0x72c5cb414990da 0xce40fb41cb93f2 0xbc60f4822f0542) (w 0x5242b781d310d9 0x51e2b7881d028e 0x20d473781cb10d9 0x51c195878f024a)))) (q (q (q (w 0x496445856f10da 0x15bc092806d164d 0xa8451d41479116 0x22cc2be845f1922) (w 0x222c092806d0292 0x1b62b78147115a 0x1a34186863b09a5 0x10cc182412581ee)) (q (w 0x15e4027801f07f2 0x134c4798a571cce 0x22c118414781ee 0x92416b41498212) (w 0x47e150811e8397 0x15ea16bccdf006d 0x24fc40b42ff88c2 0xf1c2cd863e860b))) (q (q (w 0x15215ec2bd0616 0x169449e431b85ea 0x96402a43238236 0x245c0f68221045a) (w 0xa34074817280ab 0x182c11789970c02 0xe8c0e1808881d3 0x70e0a5823c82e7)) (q (w 0x3c407787b71022 0x8b60a18bdd17be 0x5f4048813f0295 0x204411e82410302) (w 0x70a12cc1430f6e 0xaea0e1c75f0e96 0x9cc0c981c3053a 0x1fc04881c90586)))))))) (q (q (q (q (q (q (w 0x35b4479830f061a 0x8b412c801d01e6 0x20ea116c1170286 0x7241398193053a) (w 0xc3c00e807f0eb6 0x20345ee8181148a 0x8b608b822d0c2a 0x1b3c10080e30231)) (q (w 0x2e0c09e82af0252 0x7ac555882502c6 0x64c27b83690476 0x21c405e83b70766) (w 0x4c4023883b0f92 0x5f400e808b0122 0xdbc1168bdd0302 0x118457140e38ade))) (q (q (w 0x350c2be8d951306 0x2524412816306e2 0xc7c4bd83b310f6 0x4c4023883b022e) (w 0x4662b7836f045a 0x118422c842f0af5 0x18c471b83428253 0xda4669845f0d3a)) (q (w 0xecc412845904ee 0x1340a08057076e 0x21c408b894900de 0x3c4023883b0f92) (w 0x3420a0c17b0262 0x38dc43e882504aa 0x18cc2eb85bb0c1e 0x286c153887b0c62)))) (q (q (q (w 0x310443b845f0eb6 0x4a40a08b270afa 0x21c4098817b0232 0x8b4023883b0f92) (w 0x38c078856f06de 0x117c4f1887c8233 0x2c9c2be80d110ee 0xc7c26d40d190e2)) (q (w 0x15042a8812110fa 0xecc2bd827706d2 0x25240378461076e 0x74487824101a2) (w 0x28a43ad807f0116 0x3c408c8a1f02fe 0x21c43e4883b01c6 0xdbc1168047022e))) (q (q (w 0x4fc118406f8ade 0x9040c0817d0122 0x14442b640d18286 0x117c18f81c30cbe) (w 0x2a2c4f98c1714ee 0x18fc25786550a8e 0xc0d281a90fc2 0x6640cd81a70002)) (q (w 0x7fc102873d01a2 0x139c0a18449047a 0x627e84f709fe 0x60446380910009) (w 0x287c14740038286 0xedc37681451b6e 0xc0788231000a 0x28cc31f863d091e))))) (q (q (q (q (w 0x6bc0d681b10fa2 0x163c2c585890b1a 0x60a183070002 0x22340bf84550b39) (w 0x18f444c80a70a42 0x3aa444e88910ebe 0x15042c7858b0b12 0x2ac16e400388be)) (q (w 0x3443f287d90e96 0x1194001823d040a 0x31042a0854308be 0x29042bc8b270afa) (w 0x1bc22482bb0002 0x15bc1b7822d008e 0x82c0f84001822e 0xe50a8567063e))) (q (q (w 0x2eac002c09108e1 0x140bf406f8272 0x13147278478800b 0x2a142ae818703e2) (w 0xd4418f85050652 0x29e2b7836f0006 0x34616382ed0765 0x393c307845f1961)) (q (w 0xca418f8d1d0006 0x1cda071c32b0002 0xca418f8d1d1bea 0xcac00080e30f12) (w 0x45c67d876c822f 0x15bc3bf80e30f12 0xa071c32b0002 0x151c5438789146e)))) (q (q (q (w 0xcac3bf80e30f1e 0x3472001c0010ade 0x4c43bb86211702 0x1426584a90eda) (w 0x1d1c3c4879300de 0x29dc22f846505a2 0x151c5458a41182e 0x1e0c02387790d0a)) (q (w 0x1e22071c4490ede 0x347208bc78f0222 0xca41fb81670ab6 0x139c3b682d1090e) (w 0x2c9c18f8d670a86 0x45c30b846914ee 0x1e0c22480e30f1e 0xcac14686850efe))) (q (q (w 0x15bc1b784c90006 0xedc07040038002 0x2c34070c2770526 0x11c15a8383033a) (w 0x4660b782cc81c7 0xda071c31d01c6 0xf3c071800d0852 0xc74146801307e6)) (q (w 0x7ac01782f8801b 0xc74009800d0366 0x8945868b9c801b 0xcd41c180e1006e) (w 0xc7400684e50232 0x11c2b7836f051a 0x36193810d0026 0x23c07280db19d9)))))) (q (q (q (q (w 0x9140f282b50136 0x9cc63f82d30d66 0x9dc1b4891700aa 0x15bc1b783b70766) (w 0x361c0f6802b008e 0x104193891f038a 0xc0068013021a 0xa4c09680be801b)) (q (w 0x25a46f2818500ee 0xbe2a080131412 0xb3400883830569 0x11ac18e8297005e) (w 0x139c2be857908be 0xdbc0868327001a 0x45a006c0030ade 0xa343bf8b271482))) (q (q (w 0x117c51f83d2805f 0x30c54583ab0bee 0x1e2408b86990a8e 0x156146877f0f1a) (w 0xedc3a7865b19d1 0xbc27a807d00aa 0x11243b787830f0e 0x1563c6877f1b2a)) (q (w 0x3b40ef851f007d 0x42437e819315fa 0x365430b846914ee 0x347203bc1ed0b32) (w 0x1db462280ab0e3a 0x2a2c6b385410f1e 0x15403b87890af6 0x11c3bc87830f1a)))) (q (q (w 0x15bc1b780030efe 0x23e00680010992 0x245c63f831b0689 0x11ac3a382a115a6) (w 0x1dc3c4808f08be 0xdbc264805503da 0x11c3bc856f0efe 0xc006878d0f06)) (w 0x38002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429200409),(1,118209782341729),(2,34760307077116529012391962),(5,98967590600839),(6,118209782161505),(7,75263602106722606762000498),(8,98967590600851),(9,1425561),(11,136904701288562),(12,1085494518152028329),(13,8080511673878683500567),(14,1425454),(16,65893578454470843627151505),(17,119309226369078),(18,14362787926),(19,98967926169768),(20,986393881107906624),(21,15503646784),(22,1139547609688113266),(23,69521278092867686699302936),(24,5132066197616287397210596090118258),(25,9298239982625782628448),(26,1085466478256726191),(27,124258371403944),(28,986390583445758096),(29,435807790716356108556700885127),(30,6973711529761297465501),(31,8375646064413279936594),(32,1040432131384664214),(33,1139531664151781490),(34,96768768680078),(35,1581239),(36,9298280512273448853643),(37,9187347842403231072398),(40,1080984319642722416),(41,4888575750432803563758522981294222),(44,12281446447),(45,1035927976699158551),(46,9866182799),(47,102815948390415),(48,96218610016391),(49,9187564043225642967215),(50,8855401009270236061777),(51,14362820694),(52,8486322025807008301209),(53,5050891985803188774629220721950834),(54,16913227900),(55,34760307077116529012391965),(56,9187518976439687954546),(57,4206321569051258929174),(58,62127104729102),(62,1837523629186318408),(64,134155587002482),(65,15052993577442018517068),(67,102815679307801),(68,9335137989766931775669),(70,121510397894811),(73,139102583791803),(78,132505111232681),(79,1117025214175502509),(80,120409006768272),(81,8338914712451731021991),(82,247616118703174374730054041670),(83,616566985868115294897088708753),(84,247617327739705974599488651287),(86,9298140900133431894098),(87,106115422871725),(88,30226576990133590665265222),(89,1139547609687761010),(90,606662256222175263997708968090),(91,20106683054462959648310731288229511202),(92,69823362113466082195267752),(94,30226392410075371403395082),(96,131956093378672),(98,30226724568591977314271255),(100,8892371095453014081650),(101,4868350298161213422220485401141360),(102,7748177509190992322582),(103,53332220239894),(104,11289700138975486173202),(105,132503433502893),(106,2028481147029101878752365689094162),(107,824254950485975175),(108,623986464194194078932973396049),(110,391848905669009433),(111,7969808679346279465096),(116,9335137988666547626099),(117,96218878451851),(129,614090803558107640691197870194),(132,14315123814493904920648),(135,119859250954267),(136,139104396001498),(137,869297544232296616),(138,100065222246415),(139,8338910189606690226200),(141,8338910208852036542579),(142,6494042076319836364822),(143,797233351043711040),(144,11812552719),(145,100065222516762),(146,4464630028179209642009),(147,684626314170916880),(148,6510190606),(149,986399930166952070),(151,1085494517749522601),(153,9664462870),(154,96218878451854),(157,136349106503695),(161,745483),(163,247617327555220518914127839257),(164,2028481148843671343907465085444102),(165,1841990940500246534),(167,1080983769819512859),(168,1085473624813707417),(172,2332724718724998253256490438705158),(173,616563659883116681634249449562),(174,16980345013),(175,8892393620045468917930),(176,72846525437937515333279914),(178,124258908258418),(179,14228750536),(180,131955757875312),(181,968380035307380889),(182,119311441690777),(183,124257364730029),(184,1040432130579021938),(185,1139543210299138205),(186,124257364779122),(188,139103053766856),(193,810745251450986638),(198,119859250954254),(199,1116995523670392952),(200,981902378725490711),(201,96218408034326),(203,56630755123225),(207,94018043199622),(208,98416089710726),(209,124804368777350),(213,8597025012095827361942),(218,1062944631224893505),(219,95117554827398),(220,99515601338502),(223,8855477589711059804274),(226,98968060395688),(227,23757373539),(229,1135043461042815090),(230,8892172917275381571719),(232,1139543209829310579),(233,102816081961015),(234,8855274888140710928406),(236,9150666051479267565703),(237,63227757551671),(238,10847144912192706764806),(242,6863013050369298194547),(243,9150287690829002579996),(244,1135039062660833455),(249,842266599142613106),(250,105562780467222),(251,8486322025807343861928),(252,105563586183232),(257,810744701695393960),(258,1747451636638908488),(262,1117019715275235442),(263,76473745555565137670398087),(264,1085473625619013777),(265,129757875617906),(266,12550791233),(268,1121502421899927724),(269,139104395854000),(270,123616354697173141259911202),(271,792729751214546966),(273,100617462112370),(275,842273745968218226),(276,139104664068210),(280,1751918947952836614),(281,1139543212044017803),(282,6899870498174692049030),(284,1769933346462318598),(287,15089796978749791723538),(289,134154512908402),(292,15504007282),(293,34760417748571573528920098),(297,1824007879146037254),(298,1842004685469474822),(301,139104933027954),(302,3288653839),(303,4612231017211466883163),(304,6899906535768945041562),(305,8523413693229625106605),(306,1135012671697158258),(308,96768768679958),(309,6936818041613878354063),(310,120410684416114),(312,1117013117064552562),(316,102816619585650),(317,15053106169082507141192),(318,1040449172807925874),(322,1139543212044017839),(323,100617327632498),(324,1121513967241756758),(326,15436898419),(328,69521130699044238039449622),(337,1017928977057505394),(338,6973693516462031028362),(340,6899906541266771706006),(341,1139540462795399282),(342,1751930493898776586),(344,1139514622124294298),(345,9335169526510537777267),(347,517946396431958042),(350,727943806191796471040949207080),(356,15052993577442018426905),(357,6899870506970986455055),(358,842273747176202390),(359,20771215915284224475404729802054287366),(360,297135835857889432578000748568),(362,1139547057717354611),(363,111062755410088),(365,9298276030114096889970),(367,9298276004824792498290),(368,14362001467),(369,76473708517959602950963354),(370,846779546565165170),(371,846779546565189746),(372,1121511768487010418),(375,112434676557185976996888658),(376,5111783783781358464647298972590225),(377,8338874179505261527154),(379,9334894775043940892811),(381,842272646657949843),(382,1139537711600148594),(383,6510313549),(385,544759813944144032382082695302),(386,8855274924974552252467),(393,127007150391410),(394,6936818044912748806259),(395,9003029023752843591794),(396,124257498996850),(400,1017933924591100018),(401,576949881816692642272884678771),(402,1085466477988216974),(414,136900741783705),(415,842273747041992818),(420,15435751459),(421,1085494515601891497),(422,130307631440041),(423,102265051111446),(424,132505379938449),(429,76472675504797274000932979),(430,1121523312151019634),(431,102816082509966),(432,6899902032168378056819),(435,810744151738220686),(439,1785970),(442,1121520566325100658),(444,131953878302778),(445,8080516178031825715357),(446,824242854582894678),(448,1171482),(449,98967590600871),(450,9150404784419314008118),(452,139104395690160),(454,1139543212379824242),(455,61057653761032549364220019),(456,1139535512979595432),(459,1035927981665935533),(460,136904701190258),(462,1121489226149281815),(463,465521978510487084133728239750),(464,4868077921731231443083666993283112),(474,9298240004066326732914),(476,130304208887976),(495,53332153016342),(506,534852967607865303783185719431),(510,139102919205037),(548,6510305357),(577,2271877479334687806636249575604240),(581,986391134678147211),(584,12470404365078758055954),(586,12470512453668838203410),(595,1080981568514555993),(608,16107307089),(609,47832447197199),(613,8389140539),(648,132505111208081),(652,819754099772031030),(677,11812577295),(691,1121528813870252205),(692,1121528813869990061),(705,102260487618618),(723,128106460790951),(731,56630755123222),(737,1080962878159519856),(751,1085463728604979342),(752,1117020816129196200),(766,1080990361923018823),(773,132505782313133),(784,1121528812594897041),(815,594245071879327059109264850984),(823,869290946961055897),(828,132506721845329),(833,1135043461982617780),(846,1080983763846643793),(865,14315123789751604543522),(872,118477903405421912725274630),(881,3186983),(903,121510666248348),(904,1085494517279613073),(906,3187027),(908,1080981564084985903),(912,810742502202146832),(913,76472675473257231524511897),(914,1080944184179867760),(923,139102986281117),(924,1116972981198831736),(953,117660294799507),(970,842269349196734606),(986,47832715681821),(990,837768498281513018),(995,963869287847886934),(1001,76472638611309126447677608),(1017,139104932823221),(1041,963872582959571002),(1117,1135009369000992782),(1119,1117019159009239136),(1129,102816082608270),(1134,8855419025868775497821),(1135,102158438020457321854566470),(1137,6107389966),(1144,842270992692158489),(1146,1022423230030520473),(1151,139104396001482),(1155,963850593868234838),(1157,508963389251969098),(1160,80273610948704),(1167,1040432131183337622),(1169,1117010367546597430),(1182,102816149790886),(1190,1134992874514653270),(1195,544997684231585830),(1197,119857237196827),(1199,842269899086766219),(1200,9150670557827942449320),(1201,132505715417264),(1205,13557538989),(1209,136352328237229),(1213,12550840474),(1221,105562780336144),(1227,139104396001450),(1229,4362559517),(1230,1139477232688496705),(1231,102816149790862),(1232,139102985822269),(1233,139104597450972),(1237,517946396431925270),(1238,139104060407989),(1241,517946946456313882),(1251,9298122867041077305433),(1258,7084401006900703273116),(1262,106115020226720),(1273,136905573990569),(1276,5838684185),(1278,68727597850712),(1280,66526963753040),(1284,139104597278893),(1286,8389140509),(1288,981886983817895994),(1290,1121528813870252208),(1295,213009),(1297,544997684231807001),(1300,385050),(1305,62129655578721),(1310,851278747542053002),(1314,180241),(1319,48384350666807),(1321,75264229273503114548084790),(1322,7896044216647773003834),(1323,5838921754),(1324,1425434),(1325,1085494518957400233),(1328,56630755123282),(1329,68725987016733),(1330,53332152991769),(1331,14831853656),(1336,1044962122311319761),(1339,7584096348),(1342,139102986518701),(1346,1121530463808970968),(1349,68725987041360),(1353,14026547288),(1358,111611974123661),(1360,14831853648),(1362,74962256293718162515812518),(1363,57128644878783260614418486),(1368,11878801468),(1369,1450049),(1370,132506990542913),(1378,5838921742),(1379,9335174030107950293146),(1381,436899197002932238),(1383,102816284008602),(1384,1040428282691068039),(1387,1040455772226904243),(1391,56628540153878),(1395,12885688368),(1397,56630687957006),(1403,6899875013319594303622),(1408,6241755206),(1411,124257498947757),(1420,1085473625686147217),(1422,463924093771718670),(1427,7584096344),(1428,132506319544525),(1436,62870636662092568835793031),(1443,63475173277808086433841299),(1445,8389140533),(1447,131953609867318),(1448,139100771688602),(1449,963839045841649750),(1452,1139531660124684353),(1459,1139547609687875765),(1463,8117553791807177547798),(1464,116004383023126),(1470,120409074016413),(1471,1121523314097250473),(1472,842273747780214938),(1474,122105197422654854925770786),(1475,102816485294234),(1476,83569326612506),(1479,103366643802266),(1490,103366643761299),(1493,6107144206),(1500,842273747645841542),(1501,64684099083895969310842941),(1506,74962256293718160435437736),(1518,385046),(1519,3691372569),(1529,1425430),(1530,56630687907854),(1531,1080963973643952178),(1539,846779546095444141),(1545,824256600088977543),(1547,6510313489),(1548,102816283992218),(1549,136352328212647),(1550,1040455773099180166),(1552,1035945574924869696),(1557,11745444009),(1561,139103388950701),(1562,842269349196808334),(1566,139104396050608),(1569,1135026963334570077),(1570,1139543211641249949),(1572,12550840495),(1574,124258371461295),(1577,12550791337),(1578,1040455770549117063),(1582,132506319184045),(1583,130303873360038),(1585,1117024663345430617),(1590,1085497817962438868),(1592,1117010367815032890),(1593,1139516820207960209),(1595,136353804386393),(1602,5838856217),(1646,124259512213643),(1647,124806650757288),(1658,842269348726972551),(1668,1040437629345456297),(1669,8080516174183870578843),(1672,63225878470678),(1678,810742502202212376),(1684,7896026202250471235639),(1685,119857236893723),(1693,69519950035413760782459014),(1694,1139544861982597307),(1695,1121531013564825776),(1696,117659959230487),(1700,98967590600800),(1719,968367938397724810),(1738,8120967241),(1755,6107389999),(1756,1080981564823371862),(1774,1139543212379472041),(1776,5838921745),(1778,9298140877039728304144),(1794,1139531664621674667),(1803,55012581810496695578968118),(1811,102816149790735),(1813,12550758446),(1819,130304678666394),(1826,6107291677),(1841,1080963972637327414),(1843,53332153073689),(1846,132506319282349),(1851,1139514622124294240),(1852,842273747444818089),(1856,1139541007517220880),(1865,1139543211641364653),(1866,9335137989216303423643),(1876,8121000024),(1890,1121521113329107097),(1903,6899861494274374975636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082559 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x38dc68e82090355 0x2b2c22f86330c62 0x4c43bb87891702 0x9dc14180ed0eda) (w 0x2f747228a291b6e 0xc00e8095076e 0x11c006877f0ef2 0x2da001c0010ade)) (q (w 0xae42d9830b03fa 0xda413b83630c66 0x3622f83b3076e 0xb442b9865d0d45) (w 0xa3401785f7022e 0x11243c18a150c62 0x1e24232845f0efe 0x34559878d08d2))) (q (q (w 0x1ddc3b682110ef2 0x1e0c09881450272 0x1dfc3ba84490ede 0x11ac3a384690f12) (w 0x160548004801b 0x1194006802f82fa 0x1dfc3ba876f0f06 0x34740c18044801b)) (q (w 0x36543c687370fe6 0x7403f8747040a 0x28a40bf8a1f055a 0x11243b7878302fa) (w 0x1db425885410286 0x8c408440458a92 0x115c22c801f07f6 0x11400fc13f0a46)))) (q (q (q (w 0x2a2c2bd857d0f1e 0x1e0c3b78143001a 0x7a006c7750efe 0x60c10f401f8286) (w 0x21f43d081850e46 0x150410285510aa6 0xb0c18640458962 0x5ec3ad80450462)) (q (w 0x1fc042808b0122 0x4001800d0026 0x15bc09884c906de 0x1f402b814a808b) (w 0x4a422c80fd01f2 0x7c25880450302 0xc42022c57b0afa 0x15616083b704ba))) (q (q (w 0x209461a833d0595 0x1d6c19b883b00aa 0x116c03f808502f6 0x1146ca83fb10f6) (w 0x340098131003e 0x15bc1b780010006 0x1162be857b0992 0xc00682150025)) (q (w 0x15bc264836f0002 0x5ac0c5802080ef 0xc00680771076 0x13242b7836f0002) (w 0x195435a887c8043 0x26cc32083690d3e 0x124401088250582 0x15bc1b784c90eb6))))) (q (q (q (q (w 0x15f42bd84b10a82 0x1c6c0be80f9143e 0x1d4c69e87548043 0x195415b8de51d02) (w 0xedc3208217023e 0xc2413982750c4a 0x71c2d081c904ba 0x100c22b851f05de)) (q (w 0x2a2c0848d9507f6 0x8c4394873f0042 0x3e403f808b0296 0x5f40bf8a1f01fa) (w 0xc0068013008a 0x13242b7836f0002 0x862be857b0962 0x1504553822f06b5))) (q (q (w 0x1de11c86d0808b 0x123c1a989a10c81 0x1144028077018e 0x20740be817f0122) (w 0x20345458143003e 0xc00680130042 0x13242b7836f0002 0x7e2bd85410afa)) (q (w 0x6640ca830b0f6d 0x227407488288043 0x28cc54582c10cbe 0xf2440888710c7e) (w 0xf2c0d781ad0362 0x163c2c585890b1a 0x15f42588021003e 0xc00680130af6)))) (q (q (q (w 0x13242b7836f0002 0x18cc1988a52803f 0x86c40e4021902e 0x2034010881b04be) (w 0x4c15086310bee 0x15bc1b78001001a 0x117c23587510992 0xc00f8469102e)) (q (w 0x48447188048043 0x7041238251062a 0x1d4415086310042 0x34009880d102e) (w 0x15bc1b780010006 0x11ac234845f0992 0x182c4174021803e 0x93418a812111c6))) (q (q (w 0x4c0e0824704a2 0x1bb437182bc808b 0x120c14780b70742 0x21141d983b70476) (w 0x1f642e181fb0666 0x4c12b88ab1122 0x117c14d809c80ef 0x80c1508720811f)) (q (w 0x11940098077011e 0x11a4022846b08c2 0x1de146811a808b 0x23e009856f06de) (w 0x1204387815d0159 0x15bc06f84e5030a 0x42c69d8d6e813b 0x102c20b808f013a)))))) (q (q (q (q (q (w 0x6f40fb85e112c6 0x14a047c0130542 0x6041a7807f030a 0x3400980ed020e) (w 0x117c26480010006 0x2762b7836f003e 0x6140dc809700a5 0x22ec12f883280a7)) (q (w 0x1264272409791c6 0x169c03c8c6d02da 0x25c03f85df0176 0x17dc0c2817300a6) (w 0x18cc0478ad10e22 0x8400f804508be 0xc00680130542 0x13242b7836f0002))) (q (q (w 0xadc5084053813a 0x114c090852b042e 0xa84029810f031a 0x34010801f0026) (w 0x13242b7836f0002 0x13d42bc40538006 0x23c191805280f3 0x117c00982a10c66)) (q (w 0x3400f8021008a 0xdbc00184c90002 0x18043b540538ade 0x11ac029876904be) (w 0x15bc1b7801f0bee 0x53c00281d480a7 0x8423280130196 0xc2648001001a)))) (q (q (q (w 0x2244260856f06de 0x7c23480530fb2 0x1eac46e806e800b 0x812037c7d91122) (w 0x23e15680c509ea 0xedc11d848315be 0x1442288a10766 0x22443ec806f065a)) (q (w 0x11417580531156 0xc006801304ae 0x119423484c90002 0x50c00f846b08c2) (w 0x162b7836f0042 0x1f2022c143011d 0x4fc0a5814900f2 0x1140c0817d0122))) (q (q (w 0x11a445588910fb2 0x1160a1846108ca 0x9dc150829f1315 0x4c00280450c62) (w 0x13240008003001a 0x8400f846b08be 0x1c82002c56f06de 0x4c14a82a10662)) (q (w 0x1419c801f08d6 0xdbc0008003001a 0xee2022c4c90ade 0x28540b083390662) (w 0x4001800d0026 0x18c400286330992 0x7c1b7845f008a 0xfd457b40458ade))))) (q (q (q (q (w 0xce476f85c280a7 0x14c39280e505f6 0x61459c850d12be 0x119401740538026) (w 0x53c5598052805f 0x1bc19b8845005e 0x11426088910fb2 0x4001800d000a)) (q (w 0x1194234845f0992 0x15bc1b78021003e 0x18cc1918076800b 0x117c235875b0542) (w 0x85c090402f8d3a 0x120a022c17f056e 0xc2c1b5836d03fa 0x54441d83b3076e))) (q (q (w 0x209416080451a56 0x1a743ad82a1005e 0x8400288710f92 0x95c00f846908d6) (w 0x4001800d0026 0x62b7836f0992 0xedc3ae829d1079 0x9dc00980850007)) (q (w 0x5140228b8911c6 0x360238ae6800b 0xdbc4378005101e 0x209c13b80010ade) (w 0xa2c442401f8002 0x8c408886c3076e 0x7b41ab828d058a 0xdc413982171116)))) (q (q (q (w 0x244090836d06d6 0x238c1d9807f0116 0x20f40a2887f0f9a 0x21bc002880f008e) (w 0x7c000856f06de 0x51452c8001104e 0x15bc000886f104e 0xdfc088888a800b)) (q (w 0x3c41298b850766 0x1e04053828d0302 0xa0400988850eba 0x1f341b782570506) (w 0x4c4023883d10fe 0x15bc000886f12b6 0xf46038d48803f 0x2e0400f801d0652))) (q (q (w 0x4c42b7800112b6 0x98200fc00502fe 0x2e0473c8d490442 0x99c2cd81dc8043) (w 0x196c10b868b0c7e 0x1bd45c2836501a2 0xecc12983690dca 0x4c13f878101e2)) (q (w 0x22240c08021003a 0x4c44ad813f003e 0x21fc3e6836f02fe 0x141a3856f10de) (w 0x4023883d060e 0x7c000800c803f 0x2547158120801b 0xe7a006c005001a))))))) (q (q (q (q (q (q (w 0x78c0f7803d04d6 0x1e8c0988077127a 0x747138bab02fe 0x4c3c0401f90de) (w 0x203c00f825717be 0x42b7836f001a 0xedc02c400d800a 0x4c3c08bdf101e)) (q (w 0x3413b8001003a 0x20f4559800c803f 0x2b9a010c001008e 0x287c001402f853a) (w 0x400f800d04ee 0x256c0b58ae68007 0x3413b80050006 0x4ca001c56f0002))) (q (q (w 0xc3c080f3005e 0x9dc00f8021101e 0x90a000c001001a 0x1eaa001c30105ea) (w 0xb6a002c7b103ce 0x9a006c1a30342 0x7e13982750416 0x15f2010cb270f11)) (q (w 0x9ec04184d507f2 0x24412a402f8aa2 0x1160578218807b 0x92029c147149d) (w 0x192037c001063e 0x1de30b87810002 0x1e0203cc57b0f01 0x23e03b80839542)))) (q (q (q (w 0x1e42a487370ed9 0x23c03b87810efe 0x106c2a5845880f3 0x8fa04bca7d07fa) (w 0x1e204ec0fb099e 0x271c03b808f012e 0x20a03bc0010f02 0x19d4310812708d6)) (q (w 0x1e040008c770efa 0x3a4c4ea8d3e80f3 0x183c03c86b7188a 0x96c03b84a703a2) (w 0x44e38c770cee 0x42b840778f02 0x123406a831080f3 0x1e043b787830c82))) (q (q (w 0x20e3bb82c103f6 0x7403f8207003d 0x2fca00fcbdd0302 0x1dd46a0808318a6) (w 0x19dc03b8d1d0652 0x1df463b865504b6 0x1de3c08001138e 0x27cc3f98a091a39)) (q (w 0x175453b84a68107 0x150434b807902f2 0x1e044e380770106 0x1de273800118ee) (w 0x20e18f83b905c9 0xc44bd808d05d1 0x41c886b30106 0x1245dc40318102))))) (q (q (q (q (w 0x11c26587788093 0x20c69487748107 0x1444032408d8002 0x305c2bd874708be) (w 0x1e0418f83291a3a 0x72047c00118ee 0x2741bd8bdd0442 0x155413d85730eda)) (q (w 0xc7c1948d1d011e 0x23452a876f0f06 0x1df4276807700f2 0x23e000878118ee) (w 0x30d44bd801f1a39 0x2f74098807f003a 0x1dd46a08a57158a 0x1e040468a55011e))) (q (q (w 0x23603b80010efa 0x20e3bb808300ed 0x95413d82ff00f9 0x35040be81810122) (w 0x1dbc3c187770106 0x1df43c084ed09d2 0xb9a03bc00100ee 0x9e460c853d12d6)) (q (w 0x1f41948d1c80fb 0x463b8079063e 0x25ea03ec077011a 0xcec041c2e90a76) (w 0x1e4046807700fa 0x2fca047c00118ee 0x34740478097815e 0x1dc041807d1a82)))) (q (q (q (w 0x463b8079011a 0x6ec0078bf2811f 0x1f46a08083011e 0x31dc03c84e700ee) (w 0x2b1a007c08d0002 0x55c17b40779d2a 0x2361078b5080fb 0x1f4c16c807d120e)) (q (w 0x1bc3e389c7072a 0x94033832900f2 0x463b800f09e2 0x5540ab81b6811f) (w 0x72024c0491832 0x11840e682c9043a 0x19c2bd8b4b00ca 0x11c41c88610f8a))) (q (q (w 0x19611b84f1004a 0x25451480ef059d 0xdec110801d17ba 0x54032894d0ae6) (w 0x1e404786990092 0x218403783290f8e 0x13f401280670f8a 0x3c0008c7709e2)) (q (w 0xe947028120802b 0xc7c2b08d490306 0x132c036406580fe 0x1e8c00e813300ca) (w 0x209c4cd818117ba 0x3d4023883d18ee 0x196000885f001e 0x1f4c16c808d0341)))))) (q (q (q (q (q (w 0xc7c6a48e7700fa 0x463b807900ca 0x7ac02f406f802a 0x2f74024801d0302) (w 0x19418f8d4900de 0x3c63b807901ea 0x126000801510be 0x217c07b8d11104d)) (q (w 0x74c00e405f8002 0x203c07b805f17ba 0x5442f800f0092 0x3d400f40498002) (w 0x5442f8049037a 0xc2024c00f0002 0x1241b7403184b6 0xb6018802c80df))) (q (q (w 0xc600a806500dd 0x20f419781890095 0x743d1875d01ba 0x2f7409b807f010a) (w 0x217c07a8b890302 0xc2025c8270002 0x12c407831f003e 0x217c00780f518ee)) (q (w 0x20f200fc001002a 0x2df43d18a0d012e 0x3d40168d4900da 0x20c00a885f001e) (w 0x31dc0378049003e 0x7c04384e70002 0x400a885f001e 0x4c411782ca801f)))) (q (q (q (w 0x5f40c0801d0eb2 0x40338bdd148a 0x1acc1a68364802b 0x25ec1b4865505c6) (w 0x7e29983b30d1a 0x314c6ee87190039 0x7c0ae82a90416 0x21b400a80ed00ce)) (q (w 0x443580471072 0x1adc51e82a4803f 0x8cc4cb82850a62 0x288c43388ff0c02) (w 0x3b400f8865051a 0x27f443682d5002a 0x4435806710be 0x7e0678888802b))) (q (q (w 0x2f4036899d0f99 0x3082016cea913fa 0x7c027802d0056 0x3d44fc818109aa) (w 0x3c00a80470002 0x33c407401580f2 0x946a0801f024a 0x56000800f002a)) (q (w 0x7441c4839b0a31 0xb600a836e803f 0xe0c304822b0425 0x417e827d02e2) (w 0x9e44784007800e 0x2f740ec801c8063 0x1c1c683210e72 0xf8c53240078492))))) (q (q (q (q (w 0x3d400388a50093 0xb400a800110d6 0xb7c11181ca800f 0x2a941248a5b01a6) (w 0x740f680010492 0x1c2db88a5190a 0x21ac07a8015001e 0x2eec1d940078002)) (q (w 0x1b4531879f02a6 0x9e4016800f133a 0x11c41c801500ce 0x362025c0070002) (w 0x15e434683b30d3e 0x40158a01133a 0x15844d14065801e 0xd4434680a10caa))) (q (q (w 0x1be30082ab156a 0x135203ec4691ccd 0x19403e80f50bfa 0xb4003804b00de) (w 0xa42037c00f002a 0x3c000806f01ea 0x1c0258065008e 0x1a3434f83b280df)) (q (w 0x65c421407d8af2 0x194037806d00fa 0x1c0168047001e 0x54c1af40078096) (w 0x1640fc8029003a 0x11c00a80070062 0x22fa003c04b005a 0x30f404088850492)))) (q (q (q (w 0x9dc1b8888b16b2 0xedc1d985b30caa 0x2224413868f0d1a 0x217c00a800f0062) (w 0x1c023883d0002 0xc65b880cc800f 0x9ea025c38d1cc5 0x15e40c0817d007a)) (q (w 0x201440887b700da 0xf6000802507be 0x54024804b1029 0x940168d41007a) (w 0xf600780070002 0xc444c87e100a5 0x46a08025001e 0xf4025c007002a))) (q (q (w 0x741588b8e807b 0x27e464280870262 0x94007807d00da 0x4ba029c81b0002) (w 0x39b428c85cd14e2 0xed45f940598002 0x24c124817500b2 0x12440a40598002)) (q (w 0x54029880700b2 0x940168d41007a 0x267a016c001000e 0x12c016403d8306) (w 0x203c0188888805b 0x540078d41005a 0x1e0008007004a 0x267200ac00f019d)))))))) (q (q (q (q (q (q (q (w 0x1de43c0878d001e 0x1f4036402d800e 0x3c03c8781005a 0xb600387790f1a) (w 0x11c024cd41019d 0x1c000877d0f02 0xa22003c02d001e 0x19c012800700ee)) (q (w 0x3c6dc800100f2 0x2d4a016c00110be 0x12e000886d001e 0x2e041dc80270c61) (w 0x117c194815306f6 0x298c2be81690f3e 0x12c42e885f164e 0x94033802d10da))) (q (q (w 0x9e003800f0002 0x1f3443f80bd1079 0x5f40c0804f019e 0x9e007802701ea) (w 0x220a016cad702cd 0x1a025c5b7019e 0xb4035404f802e 0x108c29c837502ca)) (q (w 0xb61cc8249006e 0x16dc6a0831f000d 0x3c53380b280a7 0x1c541024059800e) (w 0x2c042a6846511be 0x52032c5790afa 0x402380251a82 0x4cc14e8044802b)))) (q (q (q (w 0x2f74407801d00be 0x46a08007002a 0x9a022c027008e 0x5c1c14015802a) (w 0x1d745bf8071026a 0xf7403f8085003a 0x203c527818117ba 0x94003800f002a)) (q (w 0x9c02380011a82 0x3c0254015808a 0x11c0008d41004a 0x350200ac027002a) (w 0x33c0038001063e 0x54000877d001e 0x34745498566803b 0x54003800f0652))) (q (q (w 0x43be800f0092 0x3c00e8021002a 0x2fd200ec0150f02 0x564045817f00ae) (w 0x3fc580846514c2 0xf8c2db85790afa 0x3c00e87870043 0x43be876f0f06)) (q (w 0xdbc013c0150f02 0x13c0298786808b 0x54000877d001e 0x3c1ce85b68093) (w 0x400a877d000e 0x1e00a80491a3a 0x1c02c80650f1d 0x9c3c08783001e))))) (q (q (q (q (w 0x743c383e30a3a 0x5402280010efa 0x7b4559893c800f 0x401280671072) (w 0x560f68192801f 0xfc5e280350171 0x13341938041123e 0x4c015801501da)) (q (w 0x31c200ec001000e 0x13bc424805503a6 0x744918ac50202 0x1c0098001001e) (w 0x20f426183b6804f 0x248c0138035958a 0x4c000800f003a 0x2acc05c401d800e))) (q (q (w 0x5407683270082 0x1c00980010056 0x8c40268302802b 0x12a428c82050112) (w 0x2b4431881670c1e 0x1b415087110566 0x6423583850ea2 0x8c3db88111b2a)) (q (w 0x1504219881b169e 0x40407d80ff08be 0x4c067857d0af2 0x400a8571000e) (w 0x9e01a880e8033 0x3c00e80150032 0xc92007c0070026 0x152a00cca850602)))) (q (q (q (w 0x1c198836707fa 0xcc41b3401d80fe 0xae0c0807f000e 0x6040158ab30a95) (w 0x1b2015c0070672 0x24400e8255005e 0x1efc41f881f14ee 0xce400c802b108a)) (q (w 0x60403f817d000e 0x285200cc001004a 0x42e4806314e2 0x25ec61a8366803b) (w 0x4c403f80190057 0x1c19c817d0302 0x742b48ec48033 0x76003833900c6))) (q (q (w 0x205c23480b114ed 0x133c0808811003a 0x9427484ed0032 0x6628e84e70002) (w 0x209c3ca897b1a91 0x1fc02a81310eba 0x4045628a57148a 0x15c400c883d101e)) (q (w 0x400a80250026 0x66003800f0672 0x1545bf802b104d 0x1fc41e880f07ba) (w 0x60406784d50262 0x3c003801302fa 0x640008015004a 0x172403186788057)))))) (q (q (q (q (q (w 0x8c4078b4f0afa 0x1c009802b0202 0x400a8025001e 0xdf4166400f8032) (w 0x56003800100ce 0x6600383270f79 0x92011c29b0695 0x234a00ac001002a)) (q (w 0x28c16680d70136 0x1c18e8019045e 0x37843a9401999ba 0x1741b0402b900a) (w 0x8bc626853d06be 0x64146802b005f 0xae1468cdd002a 0x1c18e83270649))) (q (q (w 0x337400381e50136 0x248c4088020806b 0x604562805b007f 0x13bc02540418692) (w 0x48c020817b0276 0x540158347006a 0x42b88cdd013e 0x1c009800f051a)) (q (w 0x20cc4118582808b 0x1c009802b02de 0xae0008571051a 0x2804452813b15d5) (w 0x114260802b05c2 0xba015c001001e 0x1c00988270032 0x9a00cc0010ae2)))) (q (q (q (w 0x27c00c8347006a 0x15c414680070026 0x3c015800110be 0x6403a88848033) (w 0x220c3ae83e3010a 0x3c000802b10be 0x20a43dd80208033 0xae41688331046)) (q (w 0x15c466e809f002a 0x1c009828d0002 0x342c60d8ace808b 0x126150822f127a) (w 0x80a022c045104d 0x12e003831d064e 0x2052026c1011355 0xd240e4804d007e))) (q (q (w 0x4c020807f0bbe 0x540078001000e 0x124025804519ba 0x15c400c82a1013e) (w 0x4c007828d0002 0x540258027000e 0x15c466e82a1013e 0x4c007828d0002)) (q (w 0x19a01fc019000e 0x33d411a40418056 0x313405182cd0a7a 0x11666e800702de) (w 0x4c0228041104d 0x42b8828d000e 0x13bc59380508083 0x313429e818f06c2))))) (q (q (q (q (w 0x1c009802b045e 0x1040128571051a 0x40078019007e 0x1160e9880e8057) (w 0x104012802b104e 0x3c00380130002 0x2c0412540198032 0xae53b846907c6)) (q (w 0x1062778c63114a 0x2c9a024c0c10e49 0x1474027c3490082 0x14600085710092) (w 0x4462f82250bdd 0xf8c4ab83270392 0x22244418911063a 0x33740f2804900a2))) (q (q (w 0x1c009828d0ae2 0x224401040118002 0xd2402780411142 0xd1c1708011004e) (w 0x1474007803f0032 0x12a008c0010ae2 0x1ef200cc2a118ba 0x8600383390662)) (q (w 0xa1419582f1005d 0xd2013c28d000e 0x37843b140198032 0x45458e4035902a) (w 0x1d7c06a403f8ea2 0x4040268a45039e 0x4f41a48035007e 0x8601080358246)))) (q (q (q (w 0x205402d80551589 0xcf403440419086 0x2b9a024c0070672 0x12413b82a10042) (w 0x317400a80270032 0x1c0098cdd0022 0x3c14680010ae2 0x661958006802b)) (q (w 0x11a427484ed0149 0xde448583e314ee 0x86417882d1052 0xd24015830517ed) (w 0x400780670082 0x64033851d0042 0x42b88011002a 0x76c4074021801e))) (q (q (w 0x19c00c8021104e 0x712010c0010022 0x14c45b38acf18a6 0x5bc62681e90a7a) (w 0x15c400880150042 0xa3400380130002 0x8940af400f801e 0xcb458c820304a2)) (q (w 0x8c14f80070316 0x7c62185288023 0x11c0128489101e 0x9452b8001001e) (w 0x43c000800f008e 0x540c8817c802b 0x440898039021e 0x40a8829f0046))))))) (q (q (q (q (q (q (w 0x460078047000e 0xde200ac923169d 0x1400a87b518e2 0xcdc4ee820318e6) (w 0xe414e83330316 0x3c0238025000e 0xe0c60e40058002 0x23d4199800b8016)) (q (w 0x1c000832d0cde 0x55c1c0838e802b 0x2e1c5d281310a7a 0x2bc6848cdf070e) (w 0x1404981e9045e 0x40088079002a 0x40054011801e 0x1c00880128017))) (q (q (w 0xee419b89608023 0x4c14f804700d2 0xccc0c589dd000e 0x560038013053e) (w 0x54400a80a100f1 0x1c0098011001e 0x1ef414e8034803f 0x19bc1998d490406)) (q (w 0x9403c8005065a 0x44000800f008e 0x1600f80070026 0xa340238015005d) (w 0x1403c80070026 0x24c0f4800f0022 0x3c0038013000a 0x16008828d0002)))) (q (q (q (w 0xc6411480810d69 0xa8462a400f800a 0x9b4189819f03b2 0x9241068cdd0a72) (w 0x1e40038013000a 0x1c03c80390023 0x25ca00ac005002e 0x4124800b04c6)) (q (w 0x7e0038013000a 0x9f2010ccdf0015 0x1400081e300c2 0xe400f80070026) (w 0xb400a8079000e 0x1c0098005002a 0x2ca403d401580f2 0x14ec297810302ee))) (q (q (w 0x834008831919ba 0x1e400980050492 0x5400380e70382 0x1a0a008c005002e) (w 0x17bc29e8531016a 0x98c18b8b071866 0x41248037044a 0x840038013000a)) (q (w 0xb4008801500f2 0x1c00980050022 0x8c552401180f2 0x78c00280010492) (w 0x4400ac0070026 0x1400881e306ba 0x1a008c0070026 0x14e40b24017863a))))) (q (q (q (q (w 0x1466f81c505ae 0x1adc12781b4803f 0x89430485f10a62 0x140fc8017003e) (w 0x8603c80070026 0x15840218737003d 0x8603c80050042 0x2804011ca450ed1)) (q (w 0x2dbc2778022804f 0x1c19380208047 0xae00282650043 0x2804267813b08b5) (w 0xcc26080270afa 0x4c00b801f013e 0x440008067000e 0x2d1a013c0790042))) (q (q (w 0x9b41438105029a 0xa4c075803b001a 0x9c0c28017003e 0x1e400380130056) (w 0x1c19380050042 0x5e080801a801b 0x5dc1b483b303e9 0x14f40958a9d01ca)) (q (w 0x1400380170046 0x284006800100ce 0x2ac4014401b80f2 0x1adc13a826f06d2) (w 0x14e417985e50bd6 0x6c011800903c2 0x19c0038013002e 0x1cdc00f800d0002)))) (q (q (q (w 0x1405085610086 0x5c522400980f2 0x1e400280090eba 0x26006800100ce) (w 0x1c00983fd072d 0x14bc001401b80f2 0x14006801b003e 0x7da001c0790022)) (q (w 0x1ad42f383691562 0x8a40038013135a 0x6c00f800f000a 0x140fc800300f2) (w 0x10a001c011001a 0x1400f80030ac2 0x44006801b00f2 0x4c14c82688007))) (q (q (w 0x40338017000e 0x340018009000a 0x1cc452400380f2 0x13bc06740098fc2) (w 0x19c28e80050012 0x1400b80790002 0x34008800100ce 0x75c12a400980f2)) (q (w 0x474187871b06aa 0xafc13b84eb092a 0xc341d8803109ae 0x203c1b8801707c6) (w 0x1f3441388831112 0xc0368009107a 0x1c0098005001a 0x403380790a3a)))))) (q (q (q (q (w 0x2600c80038022 0xc28e815b000d 0x1403c80090022 0x220c00b80728007) (w 0x1400480030f9a 0x403380790a3a 0x14ec19f40038022 0x140d1819f0546)) (q (w 0x4143b982268013 0x9e42458c130012 0x1c00980050002 0x5d4005400980f2) (w 0x14124801502de 0x385a005c0070026 0xa006c03d0132 0x32400e400b8016))) (q (q (w 0x4c0028001037e 0x2c0048079000e 0x3124009400b8006 0x1dcc0f9400f800e) (w 0x14117800f001a 0x205401f80070026 0xc0048001004a 0x74c009400b8016)) (q (w 0x24012800b000e 0x4c02280010006 0xc0048025000e 0x9c410140018002) (w 0xa74199818b13ba 0x1c00980050072 0x7a001c00100f2 0x4c196866f0666)))) (q (w 0xc0008079000e 0xe0008007066e 0x3c1178c2b003d 0x4c00080af00f2) (w 0x3000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h92 h95 h97 h103 h112 h117 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082559 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4032,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z982 18),(R u34 Z1811 34),(R u117 Z2781 117)⟩,⟨⟨(R u39 Z307 39),(R Z4134 u112 112),(R u39 Z307 39),(R u39 Z307 39)⟩,Z1190,Z2064,Z3016⟩,⟨(R u15 Z531 15),(R u92 (R u82 Z1329 82) 92),Z2243,Z3637⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1515,(R Z2511 u53 53),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R Z1877 u53 53),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4154,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1218,Z2106,Z3197⟩,⟨(R u92 Z597 92),(R u92 Z1425 92),Z2283,Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),Z1542,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u82 Z1103 82),(R u98 Z1938 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z406,Z1248,(R u98 Z2160 98),Z3321⟩,⟨(R u15 Z632 15),(R u92 Z1444 92),Z2329,Z3854⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),Z2665,Z3988⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4116,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u39 Z2013 39),Z2978⟩,⟨Z455,Z1282,(R u111 Z2207 111),Z3496⟩,⟨(R Z670 u79 79),(R (R Z1495 u95 95) u125 125),Z2365,Z3911⟩,⟨Z949,(R u39 Z1752 39),Z2697,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R u98 Z1827 98),(R u117 Z2788 117)⟩,⟨⟨(R u15 Z314 15),(R Z4139 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1199,Z2076,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z546,Z1355,Z2257,Z3644⟩,⟨Z817,Z1528,(R u34 (R u18 Z2551 18) 34),Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1058 117),(R (R Z1900 u97 97) u103 103),Z2904⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4162,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1225,Z2117,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u92 Z608 92),(R u92 Z1429 92),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3774⟩,⟨(R u18 Z887 18),Z1548,(R (R Z2641 u119 119) u123 123),Z3955⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4077,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),(R u98 Z1948 98),Z2948⟩,⟨(R u1 Z421 1),Z1259,Z2170,Z3328⟩,⟨Z643,Z1452,Z2333,Z3896⟩,⟨Z917,(R u34 Z1721 34),Z2678,Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1161,(R u39 Z2019 39),Z2992⟩,⟨Z498,Z1287,Z2224,Z3517⟩,⟨Z701,Z1500,(R Z2377 u112 112),Z3916⟩,⟨Z953,Z1770,(R u117 Z2736 117),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1837 98),Z2795⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4145,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1210,Z2086,Z3111⟩,⟨Z558,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2269,Z3668⟩,⟨(R (R Z827 u79 79) u112 112),Z1533,(R u98 (R u82 Z2577 82) 98),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1065 117),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z389,Z4166,Z389,Z389⟩,Z1229,(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z618,(R u92 Z1436 92),(R u111 Z2304 111),Z3810⟩,⟨(R u18 Z898 18),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R Z2646 u119 119) u123 123),Z3960⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4085 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R u39 Z1959 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z437 65),Z1265,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3424⟩,⟨Z653,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2343,Z3901⟩,⟨Z934,(R u98 Z1736 98),Z2682,Z4001⟩⟩,⟨⟨⟨Z275,Z4125,Z275,Z275⟩,(R (R Z1179 u95 95) u119 119),Z2028,Z2998⟩,⟨(R u15 Z517 15),(R u18 Z1305 18),Z2230,Z3553⟩,⟨Z719,Z1504,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3921⟩,⟨Z963,(R (R Z1794 u97 97) u103 103),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1025,Z1850,Z2871⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,Z1214,Z2094,Z3177⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R (R Z1393 u95 95) u123 123),(R Z2274 u112 112),Z3704⟩,⟨(R u18 (R u1 Z838 1) 18),Z1538,Z2594,Z3945⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4068,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1077 18),(R u34 Z1923 34),Z2921⟩,⟨Z402,Z1235,(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨(R u15 Z622 15),(R u92 Z1440 92),(R u111 Z2313 111),Z3823⟩,⟨(R u82 Z903 82),(R u92 Z1643 92),Z2654,Z3984⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2968⟩,⟨(R u65 Z447 65),Z1273,(R u111 Z2197 111),Z3488⟩,⟨(R Z665 u79 79),Z1478,Z2361,Z3907⟩,⟨Z938,(R u98 Z1742 98),Z2692,Z4009⟩⟩,⟨⟨⟨Z288,Z4130,Z288,Z288⟩,Z1184,(R (R Z2058 u103 103) u112 112),Z3007⟩,⟨(R u15 Z524 15),(R u82 Z1322 82),Z2239,Z3613⟩,⟨Z723,Z1509,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3925⟩,⟨Z967,(R u34 Z1800 34),Z2767,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z983 18),(R u34 Z1813 34),(R u117 Z2782 117)⟩,⟨⟨(R u15 Z308 15),(R Z4135 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1191,Z2065,Z3017⟩,⟨Z536,(R u82 Z1331 82),Z2247,Z3639⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1516,(R Z2513 u53 53),Z3932⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,(R u117 Z1886 117),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,Z1222,Z2109,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u92 Z603 92),(R u92 Z1426 92),Z2285,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),Z1545,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z185,Z4073,Z185,Z185⟩,(R u82 Z1107 82),(R u98 Z1942 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z411 1),Z1251,(R u98 Z2161 98),Z3323⟩,⟨(R u15 Z633 15),(R u92 Z1445 92),Z2330,Z3866⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1668 1) 34),Z2670,Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4117,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u39 Z2014 39),Z2989⟩,⟨(R Z484 u2 2),Z1283,(R u111 Z2209 111),Z3498⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),Z2374,Z3912⟩,⟨Z950,(R u39 Z1763 39),Z2699,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u82 Z1007 82) 92),(R u98 Z1828 98),(R u117 Z2789 117)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4140 u112 112),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1200,Z2077,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188)⟩,⟨Z547,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2258,Z3651⟩,⟨Z820,Z1529,(R u34 (R u18 Z2557 18) 34),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1059 117),Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4163,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1226,(R u34 Z2119 34),Z3220⟩,⟨(R u92 Z610 92),(R u92 Z1430 92),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3793⟩,⟨(R u18 Z891 18),Z1551,(R (R Z2642 u119 119) u123 123),Z3957⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4078,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1114 82),(R u98 Z1949 98),Z2958⟩,⟨(R u1 Z423 1),Z1260,Z2172,Z3352⟩,⟨Z650,Z1453,Z2339,Z3898⟩,⟨Z922,(R u34 Z1724 34),Z2679,Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,(R u39 Z2020 39),Z2994⟩,⟨(R Z509 u66 66),Z1288,Z2226,Z3524⟩,⟨Z702,Z1501,(R Z2378 u112 112),Z3917⟩,⟨Z960,Z1780,(R u117 Z2745 117),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4043,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z1838 98),Z2799⟩,⟨⟨(R u39 Z319 39),Z4146,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1211,Z2088,(R u92 Z3112 92)⟩,⟨(R Z559 u79 79),(R u92 Z1369 92),(R Z2270 u112 112),Z3670⟩,⟨(R (R Z828 u79 79) u112 112),Z1534,(R u98 (R u82 Z2583 82) 98),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1069 117),(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z395,Z4167,Z395,Z395⟩,Z1230,(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z619 15),(R u92 Z1437 92),(R u111 Z2306 111),Z3811⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),Z2647,Z3981⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4091,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u39 Z1962 39),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z440 65),Z1267,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3427⟩,⟨Z654,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2344,Z3902⟩,⟨Z935,(R u98 Z1737 98),Z2683,Z4002⟩⟩,⟨⟨⟨Z276,Z4126,Z276,Z276⟩,(R (R Z1180 u95 95) u119 119),Z2031,Z3001⟩,⟨(R u15 Z518 15),(R u18 Z1306 18),Z2233,Z3559⟩,⟨Z720,Z1506,Z2446,Z3922⟩,⟨Z964,(R (R Z1795 u97 97) u103 103),(R (R u117 Z2751 117) u125 125),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z1852,Z2872⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4150,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1215,Z2096,Z3194⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R u92 Z1421 92),(R Z2275 u112 112),Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),Z1539,Z2598,Z3946⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z2922⟩,⟨Z403,Z1236,(R u98 Z2151 98),Z3317⟩,⟨Z628,(R u92 Z1441 92),(R u111 Z2315 111),Z3847⟩,⟨(R u82 Z906 82),(R u92 Z1649 92),Z2655,Z3985⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4101,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1132,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2969⟩,⟨(R u65 Z449 65),Z1274,Z2198,Z3489⟩,⟨(R Z666 u79 79),Z1479,Z2362,Z3908⟩,⟨Z940,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2693,Z4010⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1185,(R (R Z2059 u103 103) u112 112),Z3010⟩,⟨(R u15 Z525 15),(R u82 Z1323 82),Z2240,Z3632⟩,⟨(R u15 Z735 15),Z1510,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3926⟩,⟨Z970,(R u34 Z1801 34),Z2768,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4034,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u34 Z1814 34),(R u117 Z2783 117)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4137 u112 112),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1192,Z2067,Z3071⟩,⟨Z541,(R u82 Z1332 82),Z2252,Z3641⟩,⟨Z814,Z1525,(R u117 Z2525 117),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u117 Z1053 117),(R u117 Z1888 117),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z363,Z4156,Z363,Z363⟩,Z1223,(R Z2112 u97 97),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u92 Z605 92),(R u92 Z1427 92),Z2294,Z3771⟩,⟨(R u18 Z885 18),Z1546,Z2624,Z3953⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,(R u82 Z1108 82),(R u98 Z1943 98),Z2946⟩,⟨(R u1 Z417 1),Z1254,(R u98 Z2163 98),Z3325⟩,⟨(R u15 Z634 15),(R u92 Z1446 92),Z2331,Z3868⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1669 1) 34),Z2671,Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u39 Z2016 39),Z2990⟩,⟨Z486,Z1285,(R Z2220 u123 123),Z3505⟩,⟨Z681,(R (R Z1497 u95 95) u125 125),Z2375,Z3914⟩,⟨Z951,(R u39 Z1764 39),(R u117 Z2732 117),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4040,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u98 Z1829 98),Z2793⟩,⟨⟨(R u39 Z316 39),Z4141,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1202,Z2080,(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188)⟩,⟨Z548,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2259,Z3661⟩,⟨(R (R Z825 u79 79) u112 112),Z1530,(R u34 (R u18 Z2560 18) 34),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z380,Z4164,Z380,Z380⟩,Z1227,(R u34 Z2122 34),Z3221⟩,⟨(R u92 Z611 92),(R u92 Z1432 92),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3794⟩,⟨(R u18 Z893 18),Z1552,(R Z2643 u119 119),Z3958⟩⟩,⟨⟨⟨Z194,Z4081,Z194,Z194⟩,(R u82 Z1115 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z424 1),Z1262,Z2174,Z3359⟩,⟨Z651,Z1455,Z2341,Z3899⟩,⟨Z924,(R u34 (R Z1729 u2 2) 34),Z2680,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z244,Z4123,Z244,Z244⟩,(R Z1176 u95 95),(R u39 Z2021 39),Z2995⟩,⟨Z512,(R u18 Z1293 18),Z2228,Z3545⟩,⟨Z713,Z1502,(R Z2379 u112 112),Z3918⟩,⟨Z961,Z1781,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u82 Z1012 82),(R u98 Z1839 98),Z2805⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4147,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1212,Z2089,(R u92 Z3113 92)⟩,⟨(R Z560 u79 79),(R u92 Z1370 92),(R Z2271 u112 112),Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),Z1535,(R u98 (R u82 Z2586 82) 98),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1070,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨Z400,Z1231,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z620 15),(R u92 Z1438 92),Z2307,Z3813⟩,⟨(R u82 Z901 82),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2652,Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u39 Z1965 39),Z2965⟩,⟨(R u65 Z443 65),Z1268,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3445⟩,⟨Z663,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2345,Z3903⟩,⟨Z936,(R u98 Z1739 98),Z2690,Z4005⟩⟩,⟨⟨⟨Z283,Z4127,Z283,Z283⟩,(R (R Z1181 u95 95) u119 119),Z2053,Z3003⟩,⟨(R u15 Z519 15),(R u92 (R u82 Z1316 82) 92),Z2235,Z3560⟩,⟨Z721,Z1507,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3923⟩,⟨Z965,(R (R Z1798 u97 97) u103 103),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u53 53),(R u39 Z1854 39),Z2878⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4151,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1216,Z2097,Z3195⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R u92 Z1423 92),Z2276,Z3726⟩,⟨(R u82 (R u65 Z859 65) 82),Z1540,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨Z175,(R Z4070 u112 112),Z175,Z175⟩,(R u18 Z1089 18),(R u98 Z1936 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z404,Z1239,(R u98 Z2154 98),Z3318⟩,⟨(R u15 Z630 15),(R u92 Z1442 92),(R u111 Z2317 111),Z3848⟩,⟨(R u82 Z907 82),(R (R Z1656 u95 95) u128 128),Z2656,Z3986⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4114,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2971⟩,⟨(R u65 Z450 65),Z1277,(R u111 Z2201 111),Z3493⟩,⟨(R Z667 u79 79),Z1490,Z2363,(R Z3909 u112 112)⟩,⟨Z941,Z1746,Z2695,Z4011⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4132,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1186,(R (R Z2061 u103 103) u112 112),Z3013⟩,⟨(R u15 Z529 15),(R u92 (R u82 Z1325 82) 92),Z2241,Z3633⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1512,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3929⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),(R Z2776 u53 53),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4035,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1826 98),(R u117 Z2787 117)⟩,⟨⟨(R u39 Z310 39),(R Z4138 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1197,Z2070,Z3085⟩,⟨Z542,Z1341,Z2253,Z3642⟩,⟨Z815,Z1527,(R Z2538 u97 97),Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4056 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R u117 Z1898 117),Z2898⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4157,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1224,(R Z2114 u97 97),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z606,(R u92 Z1428 92),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3773⟩,⟨(R u18 Z886 18),Z1547,Z2630,Z3954⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4076,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1109 82),(R u98 Z1944 98),Z2947⟩,⟨(R u1 Z420 1),Z1256,Z2166,Z3327⟩,⟨Z638,Z1447,Z2332,Z3895⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1719 34),Z2673,Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u39 Z2017 39),Z2991⟩,⟨Z497,Z1286,Z2223,Z3506⟩,⟨Z700,(R (R Z1499 u95 95) u125 125),(R Z2376 u112 112),Z3915⟩,⟨Z952,(R u39 Z1765 39),(R u117 Z2733 117),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4041 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u98 Z1836 98),Z2794⟩,⟨⟨(R u15 Z317 15),Z4142,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1205,Z2083,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188)⟩,⟨Z554,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2265,Z3665⟩,⟨(R (R Z826 u79 79) u112 112),Z1532,(R u34 (R u18 Z2561 18) 34),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1064 117),(R u34 Z1910 34),(R Z2908 u119 119)⟩,⟨⟨Z383,Z4165,Z383,Z383⟩,Z1228,(R u34 Z2125 34),Z3223⟩,⟨Z613,(R u92 Z1433 92),(R u111 Z2303 111),Z3799⟩,⟨(R u18 Z896 18),Z1606,(R (R Z2645 u119 119) u123 123),Z3959⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4083,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z426 1),Z1264,Z2179,Z3412⟩,⟨Z652,Z1464,Z2342,Z3900⟩,⟨Z926,(R u98 Z1735 98),Z2681,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4124 u112 112),Z247,Z247⟩,(R (R Z1177 u95 95) u119 119),Z2025,Z2997⟩,⟨(R u15 Z513 15),(R u18 Z1297 18),Z2229,Z3546⟩,⟨Z718,Z1503,(R u127 (R u111 Z2420 111) 127),Z3920⟩,⟨Z962,Z1792,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,(R u98 Z1841 98),Z2859⟩,⟨⟨Z329,Z4148,Z329,Z329⟩,Z1213,Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨Z565,(R u92 Z1375 92),(R Z2272 u112 112),Z3703⟩,⟨(R u18 (R u1 Z836 1) 18),Z1536,(R u98 (R u82 Z2587 82) 98),Z3944⟩⟩,⟨⟨⟨Z139,Z4065,Z139,Z139⟩,Z1076,(R u34 Z1922 34),Z2912⟩,⟨Z401,Z1234,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z621 15),(R u92 Z1439 92),Z2309,Z3816⟩,⟨(R u82 Z902 82),(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),Z2653,Z3983⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2966⟩,⟨(R u65 Z446 65),Z1271,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3449⟩,⟨Z664,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2354,Z3904⟩,⟨Z937,(R u98 Z1740 98),Z2691,Z4006⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,Z1182,Z2056,Z3004⟩,⟨Z522,(R u82 Z1319 82),Z2236,Z3602⟩,⟨Z722,Z1508,(R (R (R Z2457 u16 16) u47 47) u176 176),Z3924⟩,⟨Z966,Z1799,Z2753,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1048 u53 53),(R u39 Z1867 39),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4152,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1217,Z2102,Z3196⟩,⟨(R u92 Z594 92),(R u92 Z1424 92),Z2281,Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),Z1541,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨Z177,Z4071,Z177,Z177⟩,(R u18 Z1094 18),(R u98 Z1937 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z405,Z1247,(R u98 Z2157 98),Z3319⟩,⟨(R u15 Z631 15),(R u92 Z1443 92),(R Z2327 u125 125),Z3849⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1663 1) 34),Z2664,Z3987⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4115 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1141,Z2011,Z2977⟩,⟨(R u65 Z452 65),Z1280,(R u111 Z2203 111),Z3495⟩,⟨(R Z668 u79 79),(R Z1494 u95 95),Z2364,Z3910⟩,⟨Z948,(R u39 Z1751 39),Z2696,Z4012⟩⟩,⟨⟨⟨Z300,(R Z4133 u112 112),Z300,Z300⟩,Z1187,(R (R Z2062 u103 103) u112 112),Z3015⟩,⟨(R u15 Z530 15),(R u92 (R u82 Z1328 82) 92),Z2242,Z3635⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1513,Z2488,Z3930⟩,⟨(R u18 Z974 18),(R u34 Z1810 34),(R Z2778 u53 53),Z4031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
