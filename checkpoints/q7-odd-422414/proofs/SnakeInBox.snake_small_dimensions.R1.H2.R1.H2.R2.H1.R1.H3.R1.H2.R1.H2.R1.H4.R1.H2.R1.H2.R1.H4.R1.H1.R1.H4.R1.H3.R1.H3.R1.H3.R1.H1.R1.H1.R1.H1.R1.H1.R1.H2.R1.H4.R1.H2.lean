import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2485004 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3408255) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 62128917192783) (lf 13577380161132188991536)) (node (node (lf 3154239495) (lf 12215148598) (lf 3154239495) (lf 3154239495)) (lf 3691421747) (lf 12617996333166656798742) (lf 139104664527069)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 33539064422427) (lf 139103322218709) (lf 3359023)) (node (lf 811043) (lf 7047159881) (lf 62129454243913) (lf 3473755))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 114912858284177) (lf 203417436569682)) (node (node (lf 44533509398537) (lf 16107044899) (lf 44533509398537) (lf 44533509398537)) (lf 3557187605) (lf 53332287234073) (lf 3187075)) (node (node (lf 3959660571) (lf 138552290541646) (lf 3959660571) (lf 3959660571)) (lf 68723570860061) (lf 6376054863) (lf 3211577)) (node (lf 30239724216359) (lf 50033081278475) (lf 132506789159081) (lf 3539303))) (node (node (node (lf 900812294115631238) (lf 10201096216) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524477583) (lf 6107619411) (lf 1117027413064843444)) (node (node (lf 3422740499) (lf 128654538260526) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 136904298930377) (lf 3244303)) (node (node (lf 102265051635850) (lf 16643981402) (lf 102265051635850) (lf 102265051635850)) (lf 1876169) (lf 1859683) (lf 3227973)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 1062978719843958954) (lf 3375473))) (node (node (node (lf 13624369291) (lf 102265050841116) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 7852433429) (lf 13872528070709319761976)) (node (node (lf 10182981059645553156114) (lf 138550679928886) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11511025036863824265240) (lf 53332555817037) (lf 3408159)) (node (node (lf 157236471185422) (lf 16644874360) (lf 157236471185422) (lf 157236471185422)) (lf 127007486189767) (lf 57731273482279) (lf 3539279)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 132507057873101) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 53331750395921) (lf 132507057856721)) (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 3959873587) (lf 1777753) (lf 16980476124)) (node (node (lf 963870386017198214) (lf 16107044931) (lf 963870386017198214) (lf 963870386017198214)) (lf 1414162721943142426) (lf 139103322218653) (lf 3506479)) (node (lf 1859747) (lf 15638012103) (lf 57731273269289) (lf 3318163))) (node (node (node (lf 10134610055) (lf 15369109520) (lf 10134610055) (lf 10134610055)) (lf 1062946280693907596) (lf 132506252353741) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 16912449571) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852236853) (lf 103971162662587912732344344) (lf 3293443)) (node (node (lf 3959644179) (lf 15369683030) (lf 3959644179) (lf 3959644179)) (lf 11658900734477227950124) (lf 53332555800657) (lf 3391803)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 9150666052578913616040) (lf 3342697))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 96768768688270) (lf 102157552558725185994768402) (lf 1892567)) (node (node (lf 5570453523) (lf 102266795671606) (lf 5570453523) (lf 5570453523)) (lf 12416639155) (lf 9150562459341049888920) (lf 3391763)) (node (node (lf 10478020865789331144716) (lf 126458870415456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1630279) (lf 126459139874978) (lf 3162439)) (node (lf 2751782921) (lf 15906480331) (lf 68727060930667) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 10469720092) (lf 42333143965709) (lf 42333143965709)) (lf 16174686383) (lf 16443449557) (lf 16712016089)) (node (node (lf 1677910035) (lf 12482986042) (lf 1677910035) (lf 1677910035)) (lf 12416639145) (lf 51133398294557) (lf 3522847)) (node (node (lf 15100780697) (lf 131956831289446) (lf 15100780697) (lf 15100780697)) (lf 127007486173319) (lf 1612345848116068390) (lf 3293523)) (node (lf 58827026571307) (lf 114912858267791) (lf 139104396091597) (lf 3473785)))) (node (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 62127843385361) (lf 132506990739664)) (node (node (lf 113811198697611) (lf 1335386) (lf 113811198697611) (lf 113811198697611)) (lf 102816619602099) (lf 66526963769431) (lf 8658067577)) (node (node (lf 31337759301641) (lf 13825163342) (lf 31337759301641) (lf 31337759301641)) (lf 12550815898) (lf 1135028616360984732) (lf 3277107)) (node (lf 1417385) (lf 15638143177) (lf 108807751456828358694338600) (lf 3514795))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 132506252353681) (lf 8389566517)) (node (node (lf 14026940559) (lf 11677491246) (lf 14026940559) (lf 14026940559)) (lf 16443187381) (lf 123709622509769) (lf 3449251)) (node (node (lf 6107389979) (lf 136353804124246) (lf 6107389979) (lf 6107389979)) (lf 581699) (lf 12987084341976450695256) (lf 3244349)) (node (lf 88859811084653856798556166) (lf 113263389532298) (lf 1630362445917470762) (lf 3457387))) (node (node (node (lf 5033385995) (lf 128653061865496) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 5973385299) (lf 2039929)) (node (node (lf 10403111059) (lf 12214550582) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 51133398212635) (lf 3375385)) (node (node (lf 14832345243) (lf 138553498501216) (lf 14832345243) (lf 14832345243)) (lf 56630687948871) (lf 893029) (lf 3162443)) (node (lf 7046897705) (lf 15906611405) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 132503030833297) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (node (lf 5838675991) (lf 126456320278586) (lf 5838675991) (lf 5838675991)) (lf 12416622745) (lf 68725987057749) (lf 3260709)) (node (node (lf 1253521) (lf 136355146301546) (lf 1253521) (lf 1253521)) (lf 1035945575462789254) (lf 15638257831) (lf 3424599)) (node (lf 58827026554891) (lf 936862535504150670) (lf 8855504637150434525356) (lf 3219847)))) (node (node (node (node (lf 1543626759) (lf 100065222246416) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 132505178595533) (lf 7852548179)) (node (node (lf 927837190347636870) (lf 15435874339) (lf 927837190347636870) (lf 927837190347636870)) (lf 819754100241744018) (lf 66526963769429) (lf 8658034785)) (node (node (lf 7969822186296669536392) (lf 126457662455886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504349) (lf 794719) (lf 3424567)) (node (lf 1876141) (lf 50033081294923) (lf 132506789404841) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 10939990040) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899384334) (lf 50033618231379) (lf 136905641074869)) (node (node (lf 1204243) (lf 123156980039726) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 119311441666201) (lf 3383707)) (node (node (lf 102814874558611) (lf 1876058) (lf 102814874558611) (lf 102814874558611)) (lf 630857) (lf 15101305049) (lf 3350935)) (node (lf 127005875364007) (lf 6241755211) (lf 130307900334251) (lf 3244397))) (node (node (node (lf 10403045515) (lf 10469269532) (lf 10403045515) (lf 10403045515)) (lf 62125695688721) (lf 6241853525) (lf 13872528070710125199448)) (node (node (lf 14161436819) (lf 126456051843126) (lf 14161436819) (lf 14161436819)) (lf 66524279136297) (lf 12765570287955624935450) (lf 3244315)) (node (node (lf 157231907782670) (lf 15705350250) (lf 157231907782670) (lf 157231907782670)) (lf 98530627489893313900199942) (lf 1941733) (lf 3408207)) (node (lf 12416589993) (lf 44535523106831) (lf 110016382146554406048989228) (lf 3178869))) (node (node (node (lf 5301739535) (lf 138548935098396) (lf 5301739535) (lf 5301739535)) (lf 16174686353) (lf 48934106488855) (lf 14020102025498824900700)) (node (node (lf 3691175943) (lf 138550948364346) (lf 3691175943) (lf 3691175943)) (lf 16711622809) (lf 68725987057693) (lf 3309863)) (node (node (lf 123155772539024) (lf 138555109113976) (lf 123155772539024) (lf 123155772539024)) (lf 7047028807) (lf 127008828350631) (lf 3277145)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 62129722695761) (lf 3441021))))) (node (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 53331750412305) (lf 13577312604388730732592)) (node (node (lf 5301723143) (lf 12482723875) (lf 5301723143) (lf 5301723143)) (lf 3959857203) (lf 12617996332616565440534) (lf 139104597410012)) (node (node (lf 118207768879239) (lf 1876035) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001642) (lf 123709890928797) (lf 3408175)) (node (lf 1368227) (lf 7047028745) (lf 62129454243881) (lf 3490139))) (node (node (node (lf 4765048839) (lf 9664413712) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 132506252353743) (lf 203417436569650)) (node (node (lf 10035244958226898321416) (lf 16107462768) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7852171315) (lf 66526963769369) (lf 3195139)) (node (node (lf 6107144219) (lf 14362034262) (lf 6107144219) (lf 6107144219)) (lf 68723570810909) (lf 778327) (lf 3277113)) (node (lf 56628003282983) (lf 58829979607051) (lf 9150666052579048063144) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 113259898847256) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218744414351) (lf 50033618214931) (lf 2040039)) (node (node (lf 5570224147) (lf 131953073193006) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 136904298930329) (lf 3375377)) (node (node (lf 102264984453258) (lf 16912449626) (lf 102264984453258) (lf 102264984453258)) (lf 1745101) (lf 7181492323) (lf 3260741)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 129758144315562) (lf 3441009))) (node (node (node (lf 13624500363) (lf 10469531676) (lf 13624500363) (lf 13624500363)) (lf 11879702697) (lf 14832804051) (lf 16712114409)) (node (node (lf 117108525670547) (lf 12482797626) (lf 117108525670547) (lf 117108525670547)) (lf 11511308765289616048152) (lf 68725987057755) (lf 3440927)) (node (node (lf 1288081172219478030) (lf 16912449637) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 113812943986823) (lf 56631493189671) (lf 3244369)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 132507057873069) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 3277185) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 62127843418129) (lf 132507057856689)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 53332287348821) (lf 139104597410012)) (node (node (lf 963870385950048390) (lf 16643981379) (lf 963870385950048390) (lf 963870385950048390)) (lf 102816351084699) (lf 139103053717661) (lf 3522863)) (node (lf 434221) (lf 13490512009) (lf 66528037642313) (lf 3375457))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 132505178579089) (lf 8389599349)) (node (node (lf 10035389090457605750792) (lf 16912769148) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12416622771) (lf 123709622509781) (lf 3326211)) (node (node (lf 6107127827) (lf 126458199326806) (lf 6107127827) (lf 6107127827)) (lf 11658900734476825231388) (lf 70925010313297) (lf 3506491)) (node (lf 56628003266567) (lf 129206509478091) (lf 1925227) (lf 3359083))) (node (node (node (lf 2885804043) (lf 10201374744) (lf 2885804043) (lf 2885804043)) (lf 96768768655502) (lf 118211795902611) (lf 1892535)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12416639143) (lf 9150593986187843141784) (lf 3424531)) (node (node (lf 10478164980977407000588) (lf 128657893703776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 47834058006599) (lf 128658163130530) (lf 3211591)) (node (lf 7046766631) (lf 13758980237) (lf 62129722712141) (lf 3539313))) (node (node (node (lf 918820095555379338) (lf 123155772080156) (lf 918820095555379338) (lf 918820095555379338)) (lf 132503030849681) (lf 14564368533) (lf 16712016057)) (node (node (lf 30238247673875) (lf 123157785346106) (lf 30238247673875) (lf 30238247673875)) (lf 12416639129) (lf 68725718605901) (lf 3178789)) (node (node (lf 1286289) (lf 136354877866086) (lf 1286289) (lf 1286289)) (lf 1035945575865450695) (lf 1612345298024710182) (lf 3342675)) (node (lf 58827831877675) (lf 113813078204559) (lf 139104396091565) (lf 3506553)))) (node (node (node (node (lf 1006706695) (lf 9663963152) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 62128917192721) (lf 132506990739632)) (node (node (lf 113811198697607) (lf 15033172003) (lf 113811198697607) (lf 113811198697607)) (lf 102816485367955) (lf 53332287348761) (lf 8658067569)) (node (node (lf 48932092846103) (lf 123159127523406) (lf 48932092846103) (lf 48932092846103)) (lf 12550750362) (lf 6510338139) (lf 3309875)) (node (lf 1482921) (lf 15638012041) (lf 108807751488355205353373736) (lf 3539297))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 25841409253391) (lf 8265082710607389065360) (lf 112434676557187076642734132)) (node (node (lf 11879456905) (lf 113261375242286) (lf 11879456905) (lf 11879456905)) (lf 1098979476296319124) (lf 136904298930391) (lf 3482023)) (node (node (lf 50031738707987) (lf 138552827412566) (lf 50031738707987) (lf 50031738707987)) (lf 614467) (lf 12987084341976450695248) (lf 3277117)) (node (lf 100617059377319) (lf 128656552321162) (lf 1630362445917274154) (lf 3506539))) (node (node (node (lf 5033517067) (lf 131951596797976) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 6241820755) (lf 70926621122665)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 31339772813337) (lf 50033349713947) (lf 3424537)) (node (node (lf 14832345229) (lf 15435874405) (lf 14832345229) (lf 14832345229)) (lf 47834057990151) (lf 958565) (lf 3195211)) (node (lf 11879653543) (lf 15906480269) (lf 59930564993069) (lf 3473779))) (node (node (node (lf 1140973579) (lf 128653330300956) (lf 1140973579) (lf 1140973579)) (lf 11879653521) (lf 1761367) (lf 2072701)) (node (node (lf 47832447000599) (lf 128655343566906) (lf 47832447000599) (lf 47832447000599)) (lf 16711622837) (lf 53332555767837) (lf 3309861)) (node (node (lf 15100747921) (lf 138554169589866) (lf 15100747921) (lf 15100747921)) (lf 1646665) (lf 128108608413863) (lf 3473751)) (node (lf 58827831861259) (lf 114363102478478) (lf 9298226494919463764140) (lf 3375485)))) (node (node (node (node (lf 2617368583) (lf 102264245534736) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 114912858316945) (lf 7852548147)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 53332287332377) (lf 8657969249)) (node (node (lf 1269787) (lf 128656685744206) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 6376087639) (lf 3473719)) (node (lf 1876149) (lf 58829979623499) (lf 136904835915977) (lf 3359079))) (node (node (node (lf 40133852274697) (lf 95667712540696) (lf 40133852274697) (lf 40133852274697)) (lf 1360112928808026126) (lf 5839167571) (lf 139104664330421)) (node (node (lf 1812111379) (lf 11677769774) (lf 1812111379) (lf 1812111379)) (lf 31339772698647) (lf 136903762043033) (lf 3326217)) (node (node (lf 102814874558603) (lf 15435874394) (lf 102814874558603) (lf 102814874558603)) (lf 11953940565911115726914) (lf 15101305041) (lf 3547567)) (node (lf 127005338427527) (lf 7315497035) (lf 130307900137643) (lf 3309933))) (node (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (lf 62125695672337) (lf 7852466261) (lf 13872528070710125199416)) (node (node (lf 15944596496403) (lf 128655075131446) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3375389)) (node (node (lf 1288081172219478030) (lf 16107044965) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 98531217785703672605851654) (lf 2007269) (lf 3440975)) (node (lf 11879653513) (lf 43435743043599) (lf 110016824868412175078228012) (lf 3309941))) (node (node (node (lf 43433863553039) (lf 11677319203) (lf 43433863553039) (lf 43433863553039)) (lf 8855234388183685070992) (lf 47834326425623) (lf 14020102025498824900668)) (node (node (lf 5838659591) (lf 13825065027) (lf 5838659591) (lf 5838659591)) (lf 9150418326558640242840) (lf 68725718491165) (lf 3162411)) (node (lf 319523) (lf 5973352521) (lf 1044962122311188646) (lf 3359067)) (node (lf 102816082665643) (lf 53331750412365) (lf 62129722695729) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 62127843434513) (lf 13577380161132188794928)) (node (node (lf 5301985295) (lf 12483584058) (lf 5301985295) (lf 5301985295)) (lf 3557187603) (lf 14564384967) (lf 16980541676)) (node (node (lf 963853893275631750) (lf 15435874371) (lf 963853893275631750) (lf 963853893275631750)) (lf 1414163272303001626) (lf 139103322218701) (lf 3440943)) (node (lf 1400995) (lf 14027399367) (lf 66527500755017) (lf 3539291))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 123709085573265) (lf 203417436438578)) (node (node (lf 10035389073414974177288) (lf 16643981347) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 4094107701) (lf 66526426767385) (lf 3227907)) (node (node (lf 32437539397651) (lf 123159664394326) (lf 32437539397651) (lf 32437539397651)) (lf 68723570745373) (lf 778319) (lf 3326265)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 8855486620552901755048) (lf 3211625))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 5839151123) (lf 2040023)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 136903761928345) (lf 3457297)) (node (node (lf 1286173) (lf 15033213024) (lf 1286173) (lf 1286173)) (lf 1876173) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 1384489) (lf 14027432139) (lf 129207784521898) (lf 3457393))) (node (node (node (lf 15944059559947) (lf 113260167282716) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849705) (lf 16443416787) (lf 16712114393)) (node (node (lf 954848893111279762) (lf 113262180548666) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639157) (lf 53332555816989) (lf 3473695)) (node (node (lf 10537345169) (lf 16913309820) (lf 10537345169) (lf 10537345169)) (lf 127008023109831) (lf 1612345848116297798) (lf 3162451)) (node (lf 1400875) (lf 114912858300615) (lf 139104127639757) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3309953) (lf 1335443) (lf 1335443)) (lf 8633913991695816810658) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 3959840787) (lf 66526426882133) (lf 1056863)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 102816283967642) (lf 139103053652125) (lf 3178801)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 66528037642281) (lf 3440993))) (node (node (node (lf 13355835527) (lf 128652524994576) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 132506252353737) (lf 8121131093)) (node (node (lf 9731956877) (lf 100067235512366) (lf 9731956877) (lf 9731956877)) (lf 12148170901) (lf 136903762043093) (lf 3350935)) (node (node (lf 3959644171) (lf 128657222615126) (lf 3959644171) (lf 3959644171)) (lf 1515697) (lf 106390194929471084095537232) (lf 3522875)) (node (lf 56628540137479) (lf 113813212455051) (lf 58830516477995) (lf 3391851))) (node (node (node (lf 5033287691) (lf 15369175064) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 14228807826) (lf 1761463)) (node (node (lf 10403094675) (lf 113261912113206) (lf 10403094675) (lf 10403094675)) (lf 12282388631) (lf 51133398278219) (lf 3178773)) (node (node (lf 10478164998020038606868) (lf 131956428636256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 56630151028807) (lf 827491) (lf 3293511)) (node (lf 3825606697) (lf 14832771277) (lf 62129722712109) (lf 3359091))) (node (node (node (lf 918828891648401546) (lf 10469810204) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686289) (lf 16443482325) (lf 136905641238745)) (node (node (lf 1677910023) (lf 12483076154) (lf 1677910023) (lf 1677910023)) (lf 16711622839) (lf 51133398229021) (lf 3195173)) (node (node (lf 15100780689) (lf 138553901154406) (lf 15100780689) (lf 15100780689)) (lf 963883583378350214) (lf 15638257891) (lf 3359063)) (node (lf 32438747488267) (lf 114363102478534) (lf 132507057627309) (lf 3539321)))) (node (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 101553901283135817486237712) (lf 132506990543024)) (node (node (lf 783705509597364358) (lf 15033720928) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816619585683) (lf 66526426882121) (lf 8658067553)) (node (node (lf 10330573028832560988180) (lf 13825253454) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 102816283967642) (lf 6510338135) (lf 3359031)) (node (lf 1876137) (lf 8560262142083443769480) (lf 136905372803303) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 139104933028053)) (node (node (lf 14027202705) (lf 117659421818926) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 123709622509721) (lf 3514795)) (node (node (lf 50031738707979) (lf 15033172058) (lf 50031738707979) (lf 50031738707979)) (lf 680003) (lf 12987084341976450662480) (lf 3309885)) (node (lf 96218610196615) (lf 1679437) (lf 1630361895557480490) (lf 3539307))) (node (node (node (lf 80396297311661228071944203) (lf 136349643374616) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189333009) (lf 7852433491) (lf 66528306077785)) (node (node (lf 12013756563) (lf 12214640694) (lf 12013756563) (lf 12013756563)) (lf 66524279136309) (lf 12765570287955625001034) (lf 3490073)) (node (node (lf 990878240020267148) (lf 15436914790) (lf 990878240020267148) (lf 990878240020267148)) (lf 56630151012359) (lf 1876195) (lf 3244363)) (node (lf 12416524455) (lf 1695823) (lf 68727060930637) (lf 3506547))) (node (node (node (lf 1140973575) (lf 131951865233436) (lf 1140973575) (lf 1140973575)) (lf 16174686377) (lf 48934106587207) (lf 70926889558077)) (node (node (lf 3691175955) (lf 131953878499386) (lf 3691175955) (lf 3691175955)) (lf 12416524441) (lf 68725987057741) (lf 3326245)) (node (node (lf 1843353) (lf 136355548954736) (lf 1843353) (lf 1843353)) (lf 5436416071) (lf 15504007367) (lf 3490135)) (node (lf 90067113590792198824411146) (lf 114363102445710) (lf 9298240007367613317292) (lf 3391869)))) (node (node (node (node (lf 4764852231) (lf 9664225296) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 123709085573321) (lf 7852417075)) (node (node (lf 26939175837705) (lf 15704342563) (lf 26939175837705) (lf 26939175837705)) (lf 3825639475) (lf 66526426865689) (lf 14167680481138641338464)) (node (node (lf 1946378259) (lf 131955220676686) (lf 1946378259) (lf 1946378259)) (lf 33539064438813) (lf 6376087631) (lf 3506487)) (node (lf 1026919682631073954) (lf 58829040082955) (lf 136905372803273) (lf 3424615))) (node (node (node (lf 9740205152083657170950) (lf 100065759117336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524510375) (lf 6107603027) (lf 1135043461982748884)) (node (node (lf 3422724115) (lf 15369355310) (lf 3422724115) (lf 3422724115)) (lf 30239992635415) (lf 136904298930389) (lf 3391755)) (node (node (lf 85772310036618) (lf 15704342618) (lf 85772310036618) (lf 85772310036618)) (lf 1679561) (lf 15101272273) (lf 3178821)) (node (lf 6715398561535624495238) (lf 5167996941) (lf 129758144512202) (lf 3342701))) (node (node (node (lf 13624270987) (lf 95667980976156) (lf 13624270987) (lf 13624270987)) (lf 11216124826914660876304) (lf 7852499029) (lf 13872528070710125068344)) (node (node (lf 29139004497941) (lf 131953610063926) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 1810525) (lf 3391773)) (node (node (lf 157236471218198) (lf 16108003440) (lf 157236471218198) (lf 157236471218198)) (lf 98531217821732469624815622) (lf 1892455) (lf 3457359)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 110016824881924623227781164) (lf 3342709))) (node (node (node (lf 3154239499) (lf 11678277678) (lf 3154239499) (lf 3154239499)) (lf 1466419) (lf 12617996333166656897094) (lf 14020102025498824769596)) (node (node (lf 5838921751) (lf 14362001475) (lf 5838921751) (lf 5838921751)) (lf 1531963) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 352291) (lf 7047094345) (lf 1908841) (lf 3391835)) (node (lf 96218878664843) (lf 53331750412361) (lf 62129454063665) (lf 3359103))))) (node (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 62128917192781) (lf 13577380161131920359472)) (node (node (lf 81605370723237347941498886) (lf 13825064995) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32439284424723) (lf 972895731106496662) (lf 16980541660)) (node (node (lf 963870386017198226) (lf 15704342595) (lf 963870386017198226) (lf 963870386017198226)) (lf 1414163272302936090) (lf 123709890863261) (lf 3457327)) (node (lf 1466531) (lf 14564270279) (lf 66527500754985) (lf 3244381))) (node (node (node (lf 13355786375) (lf 9664503824) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 132505178595473) (lf 203416228479026)) (node (node (lf 82209907429028706310520840) (lf 16644333688) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7852204085) (lf 103972048137830297584173128) (lf 3260675)) (node (node (lf 50031738724379) (lf 14362124374) (lf 50031738724379) (lf 50031738724379)) (lf 11658617006051033448476) (lf 1843297) (lf 3359035)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 9150634525732254580904) (lf 3309929))) (node (node (node (lf 2885787659) (lf 10201284632) (lf 2885787659) (lf 2885787659)) (lf 96768768688294) (lf 6107586579) (lf 2039991)) (node (node (lf 5570256915) (lf 138550143057966) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 9150593986187843240088) (lf 3490065)) (node (node (lf 51129237020685) (lf 15369764960) (lf 51129237020685) (lf 51129237020685)) (lf 125358554317000) (lf 1053968771944571042) (lf 3342661)) (node (lf 3825541159) (lf 14832738507) (lf 1941613) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 11879702673) (lf 14832836821) (lf 16712114361)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 68725718605909) (lf 3490079)) (node (node (lf 1286297) (lf 128658296356966) (lf 1286297) (lf 1286297)) (lf 118211393151111) (lf 1612345848116297766) (lf 3277139)) (node (lf 32438747504683) (lf 114912858300559) (lf 139104127639725) (lf 3449251)))) (node (node (node (node (lf 89070240874630) (lf 83572547584016) (lf 89070240874630) (lf 89070240874630)) (lf 8633859947400709554314) (lf 53331750363153) (lf 132506789224625)) (node (node (lf 113811198713999) (lf 737315) (lf 113811198713999) (lf 113811198713999)) (lf 92484965266054652776169490) (lf 53332287348809) (lf 25636634718)) (node (node (lf 31337759301653) (lf 117661569302606) (lf 31337759301653) (lf 31337759301653)) (lf 12550815914) (lf 1008927826794610844) (lf 3162419)) (node (lf 1482915) (lf 15638077641) (lf 108807456308923179341512744) (lf 3490145))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 132505178546321) (lf 8121131061)) (node (node (lf 11879456911) (lf 102266258800686) (lf 11879456911) (lf 11879456911)) (lf 16443154611) (lf 119311441764505) (lf 3416479)) (node (node (lf 6107127819) (lf 131955757547606) (lf 6107127819) (lf 6107127819)) (lf 1507504) (lf 12986944728738600517712) (lf 3178813)) (node (lf 88858040197222780681601030) (lf 129206509461643) (lf 1630362445917470794) (lf 3441003))) (node (node (node (lf 2885902347) (lf 126454038577176) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 1744981) (lf 136354878636214)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 51133398278171) (lf 3277077)) (node (node (lf 10478164998020038606860) (lf 136354475212896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 56630687899719) (lf 860261) (lf 3342663)) (node (lf 7046832169) (lf 15906513101) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 918828892453707914) (lf 15369207836) (lf 918828892453707914) (lf 918828892453707914)) (lf 16174686381) (lf 14832803989) (lf 136904835801273)) (node (node (lf 3691192343) (lf 15369453626) (lf 3691192343) (lf 3691192343)) (lf 101717107875993) (lf 68725718605853) (lf 3227941)) (node (node (lf 1843357) (lf 131957099724906) (lf 1843357) (lf 1843357)) (lf 1035941177416278150) (lf 15638257863) (lf 3408215)) (node (lf 58827831894059) (lf 936862535504150670) (lf 139104127393965) (lf 3187075)))) (node (node (node (node (lf 4764803079) (lf 95667175669776) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 123709085573325) (lf 132506722107568)) (node (node (lf 927820697673220230) (lf 1876003) (lf 927820697673220230) (lf 927820697673220230)) (lf 837769598330101922) (lf 66526426882073) (lf 8658034801)) (node (node (lf 10330573028832560988168) (lf 15369617486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 102816283967642) (lf 6510338127) (lf 3408183)) (node (lf 1482925) (lf 1663051) (lf 132506789404873) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 10200834072) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417102) (lf 1728595) (lf 139104933028021)) (node (node (lf 7674638247921714299016) (lf 11677679662) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 136903762043081) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 827482) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 811075) (lf 12987084341976316444752) (lf 3326269)) (node (lf 127005338443943) (lf 5436448843) (lf 130307900334283) (lf 3178861))) (node (node (node (lf 13624254603) (lf 138548666662936) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 5704933397) (lf 66527500640313)) (node (node (lf 14161240211) (lf 15369420854) (lf 14161240211) (lf 14161240211)) (lf 31339772715033) (lf 12765570287955625000986) (lf 3522841)) (node (node (lf 1812127759) (lf 15704342629) (lf 1812127759) (lf 1812127759)) (lf 56630687883271) (lf 1908965) (lf 3342667)) (node (lf 15637749927) (lf 44535523139599) (lf 68727060930605) (lf 3539315))) (node (node (node (lf 3154255887) (lf 136349911810076) (lf 3154255887) (lf 3154255887)) (lf 132503030800529) (lf 48934106587159) (lf 70926889361469)) (node (node (lf 5838659603) (lf 136351925076026) (lf 5838659603) (lf 5838659603)) (lf 16711622825) (lf 53332555702301) (lf 3211559)) (node (node (lf 1843345) (lf 138554572243056) (lf 1843345) (lf 1843345)) (lf 5973286983) (lf 15504007335) (lf 3539287)) (node (lf 90068884478223274941366282) (lf 113813011087502) (lf 1974385) (lf 3416479)))) (node (node (node (node (lf 2617434119) (lf 113259361976336) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 132505178595529) (lf 6644457523)) (node (node (lf 44533509398541) (lf 15704809578) (lf 44533509398541) (lf 44533509398541)) (lf 4094074931) (lf 66526963769417) (lf 3162371)) (node (node (lf 1946378251) (lf 136353267253326) (lf 1946378251) (lf 1946378251)) (lf 68723570860077) (lf 778331) (lf 3522871)) (node (lf 1368103) (lf 58829979639883) (lf 136905372803241) (lf 3457383))) (node (node (node (lf 756688309946753158) (lf 102264782405656) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524510351) (lf 5704933395) (lf 1135043461982748852)) (node (node (lf 1812127763) (lf 126455514972206) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 136903762026649) (lf 3211535)) (node (node (lf 102265051635858) (lf 16107044954) (lf 102265051635858) (lf 102265051635858)) (lf 1745097) (lf 123709823844560) (lf 3195205)) (node (lf 8486322024707362447522) (lf 6241787981) (lf 129758144512170) (lf 3285391))) (node (node (node (lf 11476885643) (lf 100066027552796) (lf 11476885643) (lf 11476885643)) (lf 11879702701) (lf 6241820693) (lf 13872496542763149099064)) (node (node (lf 46731190542357) (lf 136351656640566) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 53332555817045) (lf 3359007)) (node (node (lf 157236471218190) (lf 16643981413) (lf 157236471218190) (lf 157236471218190)) (lf 118211393167559) (lf 57731273482311) (lf 3490127)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 5301723147) (lf 12214255651) (lf 5301723147) (lf 5301723147)) (lf 32439284441139) (lf 12617996333166656897046) (lf 14020102025498287898684)) (node (node (lf 47832446984199) (lf 737347) (lf 47832446984199) (lf 47832446984199)) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 417827) (lf 5436416009) (lf 66528037642343) (lf 3440987)) (node (lf 129204361732267) (lf 44535523123217) (lf 13577380161132188991568) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ee41282591171 0x15924bec5510bb5 0x159a4bfc331066e 0xd1a4c0c17b0302) (w 0xe141f94983871a 0x1dc11b498587ee 0x1e6e3ff879a930f 0x1c1236fc7ff0dbd)) (q (w 0x15fc4a749898fce 0x128c427498b9292 0x25342518852931b 0x4c40ae498f92ea) (w 0x264e02d80949323 0x25224cac41b07e5 0xc424c6c96b131a 0x1f9c3f249978236))) (q (q (w 0x1f943f387c29333 0x267609888ea9337 0x1ba432e86b70fd9 0x12e625c8346933f) (w 0x1f82380c7ff0e01 0x1f9c3c649a18dbe 0x14d43f2c7e50f1b 0x146429a49a38cba)) (q (w 0x269e2bf8658934b 0x26a649d813111e1 0x1a3a4d5c6df0f15 0x1f8235cc6b90ffa) (w 0x1ffc3c549ad8ffe 0x26c63ff87fc935f 0x26d634789b38f16 0x1e6c3f049b78a6a)))) (q (q (q (w 0x26e62bf89a70aca 0x20aa393c7ff0e4d 0x1e7a4ddc9690826 0x26fe2b589bd8d66) (w 0x1f824e0c0771055 0x270e34789b19362 0x1c524e2c7e10cb5 0x1ffc3e049ad935a)) (q (w 0x10841a347fd8ffa 0x1adc374441b8836 0x1d043ef87b88843 0x1b1a2edc33b0bb6) (w 0x81412646c78f22 0x27260d48234938f 0x272e49f84e510e9 0x20224e6c8070d1d))) (q (q (w 0x1ba6374868f0d6e 0x273e38387c70dc9 0x14d24e8c34907e9 0x4c40af49d38826) (w 0x146428f893493ab 0x27660f7823693af 0x1c3a32bc6570c0d 0x15cc2d3470f8fde)) (q (w 0x163430049db8712 0x10641a3425784ae 0x170a4eec38506de 0x57a4efc24900ba) (w 0x3bc0b049e1939e 0x2796111868493c7 0x1d024f3c5df0c21 0x13f419d87870fbe))))) (q (q (q (q (w 0x27a62ef85bc89fb 0x3a4f5c2f10339 0x1e443c749ed911a 0x27c63e3875c93df) (w 0x1c243afc7910ebd 0x27d6358871893e7 0x26ac29949f78586 0x1dee3ff877a9357)) (q (w 0x1fdc39449f98f16 0x3a4fec6e113f7 0x1dec3f948919122 0x2806455800e93ff) (w 0x3a44ac895001d 0x1ab43a34885910a 0xfb2501c6f50676 0x200c3474a0586ca))) (q (q (w 0x141428083469007 0x27ae17a89ea940f 0x248a257c4af0971 0x1c1a25cc51d0a42) (w 0x2409f4a098d66 0x105c1a3413f8282 0x12e4291890e8283 0x12e64d682c2882f)) (q (w 0xb0c505c6b50e39 0x156c3414a0d8dce 0x1f9c3b84a0f8ab2 0x1204509c6e31423) (w 0x1db63ff876c942b 0x27d43714a178fc2 0x1b9c50582c49433 0x3440854a1b8512)))) (q (q (q (w 0x2206440800e943b 0x1c1c50fc7c71009 0x288e11c8a218d1e 0x1d6a385c6b70e15) (w 0xa24162475b9422 0x233c24888de944b 0x1fdc3fa4a2791a6 0x1ad635a86e69453)) (q (w 0x63439087f10dd9 0x24a4446819c9457 0x28b639e833a911b 0x28be0c28187061d) (w 0x28c62ac855b0d09 0x6724f5ca2f13d6 0x27ac455c9651156 0x1bd2517c2f105ea))) (q (q (w 0x1892356c18d0d5a 0xc3a37ac6af0f9e 0x91a519c32f0442 0x8142e14a35840a) (w 0x28e6134832e946f 0x281a51dc2890609 0x1fdc3be4a3d885a 0xfd23b7c76f147f)) (q (w 0x108c4bb4a4186be 0x245c5034a439242 0x25da522c423085a 0x2372523c8c704d2) (w 0x28f646b88e1147a 0xf84524c9f10dc9 0x24bc2ca892a9497 0x1a54348894e949b)))))) (q (q (q (q (q (w 0x1a5c34d894e949f 0x234c34c88de94a3 0x29564de877294a7 0x214a38cc9890e31) (w 0x5824c4c8570d26 0x1c1e38386b30dca 0xfd41f6805d0129 0x296650a816094af)) (q (w 0x296e291851f1245 0x24ea52ec1b90499 0x88c1234a5f8882 0x298621182610c2a) (w 0x15a2531c51f1281 0xf844874a658afe 0x1acc3b8875d0902 0x58437186e50d62))) (q (q (w 0x1d7643e800e8d63 0x252a43ec889001d 0x48c49a48898a86 0x1a644b54a6790d6) (w 0x1c1c11c4a699292 0x27764ee861694d7 0x169a0e0c1830381 0x29b630a8613071e)) (q (w 0x29be0d982630495 0x29c6478812110e1 0x1b9c403c791100d 0x29ce37481608dcf) (w 0x29444a6869912e9 0x29d6148830e94a3 0x29de1c683910c2d 0x23123e2c6b30f89)))) (q (q (q (w 0x24d253cc8b50922 0x29ee435895109de 0x1f843d5c7ff0f55 0x6440cb82fa94fb) (w 0x2a0621b848694ff 0xeca3e8c7e70fa1 0x2a0e1fa83f7078a 0x184a3e6c7ff0f99)) (q (w 0xf3c2f947ff8b8e 0x6540f086170c26 0x2a1e1b383f4950b 0x24ea544c62b0cf9) (w 0xc3a545c8d10352 0x2a3e0f28a8d84fa 0x198229bc7e50a6d 0xfe41fa4a918fc2))) (q (q (w 0x2a562ac85f29527 0x1f8a54bc2ab0621 0x1c6411d4a999452 0x2a763f7869e9537) (w 0x2a7e0c680010dd6 0x1972550c1e903e2 0x128c32e4aa38c5a 0x2a9e1f38616954b)) (q (w 0x1f82554c7f70f9d 0x190c4984aab8f9a 0x2ab6499892b0c56 0x2abe4b586491261) (w 0x2abc32186451255 0x1a8434f8000955f 0x1a861c283708d3f 0x2ac61078221065d))))) (q (q (q (q (w 0x1892559c03107e9 0xb6c4fb4ab58c56 0xfdc35083f293ef 0x2ade2a185b48d43) (w 0x1c0a55cc2210421 0xa241604abb8fee 0x6fe0c181be957b 0x231255fc275065d)) (q (w 0xd1a560c8f703de 0xa241844ac3883e 0x2b1e0d4823a958b 0x2a9235bc6b70e59) (w 0x128c29b872d85b6 0x2a960d4856a8a6f 0x2b260c485550a91 0x19e2393c7270fe5))) (q (q (w 0x1acc38d4acb89f2 0x17c03085c48d67 0x16c02e85c4959b 0x2b463f28660959f) (w 0x2b4e20982590c0d 0x16fa56ac57f0cc1 0x18a43114ad78bbe 0xa2418888e895b3)) (q (w 0x11b42874adb84fa 0x1ca63948ac495bb 0x1a1a562c2050491 0x104c3034adf8c52) (w 0x1a0a571c57f15c3 0x19144674ae58bbe 0xa243134ae78c8e 0x2bae321854895d3)))) (q (q (q (w 0x10d2576c64b0a91 0x2bbe1fb83f306be 0x1f3a578c4690c81 0x1f1c3d847cf9576) (w 0x2bd60e9824895e7 0x1e7a57bc2af0c81 0x7bc2d946b38d66 0x2bee3fb87ac95f3)) (q (w 0xcb430b4afd8e2e 0x2c06174832e95ff 0x2aba581c60d0be1 0x1adc1814b058a86) (w 0x2c262cb8610960f 0x1eb2585c19f0af5 0x171c30847ad9576 0x2c3612786169577))) (q (q (w 0x1abe38186af0e51 0x1d92394c46d0d11 0x1fbc3a847658fde 0x2c3e31589208ea3) (w 0x1a1a588c4230a7d 0x93c3024b138c6a 0x2c5e3468ad4962b 0x181233fc5c90cfd)) (q (w 0x1f9c3ce4b198b92 0x12e625c865a8f3b 0x169a58dc467068d 0x2c76308861503ba) (w 0xd1a58fc0610765 0x8d2590c4ab0962 0x108c30a47198e32 0x2c9626083469647))))))) (q (q (q (q (q (q (w 0x1972593c387068d 0x1acc1614b29892e 0x118c22646b38ad2 0x2cae57985b288c7) (w 0x8da0a0c41d0281 0x108c1f6441d9412 0x20e641c800e965b 0x1cf2597c7c10c09)) (q (w 0x1cf619d8001153a 0x2a7613f8287153d 0x632598c42d068d 0x11a43414a039406) (w 0x2cd60ee827a9667 0x2cde491812710cd 0x151a38cc7190589 0x1e443e445478aaa))) (q (q (w 0x2cee03b88189673 0x1a1c4634b3d915a 0x148c078815c967f 0x15e62bc8ac89683) (w 0x19725a1c7f70dc1 0x18ac4d8c68f1362 0x2d1e4da8530968b 0x13545a4ca3f1001)) (q (w 0x1a542718b4b8d1e 0x19242a44b4d8a26 0xe641d0873c8a93 0xb0450c8160969f) (w 0x17ce1e885f296a3 0x16ba5a9c2750c25 0x165430b4b558b92 0x1df65a1877c96af)))) (q (q (q (w 0x2d0e09884d91322 0x10e622184390e79 0x2c925acc57d0c2d 0x10a45984b25897a) (w 0xe7c09184d89663 0x1ec43e3878096b7 0x1ec61cf85b509aa 0x5725aec2af061d)) (q (w 0x138c26c4b5f8242 0x2bd657a824c96c3 0x2d8e030805907e5 0x27e626b89f90a61) (w 0x1b9e34786e702bd 0x1e0c31087910fa9 0x1aac39c87568fab 0x16f25b2c001074e))) (q (q (w 0x1e3a5b3c3ab0bca 0x10342ff478f9672 0x282c3ba4b398b02 0xc444574a0b8582) (w 0x2dae50c82c096d3 0x177c4634b6d82ba 0x2dbe34b86911186 0x1dc63b8878d0a61)) (q (w 0x1e3623f8a1302c1 0x14d250aca1502b9 0x74c0e04b7187fa 0x1a3c403877496e7) (w 0x1a3a5bac481100f 0x13e45a34b779002 0x2cfe2718b3e96f3 0x2cfa5bdc4e3168d))))) (q (q (q (q (w 0x1fdc4004b3f89ba 0x19e43fac68f0fea 0x2df63a3833a9003 0x1e7a5bfc7f30cf5) (w 0x15fc2b2868f143e 0x26bc38a479f9186 0x1dd63c887748e2b 0x20224d7c0fd16e9)) (q (w 0x1a3c1848a1f8d6e 0x1c7e39d871e96eb 0x2e0634782c11012 0x2e0e1f9802d07d9) (w 0xdc25c2c3210609 0x14fa5c3c3ed1706 0x270c4d34b898966 0x2e2e07e815c9387))) (q (q (w 0x2e361e883cf0a7d 0x15923fec7fd0d1d 0x284423f4b8f8afe 0x2e4e1cb85c49723) (w 0xfd23a0c7410675 0x4c41844b958056 0x5041d58b86972f 0x3c441d4b99868e)) (q (w 0x2e7609884d89737 0x1a3a3a2c7450675 0x8742ed4b9f8a3e 0x15ac0e585929743) (w 0x9e440b4ba38aca 0x1e0e3c88782974b 0xb0250fca1f0d1d 0x270c4614ba781fa)))) (q (q (q (w 0x1e7e3cf88be9753 0xec25d4cba9117d 0x2eae2df85bd00c6 0xcea50fca1f0609) (w 0x14ca3a3c7470baa 0x26ce2718b9f1366 0x2d263478b4909ad 0x19f25cfc35107b9)) (q (w 0x1e40af47278e4e 0x57a5d7c123175b 0x205a525c0791496 0x6242a34bb180f2) (w 0x6f60c181bc8a8f 0x190231ec55b0c79 0x6242a546418ab6 0xa660c382988a97))) (q (q (w 0x832105c1850415 0x614108420d830a 0x83e0c2820e8423 0x276a0e1c1830385) (w 0x156c31f49db8aae 0xa5e0c382968c7f 0x168a2f8c5590be1 0x155c2d245a38aae)) (q (w 0x16a62ab85a88b4b 0x169a2fac5590be9 0x156c57845a78aae 0x2bae0c48aea95e3) (w 0x2bb255cc1851571 0x156c57b4aed8312 0x15260c4854895ef 0x269a0fbc17d03ed)))))) (q (q (q (q (q (w 0x153c2c749a78d2e 0xd76198835c8b1f 0xe9a1d4c3330751 0xccc1d243a78666) (w 0x7e60be81f8874b 0x164a2c8c54f0b21 0x154c31945938a9e 0xa3e0bf828e8c67)) (q (w 0x17720d7c17b035d 0x15442ec45dd8aa2 0x112619a84488bb3 0x6c20fac17d03e9) (w 0xcc41ad41b182f6 0xd66198835886b7 0x278a2a2c1810a89 0x1a6439649e38a32))) (q (q (w 0x2c0e2ac8b028e5b 0x2d824c8c51f1321 0x1a6c4e94b618a26 0x95e34b825693a7) (w 0x2ac24dcc6971371 0xccc5b24ab1830a 0x14de34c853696cb 0x2d3a550c17d1541)) (q (w 0x144c5bd4b4f8666 0x10e619a843896f7 0x292a4fcc51313f1 0x14644d94a4b8a4a) (w 0x105e20b86b09367 0x2354c6a90001 0x1a8c00046ab8d56 0x1a9635280008d47)))) (q (q (q (w 0x152000c6a70001 0x1b2406540558d7a 0x32e36580ca8d4f 0x632358c6eb0319) (w 0x1bbc0c646bd8dda 0x1b2e378818c8d93 0xcea0c6c6f30319 0x1d0c19d46eb8e7e)) (q (w 0x1bb6404868e8677 0x1a72347c8050d1d 0x203434e46ef9016 0x1b763fb86dc8d3b) (w 0x1a9a02ac7f700a9 0x1f9c36946a78fee 0x32e3f380ca8da7 0x1b52362c7c70d89))) (q (q (w 0x1cec36b46d58f22 0x1bc63f787948daf 0x1bea379c7ef0e91 0x1fc43a946fb8fde) (w 0x1a8e3f886a28e77 0x1baa35ec7f10d79 0x1f7c35246eb8fe2 0x1b263ef86c88d4b)) (q (w 0x239fc7df0e81 0x1efc36540018f7e 0xcee3df833a8d97 0x1da23a0c7890e99) (w 0x1e2435447438f12 0x1d163c487448d53 0x1c9235dc7390d75 0x1ce439b47258e72))))) (q (q (q (q (w 0x1aae39c86aa8e6f 0x3a0c1c183001d 0x624007418f831e 0x6160c2800e8313) (w 0x3a0c3c187001d 0x228c00747399136 0x1d3642d800e8e93 0x3a3a9c8a7001d)) (q (w 0x20540074769913e 0x1e003819c801f 0x672005c00b0339 0xcdc2a2400d801a) (w 0x15542a5419d8a9a 0x152e0eb89da8a8b 0x2c0a3c4c46515ed 0x148c5c54791879e))) (q (q (w 0x1efe28f8b428f2b 0x26ba3e3c69516f5 0x1a544d947df8a46 0x1fbe52a85648fcf) (w 0xf8a3f8c34907d9 0x27c426d848302ae 0x200c3478a3f1422 0xe7c5cf47f796ee)) (q (w 0x1d6651f8758900b 0x8940c885a70c2d 0x202e58e8809952a 0x61a406c1271709) (w 0x185240ac00b000e 0xdec501485b87a2 0x16142c38a029137 0x228e02f820e913f)))) (q (q (q (w 0xc44453c05f0279 0x26ce3fe8604935f 0x276e32e8a1708fd 0x1e523adc75b07c5) (w 0x295642e8a178246 0x57a581c5e91639 0x48c1f18b439492 0x5bc40b885d00f2)) (q (w 0x1741d94b7b82ee 0x2e2e1fa83ed170b 0x184430b82251529 0x3ec07b86aa973f) (w 0x2ec41ef4bb382c2 0x2d6a5d8c3f90862 0x16c1074bb589de 0x34003875c976f))) (q (q (w 0x2d0c1ef4bb98016 0x57a5a1c079080a 0x48c5a04bbb80e2 0x5bc41d885d177b) (w 0x125c5c84bbf82ea 0xb441974b918dc6 0x2f0e2e489b29783 0x5725e2c6e91681)) (q (w 0x2d3a5e3c9cd0d6a 0x135c26c8bc9888e 0x3bc5e34bcb8a3a 0x2f3645a864d115a) (w 0x11fa4ffc9ff09ad 0x125c07884d70ede 0x3cc4ed4bcf8882 0xbcc17b8bb893b7)))))))) (q (q (q (q (q (q (q (w 0x1df426b4bd1917a 0x5d441d81231682 0x49c4ff867c97a7 0x172440049ff8642) (w 0x203430e84d697ab 0x187433e4bd78cfa 0x2c562e38b1497b3 0x2db25edca1302b5)) (q (w 0x88c2fa4b6d8512 0x2f7e1278bc097bb 0x11045df80f11721 0x2f345c8c1751076) (w 0x5d442e883b0246 0x3cc23f4bcd82de 0x2f365e688c497c3 0x276a5f1c02b0305))) (q (q (w 0x3c423f49db85b6 0x2f9e3a287a697cb 0x2fa624b80f10f19 0x2eaa5f5caa90c41) (w 0x48c3734bed8bbe 0x17643a287ba8dcf 0x192445f4bef843e 0x16bc579877297e3)) (q (w 0xe7c1a8854308fa 0x29f45aa47738882 0x29f63158543134e 0x12044e8c07113a1) (w 0x1b944f88bb097e7 0x1ba45d64bb1975a 0x10c45d8881697eb 0x2f365e688b69763)))) (q (q (q (w 0x2f345fbc51f116d 0x27fe27789fe979b 0x2fe62eb85d51405 0x2f4a3fec7fd0bfd) (w 0x2fee0b7885d09de 0xd6a5fec0f114e5 0x2efa5ffc6ab0e9e 0x22d43768c018842)) (q (w 0x2f365e688b70c8a 0x2f5a601c5e30c25 0x2e025ebc4ef024e 0x2fdc5e64c058512) (w 0x48c27784d6979b 0x2ebe5d78816980f 0x302608d827d0621 0x1352605c7d10efd))) (q (q (w 0xe7c5a547d58faa 0x303e1e78688981b 0x1772608c3c70b79 0x304e2da85af0432) (w 0x1a225dcc8bd1771 0x2fc3554c1589ba 0xe7c2d984db009e 0x306600e835c982f)) (q (w 0x163a60dc5c70d11 0x26c432c8c1d83a2 0x200c4cc85430c32 0x1cfc3d287b91826) (w 0xe7c606843d0dd6 0x16ba30ccb7715f6 0x177c460839f0a86 0x9e430a4c1f8b8e))))) (q (q (q (q (w 0x1aac3a74c218bbe 0x142c28683469847 0x100c5d286148a17 0x1ab43de450d87f2) (w 0x27bc286852c8f7b 0x119c599450d939a 0x2e9660f8bf09667 0xf7c1ee874b1831)) (q (w 0x2fc624f85290dd6 0x14b41fe83fb0c31 0x181c0e6865a8c33 0x172433c4c198b1a) (w 0x21740b3883a984b 0x14cc29a84e50946 0x231420089cd13de 0x19f410f85d8984f))) (q (q (w 0x645e545d98cf2 0x21740918bc702be 0x14cc201881702ca 0x2c72614c87b1176) (w 0x30a441d4c2b8c92 0x1ad424f84990946 0x23144e689ef0f06 0x231c2ef850c9853)) (q (w 0x19e42be8aba8a1b 0x2664286862b0cb2 0xfe45bb8a291006 0x14364e689ef0a5a) (w 0xa940e885d10319 0x1d1432c86790cfa 0x186421e862b168a 0xfec28688c1181a)))) (q (q (q (w 0x28a4614852d07fa 0x200c5bb89ef1332 0x21ec45888bb139a 0x143661388c3118a) (w 0x2fc230cc19d0c45 0x177c60f88c1073e 0x137c27088b11176 0x2aee24884e3118e)) (q (w 0x2aec2718c15118d 0x27345bb875f15f6 0x309c461850d118a 0x2e965d288c69577) (w 0x2e965d28689118d 0x171c2ef8c171181 0x2df4344887b1162 0x11fc23e83530696))) (q (q (w 0x2bec5d288b50882 0x27345bb87750f06 0x138426e88b11176 0x143427188c709be) (w 0x143655d8c271186 0x2aee1c483850c21 0x2e9630a838f0c25 0x2e6a5f8c2790c2d)) (q (w 0x307432e4b9b82ce 0xae41474c178cb2 0x1bac3d28c168573 0x1cfc3c384fe983b) (w 0x1884064844889ff 0x1e5c0ce47878c46 0x143628688b6984f 0x2e82614c0e702b9)))))) (q (q (q (q (q (w 0x2e862ff86070786 0xee42d74c2d8afe 0x1eec2ec4c2f8786 0x18ac61245d98e8a) (w 0x26ae4d5815c984b 0x30c61c6839113cd 0x30ce08181010eb9 0x228a61ac35108f9)) (q (w 0x17d261bc3110442 0x30e62e285bd0402 0x2eba61dc5e90d11 0x1ad40b7885d02ee) (w 0x143445c88b7139a 0x2eac2cb8ac88a1b 0x23045d7c5df13ce 0x30fe52483de987b))) (q (q (w 0x2f72620c643117d 0x2f762de85c507a2 0x310e36486fd03ed 0x16f2622c9b50a65) (w 0x16741a34c478bc2 0x12dc25683469893 0x131425f8346895b 0x119c1e68982896f)) (q (w 0x13162f08610897f 0x1a1a4c1c5e70d11 0x35414c4c4b8c6e 0x7d2626c30f0626) (w 0x1882627c6b10df6 0x22d2628c8030fa2 0x15f42b44c538c8a 0x315e08d8bc698ab)))) (q (q (q (w 0x120a62cc6371771 0x27343ba8c5b81fa 0x191c45f88ad06a2 0x143445b84410c86) (w 0x279a286c50d18a6 0x171c60a4c5d9662 0x314a630c5af18bf 0x10f45e44c6386a2)) (q (w 0x31961fc86169793 0x131261ac4411869 0x201c61a44c59662 0x319e2e38684900f) (w 0x1a12634c0ef02b9 0xe5c3f84c6b8bd6 0x2f5e1908bd698db 0x31be1f68387170d))) (q (q (w 0x135a638c2230415 0x2243ae4c738262 0x1d441d34089811a 0xa8c3194751945a) (w 0xd1a63ac6210c4e 0x124c5f04c778c6a 0x31e6069831097c3 0x14429984070ea1)) (q (w 0x47c5d94c7b89ae 0x31ec26a4c7d82be 0x28fc247848b0f16 0x230c5bb8b470d72) (w 0x110428688b11176 0x16c5f8809498f7 0x17141f98b830b3a 0x31fe28688b3170e))))) (q (q (q (q (w 0x2f8441d816714a9 0x1e143bf84211422 0x2bac63f839709aa 0x110432388ad117a) (w 0x191445a85ab18f6 0xfe46224a558c86 0x120a52aca5517c3 0x28b434f835701fe)) (q (w 0x1354145839b0746 0x28fc247848b0c4e 0x2ddc5a38a110fa2 0x295446085431006) (w 0x21ec45888bb0882 0x191c4568643117e 0x181207fc645116a 0x3fc45b43578f1e))) (q (q (w 0x841ad40ff9172 0x1a2252ac47f08fa 0xfca63dc3470bca 0xebc2e28c7f80b6) (w 0x311e1d58c469903 0x14c2641ca79168d 0x101c37547e58fca 0x8542d84c858e96)) (q (w 0x71c0c685cd0c02 0x18bc33085670e8a 0x15fc20684070c5a 0x22c445d88c31752) (w 0x1f843e0854310f6 0x2bec401879d0d72 0x1d2a643c8bf16ee 0x32141ac4c898dd6)))) (q (q (q (w 0xcfc2874c858a66 0x32365a388b89917 0x14cc2098171102d 0x128c41d86b90f16) (w 0xf042994c8f9186 0x1e2c3f986790bb2 0x1ae42fb88b11176 0x231446385ab0c56)) (q (w 0xd7c1f28c2a8bb3 0x121c21b8b4a9923 0xe5c1d78c331922 0x17642ef85bd116e) (w 0x20ec24c849f0912 0x23146468c8f0946 0x22f42a488b901fe 0x32122ecc50d1166))) (q (q (w 0x1e7c2bf85670046 0x143445888bb1186 0x1ae43c5854308e6 0x126424f88030f3a) (w 0x2d2e32488bf168e 0x30ce2c381a50acd 0x159c642c2b70cb5 0x16c40f2830e991b)) (q (w 0x14cc1fc86110b8e 0xa244578c8d0afa 0x1f843c5862304fa 0x1e745a58b7715f6) (w 0x150c35c88030fa2 0x19344568649117e 0x1c40538816991b 0x8541f683f7084e))))))) (q (q (q (q (q (q (w 0x16c41cb83b7077a 0x1aec2e9803d0b5e 0x1d2c3a786eb0d7a 0x159c1a4802306b2) (w 0x323431786550aca 0x12642518b4b1866 0x1e7457d8b47093e 0x1ae44018b770d86)) (q (w 0x22fc2ec88c10a86 0x11cc3268649115a 0x22cc43d88b11176 0x3fc46288b90a1a) (w 0x29e07e8160807b 0x22e407f803d1905 0x3fe1cb83f2807b 0x2c6a1dec3490ac9))) (q (q (w 0xe241f645d3878e 0x1d741d783f28bb3 0xeac4ca46bb8112 0x1d761e486108d87) (w 0xd1a4cac4191585 0x2b0e2ef8c311666 0xd945028b8507e9 0x2d2e07e89909637)) (q (w 0x20225c2c35f1715 0x1d745cf48098792 0x20264048b1c9907 0xa3a646c59916a5) (w 0x4c45b44c8f8e22 0xdf460e4b698236 0x1e2c3f085350cb2 0x231c27188b6983b)))) (q (q (q (w 0x2da2648c8b9007a 0x278c45788ad052a 0x22d2457c15f13aa 0x2245434b698c92) (w 0x59441d46bb8d76 0x11c20b2c071115e 0x23145d48629090a 0xd1c22580e30c8a)) (q (w 0xfcc1fa83ab06be 0x137445e86bb02ca 0x22cc01e84e510ba 0xfe44e686b50a1a) (w 0x1e2c4e988170a6a 0x38e45c88c30d72 0x321c63a84cd18c1 0x2bec45f86730a86))) (q (q (w 0x1d143ed8b771552 0x22c445d88c3081a 0xf445c84e109be 0x112c07188c08897) (w 0x324435c878b0a6a 0x3052071c8b51172 0x17a460a444b8bbe 0x2eec1f944719716)) (q (w 0x171c2d7839709a2 0xd242b2857d0c22 0x1e7429a83f908e2 0x200c3c586b515f6) (w 0x150c35c89cd16ee 0x22fc071844b1182 0x324445c88b716d2 0x38e28688b3007a))))) (q (q (q (q (w 0x1aee294849f1859 0x1aec457c6451189 0x112c46186b90f82 0x22ec2d58649117e) (w 0x22dc26f86731162 0x22ba35dc03d1172 0x1e7e45f85430f3e 0x8c2b3857f115d)) (q (w 0xddc51686f306b2 0x22c445d88c30f3e 0x22e401e84df09c2 0x1e742a1850d116a) (w 0x31823cfc8bf1006 0x2cfa457cc2909a2 0xd1c457848708ca 0x22f42388419083e))) (q (q (w 0x23042a18489116e 0x18842668c1288e3 0x1e9c3dd8ba30caa 0xd242b283810e8a) (w 0x1e743cf85f708e2 0x200c35a8afb1552 0x22fc2a189cd16ee 0x38c35d88c10c92)) (q (w 0x22cc45888bb116a 0x138464886730a1a 0x22e401e88b709be 0x11c63f0865881c7) (w 0x2952044c1650111 0x1a220b2ca2d0de6 0x4bc35546bb8bbe 0xfc41cb84db017e)))) (q (q (q (w 0x841a48b7d0112 0x11f41fc840d102e 0x1e0c29a89d308fe 0x27343c586b50eea) (w 0x22ec22588c30d72 0x1434459887b1162 0x217426f84e11922 0x110445c803d09ca)) (q (w 0x592044c8b701c6 0x1e2c3ba8535081a 0x22ec46186b9139a 0x30720b2c50d1162) (w 0xd2423e876d15be 0x22c445d8c3b1716 0x190c46285f709ba 0x138426f855d02ca))) (q (q (w 0x22dc2208089007a 0x22cc45c8c9101c6 0x2e6c23f41658a1a 0xfe429a878b0eda) (w 0xf4272885d02ca 0x22dc07184411172 0x31841d186aa82cb 0x841a780c116fa)) (q (w 0x2aa423f847d0c4e 0x27345bb877515f6 0x23040b288bf0a86 0x21ec45888bb0112) (w 0xf426f84e11922 0x22dc07184411172 0x157c62d88ac8113 0x2aa45d08c750c8e)))))) (q (q (q (q (q (w 0x27345bb87c10eea 0x16ac22588c30d72 0x1f6c64884410ce6 0x137c45888bb0e8a) (w 0x22fc01e88b909c2 0x2ddc5548c7482cb 0x22fc0b288c10a86 0x123c3a287db0c86)) (q (w 0x224294849114f2 0x137c07184730882 0x22c445d88b709c2 0x3244339803d1172) (w 0x2260e981bc807b 0x17c2071c0730d3d 0x110423f41658686 0xfc6220847c869f))) (q (q (w 0x112e07884410f19 0x110426a876f0905 0xf65e6803c8a1b 0x14014844d090d) (w 0x1e7e1af878d94ae 0x22d43ddc44117a5 0x29e65038c7a915f 0x2e2a59fc3871715)) (q (w 0x2da619e83871862 0x2b0e19e8ac3167d 0x279c2ef866d0d09 0x2e6e3368686967f) (w 0x17ac13a8c4b1771 0x2e6e5cd86110c2e 0x19b41a383d10d09 0x2e8623388bd0722)))) (q (q (q (w 0x22d43218773117d 0x18442e385e9095a 0x2cfc4608b9b1742 0x1a6446288bd0912) (w 0x1a54463869b1186 0x1a1c2f48c76895b 0x2cfe45e859d0d12 0x2f445dc86370ce1)) (q (w 0x184430b85eb04ea 0x1a141378c589753 0xcba5e6c6151777 0x17ac3058bd397a2) (w 0x2f365d4859f179a 0x230c34c88c5095a 0x12b634a88c70d36 0xf34342846d068d))) (q (q (w 0x22f41c78609167e 0x184c5a98bba967f 0x18342f58bd29777 0x22cc2568b3f1776) (w 0x1a6c4618699118a 0x22dc45c8695118e 0x30d46008776895b 0x22fc24484b3116a)) (q (w 0x230c34888c50b2a 0x22ba5e9c03d0d26 0x5bc26e885d0c8a 0x1a444628bd30a7e) (w 0x1dcc46048af807a 0x2c9425985e1116a 0x1a4c46188bd0912 0x1dce2e38691118a))))) (q (q (q (q (w 0x3102457c8af1165 0x1dce34888c50ee6 0x2e340b786390a21 0x2ee43b9853f0ce2) (w 0x185c137827517a2 0x22cc45b88af0c22 0x231434988c3095a 0x18e601e88c70d22)) (q (w 0xd541a68a3f1795 0x48c5d68a4b0dc2 0x22ec0b7885d09de 0x205c32188bf10f6) (w 0xfe45988431089e 0x1a4446188c50c72 0x22dc45e88c70d26 0x18e601e84ad1166))) (q (q (w 0x19b429c85e50d05 0x318c45f466d964a 0x48c2028a4b0c86 0x5bc0bb885d102e) (w 0x231425688b3116e 0x2d423b9c03d0d2e 0x1dcc46148af81de 0x30d42a187ee8ee7)) (q (w 0x19b445f88c106a2 0x22d4308857d0b2a 0x122459284b30bd2 0x16745d4466d917a) (w 0x22f4336853f140e 0x167625688b3116e 0xd7403380170145 0x2df416f874b0d5a)))) (q (q (q (w 0x13a41ff865f0dd6 0x13641ef829b0c52 0x27c45bd8bb90d16 0x157451f89990d8a) (w 0xe7c12781dd04de 0x2c7437086e30dca 0x17a45d688c10c2a 0x1e40918a79076a)) (q (w 0x217440b84ab1642 0x5bc0bb88b51076 0xe445038b9102ea 0x22c445d88bd0afa) (w 0xd7624488c510f6 0x17a45908b911169 0x231445e835d0c22 0x28fc5ad8c3c86bb))) (q (q (w 0x205c0918bad0dc2 0x1374503850510ba 0xd7429f816f02ee 0x22cc45b88bd0b3a) (w 0x1dcc31c803d095a 0x16763af87b286bb 0x22d460f88c1100a 0x22fc322868315ca)) (q (w 0xfe445986350c86 0x197e45e8b310a02 0xe7c4608b6f0d11 0x5bc42e81231762) (w 0x2cc4280865f118a 0x22f431c877306ba 0xf425688b3116e 0x12b635b830686bb))))))))) (q (q (q (q (q (q (q (q (w 0x18e61a383d10c21 0x119c45e8ac31742 0x231c34c88c51736 0x197e34d88c30d2a) (w 0x107c25f8b13068d 0x231445e865f0832 0x230c34a88c70d32 0x17ac5e8465f8d36)) (q (w 0x18d459f8bbb0ce2 0x2f3420c841f068e 0x231446188c70cbe 0x22f434c869b0d2a) (w 0x2fea32fc35d007a 0x231425988b50882 0x22e445b803d0d22 0x1eec42e466d8cbe))) (q (q (w 0x1a0e45b8c5302de 0x2c4426e8691118a 0xd7434988c30cda 0x197c45c803d118e) (w 0x1b8c5088be48cdb 0x22d441d8441177e 0x22e445b84b30986 0x2c82375c4890cbe)) (q (w 0x22f45c888b51876 0x1a5c461866d116e 0x22e401e86eb118a 0x108c5b48a070cbe) (w 0x1bac46286971186 0x22e41ae803d117a 0x1a0a375c66d0cbe 0x14fc32f88b909ba)))) (q (q (q (w 0x1a0e32f88b90dd6 0x22d41af879f07e9 0x281c28088b71722 0x22f437581770a7e) (w 0x231432f88b90cda 0x1a1a341c35d0d06 0x1a5c46286350a76 0x1a0c21188c30282)) (q (w 0xd7433688bd007a 0x1a1201ec65f1172 0x93c197435d844a 0x104c1ab89d28cbf) (w 0xf2e1e5806c86af 0xc4a336c12709ad 0x11044fc46838406 0x1dce10283168dd7))) (q (q (w 0x1e7e2c5858d17f1 0x1aaa3ddc62b11bd 0x1aa23f7c129025a 0xd1a402c12b025e) (w 0x140e29f85070a06 0x235c006800b1101 0x217628086888a0f 0x22601582410111)) (q (w 0x141a120c269048d 0x9ac1244507800e 0x22ce102831290f7 0x92245bc60f0495) (w 0x15c445b48b984c2 0x22ee04883f6916f 0x22f657a81c30499 0x93245fc04d16c9))))) (q (q (q (q (w 0x2ae412648c18066 0x3c452c48c78496 0x2ae6135824a94b3 0x1d6e1a8875b1869) (w 0x2b0e26d876f08f9 0x17142df83c90761 0x131c19f84ca95cb 0x132e46b8506898f)) (q (w 0xfcc1fa83c7164d 0x124c57388de8a0f 0x19142d34b138946 0x2c9e2b78389170e) (w 0x70a59fc2250d11 0x3541874b6f83ae 0xbd42654b7b8626 0x147c0af4b9185e2))) (q (q (w 0x2541f94b9b8246 0xd9c04683f49743 0x2ea657e82c2811b 0xa625d8c5c70b61) (w 0x9845364bbb855e 0x2aac3104bbf8322 0x1c2c11b4aab934e 0x2f365aa89509797)) (q (w 0x2a7a069c0d3030d 0x60c1264bd3842e 0xa2415f4be5830a 0x23ac0f7894a97f7) (w 0x1abe35782369803 0x304e2e28c710b79 0x8dc60ec7ad0b65 0x30a62098820983f)))) (q (q (q (w 0x2a7a61ec3490ad5 0x143a0d1c1ab0346 0x3106343868507a2 0x1892629c2591035) (w 0x2b242e04c598512 0xcc464483588b83 0x31861e6843498b7 0x2a7a631c70b0469)) (q (w 0xcba638c3370a9a 0x2a6432d4c7784de 0x31ee0d489489533 0x2e7c643c38907e9) (w 0xfe45ac4c89883e 0x9fc18d830296b3 0x32461b08a068637 0xdc2649c38906e1))) (q (q (w 0x19c54f4c95870e 0x150c311406580ca 0x16fc1e485c4992f 0x21403b881e9933) (w 0x32761a883e09937 0x29ca64fc4050c0d 0x31ec4694ca1810a 0x2394090886498f7)) (q (w 0x23d409088749947 0x329e27c8530994b 0x2d42654c5e30b7d 0x1a4c2ff4cab81fa) (w 0x32be20083de995b 0x1bfa583cb070dd9 0x1a658c1f50d52 0x2052659c26304be)))))) (q (q (q (q (q (w 0x221265ac26304be 0x32de477800b000e 0x32e600580071121 0x1c0c28183048d) (w 0x1645f14cbb8016 0x32da5f1c249048e 0xa641884cb7801a 0x32fe14c830c997b)) (q (w 0x2f8a660c2030309 0x3465d4cc396f6 0x330e66183129977 0x11b43204cc583f6) (w 0x33263448cc78d0a 0x184c30b83cf1529 0x110431589fe879f 0x1f963f2865c93ff))) (q (q (w 0x804665c2c9061d 0x7640ea8246999b 0x179c6638982999f 0x1ca639486409307) (w 0x331e12681ff118d 0x16fa668c5eb177d 0xaac1874cd38bce 0x18fe394863e99ab)) (q (w 0x1ca620184131239 0x335e27184e510f1 0x33660cc85e314d9 0x336e43b84a31069) (w 0x33764a084a3108d 0x218266fcb310c2d 0x184a670c8eb09ca 0x7540e14ce38bbe)))) (q (q (q (w 0x339e1cf83dc99cb 0x33a617982f7000d 0x32f2675c3c91641 0x13e44a14cbd952e) (w 0x20ca676ccd710d2 0x119c2874cef8c56 0x1dc63b8834e99e3 0x10e2679c54311b1)) (q (w 0x17c21d0c3a10732 0x814572443987a2 0x33d610285c495cb 0x144267bc5450af5) (w 0x29ea288c33d067e 0x10e43434a7b99da 0x33e615884398d0a 0x33ee1238205079d))) (q (q (w 0xbe014802f0495 0x142c1e68a070a1d 0xefc44d450b88da 0x17fc10d81cd054a) (w 0x1a4c300867b0cf2 0x10ce1a184329137 0x84267ec4010a65 0x644667824b00b6)) (q (w 0x180267fc1d903aa 0x30415c4d018afe 0x142c34442b9853a 0x1654309450b8d0a) (w 0x341603882489a07 0xcba683c8a3152d 0x2cc429f4d0985ee 0x34362ef86849a17))))) (q (q (q (q (w 0xd1a687c39f09b1 0x17243fe442f885e 0xe442d447fd8d26 0x16c2337c66f03c2) (w 0x27cc11c4d1183de 0x276e24b89da9a27 0x280a2cdc59b068d 0x25e268ac03b0072)) (q (w 0x293e52789510d32 0x26fe2a189bf0d1d 0x345e47b8497107d 0x346641e864d1089) (w 0x346e46f84971079 0x16a268ec4410cd9 0x125c42445a9871e 0x124c4a74d1f8922))) (q (q (w 0x2112690cd1f10aa 0x24c4691c9250946 0xe7c4b94d259a42 0x210c249890e9a4f) (w 0x252c24988509a53 0x34b612f832e9a57 0x14fa02dc05b048d 0x9fc5c04d2f87f2)) (q (w 0x81c4ef427f85aa 0x16e02d824a840f 0x277e21184311935 0x34c60ee81d70495) (w 0x2612644c33d1911 0xf3a699c33d0766 0xcf45c54d358b3e 0x14bc201882c9a6f)))) (q (q (q (w 0x30d43b6878b17e2 0xe44244864312ce 0x12041a88a5e8a5f 0x9bc2654c3588fe) (w 0x10044664d3984ea 0x7942e14d3b91ba 0x2144664d3d846e 0x3506078883c9a7f)) (q (w 0x1aaa5d0cb831741 0x2baa6a1cb7d00fa 0x15545764aeb8aaa 0x15262aa854895db) (w 0x1e426a2c47314b5 0x35c2314791844a 0xf2e02b83ca88c7 0x2e422f9c5590be5))) (q (q (w 0x347c6914b9185d6 0x2e7628f8b9c9a3f 0x205258cc6931631 0x1a445444815801a) (w 0x19fe349867e9513 0x33421a7c51b069d 0x14745ad4cd18332 0x301e28f8c0696b7)) (q (w 0x2ed25d6c5251759 0x147c4ea4bb58a3a 0x2da61c68b6893ab 0x29a691c9d70079) (w 0x60463840a78a46 0x33f634d8cfc98e3 0x2f3a4c1c1971305 0x19146154bcf8a36))))))) (q (q (q (q (q (q (w 0x1d4619987509857 0x141a403c51d100d 0x5f4658450788ce 0x33660c88cd89963) (w 0x270a69ac1911a69 0x1a445a249c38d2e 0x1ec628e87b0968b 0x30625a1c5251685)) (q (w 0x148c5f44c198d2e 0x2fe62a88bf897d3 0xd5a561c51b1585 0x153c3cf43578d36) (w 0x112e28f844a8f3f 0x227a0d1c17b0345 0x148c52c489f8a9e 0x2ece2918bb294b3))) (q (q (w 0x4223fbc5250fed 0x2ce2083c107000a 0x146c1f841098d36 0x2ce628b8cae87e3) (w 0x3092657c51719f9 0x12fc2834c258d2e 0x2efe0cc8bbe8a0f 0x2eba606c51d1819)) (q (w 0x14843ad4baf867a 0x143628d850c8eb7 0x17c2616c6971859 0x1b040434cfd8446) (w 0xac41974d478d4a 0x352e2bb8ac89a93 0x32da6a6ca7f065d 0x150c2b34cb791de)))) (q (q (q (w 0x172e2e58a029a9f 0x15ce019857316dd 0x20ca6a8c2e5065d 0x8426a9c9210806) (w 0x3556123805b0446 0x32ea6abcd511975 0x2a526acc2e905ca 0xd442b44d5b867a)) (q (w 0x1c40cf824a9abb 0x1d6e1cf875a9abf 0x15541a285591755 0xba41728bb89ac3) (w 0x155c2ac86129ac7 0x24841a8896c9acb 0x356e6ad85a69acf 0x1a826b4cd3306e1))) (q (q (w 0x17c5f14d6b80c6 0x1af439082e09adb 0x25b42bf89789adf 0x35ce27288229ae3) (w 0x16fc2de80630415 0x1ac437886188417 0x209420289128c33 0x2ace0498ab29aeb)) (q (w 0x17d26bbc3211511 0x2f926bcc5bf1932 0x98c659800b001a 0x343a94be584be) (w 0x35ee4b080070016 0x76412f82e505da 0xc1d786a09afb 0xd5e2e48356875f))))) (q (q (q (q (w 0x35fe49a834f1249 0x16d26c0c62b1265 0xcfc1b74d83873e 0x3616002813c86df) (w 0x30fa6c3c0d10279 0x10a0adc15b073e 0x5440bc40438726 0x109c21181788727)) (q (w 0x1be1e9806e987f 0x36264a78bcf1269 0x65c53a88a30621 0x363616f8a029b17) (w 0x1406881c1059d 0x364613a8b009b1f 0x31aa6c9c4410c41 0x2f3a31fc5eb0c7e))) (q (q (w 0x18ac4b24bcf89de 0x18ac500496592c2 0x1c005800d0ea6 0x35f46ac496592ca) (w 0x2c00681889403 0x20520c4c555000e 0x18ac4bb4c6b8522 0x29d411e832e9ab3)) (q (w 0x365610b8c4e9afb 0xbdc6cbc263065d 0xc4c030813c9b33 0x3c41a74d9b96f6) (w 0x367e68d88ce9b3b 0x17662d2838f0bb1 0x330a6d0c57f0cb5 0x3740324da3840a)))) (q (q (q (w 0x53e0a7814d01b6 0x369608f811d0d55 0x170a6d3c2910619 0x9cc6354da9872e) (w 0x1e3c58c4dab84da 0x33e60cb8cf89b5b 0x1e263c484630d0d 0xd3a263c539098d)) (q (w 0x33546264daf892e 0x33240b286409b63 0x10e415881658872 0x5941128cc89b67) (w 0x35e411285be9b6b 0x356e6ad83ce9b6f 0x36ba6dccd8f0279 0x1fd45444dbb8eda))) (q (q (w 0x9d459147f58d22 0x2b3c1f380969647 0x147c4234dbd8b8a 0x2c00688389b7f) (w 0x37064268007109a 0x3400580070ed1 0x1c0c2476992b2 0x1c43e4dc3801a)) (q (w 0x371648b800d0016 0x371e13a81b5048d 0x372648c81a91199 0x21a26e5c45518b5) (w 0x57c4ea8dcd8242 0x7bc60e89d89b9f 0x2c1407e8d40983b 0x2bec35a81610b62)))))) (q (q (q (q (q (w 0x275c11b87030e12 0x246c297892c9a83 0x275c322894b127a 0x239c225883e8a5f) (w 0x7940f7831311d2 0xf464d852f1a82 0xe1c67881511a6e 0x275c26e8467068e)) (q (w 0x122425b8b250d0e 0x182c33886450c8e 0x171c2ef85e90f22 0x28e432886850ab2) (w 0x14be1978279049e 0x1f3e31187cf0469 0x1ce414485430352 0x7bc32386430996))) (q (q (w 0x2b5c3b4830f110a 0x2c0038bb9030a 0x18dc0c48815001a 0x28e429786290ab6) (w 0xcbc137824f157e 0x22163e886e28a5f 0x1d6c4734bb98c46 0x1d6e47988f111d2)) (q (w 0x3732678c5431275 0x6a45d44d378262 0xc3c5e88cb71a22 0x61407982410a86) (w 0x370444681830e72 0x3400387690996 0x177c2f5800b102a 0xbcc16885590b8e)))) (q (q (q (w 0x14bc17b82f905da 0x199c34286430c8a 0x2bf415f41838a5e 0xa242a181a91a22) (w 0xeec22a8be68483 0x188c1bc81cf0b26 0x159c2b585b50c4e 0x150c0f78241046a)) (q (w 0x1c6c57989bd1412 0xa2415f87171552 0x3bc422452f8352 0x6a43594afd81fa) (w 0x23240f788da8d67 0x2f4634c8c449753 0x2c00680071129 0x2f9e34c89b6912b))) (q (q (w 0xc01582110491 0x373629283e09a83 0x4c46e8c12310c1 0x35066a081c29ba7) (w 0x375641f80f111cd 0x2bf441e80f1119d 0x6a4077884e9baf 0x8dc4e789d49bb3)) (q (w 0x3e005800e9bb7 0x1ce244ac9471129 0x2554005800d000e 0x377e5fb803c9bbb) (w 0x3bc03b81a914d5 0x378641f881b11e2 0x27ce11b89f307bd 0x376a6f1c6b513a9))))) (q (q (q (q (w 0x318c3764ddb80ee 0x237c0d4896a98c7 0x379e21386169bcb 0x1a3a4cfc99f18d1) (w 0x3f41614de98d26 0x8d40258bd29bd7 0x4846344bd38472 0x334e1008cd29bdb)) (q (w 0xb126f7c1e50469 0x17d26f8c0bf050e 0x40c0c243d387a6 0x1df460341018202) (w 0x17d603e86a88207 0x31626f9c7751afd 0x26544f34c598882 0xe7c4b34df58c7a))) (q (q (w 0x37de1f083df06a2 0x2db26fcc4690991 0x233a5b6c8cf1bae 0x6d41254dfb8512) (w 0x37f603b815e836b 0x7bc6ed4dff8262 0x380e6c0865a9c03 0x19ea702c4f10e89)) (q (w 0x18ac4e14e078c56 0x13d42788b7c9c13 0x2dc624f8b709c17 0x381a702c4f51c09) (w 0x7c0d84e078b92 0x101c10c897c803f 0x1ab24bec6070c02 0x3fa706c2d905aa)))) (q (q (q (w 0xe7c49140ff80e2 0x384609884489c1f 0x176a709c1311245 0x13945e845db8786) (w 0x385e57985b09c2b 0x27b270cc4e30a65 0x2140af4b6396c6 0x3876096869e9c37)) (q (w 0x387e6818223079d 0x37a62e48e171bd1 0x1bb2710c4310c29 0x98444644ad895a) (w 0x15f43ff4e2384ca 0x389627189228fff 0x389e52d8e13143d 0x2b8c4104e298512))) (q (q (w 0x38ae0ba8dd695c7 0x1cac49286b51322 0x4c471383050d2a 0x28e44974e2d9246) (w 0x2db45e382d10d26 0xc8443381671bae 0x248c52d81311c5a 0x38b647388cf0512)) (q (w 0x386634984131c31 0x249420984f91889 0x1a7a717c69313ae 0xaac51c4e3181f2) (w 0x38d62cc8ce29c67 0x2eb471bc77d16b5 0x38ee0158b6e9c73 0x14fa17fc2ff1701)))))))) (q (q (q (q (q (q (q (w 0x13943364e3d8282 0x18ce22a86329c7f 0x2232720ce29119d 0xa244734e438bd6) (w 0x384c5b64e45919e 0x39264c889229c8f 0x392e4eb8d251361 0x1812726c13516e9)) (q (w 0xa2450f4e4f8826 0x274c38a8abc9ca3 0x21146eb8d2505b6 0x24bc49888cf02ce) (w 0x275c133882104d2 0x38544914715924a 0x275c498871510ce 0x99c41089250826))) (q (q (w 0x392238ac269125e 0xfca70ac1671bae 0x2db2630c98518c2 0x5d44224e5382ea) (w 0x296c7294e5585b6 0x5bc43381211ca7 0x233c49887151caa 0xb44723471591ce)) (q (w 0x7846718cfe9c8f 0x59c723832e9caf 0x2db2723c9d711ce 0x396619782d105e2) (w 0x28b2721ce571c85 0x3e427b815f01c6 0x127c24c86b501ea 0x2f9c4e68bc717a2)))) (q (q (q (w 0xbec0b888210826 0x233c445892711fa 0x24c4492869913ae 0x34944cf40e38242) (w 0x24bc07182f5108a 0x1a1c34486291c86 0x39644988699119e 0x249472388670242)) (q (w 0x239c716893313ae 0x267e38a832f05a2 0x36825f3ca5b16d9 0x39545b64e438d2e) (w 0x4840ba88cf1262 0x239c4cf816f10ce 0x1084724499f94b6 0x375c69285310f26))) (q (q (w 0x249434c89d709ba 0x2f8430a4e479262 0x24ba5f0c4dd0bd6 0x219c4468be101c6) (w 0x391c0b382f105ea 0x38b449988e7065e 0x1a644eb899f0e2a 0x394a071c931124a)) (q (w 0x38c2848b371caa 0x24cc46788e7133e 0x2db2071c9311c5a 0x312c4464715966e) (w 0x30124cfc26304be 0xcbc16882f91bae 0x275c473899f119e 0x60c49789250d36))))) (q (q (q (q (w 0x2f86716893301c6 0xcbc0ba82d117cd 0x2f840b788670242 0x38b449980e3133e) (w 0x2e74491499f91ce 0x1c463084dd072e 0x4845d6815f121e 0x10843bd8e1510ce)) (q (w 0x104c29987930f16 0x296c26e82671042 0x24940c1892f0d36 0x4c420989aa8ef7) (w 0x13740b589231042 0x375c38a869b14b6 0x1dec19782d105f2 0x60c49788e7124a))) (q (q (w 0x24cc4cf8a5b01c6 0x2d3c48747159c5a 0x10f422385d9035a 0x19c43218aaf144a) (w 0x222c493863705e6 0x13041b981830ca2 0xe5c4918929140e 0x34b41688b6c8bb3)) (q (w 0x27d433685d9111a 0x1efc37086e3147e 0x5d44228dd71bda 0x219c4918b371b32) (w 0x239c52d87150a12 0x38c7168933119e 0x164a071c99f09ba 0x17662b3856b06f2)))) (q (q (q (w 0x1c7c1438df1143d 0x15f46f342878dda 0x29dc1e883468e2b 0x9e438a477b8c2a) (w 0x267e13c88208e2b 0xafa4d5c2791bcd 0xb12512c2d90342 0x38725b6c23b02ae)) (q (w 0x6843588be18252 0xc6c5b6831f034e 0x1c7c3858b750606 0x38a218dc6ed0d6e) (w 0x5ac4104be78d2a 0xc04433815f00ee 0x1ad418d8be70642 0x249434a8289139a))) (q (q (w 0x222c49388fd13ae 0x24cc07188b5119e 0x3d47184be791ce 0x69c0d08a9c980b) (w 0x2082630c1e703da 0x385603b8df182ee 0xc14190816f10cd 0x384c0af86e113f6)) (q (w 0x233c70a82891266 0x239c5f38a5b116a 0x7bc5834be781c6 0x4ce0998922960f) (w 0x24ba59bcb3711cd 0x18cc3134ce399c6 0x1f740ce86338c46 0x1ac435686f11c3b)))))) (q (q (q (q (q (w 0x1aa40f68e4c9c53 0x189c31680c30892 0x1d0c5bb8aa90c46 0x4d609a89229c5b) (w 0xb0a099c1330d51 0x15fc6714e319782 0x8e42b4824f0afa 0x38c2671c0190042)) (q (w 0x8d411d824f02ae 0x2a7a723c1ef060e 0x7b40f382d519c6 0xc0c51282bf058a) (w 0x6a4445892711fa 0x1e74723892d0512 0xa1c4fd870b0e3e 0x6a45bb86ed1006))) (q (q (w 0x55c32f8238850f 0xa245fd82c505a2 0x674317862299c7 0x4cc723c797031a) (w 0x7b40f38ce3034e 0x28ec5838303144a 0x2aa4385871f0512 0xa1c5bb86ed13f6)) (q (w 0x239c445892711fa 0x2f9c07188b5119e 0x2494498869913ae 0xa2434d8e268267) (w 0x60c49788cf11ce 0x4ce4928be70266 0x8d2143c0810be9 0x8ea181c21b03ce)))) (q (q (q (w 0x1bb43858b7502ae 0x17d40f68c048beb 0xb1451282d50d62 0x1c2c38f830317f6) (w 0x23f449886990dda 0x2c1e144888b124e 0x10343db86f306b1 0x15a4303897d0802)) (q (w 0x3ac1714ce38d36 0x160c3658bd30e46 0x6a411c801919c6 0x17d40f7865f054a) (w 0xc0c5fd82c505a2 0x1c2c38f879d0f82 0x1a6c37688030d72 0x2c1c3288183125e))) (q (q (w 0x249c47e81a90512 0x22d446788e71116 0x275c5f3867301c6 0x4ca075c133124a) (w 0x22d44eb8925160e 0x1c8e47388cf01c6 0x2c1e39981250655 0x2f4e35886cb0d3e)) (q (w 0x86c723812d0d51 0x23f40ab80bf046e 0x2ddc554888b124e 0xa245ba86ed0e16) (w 0x59c4334ce38d32 0x18b42244e27863a 0x188c3138127024a 0x1e64399819d0656))))) (q (q (q (q (w 0x391c70686cb0e86 0x9fc16d88451c4e 0x249c2d58ce305fe 0x2ddc55486731116) (w 0x49634c828916ea 0x26c431284991c21 0x86c3b586b10552 0x2fc4ec86ab0d3e)) (q (w 0x249c47e8abd02ae 0x1c2c5bb8aa91116 0xa2434c86ed0e3e 0x21147138bd284ff) (w 0x4d413f82db05aa 0x23f45ba8125125a 0x1a64339888b124e 0x18bc35641258512))) (q (q (w 0x674312879904ff 0x2aa47238e2d0186 0x391c354816316ee 0x7b40f383010466) (w 0x684144812503de 0x1ad45548723034e 0x24c434c89cd16ee 0x239c445892711fa)) (q (w 0x2f9c07188b5119e 0x3ac099892513ae 0x1c8e3cc8e1c824b 0x7444be8c050f6d) (w 0x7b439186ad039a 0xb1415285f503de 0x249c47e8303057e 0x1c2c5bb8aa91116)))) (q (q (q (w 0x1ae43e086ed0e3e 0x5c46eb43038d36 0x55c11b82591042 0x222c47e87ee8beb) (w 0x18041be85908e47 0x164610d821f0c0a 0x16443658b0718e1 0x1ea43ee8633026a)) (q (w 0x17d417f82a50e46 0x233c445892716ea 0x60c49786510ce6 0x1f04376870b1552) (w 0x4d65bb8dfb0d72 0x1aac15280c31579 0x188c312819d0f32 0x7b40f38e290552))) (q (q (w 0x69c0d0813503de 0x2aa438f8dfb0606 0x249c47e8b770dda 0x19cc46788e71116) (w 0x3ac328813313ae 0x24bc34d80e3116a 0x24945f381250306 0x4962ef861481d7)) (q (w 0x14fa099c4670ef5 0x6a472341358912 0x79c51282bf0d52 0x3e407a81ef03da) (w 0x2e045ba8aa90e3e 0xb0217fcb770dda 0x150456c43039c56 0x24b42ef8ad70d0a))))))) (q (q (q (q (q (q (w 0x2aa418481e503de 0x1c5c181459193f6 0xbfc34b892f0b22 0x249c47e8e1314b6) (w 0xbfe49888cf1116 0x22d2181c4230c2d 0x395449842ff85fe 0x233c4738e4505fe)) (q (w 0xbfe0758be701c6 0x5d46eb8a5b1701 0x38a22c8c8cf0512 0x7bc0f382c50352) (w 0x1b8c3578aa913ea 0x1dc12c81590dc2 0x375c16b8df10512 0x39041528175108a))) (q (q (w 0x19cc44589270b22 0x233c0c1892f0ca2 0x375c0ae41599c26 0x28ec39586b502ea) (w 0x5643468e13119e 0x1ad470a81628b23 0x276471445f58e3a 0x96418e8aa91412)) (q (w 0x219c37086e500ee 0x5dc0b7815d1042 0xb5c0d4888b124e 0x17d455e82c5054a) (w 0x16440ba88451bae 0x19cc70981590d1a 0xa240c1892f0ca2 0x13344914159919e)))) (q (q (q (w 0x239c0ac82fe899b 0x3ac5f380e3116a 0x3ae4e7823681c7 0x185430b85ed1891) (w 0x564215842e82b3 0xd341fe83dc82b3 0xbfe3ab8b7d0752 0x395a1a6c0771041)) (q (w 0xac434243a984ca 0x10be2a186268857 0x164602d8211048d 0x93c63245f58366) (w 0x1c8e27289228d5f 0x17723a1c64701c5 0xe5c1f7477b8f7a 0x2ddc57d85b48f7b))) (q (q (w 0x1ea42ec497d8a86 0x275604289d495b3 0xd1a583c03b0155 0xe7c57c4bd38b42) (w 0x3fe07f85b295f3 0x2ad25f3c62b10f1 0x138c4a04c498882 0x1f1c4a04c6592f2)) (q (w 0x7ec1e74ce392f2 0x1a9436c81369bf7 0x5844e7823a826f 0x273e1fc80b68db3) (w 0x26d64da8a7b0a61 0x120a708c0930495 0xf2709c331066a 0x1c40cf82310496))))) (q (q (q (q (w 0x1dc4114e15849e 0x3ae07580a69c3b 0x1e521f7c34907dd 0x3aa713c0fd16d6) (w 0x122408c4e2b80ee 0x390606a8bba9c5b 0x28fc722c441180d 0x932724ca170dc2)) (q (w 0x1dc5394e4d8126 0x207c200882e9ca7 0x11e41f04e558e52 0x27344db8a730ebe) (w 0x395e5f28cba87c3 0x14c4209849112e9 0x1bd43704e598a66 0x201272dcb9b0882))) (q (q (w 0x12444a04e5d8102 0x3986349894c9cbf 0x14d427184031221 0x9dc30b4e638a62) (w 0x4da13bc4270b3e 0x7409b459f911e 0x11fc24080c70092 0x10843b68b4102c2)) (q (w 0x399607887930f16 0x582733c7c71221 0x39ae0788e69810a 0x17026e1c00b1b85) (w 0x135a2e0c5e50756 0x4f2736c78308ee 0x20ba737c00d0016 0x6a45114e7180ee)))) (q (q (q (w 0xedc0408d429447 0x13645cd844708a2 0x28fc1bd842109ae 0x2ddc62286ed168e) (w 0x219c6a1c12309ca 0x39d603b88309ce7 0x39de4ba85df12e1 0x257c4528d4310ed)) (q (w 0x39b45e34e799216 0x11fa736cb47139a 0x2d1c5e38775099e 0x83c5bd4e7b939a) (w 0x26da73ec2990012 0xaec11c4e7f8802 0x3a0e5ae82989d03 0x208a742cc7d16f9))) (q (q (w 0x57a743c83309c6 0x16409e4e898842 0x21d4091893e9d17 0x20546e183169d1b) (w 0x3a3e49b84fe862f 0x2df2748ce371735 0x2e6a27bc4f709e6 0x4c45e34e938842)) (q (w 0x3a5e0908bc69d2b 0x344e0d48d131939 0x39b609884e51cd9 0x3a662a9854f0cb1) (w 0x234274dc6e91bfd 0x1cf274ec92301fa 0x1ad45cd4e9f8256 0x19f41e08bee9d43)))))) (q (q (q (q (q (w 0xddc1ad4bef8cf2 0x28fc1db84d89d47 0x3a962708b77188a 0x249c4458e731245) (w 0xc6c24e7391fa 0x1c006800e9b0b 0x3a9e1578814801f 0x50e00180050285)) (q (w 0x2322754c7c711c1 0x2b044b84eab8262 0x2886510823a9583 0x3ab60be817b0475) (w 0x135a54dca9b0589 0x3572757c4d91792 0x11045a64d5d8352 0x246c2e4891c969b))) (q (q (w 0x1c006874c9d63 0x343a4474d8016 0x280a005c00b000e 0x1d2649b888f11fe) (w 0x22844ad89091405 0x25cc271893c9d67 0x3ade5b0832a9d6b 0xb8a06bc0d70621)) (q (w 0x9f41624a2b9456 0x10ec39e4eb9861e 0x2e5e0f78b969d77 0xe8e09783a309b5) (w 0x328a75ec2211b85 0x326c72a815f07c2 0x1bb4210816702e2 0x3afe0d48d4e87c3)))) (q (q (q (w 0x28c40b282751029 0x3b0e090815e9d83 0x25c2749ce930f09 0x3b164b9896f0306) (w 0x3b1e1cf81231685 0x37fe4798dff1059 0x23a448880851b9d 0x23d46d088f69d93)) (q (w 0x65c21c4ecb91e2 0x3b265cd8ec89d9b 0x3b3e34d869512ed 0x3b4647289d91235) (w 0x3b4e47a81ef12dd 0x3b560c9819704f5 0x23d276bc08511c9 0x96440f4c5398a6))) (q (q (w 0x4845d64ed9923a 0x3b763748dce9db7 0x3b266e78ec910c1 0x208276fc5590415) (w 0x38bc4104ee180f6 0x24bc43389331dc7 0x37fe6ff893c9dcb 0x248c41080770dcd)) (q (w 0x104c4db46e790ce 0x124c0788e7a9dcf 0x32e60068cb89cf7 0x23c44388e6d1275) (w 0x32362ef8c8c9cdb 0x3ba6197827902f1 0x2a775c0770895 0x2cdc70d400b92ba))))) (q (q (q (q (w 0x128c48f4e1b921e 0x4c447b4eed9086 0x24e465c4eef9282 0x20c4251880e9973) (w 0x14c42998eed0806 0x3bc66e1830e9ddb 0x25e2007c829001d 0x26d2779c8570946)) (q (w 0x13e443b49b58a4e 0x3bde03b81609deb 0x14d429884e31aa5 0x25dc27c88749aa7) (w 0x3bb42718ef29df3 0x215c24989329df7 0x3bd677a89789dfb 0x3bda6a9cefb1aa5))) (q (q (w 0x1dc4074ef781e2 0x208277dc15f1682 0x30fc30a4dfd9bfa 0x24840428b9a9dff) (w 0x2ef443c4f0190f2 0x208a781c8571266 0x2482782c91100f6 0x2d146bd4f079d62)) (q (w 0x360433e4f099156 0x343a785c9331262 0x2fca786c15f0efa 0x2fce4018a731422) (w 0x32844904f0f81e2 0xfe45f94f1181e2 0x65c31f4bf3936e 0x3c4e2ef820a8c7f)))) (q (q (q (w 0x3c56325863f1592 0x24441a78a131321 0x3c42498ca111ca 0xebe56783ae9e2f) (w 0x3c5c078849317e5 0x124c7338f109e2f 0x124c5f980f11942 0x5447744e6781e2)) (q (w 0x370c1728d8b0d76 0x18fc635830f0622 0x4f2774ca310306 0x8246c7827b02d6) (w 0xc3c18882e51aa2 0x191c4c18c6b1972 0x33f2788c64b1462 0xc443448c6b0bde))) (q (q (w 0x2d1c08d84dd0626 0x3ba473d8f11178e 0x8ac78b8e671462 0x3c4249810d0a4e) (w 0x24fc73289d28bdf 0x39ec411888f11fe 0x9cc13a8179028a 0xba478b82fd065e)) (q (w 0x43429384930bde 0x250c66e8e628bdf 0x354e7768d531d0e 0x398e47c81311285) (w 0x1dc41181311035 0x248a732c16102ba 0x2d144bb4e678f8e 0x26c42098cee9ddb)))))))))) (q (q (q (q (q (w 0x21c2788ceed136e 0x25ca5f3cbe7134e 0x24c278bc8f903de 0x128c78cc64d0c8e) (w 0x362e1488d8a9e37 0x3c760058e7f1b89 0x269a78fceed12e9 0x20c44dd882f19de)) (q (w 0x25944e189549377 0xa440058d7b18d6 0x193473389329e43 0x399e2f78f1b0bde) (w 0x2a426edcddb1061 0x36447744a918d72 0x2bec60d85b09dd3 0x2ddc0f7854309ba))) (q (q (w 0x3c4c473892d168e 0x2bb431f892b1dd2 0x149c115864d0c96 0x399c0c185ef021a) (w 0x2442733c5ef1e36 0x5740428ed70262 0xd7421c4f2382c2 0x3c962bf8a9086bb)) (q (w 0x39ca670cce111d1 0x26dc209882102d6 0x17bc78d864d125e 0x16641e745ef9cce) (w 0x2e2a733c19104ea 0xd9450286150792 0x3c9e112827a9e37 0x3b22794cb371bf9)))) (q (q (q (w 0x48c4744ec99936 0x3a6c4234f2b90c2 0x3a6e2f7883f101e 0x702569c57f15a5) (w 0x1dc7614f2d8066 0x124447b883110ee 0x59c4da86e91e52 0x1ba63238e9b0c9a)) (q (w 0x34945a384f91069 0x5c4293885702d6 0x17bc32386e90c9a 0x20bc2e48d008dd3) (w 0x325a761c833105a 0x259a797c96f1ab2 0x381e4b4896d1c0e 0x2b4a74dc16b1d35))) (q (q (w 0x192c35c884f0f82 0x3a6a798c64710aa 0x350c4234e9b82ce 0x210441b884b1e67) (w 0x3cd62f78e9b106a 0x3cde5af899110d1 0x39e63238e791281 0xf8470d4f399d36)) (q (w 0x1cf21f0c9cd0d6a 0x15fc22e898112fe 0x39b44d3840d00fa 0x3ec07b89cb1b9e) (w 0x26dc74c8bf3077e 0x1ae43f08491168e 0x200c3ce89cd0d6a 0x386e0b88f2888bb))))) (q (q (q (q (w 0x124422e8ce1168d 0x273435a83e11c36 0x8ac78a864d0a4e 0x194479a8e9b0dd2) (w 0x2ada1f0c64b1e72 0x20b4415839703de 0x373c038807707e6 0x1dc2078e8488bb)) (q (w 0x238c430881b09e6 0xfe4764845d1106 0x26dc74c8171077e 0x193470d8491168e) (w 0x2ddc3f086b515f6 0x192c1f086b9139a 0xf8679a8e9b1e72 0x103e2f7864710a9))) (q (q (w 0x256c43a8d43127d 0x39e222ec9091142 0x3702207c40f02ce 0x79463b82751b4e) (w 0x57c11b88530236 0x1f0435a870b15a6 0x1dc35c89cd0dda 0xcbc0b5824f101e)) (q (w 0x13ce2f7884f07c2 0x13e45a38d211a31 0x149c15a84f3106a 0x17bc32588570ca2) (w 0x193472544f3881e 0x103c32885270c56 0x17bc27982d110ae 0x26d42488e7289e7)))) (q (q (w 0x26d64f082368dd3 0x193420781670dd1 0x21bc3a6440f89e6 0x26ec2098ef889e7) (w 0x1ae43f08b47136e 0x1ba42488ee48dd3 0xc4a374c6510a4e 0x3c9c110868902a2)) (q (w 0x5e41978ee904f6 0x9d479888528e9b 0x149c115880f0e9a 0xf84207832f0bde) (w 0xe9b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1080962878159519856),(6,1026919682631073939),(7,810742502202146832),(15,10847144907794660253719),(23,96768768532615),(30,11677712430),(33,1049431082355728518),(42,126033247002113479417102347),(45,96768768655499),(50,16616688715103144019930474951534026758),(55,1067447680156934282),(68,100067437764751),(70,968388282986668167),(83,157236001693710),(101,127242468005662085500534803),(105,98416425255046),(107,116011027546259),(113,117660227911766),(117,3209981193196400885774),(127,109415461452963107158966287),(128,968367938397724810),(129,1292601818639646749),(131,117659959230615),(132,13577312604388663763017),(146,1139543212648169648),(153,8892357585753643548848),(154,123709823778905),(155,1825580289944514897476308764278790),(159,12483526811),(160,1026944424327389391),(161,12483518599),(167,3166841946425577600608726120151796729356886022),(172,75264524628591469214933137),(173,264947581521500075431800520718),(178,9335169525961721282732),(193,16980582641),(194,94018043199622),(195,98416089710726),(196,124806650757288),(198,14905419600110310195234),(199,99515601338502),(206,194620672491619),(209,2089335797133173826439968242941962),(215,10846928735012546469894),(216,10847144907794660253702),(218,792729753027199111),(222,819750800968704134),(223,1035927981531660455),(224,1035923583082487942),(225,1035927981128999046),(250,10994520702001000833034),(251,10994736874783114616842),(252,10994736881380184383498),(259,1062978716488294539),(261,8707921672960638042284),(262,1053944579064430763),(263,1053937981860438154),(264,1053944578930204810),(288,32644945196729962531840047),(299,13577348635934796931113),(315,1121528812259319953),(319,123617129694637805762052130),(323,14942159963120948363279),(327,11289668611578937106450),(331,102266796671155),(332,100067639189650),(348,1378133375638200343),(383,37272016120683018441663388145417178735482002489354),(385,1085495068646301872),(395,8412557569709464420506),(397,174245343079428345645767602044337928880162),(413,14794739153262386675778),(422,963849490866233359),(423,1540281106246066198),(427,309519165923789314619617968145),(428,12027664488512367419398),(429,12027736546106405347334),(430,1139544862251368625),(439,1035945026109628550),(457,1008927822968979600),(464,2028466291749516073564784185065478),(465,12765628835850292445195),(466,12175256455500821782538),(467,12175328513094859710474),(468,9335137971074227364009),(471,8671005666816961405067),(478,1612398074985767010),(485,111611974123661),(487,9298244509318241452204),(489,1135039063398908045),(496,6863013024527016509487),(503,936862535503691847),(504,1540281106246066246),(519,9297983242256677322799),(523,64685131804301781553561614),(525,1026937277300465809),(526,1914056233065988110),(528,3547423),(533,139104060121269),(535,1666390692912054322),(537,8265100726655300206736),(540,1139544862251368620),(548,12470404365078758055954),(549,409875950441013262),(558,72541305137551079327383599),(561,14832787611),(568,15200693644017212915800),(598,4722789854223926640666),(599,1026940026482163865),(603,1121521666105114777),(604,316949224343213723158590046230),(607,125359158403281),(610,72846451646456524242059469),(611,1117014218187128984),(613,819754099772031030),(614,963821453320020043),(633,810742502202245148),(635,123314123386407213708361757),(638,2028478672963555933725056765018140),(639,2515266406971510306941989988876316),(641,8412728726288929980573),(643,1026942225639661710),(645,1139540463399346376),(646,3394610784962370650134),(648,138553297805468),(663,19940691831599649017217128282678812719),(667,36574286124867379909812249),(674,1917155),(675,15705358563),(676,1859799),(677,136355079839911),(697,128106460790951),(700,15235342503),(711,13282160193960348811304),(712,8633913992795529773222),(713,13282196226605859799080),(717,9187528014429429596364),(718,2974031),(719,222849156487340519047714390022),(721,1117024664621465768),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621293736),(736,9335110973667195592874),(741,153825742750172195952898288667683769876514),(745,1026942225639629000),(748,891425031574052344718489354278),(749,2515288693821595332952751874785324),(750,13429788193594314162220),(759,6752084845062621880345),(760,1080994218401956012),(761,1135037413930541228),(762,70729023460506727251017897),(780,61479147827040502342054075154961858594),(793,112443752373287389384572978),(796,72846340947973834312122568),(798,138555110105300),(799,139104865886381),(800,136355885252788),(811,911162559004888571988586995760),(815,1507377),(822,104575551798932480008347677),(823,131957033476281),(831,14020088508102268911676),(833,102816082509963),(839,28455207006),(846,14905550244087023403104),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,126033542186047456325828627),(852,14942159955973048975366),(853,15089733908562725388294),(854,15089887040847405711394),(855,132506721067057),(856,14315123789751604543522),(857,31435871654542306642878486),(858,3514655),(859,3547451),(860,27717009502),(861,139104396075228),(862,14499591230488700059682),(865,1058459725644046478),(866,3481873),(867,3514641),(868,14647165183078376472610),(869,14794739135668052885538),(873,3449113),(874,3514649),(875,3547417),(876,3468199578132176617486),(878,3416349),(879,3383583),(883,64683287382122379621351471),(884,41875550215046827756028718574170021982),(885,38689205310399632647053338),(886,28992077918),(887,14757976291497346990176),(888,3187043),(889,3187015),(890,229255959691314),(893,3186987),(896,3383599),(899,166582320021518),(901,3547439),(903,3186995),(906,132505043869801),(908,16624574910307145563291670),(911,3547447),(913,963823652813062173),(914,3350841),(915,11622025295916583059516),(916,1080977166776803345),(918,13872496542762679066649),(923,3350845),(924,1035908187906162790),(925,3219787),(926,2028448957264014187361744988487686),(927,14647165200672710262850),(928,3318087),(929,136903560478806),(930,14942313105852063088706),(931,1010196855158188369478356107330),(932,27203930336646697224339496),(934,455617248421726097576920072239),(936,262473514573395310948597170186),(937,1116972981198831736),(940,2842959),(941,579425459516229991292528443406),(942,1085495067505434827),(943,3514703),(946,3187027),(948,1053941280395296874),(950,3383639),(951,2842967),(952,316941969976585272188461572118),(953,1058448728716075162),(954,3514711),(957,2515296122368525333366585419956258),(958,2842911),(961,3514715),(963,111838108835818465202454612),(964,1139547059328016539),(966,4381532852686396742554808529059983),(967,3023201),(968,130307833077937),(970,157236001693722),(973,3383655),(974,3449191),(975,2535600816102142132265419658395682),(981,3383659),(982,2973999),(984,32342381650910976496230442),(989,1116992771535577142),(990,936862535235256395),(991,414381198463688726),(994,3481969),(995,68725987041368),(998,3383667),(999,35062464555869065940647974),(1000,3449203),(1002,35062464754051641753878602),(1007,576509136654090295),(1010,316949224343182218854402818104),(1011,68725987041360),(1015,15089733922307694616582),(1016,114363102478407),(1018,563016480183779388),(1019,38688983926947801589170246),(1022,4612194984016132948048),(1023,132502963200105),(1024,4722929496601989464156),(1025,28186771550),(1026,14942272563556993163270),(1027,4722830403664949731407),(1028,5111781311226121239412233716981960),(1029,5111781311226121239412233716990152),(1030,11585118278274758623261),(1034,1026919683100868776),(1052,684627416971264024),(1069,1085489020191482032),(1070,139104060448981),(1085,1085463728873414798),(1086,927821796849270862),(1088,819735405792378934),(1090,3039519),(1092,1053965465020031072),(1094,963869287847886934),(1096,80273610948698),(1098,1008905284121591904),(1101,34714767393885933500583382057903757640672481845282),(1103,2454431560583041301546289728946210),(1105,1053937981860438171),(1107,94018714427538),(1109,1135006073687965820),(1111,3468240117676453863438),(1113,129205167055002),(1115,8892380109248801398926),(1116,1085463729074946190),(1117,932356186829086859),(1118,8486322025257252274310),(1119,262466865186225991416331493382),(1120,896312544523829383),(1123,8633913992245169733770),(1202,9298276004824792498293),(1213,8264925050529462878257),(1214,4722848424660931526698),(1215,196819561537603),(1216,196819561537571),(1217,139104865837229),(1218,113813011112078),(1219,1360113478899417105),(1220,1135039057694302232),(1221,9150621011627119288416),(1222,9150621011629736509529),(1223,9150666047626010296409),(1224,157236270161942),(1225,783720353071489158),(1226,1085492868750647503),(1227,12550815771),(1228,3449209),(1229,3088753),(1230,1008908577555570715),(1231,1085485169819435024),(1232,3088671),(1233,316949224343182218854134317112),(1234,1585337444088873040),(1235,13872496542763753201752),(1236,126456320278555),(1237,132506722099345),(1238,3088695),(1239,842270998330048658),(1240,4722911482202540408888),(1241,4722875449007474868272),(1242,3468204084480851525646),(1243,576514084926324816),(1244,36574286196931022469922886),(1245,62478827583201969768302106225903542288),(1246,3481959),(1247,4722848424660931493926),(1248,1035907085977903119),(1249,4464634545523806421080),(1250,15200693644017212915768),(1251,1058448728514674830),(1252,11142297321521979711530),(1253,1080949679992873053),(1254,28723642462),(1255,6493907013966452818001),(1256,114363101405199),(1257,12987016787982040104977),(1258,1288079526509109295),(1259,1835103),(1260,11142315338119512449038),(1261,316949224343168704206558650393),(1262,596757225119620152176533700742),(1263,1085491219280551951),(1265,1288082823433101326),(1266,139104596893867),(1267,1139543212648366288),(1268,1139543212648317130),(1269,1139513522478481561),(1270,963850593868234838),(1271,3514721),(1272,3481935),(1273,232756908816962640674497576974),(1274,3449143),(1275,15532703475857474396182),(1276,38689205310399632647012378),(1277,3416379),(1278,2580767),(1279,316950433453455761772187705373),(1280,8412548564159678480504),(1281,2028448957264014187371642338213922),(1282,1040449725382910154),(1283,1139536065151606984),(1284,3481903),(1285,1544765462205054998),(1286,1292563883072208918),(1287,16980418780),(1288,3449175),(1289,2810143),(1290,3468384250458057949206),(1291,1288079527045947421),(1292,2547999),(1293,1292565532339650582),(1294,963870386218524806),(1295,4722789854223926706202),(1296,4722789847075960176654),(1297,38689426680315922522431502),(1298,11437526291494759424041),(1299,9150593984536427307062),(1300,3416445),(1301,297135834677144667480610062360),(1302,14315123807345938333762),(1303,842274846687830140),(1304,2072805),(1305,102816686686381),(1306,1058448728581857446),(1307,1062978718233223343),(1308,16174743727),(1309,1414163272303042586),(1310,68010231755555856700014646),(1311,3416411),(1312,968388282987126926),(1313,9298172437973059895374),(1314,9335137992517120303182),(1315,1135004421198839854),(1316,2744607),(1317,360331405596770321),(1318,9187528005075795230806),(1319,138555109933185),(1320,136355549806721),(1321,1117015865105063990),(1322,6937391252185562137352696987500616),(1323,7674777888649368436870),(1324,396364600662237198),(1325,1753183),(1326,1040432130981970062),(1327,126450683011155),(1328,8892344067255361183910),(1329,16643981407),(1330,13208413754460270542886),(1331,123155772080155),(1332,1117019166458519654),(1333,3468204084480583057422),(1334,74962293209726508034556072),(1335,100617059377294),(1336,1035930179346415643),(1337,70375052591118),(1338,102816619602090),(1339,132505715417264),(1340,9335110972568891982024),(1341,138553498763357),(1342,37783396483988588098945098),(1343,1116994424628682904),(1344,972895730300797011),(1345,1053956125546889354),(1346,76171219020309195453202601),(1347,968388282986643591),(1348,1711436585998450748),(1349,1035927975893524519),(1350,12550750259),(1351,12549775403),(1352,4722911475605470642232),(1353,113812742193233),(1354,1135037413930401964),(1355,102816753819802),(1356,14056995511447220715576),(1357,16624574905800796888285198),(1358,16616688732438838669006218255830958086),(1359,2028404384168011861222355525255174),(1360,2170465435547780508135207559380998),(1361,13872528070708245995576),(1362,13208332681418425950255),(1363,8892375592454631850127),(1364,3416435),(1365,36574286196931022469922898),(1366,1135024761694109782),(1367,8053899350),(1368,1053943479552794762),(1369,936862533691826311),(1370,1666400589724663858),(1372,1085463728604979342),(1373,132506990485703),(1374,1396148323836420118),(1375,16174743721),(1376,9150639005139001606187),(1377,27506309415048039130251290),(1378,1058448728581857422),(1379,11142297321521912561678),(1380,1884387),(1381,114852675792886373586575389),(1382,129207784136843),(1383,129207784038539),(1384,13023977843318680387640),(1386,113643749955255696299327544),(1387,1139543212648317098),(1388,1010267275345448851108805279782),(1389,84668435587123),(1390,1103505068840812700),(1391,16980344949),(1392,111225898279992692725645329),(1393,61148828598326733016084066016172884016),(1394,8670987641421523443850),(1395,16710811702),(1396,1666385743700254775),(1397,2040035),(1398,1859767),(1399,594278926635913260167079264398),(1400,136355885293748),(1401,3481963),(1402,96218677321870),(1403,136355885252787),(1404,109411771653779054783848495),(1405,3416427),(1406,117657945169943),(1407,132506722107577),(1408,12282364073),(1409,626472622171585122908373622984),(1410,65977879126102),(1411,82209907541635740163252238),(1412,1085497268072218825),(1413,1044962122311188519),(1414,132506722107441),(1415,1135020363916157006),(1416,1085491220020134095),(1417,819708464468508697),(1418,13577871088677286715472),(1419,113643491664804369251631160),(1420,13577366650333239574576),(1421,8634116676221453066444),(1422,74962293209726508034818248),(1423,128656552321179),(1424,1026944424662982860),(1425,1085497267669557417),(1426,1121521666642092236),(1427,8597119600884155211944),(1428,113643749955257344492765209),(1429,1914089222441615402),(1430,1085491219147604166),(1431,15200693639618629337136),(1432,1085492869623087313),(1433,139104060383445),(1434,8855486591412219510928),(1435,963872585308356635),(1436,12322934001327489499150),(1437,819734300642893839),(1438,819750799357165583),(1439,139102986313901),(1440,157236001456153),(1441,508950193568432145),(1442,563016480183746616),(1443,576514084926357592),(1444,4722789871818260496410),(1445,1288079527045980215),(1446,563003285842878538),(1447,2028466290842674116885172300431366),(1448,3468240117676453838862),(1449,132506990739625),(1450,13356005721448725102666),(1451,1121528813870252208),(1452,132502963167313),(1453,12765628834750780792861),(1454,134702725243050),(1455,1288081174434127894),(1456,12765709902292852490266),(1457,64685206127247668836089942),(1458,262466865186225991416331452422),(1459,1139539913509298381),(1460,1139543211440201929),(1461,1292563883072307222),(1462,767614100285683728870908674075),(1463,1049465169229701254),(1464,106390195037559124554014793),(1465,1035925232752582790),(1466,4722789853673566847002),(1467,27918336094),(1468,4722929486155689426973),(1469,12550750355),(1470,15052993570294320398402),(1471,15200693646216236204092),(1472,4722789852024635015190),(1473,114363102478471),(1474,8634044614779057307849),(1475,8486466158589753508040),(1476,1121520017039089872),(1477,1053956675907190982),(1478,130307229155533),(1479,13208413754460270772294),(1480,101716369547318),(1481,129207784259659),(1482,936862535235461255),(1483,11585037213481465954351),(1484,581901340111485295569820836040),(1485,157236269916174),(1486,1558296054712582203),(1487,9298244509318241714380),(1488,7674777890848391692426),(1489,7302553858654636807934968194465862),(1490,132506990485680),(1491,1396163716999209010),(1492,8633913996085943459883),(1493,1062978719843991756),(1494,157235464585233),(1495,9335137998013806002377),(1496,1630433364417462314),(1497,123623216985055448723996682),(1498,12765709907790410670109),(1499,1053937981860438159),(1500,157787704016946),(1501,134702389682322),(1502,1288079527045734425),(1503,9150670557827942441133),(1504,1441849),(1505,38690238422652149052342320),(1506,576512435188613145),(1507,70375052623894),(1508,247615513981987629636415406086),(1509,1950085030084952078),(1510,896344759033901351275193958474),(1511,37783396384898396213952537),(1512,544988887534764112),(1513,8892380107599735521449),(1514,38690238436166247341867100),(1515,7708172398800220013483082117505053),(1516,114852675792873177769017395),(1517,1544786350979596302),(1518,9298240006267967611082),(1519,466993),(1520,14351864159359312551942),(1521,792729753094414482),(1522,1026919682966675598),(1523,931007080355446590338448949276),(1524,544983389170769934),(1525,229255959822418),(1526,9335137998015013961932),(1527,4237315833064222388369022851401518292576829506),(1528,132506722107537),(1529,62566633968440776243994646),(1530,576512434651742225),(1531,11677720622),(1532,2535581007851665260734022372622370),(1533,1396148323836420134),(1534,576512435188604942),(1535,2068998919981883390543564107759622),(1536,8634085135073625366571),(1537,1085496718383251629),(1538,14351864157160289263626),(1539,1558314196654506013),(1540,12549775387),(1541,3039579),(1542,4722848418613416312911),(1543,139102986576077),(1544,1062978719844114637),(1545,8670987639222433071242),(1546,16980475997),(1547,7627077366491404415415201427030088),(1548,113652604392412726822567977),(1549,16980344941),(1550,32644945066125572801159182),(1551,32644945066119525420056590),(1552,1139543212648169617),(1553,12064467880474358923270),(1554,14020088512500718198876),(1555,222108463186019),(1556,7895855044022946676817),(1557,8892393618398818992328),(1558,4103505916690493054526937070523963172245274690),(1559,1630361895557636173),(1560,1139543212648243401),(1561,13208413748962376736809),(1562,103371643502711450154688534),(1563,8633918497494803005611),(1564,76171182131347189529133243),(1565,139104395952333),(1566,1612398074918617126),(1567,1085482423054205080),(1568,1139544861177446556),(1569,2150183021712667094620374800023562),(1570,576514084926357584),(1571,1085496717980852429),(1572,13651153631025050607666),(1573,139104932823221),(1574,102816552485034),(1575,2028384577127457100133599765872650),(1576,576524530555273298),(1577,8855274904080005603375),(1578,1612416766616059942),(1579,85220741857302),(1580,13651113082135461191735),(1581,247614002861602096447494873094),(1582,76473450479742294387597524),(1583,16979435613),(1584,2028404386284037923464322595741730),(1585,4722789847626051567654),(1586,1135043453593067613),(1587,16980541549),(1588,1288081174165667865),(1589,8412557571359201657000),(1590,114363101438023),(1591,8486479672687237652682),(1592,29922832695026112912244742),(1593,12765570287955625001019),(1594,112443752373287389384835154),(1595,16174743725),(1596,102814673199251),(1597,8486511180284925698087),(1598,1012721393799923246164617699342),(1599,936862535503929483),(1600,1058470171206344843),(1601,9298244509318241714379),(1602,930969599633468175430514532391),(1603,1049453076279795854),(1604,9298244509316563935374),(1605,1008927826257715356),(1606,1139543212648358057),(1607,14757656497436332810258),(1608,76473081513331774044364999),(1609,1049465171377447046),(1610,1035947225669755014),(1611,1666395640982986802),(1612,129207784546474),(1613,113259361722383),(1614,100949106390486919353589774),(1615,111225898279992691517685777),(1616,576512434651914262),(1617,927843788289327131),(1618,1080966175620202523),(1619,106390195055573523063570461),(1620,1085496717980573866),(1621,3468379729814993911822),(1622,13577366650333306880080),(1623,1585329197751697487),(1624,163425616307353245215308726278),(1625,1026919682966675591),(1626,8412526043962652614802),(1627,837768498281513018),(1628,98967590600794),(1629,8412526042313250930856),(1630,842274847358926994),(1631,6899902037667010003090),(1632,842269349062525062),(1633,102816149790890),(1634,102816149790893),(1635,6862977020473640075402),(1636,139104865845428),(1637,102816753836202),(1638,1058448729185902765),(1639,101716571013289),(1640,9335169526511208620205),(1641,1139539913509134509),(1642,102816753819818),(1643,1134992874514653275),(1644,9150670557278186635437),(1645,9150287705671201398812),(1646,1116976276981891161),(1647,8892375604000980631728),(1648,1008908581582118970),(1649,1135043453593067608),(1650,1035929631335964806),(1651,100949253964441708053258310),(1652,1121521663957368967),(1653,8744783635362990448843),(1654,138548934877277),(1655,1134986279055695888),(1656,126451018653786),(1657,1035927977034801206),(1658,1058470170803527855),(1659,1053969871657287846),(1660,1139542662825058485),(1661,623994626140594960057253593254),(1662,1080994218401956011),(1663,1053944579802652841),(1664,111225898316026438285582384),(1665,1121528814205984944),(1666,96768768688143),(1667,70729060363004822636822699),(1668,16711549097),(1669,8892357587952868196564),(1670,139104597450987),(1671,104576031423286146071388186),(1672,13355929156955920621615),(1673,2089320948200596116642836349575182),(1674,16617053857904990317674203731435069449),(1675,9150422813659485626426),(1676,83568655515672),(1677,9150404799260976144438),(1678,104575551798932480343891997),(1679,1008923974476701785),(1680,1117015863091470423),(1681,15033810990),(1682,1117015867252736089),(1683,9298212923638247186507),(1684,7896134288640320413774),(1685,8634085116382599127127),(1686,12349464749),(1687,123709823844433),(1688,128104850071694),(1689,1053956125748215946),(1690,9298280541963685331113),(1691,10469466139),(1692,1085467577835462710),(1693,8855364996965891448886),(1694,91282607302564259926761486),(1695,927841582420713487),(1696,4746653355894328173782950527434919),(1697,2596396046595190413724696000610333),(1698,778327),(1699,1582191371073917348503010435743750),(1700,16443154608),(1701,1859751),(1702,1116992774958588056),(1703,1612347497450889254),(1704,12282405040),(1705,7140032177226189380179675566579806),(1706,8744810635517526139046),(1707,8412539553112133042344),(1708,1135039055613829232),(1709,5111781311226231937892171847663784),(1710,108202698242195238399959087),(1711,96768767614991),(1712,15772459214),(1713,833266548055834670),(1714,16175112368),(1715,9298194954321929101383),(1716,579425459516324627911827079302),(1717,69521130766643865874161798),(1718,792729752087707787),(1719,247605237042488134778759692312),(1720,9298276032309361516649),(1721,648571678896660496),(1722,8265069165717538734161),(1723,14020088512499308519453),(1724,9298240006267967209642),(1725,1116991675178483832),(1726,6899911046516270555303),(1727,12618581870388051640342),(1728,1135024761962668118),(1729,13355924648408021327914),(1730,10470252679),(1731,85772310077578),(1732,74961665389848178312036377),(1733,1053945129424298158),(1734,164713282643592123120496281013406914592793),(1735,569508035411287266775788642451),(1736,16174735529),(1737,1666395640378908759),(1738,2028392006581302911773276692037642),(1739,12349464745),(1740,16711540905),(1741,111612980969628),(1742,1540281106246066201),(1743,9150548930945954291766),(1744,113643749955257346237980728),(1745,129205167063215),(1746,15089733908563463725062),(1748,129758144053323),(1749,8412557571359201697937),(1750,13023964328121953026096),(1751,12618117932005862875158),(1752,102816753828010),(1753,9335169525961721323692),(1754,9335169525961721282737),(1755,9298240006267967250602),(1756,4665409826089265289427260626133130),(1757,15237555590472619204630),(1758,71032730772026571004960902),(1759,10201325592),(1760,810742502202212376),(1761,1026919682631098536),(1762,927840490828922958),(1763,1085463728873611399),(1764,8486430115490425069607),(1765,2373289537630070148210128476233734),(1766,1504246261309030414),(1767,1288115261643644942),(1768,837755298705260571),(1769,102265051111451),(1770,963872585039691799),(1771,117659959230487),(1772,8486186851289478258711),(1773,614061785242683180695452770346),(1774,1035926881885814886),(1775,1425454),(1776,4665414768478992589989521761108015),(1777,235851351547918),(1778,9150620988537844391975),(1779,1085495067438088337),(1780,4612194984015730294826),(1781,1396163716999208998),(1782,10551960980966120595481),(1783,1360181098931675174),(1784,123709420126224),(1785,15828315339213513621526),(1786,614092315084389129386003693775),(1787,6774904233074746505169469876854798),(1788,9150688561780017922200),(1789,623994626214584604382704558251),(1790,86446091957479562839187482),(1791,86446830016421184704069679),(1792,3948013091778749390865),(1793,931007079765024679189572927544),(1794,122408351372412926619615298),(1795,7707939643711617881761042360221756),(1796,4612231016111619686488),(1797,123315045737123898500644930),(1798,123617129618052973334986786),(1799,963829149901381707),(1800,932341891634348167),(1801,1540282755446235158),(1802,51680335159311),(1803,1914089222441812010),(1804,106390084321065885277839377),(1806,79170877382671),(1807,623997044324487282614945054891),(1808,1085497267669303441),(1809,8892294512816187367510),(1810,963839046244343894),(1811,391843957598208026),(1812,503638508511075218679651362702857299361826),(1813,3209981193196400885777),(1814,6789090952341407989849),(1815,67707741667894863071518737),(1816,1396212645199396886),(1817,132503299317935),(1818,9335137998015349260457),(1819,10588913034053053702173),(1820,32342160285471891727269905),(1821,1049465169229701263),(1822,8412728728488490205391),(1823,104575662488404121520398365),(1824,134702389682331),(1825,13872496542763753201720),(1826,1558314196654546973),(1827,67133518578305132504567109716080394274),(1828,562999987039297565),(1829,614085967227338116651662868536),(1830,932341341542989959),(1831,111225898279994891748900881),(1832,4722789854223926747162),(1833,576512432504225809),(1834,1080977169931051089),(1835,8412526041763293757582),(1836,7140022271285145518107249622048785),(1837,4280054500498818179086),(1838,122407096840666035289022479),(1839,1116946039942357079),(1840,1080987064529297504),(1841,138550948364315),(1842,10552375358863700254742),(1843,1135039612953878697),(1844,1288081175776452630),(1845,10551960996360894144537),(1847,8412526040113757782171),(1848,1080943082922696719),(1850,1116971880478531599),(1851,9335169524304802873450),(1853,4722803383716654276633),(1854,70729060349493474334458028),(1855,4722875442960160981071),(1856,91276002557453276517949454),(1857,9039746869315570581650),(1859,1134986277444886544),(1860,238050575859726),(1861,85772310036623),(1862,131951865233435),(1863,307037240588872625725987373084),(1864,3948017612972643033102),(1865,190771374563342),(1866,576512435457318934),(1867,576512433309589526),(1868,1693423836756484184),(1870,117659958722583),(1871,16617195854582279560451134473835200518),(1872,235851351302158),(1873,12027736552154121953286),(1874,4722803383716654194714),(1875,1103507265045233832),(1876,9297978721614217019446),(1877,837769592356388891),(1878,166029410197518),(1879,57491139291418512707297923604708278278),(1880,8855491110951476633678),(1881,594245071879327059109264850984),(1882,1135035756072149085),(1883,57495520299320238845096499909224529946),(1884,11437823592292419944470),(1885,16617114722467984875198678134427828230),(1886,1026919682966642856),(1887,13208350699117684908079),(1888,76473708729627136102899884),(1889,61149599567608196705190767746540240912),(1890,1053910490579599466),(1891,4169446095851568209937),(1893,7626800101776549144912080545464376),(1894,1139544862251368629),(1895,138554572284001),(1896,747786513489713412628992614414),(1897,8855491099955487432747),(1898,1080963428250927248),(1899,927843781712404495),(1900,8855364976073895190575),(1901,1288072928096919569),(1902,702631916922691598),(1903,8671001163215454716076),(1904,7895855029178331422735),(1905,67707741753469854873731101),(1907,4722875442960160981009),(1908,76473450430177956454580376),(1909,3357703786014257127441),(1910,76171181617874152463204408),(1911,136351925075995),(1912,8412557569709867106472),(1913,9298275989428407902297),(1914,9298275991627162722397),(1915,10551960996358746480657),(1917,86443804561214422921895962),(1918,9298122867041077305433),(1919,8892393606851329228952),(1920,86447494189286429073039407),(1921,86447494225315227971321947),(1922,927820694115704847),(1923,9298240005716868702286),(1924,623996739842250343594622386232),(1925,940910601334073631816454684732),(1926,32342234076958386618056718),(1927,62871780148519668095311897),(1928,5111761474865130346965066373070904),(1929,76473450479738993033724076),(1930,76473708761182570534068398),(1931,9298212957725321977899),(1932,12281905238),(1933,72846414748457629229113520),(1934,4868288390580594797715380348108888),(1935,76171477301707687473119288),(1936,343045836792523117381648180537679141388376),(1937,10552465453945991847958),(1938,38690090848697360352739384),(1939,8855504605810728960144),(1940,708166386865478336036114972719),(1941,102265050841115),(1942,1035937327380496551),(1943,916151800253308189284718403634),(1945,25257928315959996775473458404409974808),(1947,1288115261643644950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2485004,get4 s2485004 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2485004 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c1888d8f114d 0x28c463b8c6b114f 0x3c9c3238cc893c3 0x8ac32589e11daa) (w 0x103c3a68167065e 0x393c4ba4ab787c2 0x366c2e24ad39062 0x1c2c11b81e51b1f)) (q (w 0x20c456980770f96 0x24ba569c32f049e 0x1f0429a86050922 0x8dc384870113de) (w 0x20826d3ce551936 0x8dc29a80770922 0x1f2c3e4870b13de 0xfe45d045358c0a))) (q (q (w 0x8246d3845d0a6a 0x2b4c6c781e50b76 0x191c6648db50b8e 0x9d43258ac90c9a) (w 0x1d340b38ab70326 0x103c197824f0456 0x192c6dc445d87c2 0xc3c1888d8b0412)) (q (w 0x9b41398dab1b82 0xcbc22e816b02e2 0xf8451885ef0456 0x104c4d9445d881e) (w 0x332442985c704b2 0xbb4293822b1dd2 0xbac20783e105ca 0x20d21f0c5ef08ba)))) (q (q (q (w 0xf84407816b1e66 0xbac42588371082 0x27821f0c5ef08ba 0x103e197864b04ea) (w 0x11764298493125d 0x14d6408841310e9 0x24b22f7c67f127d 0x3b9c4bb467f9a56)) (q (w 0x124c433474d9066 0xf1c58f47c9906a 0x10e0f180429367 0xf4a037c22700dd) (w 0x148464e4227844e 0x278628e8ce687a7 0x2d7a55bc5131c7d 0x147c1d145198a32))) (q (q (w 0x2b4e0c1863e8747 0x2dc2262c3450989 0x1a545654b1f8a2e 0x2dc634b8d009597) (w 0x29b25d0c5131c31 0x5f46274a6d9aca 0x32760be8d94989f 0x176a655c5231955)) (q (w 0x5fc63045db8aa2 0x14862908e6a98c3 0x3a3a2cfc8ff0b3d 0x15443bd48ff91fe) (w 0x27766b289dc8ef7 0x37d24d1c6991345 0x146c6fb4ce78ab6 0x2a760bf8a9c8a37))))) (q (q (q (q (w 0x32820acc19902b1 0x145472c4ca18a4a 0x1dc628987708a2b 0x31f25fac52517e9) (w 0x144c6a145238a46 0x2c7e34c8b1e8a27 0x35f263ec51d1a1d 0x1a4c5e14d0185ca)) (q (w 0x4ce6b281329787 0x3aba0acc27102b1 0x145c17f451d8a3a 0xc3c2ac881485ff) (w 0x10ca28bca750b7e 0x33347784433867e 0x25a253acd650592 0x26ea666c9751e5e))) (q (q (w 0x356459449bb8826 0x2ca64298975125e 0x370a687cb71127d 0x104c6b94d2b8446) (w 0x2d1c4db89cb0a6a 0x350e40a8ef09397 0x83a6b9ced51aa1 0x17244a54d7d8442)) (q (w 0x369e2e6818c9b2b 0x20403e844517fd 0x162c0b0847f0902 0x270c32c80f10a42) (w 0x253c4808d211092 0x108435c87e11126 0x14864018a110dda 0x2dc424684950e8d)))) (q (q (q (w 0x1dc4a485231386 0x20944bd886b0c96 0x1084290817102ce 0x8ac35c86ed0f82) (w 0x18ac4a288931202 0x227a290c3e1129e 0x173c2e8843b0506 0x150c6888c510c46)) (q (w 0x1f443478af30c56 0x9d444a443b9006 0x23ac63b8d8b079e 0x2404115894b0876) (w 0x15f44d882d11126 0x1ae43f0862b0cb2 0x8ea21dc3e112a2 0x62c31181f90ac2))) (q (q (w 0x1bf438882e10572 0x1a8c35280010e42 0x21240b3886b023e 0x57c07b80fb01e2) (w 0x2824449890114e6 0x1f4437684210d1e 0x209215cc1d11006 0x21403b89131356)) (q (w 0x1bf60b3886a8b9f 0x1c8607881211092 0x173c539815f0572 0x19642be843b0b56) (w 0x1f8431582b51362 0x254437684210d72 0xc8c14742b987c2 0x18943fa87110877)))))) (q (q (q (q (q (w 0x47c09084fb0002 0x2df407b80fb08ee 0x1dc2918a7302be 0x5c40b3882510d6) (w 0xae4692848d092a 0x1bb440184210fa2 0x14844a6864b1292 0x251449289510c56)) (q (w 0xad4480894f1126 0x2ff442b42b987c2 0x1486677862b00ee 0x148e4298ef7105d) (w 0x20d42e7c07717f9 0x173c42747479022 0x173c4984bfd9056 0x2922e7c83110aa))) (q (q (w 0x29ca052c0a30d5e 0x1c4c000828701f6 0x5fc14e828f0e22 0x1f446288623066a) (w 0x9440fc46af9006 0x203c11d82390dfe 0x3ec07881570d52 0x150c2af85610902)) (q (w 0x2ff43578181066e 0x47408f81210c96 0x26c432c87471df6 0x1f8450484211422) (w 0x1a3c37688030a42 0x250a290c2b50d72 0x2f3c427455f8896 0x29c449d896d10e2)))) (q (q (q (w 0x1e0c60388468d5f 0x1dc53989cd08ee 0x20d442b8497101e 0x2a7a23bc521092e) (w 0x28c6fe8251023e 0x44436386b500ca 0xb7416f80ed01d2 0x222c5a28a73139a)) (q (w 0x208403b88fd124e 0x189421d8f0a8147 0x2df4389844909f6 0x4846d286a90ed6) (w 0x12946fe8b9b023e 0x1ad43f987d1093a 0x200c05180ed01d2 0x1dc53989cd0d72))) (q (q (w 0x23f46c088671042 0x2114499888b124e 0x5d42e782b508ee 0x28e15c816f02ee) (w 0x4464188497101d 0x29d215cc49710ad 0x103c17482e5065a 0x21240b38a66881f)) (q (w 0x1ad4539815f01e2 0x3c46bf443b939a 0x20940b88d251092 0x27343ba843b00ee) (w 0x2c0221dc3e1124a 0xc4469582231d82 0x11de6648a310626 0x273435a8efb1bf9))))) (q (q (q (q (w 0x8ac6c584770236 0x28c21d817502ee 0x3754729881a88ef 0x3ca477d87470242) (w 0x11dc27dc9cd0d6a 0x10ec0b7817702ea 0x29cc390815e88ef 0x39d2290c9cd0d6a)) (q (w 0xcbc127823716e2 0xc4c0f28d2b05d2 0x1f042918efb0236 0x1ae45fe86b50e16) (w 0x35cc51889cd0dda 0x35cc66485c70456 0x192c20786e70456 0x5bc05184770456))) (q (q (w 0x13ec21d817502ee 0x10ec0b7817702ea 0x3c45af40a38c8e 0x10ee26e8d2e881f) (w 0x7bc76982591059 0x13ee6dd88e888ef 0x24fa291cd1711cd 0x2d146b845cf97ae)) (q (w 0x3c0c4a146e79522 0x1c4e03b8b9a8e23 0x1c86419894310f2 0x3c246e084971119) (w 0x1d1e16882e51af6 0xf4a53ac5c916e1 0x384c47e4a9f880a 0x347c4c58a909603)))) (q (q (q (w 0x24b424b8850979f 0x2ff6131803c97af 0x266e5b8899b134d 0x2ff25edc12317b5) (w 0x6cc51a4bfd8146 0xba45fe832e9a23 0x14542098dac97fb 0x25e44ba89711062)) (q (w 0x309268bc94f1262 0x25444a6894b0fe6 0x29ec68b86e90d72 0x266a68bc267049e) (w 0x25244cdc5c90c56 0x34be4a8894d1296 0x1e2c74389d3127d 0x1ae45a3874d0f8e))) (q (q (w 0x34be692824f1a5e 0x25d44b883571061 0x3494697894f12f2 0x93c1338d1702ce) (w 0x345e3738eec86af 0x1dc2697cd2505a2 0x24c442a894101e2 0x349453d8d2f129e)) (q (w 0x150c555477185d6 0x252449a862b0882 0x2544492894d1296 0x338c4a74aab9e22) (w 0x1dc40b58aab19c7 0xcbc16882eb1a4a 0x192c0518d2306ae 0x145e102851686af))))))) (q (q (q (q (q (q (w 0x1f8427189bb127d 0x1ae45a3874d136e 0x38244a4474d9a4a 0x34943a68951129a) (w 0x23ac4ff886a8e9b 0x1ba44a88925126a 0x3bd2374c74d02ce 0x26dc6228d2102ce)) (q (w 0x24c44ba88310826 0x99c28b86e9129e 0x1ba6564832f04be 0x2ff437482eb1a5d) (w 0x338c0518d2306ae 0x2ff437482eb1a4a 0x192c1ab80a31a46 0x4f406882ce86af))) (q (q (w 0xc4411e82030dd3 0x4647474d861e 0x24bc24b88528ee3 0x27fe790874c9377) (w 0x31ac6668a7512a9 0x93c3a6871104fa 0x97c19689ff17ae 0x2ddc55486b90f82)) (q (w 0x213a4aac9cd0d6a 0x1c424ffc92b092e 0x18ac42b47118c56 0x196c6c0849714eb) (w 0x2ca437389ff0afe 0x255419782d11557 0x5bc5fe86b90fc2 0x28c1ab8175007a)))) (q (q (q (w 0x34b4635874c92ab 0x34123a6c961065e 0xcb43a38a7303f6 0x24c442a80f10e9a) (w 0x2ff4051803d12aa 0x1d1e1ab817502de 0x23d447884971335 0x23cc41f88e711f2)) (q (w 0x25560908b408e9b 0x270c2e48d8110ae 0xc84703499b96e2 0x18ac4b94c8f92da) (w 0x2f9c64789c31336 0x172415c89329337 0x266c5eb89ff16e2 0x214c6528b408573))) (q (q (w 0x1ad415c899b925e 0x27343e087e10fe6 0x2aaa15cc74d0d72 0xcbc16886b90fc2) (w 0x3a5a15cc2b9049e 0x23dc3a6c87701e2 0xae4555c93110aa 0xd5c0ba816f0e8e)) (q (w 0x145c12f8da28573 0xd3c4744747807a 0x18ac4d387e10eda 0x23d44788dd5092e) (w 0x23dc41f88e711f2 0x273435a87108edb 0x1abc4954be79386 0x28a42e746af97ce))))) (q (q (q (q (w 0x2d0437089fb147e 0x24bc4298ca510ea 0x215a2e7c6af12ee 0x3c2a357c8351aee) (w 0x125c49988670642 0xfe429f84dd0d5e 0x1ae43e087f30c0e 0x27fc4dd84890afe)) (q (w 0x2d022e7c76d0b9e 0x214c6528b291342 0x1c4432d46af925e 0x1ae44e687e10d6a) (w 0x1abc37389ff0afe 0x173c127832f05a2 0x24c43a688548b9f 0xae43a3876d0b9e))) (q (q (w 0x5bc5fe80a31592 0xae6325835702ea 0x370478e80f117e5 0x11e45c74357912a) (w 0x125c41a8b5f0a86 0x214c20788748b9f 0x214c6528bc48d5f 0x356c53646e7925e)) (q (w 0x88c3258bbe8e23 0x354465d82cb048e 0x9a46b28d911472 0xae615c80a3007a) (w 0x24846b3807914b1 0x1d1e499883310ae 0x21c2051c0a30079 0x24ac478884f081e)))) (q (q (q (w 0x24bc35788f48e9b 0x23dc20788768d5f 0x1d12207c93110aa 0x3b8c433476d8822) (w 0x159c0118c5a9343 0x25a412c882a9653 0x56e091815a977f 0x3a1a15cc64d0571)) (q (w 0x102c3b64bc58826 0xfca5f3c18d0edb 0x2eb44174bfd847e 0xc840908304991f) (w 0x2184389881a99c7 0x343c4a0471391d2 0x28e32680a29a0b 0x340416780e718ad))) (q (q (w 0x31ac6da8311065a 0x28c4051826304be 0x34ac6654c578572 0xcbc6a882e91992) (w 0x315e15c8a3118ae 0x260c28b82631a21 0xae40518ac918ae 0x9a46688d568a2f)) (q (w 0x28c28b8c579b22 0x353a28bc2b91462 0x25344a4894b1316 0x343e503868899a3) (w 0x319e1278c6716e1 0x1f822fac2630be9 0x10e4314865909f6 0x13ee47a857f1a5a)))))) (q (q (q (q (q (w 0x203a1abc3571119 0xfe472a88211e1e 0x27344f789b713a6 0x2f9e2e68be69a23) (w 0x2dc416f86070c5a 0x2f3c412898b1386 0x2404449894b1092 0x34444a4894f128a)) (q (w 0x3486692868f0f8a 0x26dc0788bf31ca9 0x2fce497894d10a6 0xa6c197824f1a42) (w 0x34b42fa8d2506ae 0xcba690c5170146 0x28c6908d2384ce 0x103439284f69a43))) (q (q (w 0x25fc2b381c705c2 0x3c944db85310c5e 0x150c74c89a70afe 0x2c6bd8ddd112a) (w 0x27344f784f30ed2 0xb86401879d1332 0x2f9a208c4111405 0x2dc4303862d038e)) (q (w 0x1f144c589c31e4a 0x25144a789490d1e 0x20944a688931202 0x93c4e5894b19a2) (w 0xad4170829b065e 0x34b42fa88030f3a 0x2252170c5170146 0x17d64468d7b0922)))) (q (q (q (w 0x280e2488ae31255 0x3dc27b80730d55 0x146428a815f01f6 0x21dc418848f0242) (w 0x2294485895f11ee 0x280c49745159262 0x1592501c5150922 0x262c2a18b5f08f2)) (q (w 0x25344a4894b10d6 0x93c50188eb124a 0x5c40b382e1065e 0x27bc35a8d21021a) (w 0x1f14401879d139a 0x13ea170c5170d1e 0x1ad479b44fb9baa 0x1ad43a684fb01e2))) (q (q (w 0x18b42e6841089f7 0xb7c27d892d1042 0x1abc2bf898112fe 0xf0415386b50e9a) (w 0x20fc68e88468823 0x13742088845106a 0x2dc430385c70d16 0x15fc0bb8783049e)) (q (w 0x1ad40b786af0e9a 0x269c792862902ea 0x1544401879d1332 0x1abc197824f16e2) (w 0x5bc3a6868f0f8a 0x10464e686b502ea 0x12745c780ed18b5 0x21142a18b5f193e))))) (q (q (q (q (w 0xdec2e788671042 0xf04208852317ae 0x93c5b886070aa2 0x103c3a6857f065e) (w 0x5bc0ba81770d5e 0x1ad405182b905c2 0x1f14401879d139a 0x1d32170c5170d1e)) (q (w 0x1046357840f1e4a 0x2f3c79289d31055 0x13ee69289cd13de 0x18bc4db84091d65) (w 0x20bc2c285871546 0x2a4427d8969129a 0x349440189991c96 0x253c4e9883089f7))) (q (q (w 0x10440b584fb12ea 0x1ad469283570426 0xd621abc9cd13de 0x3b407480731846) (w 0x373c2528b8f17ea 0x21142a18b3716be 0x26042e788671042 0x15fc2918bd712fe)) (q (w 0x1abc207874d0822 0xba41ab816f02ee 0xb8416882e505d6 0x273440186b50f3a) (w 0x348c0bc40ed8a2e 0x18a463342e18146 0x34444a4894f1386 0x2fcc34787c51a4a)))) (q (q (q (w 0xb840b5832f1a4a 0x3c946ee42e18572 0xb94174800b1af6 0x260c69282e105a2) (w 0xcba170c2b901da 0x270c1abc62918ce 0xbac4e5894f1292 0xae434787c502ce)) (q (w 0x2532175c2e102e2 0x5c40b382eb1396 0x30b45e842eb85c2 0x249c49588210826) (w 0x126424f849111fa 0x27344f786b50a2a 0x181a27dc68f0f8a 0x29945168e150816))) (q (q (w 0x1cc23c80f70d3e 0x12345af85158032 0x20944c58521092a 0x2514480889310d6) (w 0x23ac4928949129e 0x1e744e686b509f6 0x13ee34787c51006 0x25d449784911299)) (q (w 0x59c17584fb0a43 0x145c33982e102e2 0xb8607682b90b56 0xd5a175cbdb1b5d) (w 0x103c3a689a705a2 0x1ad44cc87c50822 0x5bc4e688030d1e 0x5d40b786e702ea)))))))) (q (q (q (q (q (q (q (w 0xd5e17082b90a2e 0x1f145e3851502bd 0x1a3c09086b50f3a 0x20d440789cd1006) (w 0x15fc42588371082 0x125424689ff092e 0x319c6a8888c881f 0x196c038862914de)) (q (w 0x26643e2811302be 0x200c3478bc70d6a 0x15fc4228b37139a 0x148c55589ff081e) (w 0x103c4dd8974881f 0x5bc0ba817706ae 0xae4076898305c2 0x3b632680a30a2e))) (q (q (w 0x315a170c19f118d 0x3b405182691aca 0x370a051c64b0572 0x2b8476140ed83f6) (w 0xfe41f742b98afe 0x22744838bf886af 0x239474a891087df 0x5fc0c08626881f)) (q (w 0x12360318c7e8823 0xd1a217c441085d 0x18fc78944959606 0xd141e48b1c89f7) (w 0x14565c583ed067a 0x145e1a184190929 0x4622c3c2af0d0d 0xfb21c5c3870716)))) (q (q (q (w 0x16435045cf932a 0xf9c1d8468b80c2 0x1b9e2a18d828d5f 0x3aea3a6c42707e9) (w 0xd243a64445888a 0x147c29289108e9b 0x262e5878c968a4b 0x92c12681d901d9)) (q (w 0x26ee28f893a934f 0x296a4e5c51f1285 0x147c49c49ff8c9a 0x15540cc8ede9407) (w 0x224628f88909557 0x26ea570c51f127d 0x24f253ecae114fa 0x147c4114ae38a3e))) (q (q (w 0x168c01f83949607 0x2c3e0cf805a8b47 0x2c0e57082591605 0x125625584b10929) (w 0x202640485571905 0x202e5cf85571015 0x2cde21184b30929 0xd7c58e83d11015)) (q (w 0x15643084b9f8a2a 0x303c5904bcf8aae 0x2f5e1688abc97a3 0x1f0c4cc8adf0cb5) (w 0x27fc28f88d097b7 0x153c0d48c9c93ff 0x15ac33d85af00a6 0x16c414482810aca))))) (q (q (q (q (w 0x325c1a485c71866 0x26ec28a8b1d0a86 0x1eac3e68a290c92 0x19743f087e30f36) (w 0x12d42588dbf05b6 0x275c3468b110912 0x27fc501852514b6 0x12d65718a630c56)) (q (w 0x149453e8c6d1371 0x26ec2a18ae10c56 0x275c25a8649026a 0x4d65718a6314b6) (w 0x26642b38c85192d 0x1f043e1879b0f9a 0x26ec2bf85430bfe 0x108c57086490b92))) (q (q (w 0x1a34571813507f2 0x27fc2928a5b13ae 0x2c8209aca630c56 0x178459044b58756) (w 0x12c425a8a05163a 0x12141f6465d9622 0x280c52d89d7096a 0x147c47444b58a4a)) (q (w 0x275c25a853e8a3f 0x296a25ac9cb026a 0x5d46df47c38c92 0x26e64ff89d705b6) (w 0x92c0cf8bfb0a3d 0x16f41f385bf040a 0x171c1278b0317ee 0x1c7c3e285ff0c0e)))) (q (q (q (w 0x26e432d87ed0fd2 0x15fc56489ff0d1a 0xfe421287c31376 0x298c4e5862b026a) (w 0x275c25a842315c2 0x4d652d86450a4a 0x1af2212cb3713ad 0x98c3a5800d0536)) (q (w 0x181c1ba835904be 0x17340f28247049e 0x16bc2da88910aa2 0xfd41cb83ad0126) (w 0xd245fb8b8b07da 0x30cc0cf81a9035a 0x1f144c08567171e 0x1f843f4879b0f56))) (q (q (w 0x10945708b170afe 0x26e432489bb0a86 0x3514346853f0912 0x14941ea8a0314b6) (w 0x2b8c4eb813513fe 0x296c4eb8b8914c6 0x1f1460d85fe875b 0x1a1c314865b0fd2)) (q (w 0x4d44dc83f90d1a 0x296c32489bb0afe 0xeb42118ae114c6 0x296c322852513ae) (w 0x12ac2588a78875b 0x17fa212c9d70a7e 0x1a342de85c717b6 0x15fc56489b907f2)))))) (q (q (q (q (q (w 0x2b8453187c31376 0x4d41d684250846 0x14944eb8a5b1406 0x22463438134896b) (w 0x6a41278ac517ed 0x2af416186070a3e 0x1fa4073871f0f8a 0x119432d84870fda)) (q (w 0xf9c1f288910c52 0x1f0c4dd857f096a 0x27fc3468a631372 0x108c570814107f2) (w 0x296c1d6842517a2 0x14944eb8a03026a 0x185a09aca5b0c8a 0x5d442643ad84d2))) (q (q (w 0xf9e11f809487cb 0xe5c15b8c3d07d9 0x1eac3e68b550c46 0x1a3433c87f30f36) (w 0x370a212c5c90a86 0xf9c2e2446584de 0xf1c58d43e79902 0x275c2118b9f140a)) (q (w 0x280c2928a5b026a 0x1eae4d68abc896b 0x12d428a835f140d 0x149409a89d70846) (w 0x12d652d86491406 0x18ac61284251531 0x149409a84dd0d1a 0x2e12212c57f13fe)))) (q (q (q (w 0x10944e58a070a0a 0x149452d813513ae 0x2b8429d8ae31406 0x298c09a89d7096a) (w 0x109652d86491376 0x2fec0f28d8f0a3d 0x93c5fb81a9046a 0x196c2be8617075a)) (q (w 0x1fe4385871f1332 0x171c31586790ff6 0x281c61585031396 0x27fc09a84dd0d1a) (w 0x26e421186491376 0x280c2a48c471642 0x12d64eb852514b6 0x4d43e1c16f0a21))) (q (q (w 0x2bc3c647e993ae 0x1fa40928ad7047e 0x12d419f835f07ea 0x275c2118c471642) (w 0x296c2a48a030a4a 0xc840988868896b 0x29923c6c2890612 0x2fdc0d48ac713a2)) (q (w 0x7943c6851f040a 0x2a2433c85c70b7e 0x1c2c35b879b1452 0x196c3f687e10fc6) (w 0x18ac2e985031372 0x1a3450389cb17ba 0x149409a84dd13ae 0x2b842bf89ff1406))))) (q (q (q (q (w 0x794546851e8a07 0x6a45638bfb057e 0x174e38f870b13fe 0x2af431280e71501) (w 0x1e364ff8a5b0512 0x147c3cdc2051b35 0x1f342e98bf70f1a 0x196c3f687e10e3e)) (q (w 0x275c284857f0d1a 0x5dc581468d826a 0x1e3638d8a090472 0x27fc4eb81a917f6) (w 0x1fb6667832e8fc7 0x168c3f685bb0d09 0x1a34314817518ce 0x23c04983ed0fd2))) (q (q (w 0xfd403887e317ee 0x2b843e5852506be 0x12d428184b11372 0x298c4eb8549084a) (w 0x168e52d86491376 0x2af40ba80ef1b7d 0x27fc28f85a30e3e 0x147e4eb8a631372)) (q (w 0x159c30d878d057d 0x275c0d485d30f42 0x1e6c5fb45a393fe 0x1424346851f0b46) (w 0xfd44dc80710fd2 0x140c258835f07da 0x1524292813513ae 0x109425a8ae10afe)))) (q (q (q (w 0x298c52d86491376 0x191409a89d70a76 0x17241f7413594b6 0x1096619818c87df) (w 0xfa25ac31109f5 0xfe30b839503b6 0x45408b80dd1a29 0x140e10188bc81bb)) (q (w 0x25da28fc1350d71 0x24f2292c6970d22 0x355430a45a38bde 0x1a4434989748ba7) (w 0x29cc03c88228bdf 0x4d420781351d2a 0x186e09a8c72881f 0x2882346c9910efa))) (q (q (w 0x216a35cc1350352 0xf4458e478d879a 0x15fc4c043cd879a 0xb640d282c287a3) (w 0x1f2e29289788f37 0x24fa3f1cd951299 0x2d1a3f4c9110802 0x1fb609a893519ba)) (q (w 0x1fe609a8a0d02b9 0x322a3fdc5df1749 0x7bc184485b867a 0x26064fe83089123) (w 0x26b648f86971239 0x26e64b8869712dd 0x26ee4a08697127d 0x272e4898699123d))))))) (q (q (q (q (q (q (w 0x274644a86991af5 0x7bc56086991295 0xf609a82fd007a 0x275e4a086991269) (w 0x27fe4b5869712d1 0x280e34b84051061 0x38e2510c1310609 0x38dc7804a5b8246)) (q (w 0x298e490887912e6 0x1f2a53ece93180d 0x48c63447cb8bde 0x4d442a887711be) (w 0x218408187129533 0x2192081c8e911f2 0x301c4394713980e 0x4d426a8713073e))) (q (q (w 0x20ac0d48818958f 0x4e40c28be295c3 0x4d47864ae38276 0x244c34a89209607) (w 0x246c75885b0962f 0x1f8c4a84b1b9242 0x2e161278dee8fc7 0x2e264b481a911b9)) (q (w 0x2e7e7678e6112a1 0x3bc09a8a0d1cd1 0x2f464b388510352 0x35325edc1e50625) (w 0xc3a5f3c43906ba 0x4d45a449af935e 0x9a466289ea9693 0x9d42324bf39472)))) (q (q (q (w 0x177c2858b1c88cb 0x4d43f24bf79462 0x57609a815c8fcb 0x11f20b0c13502c1) (w 0x4d4298447d826a 0x57e09a815e8a63 0x13620b1c13502c5 0x4d426b44d9826a)) (q (w 0x135609a84d489af 0x14b2299c1350a65 0x4d4240452d826a 0x120e09a84828903) (w 0x136a23fc13508fd 0x4d41ef44db826a 0xf7609a83dc87bf 0x1c1a1f1c13507c5))) (q (q (w 0x4d45394707826a 0x29ae09a8a6a94e7 0x2d1a5a8c13516a1 0x4d44e94b47826a) (w 0x2d1609a8b4493a7 0x2e025afc13516bd 0x4d44d84b81826a 0x1bb609a86ec9363)) (q (w 0x2dda401c1351005 0x4d44e64b77826a 0x1a3e09a868e939b 0x276a3eac1350fa9) (w 0x4d45ba49db826a 0x2f1e09a8bc696eb 0x26da52ac13514a9 0x4d433649b7826a))))) (q (q (q (q (w 0x1ff609a87fc8cdb 0x31424dfc135137d 0x4d44d14c0f826a 0x308e09a8c449347) (w 0x31a24e1c1351385 0x4d44f94c2b826a 0x200609a880093e7 0x378261ec1351b9d)) (q (w 0x4d43fa4c45826a 0x287e09a8a1e8feb 0x37a2628c1351bd9 0x4d45e14c67826a) (w 0xc6e09a831a9787 0x318a4bec13512f9 0x4d45114c63826a 0x31a609a8d129447))) (q (q (w 0x3a92639c1351c29 0x4d42564c7f826a 0x322e09a8e88895b 0x22ba64bc1351cf5) (w 0x4d472848af826a 0x331609a8dfe993f 0xf824dac1351369 0x4d468b43e1826a)) (q (w 0x344609a8f2499a3 0x2f52689c1351e3d 0x4d40ad4bd5826a 0x1b6609a86d882b7) (w 0x30d268ac1351db9 0x4d479b4c35826a 0x347609a8e649a2f 0x354a653c135194d)))) (q (q (q (w 0x4d45484d21826a 0x348e09a8f229523 0x2c025bcc13516f1 0x4d40514b01826a) (w 0xbae09a82ea8147 0x2852697c1351cfd 0x4d474a4a15826a 0x4d609a8e689a8b)) (q (w 0x29aa6a9cea11399 0x356e03b8d578352 0x108c59286690eb9 0x1d760788a148cd3) (w 0x120250ac2491bbd 0x282c23f4d778eea 0x2bfe29e8afe9417 0x2a6a622cc451191))) (q (q (w 0x92c6ef4d7f8352 0x36ae50984829b2b 0x36b64958cab11b1 0x23944798e9110c1) (w 0x27c41ef4db991d2 0x58436c86e51b92 0x36fe6e48a6a9b77 0x373e124802b0385)) (q (w 0x92a6f0c42102c1 0x19ac3094de9812e 0x28e26f6c223065e 0xac1248ded19d2) (w 0x34d43218d650386 0xbcc51c4ce98306 0x33a41238ded1976 0x33a66b281831a6a)))))) (q (q (q (q (q (w 0x10a621486091755 0x37b63708a3f09ad 0x37be17b82f31975 0x9226facd651472) (w 0x184c6fbc2471c76 0x33a46fa85e303fe 0x11043894ce98c86 0x1c4e48789211222)) (q (w 0x146e1cf851b1259 0xf4e49d83d31245 0x24ec4918d5d11a1 0x219c5da892c9abb) (w 0x298e5318ac70882 0x239c40689fd1735 0x2036499892310ce 0x40e47484410205))) (q (q (w 0x27ec51d864711a1 0x211c4aa83210dc2 0x34dc0c188691286 0x3742563c16f02ea) (w 0x21c26e8c15d1322 0x1c4c6b38351180e 0x13526b3c44108e6 0x2c4459684dd072e)) (q (w 0x120c24483491ace 0x1b8c51f8a11069e 0x11043218dd10dc2 0x23a26b3c16f0306) (w 0x191c6eb4ac7958e 0x5d42398ac71ace 0x1d0a563c6450e86 0x2f4446d47438c8a)))) (q (q (q (w 0x1b646dd8dc9073e 0x1e745318d5c97a3 0x58437086e3147e 0x7944da4a6389ba) (w 0x233c6ab892a9abb 0x28441a78a8a9aaf 0x355c0b08a6b0dc6 0xc5e73783169acf)) (q (w 0x15f43078a630a7d 0x36fc6b384890ce2 0x16435085c51936 0x366c157813d1b0a) (w 0xc3c6268b7b0626 0x375c0c1817702de 0x93c32281750c8e 0x8da307cac7065e))) (q (q (w 0x143470e47078e0e 0xe5c3348b1109ba 0xfd45e783f30692 0x1c1c0388c9b13be) (w 0xcbc127860f03ca 0x5d43238dd702ee 0x183e3218aeb0c8a 0xb143d2861f0bb1)) (q (w 0x1e7416986bd180e 0x85412a8a3f13ea 0x1b8437187f90db2 0x48c5cd81a91aae) (w 0x2114467892b069a 0x249c49188671042 0x190c30789331116 0x17dc0bb816f0ca2))))) (q (q (q (q (w 0x5d43238dd70306 0x184a307cddf0c8a 0x19ac6268d651a56 0x183c17b82f3065a) (w 0x33a2307cac70c8e 0x183e323860f04d2 0x19a600586931155 0x70a445c2f705e6)) (q (w 0x924123802b0c86 0x29f62208a7c94c7 0x2b1e19782f31899 0x21d446e8e49125d) (w 0xcba674c693127e 0x28c46f74d579116 0x2b1c0fd8d57065e 0x28c40764d578c1e))) (q (q (w 0xcbc6848ac705e6 0x2b1e03c816081db 0x11042a18beb0dc1 0x250c4b689731682) (w 0x18a431b88571266 0x80c09e80cd0566 0xc44187811b040a 0x158c241413d8c86)) (q (w 0x27d45088627058a 0x2ef437086e31552 0x23844a1896d0882 0x375c43c88571266) (w 0x2fae1028d8e977b 0x28c421c8637062d 0x2ef413e813c9acf 0x2bac5f58d671156)))) (q (q (q (w 0x183c0ba816f0c86 0x355c131825f065a 0x4f6307816f19d2 0x2df25dec07702c1) (w 0x181224dc49b0942 0x1e2c3e085330786 0x2146e644a1880e 0xfec270853299d3)) (q (w 0x359e5248dcc9aaf 0x1aaa6ddc12102bd 0x1dc3834dbf81d2 0x1b7c3c589a49beb) (w 0x1cf26fec1350802 0x8d2063c453018e 0x2ec39e4dff838e 0x108437640bb88be))) (q (q (w 0x8e2703c16308bf 0x246b64e0998c2 0x2cbe28f8b2e9adb 0x2dd26f0cde10eed) (w 0xf143574e1383de 0x386634d8c969c2b 0x1ab24c3c259130d 0x2440c34e1b8436)) (q (w 0x1d641ef4e379c9a 0x38e62648b8c8eb3 0x58a71dc4411691 0x150c5d84dab9b56) (w 0x177c3fd8d0e9763 0xa240908e269a1f 0x392622084d49c7f 0x292a725c44109b5))))))))) (q (q (q (q (q (q (q (q (w 0x150c4b84a4b880a 0x39461328dde9c9f 0x2962729c77d09b5 0x2cb41f9834900e2) (w 0xec61e383b09cb3 0x2b1a730cc8b0ec1 0x1ba6b3c0791ace 0x15e1f980b700ae)) (q (w 0x2de4128e011295 0x12341d98bfd041d 0x2446b5448d8442 0x83610682110006) (w 0x377a108cc911715 0x373c1234bfd848e 0x35ae57585be9923 0x302e62c8c0b0cd9))) (q (q (w 0x285a6e7c3971c95 0x394e22081231ca6 0x2122732c24d1bbd 0x49c5614e699dd6) (w 0xe245c54ac38882 0x6a414487ce9cd7 0x87c10c83068f9f 0x39be2828c3a9cdb)) (q (w 0xf7a505c2891415 0x28444f8847f0742 0x1b8c37283530696 0xe8603c81611ace) (w 0x281a6b3c4410905 0x39ce29f86811612 0x39d6503853b175d 0x29261ef8a491759)))) (q (q (q (w 0x2fb2730ce6107bd 0x279c4ac4e799592 0xfe41ef4e7b8aae 0x1b9426e89f10a7e) (w 0x39fe1cf815f1606 0x32f2742c07702bd 0x110426b4e899b0a 0x23a2748ca3f1d1f)) (q (w 0x28446b34e938a1a 0x3a560f28ad69acf 0x345e68b8dd111d1 0x2eaa74bc5df0a15) (w 0x29521e2c5bd078a 0x1a4c4904a558882 0x3a6e3ba84829d33 0xf7a750c0fd178d))) (q (q (w 0x1bd45bb451b8a36 0x136c1d18e9e8deb 0xd2c51f84eb09ce 0x1fdc5bb8c0d06a6) (w 0x1534607434b873e 0x6042da43538aa6 0xcc41a54e9f82fa 0x3a7c22087f706a6)) (q (w 0xd2e1cf8b7715f6 0x204441a80f1158d 0x120a1a9c17702ea 0x3a7e26d816307b6) (w 0x24ca752c1231855 0x1a5c348892f15a6 0x3ac64f8868e9d5f 0x57a75dc4270c29))))) (q (q (q (q (w 0x2cac3474ec1869a 0x248c27189329657 0x3b2627185309d87 0x185a0dac1b51bbd) (w 0x97c6614ecf8b32 0xb41b64edd83f6 0x3b8e179832e9dbf 0x2dfa772caf30d1d)) (q (w 0x2dfe2e486930a3e 0x8dc107824f1a99 0xc4450481e500be 0x58413e86e5061e) (w 0x21146eb82db115e 0x22d40718931119e 0x3ba60918bc69dcf 0x5ac0b888671bae))) (q (q (w 0x3bc638f86ec9ddb 0x24940678e2d13a5 0xc440ba89ef0532 0x46c0738dd70e12) (w 0x26d4383898703b6 0x3b5462681e51d7a 0x20841a68259065e 0x38c45a85f71252)) (q (w 0x1a6c77689229c5b 0x38b67168177124a 0x14ca75ec0d90531 0x1a6c7744eed8826) (w 0x5dc0b5892510ce 0x36c2774c1711bae 0x38c716870703ca 0x22d44108259069a)))) (q (q (q (w 0x36c41118cc89deb 0xbe41788a2f1def 0x38b47748ef51bae 0x3ba649180e30ce6) (w 0x268277ac34d1445 0x24cc0b3817502e2 0x261c6f849a19dd2 0x38b41688b451a3e)) (q (w 0x22d4376870b1342 0x2abc77489330d26 0x233c0d48db103ca 0x37c60718e2d116a) (w 0x37c46eb8ef10585 0x38b416888cf1342 0x268677489330d26 0x14fc34386350281))) (q (q (w 0x360c30f84da9be3 0x6ec7264e2d873e 0x3bc60b38dd69dd3 0x38be71781711041) (w 0x104c7768c5f0c09 0x93c133882118bf 0xc3c0fd89eb065e 0x5d44928e2f1266)) (q (w 0x9f477888671bae 0x233c07182bf0586 0x1f1440189f51342 0x38be4e689ef0d1e) (w 0x104c4e986571261 0x99c44688210c6e 0xcbc21c824f04c6 0x195e1688d2d0bee)))))) (q (q (q (q (q (w 0x93c1338c291631 0x24b432b8933065e 0x3a94491465785a2 0x5d40b7884510ce) (w 0x27bc7178657124a 0x1a3c4e687c50d6a 0x24c232bc9a1119e 0x1a6c34b8925027a)) (q (w 0x195c614c0e31342 0x38be17a832e8caf 0x1f5c645c0711915 0x2ab42bb8623138e) (w 0x22cc08d855d0a82 0x17dc6bc830f04fa 0x35e45648edd040a 0x268432b82051dba))) (q (q (w 0x271a556c0e30bee 0x3a2c6cd85c50aee 0x814459815116f6 0x3be45648d8e9df3) (w 0x3134556858702a2 0x195c10288b3061e 0x243a32bc0e31342 0x27b46148e4d17ea)) (q (w 0x2dec410811b00b2 0x271c12382671166 0x67c07189a1040a 0x1c8c77646578cae) (w 0x5d449281711042 0x1e2c6eb816710ce 0x46c614851f178e 0x5946cc8dc28e47)))) (q (q (q (w 0x2ab60fd8439055e 0x24c461284cd1569 0x16cc2a1892b0c86 0x2ab449985c90b62) (w 0x200c3f98af30fa2 0x794614851f0d1e 0x1c8c188831304fa 0x38c4d085f71252)) (q (w 0x10e2266c657125a 0x15ea32bc1970c6e 0x1c8e125861707d2 0x22347118599036e) (w 0x30a65ae86849343 0x3322711c20515ad 0x3b942d84ef98856 0x3bee496892b0a86))) (q (q (w 0x347c4db8b591521 0x383c2d94a91924a 0x243c3478af316b3 0x330c0f28e23125a) (w 0x9a41978ef90b8e 0x165c1814d1f8ca2 0x1a1c5488f01940e 0x24a468f89a10562)) (q (w 0xcbc1688bf315a6 0x3be42e38efb04d2 0x9a41978cc303ca 0x38c266892f1c46) (w 0xac43434a918ca2 0x24a44d08f011a3f 0x2d624d0c269065e 0x243c56386e115f6))))) (q (q (q (q (w 0x794711892d1342 0x9a40bb88211986 0x3be46eb864f0b8e 0x9a45f98925065e) (w 0x133449786991d5e 0x2686548865101c6 0x281c280859719bd 0x15ec1c28ede9523)) (q (w 0x16640db8ecf0496 0x13340c1892e870b 0x2aba4d0c9a11262 0x182c6614b598aba) (w 0x2fce266892f01c6 0x18345628acf0d5d 0x8142df8c990b8a 0x1334134892e8d5f))) (q (q (w 0x2fcc3578616959f 0x38c10285bf159e 0x330a357c4cd125e 0x32660718bf3959e) (w 0xb444e2c51f1389 0x2b3c1e7857d1472 0x36043578c9903f6 0x24bc0718b590d22)) (q (w 0x1abe4d08933099a 0x7ec1e7857d1389 0x9a44998691040a 0xf3c0588dbc959f) (w 0x9240c88dc70c2e 0x2d661348c911bee 0x9a45ac8bc1159d 0x2684266892f01c6)))) (q (q (q (w 0x37bc1974acf8d5e 0x9a44948c9983f6 0x2b3c4988b5996b2 0x2684266892f01c6) (w 0x2d640714acf8d5e 0x18ac49884cd125e 0x268449986af159e 0x15141028bf28d5f)) (q (w 0x216a357c0e30d5e 0x177c494850b0a76 0x2b3e2b686109343 0xabc18881511342) (w 0x60c34486851992 0x24bc2a280e30bbe 0x26c24d0cac9099a 0x2b3c4974b5985b6))) (q (q (w 0x3b02567cac9099a 0x360431187d70842 0x46c13e82791262 0xc4c187832f0c86) (w 0x133449785b91b62 0x2b242a086af116a 0x2fce07189a10a8a 0x211469282db1345)) (q (w 0x249427c886702ce 0x93c69e49a38ca2 0xf7c2be83970c26 0x1f84385875f0cb6) (w 0xb6c28f86ed139a 0x243c422882100f6 0xfe421181750862 0xc4408d8ec09a7b))))))) (q (q (q (q (q (q (w 0x1f340b8862304fa 0x1e4c3c588450842 0x24944d185330a6e 0x24cc6c086911a7a) (w 0x2fcc5678aaf07f2 0x150435788b5119e 0x15742a284cd125e 0x14de07189a11592)) (q (w 0x34923e6c3f9136d 0xcbc0c18ad313d6 0x26dc13c8ec31343 0x38c21889251846) (w 0x268e1fc84cd125e 0xfe44928e251845 0x196c12a858e959f 0x360416d86b9046e))) (q (q (w 0x171425384a903ca 0xcec49687a70ef2 0x248c1cc839f0e8a 0x2b3c2938b31089e) (w 0x24a447e89271266 0x1c2c28f87e1125e 0xddc1ef83970dda 0x1d7c410807b1b9a)) (q (w 0xe6648783f9139a 0x10b474b8e0f1259 0x3052216c90f1252 0x24944d08c230c1a) (w 0xf7c4978399085a 0x27343af882100f6 0x24aa1ccc90f07f2 0x1ae411d842d9616)))) (q (q (q (w 0x24b42e2842903ca 0x208403d8923073e 0x26da214c397121e 0xd2421489250732) (w 0x208403d83df1b9a 0x2734385875f1346 0x233c071890f0dda 0x1abc45a84cd125e)) (q (w 0x26821ccc3f90a6e 0x24cc74b850b0f22 0x249420f892909c6 0x308c4db89230846) (w 0x108c49283f901c6 0xe66266892f0732 0x93c11b807b133d 0x2b5c09281e5083f))) (q (q (w 0x22d429b84cd125e 0x380c49844298d5e 0xcbc16882f3094f 0x78419744a9911a) (w 0x185c254c57d0952 0x1c2c28f87e1083e 0x38c0f282010dda 0x1c2c21484cd125e)) (q (w 0x243c35788b50dda 0x182c25447798732 0x8e4511842c8953 0x3b82216c3e30692) (w 0x185c127842d17e2 0x17142df83970952 0x1d7c21487791952 0x1bb44e687e10e16))))) (q (q (q (q (w 0x133449788cf0a3e 0x22d448783990a6e 0x111c49144298d5e 0x190c1458931156a) (w 0x6840d3892b1542 0x1ec14d82391446 0x9d420f8821111a 0x249c127826f04f2)) (q (w 0x133449788cf11fa 0x200c3e886ed0e16 0x129a216c6af116a 0xe7c2d78543149a) (w 0x171c19782d11246 0x10b430b86150afa 0xe64266892f1266 0x2bcc28f87e1125a))) (q (q (w 0x10b648784290d1e 0x36c40f08d0705f5 0x60c30b832f13d6 0x31f449144a795a6) (w 0xc4c343811b09ba 0x107c44681e516ba 0x10b456984a704ea 0xe64266892f01c6)) (q (w 0x1e0c376870b125a 0x22d44878429139a 0x2dec5b1441f8d5e 0x2e0c5db84298626) (w 0x1abc0718c8307e6 0x185c3088225083e 0x16ac1cc84cd125e 0x15ec04483f4885b)))) (q (q (q (w 0xda424684288113 0x14dc0c1864f0112 0x18442f480e30c2e 0x16ac21684cd125e) (w 0x24aa214c399083e 0x233c4d586431dea 0x185c127841f116a 0x1abc1cc84cd125e)) (q (w 0x16ec1f383f2885b 0x2241b489ed16f6 0x10b44d58c810c9e 0x14dc0718429125a) (w 0x24bc30b8611083e 0x27121f3c399099a 0x1654498857d1b02 0x24bc1f3832f05a2))) (q (q (w 0x177c253441f899a 0x24bc0718615083e 0x107e1cc86af099a 0x582214c63b0d09) (w 0x108432d834d1d02 0x147c37687e10e16 0x1a146c0442d9262 0x182c13c842d0c52)) (q (w 0x22d4467841f049e 0x1654498857d0d5e 0x107e266892f07ce 0x24b475f879d1005) (w 0x4945c28ad6885b 0x129e2f184a8891b 0x129c30a8b850b7d 0x1bb43f0870b091a)))))) (q (q (q (q (q (w 0x24ac0d4842d0a3e 0xe641f3857d083e 0x22d4266892f119e 0x24921ccc5370d5e) (w 0x1a4434a89310c1e 0x2a5c2ef88a287cf 0x37d220fc42b19aa 0xd346eb8ee71d2a)) (q (w 0xcbc0bb824f1042 0x1abc45a8175083e 0x1a644928ad30a6e 0xf9c49981831262) (w 0xe64266892f01c6 0x2402f8cbc885b 0x177c13a820f065e 0x10b4664888d189a))) (q (q (w 0xf9c499818315a6 0x24bc07186af0732 0xe7c59540e3899a 0x58407c8da48733) (w 0x228c187442d82be 0x2b44653448d8622 0x12a66fd8cc2894f 0x13361248d6d012d)) (q (w 0x136a29bc2f11471 0x233446d8441073e 0x5bc52846af91a2 0x281c51e8bae8ef3) (w 0x237446b85df0d12 0x380446448a391c2 0x9e4456848d1032 0x1854127826904de)))) (q (q (q (w 0x217457b8a3d11a2 0x1a4447086850d12 0x294c46f869711ba 0x296c40c48b591b6) (w 0x13740b7885f02ee 0x9a459e48cf91a2 0x38c6cf89dd14b2 0xd841b1838902ee)) (q (w 0x281c1a4835f107a 0x233c4668b8b02ea 0x294c46b8501147a 0x1a4447085e911b6) (w 0x233e46f869711ba 0x12341cb8c1d1191 0x9a42e78b3d115a 0x2bdc53b8387049e))) (q (q (w 0x5dc5888469068e 0x171c46d8a5311ae 0x1a5c46e85e90bd6 0x1a4447088cf0d0e) (w 0x4844da446991be 0x206403d88c903de 0x9e42c388ad091a 0x217c1278d3904d2)) (q (w 0x243e2f588db02de 0x2bfc46881231cfd 0x2064265807903c2 0x243c19781770562) (w 0x233c3438469119a 0x23840b7885f0bd6 0x237c34b88dd0d22 0x11a645a88db14a6))))) (q (q (q (q (w 0x295c5648d850969 0x9a455d8b09096b 0x343c5038af71842 0x1a14344885d0846) (w 0x235c23485df1146 0x237434888e102de 0x11a652988df0d2e 0x1452451c33d1cd5)) (q (w 0x217a45ac649090a 0x5dc0b788191db6 0x1144026873c919f 0x31fc3368b9d0186) (w 0x1ad40af80190f06 0xdec0908bc7139a 0xe92487cc23168e 0x16dc5c343a5876e))) (q (q (w 0x2bac2aa8547163a 0x123c5be45478a92 0x1e452445b78916 0x1a5c56a88d89257) (w 0x60c470499f91be 0x268e5908b109343 0x308a4e2c45f02bd 0x53a4f6c69509f2)) (q (w 0x14e41ca4a3d89ba 0x27321cac53b140e 0x11044684a499aee 0x296e3158800949b) (w 0x1d7251bc5df146d 0x2b3e4ba84971d1a 0x4f447a87bf127d 0x24bc0788acf0c8e)))) (q (q (q (w 0x5d4429816f06be 0x23d2567c4dd0692 0x191409e8dd70f7e 0x281c3e5893f0c8e) (w 0x5d44ae84dd159e 0x12144974acf872e 0x14fc2448e8d0eba 0xfcc1fa8349159e)) (q (w 0x1dc03c88c3123a 0x5bc0ba882f10a6 0x2b3e03883f902ee 0x1b82568c2eb127d) (w 0x87c51e4ad59d22 0xedc2e3877b0d12 0x25bc2a185b50b62 0x6b40d488c3040a))) (q (q (w 0xb0c3cd81e50236 0x2bec4fa830f0622 0x1b8437188f50dba 0x58413e82810512) (w 0x242416d80ef115e 0x24ba10fc95b1142 0x23744ba864d15a2 0x25d43e585ef043e)) (q (w 0x24ba3cdcacf10ea 0x1e6c07888c38c9a 0x214c43a821f11ba 0x20bc3e585ef12ea) (w 0x2b3c0b7817502ee 0x24bc0788ad0843f 0x2b3c10f89690c92 0x5d4429816f10ea)))))))) (q (q (q (q (q (q (w 0x3c4175421f92ea 0x87e10f894c85d7 0x17be06f84530295 0x1ac23cdced5065d) (w 0x31aa51ec323064a 0x257418782c71a5a 0x35446e142c78366 0x257416381fb047a)) (q (w 0x332c16741b38366 0x32d4164832e858f 0xb264ae8291052a 0x2a163c1b3058e) (w 0x344a173c2e705de 0xb9c42984971b66 0x24bc163820503f6 0xb44323864d12ea))) (q (q (w 0x6ce0d982c9059e 0x3440518779135d 0x191c0d982cd0622 0xb1e77285b48367) (w 0xb261f88e9d0901 0xb364348b9d10c1 0xb9e49f813111e9 0x188a177c0fd0589)) (q (w 0x191c05146758cea 0x6442f58a6c8ef3 0x2b461448b74959f 0x2bde40782db1061) (w 0xa2462889fd19c5 0xcdc2d7890693fb 0x9645114aff8666 0x34463c4b0b80ee)))) (q (q (q (w 0x4940ee89e681a3 0x27ce0f289f29657 0x271a5b1c0771369 0x2e16102824903a6) (w 0x3a2a5dbcc291991 0x17470a4bf381aa 0x308603b8a6a982b 0x2052099c4bf0265)) (q (w 0x10045e14c7984c2 0x222644489489903 0x203a65acca11225 0xd3c4114ce38926) (w 0x344e03b8e5a9a0f 0x253222ec45d1299 0x20aa69ece551aea 0x8142df4d6d9bea))) (q (q (w 0x358c34c83e09aeb 0xba417288951af6 0x35de6f189cc9ac7 0x21e26c0c171109d) (w 0x5826cfc8f91b76 0xe7c7304dc781e2 0x20944bd8c209bc7 0x25045608dda9bf7)) (q (w 0x377c1f0869911ee 0x23ac05b89349bb7 0x60c12782791bb6 0x29aa05bcddf1aa2) (w 0x1a644754e039936 0x2c5a01ecac1007a 0x9224e5c9cb0306 0xd242864c999932))))) (q (q (q (q (w 0x173c2ba85468a1b 0xd0c62383ab0832 0xcc5414419867a 0x17c52e868a8a8f) (w 0x1e444d986888d17 0xc440188ab307ee 0x3b3410182af031e 0x3444e3824d0496)) (q (w 0x366a52ec24b17ca 0xc3c189858702a2 0xfcc3c8850a9567 0xf2467e4985930a) (w 0xc444c289b30d12 0x10e41258be5055e 0x29aa4c2cedd040a 0x371a4bdc94d12f6))) (q (q (w 0x204441a886700ee 0x2c34b8d7a9b8f 0x38560bb8a509c1f 0x380a711c7790c8e) (w 0x3a6448e4e039db2 0x377c56089869c4b 0x304c6e78d049cab 0x82c12c83af0b8e)) (q (w 0x28246cb8ddf1caa 0x1b843728a3f0f8a 0x2bb478c89ff1682 0x21dc090864d0c96) (w 0x20c40ba885502de 0xba40c8869711ee 0xba46cb4c1394a2 0x1dc22589ba9a0b)))) (q (q (q (w 0x24bc24b8d051bbe 0x29440ba88530c9a 0x26b4609882f12ea 0x304e71187790c8e) (w 0x27ec31983191441 0x3c43464a219552 0x215426e89bb0882 0x3952682ca5102ea)) (q (w 0x255412386e51412 0x2cfc111832f0596 0x23dc4c18d050d12 0x21dc0ba88551e32) (w 0x29443e5816f0d2e 0x12241a789ba8597 0x1a1c31d81410a7e 0x34164b087cb14a2))) (q (q (w 0x26ec6e7c4410d19 0x1b8c5088d0509ba 0xb2c6bd80f112aa 0x3c6443b817510aa) (w 0x5bc34b88f71062 0x36bc4dd42cb94a2 0x266c07886e31422 0x5d4429892f12ea)) (q (w 0x19340b782cb14a2 0x388c3bc89ad14a2 0x22aa165c6471826 0x371a4cdcd7b0d22) (w 0x3cb45ca4c139b76 0x2b0c42341c18382 0x203452c883f106a 0x203c69b875c9587)))))) (q (q (q (q (q (w 0x2b0c03b834d1036 0x1dc088834c8ebb 0xb3419089428223 0x27ec51f830509b2) (w 0x444166cc3d0dc2 0x148c5888d3709ba 0xb3c13e875d0912 0x185c0ba816f065a)) (q (w 0xc41b185a71356 0xfcc1cb83f50692 0x2c42018ca4f0846 0xc464a83710f86) (w 0xc6527842307ea 0x32541b885111621 0x34dc166402d805a 0x9f44068103059b))) (q (q (w 0x169c30b832d059e 0x250a1a6c4dd0a22 0xc1433b88571b3a 0x1b8437189fb1422) (w 0x40c69b8c3d059a 0x33640034103901a 0x9f416782e5065a 0xd3458884890206)) (q (w 0x145452b83970052 0x2f3c6ef802d07da 0x5dc03884230382 0xa6527816f02ea) (w 0xb60b08c131ba9 0x108c0e080290061 0x191c3258779149e 0xa61658ddf0c9a)))) (q (q (q (w 0xa2018ca4f0ef1 0x2252014c2cb1b22 0x40e0c180b71bb6 0x70641286991061) (w 0x358c197824f0205 0x5ac5768ad309f6 0x2b5a081cd910306 0x60c0f28ac115da)) (q (w 0xd360908b62859b 0x20c21b8c1831e29 0xcbc1278279069a 0xb340c180a30d32) (w 0x377c34c88f710ee 0x60c6b180a30206 0x13ee6c882ca859b 0x93c13c834d1049))) (q (q (w 0x21ac27d88951aa2 0x40c6ef82cd11d6 0x60c0518371007a 0x60c31f82cb0052) (w 0x169a081c2cb0052 0xb361fa83890c96 0x13ee1f5817714ad 0xb3427d8b271659)) (q (w 0xc0c30a85eb000e 0xb942118bcf0306 0x1a1a003c32d05d2 0x2c440c1864d1bf2) (w 0x108c5e78175140e 0x211c24b8e58859b 0x13ee21189411246 0x19de4108e011259))))) (q (q (q (w 0x135a3aec4211879 0x11043ae81310f0a 0x148c22547c38cee 0x377c3e1883f11ce) (w 0x1c402e84fb0a47 0x1e145ce893c80bb 0x331227dc75d183a 0x1e1421086b71122)) (q (w 0x13ec70e813109b2 0x375474988e689f7 0x1741f9839709f6 0x414167827d030e) (w 0x34ca02ec4231bbe 0x93c02e8009012a 0xd7c30b85c716e6 0xe2455d836106c6))) (q (q (w 0x2c4426e8b8b0692 0x5dc166833d16d2 0x108c0b78175000e 0xa40c183710206) (w 0x2b4c6e240298596 0x3b441278d511b22 0x36ec3728a090596 0x326c472816f10ca)) (q (w 0xdc40148ddf02ee 0x1a4448f405d8596 0x191c082c0a30207 0x176014805d1242) (w 0x17448989cb07c1 0xa61658ddf0052 0x2ec2cb1472 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,76473450434692551332520110),(5,1080962878159519856),(6,1026919682631073939),(7,810742502202146832),(15,10847144907794660253719),(20,102266863730766),(22,708166386865478340437516607502),(23,96768768532615),(24,138555109933239),(30,74962034901242087692312619),(31,4888635183947949998675866315522182),(33,128103306305670),(42,126033247002113479417102347),(43,586846450401634976841080094856),(45,96768768655499),(46,102266930913358),(50,16616688715103144019930474951534026758),(55,130302598029450),(68,574474002033364376239985836209),(70,968388282986668167),(81,16644497536),(82,82215848109282772222312456),(83,157236001693710),(91,626470506293119335586197840046),(93,16617236399593237087901235419493253126),(99,16617236416925606785221221818539524102),(101,127242468005662085500534803),(104,12550594707),(105,98416425255046),(107,116011027546259),(110,25577393810344079191474197003519500690074068238353),(113,14362787926),(117,3209981193196400885774),(118,9335174000420800823471),(127,109415461452963107158966287),(128,968367938397724810),(129,1117005965943611470),(130,1117005969567490126),(131,117659959230615),(132,13577312604388663763017),(136,74961296707196870690463759),(146,1139543212648169648),(153,1085492869354692784),(154,157235464757270),(155,1825580289944514897476308764278790),(158,75263934269716972233416833),(159,12483526811),(160,1026944424327389391),(161,12483518599),(167,3166841946425577600608726120151796729356886022),(172,1121528812594897041),(173,32342123342444148407058446),(174,19193348118),(175,19193348110),(176,19193315342),(177,157231907782670),(178,9335169525961721282732),(193,16980582641),(194,94018043199622),(195,98416089710726),(196,124806650757288),(198,14905419600110310195234),(199,99515601338502),(206,194620672491619),(209,2089335797133173826439968242941962),(215,10846928735012546469894),(216,10847144907794660253702),(217,1080966727188471920),(218,792726452680319022),(222,819750800968704134),(223,1035927981531660455),(224,1117015862554927120),(225,1035927981128999046),(250,10994520702001000833034),(251,10994736874783114616842),(252,10994736881380184383498),(259,1062978716488294539),(261,8707921672960638042284),(262,70730646913613845308473515),(263,1053937981860438154),(264,5132029055486136986701179913887948),(271,9150665995396523491409),(275,138554573168781),(288,32644945196729962531840047),(299,13577348635934796931113),(315,1121528812259319953),(319,123617129694637805762052130),(323,14942159963120948363279),(327,11289668611578937106450),(331,102266796671155),(332,100067639189650),(348,500937519657846347408922769385158903341104),(355,576519582752784426),(356,12618536816799055011910),(357,131953879081038),(368,8633913992243559088167),(371,131953878499355),(373,4464521941234504376334),(375,1396163716932059174),(383,4549806655356813774617112663118893514687528970),(385,1085495068646301872),(395,8412557569709464420508),(397,21270183481367067735327128900281384994),(413,14794739153262386675778),(421,4722929491653046231119),(422,2176931999321182937105),(423,1540281106246066198),(425,10552551005845767970844),(427,932356183070220359),(428,12027664488512367419398),(429,12027736546106405347334),(430,1139544862251368625),(439,1035945026109628550),(440,9335137998012329418926),(450,596756922740528242234702028969),(453,7416487435122425118868),(457,1008927822968979600),(458,76473118406819921463394440),(460,4722852930459380867114),(464,2028466292051895106926827255545873),(465,1558304301049856011),(466,12175256457150223441930),(467,12175328513094859710474),(468,9335137971074227364009),(470,132506722107567),(471,8671005666816961405067),(472,121509860958346),(478,1612398074985767010),(482,1062978719844016334),(485,111611974123661),(486,74962293182703810289180872),(487,9298244509318241452204),(488,1612355194636263459),(489,100953792403915246131601422),(494,1504246261309063238),(495,1504246261309063182),(497,1504245711217672206),(498,15369773080),(499,1085485166598529110),(503,579393721486876025016562384936),(504,1540281106246066246),(519,7600896307072453795862),(520,24830951459),(523,64685131804301781553561614),(524,1085496718115070157),(525,1026937277300465809),(526,1914056233065988110),(527,76473450263543670596026540),(528,3547423),(530,67133275189388981916361330632406958114),(532,139104060350645),(533,139104060121269),(534,123623216890473809235386382),(535,13651072556336153288754),(537,1008923428546789520),(540,1139544862251368620),(541,123709554401361),(546,2028456387020017684960776139390982),(548,12470404365078758055954),(549,409875950441013262),(558,8855446079355061403737),(559,2351232),(561,14832787611),(562,1085492866602901675),(564,136351656714294),(568,15200693644017212915800),(571,594281947880267333963476230187),(574,1540279456911474758),(575,1540279456911474710),(576,1540279456911376406),(577,1540278906820018198),(582,1053945129088696492),(586,5132063720829625326874743373750480),(589,123314123386405014953541657),(592,15200693639617891115056),(595,316950433453500801067063377949),(596,76171219020335034714685615),(598,576493741612023834),(599,1026940026482163865),(602,2821381867769869707152762694616149620438565008),(603,1121521666105114777),(604,316949224343213723158590046230),(607,125359158403281),(610,8892389116998885998797),(611,1117014218187128984),(613,819754099772031030),(614,62266173752290751940788358),(618,1558296054712647754),(619,1558296054712647706),(620,1558296054712582170),(621,1558295504352788506),(633,810742502202245148),(635,123314123386407213708361757),(638,2028478672963555933725056765018140),(639,2515266406971510306941989988876316),(641,69520134529876093897367686),(643,1026942225639661710),(645,1139540463399346376),(646,7342218522535737770006),(648,138553297805468),(649,316942876781625930256325296157),(650,74962293200719307437891782),(651,626472622171585122908306514120),(652,1288082823701569558),(653,827014676889547573699134742542),(654,7017961338679986557122570189225990),(655,3383424),(656,9150666047630171045977),(657,2765610944473857114235296982052719553421901838),(658,138554572284025),(662,12987084341976316444752),(663,19940691831599649017217128282678812719),(664,1585337444088905816),(665,1585337444088905808),(666,8855139796093801996316),(667,132503299285145),(674,1917155),(675,8634008563437687357575),(676,1859799),(677,136355079839911),(687,9297717507887758254094),(697,128106460790951),(700,15235342503),(707,139102986346675),(711,13282160193960348811304),(712,8633913992795529773222),(713,13282196226605859799080),(717,9187528014429429596364),(718,2974031),(719,27202970889757340920266758),(721,114856808354456190638047292),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621293736),(731,123314123386405015691821122),(736,9335110973667195592874),(741,153825742750172195952898288667683769876514),(743,8892357580805170086086),(745,72846414644858892733243558),(748,891425031574052344718489354278),(749,307042076882487431396084695084),(750,13429788193594314162220),(759,85836869512945915763302412),(760,1080994218401956012),(761,1135037413930541228),(762,74961665921321318558793817),(775,16712081633),(780,61479147827040502342054075154961858594),(781,1558296054712647739),(793,112443752373287389384572978),(796,72846340947973834312122568),(798,138555110105300),(799,139104865886381),(800,136355885252788),(811,1139547611030438069),(814,5030634339837354449519372133859535),(815,1507377),(820,9298239976027773534337),(822,12765561280206010277917),(823,131957033476281),(826,13651171647623052894258),(827,579420621229979519391038308399),(831,8634085150470546735193),(833,102816082509963),(837,529900905477604360850783690886),(838,414381199000559638),(839,3473536),(846,14905550244087023403104),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,126033542186047456325828627),(852,14942159955973048975366),(853,15089733908562725388294),(854,15089887040847405711394),(855,104580717400733504317603866),(856,14315123789751604543522),(857,31435871654542306642878486),(858,3514655),(859,3547451),(860,4722830383870988599310),(861,139104396075228),(862,14499591230488700059682),(865,1058459725644046478),(866,3481873),(867,3514641),(868,14647165183078376472610),(869,14794739135668052885538),(873,3449113),(874,3514649),(875,3547417),(876,211692274780913678),(878,3416349),(879,3383583),(883,13355924651156800397354),(884,55617340012335923339681930),(885,38689205310399632647053338),(886,3539072),(887,14757976291497346990176),(888,3187043),(889,3187015),(890,70376529477682),(893,3186987),(894,123155570753564),(896,3383599),(899,216198623455789070),(901,3547439),(903,3186995),(904,623996742093032377854448730280),(905,12766281923774676959310),(906,132505043869801),(908,16624574910307145563291670),(911,3547447),(912,10552672603039532548143),(913,596757225156504630374375481510),(914,3350841),(915,11622025295916583059516),(916,1080977166776803345),(918,13872496542762679066649),(923,3350845),(924,1035908187906162790),(925,3219787),(926,2028448957264014187361744988487686),(927,14647165200672710262850),(928,3318087),(929,16711630934),(930,14942313105852063088706),(931,623991300930593788370179031128),(932,27203930336646697224339496),(934,1085481319381712967),(936,262473514573395310948597170186),(937,1116972981198831736),(940,1562793056464879630),(941,579425459516229991292528443406),(943,3514703),(946,3187027),(948,1053941280395296874),(950,122407908650548009959440401),(951,2842967),(952,1338782651207984607975840436797446),(953,1058448728716075162),(954,3514711),(956,1499264),(957,307042983687456028022492430370),(958,2842911),(961,3514715),(963,111838108835818465202454612),(964,1139547059328016539),(966,132505983885488),(967,3023201),(968,130307833077937),(970,157236001693722),(973,1080965077786804368),(974,3449191),(975,2535600816102142132265419658395682),(981,1697889498870243350),(982,2973999),(984,32342381650910976496230442),(989,1116992771535577142),(990,936862535235256395),(991,414381198463688726),(994,3481969),(995,68725987041368),(996,7895909108658951888924),(997,138555110064257),(998,114907555831896),(999,287233222569890881542723854378),(1000,3449203),(1002,4280086028447740739658),(1007,576509136654090295),(1009,9298240005718076661856),(1010,38690090862204860565749816),(1011,68725987041360),(1012,1080977166776877137),(1014,9150593950447942991962),(1015,15089733922307694616582),(1016,114363102478407),(1018,68727597662268),(1019,38688983926947801589170246),(1020,252231818252861462),(1021,1139543212648112304),(1022,563012083009781840),(1023,132502963200105),(1024,576529479565672540),(1025,3440768),(1026,14942272563556993163270),(1027,4722830403664949731407),(1028,623996742093032377856596467912),(1029,623996742093032377856596476104),(1034,1026919683100868776),(1052,684627416971264024),(1069,123160135016604),(1070,139104060448981),(1085,1085463728873414798),(1086,927821796849270862),(1088,819735405792378934),(1090,3039519),(1092,1053968771675086944),(1093,9298280541410641150081),(1094,963869287847886934),(1098,1008905284121591904),(1101,34714767393885933500583382057903757640672481845282),(1103,2454431560583041301546289728946210),(1105,1053970419869671625),(1107,569508942142567986092651643036),(1109,1135006073687965820),(1111,252231819058159630),(1113,129205167055002),(1114,74962293200712161082081487),(1115,8892380109248801398926),(1116,1085463729074946190),(1117,932356186829086859),(1118,8486322025257252274310),(1119,262466865186225991416331493382),(1120,896312544523829383),(1121,131953677172822),(1123,8633913992245169733770),(1127,10552551020138882097206),(1151,37480131907821365445066780),(1159,2596396046595116626748401967710237),(1173,360331405865205777),(1194,1288077326143430681),(1202,9298276004824792498293),(1213,4868332954607587000011497868017678),(1214,576519583088328746),(1215,196819561537603),(1216,1292565532004139034),(1217,139104865837229),(1218,5132043909859139112140333930299534),(1219,1360149213027319825),(1220,1135039057694302232),(1221,916151798998420677817390448690),(1222,9150621011629736509529),(1223,9150666047626010296409),(1224,157236270161942),(1225,783720353071489158),(1226,1085492868750647503),(1227,12550815771),(1228,3449209),(1229,9298276004824792498305),(1230,1008908577555570715),(1231,931005871429744064899861381174),(1232,1121528810581229622),(1233,72846193360509896199102668),(1234,1585337444088873040),(1235,68915671633582329186009230),(1236,126456320278555),(1237,132506722099345),(1238,1117024662808698958),(1239,102816283852946),(1240,576527280542253112),(1241,128657693171867),(1242,216198623455821838),(1243,70375254458448),(1244,1117024664687747178),(1245,136355549028442),(1246,3481959),(1247,576519583088295974),(1248,1035907085977903119),(1249,544999334170386520),(1250,8590147598),(1251,1058448728514674830),(1252,11142297321521979711530),(1253,1085490669324083278),(1254,3506304),(1255,6493907013966452818001),(1256,9150593965844059193473),(1257,1585329197751664657),(1258,1288079526509109295),(1259,136354475286618),(1260,11142315338119512449038),(1261,38690090862199362336251929),(1262,72846340956976084891861126),(1263,1085491219280551951),(1264,12322906976431257542726),(1265,1288082823433101326),(1266,139104596893867),(1267,1139543212648366288),(1268,1139543212648317130),(1269,1139513522478481561),(1270,68725986951197),(1271,3514721),(1272,3481935),(1273,51684530623402246461054990),(1274,3449143),(1275,15532703475857474396182),(1276,38689205310399632647012378),(1277,3416379),(1278,562982392705556505),(1279,1117024664419311718),(1280,8412548564159678480504),(1281,9150233649832362909775),(1282,1040449725382910154),(1283,1139536065151606984),(1284,3481903),(1285,26599578134318276101464086),(1286,1292563883072208918),(1287,16980418780),(1288,3449175),(1289,2810143),(1290,96768432914478),(1291,1288079527045947421),(1292,2547999),(1293,1292565532339650582),(1294,963870386218524806),(1295,576493741612089370),(1296,8458685869593102957744518664175645),(1297,4722830383871055749134),(1298,11437526291494759424041),(1299,9150593984536427307062),(1300,3416445),(1301,297135834677144667480610062360),(1302,14315123807345938333762),(1303,842274846687830140),(1304,2072805),(1305,102816686686381),(1306,1058448728581857446),(1307,9335137998013403193519),(1308,16174743727),(1309,1414163272303042586),(1310,117270416639030957860732957),(1311,3416411),(1312,968388282987126926),(1313,9298172437973059895374),(1314,9335137992517120303182),(1315,1135004421198839854),(1316,576509136654090262),(1317,508950193299996689),(1318,100061397278774),(1319,138555109933185),(1320,136355549806721),(1321,1117015865105063990),(1322,846849518089044367295929499720),(1324,396364600662237198),(1325,576529479901216860),(1326,5132043909859139112140333594632334),(1327,126450683011155),(1328,8892344067255361183910),(1329,9187298300608306823336),(1330,13208413754460270542886),(1331,123155772080155),(1332,1117019166458519654),(1333,216198623187353614),(1334,9150670557827942449320),(1335,100617059377294),(1336,1035930179346415643),(1337,8590114830),(1338,1134990677102207000),(1339,132505715417264),(1340,9335110972568891982024),(1341,138553498763357),(1342,562999987039084558),(1343,1116994424628682904),(1344,972895730300797011),(1345,1053956125546889354),(1346,76171219020309195453202601),(1347,968388282986643591),(1348,1711436585998450748),(1349,1035927975893524519),(1350,12550750259),(1351,12549775403),(1352,76473450461725696653500592),(1353,113812742193233),(1354,1135037413930401964),(1355,102816753819802),(1356,86447346507247450219020379),(1357,16624574905800796888285198),(1358,2028404386284037923462673126735878),(1359,100949475365900790123339790),(1360,2170465435547780508135207559380998),(1361,13872528070708245995576),(1362,13208332681418425950255),(1363,8892375592454631850127),(1364,3416435),(1365,129207985717422),(1366,626470204061682446876900974763),(1367,8053899350),(1368,1053943479552794762),(1369,1139522318705795242),(1370,1666400589724663858),(1371,12765583798204147130397),(1372,1085463728604979342),(1373,132506990485703),(1374,1396148323836420118),(1375,16174743721),(1376,9150639005139001606187),(1378,1058448728581857422),(1379,157235464552465),(1380,1884387),(1381,14020088509751603503133),(1382,129207784136843),(1383,9335169526511208628397),(1384,576493191587774490),(1385,16980517037),(1386,1292583676697829402),(1387,1139543212648317098),(1388,1010267275345448851108805279782),(1389,84668435587123),(1390,1103505068840812700),(1391,16980344949),(1392,8486322008206566809616),(1393,6899875013319594303622),(1394,8670987641421523443850),(1395,16710811702),(1396,1666385743700254775),(1397,2040035),(1398,1859767),(1399,594278926635913260167079264398),(1400,136355885293748),(1401,3481963),(1402,96218677321870),(1403,9150269686871960772624),(1404,109411771653779054783848495),(1405,3416427),(1406,117657945169943),(1407,199027308986435),(1408,188030850195478),(1409,3948017612972643008526),(1410,65977879126102),(1411,82209907541635740163252238),(1412,1085497268072218825),(1413,4722875446256078282769),(1414,132506722107441),(1415,96768768434215),(1416,1085491220020134095),(1417,819708464468508697),(1418,13577871088677286715472),(1419,1135030265225158734),(1420,13577366650333239574576),(1421,896344759624742151614636867626),(1422,74962293209726508034818248),(1423,1585333595798102089),(1424,1026944424662982860),(1425,1085497267669557417),(1426,1121521666642092236),(1427,8597119600884155211944),(1428,487301631484064890391735115939970007236679),(1429,1139543212648169641),(1430,1085491219147604166),(1431,576522881958805552),(1432,1085492869623087313),(1433,139104060383445),(1434,8855486591412219510928),(1435,626470506145563418837789630671),(1436,12322934001327489499150),(1437,819734300642893839),(1438,819750799357165583),(1439,139102986313901),(1440,157236001456153),(1441,508950193568432145),(1442,68727597629496),(1443,70375254491224),(1444,576511335945879578),(1445,1288079527045980215),(1446,563003285842878538),(1447,2028466290842674116885172300431366),(1448,252231819058135054),(1449,132506990739625),(1450,13356005721448725102666),(1451,1121528813870252208),(1452,4722911482202137485337),(1453,12765628834750780792861),(1454,134702725243050),(1455,157234122432534),(1456,12765709902292852490266),(1458,262466865186225991416331452422),(1459,1139539913509298381),(1461,1292563883072307222),(1462,767614100285683728870908674075),(1463,1049465169229701254),(1464,13577348635934797389872),(1466,576493191252230170),(1467,3408000),(1468,576529478290440221),(1469,12550750355),(1470,15052993570294320398402),(1471,563013732679901244),(1472,576491542320398358),(1473,114363102478471),(1474,1058448728514699406),(1475,8486466158589753508040),(1476,8855473083357954695207),(1477,1053956675907190982),(1478,130307229155533),(1479,13208413754460270772294),(1480,101716369547318),(1481,129207784259659),(1483,11585037213481465954351),(1484,581901340111485295569820836040),(1485,157236269916174),(1486,1558296054712582203),(1487,138554573062273),(1488,12987070839973862924305),(1489,7302553858654636807934968194465862),(1490,132506990485680),(1491,1396163716999209010),(1492,8633913996085943459883),(1493,1062978719843991756),(1494,157235464585233),(1495,9335137998013806002377),(1496,1630433364417503274),(1497,123623216985055448723996682),(1498,12765709907790410670109),(1499,1139547061005803690),(1500,157787704016946),(1501,134702389682322),(1502,157233317068817),(1503,8855473062466562695215),(1504,1441849),(1505,563012083009585200),(1506,9297807593624872656977),(1507,8590147606),(1508,247615513981987629636415406086),(1509,1950085030084952078),(1510,896344759033901351275193958474),(1511,16175112400),(1512,2609500282236962837316791630712001321968517134),(1513,8892380107599735521449),(1514,4722929496602325114972),(1515,1396217593270296598),(1516,114852675792873177769017395),(1517,12550619179),(1518,9298240006267967611082),(1519,466993),(1520,14351864159359312551942),(1521,792729753094414482),(1522,1026919682966675598),(1523,76473708774696121416466584),(1524,544983389170769934),(1525,1058470169796796572),(1526,9335137998015013961932),(1527,4237315833064222388369022851401518292576829506),(1528,132506722107537),(1529,98416760938639),(1530,70374045990929),(1531,9335169526511544615112),(1532,2535581007851665260734022372622370),(1533,1396148323836420134),(1534,96768433111086),(1535,2068998919981883390543564107759622),(1536,8634085135073625366571),(1537,1085496718383251629),(1538,14351864157160289263626),(1539,1558314196654506013),(1540,12549775387),(1541,287229897765758639914271301661),(1542,4722848418613416312911),(1543,70376529608786),(1544,1062978719844114637),(1546,14027415695),(1547,7627077366491404415415201427030088),(1548,113652604392412726822567977),(1549,16980344941),(1551,32644945066119525420056590),(1552,216198623187353617),(1553,70375254491216),(1554,14020088512500718198876),(1555,222108463186019),(1556,1139540460647653546),(1557,157233853972505),(1558,4103505916690493054526937070523963172245274690),(1559,1630361895557636173),(1560,1139543212648243401),(1561,13208413748962376736809),(1562,12618608822715979259926),(1563,8633918497494803005611),(1564,76171182131347189529133243),(1565,139104395952333),(1566,157240632238094),(1567,1085482423054205080),(1568,1139544861177446556),(1569,2150183021712667094620374800023562),(1570,569508639837186475852587991087),(1571,1085496717980852429),(1572,13651153631025050607666),(1573,139104932823221),(1574,102816552485034),(1575,247605539200129040543652315146),(1576,1288061932712206361),(1577,8855274904080005603375),(1578,1612416766616059942),(1579,76473708761179824573571247),(1580,13651113082135461191735),(1581,247614002861602096447494873094),(1582,76473450479742294387597524),(1583,911230263720794993871383035921),(1584,247607957310063223079140941863),(1585,576487143736950822),(1586,1135043453593067613),(1587,563012083009732650),(1588,255041945181199821217651351566),(1589,8412557571359201657000),(1590,114363101438023),(1591,8486479672687237652682),(1592,29922832695026112912244742),(1593,3288653839),(1594,112443752373287389384835154),(1595,16174743725),(1596,72846193157825370428661928),(1597,8486511180284925698087),(1598,12765628834750780792858),(1599,576514084724908058),(1600,4612194984015663063088),(1601,9298244509318241714379),(1602,930969599633468175430514532391),(1603,1049453076279795854),(1604,9298244509316563935374),(1605,29059309594),(1606,1139543212648358057),(1607,10552618553244786483226),(1608,8486322025807343861928),(1609,1049465171377447046),(1611,576514084724989977),(1612,9187505472238546968718),(1613,113259361722383),(1614,247606446115881703097323814922),(1615,576493741612130330),(1616,70374046162966),(1617,927843788289327131),(1618,1080966175620202523),(1619,12987084357369814777885),(1620,1085496717980573866),(1621,391843957598208014),(1622,13577366650333306880080),(1623,1585329197751697487),(1624,163425616307353245215308726278),(1625,1026919682966675591),(1626,8265069156920304459798),(1627,837768498281513018),(1628,98967590600794),(1629,8412526042313250930856),(1630,842274847358926994),(1631,6899902037667010003090),(1632,842269349062525062),(1633,102816149790890),(1635,6862977020473640075402),(1636,139104865845428),(1637,102816753836202),(1638,916151800548483178192161341490),(1639,101716571013289),(1640,623996742056120819229735452728),(1641,1139539913509134509),(1642,102816753819818),(1643,1134992874514653275),(1645,9150287705671201398812),(1646,1116976276981891161),(1647,8892375604000980631728),(1648,1008908581582118970),(1649,5608458770086332391440),(1650,1035929631335964806),(1651,74962440806199844895621327),(1652,1504246261309030447),(1653,8744783635362990448843),(1654,138548934877277),(1655,1134986279055695888),(1656,126451018653786),(1657,1035927977034801206),(1658,1058470170803527855),(1659,1053969871657287846),(1660,1139542662825058485),(1661,623994626140594960057253593254),(1662,1080994218401956011),(1663,1053944579802652841),(1664,842273747780362407),(1665,1121528814205984944),(1667,12618221513148024930320),(1668,16711549097),(1669,8892357587952868196564),(1670,139104597450987),(1671,9335137998015148335280),(1672,4722911480553876947000),(1673,35062206468086319731154961),(1674,85770497384462),(1675,157242646298646),(1676,83568655515672),(1677,9150404799260976144438),(1678,1288131757673406486),(1679,139102986379445),(1680,871585959134056320822714302561),(1681,1288142755608256534),(1682,1117015867252736089),(1683,9298212923638247186507),(1684,7896134288640320413774),(1685,1067478468093370536),(1686,12349464749),(1687,576522881220673615),(1688,128104850071694),(1689,1053956125748215946),(1690,9298280541963685331113),(1691,10469466139),(1692,1085467577835462710),(1693,8855364996965891448886),(1694,1080987069696835665),(1695,927841582420713487),(1696,4746653355894328173782950527434919),(1697,1026923531458674856),(1698,70374851567638),(1699,1582191371073917348503010435743750),(1700,16443154608),(1701,1859751),(1702,1116992774958588056),(1703,1612347497450889254),(1704,12282405040),(1705,70374851321870),(1706,8744810635517526139046),(1707,12987084341976249262157),(1708,1135039055613829232),(1709,3800277003555106373649),(1710,770141927713751054),(1711,96768767614991),(1712,15772459214),(1714,16175112368),(1715,1896065476741087254),(1716,579425459516324627911827079302),(1717,136905037275306),(1718,69518547749527959321788438),(1719,247605237042488134778759692312),(1720,9298276032309361516649),(1721,1080964528030990480),(1722,1062978719843836079),(1723,70374851567630),(1724,9298240006267967209642),(1725,1116991675178483832),(1726,1053939631262097546),(1727,31131869222130632009891854),(1728,126453568815128),(1729,13355924648408021327914),(1730,10470252679),(1731,85772310077578),(1732,74961665389848178312036377),(1733,1053945129424298158),(1734,164713282643592123120496281013406914592793),(1735,1058470169796755612),(1736,16174735529),(1737,1666395640378908759),(1738,96768164479022),(1739,12349464745),(1740,16711540905),(1741,111612980969628),(1742,1540281106246066201),(1743,10552672619533012271118),(1744,113643749955257346237980728),(1745,129205167063215),(1746,15089733908563463725062),(1747,1000289707918863523600560095266),(1748,129758144053323),(1749,3210102802479558344718),(1750,69521130654015936266649614),(1751,12618117932005862875158),(1752,102816753828010),(1753,9335169525961721323692),(1754,9335169525961721282737),(1755,9298240006267967250602),(1756,70729761343769473827946510),(1757,157234122432526),(1758,71032730772026571004960902),(1759,123615100178949695544049670),(1760,810742502202212376),(1761,1026919682631098536),(1762,927840490828922958),(1763,86446092011554648097153052),(1764,8486430115490425069607),(1765,2373289537630070148210128476233734),(1766,1504246261309030414),(1767,414381199336103958),(1768,1288131758479073302),(1769,102265051111451),(1771,117659959230487),(1772,8486186851289478258711),(1774,1035926881885814886),(1775,1425454),(1776,23018520590),(1777,3948013103325701685262),(1778,9150620988537844391975),(1779,1085495067438088337),(1780,62266173752288552179286150),(1781,1396163716999208998),(1782,1292583676697788442),(1783,9187505471139035340972),(1784,76473745596118427521188047),(1785,15828315339213513621526),(1786,216198623455789073),(1787,8597218666330316988586),(1788,9150688561780017922200),(1789,554649731186174852289863663638),(1790,38689795628726339617808406),(1791,11142090152090762821673),(1792,3948013091778749390865),(1793,72543149883997349266898966),(1794,122408351372412926619615298),(1795,70370489188366),(1796,50180385245266858240042181398203031566),(1797,123315045737123898500644930),(1798,123617129618052973334986786),(1799,9150666023438097121409),(1800,932341891634348167),(1801,4722848400468722704410),(1802,136355549159553),(1803,1914089222441812010),(1804,508960090314432537),(1805,123616354679158742884614178),(1807,623997044324487282614945054891),(1808,1085497267669303441),(1810,1135039061318180942),(1811,391843957598208026),(1812,503638508511075218679651362702857299361826),(1813,3209981193196400885777),(1814,896373164474025087224644976666),(1815,11812544665),(1816,1396212645199396886),(1817,132503299317935),(1818,9335137998015349260457),(1819,62568515887658852229988495),(1820,614089896642359503180113969304),(1821,576511335945920538),(1822,8412728728488490205391),(1823,391845606932799517),(1824,134702389682331),(1825,13872496542763753201720),(1826,1558314196654546973),(1827,67133518578305132504567109716080394274),(1828,1558296054712688714),(1829,1558295504688332826),(1830,932341341542989959),(1831,1117021358502240355),(1832,132503030800430),(1833,409875399813029917),(1835,8412526041763293757582),(1838,122407096840666035289022479),(1839,1116946039942357079),(1841,138550948364315),(1842,93469629595694),(1843,1135039612953878697),(1844,554643080323180457166121590801),(1846,1414190210337841178),(1847,139104395993293),(1848,1080943082922696719),(1849,626471715477224915537260904656),(1850,76473450479740095162982606),(1851,9335169524304802873450),(1852,9335137998015282397388),(1853,1139543212245516394),(1854,70729060349493474334458028),(1857,9039746869315570581650),(1858,157233317101585),(1859,1134986277444886544),(1860,6899915549564464152711),(1862,131951865233435),(1863,1558296054712688666),(1867,9335137998015148204232),(1869,1932092074401251350),(1870,117659958722583),(1871,7018560560291902968519433935601686),(1872,70374583099418),(1873,12027736552154121953286),(1874,1288079524898250777),(1875,1103507265045233832),(1876,9297978721614217019446),(1877,837769592356388891),(1878,166029410197518),(1880,2744448),(1881,594245071879327059109264850984),(1882,1135035756072149085),(1883,57495520299320238845096499909224529946),(1884,11437823592292419944470),(1885,1085497266461343889),(1886,116010692018355),(1887,13208350699117684908079),(1890,1053910490579599466),(1891,4169446095851568209937),(1892,12987084357369814802520),(1893,7626800101776549144912080545464376),(1894,1139544862251368629),(1895,1085494517749383337),(1897,8855491099955487432747),(1898,1080963428250927248),(1899,927843781712404495),(1901,1288072928096919569),(1902,12550791341),(1905,16711590064),(1908,1040445325121503367),(1909,3357703786014257127441),(1910,12987084350772745043985),(1911,136351925075995),(1912,117659959271447),(1913,9298275989428407902297),(1915,76473708517960702596907181),(1916,139104865845433),(1918,9298122867041077305433),(1919,8892393606851329228952),(1922,927820694115704847),(1923,9298240005716868702286),(1929,76473450479738993033724076),(1931,9298212957725321977899),(1933,72846414748457629229113520),(1939,8855504605810728960144),(1941,102265050841115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2485004 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ec490864b159d 0xb9417682e9020a 0xa41348d6500ba 0x178c28a405d8596) (w 0x298430a854b0372 0x32ec17684230606 0x9a46b282e505d2 0xb3431f8a4e859b)) (q (w 0xbb417480a31976 0xb361348d6505ca 0xb2c014805d1472 0x17652887788053) (w 0x297416742cb8c8e 0x35ec1878d01047e 0x2584197826318d6 0x1f2c0d986971dba))) (q (q (w 0x258476e8a010146 0x191c05189ad0d2e 0x332a0d9c0290366 0x24c2176ccc90446) (w 0xd8e41888771a26 0x35cc17482ed1c1d 0xf8605187cb1c2a 0x20bc43a8d13125d)) (q (w 0x61a1b1c3630d2e 0x18a4343853b1706 0x377c13e829506c6 0x16ec4dd864d075e) (w 0x36d40b78ac91b1e 0xf84325832f1992 0x6cc70a8d73135a 0xa416580a30f96)))) (q (q (q (w 0xa543748310852b 0x19341d78f2703a6 0x5bc6da8cc91592 0x35cc32583e1065e) (w 0x28c4d687cb1c2a 0x191c0d982cb0052 0x34340a88adc8367 0x28e455886bb188e)) (q (w 0xc446e1805f05ca 0x28c45648c6b061e 0xc43258ad31b22 0x28c0d980291396) (w 0x364445342958c8e 0x1dc24b855e8597 0x25e441988571266 0xebe2118bce86c7))) (q (q (w 0xb2c1488c6b1b8a 0x31dc14a816f1b22 0x28e40d9864b0052 0xbb449042918366) (w 0xa416681051b8a 0xba417286470366 0x2b4c0038dc48053 0xba417282950366)) (q (w 0x36aa003c2910052 0x3c403b84410246 0x20c442a88771282 0x3c6c1b1869107ce) (w 0x2e2c1a483890b4e 0xc0c77f85ed0bc6 0x5bc0ba81770846 0xba4172899b065a))))) (q (q (q (q (w 0x41449042cb8146 0xa46ef80070596 0x191c0d982950522 0xa62c38298800f) (w 0x337a082c1971899 0x4142f841b397a6 0x1244298429199fa 0xb2e1688a38852b)) (q (w 0x1312166c5591a55 0x80465442ed8686 0xf8634a8ca686c7 0x3b221f3c69b1dd9) (w 0xe3c45144c58d2a 0x11de17e8476871f 0x3132250c69b0941 0x359409944fb8c8e))) (q (q (w 0x152e5e78b1c8267 0x1972285ca310a15 0x1a643f2455f8846 0xf3619e83cc8bc7) (w 0x107a2f6c17d1885 0x191445a441f832e 0x10661a284188cbb 0x2f5202cc0590d15)) (q (w 0x1a545bc468b8d26 0x1d7634d8dfc8dd3 0x129a063c335018d 0x11cc16444a78d32) (w 0xe1613283848593 0x39ca222c3350889 0x1a6415c47798ab6 0x14962928cd08573)))) (q (q (q (w 0x1f2a3e1c2051559 0x1a5c68847e59116 0xd161a283cc901b 0x1621e6c69114b5) (w 0x1a6c69740598006 0x22460cb8ef69117 0x1492289c6990a25 0x29fc51945258ca2)) (q (w 0x229e6c888949147 0x161c51c848d016d 0x2fb46c8889505ca 0xf545648c3b15a6) (w 0x1a643258031000e 0x275205bc0a314a2 0x2c0a45ac7610842 0xe7c1ef852b0262))) (q (q (w 0x315a295c8b5010a 0x250245ac0310c96 0x23141b889710a56 0x253c47b8961116a) (w 0x14ae00380a30062 0x1aec5fb815110b5 0x35ec6358d8b0622 0x22d42958d910c7e)) (q (w 0x1744b080310c96 0x2bec6c189348a57 0x252c11b87030a86 0x252417e8371007a) (w 0x209403d824f0c96 0x1c0188d5104f2 0x1a644a388b51bbe 0xdc602e80a30a56)))))) (q (q (q (q (q (w 0x23ac6c583451cf1 0x2dc00383d506e2 0x251c45a864b0062 0x17429580a30d32) (w 0xc431f88a6816f 0x14ac02e80a30d32 0x280c10f4031816e 0x21dc09088f680bb)) (q (w 0x20ba05bcca50d2e 0x24ca1b8c8310d2e 0x25e442b887905d6 0x250434889428a57) (w 0x13b427487448c7f 0x20cc348883089db 0x21dc53e8930914f 0x193431f816f0d22))) (q (q (w 0x5dc05188a700f2 0x193429580070062 0x28c31f88a700f2 0x5dc0b78175000e) (w 0x3c41d048b58062 0x214c4ad88a1092e 0x16f21d0c69706e2 0xe5c1d085df15da)) (q (w 0x5dc0ba800707be 0x1a221d0c8b50062 0x17473d85df1cea 0x149c00383d507f2) (w 0x22d42d5803102ee 0x10845cd8352918b 0x5bc00383a10ec2 0x25ba1a9c8c50062)))) (q (q (q (w 0x87e746821f1bc6 0x1a5c4dd83531185 0x39bc5768bec86a7 0x1c1ea83530743) (w 0x37021a9c8b50062 0x223465c84f305d6 0xf4e28d83d285d7 0x36e429189d91279)) (q (w 0x377c01686e51412 0x30d433b89228a37 0xb3c24480e70eb6 0x146c26e85870a7e) (w 0x8e41e9819f07f2 0x1b945088a0913e2 0x377c6c5802d0dc6 0xb946a88a39049e))) (q (q (w 0x192c6c8864d05d6 0x5d400383d515a6 0x22d4018817702de 0x87c4dd42cf86a6) (w 0x1c34b8353059e 0x87e018816f0a4e 0xb3e17282e91af5 0x63407482850d4d)) (q (w 0x13a40a384ed169e 0xe40338bc90a3a 0x2ac05480170076 0x260c167832f049e) (w 0x3b1c5a18a4b1372 0x149c003897500ba 0x257c452890b116a 0x5dc418817510aa))))) (q (q (q (q (w 0x1b143708a3f0246 0x5bc43b8b9b0dca 0xe610f89410062 0x22d400383d50741) (w 0xffc27640678062 0x48c1cf8b031256 0x2a403389708153 0x250401c85f70d3a)) (q (w 0x242c4af88771062 0x5bc2938007043e 0x22d4339803102ee 0x6e456740398146) (w 0x29bc6a88cbb0496 0x20a4051837104d2 0x1c40428079102e 0x1c0bb88b50072))) (q (q (w 0x1e400740078062 0x23dc34888f8801f 0xe63ac84d88063 0x21d2033ca311a85) (w 0x2e4a051c8770d2e 0x1a5c47b40a983ca 0x191c00340ab91ea 0x21e43498874800f)) (q (w 0x3bf42718846828f 0x11cc4d285330926 0x87e2c388148373 0xb3e26b877d02bd) (w 0x2342172cdb70491 0x2e02174c84701de 0x21244a782db01de 0x4640b8804085d7)))) (q (q (q (w 0x244409888e486a7 0xbae17588d28743 0x57a1e9c1ff1921 0x1b621ffcc3d1e56) (w 0x20e40d4808501de 0x135e440873910fa 0x25a274c0ef0ff1 0x250a276c0050012)) (q (w 0x100c611451b9a4e 0x148e271868a8807 0x19de3448b15065d 0x365a34ec4e5121d) (w 0xf7a353c191145e 0x1ce62d7859d8b3a 0x20923acc4e31241 0x1d64488475b958e))) (q (q (w 0x1d861328c788eb3 0x3c1a3bece370499 0x205630386010802 0x205e2de82cd0b89) (w 0x127425282dd1b19 0x15a61a4856885bb 0x284426d8c6d07e1 0x110437086e3147e)) (q (w 0x20e607e88d89053 0x21f60cf81a91cc9 0x12fe23384bf0c71 0x31a231cc00701c5) (w 0x100447a4405880a 0x26941fe8e0a916b 0x18ac5bf48c38a62 0x239e22089da918b))))))) (q (q (q (q (q (q (w 0x120a487c1e51b51 0x44e22083f10226 0x217c40c8ec711b5 0xc541492391ba) (w 0x242c2e589709257 0x15fc2c18581114a 0x172e30386050a9e 0x141428081990b35)) (q (w 0x1a34622459b967e 0x97c6ef8dd7020a 0x93c003817502ee 0x137422084730442) (w 0x377a497c59b167e 0x234474e88231ab6 0x93c003826d04be 0x166c49d84731267))) (q (q (w 0x191c071459b925e 0x166e2cd8645125f 0x219446684411815 0x2a7a4eac91111ca) (w 0x236446e881900f6 0x1dfc4f887d118b2 0x1dfe220866d0f02 0x234478284051045)) (q (w 0xf543bf893f1276 0x8943338684880b 0x19b43b784828eff 0x24cc49d49d98882) (w 0x27545c5834913b2 0x101617e824f080a 0x20444348e0110e5 0x5d429d8dd7080a)))) (q (q (q (w 0x19c431486431ad6 0x9b412f8ddf0efe 0x88412780070306 0x166c282850909ba) (w 0x2182112cb3f044a 0x8840824405820a 0x48c03b82ce8b37 0x9b412f881b1bbe)) (q (w 0x1014220859b09ba 0x191c1108b3f0a12 0x9b408288e884db 0x24bc11082250c8e) (w 0x190434242258c8a 0x10161cf83de84db 0xc3a2cdc5c91959 0x3caa3bfc31317e6))) (q (q (w 0x17401c492f9a6e 0x248c1cf80fd1c0e 0x374c56a8d168073 0x27566f6815c9267) (w 0x1ad44668bad1031 0x27665e389cd01fa 0x3b3a256c1ef0959 0x2f0455e49db84ea)) (q (w 0x3162500c6e313ea 0x2d7a501caa915be 0x3aac4684a1b9436 0x295e6988dde9467) (w 0x9ea52dc25912e9 0x1e40ad4a5d82ee 0x217a02ec9bb00ba 0x1bd20adcb9b014e))))) (q (q (q (q (w 0x29862208e3b1812 0x3841ad86f30d99 0x45c22b82a10076 0x1b8c06486d3022a) (w 0xa8624b816117d2 0x1b8c00b86d3022d 0x3bc45781610542 0x51a00bc2db092e)) (q (w 0xbb459042a18c1e 0x29be594856485db 0x29f616d800710bd 0x11041a7876f0cd9) (w 0x29f653e88348edf 0x3c44c881311051 0x2f1c6048b8081e3 0x13043218b989053))) (q (q (w 0xf042d744bd897a 0x71c2b343c1876e 0x1a5440044c183a2 0x23cc2a188f0953f) (w 0x2ac667988da955b 0x2ea561c491136d 0x15242e24acf86fe 0xc1e393830695ab)) (q (w 0x7e22c9c7a90b25 0x30445f641f98dfe 0xd5439e47278bbe 0x111c21e8d83009e) (w 0x31f41f183c106ea 0xe7c2028c0d0a86 0x1e0c3478af313e2 0x3a5c4f343c1939a)))) (q (q (q (w 0xef62be83bc8e7b 0x1ea6220813109b5 0x25344a588891799 0x24dc6c9892695bb) (w 0x20ca493c5530a9a 0x2b7e41188311892 0x2bb6415842f1059 0x2c0e4e689b71be5)) (q (w 0x208c4078c971049 0x1ad45de4b159042 0x249258ac9cd162a 0x249641289351cd2) (w 0x24c44a08d9d10a9 0x2ca627183cc963b 0x89e1e582270b79 0x3b121e5c77508fd))) (q (q (w 0x140a59fc6990d2a 0x4d2281c0030122 0x17e41e64b63980a 0x14b628f878b0a5a) (w 0x17e62fb81710a69 0x19ec30282a51c35 0x1e7c14e8e4696d3 0x17e45b485c90bae)) (q (w 0x7442c58e0b1c0a 0x216443689c30cb2 0x29f4278862b10c6 0x147c3f987e10f82) (w 0x17e634b88030fa2 0x2dce0038e0d10bd 0x382c60c8b690bae 0x1fcc2fc849f0a52)))))) (q (q (q (q (q (w 0x21b428f87c10fc2 0x18ac34b886310b2 0x218418f8b728bf3 0x21da18fc85910da) (w 0x30c2244b69968a 0xa7c42f8ab50582 0x2f0c10d86ad000e 0x1f443c3819d16fe)) (q (w 0x163437688030e3e 0x147c3f0865b1b42 0x381451687970eca 0x124424f85291c16) (w 0x13c427a85f916d2 0x218c42c886d19ae 0x21dc31586730d2e 0xa7c723421b90d6))) (q (q (w 0x196c6d0858d0f3e 0x17e62eb862b0d2e 0xa9418f82fd064d 0x2df43a287370bf2) (w 0xf343e885d70baa 0x216443688030fea 0x18ac345869710c6 0x126424f851f0fc2)) (q (w 0x86c43588770d2e 0x147c2968470863f 0x1a5c435821b063e 0x86e0ba88770c56) (w 0x1f846d0864910e1 0x219c31586970a3e 0x29f45a28835092e 0x26ba10dc8770436)))) (q (q (q (w 0x110450540d781ae 0xc9e0778990863f 0x2b141348ac905c9 0x14dc65d42e5840a) (w 0xbe463b84719aca 0x129c46f452d9a6a 0x37ac469885f144e 0x38c0ad86e313ea)) (q (w 0xb440cf80710c92 0x34b412388b91bee 0x12a42be800703f6 0x56e339852d02ce) (w 0x56c23881e11471 0x375a0adc6730952 0x46c0ae84718c92 0x29fc3888a4f08be))) (q (q (w 0xbec719831103c2 0x28e40f0800702b6 0x37ba0adc6730952 0x16546488a3903f6) (w 0x3594003815b1a6a 0x18e20adc6730952 0x1d45f044a78c92 0x16c2296c16102ba)) (q (w 0x4522fcc17d0302 0x368a06ec0dd08ae 0x37d222bc2051b6e 0xb6c5b5473781de) (w 0x37d23c3c0ef1856 0x38241a6486384b2 0x219e6dd86e51412 0x1a3c5398af301fd))))) (q (q (q (q (w 0x21b6077813481ff 0x4ac5e380c309b5 0x2d824d7c9cd0f06 0x2acc6264a0b872e) (w 0x29f6003820519ea 0x1c8a5b4c2690495 0x1c8e2cc81b704ca 0x27b20adc26902b5)) (q (w 0x8145ae4b6b8802 0x2de63fd8e9696e7 0x110e22180f71d3d 0x2a0a5c1c4dd168d) (w 0x126a031c3f700c6 0x165470f4b939b7e 0x92c2b983f48b2b 0x2de65bc81248ae7))) (q (q (w 0x2a9a5cac5730c2d 0x2b1467a802b16de 0x9f43b94aa7946a 0x342c1fa8e748ee7) (w 0x279c618823f0712 0x49619f812515ae 0x189a1c4c60b1bed 0x1a7c39f8285087e)) (q (w 0x17743bd87b70f72 0x7410e81cf0bf6 0x8ec6318379009a 0x26f4376870b1a9e) (w 0xeec5bb8aa90d1e 0x18f2142c543058e 0x108c588877908da 0x29e453a89c2887f)))) (q (q (q (w 0x28144278855109a 0x2c8425884890756 0x210c25984ab109a 0x26f43f88b8e8bbb) (w 0x210c0a086970d1e 0x12cc42a84ab109a 0xa9410b889e8bf7 0x2bcc32c867b0b62)) (q (w 0x1a3c22987e10fe6 0x2d141e68c0f0a3e 0x215c2e3862b0d22 0x210441b85170a96) (w 0x150c42a83b5109a 0x8b45fe4517909e 0x67c1ba85cb049e 0x2e3c2d781e50432))) (q (q (w 0x2bcc53782c70ace 0x18b41cb87c1137a 0x17ec28f868f0c5e 0x214c34b857f1386) (w 0x212c42785430a2e 0x2154258848908e6 0x50459083b50966 0x2144255884d1086)) (q (w 0xd142af422d8c92 0xd142ee8852868b 0x50411683ab140a 0x213459084b31086) (w 0x13bc1e641418956 0x215c5038686845b 0x12244e186290c56 0x2154429884d0962)))))))) (q (q (q (q (q (q (q (w 0xd16324884f0966 0x7ae2e681eb0b61 0x2cc425986490929 0xeae42684ab068a) (w 0x9a441d807b1445 0xcbc003883d049e 0x26c41688177101e 0x192442781410912)) (q (w 0xeac42b8691068a 0x215c31584b310aa 0x50625988550756 0x1ac21a2c62b10a9) (w 0x1ae412881f116c6 0x210441b807b1446 0x203c003883d1096 0x14442a543ab82ee))) (q (q (w 0x2c4421185f302de 0x50441d83ab1086 0x215c34886ed0842 0xb5416c884f10a2) (w 0x31dc003883d10aa 0xeae1688a3905a2 0x1c1348d4d079d 0x1256451848c876b)) (q (w 0x20ec0d482bf04fa 0xeac32d857d076a 0x1bb428f871f0fc2 0x21543488007107a) (w 0xd1642b8345109e 0x137429f860d1985 0x35d431585c71002 0x1a440a082050a92)))) (q (q (q (w 0xe5c56a43ab90ae 0x1ec35c83df03ca 0x210c1fc8431101e 0x504426855f0a7e) (w 0xf12255c68f13e2 0x272412786150846 0x19e42e385bf03ca 0x1c2c3f984ab09ba)) (q (w 0x1a442a486ed0a3e 0x193441e885510ae 0x18ac42a83ab1076 0x213c1a2885510ae) (w 0xc840b78834868b 0x203a1d5c4dd0cfa 0x5dc42188351db6 0x1fcc1d58b1102de))) (q (q (w 0x504376851f0842 0x20fc42a88570d22 0x215442b862b068a 0x27821a2c6490c8a) (w 0x1e0c5ad43ab9d62 0x2aec2e385af0f66 0x150c284883509ba 0x2ebc428839f109e)) (q (w 0x211c4218b31140e 0xd1442681411a16 0x5dc276887c8957 0x194c0f289bd0ace) (w 0x1f543d88c0d0f02 0x150c21b844d09aa 0x2b1c407444d873e 0x2d6c3c2842102ee))))) (q (q (q (q (w 0x12ac226848701ce 0x213c4218baf10a2 0x211c50384dd1662 0x5046858509106a) (w 0x191442a8345109a 0x26d2226c4731a32 0x794127883b0246 0x16fc3fd812500e2)) (q (w 0xd7c28a83f50bbe 0x211c41a8645089a 0x2cc46858a070a12 0x2b240a0884d068a) (w 0xe7c60d8738824b 0x211c5f688510a86 0x213c1fc83431592 0x14fc218880f00f2))) (q (q (w 0x4942808b111086 0x4963248141068a 0x30921a2cd53108d 0x188a21dc59b0876) (w 0x215c5f38629190a 0x26f43e88d4f0876 0x200c3e087e10fe6 0x21442a1851f0d1e)) (q (w 0x1c41e86970282 0x2154324884f0afe 0xd1221dc12510a6 0x5bc41d883500ee) (w 0x21542a4869714fa 0xd1621d812510a6 0xd1422b8b0b1075 0x19242a4884f0876)))) (q (q (q (w 0x215434b8007107a 0x5dc407812510a6 0x48c42343458c8a 0x1a4c1908a1e8877) (w 0x79457a8c90889b 0x36ec6ef8ad100e2 0x20d440782590242 0x181c127816f02ee)) (q (w 0x147c37687c10842 0xfe4324884f0afe 0x214c34b8345107e 0x20f43228855024a) (w 0x1c452044ab800e 0x108442b8dbb140e 0x213414486ed089a 0x20f432288550d2e))) (q (q (w 0x20d4090853f000e 0x12ac1a2883f02de 0x50609288530282 0x4840a08bf51085) (w 0x5bc0bb8835101e 0x20fc32288550d2e 0x5060928853068a 0x177c6188b330991)) (q (w 0x1a142e38af88957 0x12c663e878115e6 0x145e26f84e11459 0x214a18dc1ef0635) (w 0x1a6434d88550306 0x172e34a88570b37 0x17363e0878b18bd 0x1dc08d8bdb046d)))))) (q (q (q (q (q (w 0x147c2e645dd9d0a 0x1a5c09e88548bf7 0x504003826910a6 0xe12316c59b1092) (w 0xac457882fb1622 0x214c3278a910d0e 0x3b42a288550d2e 0x504316832f1b46)) (q (w 0x1c426859b1092 0x1c8c32483848c5b 0x151444882fb02ca 0x1e543248844870b) (w 0x213c1c28a970236 0x108457985b10a86 0x171c0f286ed0d1e 0x3b477c8db110a2))) (q (q (w 0x1c41e832f1b46 0x93c2fd462f8c5a 0x18b41a2884910a6 0x17ee1348267101e) (w 0x29f43bf8d4b0499 0x2dcc343863d82a2 0x98c03388b3040a 0x26144ec465384be)) (q (w 0x99c003862d109a 0x8f411f85fb108a 0xabc188811b16ba 0x19c134865306ba) (w 0x17ee317825f04c6 0xcf62f8833d1c71 0x18b640c80791199 0x18be4188079123d)))) (q (q (q (w 0x10e445982050c79 0x276231ec2690d0e 0x99c00380e314a2 0xabc188811b0c6e) (w 0x98c033863d04d2 0x250431780388ca7 0x38c24b8971123e 0x26b403c844a8073)) (q (w 0xe45e383711376 0x17ec6eb868909ba 0x149c0b78175067a 0x99c00380e30ca6) (w 0x18dc31d8b7304d2 0x18f415783110236 0x261201cc26300ce 0x8f401c833d9462))) (q (q (w 0x19c31e8b5d047e 0x2a4201cc26904c6 0x2c72317c6871462 0x349434c8b411426) (w 0x38c6eb8bc71b12 0x46c34384dd0c5e 0x17ec1c28a970562 0x8146d98673145e)) (q (w 0xcbc00380ed1b62 0xe4076864f0072 0x7ec0824039800e 0x37ea01cc0070072) (w 0x17ee6ef869b18f6 0x39c446e8b891535 0x234a2fdcddf0bf6 0x2122317c8dd0d36))))) (q (q (q (q (w 0x199c4f245cb8b96 0x65c1118cc90c7b 0x1c0828221065e 0x24fc43188228ca7) (w 0x9f42fd8a608e73 0x5e40a883110e72 0x1de60038ddf09ba 0x1de41ca850d0e71)) (q (w 0x38c32185bd072e 0x375c57584dd0306 0x1a0431480391bbe 0x9cc0f281db03ba) (w 0x313432980671a12 0x76e31b8a31000e 0x123410780090531 0x1c31b8c4d03b6))) (q (q (w 0x2c0a0edc6530072 0x14e428385fb1a7a 0x190c33880950912 0x794104800504e6) (w 0xa6468481d903ba 0xe45188067189a 0x76c21c80071bae 0x25613e81830ca6)) (q (w 0x216c1b5803509ad 0x7942dd820907e6 0x2acc2e24035820e 0x2cc32181bf006a) (w 0x5dc0b580b5015e 0xaac149832f1e4e 0x377c57580950326 0x10e43428039000e)))) (q (q (q (w 0xd60c1865303b6 0x25623780cd01c9 0x5e2057c2f30565 0x77413986710a72) (w 0x2bc0338d0903b2 0xd41888151012a 0x24d201ac65303b6 0x209204ac93f0d36)) (q (w 0x386441740b39bea 0x33639c8df5101e 0x19946f88c9b1369 0x79434380cd0166) (w 0x312c626811b1462 0x375c0c180071bbe 0x1c01c80e30622 0x19c6848273049e))) (q (q (w 0x2ce32980351896 0x38f46eb8c9b0e0d 0x5540bc8ddf164a 0x33c10785e500da) (w 0x2cc5dd830b0012 0x34240f2824f04e6 0x312c31a8067189a 0x1c01a86870d12)) (q (w 0xd632980391462 0x1c6268db10f35 0x1c1c5478b5080db 0x1c01a864e8167) (w 0x7944fa8eb8819b 0x6a40b086d90dc6 0x41e70c88d081cb 0xcbc0f0841f00cd))))))) (q (q (q (q (q (q (w 0x29620dfc2791356 0x123200bc077002e 0xfe435d89db043e 0x14c44d288dd09ba) (w 0x58436f878b13a6 0xe45188819167a 0x38c68d80cd0ca6 0xd400388df0d32)) (q (w 0x594157843883b3 0x41c07141db891a 0x7640df88dd107a 0x1c01c8653119a) (w 0x2cf422588d0820f 0x20f40718d1b0072 0x5dc0ecc035000e 0x375c003810711a6))) (q (q (w 0x276c0334107800e 0x269419783f9083e 0x1b7c46e878b04f2 0x294c6eb81350eba) (w 0x41c0ec817711a6 0x1c0718d1b115a 0x33401a86530072 0x12041a48cf6820f)) (q (w 0x9f4160871d0eea 0x29220ecce35091a 0x3be42dc857b0692 0x7645288db31b62) (w 0xcbc16881d503c2 0x2aca0ecc00704e6 0x2e0c10f42b38b76 0x46c533831106d7)))) (q (q (q (w 0x29446928a31178e 0x143a225c653006a 0xacc3448429078e 0x375c0ec844a8567) (w 0xd406681071a4a 0x194c00380e30072 0xcba225c17702d6 0x19c2258279083e)) (q (w 0x5dc6928dd703b2 0xd4329803901c6 0x76608380cd000e 0x5e64b80171045) (w 0x112e4188eeb1281 0x1dc6f04017802e 0x11be423880f069e 0x112a00bcca1002d))) (q (q (w 0x249423780170d32 0x38c0bc8ddf028a 0x3342ae80070072 0xd469281d9020e) (w 0x166c3e689da802f 0x28c41b5848c8897 0x46c375884686d7 0x343426e82af0622)) (q (w 0x112c033836b0d76 0x5c07988490b36 0x194c01c80e31a4a 0x41c0668007006a) (w 0x343421f8e74802f 0xd451884ab0d76 0x29a1b5c0cd002e 0x125c4a0443f8842))))) (q (q (q (q (w 0x12042418441108e 0xe54012803e8897 0xd2467b853b140e 0x326c21f87770896) (w 0x14ec342860b0422 0xcbc10f82af098e 0x28c40718193083e 0x375c6ef810703b2)) (q (w 0x5c0668e6f000e 0x194c1b5848d006a 0xdac2468e7d0072 0x5e3298039000e) (w 0x5c01a865303b5 0x378422540258072 0x33242dc857b0692 0x3b5413d81d303ba))) (q (q (w 0xcbc1688b50807f 0x1e1a1b5c06d007e 0x204441883958246 0x1ce4088807708de) (w 0x9403681e506d6 0xd432980e304fa 0x5bc00b81d9019a 0x375c01c8ddf020e)) (q (w 0x1dc6834025800e 0x13744ea41118222 0x16a439c853f0882 0x67c2bd866f03c2) (w 0xb4477c82c30b72 0xd24088803f065e 0x5c0ec80350896 0xc3c0f28dd71bbe)))) (q (q (q (w 0x33401c8653091a 0x1e543718a1113ea 0x38c01283110236 0x2c52012c107000e) (w 0x5c6ef8dd714a2 0x9401c8007006a 0xacc2de401783b2 0x36140de40258bbe)) (q (w 0xcbc003816703a6 0x5c01c865313d6 0xe2c25f8352806b 0x182c2bd8d85143a) (w 0xc2c2c382ad1852 0x19c3278025091a 0x28c4003818304ea 0xd40ba832f02ce))) (q (q (w 0x5c01c865313d6 0xdb421a83f2804b 0x15ec2f285bb1326 0xfe32781db189a) (w 0xfc19f86411881 0x33664d8d5c807f 0x264c6be85bb0d42 0xfc32184fb00be)) (q (w 0x3b5408d824f1bbe 0x19c201fc27b03ba 0x361401f41078d02 0x5d41978167000e) (w 0x194c4f5803502e2 0x9601280170072 0x16f41e3885b068d 0x1a142368e41091a)))))) (q (q (q (q (q (w 0x28c400380250d12 0xe4329817502ce 0x173c0664025802e 0x11b45ae8ed50566) (w 0x28c434486851992 0xcbc1278ddf02ce 0x194c4f5817102ea 0x1b201ac0170072)) (q (w 0x15d401a85df0b72 0x942a28aeb1592 0x46c00b803902e2 0x3f403b897a804b) (w 0xd64698c7b104a 0x1a6c4c387010b99 0x1b65708718807f 0x190c41885130e71))) (q (q (w 0x1b44138813103a 0xfc40c881101fa 0xc4c0f28ddf000e 0x3aa01fc31104fa) (w 0x1c01f88dd1ce2 0xfe18981e51bbe 0xfc4698e2b1049 0x7941278ddf000e)) (q (w 0x119c1a9403f8626 0xc287885b0216 0x1a1468685e91afa 0x87c1578293055a) (w 0xc4401f827508ca 0x5d40b880250626 0x5c0b389eb065e 0x38c51880390ca6)))) (q (q (q (w 0x7bc1a64017800e 0x217c40c88db1192 0x1a6c60040259bbe 0x377c01e81831da6) (w 0x20c40c1882e807b 0x37d441286990d36 0x20b201fcddf007a 0x38a2036c07702ee)) (q (w 0x1b8455481a90ca2 0x1ac45f0823302c6 0x69c0be81e70342 0x7bc483895718c2) (w 0x1c6ef82fd1752 0x27ec55483050cea 0x2f840ce81630dc2 0x5f435686b10f32))) (q (q (w 0x69c0d0823303ce 0x241c4ab8c610352 0x377c17e8ba903de 0x1a6c59f40cd800e) (w 0x3ac307894a81d7 0x4c43c3410b92de 0x236c144800711b6 0x58e49e8111800e)) (q (w 0x2b040b1817510a1 0x252c11588f30216 0x1e1c428410b81d6 0x3b1413e811b02ea) (w 0x236c339830f0626 0x6f6075894b000e 0x25cc348860f12e1 0x7944b7810b037a))))) (q (q (q (q (w 0x3132085c0eb1296 0x74e00381bd8cae 0x29ac45782d30199 0x11dc03680ef10ce) (w 0x5dc4288873105a 0x236c115817502de 0x23cc4838957000e 0x26e4349897303a6)) (q (w 0x3ac4a5810b0bee 0x1a5478b406d83ca 0x7bc115803d11d6 0x6544cd403d80da) (w 0x40c49040cd8336 0x42e32280e28207 0x74e4198693105d 0x69c14582811541))) (q (q (w 0x76616182c10342 0x1c470869311b9 0x225434a88aa83b7 0x2e7c0de8a508567) (w 0xbcc3cd41bd800e 0x1b8c4fa81d886a7 0xd4c27d436b82c2 0x258a1a9c1e50456)) (q (w 0xd121b6c95b0d26 0xd4a21acdd701de 0xd4e0f281bd02ee 0x1c46e869711bd) (w 0xc3c5bd8e82887f 0x5d41a987cb17ce 0x6f60f28007037a 0x114c3b68b070e89)))) (q (q (q (w 0xca40a4814d00d2 0x1ccc06d811d0196 0xb4c0c686cb1542 0x7a40f7817d115e) (w 0x69c0d086e30d26 0x1b1437086dd14d6 0x1dc07781610dca 0x1a415b81d880d3)) (q (w 0x58453586e313ea 0x206c62980ef00ee 0x5bc0bb883f10c2 0x238c01e8ed302ea) (w 0x1c0de8ba911da 0xdaa034c06d03de 0x206c560807705b6 0x5d40bb860f107e))) (q (q (w 0x8ac47688e3007a 0x536034806d03de 0x1b8c4fa81d900d9 0x18fa0dec07702c2) (w 0x36c08e80cb088e 0x29ac0d382b71542 0x5bc43b832f049e 0x1dc0b086e3149e)) (q (w 0x1b416982d105b6 0x87a1a9c1bd05ae 0x1bbc13a85270726 0x19cc1878313065e) (w 0x17dc0f2896106a6 0x31dc16d810d0136 0x1b2c034814d05a2 0x5f403681e905a6))))))))) (q (q (q (q (q (q (q (q (w 0x25b204dc1bd05ae 0x190c086c9490d2a 0xcbc1278a6b0352 0xb4404d81830c1e) (w 0x26e03b8069037a 0x183c48686951201 0x2edc48641bd8306 0x171c0de890b0d22)) (q (w 0x2bec03481e515fe 0x2a3445743538dc2 0x1a544a2436b85b6 0x60c307846792c6) (w 0x79404d836b12be 0x1dc0b0835300d2 0xa7435e409b829a 0x1764162836b8f4a))) (q (q (w 0x25244448c7b0982 0x5f400381d90c86 0x27d42fb806d03d2 0x183c23386510f3a) (w 0x1762237c0690306 0x150c16281d106d6 0x190c4b681a91d7e 0x1b40f4817d03b2)) (q (w 0x183c23386510bee 0x1a541b5c0690306 0x11be3ce89f508de 0x11de42b869110a9) (w 0xd12240ca4f02ea 0x1924534434582ea 0x5c07283450957 0xd4c04d846f0902)))) (q (q (q (w 0x53403b81610dc6 0x5d434c88248137 0xcbc13c8af71062 0x1b8c4fa82c105a2) (w 0x60c13e811b02ba 0x20921a9c30f0626 0xdac13c846f8d2a 0x27d403481bd065e)) (q (w 0x26c1a98a4f0f3a 0xdae0f28069029a 0x27d41b582d103b1 0x293c0de846700da) (w 0x7940a6809b06a6 0x2bb41ac41d980d2 0x15ac4d585891046 0x3afc2a1857d0bb2))) (q (q (w 0x1e8c3a78643021a 0x26f4554869f0d56 0x1c6c38b80b904fa 0xbcc1618cbf061a) (w 0x7940be800705a2 0x19442fb806d03e2 0x2c5c0348a4f037a 0xc3623788328173)) (q (w 0x2e41868279065d 0x57404082330236 0x764371813502c2 0x1a40a6809b06a6) (w 0x183c45340b983ca 0x26c1a980b902ee 0x26e03481e5029a 0x2e6003860f08d1))))) (q (q (q (q (w 0x234c52986951341 0x293a05cc0070172 0x9c02041358c8a 0x9e24381190716) (w 0x5442f48179095e 0x87c3c48c29055a 0xcbc13a827900ce 0x60c189830f18ee)) (q (w 0xd1409a8db11462 0x3f407180ef01ce 0x79403480b90136 0x5d441f4041800e) (w 0x26c0778041007a 0x1b40f780690172 0x106075894a807b 0x1c469869511c1))) (q (q (w 0x191423d80e280d3 0x1c2a186270ad6 0xb143ce87031552 0x6a44e4870513ea) (w 0x26e07e806880db 0x190c086806d00d1 0x2e6127827d149e 0x19242d8854314d1)) (q (w 0x2bec0c186850b8e 0x3ae12782350e06 0x294c07581a90955 0xf402080b90306) (w 0x294a075c2af000e 0x3ac071800701fa 0x2e40c189d1000e 0x9d4137803d0082)))) (q (q (q (w 0x5c115803e81d7 0x10405c8279049e 0x29a432480eb007a 0x294c07587190352) (w 0x1c02080b90306 0xfe127827d007a 0x26d4497843508d1 0x60c12780070e0e)) (q (w 0x326a05cc16f02ea 0x208a075c07107ea 0x203c4088831072a 0x1c05c8b3d00ee) (w 0x5d40c182790456 0x3a9a05cc27d02de 0xf405c41198ab6 0x1a4446f40b9807e))) (q (q (w 0x37d4077814d91c2 0x1c3078481114e 0x9e401f80b903b3 0x50201fc24f007a) (w 0xb0407180b981de 0x8dc38289f5174e 0x20fa10fc00700ee 0x37d41a680ef086a)) (q (w 0x5bc0bb814703a6 0x1c5cf81db02ea 0x8d601f824f007a 0xa5c1a9c1771da9) (w 0xdae01f822b000e 0x5dc21a8df506e1 0x93c003843f02ea 0xf41b580170c8a)))))) (q (q (q (q (q (w 0x35f21b5c235007e 0x195c6268bbb0012 0xa5a1c5c00706ba 0xdac528838b0cae) (w 0x8d401f822b000e 0xa5c4488e7c807f 0x5a11ac2ab000e 0xa5c11a836b8c8a)) (q (w 0x214a11ac2ab000e 0x87c03b8259115e 0x217c5cd88d0843f 0xcba14bc00702de) (w 0x8d601f822b046a 0x120403b88af0299 0xe2e0bb8007114e 0x183c0ed821f03a5))) (q (q (w 0x87e0ba81770716 0x1acc2d983490f79 0x2d5c2be85c7021a 0x109c4d58ebb15e6) (w 0xb0458b830d0e36 0x3bc038808500ee 0x1a45278b9f115e 0x10452782f90b96)) (q (w 0xfc19782d1043e 0xfe11a803d04fa 0x8d64b6869312d1 0x5321cac07703a5) (w 0x1a6447b414d800e 0x1a5447c446f91d6 0x4d4071447b91d6 0x11ec16684fa826b)))) (q (q (q (w 0xbcc335852f0c26 0x34d419781bd05a2 0x1a423380410bee 0xc220deca4f0ca2) (w 0x1c2c38f86b716da 0x120603b830c88cf 0x1a400380a70269 0x1c2435a830d00ee)) (q (w 0x6f412782791392 0x190c0868069007a 0x1a444b54135949e 0xa2401841bd92da) (w 0x29fc10f848d029a 0xcbc0ba860f05a2 0xfc01e822b000e 0x3bc41f421f826a))) (q (q (w 0x12fe21183f28957 0x131e4b9869112e1 0x87c127827903b1 0x193a09ac03d026a) (w 0x1c5c5821106be 0x4d42828a070306 0x93c5488dc88423 0x326c07787070db2)) (q (w 0x210c00388cd02ee 0x291401e821102ea 0x4d45228bcf026a 0xe1c07587068423) (w 0x1a1c5908df91bae 0xc0c308824f0bd2 0x5d421181771622 0x283c0c1803d000e))))) (q (q (q (q (w 0x2c34383421f826a 0x5dc4218c9b01de 0xe1e00388cd02ea 0x19240718497082d) (w 0x16c42a0857b0692 0x37243098afb0b8e 0x1b6412786e1033e 0x210c0778df502c2)) (q (w 0x326c00388cd02ea 0x207c1fc8183123e 0x87c48d83870862 0x87e09a8211007a) (w 0x2a7404e839d00a9 0x2394651811701ba 0x38c00b849717d2 0x2194443891511f6))) (q (q (w 0x1b4c37082db115e 0x233407781610dc6 0x69c6e48649000e 0x37d436c825104aa) (w 0x210c40f8c9b01de 0x246c0ba816f02ee 0xf4003891f119a 0x2cda02ac1350306)) (q (w 0x2765888a0f0c92 0x112c3bb84211a39 0x4d40c18b8b0692 0x5c6eb84c90686) (w 0x2c441c8809d01c6 0x1540ba842302ee 0x60c0038211043e 0x18ec3434055826a)))) (q (q (q (w 0x17ac2f489d1068e 0x22204eca0f0306 0x165c1b086170a8a 0x1c4ed8689013a) (w 0x2bec5d8868881bb 0x29a40d4823b0e06 0x10401e80dd0423 0x1c09a818314a6)) (q (w 0x84206ec0551396 0x1c5298041007a 0x4d40c181c100ee 0x2f04655421180aa) (w 0x38c00b846f0512 0x294c34487910c92 0x1dc06e8211000e 0x15409a81830382))) (q (q (w 0x8466a4868681bb 0x3bc10fca0102b9 0x5c40b585cb125e 0x6fc237800714a6) (w 0x8ac13c8ebb0bd6 0x60c02a89cb01ba 0x1c5475f40dd826a 0x119c03b87a10382)) (q (w 0x294c14481a91afe 0x1e0c30d41bf800e 0x7065cb872b0882 0x70412ac64901c5) (w 0x294c14484dd13ae 0x372a0e0c0070306 0x189c2a783790776 0x15ac2d885b50c46))))))) (q (q (q (q (q (q (w 0x1e843da87d71d7e 0x6fc23380fd01f2 0x70453481a90a86 0x1c0c18a530512) (w 0x2b4c24641bf9396 0x8ac0df846f0383 0x374020803f007a 0x15602a81350306)) (q (w 0x37630a8ba50a15 0x9d419781e116a5 0xd862ce85b2837f 0x150c11d87ad0b61) (w 0xe7c4eb43878352 0x60c1b0c3610723 0xe1c5348ecf07f2 0x9d40df85c7010a))) (q (q (w 0x294c0208055007a 0x6fe00381350306 0x15401e83f906c1 0xd8609a81830082) (w 0x10401e838714d1 0x4d40c1800714a6 0x2bec1c885b2873b 0x185c12782370e06)) (q (w 0x10402a803d0b2e 0xe741b081350306 0x38c26e8e488723 0x93c30a8649013a) (w 0x1ecc3858783046e 0x1c1cf85b30f6a 0x10402a803d13ae 0xe440df81350306)))) (q (q (q (w 0x95204ec361073a 0x1a2426e84d50882 0x60c4eb839f000e 0x1f3c23743618082) (w 0x150c3428629091a 0xfc115836114d2 0x28fc0038a530082 0xf412782370e06)) (q (w 0x21404e85c704de 0xd8609a818300aa 0x2b4c3428d4913a1 0x2742e383610306) (w 0x15409a81bf010a 0xcbc0ba82fa813b 0x60c1b0c007037f 0x4d21c8c135013a))) (q (q (w 0x44442842118422 0x17dc09884b11cee 0x44602a81350306 0x24ec42382db0481) (w 0x444468893d1282 0x171c09a8183000e 0x23c476b83868223 0x44424688f31192)) (q (w 0x13743408a9102ea 0xf411580070422 0x156402a83d5007e 0x27409a85eb0b8e) (w 0x58c42841118722 0x4d40c185f71cee 0x2344436884682c7 0x1ad40ba816315f2))))) (q (q (q (q (w 0x8dc381870915f6 0xf5401e80071936 0x93c2e3809d00aa 0x307a0b1c11104f2) (w 0x23a440d839f00f6 0x9e4246816311e6 0x171c2f58111049e 0x4d401f803d0456)) (q (w 0x1ad41ff411180aa 0x93c64d82370e12 0x5bc320842b065e 0x60c01e885d0d0a) (w 0x2740bb805507aa 0x8ac01f81350382 0x21b414b41118222 0x1c246eb86b5024a))) (q (q (w 0x5d4003823b0db2 0x21b40a0802c824b 0x1c0c18468805b 0x37645e84135826a) (w 0x37341a48cf71516 0xf54003861707f2 0xb4401e8125033e 0x123401686e513e2)) (q (w 0xfc0c8832f03c2 0x5d413a80850456 0x44409a816f02ee 0x92016c055013a) (w 0x206412c89b5132e 0xf4115800711ba 0xc3a012c02d007e 0x1a6c4754055986e)))) (q (q (q (w 0x3bc0b0409d91ea 0x1c42f8175106a 0x23240ba84aa8223 0x1a4c47a4125800e) (w 0x5bc0a38d9f1b76 0x1a4c4b74135973e 0x1ad409a416392e6 0x8ec36c8709086a)) (q (w 0x2e7c0ed803d000e 0x1a4c49f4135805a 0x2c34d88948423 0x90635a8c508017) (w 0x8dc57082591711 0x297419742978476 0xe1e5288e0f0562 0x25a2036c28900d9))) (q (q (w 0x1b432189490d36 0xb4127803d013a 0xe46115803f00aa 0x1c622806d1381) (w 0xfc02a824f007a 0x8ac1c8864302ea 0x31146dd8110873b 0x8dc38486b502de)) (q (w 0xf40038643073a 0x8ac01f8055049e 0xe440bb839102ea 0x1cac120814080ab) (w 0x484713830901c6 0x9640364111800e 0x44443a88711022 0xb401e82890c86)))))) (q (q (q (q (q (w 0x5dc19782f905a2 0x37d2036c05502de 0xf440d8c53024a 0xdac0bb806d005a) (w 0x3bc500832680db 0xbe42e580950223 0x1b41b5809d005a 0x1560168055065e)) (q (w 0x36ea036c1211301 0x96439b41259302 0x25bc01e8177105a 0x1040ba8851005a) (w 0x514012405580aa 0x961158007167a 0x94120c16f10bd 0x1c016862f02ee))) (q (q (w 0xa24092402580aa 0x28c21f80ab016e 0x4960bb837080ab 0xc2439586b51d0a) (w 0xa24528803d016e 0xb4012843f0156 0x29440ba816f092a 0xfc1158007004a)) (q (w 0x190c11a4025805a 0x5dc1ca81350352 0x2e7c0ed87cb02ea 0x19a2012c02d004a) (w 0xb60cd81950332 0xf647a869311f1 0x38a201fc2111285 0x79c1608305054a)))) (q (q (q (w 0x2aa44fa812110ce 0x1b84371883f13f6 0x1a4c00b81a10352 0x9643838a6b014e) (w 0x26240718dd700ee 0x20dc407883510a6 0x20f4420884b0282 0x194401285ab000e)) (q (w 0x4d6307816f02ee 0x1534311888518a1 0x1a32108c2890aa6 0xf2193ca0309ba) (w 0x27d4162828901ca 0x3bc0d481610dc6 0x31121c8c395046a 0x32aa1cac00718a6))) (q (q (w 0x29c45a1439d85a2 0x105e4b489191056 0x10ae0d48c691c05 0x10ac6b680a9082d) (w 0xcbc29f824f07f2 0x5bc34386670cca 0x2bac003864501c6 0x326c012860f0722)) (q (w 0x2cd419740a982ee 0x179c340839d0ce2 0x2a428285391756 0x375c071822b1936) (w 0x9457580070c8a 0xe441b583950512 0x5dc3078643026a 0x82c0ee81068153))))) (q (q (q (q (w 0xcb4112827b1be2 0x8ac555860f02ee 0x280468b4107804a 0x2bac05484bd020e) (w 0x1c3228aab1bae 0xe54012816f0456 0x190c09a839106d6 0x32a054c1770c1e)) (q (w 0x3a414680db088e 0xa0c18240cb8242 0x32c46840db8632 0x79c46a88cb0346) (w 0x8e4464834d03da 0x8ac59e881904b2 0x190c46c40cb800e 0x27ec50480db0196))) (q (q (w 0x48437086e30dca 0x2cf41b588c91b76 0x2a446e81db10be 0x5bc0bb822b000e) (w 0x21da054c1350c1e 0x11042958daf180e 0x9e439b88a68197 0x41e0a687cb049e)) (q (w 0x229c09ac0ef1841 0x53412787cb04f2 0x1b8c4fa8e3083bb 0x3bc0ee822582c2) (w 0x11dc0bb88a700ee 0x296a0eec0a9029a 0x3bc3fc813505b6 0x2de421f80b706e2)))) (q (q (q (w 0xbf4012817702de 0x343c055427b8336 0x46c274843e851b 0xcbc54b841f05a2) (w 0x66c115827b051a 0x1a5c429427b804a 0x9ec42a8d0f051b 0x9ee0cd80a9004a)) (q (w 0x281c5648b311611 0x3c4c2ef86bb10ba 0x50434b801710a6 0x65c054822b10aa) (w 0x12d218cc0250336 0x31745d785971576 0x142450381191662 0x343413c885d069b))) (q (q (w 0x2a411585df0d76 0x9ec012819b032e 0x9ec115835303ba 0x5dc1a641dd83ba) (w 0x177c35d8d0d10ba 0x66c0cb80a90456 0xc3c018427b804a 0xe5c2b685bc869b)) (q (w 0x21b437289f107be 0x185430983f91486 0x53434880250bee 0xd321a9c0a908ee) (w 0x22bc0f2827d0512 0x53416d814d020e 0x41e1a980a908ee 0xd36119823103b1)))))))) (q (q (q (q (q (w 0x5340d481070379 0x9e471041078152 0xd4c1a6810686a7 0x8c40bb81d8820f) (w 0x335419741d98466 0xa242bd80310b72 0x290c3048ce90692 0x5342fb83f90c1a)) (q (w 0x14ac31f4231804a 0x27c4118853f1642 0xe2c15e81610dca 0x6a40de819f02de) (w 0x2a423b814d05b6 0x76401281070bc2 0xca2083c19b0d22 0x9440a786c90e62))) (q (q (w 0xc418880b30236 0x24340a6829b0512 0x1b8436e827d12c6 0x229c43c82bd02c2) (w 0x5ec0bb816f0716 0x13740a681a70342 0x1a4416d81d9020e 0x2a40ee814d08ee)) (q (w 0x32c31f40b384f6 0x28443248aaf0197 0x58437086e3147e 0x6f423b816f01de) (w 0x9ec0ee814d0352 0x7740ec80a90166 0xe5c4f940b384f6 0x5a083c5bd0b7e)))) (q (q (q (w 0x108454c414f8c92 0x19b43b78785092e 0x142407984410146 0x1a1c07189bb09ba) (w 0x8ac00383870c92 0x53c0558319032e 0x77421f81a913fe 0x2ce05480b30f96)) (q (w 0x2a405989831c1d 0x19c78941a7804a 0x766012822b0312 0x7640cc826f16f1) (w 0x69e0598025034e 0x9bc00382fb065d 0x69c3e580b31336 0x28fc06540b38152))) (q (q (w 0x5843718a110dc2 0x38c0b7814d01de 0x5dc4538077000e 0x38c2065c0a908ee) (w 0x58437189f50352 0x69e03b814d01de 0x32c0d386490379 0x11dc13a8177114e)) (q (w 0x32e05980a90f96 0x110416784dd1405 0x192407189bb0262 0x1c07781610dc2) (w 0x1dc0a78c8d0156 0x9405480b30196 0x7661468854834f 0x10fc0ec81a70249))))) (q (q (q (w 0x9405980cb191a 0x27dc4ba41258152 0x3bc0b082590dc6 0x5dc1b88077026a) (w 0x2a421f89ff0352 0x9d45bc4125824a 0x4940ec41a7832a 0x2a405980cb034e)) (q (w 0x3f407140a9804a 0x2a60ba80a88167 0x3aea065c1990199 0x1a5449a40cd84f2) (w 0x9bc60141259286 0xbdc17982b2834f 0xc341278c2083bb 0x26c054818304f2))) (q (q (w 0x1c32280e3065e 0x774321810d0352 0x1a40128663034e 0x1842118c0a90306) (w 0x9462f08419078a 0x11ac38c827d015d 0x7940cd83470136 0x35ac159824f071a)) (q (w 0x6a45a986130c22 0x19c40348643021a 0x2bac128800701c6 0x60c11881dd0c8a) (w 0x57c0250152 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,183),(5,8855446060664706367617),(6,1026919682631073939),(7,6641602578039987363855),(11,16980295867),(15,10847144907794660253719),(18,15704530991),(19,4381532852081048213366829793575056),(20,1139531664219070610),(22,138554573103233),(23,96768768532615),(24,1135043458022514746),(26,4868347825001033473641364408950831),(28,139102583742639),(30,1135039059976003642),(31,138554572283994),(32,128657893892202),(33,128103306305670),(42,74962256091017690671824910),(43,586846450401634976841080094856),(44,7896138809287613046923),(45,96768768655499),(46,41210936004202991580827477941558624273),(49,1053956125547126926),(50,16616688715103144019930474951534026758),(51,1139513522142937256),(52,138553498542134),(54,1292565532004139037),(55,130302598029450),(68,574474002033364376239985836209),(70,968388282986668167),(74,131956428775514),(77,1135030260057432087),(78,1080987068354535482),(81,1117024659453255708),(82,82215848109282772222312456),(83,157236001693710),(84,15100551215),(85,1117024661466521658),(87,75264524664631261081378863),(89,117659958435863),(91,9150666026735557943323),(92,1013428123859345431),(93,16617236399593237087901235419493253126),(99,2028471242300489109506482273075206),(101,138555109974145),(102,132506990534801),(104,12550594707),(105,98416425255046),(107,116011027546268),(109,1414162722144362522),(110,139104396083376),(113,14362787926),(114,6899546184568715526158),(117,936857583808274447),(118,9335174000420800823471),(120,62871779981883183280381977),(127,62871780148527365951406102),(128,968367938397724810),(129,1135043459364692046),(130,102816552427690),(131,584378731272890501937238499342),(132,13577312604388663763017),(133,16711598166),(134,1135033564968001638),(136,792683566156144665),(137,12617982821816877916185),(140,134702188298408),(146,138553498542170),(153,132505983983792),(154,2029358046731238055953),(155,1825580289944514897476308764278790),(158,75263934269716972233416833),(159,12483526811),(160,123709487775768),(161,12483518599),(163,1135039057962737692),(166,138555109154870),(167,16980435131),(172,1121528812594897041),(173,72846414716917036459466843),(174,19193348118),(175,19193348110),(176,19193315342),(177,1135039063197229162),(178,9335169525961721282732),(193,16980582641),(194,94018043199622),(195,98416089710726),(196,124806650757288),(198,14905419600110310195234),(199,99515601338502),(206,194620672491619),(209,2089335797133173826439968242941962),(211,132506923630765),(215,10846928735012546469894),(216,10847144907794660253702),(217,72846193360505497414140073),(218,792726452680319022),(220,106394769969718035602923600),(222,1135043460975304806),(223,9150598470543735128232),(224,9335137997462640672942),(225,1035927981128999046),(233,1135039057157431312),(236,1117024659184820248),(237,138554572283958),(238,9298280532614548127873),(245,13355951674954057474093),(250,10994520702001000833034),(251,10994736874783114616842),(252,14905446625006609326090),(259,1062978716488294539),(261,8707921672960638042284),(262,70730646913613845308473515),(263,1053937981860438154),(264,454896001648664601),(269,1116978477884383260),(271,792665973701427222),(274,792663773537288206),(275,76171182131347187381174413),(278,563016481123295261),(280,1121531013563949103),(282,1135039062928793702),(288,123707272380444),(296,1085496718383661261),(298,15503638614),(299,13577348635934796931113),(310,1139547061006008500),(315,1121528812259319953),(319,123617129694637805762052130),(322,1427416490872854581979107158318139087715090466),(323,14942159963120948363279),(327,11289668611578937106450),(328,8855504637148823773366),(330,12987084355170791555159),(331,747788327763868571996120236046),(332,100067639189650),(336,9298280533162357432348),(348,61149599567608196705159238151102537776),(355,576519582752784426),(356,1540331134025130054),(357,16174669881),(358,130304208887976),(366,2454419176951112886146214660423705),(368,8633913992243559088167),(370,9298217485518434066574),(371,131953878499355),(372,100065759412247),(373,74961665777190734366769202),(374,72846451646456524242100439),(375,1396163716932059174),(383,4549806655356813774617112663118893514687528970),(385,1085495068646301872),(387,316950433268979296791528030234),(390,1135030261064409104),(395,8412557569709464420508),(397,21270183498708504413061611276277768226),(399,27506309415035393538449430),(403,1032518460679797054227826008086),(413,14794739153262386675778),(414,626470203065373612714256285838),(418,123709488062488),(421,4722929491653046231119),(423,1540281106246066198),(427,932356183070220359),(428,12027664488512367419398),(429,12027736546106405347334),(430,1139544862251368625),(432,1117016414727045288),(433,1085496717980688557),(437,16980582587),(438,138554572284005),(439,1035945026109628550),(440,1117024658647949328),(450,42041865983705430846404300253389250712),(452,72846525437937515333279914),(455,128658498511049),(457,1008927822968979600),(460,4722852930459380867114),(464,113262180548635),(465,1558304301049856011),(466,12175256457150223441930),(467,12175328513094859710474),(468,9335137971074227364009),(469,4722848418062922276934),(470,132506722107567),(471,132506520920271),(472,121509860958346),(474,76171477306278366571520152),(478,1612416773058781282),(480,21269818405432119328085758242747334670),(485,1932092624492707862),(486,68727597793372),(487,9298244509318241452204),(488,1612355194636263459),(489,71032878224385271357874344),(494,1504246261309063238),(495,1504246261309063182),(496,1585335794821431325),(497,1504245711217672206),(498,15369773080),(499,1585329197751697425),(503,579393721486876025016562384936),(504,1540281106246066246),(511,157242646298638),(513,576514084792033297),(514,12322906976431257542670),(519,7600896307072453795862),(520,24830951459),(525,1026937277300465809),(526,1914056233065988110),(528,3547423),(530,67133275189388981916361330632406958114),(532,139104060350645),(534,123623216890473809235386382),(535,13651072556336153288754),(537,1008923428546789520),(540,1139544862251368620),(541,83564830089240),(543,136355549028406),(545,856757880895007686586643202067),(546,247614305056154502556540813318),(548,12470404365078758055954),(549,12618689922693643943958),(550,4612194957624229470234),(555,9298240006267967332527),(558,8855446079355061403737),(559,2351232),(561,14832787611),(562,1085492866602901675),(567,1117015865373499450),(568,127005808066583),(571,1135043455740813336),(573,1135030263882981434),(574,1540279456911474758),(575,1540279456911474710),(576,9298167898639639633935),(577,1540278906820018198),(582,1053945129088696492),(589,123314123386405014953541657),(592,1855545175393804336),(595,1892438),(596,76171219020335034714685615),(598,4722848401019082498074),(599,1026940026482163865),(603,1121521666105114777),(604,316949224343213723158590046230),(607,1085491219147604110),(608,1612345298024603689),(610,1585335794821455960),(611,1135043461243740266),(613,819754099772031030),(614,62266173752290751940788358),(618,1558296054712647754),(620,1558296054712582170),(621,1558295504352788506),(630,113259563843727),(633,810742502202245148),(635,123314123386407213708361757),(638,2028478672963555933725056765018140),(639,2515266406971510306941989988876316),(641,8486434621845811880075),(648,138553297805468),(649,299611716231630606407737557021),(650,74962293200719307437891782),(651,117269494288334069109948482),(652,1288082823701569558),(653,1135035757279961163),(654,7017961338679986557122570189225990),(655,3383424),(656,9150666047630171045977),(657,4612208498113751294043),(658,9298240003512141021240),(662,117578587792402862385053713),(664,1585337444088905816),(665,1585337444088905808),(666,8855139796093801996316),(667,132503299285145),(674,1917155),(675,8634008563437687357575),(676,1859799),(677,9150670557827942711496),(687,614091105937177056826095231183),(692,1612398074985766950),(697,70427603770432002836521102),(700,15235342503),(711,13282160193960348811304),(712,8633913992795529773222),(713,15053083657681976754216),(714,76171514199766513923522731),(719,27202970889757340920266758),(721,114856808354456190638047292),(722,1080992019110232232),(723,1117020816129196200),(731,123314123386405015691821122),(736,9335110973667195592874),(741,123155503915032),(742,124528694049330983248199697),(745,72846414644858892733243558),(748,891425031574052344718489354278),(749,307042076882487431396084695084),(750,11143121552821555945489),(753,4464634536726975152184),(758,262473513392659557448776220682),(759,85836869512945915763302412),(760,1080994218401956012),(761,1135037413930541228),(762,74961665921321318558793817),(764,199018853261347),(775,16712081633),(780,61479147827040502342054075154961858594),(790,927841588460568591),(791,1080987068086100022),(793,112443752373287389384572978),(796,1753174),(798,1139547607338950827),(799,138555109154906),(800,136355885252788),(811,1139547611030438069),(814,8892384605152250298575),(815,1507377),(820,9298239976027773534337),(827,111230510447940262788210768),(831,8634085150470546735193),(833,102816082509963),(837,563013732679901276),(838,414381199000559638),(839,3473536),(846,316942876781625930257130602525),(847,14351864145614343323654),(848,8486466158039661658246),(849,14499438098204019736582),(850,14647012050793696149510),(851,842269348928364668),(852,14942159955973048975366),(853,15089733908562725388294),(854,15089887040847405711394),(855,104580717400733504317603866),(856,14315123789751604543522),(858,3514655),(859,3547451),(860,4722830383870988599310),(861,139104396075228),(865,1058459725644046478),(867,3514641),(873,3449113),(874,3514649),(875,3547417),(878,3416349),(879,3383583),(883,13355924651156800397354),(884,68725987016733),(886,3539072),(888,3187043),(889,3187015),(890,70376529477682),(893,3186987),(894,123155570753564),(901,3547439),(903,3186995),(904,623996742093032377854448730280),(905,12766281923774676959310),(911,3547447),(912,10552672603039532548143),(913,8892371099300633370793),(914,3350841),(915,9335137998015014084814),(916,1080977166776803345),(918,13872496542762679066649),(924,8855085723208103837718),(925,3219787),(926,9335137998015416795336),(927,14647165200672710262850),(928,3318087),(929,16711630934),(930,14942313105852063088706),(931,623991300930593788370179031128),(932,27203930336646697224339496),(934,1085481319381712967),(936,262473514573395310948597170186),(937,1116972981198831736),(940,1135020362305347662),(941,10552546495649674813462),(943,3514703),(944,8892357563211104788655),(946,3187027),(948,1053941280395296874),(950,122407908650548009959440401),(952,1338782651207984607975840436797446),(953,1058448728514576435),(954,3514711),(958,7637758287067730985106),(959,102815746982031),(961,3514715),(963,544965794837250073),(966,132505983885488),(967,3023201),(968,130307833077937),(970,157236001693722),(974,3449191),(975,2535600816102142132265419658395682),(980,1558295504688332859),(981,1697889498870243350),(989,1116992771535577142),(991,414381198463688726),(993,76473413554704207276531883),(994,3481969),(995,68725987041368),(996,7895909108658951888924),(997,138555110064257),(1000,3449203),(1007,576509136654090295),(1009,9298240005718076661856),(1010,1135039059909247105),(1011,68725987041360),(1012,1080977166776877137),(1014,9150593950447942991962),(1015,15089733922307694616582),(1018,68727597662268),(1019,38688983926947801589170246),(1020,252231818252861462),(1022,563012083009781840),(1023,132502963200105),(1024,576529479565672540),(1025,3440768),(1026,14942272563556993163270),(1027,4722830403664949731407),(1028,623996742093032377856596467912),(1029,623996742093032377856596476104),(1030,544997684231733304),(1034,61149599567608198992587028488545640496),(1035,1058470170803470504),(1044,842243502821007382),(1052,1035927976699158551),(1085,1085463728873414798),(1088,819735405792378934),(1092,1053968771675086944),(1093,62128917250127),(1094,963869287847886934),(1098,1008905284121591904),(1101,34714767393885933500583382057903757640672481845282),(1107,1135043455203942416),(1109,1135006073687965820),(1111,252231819058159630),(1113,129205167055002),(1114,8855274878243026100282),(1115,8892380109248801398926),(1116,1085463729074946190),(1117,932356186829086859),(1118,8486322025257252274310),(1119,262466865186225991416331493382),(1120,896312544523829383),(1121,8276094666767776804783863443873858),(1122,563016481458970684),(1123,8633913992245169733770),(1127,10552551020138882097206),(1139,38690090862201561695051801),(1151,37480131907821365445066780),(1159,129758143275051),(1169,594281947732747471301391278134),(1171,24832032869),(1173,1053956125546889351),(1175,12483526683),(1177,6862891407545465495574),(1194,1288077326143430681),(1202,9298276004824792498293),(1214,576519583088328746),(1215,196819561537603),(1219,1360149213027319825),(1220,1135039057694302232),(1221,916151798998420677817390448690),(1222,9150621011629736509529),(1223,9150666047626010296409),(1224,157236270161942),(1225,783720353071489158),(1226,1085492868750647503),(1228,3449209),(1230,1008908577555570715),(1231,931005871429744064899861381174),(1233,72846193360509896199102668),(1234,1585337444088873040),(1235,68915671633582329186009230),(1236,126456320278555),(1237,132506722099345),(1238,1117024662808698958),(1239,70374851690515),(1241,128657693171867),(1243,70375254458448),(1244,1117024664687747178),(1245,136355549028442),(1246,3481959),(1247,576519583088295974),(1249,544999334170386520),(1250,8590147598),(1251,1058448728514674830),(1252,11142297321521979711530),(1253,1085490669324083278),(1254,3506304),(1255,6493907013966452818001),(1256,9150593965844059193473),(1257,1585329197751664657),(1258,414381199000289302),(1259,136354475286618),(1260,7600878292673944543258),(1262,72846340956976084891861126),(1263,1085491219280551951),(1265,1288082823433101326),(1268,1139543212648317130),(1269,1139513522478481561),(1270,68725986951197),(1271,3514721),(1272,3481935),(1274,3449143),(1276,38689205310399632647012378),(1277,3416379),(1278,562982392705556505),(1280,1292629854038450198),(1282,1040449725382910154),(1283,1139536065151606984),(1284,3481903),(1285,12766061198457352970266),(1286,1292563883072208918),(1288,3449175),(1290,96768432914478),(1291,1288079527045947421),(1292,2547999),(1293,265742617134997526),(1295,576493741612089370),(1296,8458685869593102957744518664175645),(1297,4722830383871055749134),(1298,11437526291494759424041),(1299,9150593984536427307062),(1300,3416445),(1301,297135834677144667480610062360),(1302,14315123807345938333762),(1304,2072805),(1305,102266795638811),(1306,1058448728581857446),(1307,9335137998013403193519),(1308,16174743727),(1309,1414163272303042586),(1310,117270416639030957860732957),(1311,3416411),(1312,968388282987126926),(1315,1135004421198839854),(1316,576509136654090262),(1317,508950193299996689),(1318,100061397278774),(1319,138555109933185),(1320,136355549806721),(1321,1117015865105063990),(1322,846849518089044367295929499720),(1323,128104447197230),(1324,396364600662237198),(1327,126450683011155),(1329,9187298300608306823336),(1330,13208413754460270542886),(1331,123155772080155),(1332,1117019166458519654),(1334,9150670557827942449320),(1335,59485062437019639940397353020015870024),(1336,1035930179346415643),(1337,8590114830),(1339,132505715417264),(1341,138553498763357),(1342,1139539913509134511),(1343,1116994424628682904),(1344,972895730300797011),(1345,1053956125546889354),(1346,76171219020309195453202601),(1347,968388282986643591),(1348,1711436585998450748),(1349,1035927975893524519),(1353,113812742193233),(1354,1135037413930401964),(1355,102816753819802),(1356,86447346507247450219020379),(1358,2028404386284037923462673126735878),(1359,563013732344275036),(1360,2170465435547780508135207559380998),(1361,13872528070708245995576),(1362,13208332681418425950255),(1363,4888642615820090189410923829395631),(1364,3416435),(1366,1053968769124950074),(1367,8053899350),(1368,1053968768856514614),(1369,1139522318705795242),(1370,1666400589724663858),(1371,12765583798204147130397),(1372,1085463728604979342),(1373,132506990485703),(1374,1396148323836420118),(1375,16174743721),(1377,576527279267176528),(1378,1058448728581857422),(1379,157235464552465),(1380,1884387),(1381,14020088509751603503133),(1382,129207784136843),(1383,136128400686889749762659555718424179056646),(1384,576493191587774490),(1385,16980517037),(1386,129207046324394),(1387,1139543212648317098),(1388,1010267275345448851108805279782),(1389,84668435587123),(1390,896344759624742164817232265290),(1391,111834936590338226538299408),(1392,8486322008206566809616),(1393,6899875013319594303622),(1394,8670987641421523443850),(1395,16710811702),(1396,1666385743700254775),(1397,2040035),(1399,594278926635913260167079264398),(1400,136355885293748),(1401,3481963),(1402,96218677321870),(1403,9150269686871960772624),(1405,3416427),(1406,117657945169943),(1408,188030850195478),(1409,8265105185716786823190),(1410,65977879126102),(1412,1085497268072218825),(1415,96768768434215),(1416,1085491220020134095),(1417,819708464468508697),(1420,13577366650333239574576),(1421,896344759624742151614636867626),(1423,1585333595798102089),(1424,1026944424662982860),(1425,1085497267669557417),(1427,8597119600884155211944),(1428,563016481123344475),(1429,1139543212648169641),(1430,1085491219147604166),(1431,576522881958805552),(1436,12322934001327489499150),(1437,819734300642893839),(1438,819750799357165583),(1442,68727597629496),(1443,70375254491224),(1444,576511335945879578),(1445,1288079527045980215),(1446,563003285842878538),(1447,2028466290842674116885172300431366),(1450,13356005721448725102666),(1452,4722911482202137485337),(1454,134702725243050),(1455,157234122432534),(1456,12765709902292852490266),(1458,262466865186225991416331452422),(1459,1139539913509298381),(1460,132502896558222),(1461,563012082338488349),(1462,767614100285683728870908674075),(1464,13577348635934797389872),(1466,576493191252230170),(1467,3408000),(1468,1139543212648333488),(1469,12550750355),(1470,15052993570294320398402),(1471,563013732679901244),(1472,576491542320398358),(1474,1058448728514699406),(1475,8486466158589753508040),(1476,8855473083357954695207),(1477,1053956675907190982),(1478,130307229155533),(1479,13208413754460270772294),(1480,101716369547318),(1481,16617317561419301641822431885672923142),(1482,72845455409661261185933454),(1483,11585037213481465954351),(1486,1558296054712582203),(1487,138554573062273),(1488,12987070839973862924305),(1489,7302553858654636807934968194465862),(1491,1396163716999209010),(1492,8633913996085943459883),(1494,157235464585233),(1497,123623216985055448723996682),(1498,12765709907790410670109),(1500,157787704016946),(1501,134702389682322),(1503,8855473062466562695215),(1504,1441849),(1505,563012083009585200),(1506,9297807593624872656977),(1507,8590147606),(1509,1950085030084952078),(1511,16175112400),(1515,1396217593270296598),(1516,114852675792873177769017395),(1518,9298240006267967611082),(1519,466993),(1521,792729753094414482),(1522,1026919682966675598),(1525,1058470169796796572),(1527,4237315833064222388369022851401518292576829506),(1528,132506722107537),(1530,70374045990929),(1532,2535581007851665260734022372622370),(1533,1396148323836420134),(1534,96768433111086),(1535,2068998919981883390543564107759622),(1538,14351864157160289263626),(1539,1558314196654506013),(1543,70376529608786),(1546,14027415695),(1547,7627077366491404415415201427030088),(1552,216198623187353617),(1553,70375254491216),(1554,14020088512500718198876),(1555,222108463186019),(1556,1139540460647653546),(1557,157233853972505),(1558,4103505916690493054526937070523963172245274690),(1559,1630361895557636173),(1561,13208413748962376736809),(1564,76171182131347189529133243),(1567,1085482423054205080),(1571,1085496717980852429),(1574,102816552485034),(1575,247605539200129040543652315146),(1576,1288061932712206361),(1578,1612416766616059942),(1581,247614002861602096447494873094),(1585,576487143736950822),(1586,1135043453593067613),(1587,563012083009732650),(1591,8486479672687237652682),(1592,29922832695026112912244742),(1593,3288653839),(1594,112443752373287389384835154),(1595,16174743725),(1597,8486511180284925698087),(1599,576514084724908058),(1600,4612194984015663063088),(1601,9298244509318241714379),(1603,1049453076279795854),(1604,9298244509316563935374),(1605,29059309594),(1607,10552618553244786483226),(1608,8486322025807343861928),(1609,1049465171377447046),(1611,576514084724989977),(1612,9187505472238546968718),(1613,113259361722383),(1614,247606446115881703097323814922),(1615,576493741612130330),(1616,70374046162966),(1623,1585329197751697487),(1624,163425616307353245215308726278),(1625,1026919682966675591),(1626,8265069156920304459798),(1627,837768498281513018),(1628,98967590600794),(1629,8412526042313250930856),(1630,842274847358926994),(1631,6899902037667010003090),(1632,842269349062525062),(1633,102816149790890),(1635,6862977020473640075402),(1636,139104865845428),(1638,916151800548483178192161341490),(1639,101716571013289),(1641,1139539913509134509),(1642,102816753819818),(1645,9150287705671201398812),(1646,1116976276981891161),(1648,1008908581582118970),(1649,5608458770086332391440),(1650,1035929631335964806),(1651,74962440806199844895621327),(1653,8744783635362990448843),(1654,138548934877277),(1655,1134986279055695888),(1656,126451018653786),(1658,1058470170803527855),(1660,1139542662825058485),(1661,623994626140594960057253593254),(1663,1053944579802652841),(1665,1121528814205984944),(1668,16711549097),(1670,139104597450987),(1674,85770497384462),(1675,157242646298646),(1678,1288131757673406486),(1679,139102986379445),(1680,871585959134056320822714302561),(1681,1288142755608256534),(1682,1117015867252736089),(1684,7896134288640320413774),(1686,12349464749),(1688,128104850071694),(1689,1053956125748215946),(1690,9298280541963685331113),(1691,10469466139),(1692,1085467577835462710),(1693,8855364996965891448886),(1694,1080987069696835665),(1695,927841582420713487),(1696,4746653355894328173782950527434919),(1698,70374851567638),(1699,1582191371073917348503010435743750),(1703,1612347497450889254),(1705,70374851321870),(1706,8744810635517526139046),(1707,12987084341976249262157),(1708,1135039055613829232),(1711,96768767614991),(1712,15772459214),(1714,16175112368),(1715,1896065476741087254),(1716,579425459516324627911827079302),(1719,247605237042488134778759692312),(1720,9298276032309361516649),(1722,1062978719843836079),(1723,70374851567630),(1724,9298240006267967209642),(1726,1053939631262097546),(1728,126453568815128),(1729,13355924648408021327914),(1730,10470252679),(1731,85772310077578),(1735,1058470169796755612),(1738,96768164479022),(1740,16711540905),(1741,111612980969628),(1746,15089733908563463725062),(1747,1000289707918863523600560095266),(1750,69521130654015936266649614),(1752,102816753828010),(1753,9335169525961721323692),(1757,157234122432526),(1758,71032730772026571004960902),(1761,1026919682631098536),(1763,86446092011554648097153052),(1764,8486430115490425069607),(1766,1504246261309030414),(1767,414381199336103958),(1768,1288131758479073302),(1769,102265051111451),(1771,117659959230487),(1772,8486186851289478258711),(1774,1035926881885814886),(1775,1425454),(1778,9150620988537844391975),(1779,1085495067438088337),(1780,62266173752288552179286150),(1781,1396163716999208998),(1783,9187505471139035340972),(1787,8597218666330316988586),(1791,11142090152090762821673),(1794,122408351372412926619615298),(1795,70370489188366),(1797,123315045737123898500644930),(1799,9150666023438097121409),(1800,932341891634348167),(1801,4722848400468722704410),(1803,1914089222441812010),(1804,508960090314432537),(1810,1135039061318180942),(1812,503638508511075218679651362702857299361826),(1814,896373164474025087224644976666),(1815,11812544665),(1817,132503299317935),(1821,576511335945920538),(1822,8412728728488490205391),(1823,391845606932799517),(1825,13872496542763753201720),(1826,1558314196654546973),(1829,1558295504688332826),(1830,932341341542989959),(1831,1117021358502240355),(1832,132503030800430),(1833,409875399813029917),(1835,8412526041763293757582),(1838,122407096840666035289022479),(1839,1116946039942357079),(1841,138550948364315),(1842,93469629595694),(1843,1135039612953878697),(1846,1414190210337841178),(1847,139104395993293),(1848,1080943082922696719),(1858,157233317101585),(1859,1134986277444886544),(1860,6899915549564464152711),(1862,131951865233435),(1863,1558296054712688666),(1869,1932092074401251350),(1870,117659958722583),(1872,70374583099418),(1873,12027736552154121953286),(1874,1288079524898250777),(1876,9297978721614217019446),(1878,166029410197518),(1881,594245071879327059109264850984),(1882,1135035756072149085),(1883,57495520299320238845096499909224529946),(1885,1085497266461343889),(1886,116010692018355),(1887,13208350699117684908079),(1893,7626800101776549144912080545464376),(1894,1139544862251368629),(1898,1080963428250927248),(1899,927843781712404495),(1902,12550791341),(1905,16711590064),(1908,1040445325121503367),(1911,136351925075995),(1912,117659959271447),(1913,9298275989428407902297),(1919,8892393606851329228952),(1923,9298240005716868702286),(1929,76473450479738993033724076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2485004 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x774057860d065d 0xc3213dc0a90306 0x185c5f8824f026a 0x156425b85cb04f6) (w 0x19c45758251015e 0x190c08681a9004a 0x60c034823103ba 0x197c61040af8152)) (q (w 0x4340d48171061a 0x38c04d80690c86 0x60c0ee80070c8a 0x44409241358152) (w 0x8ac23d820b0c16 0x4960548069004a 0xcbc07282790901 0x2a40868069024a))) (q (q (w 0x26c09a80a90b96 0x2bc3228aeb01c6 0x60c00381dd0c86 0x19ac63b809b8152) (w 0x26e012809b034e 0x1b8407e8441064d 0x39607180af9696 0x2e7c3228017013a)) (q (w 0x1c054809b0c5e 0x26e04d80a9012a 0xf1c39e856d13d1 0x28c4686846d068e) (w 0x293c52885df0d12 0x49601280a90136 0x27c411b890f07bd 0x93c3eb87d30e16)))) (q (q (q (w 0x272c0428b0907f2 0x11b4092859719ce 0x177c5188b790d12 0x294452780251a1a) (w 0x11ba09ac0a90136 0x294c3118289029e 0x293c6868629000e 0x2a404d8a51004a)) (q (w 0x15040834135826a 0xfe44e58085026a 0x4942cb8b0919ce 0x2de4686824f08da) (w 0x293c2ef8a310d12 0x2a404d8a51004a 0x46c26c89d6820f 0x82c3818311147e))) (q (q (w 0x9bc13a89c90232 0x2de468684dd049e 0x294c1158a310d12 0x41c53485df000e) (w 0x27a41cb8ad703ca 0x2a404d8a4f14a2 0x960838ac9004a 0x377c528826901b9)) (q (w 0xc7c237409b804a 0x38c00b8d2501e6 0x19242e5800714a6 0x14dc51c82d113ae) (w 0x946ef85eb13a2 0x3552054c09b14a2 0x946ef80071a82 0xbc0198486820f))))) (q (q (q (q (w 0x377c13480070386 0x1c40af402f804a 0x10840178b690067 0x4cc2a185b10f6a) (w 0xc44343811b08c6 0x32440f281070072 0x38cc15880a914d2 0x10451c800713a2)) (q (w 0x377c1348d6516f2 0x26c2f585c7004a 0xfa421940a994a2 0x34475e848713ba) (w 0xe4c65e8311000a 0xe451c80070266 0x377c13486170162 0x2b8c0bc40d1804a))) (q (q (w 0x10cc13e8e110622 0x1a1c31486410c46 0x16c43d787d101a2 0xe140588a690a86) (w 0x75430b81e5134e 0xea435381e1199e 0x26c2e380a90326 0x28e46b28b790082)) (q (w 0x377c0038a5104d2 0x3a2204dc673004a 0xa44211809709da 0x2bc451a83430a7e) (w 0x1c4d3805b0c82 0x28c4344816f02ee 0x1a1c158836103aa 0x946ef832f0136)))) (q (q (q (w 0x794038805480b7 0xea40ea8ccf0496 0x377c0b7832f06c2 0x347c02d809b004a) (w 0xe3c6f44055865e 0x169c017805f1b0a 0x192406b8a9719aa 0x946ef81e10072)) (q (w 0x15c4083402f8556 0x78465d802f0ba6 0x35945bc86170c2a 0x5d453f816f02ee) (w 0x14ec29c832f000e 0x26c02a80251bbe 0xb0414480aa805f 0x26ec75286e313ea))) (q (q (w 0xcbc168816f0146 0x10fc0ba81d901de 0x9b202dc09b005e 0xc3c1028cf90be2) (w 0x27d4160827d00b6 0x26ec0778ea50dc6 0xbc21f81d90146 0x29fc02a85010a0a)) (q (w 0xcbc168817502de 0x26c0128ddf000e 0xcf402e89ac805f 0x26e45ae823f047a) (w 0x149c5648a7d06ba 0xe4324826706e2 0x10fc077816f0146 0x98c707817503b2)))))) (q (q (q (q (q (w 0xbc134809b04be 0x26ea02ac0251bbe 0x2aa43118b05015e 0x2dc5af87870dc2) (w 0x28c314828901de 0x10fc0b7835d1372 0x154055817503b2 0x946ef802f04d2)) (q (w 0x17bc3b6405b8136 0x171c2b080470c06 0x6342df8e290bda 0x79410b8541038e) (w 0x188c31282c50582 0x27d43e283091476 0x25d436e89fb1552 0x1b8c372890b114a))) (q (q (w 0x2dc5af87870dc2 0xa24051821101de 0x93c339862902de 0xa6c1338371087e) (w 0x98c707817503b2 0x154055809b04be 0x946ef802f04d2 0x2b5202ec05b0b56)) (q (w 0x2bc18480e303ca 0xe5c4fd80070512 0x3bc5af87bf0dc2 0x76402d84dd087e) (w 0x1424051812702ea 0x26ec02a80ab0d0e 0xbc134809b00ba 0x2aba017c0251bbe)))) (q (q (q (w 0x28842a185ad1c96 0x194410886ad0fba 0x28ec18e80db147e 0x1b844fd830902fa) (w 0xb1455e81c70246 0xbf468b86e313ea 0x28aa02ac289028a 0x5f40e380551096)) (q (w 0x36c55e82c5063a 0x27ec4fa8a3b0612 0x194468b86e10dc6 0xa2417e81450246) (w 0x16e05c8afc80ab 0x32da02ec1830cad 0x19cc02a805d00ce 0x5d402d825f1b32))) (q (q (w 0x1560128ddf005e 0x366402e816f09e5 0x1540128ddf005e 0x1560128ddf04be) (w 0x366400386570995 0x377c017818304be 0x195c3b4405d804a 0x97c6cc805d00aa)) (q (w 0xbc0c180251bbe 0x366432b800a80ab 0x1540128ddf04be 0x272005c02f0306) (w 0x946ef811101da 0x172c00381830c5e 0x2c017832f05f2 0x32dc31e824680ab))))) (q (q (q (q (w 0x37443fc8a01033e 0xbcc1688d9900b6 0xcbc0768dd305f2 0x1540b7802f000e) (w 0x1560128ddf0016 0x154265863d14c5 0x1c005832f05e6 0xbc0128ddf1b32)) (q (w 0x211c5008c508017 0x234443482e911d2 0x1c12f80ed000e 0x5bc01781750016) (w 0x366465c80251bbe 0xbc0c186570016 0x2c04a80251bbe 0x37ba005c02f0306))) (q (q (w 0x946ef802f065a 0x39465b40559462 0x19c2658cb90c8a 0xbc0128ddf1b32) (w 0x37c0a5405d800e 0x102c2f68749008e 0xc2451d8603042e 0xb5c36e89fb0f8a)) (q (w 0x255471f86e10dca 0x211c4348adb1a6e 0x23a449b893f1046 0x99c12785ab1266) (w 0x60c0128ddf065e 0x11e09f800b005e 0x11c4688dcf1191 0x19c42be85a506e6)))) (q (q (q (w 0x190c07180171bae 0x5d4322816f0a72 0x60c0128ddf1b32 0x1a142e38007005e) (w 0x18ba023c68709ba 0x60c04a800701ca 0x191400b809d005e 0x17414d8637008e)) (q (w 0xbe02a802f0306 0x54c05683c700d5 0x8a410385c30d12 0x97c0ff85e70492) (w 0x946ef800b005e 0xbe32280b28017 0x2afa023ca0d02c1 0x53402d803117ae))) (q (q (w 0x2c3e58a4f02ea 0xb1202ac6e313ea 0x67c01584cd0ee6 0x33ec1818ac5040a) (w 0x1b8c4fa8191076a 0x1f2c134817500b6 0x5dc0a680251bbe 0x1760058a4f00aa)) (q (w 0x15f4371879d1a9d 0x37dc10284c7037a 0x946ef800704d2 0x1f2c02e859900aa) (w 0x360c31f405f8016 0xe7c31f40678016 0x19c2b183e300d7 0x27c43708afb00be))))))) (q (q (q (q (q (q (w 0x34c403881bd0dca 0x37dc10284c703ca 0x1c3e582690b32 0x1540128ddf00ba) (w 0x19745c6405f8016 0x20244058b8700cf 0x17c08184231646 0x16842cc8df7040a)) (q (w 0x293c003805500ba 0x377c00587cb04d2 0x16c0b04055804a 0x108c181857300e2) (w 0x293c0ba814d000e 0x377c00587cb04d2 0x2b1a02ec055004a 0x5340bb88a700b6))) (q (q (w 0x40c02a8a4f02ea 0x2e5202ac00b00ba 0x1c403c81030846 0x1f2c1348a4f000e) (w 0x1760128ddf0016 0x29640718ceb1409 0x6c437c874106b6 0x72401d80370aba)) (q (w 0x122453b81170b4e 0x11dc02a80cb000e 0x3bfc18184230da6 0x1f2c134816f0206) (w 0x27d416180251bbe 0x229c02e81610dc6 0x534527805b02ee 0x2c9c1f640378016)))) (q (q (q (w 0xdc29f85f30b76 0x154161819f048e 0x1740b086e313ea 0x53402d8177114e) (w 0xc0c211816f1dfe 0x377c3e58269149e 0xde0058103004a 0xee54a83c91659)) (q (w 0x9a40cb8bc1006d 0x2c0128ddf0f96 0x377c3e5826906c2 0x2c5278055004a) (w 0xb4455e8030806f 0x1b8c4fa80319472 0x5dc453805d02c2 0x1f2c0a68a4f00b6))) (q (q (w 0x1560128ddf0016 0x814263806b0b65 0x67c12381e500aa 0x171c51c82d10586) (w 0x946ef87cb04d2 0x1b8c4fa86e115f6 0x5dc453805d02c2 0x2c0a68a4f00b6)) (q (w 0x101431f4055806e 0x1b944f88205098e 0x18541fc805d02c2 0x377c3e5826900aa) (w 0x16c0bb88a7004a 0xdc005814d149e 0x58437189f50062 0x946ef87cb00ba))))) (q (q (q (q (w 0x293c02d8177114e 0xb0a018c00b029a 0x91c01bc19f0596 0x58437189f50062) (w 0x16c0bb88a700ba 0x1f2c134814d149e 0x5d40128ddf0016 0x36f2018c00b149e)) (q (w 0x185c69a80b115d6 0x2c0038df71922 0x924123802b0062 0x190c0128ddf04d2) (w 0x191409e402b8062 0x67c038822480ab 0x5d402d82470492 0x76c5cf80251bbe))) (q (q (w 0x76a02ec00b0056 0x17e005802b1436 0xc202ac0550079 0x5bc5cf406b8c86) (w 0xfa04ac02b0016 0xf44fe874701e2 0x38c4c4813d0a7a 0x1c24484b30986)) (q (w 0x51c0ed8b9f0062 0x377c02e8267012a 0x1ac005802b004a 0xa245dc8b5e807f) (w 0x58c01e80fd0a86 0x18a46bc8b5d01c6 0xc400386710c8a 0x97c33487e503b6)))) (q (q (q (w 0x946ef805d04c6 0xac11a8095028e 0xfc0358ac90016 0x38942888e3c807b) (w 0x1f7431985631496 0x2aa451d831d0d5a 0x5ec0d28a4713f6 0x48402f89fd0dc2)) (q (w 0xc4328828916be 0x99c0e9802d06da 0x2540a386690536 0x169419f803f046a) (w 0x97c0358263007a 0x26240128ddf00ba 0xac0ed8b9f00b6 0x1c0ba80550016))) (q (q (w 0x377c0058b9f0062 0x2d7a015c02b004a 0xac0f2828900da 0x5bc150800700aa) (w 0xc45cf817500b6 0x2c0ed80251bbe 0x6940d68a9c805b 0x353c0cf8cc6807b)) (q (w 0x1c6c45789bd00e2 0x11ec0fe8abd0512 0xb440ff804103f6 0x340c08686130afa) (w 0x172c07782690446 0x377c0158a3905f2 0xc43078069004a 0xcba015c02d0016)))))) (q (q (q (q (q (w 0x9a4005802b03ba 0xb430780251bbe 0x9622f800b8062 0x794102897d12e1) (w 0x24c1fb839712d6 0x24aa015c00b06ce 0x25d2016c09306ce 0x35d42e3860d165e)) (q (w 0x2f8c1278549005a 0xfd41fc80050056 0x50c00583670126 0x9601287948057) (w 0x1b8a016cea111bd 0xd2407e87951ace 0x24c44a083f711be 0x1924048806100b2))) (q (q (w 0xc608d8ee90ea6 0x2c08d80070059 0x26fc67a8970805b 0x22ec0cf83491592) (w 0x25ac0488061049a 0xb4498403f8016 0xc401f87530056 0x2f62015c31316f6)) (q (w 0x147c50f8b490fe6 0x2fe2016c4ef0016 0x2144e2403185b2 0x2c650403f8016) (w 0x15600589cc8083 0x1aba02cc00b14e5 0x2c5fa405d8f2a 0x18610d887480bf)))) (q (q (q (w 0x2c220862b181d 0x13ac2ea880080d3 0x4ac221406b8016 0x2b8403d8dc880db) (w 0x210c752891080f7 0x273435a808510ca 0x1c0b581711a7e 0x2692048c00b1936)) (q (w 0x2c29840958016 0x27600586608137 0x196a051c00b0cb1 0x2c30240a98016) (w 0x2b600585fe8157 0x1802057c00b0cf1 0x2c33d40b18016 0x2de00585328167))) (q (q (w 0x181a05cc00b0cf9 0x2c55140cb8016 0x35e0058b4681a3 0x27e206fc00b1701) (w 0x2c3ef40e58016 0x3c600587f681db 0x305a081c00b0a3d 0x2c37641078016)) (q (w 0x4460058802821b 0x1a3a08cc00b16ed 0x2c5ba41258016 0x4ce0058bc6824f) (w 0x26da09ac00b100d 0x2c4df413d8016 0x50e0058c0e827f 0x287a0a3c00b1845))))) (q (q (q (q (w 0x2c631414b8016 0x54e0058a22829b 0x31fa0b1c00b17dd 0x2c64b41a78016) (w 0x71e0058eca837b 0x34520e4c00b193d 0x2c69041d38016 0x7660058d4483ab)) (q (w 0x103a0edc00b0d71 0x2c6ab41dd8016 0x7fe0058e3a83fb 0xd2a103c00b15a1) (w 0x2c6a9420b8016 0x86e00584b88423 0xe62112c00b058d 0x2c34e42298016))) (q (q (w 0x8d600582948463 0x2922128c00b1c0d 0x2c0dc426d8016 0x9be0058cb48373) (w 0x276213dc00b0de9 0x2c414428d8016 0xa560058e128523 0xbaa150c00b16b1)) (q (w 0x2c6bb42b18016 0xb1e00587ec8567 0x239a167c00b1185 0x2c40a42eb8016) (w 0xbde005867685e7 0xf0217dc00b0959 0x2c201430d8016 0xc1e00583068633)))) (q (q (q (w 0x3fa18fc00b1605 0x2c4d740ff8016 0xca60058ac2864f 0xeaa142c00b0509) (w 0x2c18d433f8016 0x2e00585cc8637 0x2a121a5c9f50221 0x3bcc4a8434d8322)) (q (w 0xd2e1a582c486a7 0xd7609285431c2d 0x16c21b0c9191236 0x494579822919e2) (w 0xdb672f89348453 0x23c2177c28905dd 0x16a1b8c8f3027e 0x15fc6a7437382ea))) (q (q (w 0xe1e3ba8054870b 0x23221c5c0711525 0xe3647988f11d7e 0x23d4475888b11c9) (w 0xa561448294871f 0xd3a1c8c463090d 0x1347254387870e 0xe564f881248727)) (q (w 0x188a1cccce1028d 0x1dc0a942b7856e 0xea60d4814c873b 0xeae0c881fb1921) (w 0x51c3e284dd05ed 0x7c15f42f7824a 0xacc468401f8582 0x1e9c08343b59192)))))))) (q (q (q (q (q (q (q (w 0x232c46a8e050f76 0x7941ae410791be 0xf1675488d28783 0x234a1e4c7d10221) (w 0x34a448943e38392 0x100e671882487d3 0x152207cc65129d 0xaac19744179d36)) (q (w 0x2af414888ee8557 0x1c7c17c884d01e6 0x235c32280e3021a 0x155c33882d10c8e) (w 0xe1c49c42918ab6 0x1224261884d01e6 0x191c07188d70522 0x5a443742918c8a))) (q (q (w 0x1104175884d180e 0x22ac49c829112c2 0x66c08c8a3f12ca 0xbae1488199032a) (w 0x377472182db07c9 0x266417589290c92 0x6540cd89650222 0xa4614889610332)) (q (w 0xa46148800711ad 0x256449c800f0809 0x245c09289f11ac2 0x184421883af07f2) (w 0x6540cd829112ba 0x28c42ac85570332 0xa462e4835c801f 0x205c1cb8b4d1271)))) (q (q (q (w 0x22ac00789470aaa 0x6640ca819b1462 0x251c3f3893885d7 0xebe51888ab001e) (w 0xf960ca819b0332 0xe5c2008b87122d 0xbac4ac854316aa 0x3c4a3834112ba)) (q (w 0x2bec4468ddd1156 0x6540cd8a310232 0xfe45e783f90332 0xbae321864507ca) (w 0x2a2454f82a50061 0x28a429484991c86 0x44408c89c31332 0x22ac481889712ca))) (q (q (w 0x66c0cc81951462 0x2f3c4ae840d12c2 0x3774007894707f2 0xbac0cd8199032a) (w 0x17d43e389388063 0x3c4a380310c92 0x6640ca8a311156 0x1c46b82eb0336)) (q (w 0x66c0ca8199075e 0xc612c839c801f 0x6564128e87016d 0x4ca0ccc62b0435) (w 0x1e3c5d0419b925e 0x4fa10dc4131632 0x1ad468e42eb8352 0x1ec5e5434180aa))))) (q (q (q (q (w 0xd1a03dc14d021a 0x3c5034347801e 0xebe00784ae873b 0x321f2c00f1641) (w 0x3c659400d801e 0x107e00789948833 0x370a215c00f17c9 0x3c2af4431801e)) (q (w 0x10d600784648867 0xc5a21fc00f1cad 0x3c6f74317801e 0x106e007841a8887) (w 0x6ca223c00f0f85 0x3c64c41b3801e 0xbb600782ec88bf 0x38f2232c00f0ec1))) (q (q (w 0x3c5bc4467801e 0x3e00789a288d3 0x24d201ec03d0585 0x19244c6415b82b6) (w 0x27d4096803c88d7 0x23ac08880df0266 0x251448089490756 0x11a01ec21311a6)) (q (w 0x22e41238071033e 0x2124077803d0b2a 0x234c168844305f2 0x28e40c18269000e) (w 0x1fe40988934807b 0x21240778591033e 0x23ac67f88950a6e 0x2b4c51c82d104d2)))) (q (q (q (w 0xe2023c00711a6 0x11be02380398c92 0x56e237815b12a1 0x67c42480ef0331) (w 0x22542c8857d0a6e 0x253c00388d3079e 0xd344a882d1007a 0x56c51c826908de)) (q (w 0xc8409083e28333 0x66453f816710d6 0x11bc4a8815b11d6 0x56e51c8007007a) (w 0x29b464882230e21 0x9a40038cff008e 0x11e0ad8a39007a 0xf020ccc34d0e21))) (q (q (w 0x66406e8cc30b8e 0x56c4a480470756 0x252c134803d1472 0x110c6d9403d800e) (w 0x56e3158e42808f 0x11c4a881111332 0xf44a68443129e 0xeac19682d11292)) (q (w 0xcbc023c007065a 0x19c43228c6e865b 0x14c64e8b7f0c52 0x160c56e8291072e) (w 0xfe469e894f0afa 0x1f8c5e18b710162 0x252417e894512a2 0x2bec08187c10536)))))) (q (q (q (q (q (w 0xd364a5894d0232 0x22241c282b71c85 0xdac21c894f0c52 0x26643ce87d1069a) (w 0x98c13388950222 0x11c696832d049e 0xf44a688d30456 0x11e00389491296)) (q (w 0x59c26884710265 0x634192886b09fa 0x1d1437c801f0502 0x251448088930772) (w 0x4444fa855d0456 0x31c200fc00711a6 0x3e407a8281025e 0xb0c15f815f126a))) (q (q (w 0x91c124819f00e2 0x2d542d981e5042e 0xe0422c858d003e 0xf344628b450152) (w 0x266402a86b50c56 0x46457d811113ea 0xb444a6800711a6 0x3bc02c401f865e)) (q (w 0xbe422f884900e2 0x234c197801f129e 0x2544023894b000e 0x22200fc03d0fc6) (w 0x1d422284170692 0x3f43ca80a70092 0x102c2a2864901c6 0x34f42be83f906fa)))) (q (q (q (w 0x99c0588bc3104a 0x1ad43e0801f049e 0x251444980550206 0x252c4a6800711a6) (w 0xf43f18951008e 0x83200fc0470072 0x6c4696824d0aba 0xb1416882d7033e)) (q (w 0x27d41158289157a 0x1d6c48980710222 0x15435a81671092 0x209403a86a30dee) (w 0x164090886b02d6 0x4b409489011126 0x234c07180fd0266 0xe600f88eb000e))) (q (q (w 0x6c4358854303d5 0x2af416282d705a6 0x1d435186f70512 0x5ac42488250a5a) (w 0x4b4094886b02ce 0x224c099805916be 0x1c46989451202 0x27d402a86b511d6)) (q (w 0x253408c8afb0222 0x109431940479296 0x724444844d063a 0x2514449828901b6) (w 0x1aa43ec894911d6 0x36ec0398649180a 0x5c443588250242 0x3d4077884902ce))))) (q (q (q (q (w 0x1f4435b804701f2 0x44408686b50f3a 0x234c480889300aa 0x8ac475894d000e) (w 0x7e01c803d003e 0xefc08a8acf022d 0xf632488fc8073 0xf2419a833715d1)) (q (w 0x22607e8416808f 0xf601e83350662 0x8146ba83890759 0x2b2415a804711c6) (w 0x11c47141eb807a 0x23ec1ca83dc808f 0xcc46ba860d154e 0x11c1fc8ac90666))) (q (q (w 0x11e01e82b503d6 0x15ac0f5c9bd0249 0xcc402388b10352 0x11e01e8905066e) (w 0x184a106c6451601 0x16bc2be85c704d2 0x4943ce8af30aca 0xcdc19983310222)) (q (w 0xf44828047120e 0xad417588b0856b 0xf44828047120e 0xaf410640478662) (w 0x2e3c2b586271216 0x444508879d0fa2 0x242419a83370662 0xf601e8905008e)))) (q (q (q (w 0x11e01e864b1195 0x83601e864d1195 0x1e7423e865512fd 0x1540a181110eea) (w 0x83447e86471216 0xcdc1988047120a 0xf601e88cb066a 0x57a023c1cb035d)) (q (w 0x4ca0d7c07f025e 0x2a020e5c84901de 0x8362b286270692 0xad64e38b850385) (w 0x35a15bc4270119 0x6441e942d38946 0xbae063847e85af 0x1f1c06b8bc512ed))) (q (q (w 0xbe6081878b012a 0x6e422e84130805 0x6e6081878b05f2 0x38a192c62b0a45) (w 0xcb61a4836501da 0xf401f804f1809 0x58472e815c8663 0x745ff4333807a)) (q (w 0x105c24780490256 0x11041c380590266 0x13041604335807a 0x8646588c4f01f2) (w 0x187426982250b5e 0x27d408c8afb0a86 0x4ac09781110f3a 0xddc0514337807a))))))) (q (q (q (q (q (q (w 0x9a1a6c5850aca 0x1c9c35d4027886e 0xe561048ad686cb 0x145a1d6c4930129) (w 0x1ad41fe81af180a 0xf402a813d01ae 0x145c1bb833e8783 0x49a1e4c03d0a52)) (q (w 0x99430b43d383ca 0xb0450c815c84cb 0x9b41ec813c87c7 0x100e2a1896e87b3) (w 0xdcc0b78e8d0265 0x109400388dc884b 0x6bc0398414884b 0x145c39f8c050ec6))) (q (q (w 0x2a8220ac03d09be 0xf43524437807a 0x601e8000889b 0x1aaa22ec03d0d51) (w 0xf45d9445f807a 0x11de01e8c2c88df 0xcea23dc03d09fd 0xf43a2433b807a)) (q (w 0x120601e8a2c88fb 0x1a7a24ac03d16f9 0xf435144ab807a 0x12be01e8bf8895b) (w 0x2012258c03d0f3d 0xf43f744b3807a 0x12de01e8cb0896b 0x1920d1c03d0345)))) (q (q (q (w 0xf444d4065807a 0x12f601e8da48973 0xbfa261c03d1c15 0xf414342ff807a) (w 0x131e01e8c04850f 0x13da264c03d0bb5 0xf409b44cd807a 0x58e01e8162826f)) (q (w 0x126a26bc03d0a25 0xf405d449b807a 0x10b601e842c8177 0x8c2274c03d0b6d) (w 0xf46a34231807a 0xb7601e82dc89d7 0xc32167c03d059d 0xf43b8430d807a))) (q (q (w 0xa1601e828489db 0x2e4a279c03d0a2d 0xf418d44f7807a 0xe601e80388637) (w 0x233a01ec0071a71 0x17dc15c44fb800e 0x77617e81dc8573 0x206227ec08108bd)) (q (w 0x13fe46e88d307ce 0x16201ac0351bbd 0xa5440d450181fa 0x57c7428b3d105a) (w 0x14166ef80550d6a 0xa2c283c4ab0901 0x12da068c2c101a2 0xe7c6c185af0432))))) (q (q (q (q (w 0x7ae0f58d4e8433 0x37c02a861d0795 0xa8616d80f30542 0xf2e1ba83bf018d) (w 0xeb406b8049003a 0x40c3c589e30f2a 0x1dd4079847f0d6a 0xf6402c40f380aa)) (q (w 0xf6626386b0875b 0xdfc00984e10175 0x45c08a809b012a 0x12438e86d513de) (w 0x3bc45782c107c6 0x4c09780388177 0x5744f1809b012a 0x1b5435a89ef022e))) (q (q (w 0x1874072401381de 0x12ac19d812f09c2 0x118407086cd0d9e 0x4541c18015017a) (w 0x34200ac2a3022e 0x4bc00d84e106fa 0x5744f1809b012a 0x1b4436b86df0f26)) (q (w 0x1cb404e82c3002a 0x2ec00987eb0e3a 0x210a009c4a301de 0x1ac200ac91f05b6) (w 0xa141ae40398956 0x123c2458b4e813b 0x4d4220806d01e2 0x1e0c3ba86b506a2)))) (q (q (q (w 0x127c283406d80aa 0x2dc1db804d087a 0x57c5ce8ab70136 0x139435a878313de) (w 0xb440cf82be8177 0xc240f2832f048e 0x2f6144871d0e56 0xfec1ef83b9028d)) (q (w 0x1472068c0550ebe 0x57c20a815f0106 0x12ac27940e18266 0xf741ef801d06ee) (w 0x3960d7812b09a2 0x3c6240849901ad 0x131c1e084990901 0x45602a86b5035e))) (q (q (w 0xfec1fe840101c1 0x38602a87830d6a 0x1ac208bc1411091 0x7b431184ab0aa6) (w 0x31c40be828903ce 0x506143818c826b 0x1d2a123cc7b0695 0x18443c4285895a)) (q (w 0xb0619187f480c3 0x377a184ca250c31 0x23c6ef4245848a 0x9ae1358dde8677) (w 0x1ac437f8a2503ed 0x12c18e84c708ba 0x3d410381c901b6 0x14646dd812101f2)))))) (q (q (q (q (q (w 0xb64054434b8512 0x12640b183ef0962 0x27b456584f9093e 0x255c44e862b0dd2) (w 0xb0408187f30fc2 0x59c43942c189f2 0x236c4b982c106a3 0xcba160c971000e)) (q (w 0x88c4f58165086a 0xdfe0038cc9189a 0x2c6ef826912dd 0x5c4127882d0bba) (w 0x23cc1bf82f1065e 0x22740b388730696 0x1c2c00388db12ae 0x43435b871f0842))) (q (q (w 0x1914160810312e2 0x275409183508017 0x236c07e80171d6a 0x24b449e8441000e) (w 0x13941a842c18016 0x110416088f30d1a 0x2c49680fd127a 0xb12005c00711b6)) (q (w 0x16438f807105c2 0x3cc07642c1821a 0x214446d8957113a 0x191433f8007125a) (w 0x1d42076c5270016 0x4c49e40f3825e 0x236c16d8957113a 0x21440768971000e)))) (q (q (q (w 0x139406b42e18016 0x3b44b884a3127a 0x2e005885105c2 0x4fa076c12b0265) (w 0x892170c01b003a 0x37fa1a5c04f00a2 0x3b746ef4351839a 0x7ee0fd8dde86ff)) (q (w 0x377a1c1c0790e25 0x1f1c42b43b79166 0x1241df82ea87bb 0x35c3ba8375003a) (w 0x154136813300b2 0x223c49b831f126a 0x221c1e542eb870e 0xeb406b813d122a))) (q (q (w 0x4cc02c8049003a 0x9b402a877508fe 0x7600e84ea863f 0xdd452a86f309e5) (w 0x35c09e877507e2 0x97c16b437580aa 0x267449a425f800e 0x392c45f815e85af)) (q (w 0x1543c186b5034e 0x1fc0968250870f 0xb640d886f7095a 0x1c7c1448abd058a) (w 0x3ec22f41b1821a 0xcd40d384e901ee 0x9841d5425186ea 0x24ec41c833484c3))))) (q (q (q (q (w 0x128422243759132 0xeb6206813c8757 0x67c1ae87ff03d5 0x82c46843cb83ca) (w 0x391442f420b91b6 0xaca1efc16f11a2 0x232451982510726 0x104402a878311a6)) (q (w 0x94622081191552 0x3f43ca833505ad 0x2aa4493841104a2 0x110402a81190d6a) (w 0x8d448f425181c6 0x8c44684393995e 0x235443f88c910be 0x2c7c08a43e391a6))) (q (q (w 0x7f447688f71192 0x456475805513de 0x2da1f7c0fd094d 0x1bfa1f8c3fb09ea) (w 0x25d20fbc1f708ba 0xb3a1c9c2350726 0xfc458f84950932 0x41c1be80a2859f)) (q (w 0x41e07c81608147 0x29ba1bec22906c1 0x137c30f861d069a 0x12c5ce84db024e) (w 0x1e0c08187e1009a 0x49e088879d00aa 0xc9c35f873b074d 0x22fa1fdc4eb010e)))) (q (q (q (w 0x7fc3d480f70772 0x127c0b143b98032 0x138c3f387c70932 0x57a1fec1030fe6) (w 0xdec0b1441580e6 0xc1a04dc0b70136 0x39465740b783ca 0x107c1fa40e58802)) (q (w 0x106c520834682c7 0x106e1ce8466860f 0x12fa045c08b1bbd 0x10f62118c891012) (w 0xce619c83bf08ed 0x2474450895b01c1 0x2392070c7e905ce 0x20c0834445916a))) (q (q (w 0xc9c0d784aa8107 0xe7c35a83c906aa 0x15409e833f028e 0x23c4472844511e6) (w 0x11a2083c8ed1106 0x88656b8f130442 0x60444e8c671151 0x5dc0ee433f82fa)) (q (w 0xd540b6881a86ab 0x1e5468b83a1158e 0x1ad4324863901fa 0x13ec464439f80aa) (w 0x15435a839f119a 0x5b40ee439f800e 0x25426287e882db 0x345c0b58822812b))))))))) (q (q (q (q (q (q (q (q (w 0xf7442441dd9322 0xf2624484bb05d2 0x6c21eec01f1bbd 0xe84094888f0036) (w 0x76469182c51dde 0x15435a80590266 0xfbc144811113ea 0x3c20d8c6430aba)) (q (w 0x45407684ab09e6 0x2c7c0fe8083035e 0x23dc47588e911ca 0x190c0d888ed1106) (w 0x40c02a878b0d6a 0x18b2078c39f000e 0x23441f182b302d6 0x3c408ac0071192))) (q (q (w 0x59c41b40f1873e 0x5bc49741af90b2 0xb5c24882ea8363 0x19240d886390266) (w 0x7f61f781331dde 0xe2e02c838b0279 0x190c0fe432d865a 0x23440ba825083fb)) (q (w 0xf542ae8471000e 0x7f400380f10c92 0x9b41a4838a84a3 0x217c0b788d3144e) (w 0x1ad4464825116be 0x3c4324863900aa 0x3c6321800703fa 0x18ac16d87ab0e59)))) (q (q (q (w 0x7f64a088471286 0x7f2128c2db0025 0x59c49741fd85d2 0x2ea463388e084db) (w 0xe2e55888db11ba 0x25b2005c00b1295 0x5ec0d489530636 0xe2c144829516da)) (q (w 0x1c2c08889f503de 0x117439a417b821a 0x1f406082830656 0x2e5c17d8e6d0102) (w 0xed41ae814503b2 0x21fc1f188d11466 0x43435b81ef11b2 0x2db2141c0f1000e))) (q (q (w 0xa545cb82fb9516 0x5ec33982830512 0x4344fa870b0d6e 0x7bc07880070222) (w 0x22f20bdcddf0016 0xe2141c3f71182 0x83406182a90b06 0x1e7418286270c46)) (q (w 0x43435b81110fa2 0x59c41e420d81ce 0x20644e9807309ee 0x69c3c5801902d6) (w 0x40c1f183b503b2 0x21fc46a817b003e 0x1c51988d111ba 0x188c22a844883b3))))) (q (q (q (q (w 0xe942d943058c4e 0x168c0a38caf0602 0x1fcc3c587570986 0x24dc08c8afb0206) (w 0x1d40ee43018b92 0xc0425a80f900b2 0x398c44785c90212 0x4c409689a905ce)) (q (w 0x1f040bd801f0016 0x76402a86b50206 0x18ac557407581e2 0x25b44b484e30d16) (w 0x103c06b41dd9276 0x1ac424483c91866 0x131c2a982a9041a 0x150c10b81f30c46))) (q (q (w 0x1e740e48289040e 0x3bc07c81110fa2 0xf9c043420d8266 0x117c36084c3195e) (w 0xcfc1064087889a 0x83600f800b000e 0xe5c1fc83f301c1 0x25dc49f8b610fce)) (q (w 0x18e403881dd041a 0x2c03a879502be 0x1e0c35a817b003e 0x1d607881d900aa) (w 0x42447f8543185d 0x137422c86890b8e 0x5ac41183e713a6 0x4c44d482e7125e)))) (q (q (q (w 0x40c3e0878b0242 0x19cc078811915f6 0x8c40b3887081c3 0x254c44c893b109e) (w 0xcac05d8304841b 0x1cbc3ec87670c66 0x131c00085530552 0x85c0be81f30c46)) (q (w 0x72414482070a86 0x1ad43ca81110fa2 0x4cc07c80f500aa 0x38409980ef041a) (w 0x3c40ec80750ce6 0x1d60bd801f0016 0x1c322816703f9 0x21a05dc131125e))) (q (q (w 0x29c177848f0036 0x2ec31c8e9d05d6 0xb9c731888f126e 0x4a409681310456) (w 0x15435a81030f16 0x28cc003811113ea 0xce40a3401b800e 0xbd41744087880e)) (q (w 0xb4468f8abd1972 0x104c1f382f709ba 0xb9c497816b1046 0x3c412f800711a2) (w 0x27d4081878b0262 0xb5c03a801b0222 0x12c10b81f68037 0x72410380f502fa)))))) (q (q (q (q (q (w 0x1ad40af804b8032 0x127c12d84c88177 0x274c06580ad09be 0xfec2098ba107ce) (w 0x4542bf83d5024e 0x1e2c31c864511be 0x236400c81030f82 0x23440d3887f11aa)) (q (w 0x1ad40af804b11a6 0x8ac078813300aa 0xe1a070c0070b56 0x234407080f700da) (w 0x235443f88d311ba 0x57c00c804b11b2 0x1c02a81330d6a 0x8ac03a85ab01e2))) (q (q (w 0x5c4174401b8036 0x2a2c01882c51046 0x1c09889a905ce 0x3c408889f51bbe) (w 0x2894358404b8512 0x8c41d38eb680db 0x25d44af89410942 0x384512813481c3)) (q (w 0x1cbc3aa82a50c8a 0x8bc255844d17f6 0x18e40be81e70466 0x81c07a80f900fa) (w 0x4cc0af87950392 0x16ac144804b007e 0x1ad40818ddf00ea 0x1f444fa80550f06)))) (q (q (q (w 0x253a070c01b0222 0x131c32286b1144a 0x81c03e82a503ce 0x18e4025815f0392) (w 0xa241778bfb048e 0x4444fa80550d6a 0x38463d8893128a 0x1c078801b1bbe)) (q (w 0x38624f83ac8097 0x12543a8832708bd 0x113c32288df01c2 0x69c1dc8639060e) (w 0x20403e86c311a2 0x57c466881900e2 0x28cc01f8e850266 0x16ac02a86b50f06))) (q (q (w 0x237443f88d51bbe 0x1c02588d3000e 0x213a00dc01b00ea 0xc142a18a7102ce) (w 0x3bc0d784b50ed6 0xa2407880fd01f2 0x12e09481310242 0x12c1608b0f0589)) (q (w 0x9a408889f50fa2 0x6c005804b8512 0x1c41e9824880eb 0x1d405e86b502be) (w 0x1d600d82690512 0x316a08ac0071465 0x113c1dd837908f2 0x89409f8d4f027a))))) (q (q (q (q (w 0x67c1fc841f06ba 0x9241258b9503ca 0x2eb403880190c5a 0x1e7408a813302be) (w 0x206402a81110d6a 0x1d446c88d51562 0x9a400580f1000e 0x9b417440758036)) (q (w 0x1c41e9887a8243 0x12c05e86b502be 0xd72025c2690512 0xf2c43d41278ffe) (w 0x217c6dd80711572 0x236402a86b502d6 0x9a407880070096 0x109c0478b948097))) (q (q (w 0x6c0258074811f 0x4c417d404b8016 0x7bc00382950512 0x434385811113ea) (w 0x233203acddf01e2 0x45401f8505019a 0x377c0f7835d0b8e 0x1c078807511b2)) (q (w 0x12e00d800b0096 0x33609880070241 0x27d402c8d5f0589 0x9a414480cd0222) (w 0x2ec05e40cd8036 0x12c2d580bb843e 0x33400d82690456 0x2b9a066c115017b)))) (q (q (q (w 0xb2c2f1411588e6 0xc8405b8c908243 0x59c5c8885f157e 0x1eec0908b13107a) (w 0x3c413488e109c6 0x2de003811511be 0x234405b826908d1 0x2f4025825f0036)) (q (w 0x2de0788007019a 0x1c6eb8b911471 0x97c00d80b70266 0x33407880bd0096) (w 0x114422980d6816f 0x634153827b0892 0x54c5fd81e7039a 0x15340ce81a903b6))) (q (q (w 0x11743cc876b060a 0x3e40ab8ead096a 0x4a409681310512 0x1c2c08887d113ea) (w 0x2a2c16240bd821a 0x3f405e40cd9bbe 0x4c408889f5019a 0x2f61448ddf0b56)) (q (w 0x9e4418882700d9 0x2fec16882a5065e 0x3a140af84c70466 0x27d40be81ed03ce) (w 0x44410381c90d6a 0x18e4322828900aa 0x2f400d8ddf01fa 0x1c078804b016e))))))) (q (q (q (q (q (q (w 0x12c00380bd0266 0xfca036c0f1016e 0x1c421388d11416 0x3a140af88cd1032) (w 0x1ad43c18a33007e 0x2b24110805511c2 0x12c05b806d1bbe 0x12e00d80f1000e)) (q (w 0x234c005801f00e9 0x12c16b401f800e 0x8ac13480ba80db 0x7c2d5800711a6) (w 0x1d6036801b0096 0x52c0e583210df9 0x1b403a822112a2 0x6c5648289003e))) (q (q (w 0x3c4025800711a6 0x37341bb84cc8037 0x11141c78caf026e 0x23ac47688e5020e) (w 0x1543af81030f16 0x3e422f815711ea 0x2ab41a588c901ea 0xd6200fc88311e6)) (q (w 0x23c41b88d4f06f2 0x12dc112404b91e6 0xc1419b84d30316 0x12c15e86230c4e) (w 0x1d9c3a5801f07aa 0x3e407a8001095a 0x23c444188ed01fa 0x4443e8879d1192)))) (q (q (q (w 0x64798aad0696 0x6c475810711d1 0x127c63a401f81e2 0x2e8426784df09e6) (w 0x13ac25589d307ce 0x23a425980ed0fb6 0x164170801f07aa 0x23b4556834b0002)) (q (w 0x23cc47588f11106 0x4443e881030f16 0x6c47a80f1000e 0x191447b40018456) (w 0x23cc4788385003f 0xd7422e8da68097 0x10ac0f280450536 0x694125824d118e))) (q (q (w 0x220c476804b033e 0x4443ce88f311e2 0x4cc07a80f911ea 0x1c446487950c72) (w 0x15435a800102be 0x607880070036 0x3e407a828506b1 0xa4404e404581fa)) (q (w 0xa2c14084368097 0x27d402c82c50102 0x3f43a1406d8222 0x160c47b804b00da) (w 0x23b41c68371070a 0x4443ce88f31106 0x23c400388c90352 0x23d40008ddf01e2))))) (q (q (q (q (w 0x4bc28240018036 0x220c1ea89ab008a 0x1012025c0071192 0x3b5c1e0830d0a52) (w 0x220c476804b11ca 0x1543af88f311d6 0xde42be822b0002 0x23c446481a906e2)) (q (w 0x1c088879d071a 0x1412025c01b01e2 0xf544d580450696 0x8ac55688f31106) (w 0x6a41b883790afa 0x1e741c688f11192 0x1b607880070222 0x1c3412e84cd0631))) (q (q (w 0xcc40e7813708be 0x76c0a9834b03d2 0x1b44728ed7007e 0xe341b883790096) (w 0x23c444188ed0352 0x4443ce88f311d6 0x3c455680010bee 0x6c46480f501f2)) (q (w 0x27b447c404b800e 0x174c2c883f915a6 0x1334029845e80db 0x171c0a3835d0b5e) (w 0x15f430b861307f2 0x67c1b88d4f06f2 0x9a40b3886100da 0x3d441f804b1bbe)))) (q (q (q (w 0x220c47680f901de 0x23cc47588c911e2 0x46457d81110f3a 0x3c45568001000e) (w 0x26ac40d404b8036 0xe3476b80770afa 0x353a036c0f1000e 0x9240cf81e5024e)) (q (w 0x1b46ef82690496 0x23c4025805900e2 0x6c088879d11e6 0x7e2000c00101e2) (w 0x54c027821508ba 0x3d407c815703b6 0x23dc07084808097 0x23a42278645034e))) (q (q (w 0x3b5c36184c7060e 0x12c0af807100fa 0x220c47680311036 0x42d588eb11e2) (w 0x3c402a86b511ea 0x1c46480fd0c72 0x114532404f8036 0x1b6088879d01c2)) (q (w 0x1b403ac12f11d1 0x220c1ea864511ee 0x23d407888eb11e2 0x1c46480fd0c72) (w 0x117c17f40b78036 0x344072845900a2 0x23941c78caf1672 0x220c4768157016e)))))) (q (q (q (q (q (w 0x42d588eb11e2 0x1ad4081878b11ea 0x3e407880550ebe 0x1c00d88c901ea) (w 0x2ee0b8881a816f 0x191447b806d00e6 0x23ac478888307aa 0x20fc07e863911ea)) (q (w 0x2dc0af88c901de 0x1c00d80550d6a 0x17c05d406d81e2 0x20fc05b806d11ca) (w 0x6c00388c901de 0x40c3e0808680bf 0x92c133881a80db 0x1d40af807100e6))) (q (q (w 0x18ac0368481098e 0x71c070880d08b6 0x220c476864511ee 0x23d42d588eb11e2) (w 0x15435a81030fc2 0x377c07e863901e2 0xaec0cf8001009e 0x1c00d88c900be)) (q (w 0x57c0288b38809f 0x59c41f405180fe 0x117c25089d30936 0x23b40d68c7309d6) (w 0x232407888f11106 0x1e2c00d88eb000e 0x59c68b405f8456 0x1b602780550d6a)))) (q (q (q (w 0x7e16d801f0c71 0xb0c036883f037a 0x23d447588c900be 0x12408889f50206) (w 0x15435a8d1707aa 0x16409988e901da 0x17e02780070036 0x5c441f8e19003d)) (q (w 0x377c0d483410586 0x232447888e900be 0x4444fa88f511d6 0x3c4003801b009e) (w 0xe3c07288e8803f 0x13c099801f11ca 0x23d4475888311da 0x1d7c35a81030f16))) (q (q (w 0x105200fc01b00aa 0xfe41cc404f823e 0x59c1ff8071172a 0x1ad400f88eb04d2) (w 0x2324077883f00aa 0x2d9202fc01b000e 0x57c0d38b6100fa 0x88402588e911f2)) (q (w 0x220c1ea805f1bbe 0x42d588eb11e2 0x1e0c35a801f1592 0x3d407c80f100aa) (w 0x6003801b1192 0x59c1ff80790175 0x3bc41f80550d6a 0x447280071192))))) (q (q (q (q (w 0xdc12540018036 0x27d402c807104d2 0x1c00d88c90222 0xfd201bc01f0002) (w 0x26ac213857d0ad2 0x6a476b80771036 0x16403880371bbe 0x23c4088879d0002)) (q (w 0x1c00d88c901e2 0x31cc0654001803e 0x7e1b980008037 0x345a01bc0071192) (w 0x1ad4000803702de 0x5dc40d405f80aa 0x102c00d406d958e 0x12741ac848114ca))) (q (q (w 0x52200dc57f094a 0x43c03286b1063a 0x1d2c00d899f05be 0x206403984ab095a) (w 0x20f454c817701d2 0x36c31c81750c8a 0x1e7435b80190772 0x1f043f086b50f06)) (q (w 0x44408681d30db6 0x28cc42f810300aa 0x21fc46e816f11a2 0x400f88d911aa) (w 0x1c1ea805f0b56 0x6c4000401b81e2 0x6e00d813300cb 0x5bc0e981771679)))) (q (q (q (w 0x7c0994073800e 0x7c27d88cc80eb 0x400380550d6a 0x200fc01b00be) (w 0x17c00d801f06aa 0x9a40388b948037 0x108c00380730566 0x17c003805b05d2)) (q (w 0x7e000801b02ea 0x4ca02fca391bbd 0x1b200fc065003e 0x239402a80370d6a) (w 0x66a01bc01f0002 0x7c000837302da 0xc840164065806e 0x2344519885f11c2))) (q (q (w 0x401b806502de 0x3c45648365000e 0x22f200dc01b003e 0x1c54180630006) (w 0x7e57b82c28007 0x1592016c16f0001 0x1be4558813f008e 0x3a4001845d0692)) (q (w 0x13c0388019167a 0x217c40c883d1d0a 0x236443f88db076a 0x4cc03a86b50f3a) (w 0x6c07880550222 0x5dc0ba892f000e 0x4ca001c02d0002 0x18b4159401b86e6)))))))) (q (q (q (q (q (q (w 0xc03a88c911a2 0x1c016892f02ee 0x18ac1fe40018002 0x2e245d0896c8007) (w 0x25da016c1a915c2 0x103c24880951116 0x26a01bc3930eb2 0x262c48f40478932)) (q (w 0x1f9c468404f9232 0x674313406591c2 0x1ce2358d2480db 0x377a03ac4970541) (w 0x8146ef407984ce 0x21e0498dde80ff 0x264a049c1bb1bbd 0x9a46ef40958456))) (q (q (w 0x2de115820e8137 0x377a05dc2031bbd 0x90c6ef40bd84c6 0x26611580988197) (w 0x377a066c23f1bbd 0x8f46ef40d1836e 0x39657a8dde81b7 0x377a074c8b71bbd)) (q (w 0x1a0c6ef40f1917a 0x43e20c8dde820f 0x377a08accc31bbd 0x2b946ef411f99f6) (w 0x49e43d8dde8243 0x377a094ce331bbd 0x8ac76a412d9c9a 0x4d66fb8dde8263)))) (q (q (q (w 0x377a09bc43f1bbd 0x110c6ef414997d6 0x5b629b8dde8297 0x377a0bdcd751bbd) (w 0x28dc6ef418b8952 0x6b62238dde8337 0x377a0d7c22b1af9 0xcf46ef41b19dd2)) (q (w 0x6ee3be8dde836f 0x377a0dec4651bbd 0x140c6ef41c78e46 0x73622b8dde8393) (w 0x377a0e9c2e51bbd 0x8ac0e041d99c22 0x79e1c48dde8383 0x1232015c02b1bbd))) (q (q (w 0x33046ef41ed8456 0x7ce1308dde83df 0x377a0fbc2b51bbd 0x8ac01a41f984ca) (w 0x23e0478dde806b 0x188a0fec2831bbd 0x23a101c5530a9a 0xfe41f9408f84d6)) (q (w 0x81e2018968840b 0xfcc1a48c551905 0x2a0a0b1c41f02c6 0x320c1f9420d9ad2) (w 0x85e2e88eb2841f 0x247210fc2fd0001 0x6dc69e82f7191e 0x46c066807901b6))))) (q (q (q (q (w 0x6b46d98311065e 0x36e00083dd03f6 0x2dec0dbcbbb0871 0x406d8105061e) (w 0xf6c21684cc820b 0x10840824221995e 0xa444bc422b821a 0x22a4110423192d6)) (q (w 0x8945c7855111c2 0x150c1ae82911636 0x43421081030f16 0x3840928af3137a) (w 0x25b45b589188443 0x10b2110c221047b 0xb3c4f6822507ae 0x256c48e8977040e))) (q (q (w 0x1e2c11088dd1142 0x88608684210206 0xd72118c23112e9 0xae211fc9490fc6) (w 0x39945fe833b049e 0x12da121c385033e 0x57c02c80bf0696 0x93c10a824500e2)) (q (w 0x2e3c179819f0046 0x1f042a1857f070a 0x26f408684210206 0x88411e821f024a) (w 0x67e24c82168047 0xf8461982811596 0x33346ac83f1163e 0x24744b48977040e)))) (q (q (q (w 0x1fcc3c5802311ba 0x1f4409289bd0206 0xdac00040238222 0x8f611f894a842f) (w 0x211fc2930001 0x82400042018402 0x1fe03f80008413 0x2122c30b0001)) (q (w 0x4e4000413b8276 0x91e18780008273 0x2124c3130001 0xc44000424b862a) (w 0x96e10f828e849b 0x20fac21f03e9 0x2ec00041fb83f6 0x9764f580008177))) (q (q (w 0x212fca970001 0x30e4000426196f6 0x41e083800084c7 0x208ac1150001) (w 0x32fc000411f823e 0x486090800084cb 0x2133ccd50001 0x87c2cf42699b36)) (q (w 0x9b618b800084d7 0x2141cdb10001 0x5240004289989a 0xa3e1db80008293) (w 0x2149cc290001 0x62c000417b82f6 0x66e0cd80008317 0x20d6c1ad0001)))))) (q (q (q (w 0x334c000429586fe 0xa966c780008543 0x2153c3630001 0x1dfc00042a99566) (w 0x7260e480008567 0x215ac21f09d9 0x74c00041cd839a 0x5e00b800083a7)) (q (w 0x20e0c1c10001 0xac00042c1868a 0x7b60f680008057 0x20f7c1ef0001) (w 0x53c00041f383e6 0x7de0fb8000829f 0x862000c3950001 0x87c0254219843e))) (w 0x39607281368097 0x3040618ab10c4d 0xc181ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139543212648317067),(1,37783396479484438514507867),(3,183),(5,15705309290),(6,98967590600851),(7,8892344074404871397580),(9,2454419179369517882660587839914009),(10,9150512885651294593079),(11,2072790),(13,15099944986),(14,193140106259071069617402273802),(15,767597783366210624439453925392),(17,23021416407076295587419515406936330073618587697181),(18,5838921754),(19,4381532844222440022505737640083539),(20,1139531664219070610),(21,1117006518450847790),(22,479159448174896393712337985518173503741991),(23,136901411921943),(24,508963386433069073),(25,19194306586),(26,594280740356571452454466150447),(27,871585959134209482796623994967),(28,247603725516224686323537100806),(29,623994626325274096917018099884),(30,132503232192566),(31,5301985306),(32,5301985302),(33,128103306305670),(34,23576710133417695477161994),(35,517287686287241817771684352760171614404697),(37,32040334496790677607899159),(39,916151800548438126794470178866),(40,12323713132860325617675),(42,428),(43,586846450401634976841080094856),(44,180238),(45,123705259122711),(46,104582635988231160192491546),(47,16174743598),(48,1135043461646614556),(49,1053956125547126926),(50,1135007168165707830),(51,596758736424455113903668060365),(52,563016480452206679),(53,563013732679770189),(54,13652184947094119399474),(55,130302598029450),(57,1117015863091576921),(58,66526292402201),(60,11879456814),(61,69520835506133846121111594),(63,15771983918),(65,157235464822791),(67,113809051148334),(68,47834259308599),(69,79724190687278),(70,968388282986668167),(71,1085481321864765486),(72,13824811023),(73,127004801294382),(74,770194710715220015),(76,927820147581829167),(77,16174686254),(78,2515283741154743727621145616498722),(81,34348054017427171135392282694402146976729989259318),(82,82215848109282772222312456),(83,157236001693710),(84,1693419988130267192),(85,1657386792527724592),(86,1657386792527921232),(87,1711436585663037532),(88,1657386792527921200),(89,1711436585663037500),(91,1053936882281431087),(92,1711436585662906428),(93,11476754478),(94,11879653422),(96,13651644583313924087827),(99,2028471242300489109506482273075206),(101,94019452526638),(102,97318255845422),(104,127004935774254),(105,98416425255046),(107,6510313560),(109,708178176179994195665999978542),(110,139104396083376),(111,30790016974870),(112,66528037576777),(113,14362787926),(114,810742502336348206),(116,8892380109248801128494),(117,936857583808274447),(118,6107086867),(120,8486322022506594091054),(121,2150183033501095941553142800908315),(127,7674777839166848057366),(128,968367938397724810),(129,413),(130,708178176179994195666000068654),(131,10335903790),(132,13577312604388663763017),(133,16711598166),(134,432),(135,98967925874734),(136,420),(137,12617982821816877916185),(138,11812552750),(139,118207701319704),(140,416),(143,76171219011297048127651886),(144,1058470171071561774),(146,424),(147,1085460978416599086),(148,132503299317806),(150,932338592495231022),(152,1080963428250681391),(153,213014),(154,8597218666330316947502),(155,810742502202130478),(156,10537361555),(157,10537361547),(158,6510280784),(159,58830784872486),(160,247603725626923168463912583183),(161,7785431122),(163,6510313552),(164,129207784144942),(165,1121498023853391918),(166,26391433527334),(167,2072807),(169,463901001410535438),(172,1121528812594897041),(173,13872514559911041753144),(174,19193348118),(175,19193348110),(176,19193315342),(177,7261726632733512506316498951528486),(178,9335169525961721282732),(182,132503299104814),(189,129758144512046),(193,16980582641),(194,94018043199622),(195,98416089710726),(196,124806650757288),(197,9298244509318241452078),(198,14905419600110310195234),(199,99515601338502),(202,12987642858152588345360),(204,623996742093032377855052742828),(205,1139543212648120366),(206,194620672491619),(207,2676259585113980582241750353735886854903201832),(209,255045873156951779398740230154),(211,53332421484570),(214,1139542659133956142),(215,1053939631060500527),(216,1040445324785672238),(217,8892344070006086434985),(218,792726452680319022),(219,76473413581723056261660818),(220,5111761499046819718875755083161687),(221,7637758284318683316270),(222,1085466478256726062),(223,9150598470543735128232),(224,1139543212580814895),(225,1035927981128999046),(227,8892371099300633321518),(228,1035941725963640878),(229,1008889885857603610),(230,1135039063265132590),(233,1135036314149830702),(234,106394770402106484475428961),(236,932341891030114350),(237,463901001343385614),(238,76171182108763763604463702),(243,72846525437937515333238830),(245,58830852251686),(246,128654807236655),(247,94018043166766),(249,1085493966248714286),(250,1342097980676988938),(251,8671005642622873157678),(252,1085495067505139758),(253,11611234350),(254,69520872489714884996612142),(255,50583642497050),(256,15772000427),(257,24831107122),(258,113813010628689),(259,1080992568865325155),(260,15771984011),(261,8633895950353567440950),(262,70730646913613842355404934),(263,76171219020335036124225678),(264,6107144206),(267,2072825),(268,7342497225312352008637223834566662),(269,37783101309056312618123281),(272,343044507442832880586225742623759233531933),(274,58830449360938),(275,76171182131347187381174413),(276,1035887295104409642),(277,76473708756678423701012526),(278,563016481123295261),(280,76171477301772560404144170),(282,1585333595798208599),(286,76171182126845790266327082),(287,12148170899),(288,123707272380444),(289,4103824442754493905552916278056353839362875438),(290,12013887643),(291,1458346),(292,1392794),(293,11946770586),(294,1458330),(296,299611716231630600359551139865),(298,15503638614),(299,13577348635934796931113),(301,1378131176279400466),(302,139100637462681),(303,12416622746),(304,1392787),(305,9298240006267967471818),(306,819754099637698706),(307,12416622762),(308,13624492188),(309,3320540048901900681222),(310,98967590600860),(311,1008919572671488022),(315,1121528812259319953),(317,7785300018),(319,123617129694637805762052130),(321,12416630954),(322,1472695771055865862),(323,1823983689890152463),(324,12215287978),(326,927841588460838938),(327,15771844654),(328,563012083009773610),(329,139104060088490),(330,1417262),(331,747788327763868571996120236046),(332,100067639189650),(336,139103993348269),(338,129207784259740),(339,132506923581613),(340,139101845495978),(341,12148170928),(344,9150593966942228054066),(345,11409784975),(346,16322417255883433553510406),(347,1085485721588998279),(348,7464550726651088202417856934846512),(352,15101255704),(355,1117015863091495002),(356,1540331134025130054),(358,130304208887976),(361,66526963793945),(366,299611715936415142285970522137),(368,58830784421895),(372,100065759412247),(373,1008923970181455894),(374,8892389116998886039767),(380,9298239956231530438744),(385,1085495068646301872),(387,7933054828629254611086),(388,33800682143498843775908235369592869467923790790690),(399,927794855458562070),(402,4612231016111888146523),(403,6107512851),(404,66526963753040),(406,69823103854499814995058710),(409,14943150779229098229782),(410,30831187478398743689314326),(413,113809185431598),(419,14228750536),(421,58830448975883),(422,113652235457531251960594505),(423,1540281106246066198),(424,1360118426701742121),(425,9298276029012705771609),(427,932356183070220359),(428,12027664488512367419398),(429,12027736546106405347334),(430,59380809392170),(432,8634112167667311427626),(438,1117015858930720855),(439,1035945026109628550),(441,15099944983),(442,8486321985120178462798),(446,8634112167667311665194),(449,104581381519562153650167823),(450,13208413754460539248678),(456,8154433776309922652310),(462,139103322218696),(465,1558304301049856011),(468,463901001410535466),(469,560804118059628196754333585910320098000902),(471,119311441690777),(472,121509860958346),(478,1612416773058781282),(482,9298167919527810760758),(486,68727597793372),(487,9298244509318241452204),(488,1612355194636263459),(492,247604632505755320172889169930),(494,128657893621806),(495,12766160308987115528246),(498,123709622509772),(499,1585329197751697425),(500,8265105228602035347534),(504,1585335794821357645),(510,309521584107537497797025341531),(520,24830951459),(523,47834259308566),(525,9335065929974676054216),(526,1914056233065988110),(527,132505379938511),(528,3547423),(530,16107970672),(532,139104060350645),(535,13651072556336153288754),(536,98967590625448),(537,74962293205220159091564751),(538,132503232192683),(539,264949393471234821048244518918),(540,1139544862251368620),(541,83564830089240),(542,623996742093032377857737351310),(548,12470404365078758055954),(549,12618689922693643943958),(558,1823976541990764550),(559,1841990940500246534),(561,14832787611),(564,139104396075184),(567,15090724729618878808074),(568,127005808066583),(573,307039356319764441765379637276),(574,1824012830304206920),(576,1747451636638908488),(577,1540278906820018198),(586,1837523629186318408),(589,15052993577442018426905),(592,1855545175393804336),(597,1751918947952836614),(599,309519165997517732022256468002),(601,1824007879146037254),(604,4237642504136466491770432380115204790121078818),(606,1841990941238583302),(607,1085491219147604110),(608,1612345298024603689),(609,15053106169082507141192),(610,1585335794821455960),(611,1751930493898776586),(613,819754099772031030),(618,1558296054712647754),(619,36573695829056469233582109),(620,1558296054712582170),(628,15052993577442018517068),(629,193132550029904561722414415878),(638,15089648340169805389834),(639,106394327572149129712468022),(640,5838921742),(648,138553297805468),(650,74962293200719307437891782),(653,1135035757279961163),(656,9150666047630171045977),(658,9298240003512141021240),(666,8855139796093801996316),(674,1917155),(675,8634008563437687357575),(676,1859799),(677,9150670557827942711496),(700,15235342503),(711,13282160193960348811304),(713,15053083657681976754216),(723,1117020816129196200),(736,9335110973667195592874),(748,891425031574052344718489354278),(764,199018853261347),(790,927841588460568591),(814,8892384605152250298575),(815,1507377),(848,8486466158039661658246),(856,14315123789751604543522),(858,3514655),(865,1058459725644046478),(867,3514641),(879,3383583),(883,13355924651156800397354),(884,68725987016733),(888,3187043),(893,3186987),(903,3186995),(904,623996742093032377854448730280),(905,12766281923774676959310),(911,3547447),(912,10552672603039532548143),(914,3350841),(916,1080977166776803345),(924,8855085723208103837718),(928,3318087),(934,1085481319381712967),(943,3514703),(946,3187027),(954,3514711),(961,3514715),(963,544965794837250073),(966,132505983885488),(968,130307833077937),(970,157236001693722),(974,3449191),(989,1116992771535577142),(995,68725987041368),(996,7895909108658951888924),(1000,3449203),(1011,68725987041360),(1018,68727597662268),(1022,563012083009781840),(1028,623996742093032377856596467912),(1029,623996742093032377856596476104),(1088,819735405792378934),(1093,62128917250127),(1169,594281947732747471301391278134),(1171,24832032869),(1219,1360149213027319825),(1223,9150666047626010296409),(1237,132506722099345),(1241,128657693171867),(1246,3481959),(1249,544999334170386520),(1252,11142297321521979711530),(1255,6493907013966452818001),(1257,1585329197751664657),(1263,1085491219280551951),(1265,1288082823433101326),(1268,1139543212648317130),(1270,68725986951197),(1271,3514721),(1274,3449143),(1284,3481903),(1288,3449175),(1290,96768432914478),(1291,1288079527045947421),(1299,9150593984536427307062),(1300,3416445),(1310,117270416639030957860732957),(1311,3416411),(1318,100061397278774),(1323,128104447197230),(1327,126450683011155),(1330,13208413754460270542886),(1331,123155772080155),(1341,138553498763357),(1345,1053956125546889354),(1347,968388282986643591),(1348,1711436585998450748),(1349,1035927975893524519),(1354,1135037413930401964),(1356,86447346507247450219020379),(1362,13208332681418425950255),(1364,3416435),(1367,8053899350),(1368,1053968768856514614),(1370,1666400589724663858),(1373,132506990485703),(1379,157235464552465),(1380,1884387),(1382,129207784136843),(1385,16980517037),(1387,1139543212648317098),(1388,1010267275345448851108805279782),(1391,111834936590338226538299408),(1399,594278926635913260167079264398),(1401,3481963),(1403,9150269686871960772624),(1405,3416427),(1416,1085491220020134095),(1417,819708464468508697),(1428,563016481123344475),(1429,1139543212648169641),(1437,819734300642893839),(1442,68727597629496),(1450,13356005721448725102666),(1456,12765709902292852490266),(1459,1139539913509298381),(1462,767614100285683728870908674075),(1476,8855473083357954695207),(1477,1053956675907190982),(1489,7302553858654636807934968194465862),(1491,1396163716999209010),(1498,12765709907790410670109),(1503,8855473062466562695215),(1506,9297807593624872656977),(1518,9298240006267967611082),(1519,466993),(1539,1558314196654506013),(1546,14027415695),(1554,14020088512500718198876),(1555,222108463186019),(1557,157233853972505),(1561,13208413748962376736809),(1567,1085482423054205080),(1571,1085496717980852429),(1581,247614002861602096447494873094),(1586,1135043453593067613),(1597,8486511180284925698087),(1600,4612194984015663063088),(1603,1049453076279795854),(1604,9298244509316563935374),(1605,29059309594),(1609,1049465171377447046),(1613,113259361722383),(1623,1585329197751697487),(1636,139104865845428),(1638,916151800548483178192161341490),(1645,9150287705671201398812),(1646,1116976276981891161),(1650,1035929631335964806),(1654,138548934877277),(1655,1134986279055695888),(1668,16711549097),(1670,139104597450987),(1689,1053956125748215946),(1693,8855364996965891448886),(1695,927841582420713487),(1708,1135039055613829232),(1719,247605237042488134778759692312),(1720,9298276032309361516649),(1724,9298240006267967209642),(1728,126453568815128),(1730,10470252679),(1731,85772310077578),(1738,96768164479022),(1750,69521130654015936266649614),(1763,86446092011554648097153052),(1771,117659959230487),(1772,8486186851289478258711),(1774,1035926881885814886),(1778,9150620988537844391975),(1779,1085495067438088337),(1781,1396163716999208998),(1814,896373164474025087224644976666),(1815,11812544665),(1825,13872496542763753201720),(1829,1558295504688332826),(1831,1117021358502240355),(1832,132503030800430),(1833,409875399813029917),(1842,93469629595694),(1843,1135039612953878697),(1847,139104395993293),(1848,1080943082922696719),(1858,157233317101585),(1859,1134986277444886544),(1862,131951865233435),(1863,1558296054712688666),(1870,117659958722583),(1873,12027736552154121953286),(1878,166029410197518),(1885,1085497266461343889),(1887,13208350699117684908079),(1894,1139544862251368629),(1905,16711590064),(1912,117659959271447),(1923,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2485004 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1882061cc8b0219 0x87e55888e10f76 0x25aa165c09b0e21 0x8fc0b242cf9c9e) (w 0x21c2a381d885af 0xb6e147822a83b3 0x1ce039829106a5 0x4f406b816b1789)) (q (w 0x20ca16fc16700e6 0x30941f3807302e2 0x1e2c16f8ced01ae 0x8c411e81030fe6) (w 0x9f466681e50016 0x73408887d1049a 0x309441942df9592 0xb6c16f42e59d0e))) (q (q (w 0xbc417a843085b7 0x1ce039898e85bf 0x8c4168852505be 0x86c4b642df83ca) (w 0x86e15c82e51276 0x6941a68409033d 0xd7409f82f90fce 0x3564417820712ee)) (q (w 0x86c4b4893f11ba 0x10c4541829b0692 0x93c03c80bd019a 0x2c11882df065e) (w 0x40c3f987e10f82 0x2ec0fd8125137a 0x2b240e681e5047a 0x24ec192896c833f)))) (q (q (q (w 0x236414888e0834b 0x11ec373896c8437 0x8a424c83c30b92 0x13c4458caf01c2) (w 0x40c3c58ccd0406 0x4443e8812515e6 0x5ac0ea42298462 0x6920eac06102ce)) (q (w 0xb6c12441a58486 0x19669d80648487 0x67e0cf807f0455 0x7342e282a90511) (w 0x114462d422b9592 0xaf42b587c701f2 0x69c3ca834d0c42 0x333410389770266))) (q (q (w 0x25a449f88dd1ab2 0x2c08281a512b6 0x43421083d50236 0x40c3f087c10056) (w 0x4443e88125137a 0x67e121819f0456 0xaf47168385127d 0x884783822903ba)) (q (w 0x19401b837d0266 0x46c06d800b0462 0x1e2c08684210486 0x26f402a87830206) (w 0x7940cf812515e6 0x1b9c46640db80fe 0x24720d2c8d911a2 0x7764b4893f0dce))))) (q (q (q (q (w 0x752110cacd0241 0x8e081878b0046 0x25d448f8c65195d 0x108400581050046) (w 0x36c081878b021a 0x90c0cf8ac90442 0x9840db82468047 0xe44014824681b7)) (q (w 0x7dc1d7800506ce 0x1c41ee807f0b82 0x39c07e815f01c6 0x4340e581330842) (w 0x732073c8d30236 0x3f407183dd0a92 0x90c08d80e70266 0x882073c02311a6))) (q (q (w 0x8c07383dd1592 0x392c74e40238486 0x38c02a81330f06 0x223c1d5893e81cf) (w 0xd2412784170882 0x834541801103b2 0xbac0388049091e 0x108408180fd014e)) (q (w 0x4443e88927021a 0x69c27489d2820b 0x21fc46e84eb08be 0x13474e80f701f6) (w 0x39c0ae879502be 0x1e2c086842101c6 0x4443e889270206 0x884083812081ef)))) (q (q (q (w 0x41e10b802281f7 0x3e420989ed04d5 0x57c02c8823017e 0xe5c0fe80710676) (w 0xa445aa81e500a6 0x24ec49e89430a86 0x43421088d1127e 0x2b240e6812515e6)) (q (w 0x1143d18ba280a7 0x1c3c24040bf898e 0x122c151825b0736 0x10bc5aa8621091e) (w 0x236c55888e1078a 0x1104082812b11ba 0x38c49380f706ea 0x7241ea80530c8a))) (q (q (w 0x4443e8812515e6 0x41c0118ac9039a 0x20c193821880a7 0x248428d854300a2) (w 0x25dc4a1896d12e6 0x4342108ac9039a 0x49457980550ebe 0x120437d81f48107)) (q (w 0x32042788109042a 0x32bc02882910b92 0x24fc49d893d07e2 0x4342108911126e) (w 0x1d7c08187c10f16 0x3c1c1b0405180aa 0x10040ee896e820b 0xf5c00e4109820a)))))) (q (q (q (q (q (w 0x4ac09784d50906 0x17422080fd014e 0x4240be864501c6 0x1443f384e30e52) (w 0x1dd43c18af30106 0x15409280650842 0x14c56481cd021a 0x73200ec023020e)) (q (w 0x9f412640519592 0x14610b805080a7 0x7600e83dd0046 0x6240728c151655) (w 0x2b5c2ef819b0526 0x305430b402380fe 0x17140f3809b03a6 0x7cc0118ac90b7e))) (q (q (w 0x3ea011c01d00fe 0x4c42740839592 0x25ac44c89531276 0x5e41ae814511b2) (w 0xb4412e85c703ca 0x2c19780dd022a 0x7cc04d83dd0306 0x74047801d0046)) (q (w 0x26c0cc805e8027 0x4c072c01d03e6 0x52c02f40138046 0x29c08540fb8136) (w 0x7cc07d8012820f 0x7941be4013803a 0x2c06e81150b8e 0x26c0118013003a)))) (q (q (q (w 0x4e01180e5003a 0x7400981f301f5 0xef41fa4013800e 0x8e2a1801d841e) (w 0x13a41d1815708dd 0x43c0da40dd83fe 0x2bdc06f40e5826e 0x93402d827d158e)) (q (w 0x37e02a86b502ea 0x7e2084c1350605 0x10c4211805f03c2 0x7ec126823f035a) (w 0xd7c1ce405f8026 0x108c737800f1716 0x21c1b38062821f 0xa3c327805f03de))) (q (q (w 0x48616b824c80bf 0x6f4243836f0365 0x8fc06c80d30862 0x39bc32783e5049a) (w 0x4c14781ef0242 0x932069c0bb03f6 0x4a414c40d9836e 0x34c00280d9049a)) (q (w 0x17e0fd828f00be 0x1ad40b0821105d1 0x33946ca40d380aa 0xa4449e40d9865e) (w 0x842090c93b1286 0x2f403080d900e2 0x8fc218801302de 0x7bc2128121049a))))) (q (q (q (q (w 0xa3c02f81fb03ca 0x375c22540d98026 0xd241b3817501c6 0x1dd406c808700c6) (w 0x4ae009828f00aa 0x185464980671529 0x21c06580cd023e 0x4ac211843d0a2a)) (q (w 0x17c0fd8013051e 0x32e0b7892280cf 0x295a08fc05b10bd 0xb2c0bb83cf012e) (w 0x75c6ca412b8136 0x362097c3cf0e22 0x17c05d81fb0256 0x366009828f00ce))) (q (q (w 0x394095c25f065d 0x486090893e81cb 0x39209ac2ab0531 0x37c06540e583f6) (w 0x48408280e500f2 0x32a06fc28f03ca 0x22c0b0817500b6 0x15435a80df00e2)) (q (w 0xa3c0f281050242 0x584069811e8117 0x4bc03880550d6a 0x22c04d817502de) (w 0x7ec02f806701b2 0x4b202fc013051e 0x17c12440678a8e 0x3a74091824080bf)))) (q (q (q (w 0x38c02c815f014e 0x2332045c0550d6a 0x236c42f88e1176a 0x2372065c8d102de) (w 0x106a069c8db0436 0x1fc5418d33090a 0x18ec32780330176 0x46c009843902ca)) (q (w 0x15435a805f03f6 0x6c00940d980fe 0x79403f80d30236 0x2a1a06cc05f01b2) (w 0x1e3440540df810e 0x10f41af8b11019a 0x193c08785150cba 0x1fc00980d90846))) (q (q (w 0xdcc0d288da81b3 0x3640928af30266 0x46c00981e500fe 0x361c24340d980be) (w 0x3c4231815107d6 0x193c06f82ed0866 0x5ec115842303ce 0x72456480130b8a)) (q (w 0x72403380f081bf 0x46c06f80c300cf 0x36a061c0d900be 0x30c04180d9052a) (w 0x4c00d80ca81b7 0x1543c1805f0236 0x6e06d80c30106 0x16c0e181691b09))))))) (q (q (q (q (q (q (w 0x399450a862d1ca2 0x4cc0af8071024e 0x15435a811b0026 0x17c06c80c30036) (w 0x4cc0b98dd68037 0x21ca02fc0e3051a 0x48c43c88710522 0x34c1b981331d1a)) (q (w 0x85c0b780fb0242 0x6c00981e503f6 0x4ca041c28f0492 0x5d407d80d300b6) (w 0x79403f81fb042e 0x20c08d801b0026 0x88404d810880b7 0x19a028c01300a2))) (q (q (w 0x15435a811b0066 0x20c564805b00a2 0x191402f40338036 0x20c08d80130066) (w 0x79412440138036 0x4e00380128037 0x4ca019cadf1041 0x15435a815f0032)) (q (w 0x57c0388e648033 0x222028c0550d6a 0xb241b68a270882 0x16e02a877501c6) (w 0x2f419782d1174d 0x3341b4806280bf 0x97c11f832f03de 0x7ec13e805f0862)))) (q (q (q (w 0x4c32480e3049a 0x17e03f810d0e3e 0x237c4708a4d1569 0x9f4088805f0fa2) (w 0x1924071814f049a 0xdc1ee405f8026 0xe0a01bc05513de 0xcc01b808b02de)) (q (w 0x1924071813500f2 0x4c0a7824d04fa 0x4443e880550f06 0x11c201bc07f00be) (w 0x1c404b805902e2 0x10c406880bd1b2a 0x17c01b8005047e 0x4c12680bb03f6))) (q (q (w 0x4a412640378492 0x4c0a78e670862 0xde03f81fb006e 0x21c2bd80e907e9) (w 0x233202fc09306d2 0x922031c8e10416 0x19240094037806e 0x1e60a7801280cf)) (q (w 0x4ca041c0f707b9 0xf5404181751bae 0x46c03f80130c92 0x1740714083806e) (w 0x15435a878300ce 0xdc08d808300cf 0x15bc01d408380fe 0x30fc0c5861502f2))))) (q (q (q (q (w 0x1e4009809b02da 0x17c21881ef0272 0x7ec009808f038e 0x20c03f8545006e) (w 0x1fc01b811b00ce 0x4ec0c782888077 0x15e41fb405f8272 0x98415982690376)) (q (w 0x6c402f8149048e 0x17e01d80370026 0x88408d857700a1 0x4c01b803b00be) (w 0x220401280e280a3 0x4e409d81b10c92 0x1724116405f8236 0x237446d88e111a2))) (q (q (w 0x17c03c8061004a 0x4c015864901c6 0x14401d80370236 0x46c02e8254804b) (w 0x4c02a87830d6a 0x960288025006e 0x9404d803b0229 0x4c32180130c96)) (q (w 0x336c2728cdc8027 0x2a2012c147027a 0x94c2fe849504fe 0x37942278407081a) (w 0x8dc11d83471712 0xfb4038835f1d5a 0xb4401283f907e6 0x5ac13982b1065e)))) (q (q (q (w 0x1f840e2801702e2 0x80c0928a090206 0xae00981110fa2 0x4c015809515dd) (w 0x20c2015c01703ca 0x2b412c8bbf0afe 0x2541f983f90156 0x14015842502ee)) (q (w 0xae00981030f82 0xcbc01281df139d 0x5ac13982b100de 0x326c14b402582e2) (w 0x9201bc1251412 0xac04c803702ee 0x88c05b85bb0bca 0x4c66485c7059a))) (q (q (w 0x1914004800503ca 0x93400b827d0532 0xae54c8940804b 0x2a2427782e90e71) (w 0xa64126403b8056 0x2c03980d680a3 0x5dc0b5823d14f6 0x39c202ec1e502e2)) (q (w 0x8c411d807705ca 0x34c11e800b005a 0x40c3f9805513de 0x17e09081251412) (w 0xb4c163883709ad 0x5ac030802b14f6 0x5c402a86b50562 0x1f44126827d0406)))))) (q (q (q (q (q (w 0x1362033c1770222 0xb1c1cb802d16da 0x13745ee82b109fe 0x27bc3c1815502ce) (w 0x27d40928a0900aa 0x1be126827d0222 0xb6545802d18f5 0xb40a68bdf057d)) (q (w 0x2b240378a7b09fe 0x4444fa805513de 0x12e2016c24d04fa 0x15fc24e84a5095e) (w 0x1bc40ce89c31c86 0xc8c3118181147a 0x1c84015803b0c56 0x5bc0ba82c100c2))) (q (q (w 0x80c01684250c9e 0x89c126827d019e 0x1f843f987d100ce 0x40c08886b50f82) (w 0x80400681c500aa 0x360f28ac90b56 0x64402e81bf00bd 0x2400681af016e)) (q (w 0x940f2801300a2 0x1f24249843a801b 0x5dc175813314ce 0x38c0b581711bae) (w 0x1ce40dc80348057 0x4c0b3816f1bae 0x285c39c402d81c6 0x13fc0a380fd0a6a)))) (q (q (q (w 0x27bc35a8a7b006a 0x13bc26a403580aa 0x375c6e387390882 0xb4390803502ea) (w 0x1404a86a1072e 0x1ad43c1802b00a2 0x4c32280e300aa 0x16006802503ca)) (q (w 0x9bc02083e9063d 0x5c432280e31bae 0x4c002803702ee 0x16124800d03ca) (w 0x25b44b98d711d7d 0x88c0b2400d91c2 0x12c0af40259992 0x2405b402b80b2))) (q (q (w 0x2b4c21a829908d2 0x140098249049a 0x5ac0218056805b 0x109c75d89ab056e) (w 0xd6490883302e2 0x9b401bc1e300ad 0x5ac6f384271d76 0x5d41b9801e8077)) (q (w 0xec41183fd104a 0x4444fa85ab0bee 0x5407782c2803f 0x21464d81711086) (w 0x209c677801e802b 0xd400a803b1062 0x1c40428077049e 0x49450481db1392))))) (q (q (q (q (w 0x4c0d4811113ea 0x29200ac2a70036 0x15f44f6809f0142 0x2a44a488711056) (w 0xaec0ba816702e2 0x16411b823b1bb2 0x40c3f080550d8e 0x20aa00fc1251412)) (q (w 0x21403b89190076 0x377413a801300e2 0xd400d801e806b 0x544b5896d0c56) (w 0x5656482a70026 0x7e108824111a5 0x23542d588d107fa 0x17dc47087bb11be))) (q (q (w 0x34fc01d8b3a806b 0x5401e803500e2 0x2b24153802d0026 0xaa00ac0050c9e) (w 0x282402a86b51d5a 0xb5415f402b824a 0x153c0c640358502 0x150c75f845d1866)) (q (w 0x30407c81f103d2 0x16475681db0056 0x1f4409289bd1412 0x4444fa81a9006a) (w 0x10621381948077 0x10f41a1880b07f2 0x1544f781631912 0x502021c125137a)))) (q (q (q (w 0xd740a6821d110e 0x150c1458c33086e 0x10c48d804f122a 0x1c4040808500ee) (w 0x4944de80350076 0x6a408887d113ea 0x117c56c40438026 0x30407c81cf03e2)) (q (w 0x1f4402c815303b6 0x26f40d485670222 0x26ac418404b824a 0x12c0428077123e) (w 0xb3c4b885670afa 0x17dc0d48043114a 0x10e0098125137a 0x1e9c3b284b30891))) (q (q (w 0x11441c0858f0f46 0xaf45a280a904f6 0x40c3f081a10576 0x2a2027c0f90c56) (w 0x8ec21b82d9039e 0x3e402780350472 0x164053815f0182 0x40c3f080550d6a)) (q (w 0x1f444fa81251412 0x259c4a988990222 0x20241f940358c56 0x24644158c89084e) (w 0xd4038808500ee 0x4c021896b12da 0x13401c40358bee 0xd7411282e10ba2)))))))) (q (q (q (q (q (q (q (w 0xf0c063403983b6 0xad414f87f50166 0x8409f40438192 0x57c1a580430356) (w 0x1fcc02a86b500b2 0xd3408887d10c46 0x40c3f08125137a 0xa7c26187f48087)) (q (w 0x10f415a845f11a6 0x1c4040807d1a7e 0x188c1a680c90086 0x2ac446f87bb11b6) (w 0x235446c821f11c2 0x26f43e8803510fe 0x40c09281110fc2 0xb40028013002a))) (q (q (w 0x3f402982c4802b 0x27d40d4864501c6 0xbc16240358222 0x4c08889f50352) (w 0xd640e88dea8087 0x2a942b385d906f2 0x277c020404d8352 0x105c085404187f2)) (q (w 0x10602083f4809f 0x41a01ac0350025 0x20aa028c0550d6a 0x21403b891904ee) (w 0xd46ee805100a7 0x1400a82a70026 0x150c02540359592 0x4945048ead0056)))) (q (q (q (w 0x20b43a6804e8057 0x1d3c02685430c3e 0xa2c143845f0f4e 0x17dc017804302fe) (w 0x27d409289bd0ca2 0x21404080710222 0xbe009807700fa 0x130401cc4370071)) (q (w 0xb0c16280c5053a 0x4fc1bc80bf0266 0x245444385431d7e 0x1f4017891b1242) (w 0x6a40158081010a 0x4944de86510bee 0xae009811113ea 0x1ad432880a7155d))) (q (q (w 0xeca017c02b00aa 0xd0c16682650012 0x9c40ac83f30c2a 0x24644158ddd084e) (w 0x1c4042807700a6 0xd4009802b005e 0x260028015005a 0xbe265803d1a11)) (q (w 0x133c4684035854e 0x188c0a1829f0172 0x235410981a30c62 0x4443e881030fe6) (w 0x73c22f85928087 0x7ac11c802106f2 0x10c0174021827e 0x57c060834b0042))))) (q (q (q (q (w 0x21fc32885f700b2 0x282402a86b511c2 0x236408887d1024a 0x8a010c8db1562) (w 0x1c469f8b3b084e 0x26f401a88db0042 0x5400488d9024a 0x145648013005a)) (q (w 0x2d40468090800b 0xcbc1278131046e 0x2722004c1e5002e 0x560928a090cbe) (w 0x162c22983bf08f9 0x2ac05883cd0f2e 0x188c12985d7033a 0x1f043158ab50612))) (q (q (w 0x1f4410189f50206 0x12f424d40218222 0x21c461586e90942 0x5ac127884f1292) (w 0x25ac771817102ee 0x25b44c3882b0042 0xa6c00a889912d2 0x282402a86b50206)) (q (w 0x4443e88203024a 0x8fc0c380090022 0x9340f2820904fa 0x2824002824904be) (w 0x862d58013024a 0x17542eb82dd1add 0x270c1a884510972 0x1eec2bf8ab51c86)))) (q (q (q (w 0x8e46a887f11be 0x234c42f8b130dd1 0x5c40bb816b107a 0x61440c800911c2) (w 0x794104823f130e 0x2824124825f049a 0x1401088dd024a 0xabc76640098026)) (q (w 0x2a010c19703da 0xa44016c82d02ee 0xd61c28854805f 0x3bc098800b02e2) (w 0x8fc162813506e6 0xbc0f2824b04fa 0x4944de800d0062 0x6a4010811113ea))) (q (q (w 0xa2c0408038801b 0x25bc666803b1866 0x256c4ba8977040e 0x26f414d800d1142) (w 0x8408887d1024a 0x2ca40bb823c801b 0x28244c3882b0242 0x25b44b385c9024a)) (q (w 0xccc49d402f92d2 0x7c40c686b1098e 0x172412b802f03d2 0x25a44b3896d12d6) (w 0xa6c006889912a6 0x40c3e080550d6a 0x6c4e4400d8042 0x126a017cee3049e)))))) (q (q (q (q (q (w 0x278c024811d09fa 0x21c461586e90942 0x25a44b6884f1292 0x5ac017889912a6) (w 0x93c098817102ee 0x40c010800d1dc6 0x49450480550d6a 0xbe1bc8044801b)) (q (w 0x34010801b01a5 0x2600280130012 0x2ad2006c41d0249 0x2aa408083af004e) (w 0x3a143c386e1109e 0x213a013c82b0026 0x5bc0b3894904a2 0x24ec013812310e2))) (q (q (w 0x924104896b0c9e 0x254c44c824d04fa 0x3a8c089402792da 0x1e643a0872505c6) (w 0x297c1a7806d0f2e 0x284416281a11276 0x1b843718aa913ea 0x2abc6d680a701fa)) (q (w 0x1dc01386510c8a 0xf5462383a91056 0x93c13c801100f6 0xabc09a81871a1a) (w 0x82413e823f055a 0x924126825f03ca 0xa6c0c98ac90026 0x4600485ab000a)))) (q (q (q (w 0x3aec21385bb07e5 0x9e459d8236804f 0x92412f81e5065e 0x4c018c1251412) (w 0xee127812a8073 0x4400480050072 0x7c40d083d88023 0x3411c805903d2)) (q (w 0x3b8a01cc1251412 0x9e4095404384f2 0xa6c01c80771056 0x259c01d89531132) (w 0x4c0088009000a 0xec00d83a88023 0x4600980050022 0x24008803b0061))) (q (q (w 0x2522002c0050026 0x3a3c43884e302de 0x28fc49d8a5f180e 0x2608d87950dc2) (w 0x28a427180470989 0x4636f878b0dc2 0x144405785c70a95 0x3c0b7842309ba)) (q (w 0x1b8451480111292 0x25b44a985f70b56 0x20aa007c93b0c8a 0x3a1407780119b02) (w 0x4c007801b82ba 0x240718aaf0c56 0x25b401f8919188e 0x1408d8ac90026))))) (q (q (q (q (w 0xa941b38ef08013 0x24413c860d01d6 0x9f40c3832f058a 0x16fc123826704c2) (w 0x2b341d4815303ca 0x27d40d48ac9000a 0x203a007c0130222 0x1dc0778843004e)) (q (w 0x76c013c071007e 0xa0c17882c303ca 0x3c127832f05a2 0x240d4811113ea) (w 0x26002811b0026 0x10c2138c870b4d 0x57c40c80711356 0x15446686b51d0a))) (q (q (w 0x46c0098009007e 0x9a004c193000a 0xa2421a84311c5e 0x4cc5648009054e) (w 0x4c02a86b502be 0x3aea007c0050236 0x26ac0b58427006e 0x132c01e88cd1032)) (q (w 0x3a140af8071001e 0xa9c002811b007e 0x15435a80091592 0x56c42a40098026) (w 0xbc44298857001f 0x79400a402785a2 0x191401381971af2 0x1e5407780e30022)))) (q (q (q (w 0x3a1408187e11592 0x2402a86b50266 0x5600980050236 0xc9c32282b50045) (w 0x98c0f2839701ce 0x23743618d7911a2 0x236447088cd1032 0x1c403e801510fe)) (q (w 0xfc00c8e8502be 0x65c002811b1592 0x1f0402a86b50536 0x282408187f30fc2) (w 0x2408887d1024a 0x3c42940158026 0xbd442b82d105ea 0x10c41d4824f065e))) (q (q (w 0x1f8414481e50402 0x38c00886450206 0x4cc00a879501de 0x2402a86b51d0a) (w 0x3e00980050236 0xe5c5b0817711a5 0x206436188d104c6 0x1c400788e1119a)) (q (w 0x1ad43c18e8502be 0x46c5648055007e 0x260098009000a 0x2aec1fa80710019) (w 0x11b41278347083e 0x1a1423483c70762 0x44f481e50d12 0x2b240098ad70bbe))))))) (q (q (q (q (q (q (w 0xd6407088248003 0x20c44078a6502ea 0x4944de80131ce2 0x17140b58268801b) (w 0x20d442584d6801f 0x5ac08b8855108e 0xea4127832f04ba 0x1d3c006800f03ca)) (q (w 0x1f407a801908be 0x38c00881a90c8a 0x3a1456482a102be 0x3f407780550d6a) (w 0x46c01f80010266 0x360098009000a 0x3445283d11141 0x4944de86450022))) (q (q (w 0x3f40718e8501de 0x402a86b50266 0x24002811b0026 0x562148cc8801b) (w 0x171c2dd82050159 0x237c007857f002a 0x236400b8645060e 0x2b245b3800111ba)) (q (w 0x3a140af881900e2 0x40c46686b50f82 0x4c08d803f00aa 0x600680050012) (w 0x4c02a86b50035 0x161402240098236 0x3afc09f88131062 0x10f4405800b084e)))) (q (q (q (w 0xd0c0158c890352 0x6a409289bd02c6 0x1604022400b8026 0x20b44098ebf027e) (w 0xbc2b3400d8352 0x26f44508207154a 0x2142007c1a9024a 0x343228171006a)) (q (w 0x4944de800b001e 0x4cc0778e85007e 0x38c0af807d00e2 0x46c02a86b50f2a) (w 0x1400080090352 0xbc09f400b8026 0x2c48d88871d7e 0x4944de80090352))) (q (q (w 0x57c03e8133007e 0x46c00080550d6a 0x242004c013000a 0xa4c4d9879107e6) (w 0x91414c8029026a 0x2e03881c101aa 0x212c41b809d027d 0xa240b881e510a2)) (q (w 0x2c0078021001a 0x3bc3398125137a 0x3bc00881a900fa 0x4cc742803f02be) (w 0x4c08684210236 0x2600080050012 0x8414486450049 0x10840af80170016))))) (q (q (q (q (w 0x1408d8013021a 0xd5c2b5400b8002 0x8cc11780ab072e 0x237406985c916aa) (w 0x4443ce81030f82 0x2364558811915f6 0x36470807111b6 0x2c00684270039)) (q (w 0x57c40c88cd00e2 0x2ac446c8e85007e 0x444210879d0012 0x14000811b021a) (w 0x1e5412a40018026 0x2002c10d0842 0x3f412a4009829e 0x1404071400b80b2))) (q (q (w 0x343248000801b 0x1e0c3248712801b 0x326c000805502d6 0x3400980850012) (w 0x1d40b88856801b 0x1dc419864312f2 0x1ad432480e3014e 0xa12007c01300aa)) (q (w 0x11d4076835b0822 0xbac02d836d06ee 0x4607181110fa2 0x208c0348333184d) (w 0x440bb88311026 0x1ad40ab864901c6 0xf542ae8055000a 0x1dc040807d001e)))) (q (q (q (w 0x4c004800d0016 0x5600086430b56 0x2c41fc822f01fd 0x40c3e085c90ffa) (w 0x12ac2738480802f 0xa2c612858b00d6 0xcc4188cef1046 0x153c2fc801102ee)) (q (w 0xf542ae80170b92 0x40c3f9808100fa 0x46457d81110fa2 0x55c03b802d0c86) (w 0x2c00a8649000a 0x4004800d001e 0x1484196400f8026 0x3c7388177129a))) (q (q (w 0x192400281570c86 0x400680130016 0x1dc1a48040800b 0x16402d878b00e2) (w 0x38c07e86430206 0x394c411400b8c92 0x12fc0bb8811072e 0x5bc280807100ee)) (q (w 0x1432480e30016 0x400680090026 0x2e1088240800b 0x36032801f11a1) (w 0x2354001864311bd 0x238446985f70b56 0xe00688d10016 0x34fc001806304a9)))))) (q (q (q (w 0x2400280010026 0x122c07984d48007 0x11041bd840703fe 0x23443f384e30f8e) (w 0x1543c183d511aa 0x4001864901c6 0x16ac004800511c2 0x2c1ef88d28017)) (q (w 0x192407180550f06 0x2400288e10002 0xcd420380dc8017 0x1f9c1e284e30882) (w 0x21fc2ae88d311a2 0x1e0c35a83d511aa 0x192407188dd00aa 0x2c1ef88db11c2))) (q (q (w 0x238446e80550f06 0xc32480e30012 0x8d2001c0050002 0x234c51383290146) (w 0xf7c3dd88df01c6 0x1543c587e10f06 0xc2fb86430206 0x14470864901c6)) (w 0x1c000855d0012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h80 h94 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2485004 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3882,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z2019,(R Z2881 u55 55)⟩,⟨⟨(R u15 Z317 15),Z3984,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u57 Z1239 57),(R Z2195 u59 59),Z3220⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,Z1455,Z2367,Z3536⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2653,Z3738⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3907,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2044,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z372,Z4009,Z372,Z372⟩,(R u18 Z1296 18),Z2241,Z3318⟩,⟨⟨(R u15 Z621 15),Z4113,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1510,(R u63 Z2399 63),Z3582⟩,⟨Z922,Z1867,Z2692,Z3792⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3926,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1161,(R u57 Z2076 57),(R Z3015 u121 121)⟩,⟨⟨(R u1 Z420 1),Z4029,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),Z2266,Z3385⟩,⟨⟨(R (R Z668 u79 79) u109 109),(R Z4131 u109 109),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,(R u98 Z1737 98),Z2488,Z3635⟩,⟨Z966,(R u34 Z1917 34),(R Z2749 u119 119),Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3945,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,(R u34 Z2137 34),(R Z3096 u59 59)⟩,⟨⟨(R Z484 u2 2),Z4049,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1415 u32 32),Z2331,Z3462⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z4150,(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R u15 Z749 15) u16 16) u31 31)⟩,Z1778,Z2598,Z3688⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2782,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,Z2026,Z2897⟩,⟨⟨Z330,Z3994,Z330,Z330⟩,(R u57 Z1248 57),Z2223,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z563 u79 79),Z4095,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1473 u31 31) u61 61),Z2371,Z3542⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),Z2657,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3911,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1126 u94 94),Z2051,Z2965⟩,⟨⟨(R Z377 u16 16),Z4015,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1306 18),Z2245,Z3325⟩,⟨⟨(R u15 Z630 15),Z4117,(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z1522 u32 32),Z2446,Z3591⟩,⟨Z935,Z1877,Z2699,Z3800⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1179 u95 95) u119 119),Z2086,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u123 Z1371 123),Z2273,Z3403⟩,⟨⟨(R Z692 u16 16),Z4135,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1746,(R (R Z2538 u97 97) u121 121),Z3642⟩,⟨(R u18 Z973 18),(R u98 Z1937 98),Z2755,Z3831⟩⟩,⟨⟨⟨Z262,(R Z3951 u109 109),Z262,Z262⟩,(R u96 Z1217 96),(R u98 Z2157 98),(R u123 Z3105 123)⟩,⟨⟨(R u15 Z513 15),(R Z4055 u109 109),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u96 Z1425 96),Z2336,Z3467⟩,⟨⟨(R u80 Z816 80),Z4154,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1791,(R (R Z2619 u55 55) u59 59),Z3704⟩,⟨Z1027,Z1991,Z2793,Z3862⟩⟩⟩,⟨⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z1074,Z2030,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z342,(R Z3998 u109 109),Z342,Z342⟩,Z1262,Z2229,(R u63 Z3265 63)⟩,⟨⟨Z573,(R Z4104 u109 109),Z573,Z573⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2380 u109 109),Z3559⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2671,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,Z2057,(R u57 Z2972 57)⟩,⟨⟨(R u80 Z388 80),Z4020,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u82 Z1329 82),Z2254,Z3333⟩,⟨⟨(R u15 Z634 15),Z4122,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2458 u16 16),Z3601⟩,⟨Z940,(R (R Z1900 u97 97) u109 109),(R (R Z2722 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3935,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,(R u34 Z2119 34),Z3071⟩,⟨⟨(R u65 Z443 65),(R Z4040 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,Z2285,Z3432⟩,⟨⟨(R u80 Z701 80),Z4140,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1763,(R u34 (R u18 Z2560 18) 34),Z3661⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z2762,Z3837⟩⟩,⟨⟨⟨Z300,Z3955,Z300,Z300⟩,Z1224,Z2166,(R Z3123 u128 128)⟩,⟨⟨(R u15 Z519 15),Z4059,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u96 Z1432 96),Z2341,Z3493⟩,⟨⟨(R u96 (R u80 Z820 80) 96),Z4160,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,(R Z1796 u97 97),(R u123 Z2629 123),Z3719⟩,⟨Z1039,(R Z2007 u119 119),Z2802,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3901,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2040,(R u57 Z2920 57)⟩,⟨⟨(R Z352 u79 79),Z4005,(R Z352 u79 79),(R Z352 u79 79)⟩,(R Z1285 u121 121),Z2235,(R u63 Z3270 63)⟩,⟨⟨Z615,Z4108,Z615,Z615⟩,Z1506,(R u63 (R u15 Z2392 15) 63),Z3575⟩,⟨(R u82 Z912 82),Z1854,Z2680,Z3774⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,(R (R Z1154 u31 31) u55 55),Z2065,Z3007⟩,⟨⟨Z406,Z4025,Z406,Z406⟩,Z1344,Z2258,Z3341⟩,⟨⟨Z650,(R Z4126 u109 109),Z650,Z650⟩,(R u34 Z1719 34),(R u80 Z2474 80),Z3613⟩,⟨Z961,(R u34 Z1910 34),Z2733,Z3813⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3941,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1192,(R u34 Z2128 34),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1403,(R Z2300 u61 61),Z3445⟩,⟨⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z4144,(R (R (R u15 Z745 15) u16 16) u31 31),(R (R (R u15 Z745 15) u16 16) u31 31)⟩,Z1768,(R u98 (R u82 Z2586 82) 98),Z3682⟩,⟨(R u82 Z1007 82),Z1965,Z2776,Z3842⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3960,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 Z1228 96),Z2179,(R Z3198 u61 61)⟩,⟨⟨(R u15 Z529 15),Z4064,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u96 Z1439 96),Z2345,Z3505⟩,⟨⟨(R u80 (R Z825 u79 79) 80),Z4167,(R u80 (R Z825 u79 79) 80),(R u80 (R Z825 u79 79) 80)⟩,(R u34 Z1802 34),Z2636,Z3729⟩,⟨Z1048,Z2011,Z2871,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2020,(R Z2882 u55 55)⟩,⟨⟨(R u15 Z318 15),Z3985,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u57 Z1242 57),(R Z2196 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,(R (R Z1469 u31 31) u61 61),Z2368,Z3538⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),Z2654,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3908 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),Z2045,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R Z374 u16 16),Z4010,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1297 18),Z2242,Z3319⟩,⟨⟨(R u15 Z622 15),(R Z4114 u109 109),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1519,(R u63 (R u15 Z2401 15) 63),Z3585⟩,⟨Z924,Z1872,Z2695,Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3928,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1167,Z2077,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4030,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),Z2268,Z3392⟩,⟨⟨(R (R Z670 u79 79) u109 109),(R Z4132 u109 109),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,(R u98 Z1739 98),(R u57 Z2499 57),Z3637⟩,⟨Z967,(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125),Z3828⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3947,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1213 96),(R u98 Z2148 98),(R u123 Z3099 123)⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,(R Z1420 u32 32),Z2332,Z3463⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4151,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1779,Z2610,Z3691⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),Z2783,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3890,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,Z2027,Z2898⟩,⟨⟨Z332,Z3995,Z332,Z332⟩,(R u57 Z1251 57),Z2224,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R Z564 u79 79),Z4099,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1490,Z2374,Z3543⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),Z2664,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3912,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2053,(R u57 Z2966 57)⟩,⟨⟨(R Z378 u16 16),Z4016,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1316 82),Z2250,Z3327⟩,⟨⟨(R u15 Z631 15),Z4118,(R u15 Z631 15),(R u15 Z631 15)⟩,(R Z1526 u32 32),Z2449,Z3595⟩,⟨Z936,Z1881,Z2700,Z3801⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3932,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1180 u95 95) u119 119),Z2094,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,(R u123 Z1376 123),Z2274,Z3405⟩,⟨⟨(R Z693 u16 16),Z4136,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1751,(R (R Z2539 u97 97) u121 121),Z3644⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),Z2756,Z3832⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3952,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1218,(R u98 Z2158 98),(R u123 Z3106 123)⟩,⟨⟨Z515,Z4056,Z515,Z515⟩,(R u96 Z1426 96),Z2337,Z3488⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z4156,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,(R Z1793 u97 97),(R (R Z2620 u55 55) u59 59),Z3706⟩,⟨Z1032,Z1997,Z2794,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3898,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z2031,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z345,Z3999,Z345,Z345⟩,Z1267,Z2230,(R u63 Z3266 63)⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 Z2385 63),Z3560⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z2673,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3917,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1141,Z2059,Z2991⟩,⟨⟨(R u80 Z396 80),Z4022,(R u80 Z396 80),(R u80 Z396 80)⟩,(R Z1337 u94 94),Z2255,Z3335⟩,⟨⟨Z637,Z4123,Z637,Z637⟩,(R u34 (R u1 Z1666 1) 34),(R Z2459 u16 16),Z3602⟩,⟨Z948,(R (R Z1903 u97 97) u109 109),(R (R Z2724 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3936,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,(R u34 Z2122 34),Z3082⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1397,Z2294,Z3434⟩,⟨⟨(R u80 Z712 80),Z4141,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1764,(R u34 (R u18 Z2561 18) 34),Z3663⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z2763,Z3839⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3956,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u96 Z1225 96),Z2170,Z3177⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,(R u96 Z1433 96),Z2342,Z3495⟩,⟨⟨(R u80 Z821 80),Z4161,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1799,Z2630,Z3721⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),Z2804,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3902,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2041,(R u57 Z2921 57)⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,Z1288,Z2236,(R u63 Z3272 63)⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1507,(R u63 Z2394 63),Z3577⟩,⟨(R u82 Z914 82),Z1860,Z2681,Z3784⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2067 57),Z3010⟩,⟨⟨(R u1 Z411 1),Z4026,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1349,Z2259,Z3359⟩,⟨⟨Z652,(R Z4127 u109 109),Z652,Z652⟩,(R u34 (R Z1729 u2 2) 34),(R u80 Z2476 80),Z3620⟩,⟨Z962,(R u34 Z1911 34),Z2736,Z3816⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3942,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1198,(R u34 Z2131 34),(R Z3093 u59 59)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1404,(R Z2302 u61 61),Z3451⟩,⟨⟨(R (R u15 Z746 15) u16 16),Z4145,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,Z1769,(R u98 (R u82 Z2587 82) 98),Z3683⟩,⟨(R u82 Z1008 82),Z1971,Z2778,Z3848⟩⟩,⟨⟨⟨Z310,Z3981,Z310,Z310⟩,Z1231,Z2185,(R Z3199 u61 61)⟩,⟨⟨(R u15 Z530 15),Z4079,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1444,Z2349,Z3517⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R Z2643 u119 119),Z3733⟩,⟨Z1051,Z2013,Z2872,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2021,(R Z2883 u55 55)⟩,⟨⟨(R u15 Z320 15),Z3986,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u57 Z1245 57),(R u123 Z2204 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4091,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1470 u31 31) u61 61),Z2369,Z3539⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2655,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2046,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R Z375 u16 16),Z4013,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u18 Z1299 18),Z2243,Z3321⟩,⟨⟨Z624,Z4115,Z624,Z624⟩,Z1520,(R u63 (R u15 Z2402 15) 63),Z3587⟩,⟨Z926,Z1874,Z2696,Z3794⟩⟩,⟨⟨⟨Z194,Z3929,Z194,Z194⟩,(R Z1176 u95 95),(R u57 Z2080 57),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4032,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3395⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,(R u98 Z1740 98),Z2511,Z3639⟩,⟨Z970,(R u98 Z1932 98),(R (R Z2752 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨Z249,Z3949,Z249,Z249⟩,Z1215,(R u98 Z2151 98),(R u123 Z3100 123)⟩,⟨⟨(R Z507 u66 66),Z4053,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u96 Z1421 96),Z2333,Z3464⟩,⟨⟨(R u80 Z814 80),Z4152,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1789,(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨Z1023,Z1985,Z2787,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3891,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1071,Z2028,Z2901⟩,⟨⟨Z333,Z3996,Z333,Z333⟩,(R u57 Z1254 57),Z2226,(R u63 Z3235 63)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,(R (R Z1494 u94 94) u95 95),Z2375,Z3545⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),Z2665,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3913,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,Z2054,(R u57 Z2968 57)⟩,⟨⟨(R u80 Z381 80),Z4017,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u82 Z1322 82),Z2252,Z3328⟩,⟨⟨(R u15 Z632 15),Z4119,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u96 (R u80 Z1649 80) 96),Z2456,Z3596⟩,⟨Z937,Z1882,Z2719,Z3803⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3933,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4038,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u123 Z1383 123),Z2281,Z3412⟩,⟨⟨(R Z694 u16 16),Z4137,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1752,(R u34 (R u18 Z2551 18) 34),Z3649⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2757,Z3833⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3953,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1222 96),(R u98 Z2160 98),Z3111⟩,⟨⟨(R u15 Z517 15),Z4057,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u96 Z1427 96),Z2338,Z3489⟩,⟨⟨(R u80 Z818 80),Z4157,(R u80 Z818 80),(R u80 Z818 80)⟩,(R Z1794 u97 97),(R u123 Z2622 123),Z3716⟩,⟨Z1037,(R (R Z2005 u111 111) u119 119),Z2795,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3899,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),Z2034,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z347 u79 79),Z4000,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1273,Z2231,(R u63 Z3267 63)⟩,⟨⟨(R Z588 u16 16),Z4106,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1498 u94 94) u125 125),(R u63 Z2388 63),Z3572⟩,⟨(R u82 Z909 82),Z1850,Z2678,Z3765⟩⟩,⟨⟨⟨Z139,Z3918,Z139,Z139⟩,(R (R Z1151 u31 31) u55 55),Z2063,Z3003⟩,⟨⟨(R u80 Z399 80),Z4023,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1341,Z2256,Z3337⟩,⟨⟨Z638,(R Z4124 u109 109),Z638,Z638⟩,(R u34 (R u1 Z1668 1) 34),(R Z2460 u16 16),Z3603⟩,⟨Z949,Z1905,(R (R Z2726 u55 55) u61 61),Z3809⟩⟩,⟨⟨⟨Z218,Z3938,Z218,Z218⟩,Z1188,(R u34 Z2125 34),Z3085⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1398,(R Z2297 u61 61),Z3437⟩,⟨⟨(R Z722 u94 94),Z4142,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1765,(R u98 (R u82 Z2577 82) 98),Z3665⟩,⟨(R u82 Z998 82),Z1958,Z2767,Z3840⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3957,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u96 Z1226 96),Z2172,Z3190⟩,⟨⟨(R u15 Z524 15),Z4061,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u96 Z1437 96),Z2343,Z3496⟩,⟨⟨(R u96 (R u80 Z822 80) 96),Z4163,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,(R u34 Z1800 34),(R u123 Z2634 123),Z3722⟩,⟨Z1044,(R (R Z2009 u111 111) u119 119),Z2805,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3904,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),Z2042,(R u57 Z2922 57)⟩,⟨⟨Z365,Z4007,Z365,Z365⟩,(R u18 Z1290 18),Z2239,(R Z3290 u32 32)⟩,⟨⟨(R u15 Z619 15),Z4110,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1508,(R u63 Z2396 63),Z3578⟩,⟨(R u82 (R Z916 u66 66) 82),Z1862,Z2690,Z3787⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3923,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1156,(R u57 Z2070 57),(R Z3012 u121 121)⟩,⟨⟨(R u1 Z414 1),Z4027,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1355,Z2261,Z3363⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R Z4128 u109 109),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,(R u98 Z1735 98),(R u80 Z2479 80),Z3632⟩,⟨Z964,(R u34 Z1912 34),(R (R Z2747 u119 119) u125 125),Z3817⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3943,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1208 u32 32),(R u34 Z2134 34),(R Z3094 u59 59)⟩,⟨⟨Z471,Z4046,Z471,Z471⟩,Z1410,Z2329,Z3452⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z4146,(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,Z1770,Z2594,Z3684⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z2779,Z3849⟩⟩,⟨⟨⟨(R u15 Z314 15),Z3982,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1235,(R Z2191 u59 59),(R Z3200 u61 61)⟩,⟨⟨(R u15 Z531 15),Z4081,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1447,Z2351,Z3521⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2647,Z3735⟩,⟨Z1052,Z2016,Z2878,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,Z2025,(R Z2884 u55 55)⟩,⟨⟨Z323,Z3993,Z323,Z323⟩,Z1247,(R Z2218 u111 111),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z561 u79 79),Z4093,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1471 u31 31) u61 61),Z2370,Z3540⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2656,Z3745⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),Z2047,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z376,Z4014,Z376,Z376⟩,(R u18 Z1303 18),Z2244,Z3323⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,(R Z1521 u32 32),Z2435,Z3589⟩,⟨Z934,Z1875,Z2697,Z3799⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3930 u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2083 57),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4033,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,Z2272,Z3397⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2537 u97 97),Z3641⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z2753,Z3830⟩⟩,⟨⟨⟨Z261,Z3950,Z261,Z261⟩,(R u96 Z1216 96),(R u98 Z2154 98),(R u123 Z3101 123)⟩,⟨⟨Z512,Z4054,Z512,Z512⟩,Z1423,Z2335,Z3465⟩,⟨⟨(R u96 (R u80 Z815 80) 96),Z4153,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,Z1790,(R (R Z2616 u55 55) u59 59),Z3703⟩,⟨Z1025,Z1988,Z2788,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3895,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1072,Z2029,Z2904⟩,⟨⟨Z336,(R Z3997 u109 109),Z336,Z336⟩,Z1256,Z2228,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z568,Z4103,Z568,Z568⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2377 u109 109),Z3553⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2670,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3914,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,Z2056,(R u57 Z2969 57)⟩,⟨⟨(R u80 Z387 80),Z4018,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1323 82),Z2253,Z3331⟩,⟨⟨(R u15 Z633 15),Z4120,(R u15 Z633 15),(R u15 Z633 15)⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z2457 u16 16),Z3598⟩,⟨Z938,Z1894,(R (R Z2721 u55 55) u61 61),Z3805⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3934,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2117,(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1388 u95 95),Z2283,Z3417⟩,⟨⟨(R Z695 u16 16),Z4139,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1754,(R u34 (R u18 Z2557 18) 34),Z3651⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2761,Z3835⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3954,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1223 96),(R u98 Z2161 98),Z3117⟩,⟨⟨(R u15 Z518 15),Z4058,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1428,Z2339,Z3491⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4158,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,(R Z1795 u97 97),(R u123 Z2628 123),Z3718⟩,⟨Z1038,(R Z2006 u111 111),Z2799,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3900,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),Z2039,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),Z4002,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1283 u121 121),Z2233,(R u63 Z3269 63)⟩,⟨⟨(R Z590 u16 16),Z4107,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3574⟩,⟨(R u82 Z910 82),Z1852,Z2679,Z3773⟩⟩,⟨⟨⟨Z146,Z3920,Z146,Z146⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3004⟩,⟨⟨Z402,(R Z4024 u109 109),Z402,Z402⟩,Z1343,Z2257,Z3339⟩,⟨⟨Z643,(R Z4125 u109 109),Z643,Z643⟩,(R u34 (R u1 Z1669 1) 34),(R Z2461 u16 16),Z3604⟩,⟨Z950,(R u34 Z1906 34),Z2732,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3939,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,(R u34 Z2126 34),Z3091⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1402,(R Z2299 u61 61),Z3439⟩,⟨⟨(R u15 Z735 15),Z4143,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1766,(R u98 (R u82 Z2583 82) 98),Z3670⟩,⟨(R u82 Z1000 82),Z1962,Z2768,Z3841⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3959,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1227,Z2174,Z3193⟩,⟨⟨(R u15 Z525 15),Z4063,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u96 Z1438 96),Z2344,Z3500⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z4164,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,(R u34 Z1801 34),(R u123 Z2635 123),Z3724⟩,⟨Z1046,(R (R Z2010 u111 111) u119 119),Z2859,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3906,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z2043,(R u57 Z2932 57)⟩,⟨⟨Z369,Z4008,Z369,Z369⟩,(R u18 Z1293 18),Z2240,Z3317⟩,⟨⟨(R u15 Z620 15),Z4112,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1509,(R u63 (R u15 Z2398 15) 63),Z3579⟩,⟨Z917,Z1866,Z2691,Z3789⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3924,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1158,(R u57 Z2074 57),(R Z3013 u121 121)⟩,⟨⟨(R u1 Z417 1),Z4028,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),Z2265,Z3384⟩,⟨⟨(R (R Z667 u79 79) u109 109),(R Z4129 u109 109),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,(R u98 Z1736 98),(R (R Z2482 u111 111) u128 128),Z3633⟩,⟨Z965,(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3944,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1210 96),(R u34 Z2135 34),(R Z3095 u59 59)⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,Z1414,Z2330,Z3460⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z4149,(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,Z1777,Z2597,Z3686⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),Z2781,Z3854⟩⟩,⟨⟨⟨(R u15 Z315 15),Z3983,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1236,(R Z2193 u59 59),(R Z3201 u61 61)⟩,⟨⟨Z532,(R Z4083 u109 109),Z532,Z532⟩,Z1453,Z2354,Z3524⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1812 34),Z2652,Z3737⟩,⟨Z1053,Z2018,(R Z2880 u55 55),Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
