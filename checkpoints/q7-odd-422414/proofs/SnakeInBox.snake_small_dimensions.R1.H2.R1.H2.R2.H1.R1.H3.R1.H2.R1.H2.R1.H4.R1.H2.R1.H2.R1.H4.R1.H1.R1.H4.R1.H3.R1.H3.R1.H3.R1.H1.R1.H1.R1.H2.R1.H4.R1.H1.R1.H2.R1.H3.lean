import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2404215 : Store4 := (node (node (node (node (node (lf 155659) (lf 15906218125) (lf 972895731106496662) (lf 3277117)) (node (lf 88520417992841) (lf 16711606441) (lf 14967038111) (lf 3449251)) (node (lf 1269787) (lf 1745101) (lf 1941613) (lf 100066161770526)) (node (lf 1008894837821472912) (lf 114362766901390) (lf 2072701) (lf 136351925076026))) (node (node (lf 13355786375) (lf 62126769446953) (lf 136903762043093) (lf 3162443)) (node (lf 12013756563) (lf 1414163272302936090) (lf 13060754226330580041762) (lf 10939924496)) (node (lf 85837127663781805736280084) (lf 5436416071) (lf 7584194665) (lf 12482723875)) (node (lf 1876137) (lf 14027399313) (lf 3227907) (lf 16912449603))) (node (node (lf 1812062219) (lf 102816619602099) (lf 8265118743802991411352) (lf 3318163)) (node (lf 30238650327047) (lf 68723839311925) (lf 127558852821190) (lf 10200834072)) (node (lf 1318945) (lf 8560262142083443769480) (lf 7852417075) (lf 16912769148)) (node (lf 1384615) (lf 5839151123) (lf 3424537) (lf 16107044965))) (node (node (lf 112711552868493) (lf 1499191) (lf 8389369941) (lf 3244397)) (node (lf 100615985488007) (lf 175926223011888) (lf 9150666052579048063144) (lf 1335324)) (node (lf 53330676293661) (lf 15906480331) (lf 1135043461982748852) (lf 117659958689846)) (node (lf 837764100167843978) (lf 14832836821) (lf 3326245) (lf 837764100167843978)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 53332287348821) (lf 3440961)) (node (lf 7674638256168252850316) (lf 16711590041) (lf 1585320401323098192) (lf 3219847)) (node (lf 3959660571) (lf 1630279) (lf 16175177901) (lf 117658348077086)) (node (lf 352291) (lf 1712209) (lf 1711436585662906428) (lf 123158187999296))) (node (node (lf 11208417415) (lf 132504104607917) (lf 123709622509721) (lf 3211601)) (node (lf 10182981059645284720658) (lf 1126003273486450842) (lf 893029) (lf 105562780467216)) (node (lf 1288047087694594070) (lf 7047159881) (lf 7584161841) (lf 14362001443)) (node (lf 1026919682631073954) (lf 132506252353741) (lf 3350935) (lf 126458199326806))) (node (node (lf 5033517067) (lf 837768498751226002) (lf 9150593986187708924056) (lf 3473761)) (node (lf 87421443301523) (lf 106115557187765) (lf 127008761233574) (lf 102264782405656)) (node (lf 53328528793629) (lf 1663115) (lf 203416228479026) (lf 548910)) (node (lf 15637815465) (lf 117661972979858) (lf 3490077) (lf 16912449637))) (node (node (lf 25840603750411) (lf 1396146124410372118) (lf 68725987057693) (lf 3285391)) (node (lf 6715326495144419672198) (lf 12953559201) (lf 16846266595) (lf 12885426204)) (node (lf 53330676293649) (lf 14027432077) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 3277107) (lf 4094042157)))) (node (node (node (lf 89070240874630) (lf 3154436111) (lf 53332287348761) (lf 3178821)) (node (lf 1543675923) (lf 16711491737) (lf 12986944727638820388896) (lf 3441021)) (node (lf 2080595979) (lf 15503794375) (lf 139104396091565) (lf 126454441230366)) (node (lf 1400995) (lf 53331750363153) (lf 1139548161054703804) (lf 131954281152576))) (node (node (lf 40134926082057) (lf 132503030800529) (lf 136904298930389) (lf 3490135)) (node (lf 17044108140563) (lf 1548349) (lf 1941733) (lf 9664503824)) (node (lf 88521357615247) (lf 15638012103) (lf 132507057856721) (lf 1876131)) (node (lf 127005875298439) (lf 123709085524113) (lf 3514795) (lf 15033213024))) (node (node (lf 11476787339) (lf 4094074901) (lf 190221686292506) (lf 3162467)) (node (lf 100615985504407) (lf 139100906021037) (lf 108807456308923179341512744) (lf 123155503644696)) (node (lf 35736342749201) (lf 7315497035) (lf 8389566549) (lf 1876014)) (node (lf 1400875) (lf 5973385299) (lf 3440927) (lf 138553901154406))) (node (node (lf 87420906365063) (lf 100617260679318) (lf 123160135106764) (lf 3424627)) (node (lf 10330573015638421454868) (lf 614467) (lf 15906463915) (lf 1875996)) (node (lf 106113677910161) (lf 8707854109071898132620) (lf 136905641238745) (lf 105565599039546)) (node (lf 11879686315) (lf 1540279456911474710) (lf 3424567) (lf 11879686315)))) (node (node (node (lf 2617368583) (lf 35737416622097) (lf 66526963769417) (lf 3293509)) (node (lf 5570224147) (lf 1531963) (lf 1013431976714698912) (lf 83572547584016)) (node (lf 102815008776331) (lf 15503909063) (lf 925743) (lf 376867)) (node (lf 1384611) (lf 16174948557) (lf 2056415) (lf 15033172035))) (node (node (lf 900812294115631238) (lf 1466419) (lf 123709622395033) (lf 3440987)) (node (lf 47832447000599) (lf 68723570860085) (lf 6913024071) (lf 136349106503696)) (node (lf 999887088878043286) (lf 14027399305) (lf 132506990739632) (lf 16107462768)) (node (lf 3288670247) (lf 1728595) (lf 3178773) (lf 136354475212896))) (node (node (lf 13624500363) (lf 1548469) (lf 6510321749) (lf 3342691)) (node (lf 118209782161559) (lf 1135011022429913260) (lf 136904835915977) (lf 136349643374616)) (node (lf 35736342732825) (lf 7315628109) (lf 139104933028021) (lf 16912449582)) (node (lf 102815948431499) (lf 14564368595) (lf 3195173) (lf 102815948431499))) (node (node (lf 10671480967) (lf 12953510057) (lf 15101321431) (lf 3252619)) (node (lf 10805780617) (lf 11953940565911115726914) (lf 137454793015466) (lf 16912449564)) (node (lf 123705863905425) (lf 14966988999) (lf 136905574121688) (lf 12483076154)) (node (lf 11879686285) (lf 119311441649815) (lf 3391803) (lf 11879686285))))) (node (node (node (node (lf 9518817198302440800262) (lf 8707709976289488486540) (lf 999917878962077846) (lf 3350935)) (node (lf 6493974569610265067656) (lf 16711606425) (lf 1826975) (lf 3506553)) (node (lf 32437673631771) (lf 1876173) (lf 13429734148748914294828) (lf 102265185058846)) (node (lf 1008911880453079192) (lf 122059750981774) (lf 68727329235005) (lf 138550948364346))) (node (node (lf 10134610055) (lf 62126769446929) (lf 119311441764505) (lf 3195211)) (node (lf 14161240211) (lf 1414162721943142426) (lf 126459139874978) (lf 9664053264)) (node (lf 85837127663781805736280076) (lf 5973352521) (lf 7584194641) (lf 12483584058)) (node (lf 1482925) (lf 16175079633) (lf 3260675) (lf 123159664394326))) (node (node (lf 5033287691) (lf 102816485367955) (lf 9150593986187843240088) (lf 3375457)) (node (lf 47830836371463) (lf 68723839311917) (lf 127558852821158) (lf 10939990040)) (node (lf 18144022470681) (lf 1663051) (lf 203417436569682) (lf 12214255662)) (node (lf 15637749927) (lf 679955) (lf 3490073) (lf 16108003440))) (node (node (lf 112161729912970) (lf 170427993702438) (lf 8389369933) (lf 3309933)) (node (lf 118208171532423) (lf 175926223011872) (lf 8855486620552901755048) (lf 376860)) (node (lf 35736342700049) (lf 13758980237) (lf 1117027413064843444) (lf 123157516910646)) (node (lf 1417261) (lf 16443449557) (lf 3326251) (lf 1417261)))) (node (node (node (lf 1204363) (lf 3288719375) (lf 48934106603545) (lf 3506497)) (node (lf 7674638256168252850312) (lf 12953395353) (lf 1585320401323098144) (lf 3375485)) (node (lf 32437673615379) (lf 56630687899719) (lf 16980484301) (lf 123155906297886)) (node (lf 417827) (lf 62128917192781) (lf 1711436585126035516) (lf 12885729344))) (node (node (lf 13355901063) (lf 132503030833297) (lf 136903762043081) (lf 3359063)) (node (lf 10182981059645553156114) (lf 1126003273486385306) (lf 958565) (lf 9664225296)) (node (lf 1288047087694594062) (lf 7047028745) (lf 7583965233) (lf 14362632278)) (node (lf 1368103) (lf 123709085556881) (lf 3416479) (lf 131955757547606))) (node (node (lf 10403029131) (lf 1482805) (lf 6241804315) (lf 3490145)) (node (lf 100615582834835) (lf 106115557187757) (lf 1908841) (lf 105563317338136)) (node (lf 18144022437905) (lf 1679437) (lf 2007157) (lf 14362001454)) (node (lf 1384585) (lf 14228807826) (lf 3522845) (lf 16913309820))) (node (node (lf 25840603750407) (lf 12282388647) (lf 105181121531399715324264476) (lf 3457393)) (node (lf 7895918115861830975622) (lf 12953460897) (lf 15906660555) (lf 548892)) (node (lf 88521357598865) (lf 15906611405) (lf 206716307144808) (lf 131953610063926)) (node (lf 7315267629) (lf 1761367) (lf 3309875) (lf 7315267629)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 48934106505241) (lf 3195205)) (node (lf 1812111379) (lf 864791196094234776) (lf 123710025212113) (lf 3506557)) (node (lf 3959676955) (lf 13490512007) (lf 132507057627309) (lf 131951999451166)) (node (lf 1466531) (lf 62128917192721) (lf 1139548161054572732) (lf 136352327729216))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 123709622493337) (lf 3539287)) (node (lf 17044108140551) (lf 35738222026805) (lf 2007269) (lf 15369109520)) (node (lf 122606352326811) (lf 13490512009) (lf 132507057856689) (lf 15435874339)) (node (lf 819747502366670982) (lf 132505178546321) (lf 3547567) (lf 15369764960))) (node (node (lf 13624270987) (lf 7852171285) (lf 190221686226970) (lf 3195235)) (node (lf 118208171548823) (lf 139101174472885) (lf 136905372803303) (lf 15369175064)) (node (lf 53328528793617) (lf 6241787981) (lf 8389566517) (lf 15435874350)) (node (lf 32438747504683) (lf 6241853525) (lf 3490079) (lf 136355548954736))) (node (node (lf 9731956871) (lf 12953510069) (lf 138553499295956) (lf 3506547)) (node (lf 10330573011789929414664) (lf 680003) (lf 16846184651) (lf 15435874332)) (node (lf 123705863954577) (lf 14027415751) (lf 16712114409) (lf 12482797626)) (node (lf 12684992683) (lf 1540279456911376406) (lf 3506487) (lf 12684992683)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 53332287234073) (lf 3342661)) (node (lf 10403111059) (lf 33539064487963) (lf 1013431976446263456) (lf 9663905808)) (node (lf 86871821664394) (lf 14430036103) (lf 843823) (lf 1335342)) (node (lf 1417379) (lf 14027432081) (lf 2048222) (lf 15435874371))) (node (node (lf 900812294652502150) (lf 3959873587) (lf 136904298930329) (lf 3490139)) (node (lf 30238650327059) (lf 68723570860077) (lf 128108608643271) (lf 138548129792016)) (node (lf 999887088878043278) (lf 15638143177) (lf 132506990543024) (lf 16643981347)) (node (lf 3288670217) (lf 5839167571) (lf 3227925) (lf 138553498501216))) (node (node (lf 15944059559947) (lf 1482901) (lf 6510321741) (lf 3309929)) (node (lf 100615985488019) (lf 1135012671898681516) (lf 136904835915945) (lf 138548666662936)) (node (lf 53328528777241) (lf 7315496973) (lf 136905641074869) (lf 102266795671606)) (node (lf 12550774955) (lf 14832804051) (lf 3227941) (lf 12550774955))) (node (node (lf 711647915559436422) (lf 12953510041) (lf 1843423) (lf 3375481)) (node (lf 14563942553) (lf 1679561) (lf 129757540335786) (lf 10603487262)) (node (lf 123708011454617) (lf 14027382927) (lf 2072827) (lf 15369453626)) (node (lf 15906250925) (lf 118211661586583) (lf 3440955) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 26941189349415) (lf 999917328870719638) (lf 3375425)) (node (lf 7674566190327676371080) (lf 12953493657) (lf 1843297) (lf 3539321)) (node (lf 2080612379) (lf 1876181) (lf 16980517101) (lf 105563719991326)) (node (lf 1008911880453079184) (lf 122059750949006) (lf 1711436585663037532) (lf 12885450816))) (node (node (lf 11208351879) (lf 91882494582086001678942224) (lf 123709622509769) (lf 3244363)) (node (lf 14161436819) (lf 103916399648923) (lf 827491) (lf 100065222246416)) (node (lf 1302559) (lf 7047094345) (lf 7584194609) (lf 12885426211)) (node (lf 1876141) (lf 15101206673) (lf 3293443) (lf 14362124374))) (node (node (lf 2885902347) (lf 102816619585683) (lf 9150562459341049888920) (lf 3408225)) (node (lf 47832447049751) (lf 68723839311901) (lf 1044962122311188646) (lf 10200924184)) (node (lf 18144022470673) (lf 1486229663507824650) (lf 203417436569650) (lf 12482723886)) (node (lf 1450153) (lf 118211795902611) (lf 3522841) (lf 16643981413))) (node (node (lf 1171471) (lf 170427993702422) (lf 6241755165) (lf 3162479)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 9150634525732254580904) (lf 12214255644)) (node (lf 53328528744465) (lf 14832771277) (lf 1135041811574325428) (lf 12214640694)) (node (lf 4094009387) (lf 16443482325) (lf 3211569) (lf 4094009387)))) (node (node (node (lf 1335435) (lf 3154468903) (lf 53332287348809) (lf 3522881)) (node (lf 7674638256168252833928) (lf 16711688361) (lf 1585320401323032608) (lf 3391869)) (node (lf 2080595987) (lf 12027736542807803314182) (lf 16980484269) (lf 10604027934)) (node (lf 811043) (lf 53331750395921) (lf 139104664527069) (lf 15369502784))) (node (node (lf 13356032135) (lf 106114751733905) (lf 119311441666201) (lf 3408215)) (node (lf 116560313360530) (lf 9224218816401005428890) (lf 1876195) (lf 117657408552976)) (node (lf 1288047087694561294) (lf 14027399367) (lf 62129454063665) (lf 15033172003)) (node (lf 30239724216359) (lf 132505178579089) (lf 3449251) (lf 136353804124246))) (node (node (lf 13624254603) (lf 4094074931) (lf 6241738779) (lf 3514795)) (node (lf 118207768879251) (lf 139101174472891) (lf 66527500755017) (lf 10201096216)) (node (lf 35736342749209) (lf 5436448843) (lf 8389599349) (lf 15033172014)) (node (lf 1908905) (lf 14363025554) (lf 3359007) (lf 131956831289446))) (node (node (lf 87420906365067) (lf 12282388631) (lf 139103322218709) (lf 3359091)) (node (lf 1253401) (lf 106115489988768) (lf 15906660523) (lf 14362001436)) (node (lf 106113677910169) (lf 14832738445) (lf 206716307144792) (lf 136351656640566)) (node (lf 7315365933) (lf 48934106587159) (lf 3359031) (lf 7315365933)))) (node (node (node (lf 2617319431) (lf 35737416622125) (lf 66526426882073) (lf 3227973)) (node (lf 3422724115) (lf 1116992775226982552) (lf 1013431976714764496) (lf 3539325)) (node (lf 3959644171) (lf 127008023060679) (lf 9298240007367613317292) (lf 136350046027806)) (node (lf 1859747) (lf 12396716465226405969936) (lf 1139548160517701820) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 864788446778294416) (lf 136903762026649) (lf 3359067)) (node (lf 30238650343447) (lf 35738222026781) (lf 1892455) (lf 126453501706256)) (node (lf 88521357582479) (lf 14564335817) (lf 132507057660081) (lf 15436374118)) (node (lf 1035920284480454790) (lf 132506252353681) (lf 3383707) (lf 126458870415456))) (node (node (lf 11476885643) (lf 1482931) (lf 190221015138330) (lf 3228003)) (node (lf 100615582834823) (lf 139101174472877) (lf 132506789404873) (lf 126454038577176)) (node (lf 53330676293663) (lf 7315529805) (lf 112434676557187076642734132) (lf 16107044910)) (node (lf 32438747488267) (lf 6241820693) (lf 3522847) (lf 138554572243056))) (node (node (lf 10671497359) (lf 12282405017) (lf 138553499295948) (lf 3539315)) (node (lf 10330573015638421454856) (lf 811075) (lf 15235375275) (lf 16107044892)) (node (lf 123708011454623) (lf 14966989003) (lf 16712114393) (lf 117660227125306)) (node (lf 15906218155) (lf 1540278906820018198) (lf 3522871) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 66526963769369) (lf 3211591)) (node (lf 12013723795) (lf 1414163272303001642) (lf 1013430876934635680) (lf 86871082516496)) (node (lf 102264984453258) (lf 15503777927) (lf 201218144911406) (lf 12214255651)) (node (lf 1417385) (lf 15101206729) (lf 3162371) (lf 16107044931))) (node (node (lf 1006739467) (lf 3691405331) (lf 136903761928345) (lf 3539291)) (node (lf 47830836371475) (lf 68723570860061) (lf 128108608643239) (lf 10200776728)) (node (lf 999887088878010510) (lf 14564270217) (lf 132506722107568) (lf 16644333688)) (node (lf 7046832169) (lf 696403) (lf 3277077) (lf 15435874405))) (node (node (lf 9887797121270329483274) (lf 2007221) (lf 8389402717) (lf 3342697)) (node (lf 118208171532435) (lf 1581121) (lf 136905372803273) (lf 10603446300)) (node (lf 35736342732817) (lf 14027432139) (lf 139104664330421) (lf 105565330604086)) (node (lf 11611234443) (lf 16443416787) (lf 3260709) (lf 11611234443))) (node (node (lf 1187857) (lf 16711688375) (lf 15101321375) (lf 3408249)) (node (lf 14563877001) (lf 1745097) (lf 137454792818858) (lf 10940039198)) (node (lf 123708011454609) (lf 13624729743) (lf 16980598971) (lf 126456320278586)) (node (lf 12684992653) (lf 999917878962176198) (lf 3506491) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 3288719403) (lf 1777753) (lf 3408193)) (node (lf 7674638247921714299016) (lf 16711688373) (lf 53332287299617) (lf 3187075)) (node (lf 1946378251) (lf 125358554317000) (lf 16175177933) (lf 10603749406)) (node (lf 1008911880453030032) (lf 122059348295822) (lf 1711436585663037500) (lf 117660629778496))) (node (node (lf 13355835527) (lf 106114751766673) (lf 136904298930391) (lf 3342667)) (node (lf 1220629) (lf 1126003273486450858) (lf 860261) (lf 102264245534736)) (node (lf 17044242358287) (lf 5436416009) (lf 7584161873) (lf 12886237248)) (node (lf 1876149) (lf 16174948497) (lf 3326211) (lf 15369683030))) (node (node (lf 5033385995) (lf 819754100241744018) (lf 9150593986187843141784) (lf 3440993)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 127558852591782) (lf 100065759117336)) (node (lf 35736342749213) (lf 1679563) (lf 203417436438578) (lf 12885426222)) (node (lf 11879653513) (lf 14363033811) (lf 3391773) (lf 16644874360))) (node (node (lf 25840603766799) (lf 170427993604118) (lf 8389369885) (lf 3211631)) (node (lf 118209782145159) (lf 175926222913568) (lf 9150666052578913616040) (lf 12482723868)) (node (lf 53330676293657) (lf 15906513101) (lf 2039929) (lf 15369420854)) (node (lf 7315234859) (lf 14832803989) (lf 3162419) (lf 7315234859)))) (node (node (node (lf 1335443) (lf 3154468879) (lf 66526963769431) (lf 3547567)) (node (lf 1204243) (lf 16711688345) (lf 1585320401054597152) (lf 3416479)) (node (lf 32437673615371) (lf 14430052551) (lf 139104396091597) (lf 15369224222)) (node (lf 1368227) (lf 62128917192777) (lf 1139548161054703836) (lf 126456722931776))) (node (node (lf 7305658333200028598407) (lf 132504104607913) (lf 136903762043033) (lf 3424599)) (node (lf 1237015) (lf 1126002723126591642) (lf 1908965) (lf 123154966773776)) (node (lf 1288046537603203086) (lf 14564270279) (lf 13577312604388730732592) (lf 15033720928)) (node (lf 56628540203047) (lf 132506252353737) (lf 3482023) (lf 138552827412566))) (node (node (lf 10403045515) (lf 7852171315) (lf 190221686292554) (lf 3539297)) (node (lf 87421443301511) (lf 139100906021045) (lf 66527500754985) (lf 117657945423896)) (node (lf 53328528793625) (lf 6241755211) (lf 8121131093) (lf 827438)) (node (lf 15637749897) (lf 1744981) (lf 3408159) (lf 136354877866086))) (node (node (lf 9731956875) (lf 12282290327) (lf 139103322218701) (lf 3391859)) (node (lf 48929945346069) (lf 581699) (lf 16846266571) (lf 15033171996)) (node (lf 123705863954585) (lf 15906480269) (lf 206716307046488) (lf 138550679928886)) (node (lf 7315234829) (lf 1540279456911474758) (lf 3408183) (lf 7315234829)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 66526963769429) (lf 3260741)) (node (lf 1812127763) (lf 1116998272785121432) (lf 1013431976714764448) (lf 3383707)) (node (lf 102815008776339) (lf 127007083520135) (lf 925799) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 15101206733) (lf 1139544861982818492) (lf 14362001475))) (node (node (lf 756688309946753158) (lf 1080961228892078224) (lf 136904298930377) (lf 3391835)) (node (lf 47830836387863) (lf 68723839311931) (lf 57731273482279) (lf 131951059927056)) (node (lf 8191075032088930599054) (lf 15638077641) (lf 132506990739664) (lf 16107044899)) (node (lf 1384489) (lf 8855446076609772716176) (lf 3244301) (lf 131956428636256))) (node (node (lf 13624369291) (lf 16443154611) (lf 1810525) (lf 3309923)) (node (lf 118207768879239) (lf 864795044787683500) (lf 132506789404841) (lf 131951596797976)) (node (lf 18143888220177) (lf 5436448781) (lf 139104933028053) (lf 16643981358)) (node (lf 10994466657705893576714) (lf 7852433429) (lf 3178789) (lf 138555109113976))) (node (node (lf 10671480971) (lf 16711606453) (lf 138553297895628) (lf 3277173)) (node (lf 10805780631) (lf 630857) (lf 137454793015498) (lf 16643981340)) (node (lf 106113677861009) (lf 14027415695) (lf 16712016089) (lf 123157785346106)) (node (lf 12685025453) (lf 119311441748119) (lf 3359035) (lf 12685025453)))) (node (node (node (lf 9597689991) (lf 35737416572945) (lf 123709622509781) (lf 3342663)) (node (lf 14161207443) (lf 1414163272303001626) (lf 1859683) (lf 9663963152)) (node (lf 51131384569883) (lf 1035945575462789254) (lf 1974385) (lf 12215148598)) (node (lf 1482921) (lf 16174948553) (lf 3187075) (lf 16643981379))) (node (node (lf 2885787659) (lf 92484965266054652776169490) (lf 9150593986187843240136) (lf 3244381)) (node (lf 47832446984211) (lf 35738221977629) (lf 128108608413863) (lf 86871619387416)) (node (lf 999886538786652302) (lf 15638012041) (lf 1085497268139327664) (lf 16912449571)) (node (lf 11879653543) (lf 712787) (lf 3375385) (lf 15436914790))) (node (node (lf 95117487743115) (lf 16443220149) (lf 6510321693) (lf 3178861)) (node (lf 118209782145171) (lf 35738221944865) (lf 136905372803241) (lf 286748)) (node (lf 53328528777233) (lf 14832738507) (lf 1135043461982748884) (lf 12214362166)) (node (lf 12550758539) (lf 14295916693) (lf 3309861) (lf 12550758539))) (node (node (lf 44533509398543) (lf 12282306713) (lf 1827031) (lf 3424633)) (node (lf 7969714099905612644488) (lf 1876169) (lf 137454121730218) (lf 10603577374)) (node (lf 864779649745617040) (lf 122059750981830) (lf 2056379) (lf 131953878499386)) (node (lf 15906349229) (lf 999917878962176150) (lf 3522875) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87610e82230e8d 0x874351821b0d51 0x88e19a8306843b 0x1f363e685190ea5) (w 0x1f3428b851b0ea9 0x1f6634b85cc8f9b 0x1f7609487db8c0a 0xb923efc41d0da9)) (q (w 0x44c09447e18fb6 0x1f96028807a8fc7 0x18323f3c39b0705 0x1fa6173860d8b66) (w 0x1f7e3e787df0f69 0x174c17385b10c15 0x1fb608082a88fd7 0x18243f7c6810cfd))) (q (q (w 0xb9c3f9c56b0fe3 0x1fde08987768feb 0xc1a3fcc3350891 0x1a0432347fb885a) (w 0x123a3ffc67f0ffb 0x1f64321480182aa 0x201634b867a9007 0x17b22fbc6970bed)) (q (w 0x70c2734805900a 0x20260118384900f 0xe14405c35d0445 0xe6c1d08306901b) (w 0x17562d985d48743 0x1f8a407c45f0de9 0xad437a4811818a 0x205608b82a89027)))) (q (q (q (w 0x55440bc1130255 0x203640683869033 0x206e0aa81510d5d 0x207635683190d69) (w 0x4fa2f3c6870bcd 0x12fc272481f81ca 0xadc17044bf8662 0xcb419a84029043)) (q (w 0xcb41cc83069047 0x1fb615887ec904b 0x209e0a780b50259 0xa74414c5f70c09) (w 0x11f40ba813c9057 0x20be2828536905b 0x202a2ddc6790b75 0x141427b480b87b2))) (q (q (w 0xb943ed812c9063 0x20d614281a89067 0x191241bc4390935 0x126a41cc68d0d1e) (w 0x34c09e483b8746 0x20fe3958010907b 0x192a420c5b50d15 0x211630588438c9a)) (q (w 0xebc24d4847891a 0x17c62d685f09093 0x12322e6c8410b99 0x1a3c303484b9006) (w 0x213e172884d8d1a 0x190c428c6970c69 0x21562d885fc90a7 0x173c2fcc68f0bf1))))) (q (q (q (q (w 0x215642a863a90af 0x4242cc8510d15 0x1c9c008485b8e82 0x1cbe39780108e4f) (w 0x186a391c7230021 0x21762f082f90b52 0x11bc236839d060d 0xdfa42fc4970936)) (q (w 0xe5c24c48618632 0x10e4219830708de 0xc1a431c47b10be 0x20d2432c46f08da) (w 0x108c3fd48358516 0x219e42282e48ff7 0x42434c397060d 0x17b2398c3070e62))) (q (q (w 0x1fc42b6486b8d2e 0x21be435860490db 0x16c42f9487184ce 0x21d62e9826710e7) (w 0x21de25884b30b1d 0x174443cc6810c5d 0x18ae34b862a90f7 0x17c42e8487d8cf6)) (q (w 0x1c7e38f801090ff 0x1d8c3b0840f0ed9 0x220e31586429103 0x174a442c68f0d19) (w 0x192c24645d38b62 0x1dc09d45b18b62 0x218c3b7464b8232 0x1cac0d448878ece)))) (q (q (q (w 0x184417c472b8f4e 0x6440c982a69113 0x12c425985909117 0x15f44458835111b) (w 0x1f2c3a081a89117 0x223e28c87d48e83 0x1342448c47d0b35 0x1782449c5190a36)) (q (w 0x166a2d4c1970b52 0x32409c45e18afa 0xa9a44bc117112b 0x9c244cc2a900aa) (w 0x17ba44dc18f0326 0x8ec14f489d8bf2 0x228623d859a913f 0x18da451c3af10c9))) (q (q (w 0x229e31688a58d1e 0x134c3ea48a988a2 0xc641c248ab8fa2 0x22be1df8450915b) (w 0x1ea2458c3a30fa9 0xbb2459c7ab09a6 0x2b245ac2d50452 0x14c03d40ad87ce)) (q (w 0xc1a45bc38506fe 0x22e624c837f06be 0xad437c48bb872e 0x15ec3c148bd856e) (w 0x1d6245fc6e7058a 0x22fa460c6e3058a 0x1fac09648bf8afe 0x231638d80109187)))))) (q (q (q (q (q (w 0x1bba44dc89b0021 0x144c29b48c7820a 0xffa289c307104a 0x23262118825878a) (w 0x13920dac18f0369 0x232e29d8539066e 0x1df438881030de5 0xcd419d853c919b)) (q (w 0xcd41ae83b6919f 0x19aa468c385070e 0x103c3ab45af8b5e 0x119c3dd466b8e96) (w 0x7fc27e48d38dde 0xc041db48d583e6 0x15342b648d785fa 0x236e2d6867f11b3))) (q (q (w 0xb9a46ec31d0709 0x1a0433848df8432 0x19b2470c5fb0ce3 0x15342c446978d2e) (w 0x16ae2d5868d11c7 0x2396171868d8c0e 0xb8a473c1c50469 0x23ae2c488e9909a)) (q (w 0x19bc476c68f0bdd 0x19b6420866c91df 0xb62248c7ff0921 0x16b4348484184b2) (w 0x422d6c67f0b12 0xaa233fc0e301ba 0x19f2478c25504b2 0x20a414f48f3910a)))) (q (q (q (w 0x167247ac23b05c6 0xc2eb88f78d0e 0x132c2b548f9832e 0x153e2a7856c91f7) (w 0x1c5247ec41d0ad9 0xac415448ff8a9a 0x19be347866e9203 0x14ea481c6970cf5)) (q (w 0x23fc38b49058426 0x167c2ce800291ff 0x167e196831e8b3b 0x151a483c02b0709) (w 0x20142b749098a9a 0xe1c2cf83829217 0x243611d82648b3f 0x17b630285b50bda))) (q (q (w 0xa82487c2b705c6 0xe7c18348299052 0x16ce2d985fe9223 0x124620e849111f9) (w 0x128e0ca84ad0945 0x4f22ffc5f70d15 0xd241c3491380f2 0x14402984fe922b)) (q (w 0x24663ff856e922f 0x164a48dc50509f1 0x98a48ec54b0562 0x14142c7489d913a) (w 0x248611d8548923f 0x248e02a80510275 0x164a492c3e30ac5 0xe12493c4570a96))))) (q (q (q (q (w 0x135429b4929873e 0x24b628085369257 0x1882497c3e50b29 0xe8c24a49318d0e) (w 0x24d603c88c49267 0x164a49bc4cb0989 0x86435b4939859a 0x24f610d893b8eaa)) (q (w 0xc1a49dc21d1275 0x10141ff830f083e 0x10941878402927f 0x250e18c83869283) (w 0x10124a2c2bd0dd1 0xc1a4a3c029005a 0x208c1ff894987c2 0xc3c1bf482386ca))) (q (q (w 0x202e40584029297 0x14dc29d81c909c9 0x107c2128306929b 0x254618d8404929f) (w 0x18da4a9c437060d 0x67414b48ed91da 0x255e4a7840292ab 0x15924acc3db060d)) (q (w 0x15b24adc57904ba 0x257e2a6895d882a 0x138a4b0c3db0795 0x21a2271c579039a) (w 0xe8c1bf4869873a 0x25962bf84f692c7 0x9c44b3c1c10369 0x1b0e361801092d3)))) (q (q (q (w 0x162a4b5c25905d9 0x18422dac5b50d16 0x23de17c800311ee 0x25b61ff83db092d) (w 0xa520ccc1990021 0xc1a4b7c2ed038a 0x1b409d4971875e 0x126c1b2849692e7)) (q (w 0x4ec04d882c92eb 0x217642e8196905b 0x25de24c8335092d 0x1bb24bcc3e30b1d) (w 0x5cc09d497b8212 0x219c245497d80da 0x11cc180847492ff 0x11d61c9848e88e7))) (q (q (w 0x260623e816f112d 0xffa4c1c1cd0af1 0x1a924c2c405065e 0xfc24c3c74300ce) (w 0x200c245498990f6 0x4a24c6c1291317 0xaf4150498f816e 0x264e34785ce9323)) (q (w 0x26560be83ab0931 0x8ec22888ed04c9 0x21fc09648ed877e 0xb14171499784ca) (w 0x21b643682e29333 0x16d622785b50c69 0x18d61fd83f907d1 0x258a4cdc22f0a71))))))) (q (q (q (q (q (q (w 0xccc01d496388f6 0x14f2199c1cb0042 0x220c247499d89a6 0x264c31b499f87e6) (w 0x44c22987e30c6f 0x1a1c31083449327 0x10c308c2f90c22 0xeec47b4621869a)) (q (w 0x10cc18343bb8782 0x132c29e43c18872 0xb9c2b789a18426 0x254e21889529347) (w 0xa9a4b8c3a912e1 0x123a4d2c25704be 0x26a609589a79006 0x1af24d5c1030251))) (q (q (w 0xea4d6c699028a 0x26be0468089003e 0x26c623f83190809 0x22da4d9c45d08a5) (w 0x122a4dac385004a 0x19ca4dbc45110a6 0x26e631d85430c9a 0x189a01cc1cb0071)) (q (w 0xc1a285a70c06 0xd1c28584f69377 0x21ce4398630937b 0x4a443fc87f04c9) (w 0x18bc3fe848a937f 0xfc443d812c8c5f 0x27064d381288ffb 0x1b124e1c15b0dc5)))) (q (q (q (w 0x117c37149c5829e 0x186e30d82f8938f 0x15e24e4c84d0b15 0xadc3a249cb8a62) (w 0x193431849cd8e8e 0x273e30689988c63 0x183c2fa49d18c9e 0xff401583fe8beb)) (q (w 0xc241c4837e93a7 0xe0c013837e93ab 0x276615e829e93af 0x276e11781cd0a79) (w 0x1bfa4eec3a313ad 0x278635189df80ea 0x275e1bf89d7063d 0x138a4f1c4070915))) (q (q (w 0x214c24649e5884e 0x27a6062812893cf 0x27ae1b583670929 0x1b124f6c9cb0929) (w 0x5540a78747106a 0xfc241ac7510e36 0x70426149ef90f2 0x185417c49f189b6)) (q (w 0x27ce18e84c88c2b 0x201e26088070991 0x1bfa4fac4d30af1 0x19fc06689c5938a) (w 0x275a33fc71b0022 0x186417c471b868e 0x25d60ba89748c33 0x27860aa816913c1))))) (q (q (q (q (w 0x1b8a4fbc1610dc5 0x8cc35149f9820a 0x27ee0aa81530e8e 0x122a31dc64d0c75) (w 0x163c3ac49d193a2 0x27fe1a184f693fb 0x280624c83e10935 0x24ca501c4cb0a71)) (q (w 0x132c2b4493388f6 0x281e1c4848e940b 0x14da504c31907f9 0x50c4c74a0b89a6) (w 0x9260c98248941b 0x157a0d9c18f0365 0x12cc2b1455f8966 0x159625985648ac7))) (q (q (w 0x782123c193048d 0x12bc25f41e18322 0x15862598560897f 0x139a270c4af09c1) (w 0x12c428a44e7895e 0x139625784e48a2b 0x24ea430c47f10c1 0x1dc49a493b85ba)) (q (w 0x24962598924926b 0x75a4bac47d12e9 0x129c26841898312 0xd16178834483af) (w 0x8fa255c4ab0aa9 0x12a4281423f8316 0xc36177830c89a3 0x224a0c6c18d0941)))) (q (q (q (w 0x33446444a1894e 0x155623f89508a07 0x25f2449c4791281 0x11ec4ee48c988fa) (w 0x217e23d885e9283 0xeea4a8c2f11375 0x11ec45c43bb85e6 0x22ee17d88ba9173)) (q (w 0xa289c1a50a25 0x169c00145a58b4a 0x16862d080028b4f 0x65a001c5a30005) (w 0x17640cb45a38bae 0x17662ed81968baf 0x65a2edc5dd032d 0x184c17c41978bbe))) (q (q (w 0xbe630b82f88bbb 0x14722efc6670a39 0x1a3c2e3451d8cca 0x170634085c08b8f) (w 0x17222e1c64d0b85 0x183c2e245c98c9a 0x172e30785ca8b8b 0x1472307c6870ca1)) (q (w 0x1a24329451d8d0e 0x185e34486228c27 0x17722ebc6890bad 0x19e432a45dd8d12) (w 0x168633c85a08c47 0x18522ecc6790bb1 0x19a400146158cf2 0x176e33485da8007)))))) (q (q (q (q (q (w 0x169217cc66905f1 0x190430c45a58c82 0x178e30185e28c33 0x422d3c6030b4d) (w 0x654008418f831e 0x6460c88010832b 0x420c9c1930021 0x1bf4008419b8336)) (q (w 0x190639a80108c07 0x42326c7390021 0x1cf400846518dc2 0x4635080108ca7) (w 0x6a2004c0090351 0x3c0d4400d801a 0x129417a818c801f 0x6a60e184be831b))) (q (q (w 0x24fa252c2cd1115 0xc0c45d44bf88f2 0x1996184837e8cab 0x1d1c333c27d0e85) (w 0x19e608489d88cd3 0x1a0600680090325 0x1b8a343c2b505c5 0x115c22886898212)) (q (w 0x1a861b5853a8d1f 0x133626684cf10b9 0x1b86003809f12d1 0xfc237ec6370255) (w 0x15ba39ac56d10fa 0x17d413247398fde 0x217608289e88e7b 0x222e184849f100d)))) (q (q (q (w 0xb9245dc3b91361 0x27c1e4493f9392 0x25f62d386588793 0x26ee17387f10add) (w 0x14ec29b82130996 0x3c00488c493b3 0x1c08e49dd801a 0x2846082898e941f)) (q (w 0x5040bd86c50dc6 0x1404109893e9427 0x24fe26985370a7a 0x27be2e8841513dd) (w 0x230a50ac2cd0b29 0x39c4624a17818a 0x19b42c24a1981be 0x21642284a1b8a86))) (q (q (w 0x114445383f0943b 0xefc20a80b7143f 0x1cd605c87349443 0x1d44143828d13b9) (w 0x289631b84509447 0x1bfc3628105131e 0x289e0a0817502f6 0x28a62c585010a75)) (q (w 0xaf40848a1d0b11 0x28b6504874a9457 0x28ac517c57f0e89 0x1d5c2a68a31877e) (w 0x162415e8a2e9467 0x1f345198a2c946b 0xf6c1f084570b32 0x11b43ac88a10dc6))))) (q (q (q (q (w 0x1bfa516c751060e 0x1d141c187e3026a 0x1a542ea857f09de 0x126c28081410b0a) (w 0x12fc1d180af129a 0xf8422b8a330e96 0x22842cc86e307b6 0x11b43ac87570a9a)) (q (w 0x28b65168751060e 0x1b8c22b8a310e95 0x1d643ab854d1142 0x28243a8830708da) (w 0x16641ed83e1145a 0x28b63a883071142 0x149411d82e10cd1 0x16cc345858b0cf2))) (q (q (w 0x114431e88510c1a 0xefc3a282bd0212 0x1d6422b87550afe 0x5044cc46698dc6) (w 0xe8c13e849b0e8e 0x16cc33c823b0e86 0x424228863d0c1a 0x19a42bf8a318e8a)) (q (w 0x1d6422b874b077e 0x28b42cc86e308da 0x1d4418383e11142 0x19e42a084508cd3) (w 0x28242714a338b12 0x14ea51bc5990ea2 0x288c1758a398a12 0x19e42a085889477)))) (q (q (q (w 0x181430385f7110a 0xaf451d874705c6 0x5042bf87451462 0x28dc1d185990936) (w 0x1d641ed84570cd2 0xf9451686e308da 0x1d4418383e11142 0x28b611d89be8cd3)) (q (w 0x119c162884f0b11 0x273c34a484f8a9a 0x119c4e7c2c50b12 0x28c60a0854d0e8e) (w 0xefc50980b713dd 0x5ec36281750dfe 0x284e05c83f093df 0xb142d6c5ad0ad9))) (q (q (w 0x150a51bc54d08ce 0x2dc1f84a3b8a96 0xb8c48e856c947b 0x18cc315860d0cf6) (w 0x134430c8662947f 0x632521c1ed1483 0x12e42a1497d92fa 0x14c4624a4587de)) (q (w 0x2926038813c948f 0x21b2525c0571189 0x5bc41e4a4d882a 0x38c5258386949f) (w 0x24d409d813d07f6 0x29462bd87589497 0x294e37189ef1462 0x294c3a58a090f99)))))))) (q (q (q (q (q (q (q (w 0x294e2cc84971266 0x15342338a1d1469 0x1b8c37f810514a2 0x28c43714a1d82ea) (w 0x166424b857b0eb2 0x1d5c52983b9143a 0x22843348599092e 0x28ae2338a2a943b)) (q (w 0x15b251ac54d0eb1 0x222c2a14a538cf6 0x294c315869707de 0x1f342bd87590a9a) (w 0xefc1d187570ea2 0x287420f874b080e 0x166424c8751060e 0x1b8a445c6691142))) (q (q (w 0x27bc3a38a51146e 0x101c20f874b1116 0x1d5c3a88307143a 0xb2c176488b9142) (w 0x142429c49ef8452 0x4a442b8678943b 0x199c08280b50476 0x5d436286e30dfe)) (q (w 0x28ca333c14102f6 0x1b8c42bc4670212 0x181c2fb8851110a 0x87415b82e50c0a) (w 0x1d540a086670e8e 0x24cc52883a5145e 0x22842cc8495092e 0x1d4418384310cd2)))) (q (q (q (w 0x119c22846679116 0x15344fe4669820a 0x294370488b8a96 0x27f612f85948dc3) (w 0x113a12fc25f0ac5 0x97c2ca49b99372 0xd7c27b425f8b1e 0x27763a889dc945f)) (q (w 0xffa519c16112fd 0x25e251bc48101a6 0x294612f897987c2 0x1612529c1670d89) (w 0x27c1e54a55910a 0x134252bc40307fa 0x29662c2858903da 0x15a42c284cb1259))) (q (q (w 0x29762bf859a94b7 0x151252fc23305d9 0xcdc29c4a61831a 0x34c2014a638a76) (w 0x299e173874694cb 0x212534c2330a79 0x35c4e24a6b86c6 0x122a33fc67f01c6)) (q (w 0x122a41cc5891072 0x29b617189c5908a 0x29be30c866314b1 0xcc626483310985) (w 0x4a2538c2b51465 0xcec4174a739096 0x25c424c4a75866a 0x29e60ed82aa94ef))))) (q (q (q (q (w 0x107c24b4a7b8596 0x150a53ec47914ee 0xcb452b4a7f893e 0xc5452b432d85fa) (w 0x1fbc52d431585fa 0x6342a14a5b910a 0x2a0e53a88489503 0x2a163a3828f0d89)) (q (w 0xb8a543c16102b6 0xe24246864f0c1a 0xb40d9493f927e 0x922544c4c30982) (w 0x6c4124c27104aa 0x3744624a8b81c2 0x274e4e983ff151b 0x13da4ffc50513fd))) (q (q (w 0x10841834a8f8a0e 0x13642604a918856 0x10f421a83069527 0x2a5e05b89c0952b) (w 0x134c4fa83e512b5 0xf841b282229533 0xbf426e895a8447 0x2a7628385369537)) (q (w 0xb8a54fc1c513b9 0xadc1724aa1856e 0x143416885949547 0x15641678592954b) (w 0xaac0508246954f 0x267a554c2a7048f 0x28ea4cfc14f016e 0x15ec2cd4a3b831a)))) (q (q (q (w 0x2ab60e285389557 0x1d1a557c50509be 0x7c411a4a5394a6 0xbf418086669563) (w 0x2ad615b897e9567 0x14f255bc1130dfd 0x25c454e4ab98712 0x27ec1c4853a953b)) (q (w 0x2a224fdc48b0912 0xadc49f4abb93e2 0x2afe422848e957b 0x4a2560c1ff0b25) (w 0xa244ee4ac3816a 0x16141c4892c958b 0x1174321868b0912 0x288c1448a52925b))) (q (q (w 0x142454f4a5393ba 0x164254fc5370a7a 0xd0c3324ac78a22 0x7c402881e08ccb) (w 0x141c29d896509f6 0x21841c184a30f9a 0xaf442b4ac9868e 0x2b2e3a286e310af)) (q (w 0x2144442859b0afe 0x193c32186450b66 0x2a4456483890912 0x1772566c4070ea2) (w 0xc342c2861d0aa2 0xc8428b85230716 0xc844fd87548643 0xe1427780750dfe)))))) (q (q (q (q (q (w 0x1224184801d06fe 0x191434583ef07e2 0x18e4452885110f2 0x1d243a7868908a2) (w 0x1a262bf8745077e 0x21441f78665089d 0x57c37146658c56 0x190c24586890d46)) (q (w 0x101c3a583bf0cca 0xa6c11f49fb8b36 0x12e436285490172 0x162c18684350aa6) (w 0x187c2f583070b0a 0x16941a582f706a2 0x25c02389510b4e 0xfc42278451003a))) (q (q (w 0x214434b888507de 0x122432186450c56 0xefc4fd83890bd7 0x1d243a88acd0e96) (w 0x1d6419d84070e32 0x141c18349fb8e9a 0x1d5421e84350a6e 0x1d440b283930d8a)) (q (w 0x1a8c344859a8727 0x122c2448393086b 0xefc20386650c86 0xe2419a85ea8727) (w 0x2b343a583bf0726 0x101c38c87490ea2 0x10f618c84c08727 0xe4a2f5c0750275)))) (q (q (q (w 0xe4e3ac874d13f6 0x275a344ca870dc5 0xe4a4fdc37f065e 0xd1c18343939556) (w 0x187c17b830c950f 0xbde04b85a712a2 0x113c228801d008e 0x214430fc3f107de)) (q (w 0x2b3624486430c56 0x1bfc49a80dd1049 0xc3c0328307102e 0x2b3e3a8837f0706) (w 0x44c1dc89d30dfd 0xd244e9c9b3089e 0x17544288acf0686 0x1a24245864f0c86))) (q (q (w 0x166c564857f0e8a 0x2a3654686fe95a3 0x15041a280490545 0xd344448a6f1262) (w 0x264e089899308a2 0x264c37f80dd1269 0x264e3a4874f015e 0xf142288935156d)) (q (w 0xc8c4c983ff0772 0x22944428643091a 0x2b3c2e787d90bf2 0xc3c18383cf0706) (w 0x145c344875106fe 0x15fc3a288610ea6 0x8c50c81b28d13 0x136c20183850992))))) (q (q (q (q (w 0x8a451144db8632 0x1d1c4fb8aa29327 0x274c31e860d1326 0x136c3e6853b0426) (w 0xd0c27984ef0692 0x1d642bf87450d12 0x175c2f244db9592 0x20242014225844a)) (q (w 0x136c2cd45d78636 0x1f3226dc75915a2 0x156c1ee8a09153e 0x1d4426d857912b6) (w 0x1bc1c344db9556 0x1cc03788c48bcb 0x113c33f89e68d13 0x1a241c383430692))) (q (q (w 0xf741e289f511ae 0xc641dc8a570806 0x19fe1c4874d1412 0x13ec01189350fc9) (w 0xf142278343070e 0x1f961fe84030772 0x1f941b989651595 0x19142d98851110a)) (q (w 0xe24246864f0c86 0x270c0b48a8486e7 0x1a8c29883730fcb 0x140452a4809874e) (w 0xe2424683730c8a 0x15e42a587e506e7 0xe6435183071012 0x19fc25187cd074e)))) (q (q (q (w 0x1d3426d832d0ea2 0x2aac3ac432d8726 0x13da196c32d09b7 0x93c255467f8946) (w 0x23e2255c5430a92 0x14bc0f18221018e 0x1d544ee87470e86 0x132c144828f0506)) (q (w 0x154c2bc898313ea 0xfd42c280970a96 0x18441848351069a 0xd0c02386c506fe) (w 0x114420684090822 0x19942d78885089e 0x1924322862b10a2 0x1c643a4874f0c86))) (q (q (w 0x27dc3a34221877e 0x1b14246852f851e 0x8842d7c4890822 0x122c0b284348c93) (w 0x154450d44358822 0x634291838f0c2a 0x189430b86230bbe 0x11441a68047068a)) (q (w 0xe3e3a4874f089e 0x14ac30bc28f14cd 0x27d43098a3a8c47 0x189625a87550bbe) (w 0xfbc1f8801d0641 0x1a2c3128623090e 0x214430688790ce2 0x1b141c7863d0c72))))))) (q (q (q (q (q (q (w 0x1d3c1108649086a 0x88625a83bf0e92 0x12aa190c50d0b21 0x186433b8657031a) (w 0x88426d443585f2 0xfc400e82f68443 0x1d1a17bc04707de 0xd442c5828f1182)) (q (w 0x102420886110d8a 0x114402382f7081a 0x18ac4288885089e 0x1d243a786430c8a) (w 0x12d41df874d0e32 0x1d342d782f78eb2 0x1d2c1108aab0712 0x8863a68393065a))) (q (q (w 0x260c4c98a3914a5 0x26e44f0854b0e8e 0xfbc18484b9070a 0x191431c88790916) (w 0x121e1df844f114a 0xb9c161821f0b51 0xe54147874705c6 0x186c2ee85530c52)) (q (w 0x1c643a4874f14de 0xe56115853a843f 0xa244ee84ab8a12 0x1a8c2c2854b1306) (w 0x123410f838d06aa 0x1044362852f043f 0x19143458487081a 0x229442883cf0c1a)))) (q (q (q (w 0xd1c22783070c7a 0x1d6454d89d70686 0x145c3e683bf0ea2 0x121e555874b0ea6) (w 0x162c4b2829b0e89 0x18442a583511396 0x12e418585430a92 0xc1c1e787490e9e)) (q (w 0xd0c3a8839f0732 0x25944e6429b808e 0x162c2a589cb051e 0x184436283510b0a) (w 0xa6c1f7840d0822 0x113c2288343008e 0x18ac4288697110a 0x1d243a786430c8a))) (q (q (w 0xe6418383cf077e 0x27fa14dc751073e 0x21443ac844f0af6 0x1f9424686430536) (w 0x121c1c483a70d46 0x8843a984a30f9a 0xe4c196874b077e 0x104450942218e9a)) (q (w 0xc2e1418aba8537 0x21842eb8a470709 0x4b4546432d8632 0xee420280af0046) (w 0x190c2ea8851089e 0x1b144e1848b0c9e 0xd1c1a480650ff6 0xc6443083850686))))) (q (q (q (q (w 0xc321c9c4070ea2 0xc361f883ef003a 0x149c2b4854d09b5 0x1994321867b0912) (w 0xe4c3a583cf877e 0x8843ab874d080e 0xcb404f8402890f 0xf3a196ca090632)) (q (w 0x121c196874b0cd6 0xcb611087570e9a 0x15342b485210b09 0xc1c285825e879f) (w 0xefc30f44878af6 0x1fbc1e784da8a17 0x12243228647110a 0xe243aa8757080e))) (q (q (w 0x13ac44589b889b7 0x1a241c3834309e6 0x235c1ed83c5093e 0xc541dc8a57100e) (w 0x1d5c3a88a090632 0x19ac1df8acc862b 0xe2426d83150e96 0x1c643a484b5065a)) (q (w 0x1f343aa82210e9a 0xcb62bd891e862b 0xf8c3f788d90eb2 0xe6424483070c8e) (w 0xe4c1c483350446 0x29621c9c751080e 0x19c4348858506a2 0x184c0c685431372)))) (q (q (q (w 0x153428e85df0cbe 0x14762bd84db8eb2 0xf7428e891f09b5 0x282452b83b907b6) (w 0x147c25a83190726 0x136e502892c8727 0x14be3228a5b0c8d 0x1b144e185af8916)) (q (w 0x101c3a88ac90ff6 0x1fbc2b6461b8a9a 0x186c1c484890c8e 0x101c2bd87590a9a) (w 0x295a30dc7570b36 0x24d230fc2fd061e 0x20d436286ff0a06 0x1a542ea8acf1386))) (q (q (w 0x13bc28485850706 0x2b244a683070a02 0x15342bf87450ea2 0x1d5c30d857b0eb2) (w 0x140c5258a368c53 0x270c0a986c50dfe 0x1a8c18383730282 0x153431483a70732)) (q (w 0x1d5c3a8857b0eb2 0xe0a1b9c61b0946 0xdcc2cd462980a2 0x1d5c1c9861b0c3e) (w 0x29d44bc843e86e7 0x19ec26d43938a0a 0x18ac34b8a44887f 0x136e1df854d087e)))))) (q (q (q (q (q (w 0x147c2bd851d0eb2 0x184c540451d877e 0x136c21f85df0d2e 0x177e1df851f0a9a) (w 0x184e1a184b50cfd 0x1d2c335851d0b35 0x1d5c3a6831506e6 0x1fbc1e742218442)) (q (w 0x12243228647110a 0x15bc29482e6862b 0xf3e1a38a8e86e7 0x122a28ec0df1361) (w 0x177430e461b8ffe 0x187617e84708bbb 0x149c2c288f30ad1 0xc562a683150a46))) (q (q (w 0x190c31588510a15 0x19de2a082648c93 0x1992351c0c50259 0xd0c33f4753877e) (w 0x142c309844e8cff 0x184e428862b077e 0x940d947e58c86 0x20261af89488fff)) (q (w 0xe0a41ac0650705 0xd1c3f3488b8692 0x21841b085368fcf 0xdfa1b0c39909a6) (w 0xe6448848c5868e 0x24461cf894a91b3 0xc1a38dc2fb0e35 0x24b62828a7512f2)))) (q (q (q (w 0x14f249ac7e90c9d 0x15c09d4949838a 0x266a4c9c3871297 0xd7c4ac499b89ae) (w 0x1926324848a92b3 0x1914311c6230919 0x113c31e88a50c1a 0x1bf637e84509373)) (q (w 0x19ac20882830d89 0x1d2438c84b50c92 0x188a4e1c47f0e96 0x18cc43c860d0c8e) (w 0x190c1c7848c8c47 0x4b42e787d9114a 0xfd4184838100ca 0x270c3a180c50c46))) (q (q (w 0x104436289b90686 0x1d2425a86490cd6 0xefc24186ff0e32 0x18421c7c47f0e96) (w 0xbdc24646238222 0xe3c32483890cd6 0x1c643a487cd0a2e 0x11fc3a587590e9a)) (q (w 0x1b8a1c7c7550442 0x1d341c789b98292 0xe3e11084830dfe 0xc2a485e9047d) (w 0x7425c80c50aa6 0xfbc1f885010b0a 0x18ac34b8613110a 0x44408986430c8a))))) (q (q (q (q (w 0x26dc2458649021a 0x156c54f4003877e 0x1d4426989f512b6 0x152c4c18ac48973) (w 0x13dc0fa85010b0a 0x2214227834309fe 0x154e321864510a2 0x4442f4c34d12a1)) (q (w 0x4ac22780c3017a 0x184e3ec8851025a 0x147c302868b043d 0x184c310844e843f) (w 0x154c246821f10a2 0x1b143a784b90946 0x101c20684090822 0x1d2438c85990006))) (q (q (w 0x1d6423f874b077e 0x154a10fc4830dfe 0xe2424682f70946 0x101c20886c5043e) (w 0x1d3438c87490006 0x1d6424186ff0b32 0x88423f874b077e 0x134c185421f871e)) (q (w 0x1d5c33585de85ef 0x1d2c3ac874d043e 0x26e41c7822108fe 0x88424186ff0e9a) (w 0x11441a68622843f 0x145c324430b889e 0x21444fc8450871f 0x19c428b84348973)))) (q (q (q (w 0x12341c5830b0c72 0x103420484b90c86 0x1c643a4874f071e 0x159c3aa83bf0b02) (w 0xc2c335838e8617 0x1d2c38c87490eaa 0xe2e3f2848a8617 0x1a5c22786250cfd)) (q (w 0x84c30b438f90a2 0x190c24683890a76 0x141428f838f0c0a 0x101c20886c50cd6) (w 0x1c643a485050716 0x1664185874b077e 0x1d3424186ff08fe 0x1bfc4dc821f0442))) (q (q (w 0x87e3a682210906 0x27ca110c40f091d 0xc74263430b8362 0xf641e5438b8362) (w 0x166a21ac9b1071f 0x154e2bd84b988fe 0x11fc201809f1411 0x6fc26345df8632)) (q (w 0x28c04d89b08c27 0x13e41a481e08c2f 0x271c3a644f789ee 0xcec403421f843e) (w 0x18c433946218982 0xc04287825e8c47 0x18961888a9284bf 0xfc2335c1bf0365))))))))) (q (q (q (q (q (q (q (q (w 0x1fec532467f877e 0xefc1f747198632 0x1d562a6886c8e9f 0xe1419783470ccd) (w 0x2acc434847b0706 0x1ff2333c751043e 0x253a3f2c0b7077e 0x11ec3f2874b1592)) (q (w 0x1d4410f8ab310d2 0x1b143338065080e 0x1ff606d81388ccf 0x2182403c30912c5) (w 0xd1c1c1486d868e 0xc644a687cc9373 0x87c5598869084e 0x29743a249c38ea2))) (q (q (w 0x18b42d988a510ae 0x19943a7868b0c66 0xc244e1874b077e 0x11dc17d865506d6) (w 0x11ec24d8499080e 0x1d4410f8ab310d2 0x271e371875908ce 0x11ec3e683191189)) (q (w 0x1d4410f8ab310d2 0x231428389c2939b 0x11ec212894f139a 0x1d4410f8ab310d2) (w 0x26e433389de9387 0x14ec4a9843b1276 0x153410985010eae 0x23042c482e50b16)))) (q (q (q (w 0x19943a386050d16 0x270c3a583bf144e 0x2acc434847b080e 0x1d642338751043e) (w 0x19964e381410dc6 0x2acc434847b1591 0x125423b8751043e 0x1d4455988690cca)) (q (w 0xa82333c21f08f6 0x1a3c08489b990aa 0x259427d874503a2 0x28c43ab895b0976) (w 0xbec4eb837f13d6 0x199424a847706be 0x11ec3a88ab310d2 0xefc51387471182))) (q (q (w 0x1b8c3ac8467138e 0x199610f86670e96 0x1994333c47b1555 0x2194243421f843e) (w 0x19961f28306890f 0x1a3e2c782230af1 0x126c24c843710c9 0x1d4605a89968e8b)) (q (w 0x2306183836b0a6d 0x27ea476c0b911d9 0xd7e1af836b1416 0x14da4adc39712a5) (w 0x270e287858f0ae2 0x271e1df8a2513d1 0x122c2d5c5ab0c89 0x11a40af8838939b))))) (q (q (q (q (w 0x275e068813c93a7 0x191a4efc0750279 0x11a446dc48b11b6 0x279e084845093c3) (w 0x27ae014809f031d 0x1b924f9c31b0805 0x1dc38f49f788be 0x27ee22e8ab493f3)) (q (w 0x1d844ffc45d0c91 0x11a44e84a138ede 0xb14234897e93a3 0x286e1df89b69433) (w 0x2a8a511c5190e85 0x162a423c45d108e 0x27245514a27857a 0x28e620e8a6c9463))) (q (q (w 0x42e085810f0b4d 0x168a087c2c105c5 0x2a8a10ac215042e 0x1b9210bc2b71052) (w 0x117c53845a78292 0x3c006871e9053 0x11842ee4a3b8ece 0x18ac285830d08c6)) (q (w 0x1daa186c3bf10a2 0x9433544619446 0x118c29e846088c7 0x11822eec769098e) (w 0x17741c084eb0a6e 0xcbc19d84c1066a 0x146c3a145dd8ed2 0x1da22eec5dd0cd7)))) (q (q (q (w 0xaf44e94a238cd6 0x153422e85ae93a7 0x291e22f89b68b5f 0xa51dc0091475) (w 0x11fc38087610b4e 0x11ec3b1845d0906 0x1664203871d0ebe 0x121c23f83928007)) (q (w 0x14144bc87670bba 0x28bc48f43938b32 0xe4c26985710946 0x1dbc4178505125a) (w 0xe3b385990006 0x136c18643938b36 0x1d72186c54d087e 0x5940b386a514d2))) (q (q (w 0xc343b087fb0d8e 0x1fbc2b484cb064a 0x14bc2c284890d22 0x1d7c3b3845d0b5e) (w 0x153420387650e3a 0x16143a9868a861b 0x136e23386e4887f 0x1d8c4a78761087e)) (q (w 0x14143b7854d061a 0x101c3b385010a0e 0x2ac079430d8006 0x176405788570062) (w 0x9342028a6f047e 0x15141dc83c3077a 0x179c2dd818d0a86 0x296432f86610c1e)))))) (q (q (q (q (q (w 0x253c214834b0d8e 0x1d9438e875f0ece 0x16242c281ed080e 0x21b438c40318a9a) (w 0x1a9438081650d8e 0x1d742d782330b4e 0x162401882b70ec6 0x214434b888509b6)) (q (w 0x19ec33e85c50b66 0x132c25a85690d0a 0x153429b853b129a 0x101c3b38567061a) (w 0x1dbc001851f0bba 0xe4c2bf875b0af6 0x1db44628a908063 0xc600187670062))) (q (q (w 0x13bc29b84d31445 0x3ce1c9800306fe 0x127c26484630709 0x15a433d86970a86) (w 0x14dc29d894d0996 0x3cc3b6830d0a9a 0x1dbc0188761077e 0x101c3b383930af6)) (q (w 0x1922001c0030bba 0xc230403193ee 0x3ce241859a8007 0x37438f89f91229) (w 0x142c3b0840501c6 0x1224321862b10a2 0x3cc2bd876f08ba 0x1c743af87430a36)))) (q (q (q (w 0x1d8c2418389080e 0xe6418383d90746 0x11843b385dd0006 0x175450886e4847f) (w 0x2dc1df83f10c66 0x10cc3b086c70296 0xe9443486a5083e 0x1c043b38003080e)) (q (w 0x247c509430d847e 0x1d6c057857f1362 0x193c2ea8817025a 0xe9c3528153091e) (w 0x12d41c4871d0ebe 0x14643b583a7130e 0xf6433587690e86 0xc111840707c6))) (q (q (w 0x1d8c11f87010ece 0xe64230423f861a 0xc2ee8767060e 0x18ac3a74003847e) (w 0x1174244423f8c86 0x16cc42b86e4861b 0x18b445288850c66 0x1da418c87610e9e)) (q (w 0x1dbc0018309080e 0x19ac2bf875b0af6 0x1dac25183ce8697 0x14da1c9c7690a2e) (w 0xf3c1cc85070976 0x1d3c1df88a88787 0xe4c1e1846087c7 0x1b1a1c9c0030696))))) (q (q (q (q (w 0x117c3b183c1141a 0x1754372810507c6 0x101c3b0874f0c66 0x1d9c1c980030612) (w 0x1c02001c34b0972 0xe1a5800301e6 0xd2e2188a9d12a5 0x1d521c9c14105d9)) (q (w 0xf641e443c3856e 0x10fe429844e8793 0x229c1f744898916 0xbf422344db88aa) (w 0x1d9c51d44438886 0x142e1d28498888f 0x126a297c15b0dc9 0xcfc4d745a78006))) (q (q (w 0xa9a2d7c08d039e 0x14ea2ddc2ab0142 0x18ac33f45d983ee 0xa2c22345dd8c86) (w 0x41409545e7850a 0x19860af86dc8cbf 0x19ae18d80730709 0xdfa38cc23b0a89)) (q (w 0x23bc133471f873e 0x1d0e2bc854b0a86 0x214e1fe89eb0805 0x100a438c87105cd) (w 0x38c39748a9871e 0x27604e8192922b 0x15aa405c80b0709 0x1dc4c949f78fde)))) (q (q (q (w 0x13240e181b29327 0x8ec13141c38982 0x283630b813893f3 0xf642014a1381ba) (w 0x1aba18dc31b0aaa 0x86c10c87b7074e 0x227644e829e945f 0x132251dc0dd0271)) (q (w 0xc640e14a4b8632 0x259e4b3824894a7 0x151a52ac8a90809 0x128c27d4a598476) (w 0x12bc21e87be94b7 0x202c4d84a65895a 0x8d2405c3191286 0x21ac1314a67874e))) (q (q (w 0x16dc02e4a698c0a 0x9412445a18b42 0x2a8a537c967004b 0x23cc2c34a818432) (w 0xc4e1898928950b 0x16b2494c4d30985 0x2372546c54d083a 0x202424c4a8f80f2)) (q (w 0x256e4ad87449527 0x1aa254fc4dd0a6d 0x2ace3c4870502a6 0x1dfc38981030de9) (w 0x2ade234848a956b 0x265a562c50909f1 0x58436e4ac9818a 0x28562be8a149597))))))) (q (q (q (q (q (q (w 0x1dec00680090e45 0x2b3e20789b6959b 0x2b322d5c5ab0919 0x120c4894acd801e) (w 0x24006860295a3 0x2b4e387800f0e1e 0x2b562c883e50ac5 0x2a142b54ad78b2a)) (q (w 0x340078726950b 0x28aa56cc78d0012 0x2b761df8adb8a9a 0x1c9a30dc61b0ad9) (w 0xaa256fc1170232 0xba570c2af03e6 0xefc5154ae3863a 0x2b9e12c82a695cb))) (q (q (w 0x14342bd8ad51549 0x5ac5244aa585a2 0x2b3e1df8ace95ab 0x158a574c2d11551) (w 0x284138492f925e 0x2bb628684f895d7 0x1582573c25515cd 0x117c37c492f925e)) (q (w 0x45c3974aef88ba 0x4f2578c7770232 0x22ba579c47d02de 0x56c3624af5914a) (w 0x107435e4af78dc6 0x117c3734af98dee 0x141429c4afb8eee 0x120408b8a3a95fb)))) (q (q (q (w 0x251c01688a89477 0x251e22e89b69153 0x295257fc3c5060d 0x153435d4a55804e) (w 0x18be317867e9603 0x20c045836900c5 0xbec17e847686d3 0x234e57788d29607)) (q (w 0xb824bbcb0312ed 0xec41834a6994d2 0x21942384b058756 0x1bfa583c3e506ca) (w 0x2b4a584c7110a36 0x247a585c22b0462 0x165248fc50513fa 0x14e24fec591160e))) (q (q (w 0xd0c46a4b0789a6 0x1234321885108a6 0xe8c385845f0212 0x1b741c4869d02ba) (w 0xb5416887030e0a 0x1c3c288839f13fa 0xb3c2c84b0d874e 0x1414587c57d0ab2)) (q (w 0x260c2c68aac9623 0x137c4a44aad89be 0x2ab438782231293 0x2c4e4b88494955b) (w 0x182c4218ab9091d 0x1c1435f816705c6 0xa3414881c50562 0x101c26f857d0b26))))) (q (q (q (q (w 0x270a2bacaad0aea 0x15d438589530752 0x15d62be8aad0e1e 0x155c0e288d90a79) (w 0x2b4c26f85751306 0x15e22bac70f1622 0x16644f649c38ab2 0x164e43285930b2e)) (q (w 0xad44f6c10911e9 0x164c38581670dba 0x9dc38286bf0e02 0x1c3c12c82870512) (w 0x2b4c4e184dd0ab2 0x164e2ba8703155e 0x270e38788650659 0x1642556c5710659))) (q (q (w 0x24144144ab98af6 0x143c55c82d30e0a 0x88c1f086dd060e 0x2b4c4e1870b155a) (w 0x1c3c26f84dd0ae2 0x164c20385750e06 0x1c3c111882e89bb 0x123a2b8c4dd0b26)) (q (w 0x25c4385816910ce 0x1c3c4fe89790562 0x15ec19a8389080e 0x8bc29a869d0e0a) (w 0x2bf441782131616 0x137626e859315a6 0x15c426e85590659 0x14d61d9830689bb)))) (q (q (q (w 0x29722b8c2130fd1 0xcec273457588f6 0x219e22e848a8b27 0xc1a39ac4150e69) (w 0x1b22482c50709aa 0x1b1a4b8c781082a 0x139a4e1c76d082a 0x10543684aad866e)) (q (w 0x10443dc4b15881e 0x1b3a58acb150db2 0x1ff258bc7a3083a 0x1152575c0db15d6) (w 0x2c5c3d64b19877e 0xf741e54b15962a 0xbec1e08848962f 0x2c761438ad29637))) (q (q (w 0xefc33f86230a91 0x2b0e0a18ac28c47 0xc1425784410af1 0x189a220c2ff0966) (w 0x5a438545e38bc6 0x111a313c81b0d3a 0x126a40dc227045a 0xfdc1e44b1f929e)) (q (w 0x29ee2bf8a7a8793 0x207a553c57d154d 0x11fc4a1481f8902 0x179e13d85e69287) (w 0x2a3a313c6271565 0x11fc5044a8f8906 0x293e2408a4e9413 0x19aa488c47f1221)))))) (q (q (q (q (q (w 0x3c340466b88fe 0x2a7e1cf8a9e8d03 0x2b5218dc47f0635 0x15ec48f4ab3819e) (w 0x175e23f85d6923f 0x187a54dc2ff1535 0x50c508461f88fe 0x264e24189929423)) (q (w 0x2412552c1a31549 0xc0432a49058962 0x24b62bd892c8cab 0x267a545c0071515) (w 0xbc4308499f8822 0x202e23f880a8c23 0x133250cc1611431 0x10ac30f44cd894e))) (q (q (w 0x195623d865495ab 0x1be251cc1671471 0x2b32590c7bb0292 0xa409e477b8ef6) (w 0x20b623e882c8053 0x2b3622f81091435 0x2772507c005141d 0x14e2591c27904e6)) (q (w 0x136a592c4af0962 0x136e1c183090686 0x139a593c15b0dd1 0x4e2198c4c30662) (w 0x183c5304b2981a2 0xaf44714a618b46 0x3400786529657 0x2cbe3e38b2d8012)))) (q (q (q (w 0x167a598c0e10491 0x1e8a2cfc0050692 0x15343d74b338cfe 0x2cde1ee83fe966b) (w 0x162259cc09b0235 0xea42cc66910b2 0xdbc031433f867e 0x2cee2828a1486df)) (q (w 0x2b5a59ec54b13ed 0x24bc5634ad78afa 0x7d41534b3f8a22 0x2d0e2338a209683) (w 0x2d163e3854d0f95 0x3c329854d10b5 0x2d165a28009001a 0x24006800f0329))) (q (q (w 0x9043404b47895a 0x2d2e007818e9693 0x1f522b2c3dd0ac9 0x119c37b4b4d8a9a) (w 0x176e2ed8600969f 0x16ec15580570235 0x18064e187608b77 0x24bc5a8c57d0b21)) (q (w 0x2d5620a867e96a7 0x24da5abcae71551 0x36435f49378612 0x19b633688e296b3) (w 0x2d6e38985190dfd 0x2d761468287168d 0x2d7e13b8281168d 0x1b4c006800f0d85))))) (q (q (q (q (w 0x6425b0c6d30012 0x2ae25b1c00f0012 0x15ec48d4b658a0a 0x2d9e2be82a69237) (w 0x246a5b4c4d31511 0x3c00680090322 0x19c42e84b6b968e 0x2d9e1668b668ce3)) (q (w 0x2d425b6c51b0c81 0x146c3df4b6f859a 0xa1c5b6800916e3 0x2dc40064b73851a) (w 0x2dce143828d16e6 0xa345b98b71001d 0x2d1c13e8b69050e 0xa1c4ee8287051a))) (q (q (w 0x15ec56349dd851a 0xb5411485390ae6 0x1b3a4eec50513ba 0x1ea2563c0c5016a) (w 0x146c36a4b718a36 0x2dd628d87ce96e7 0x3400780090e5d 0x57c0ad869896ef)) (q (w 0x42408986dc96f3 0x2df608286e696f7 0x1b2438180b70ee9 0x1b1c05b876096ff) (w 0x53c3574b81958e 0x340084b838296 0x2dde3d98b76970b 0x3400780090c81)))) (q (q (q (w 0xe9c29e47bf8f7e 0x2e260628266970f 0x2bb25c5c17105d9 0x5341714aed83b6) (w 0x33406b8190971b 0x2e460a386ee971f 0x99a5c9c6370cd1 0x17e42f882a1041a)) (q (w 0x1c2a5cac5cf0ba2 0x19c4614b978906 0x11fc3d14b998432 0x29661df8a589737) (w 0xa7c2a3844b0b11 0x112e2fc866f110a 0x2e7625984af0af1 0x87649e821d0f21))) (q (q (w 0x2166162846710b1 0x20da5cfc22705d9 0x68c4aa483782de 0x26e64dc845292ab) (w 0x44c5d0c0670255 0x11f40ba813a9747 0x2e9e0338708974b 0x1caa268c66309a1)) (q (w 0x1c62331c2d1059e 0x1cc46e4719966a 0xb7e16f8a849753 0x2a162a288e10539) (w 0x29025d5c45d11d5 0xf441a6832303d6 0x1144246848b0b16 0x17dc31d88430d16)))))))) (q (q (q (q (q (q (q (w 0x85c15089b90bfa 0x55415b845d0226 0x2eb608186ec9373 0x2ebe283834709f9) (w 0x14f25d8c5090e55 0x42c32c4bb3876a 0xa7c38c801b031a 0x17dc34b8263121a)) (q (w 0x1604394879710d6 0x290200dc23b056e 0xf4c19483590a4a 0x15ac471858703d6) (w 0x19ec34588210ada 0x1eb459a801b0c0a 0xadc2c087a50f2e 0x126a00dc7610f0e))) (q (q (w 0x24ca085c47b074a 0x1d54475840708ae 0x1bb20f5c581166a 0x5bc24d4525828e) (w 0x1bb25dac4830746 0xaf43764bb782ba 0x2eee0a286ec9773 0xa742fd85f113f1)) (q (w 0x2efe060859c977b 0x23da5e0c3970781 0xf5c04880170646 0x12342c48357007a) (w 0x48409581290916 0x174c421868b0246 0xa7c2fe85f70b92 0xf615e810308d2)))) (q (q (q (w 0x246089845d14e5 0x279a5e1c4d715f9 0x13c41c34bc588be 0x2f2615a86ec978f) (w 0x10c653b8431092d 0x2c12067c0cf15a1 0x2f2e24b84990866 0x2f3632785b3113d)) (q (w 0x227a5e7c50514c5 0x2f4617286050bee 0x6ac265890b13f1 0x2f4e2bd89fc9217) (w 0x2f562e785f9113d 0x1caa5ebc4831555 0xa1c3954bd985aa 0x6e28d801a97b7))) (q (q (w 0x1ea45eec45d1579 0x2f7e28c851b0f56 0x2f862a5840713e9 0x1e8c0aa8bdf0035) (w 0x1c243d787870e96 0x6e00d870897c7 0x228450584e91575 0x1eac3d488b30746)) (q (w 0x22863a585190a36 0x1d2c3ba8be30036 0x584376401b8f5e 0x1ebc59a8baa97c7) (w 0x1dd43d782b70f46 0x1e1c3d687a317c6 0x1d2c5f18bde9757 0x1ebc3ba87a31756))))) (q (q (q (q (w 0x115c2d64bab8f0e 0x50424d8499080e 0x1e1c3d68b3503d6 0x12520f5c3a30f5e) (w 0x7ac459834b1532 0x146c3d587a90746 0x11f43a587a70a32 0x233c1b5830683d7)) (q (w 0x16bc29f45ad8a76 0x6c0f58baa919f 0x1dd43d78787056e 0x1d8411d8bbc8037) (w 0x23ee3f788fa83d7 0xa7424f85fb0986 0x1d8459a823b150a 0x1d2c28d87a90eea))) (q (q (w 0x10642504a858f5a 0x7ac0d58a848943 0x112c2f741eb8eea 0x1ebc59a823b13f2) (w 0x1d840f5820d0f5a 0x15aa0f5c74b0eea 0x1a5c33d856d0942 0x196432e818d0e32)) (q (w 0x146c39487a50b52 0x2cd43d782b90576 0x1ebc5dc81ea8897 0x3044be41eb8eea) (w 0x19bc09787190176 0x1e5c2f985ef0ba6 0x8cc5c344a18e52 0x54c01e86ec8b53)))) (q (q (q (w 0x8ec3d185a90d5a 0x1e9439487af0ec2 0x1eac0f588b30f2e 0x1d2c3ba85190a36) (w 0x98a0f5c7090036 0x22cc5c341ad835a 0x101c50246598f56 0x115c28089330a6e)) (q (w 0x1fbc34588e30b0e 0xe8c14e85fb0bee 0x75425089f88cbb 0x40c32e820f041a) (w 0x1eb459a86ed057a 0x1eac28d87090f5e 0x228411d874b0a32 0x2ec5df41d58ec2))) (q (q (w 0x20ee23d883a8943 0x7563ba81d503d5 0x1ab43768b1513a5 0x7ae3d1817102da) (w 0x1b3c47e88051219 0x8c03b883f0192 0x120c09c813b015e 0x117422588e2900b)) (q (w 0x17dc2f8868b035a 0x112e11d87af0bf6 0x4042258bb9113d 0x2cd40f587a3100a) (w 0x1d2c3b087af0f5a 0x7ae00d81d50eea 0x2f6a225c45d0b11 0x1eac3d4899b0452)))))) (q (q (q (q (q (w 0x162c28c851b0a02 0x1eaa2fdc5f70d16 0x140458348058a32 0x1ea422e85fb0b16) (w 0x146428d868b0f56 0x1e8c4bd889f0bee 0x1d843ba81eb1772 0x7ae00d87af0e96)) (q (w 0x6322fdc9530935 0x1c642d1897b8c1e 0x17d434b824b035a 0x8a434a868b0e56) (w 0x115c2d688e3045e 0x1974500849903a6 0x14643d583a31076 0x8ec39487a70f4a))) (q (q (w 0x11f40ba8b350f5e 0x92e3d687610a36 0x22841258bb90f5d 0x1dd400d81d503d6) (w 0x81c5de401b8e96 0x1d843ba823b14d2 0x20ac17041d58e96 0x75411d8209041a)) (q (w 0x1e1c3a587610eea 0x7ae2ab88d883ab 0x22cc2828a0b0d1e 0x1ea43d385190f56) (w 0x2f240ea424b8af6 0x92a0eac7870eea 0xb4c5ec424b8a36 0x164412e892e8b47)))) (q (q (q (w 0x15ec4cd85a30cbb 0x1d2c28c87ab0a0a 0x146c3d481d50036 0x14643a5468f8e96) (w 0x2774415c7ab0e33 0x6e0ea801b0d1e 0x75603580690b49 0x78402884bb0701)) (q (w 0x2286282853a8d1f 0x28160b983b50931 0x142a534cb810e11 0xf842d64a8582fa) (w 0x2ee620384949533 0x125a5dec3a30a79 0x7ec27e4bbf90ca 0xeb429a4bc983e2))) (q (q (w 0x8c4115872a8a6b 0x2f6e05787e297b3 0x214444288570dd9 0xb8c30286070bee) (w 0x1e1c3d78775056e 0x97412c859097bf 0x2f9e251891a97cb 0x2cfa5f4c45f0919)) (q (w 0x2f940e2872b03ee 0xcb25f5c57b0a0a 0x15ac246854b08ae 0x182430587ef1086) (w 0x132c4fe82b105c6 0x228457e8a630712 0x1eb43d3850517d6 0x1d2c3d188050af6))))) (q (q (q (q (w 0x14f257ec7871756 0x2bf25f5c4d50766 0x2f8c5d5874b0496 0x126a57ec7870f46) (w 0x2f7a2d6ca010b5a 0x3445794bab9556 0x92e125874a97bf 0x2eae5d5847b15f9)) (q (w 0x20825e5c1791795 0x2cd42c486950c1a 0x1dd43d687af056e 0x5041d1849908ae) (w 0x1e1c5d58afd08f6 0x2f8c1af895297c7 0x11ec41d83a30932 0x2eac0a08afd0f4e))) (q (q (w 0x10cc0b186ce86bf 0x281424b8a770d5a 0x149438481410f4e 0x56441b86ce94ef) (w 0x1ab41da85ac97c7 0x1e9c53b874b0432 0xd7c23d82130282 0xd7e3c38afd1756)) (q (w 0x219437683af17c5 0x1e9c2928a770e12 0x11f429287088b5b 0x1e1c1af85ad0a4b) (w 0x1bb21afcbab15fa 0x2f2c2d6c6cf02b2 0x2eac3d38bb70d5a 0x1e1a53bc78715fa)))) (q (q (q (w 0x1a344104bb7976e 0x115c3c38775056e 0x16b614185ac8d1b 0x1eb4346821b0e95) (w 0x1e1c00d8a770b5a 0x1ebc1af87ab1756 0x29da1afcafd08f6 0x2eac57e87870a4a)) (q (w 0x11f41d888368a4b 0x57438486cf0d5a 0x2194376814702b2 0x1e1c3d3835f0a4a) (w 0x2e8a1afcbab15fa 0x1682292c45d1316 0x2cc1ad803f03de 0x48c150858b0162))) (q (q (w 0x172c2d988851356 0xaf432786450baa 0x168c5cf403f8206 0xd7c13982790e56) (w 0x153437c40b38036 0x168e1df89088b43 0x1f5a2d6c4830309 0x11744c5468d88ba)) (q (w 0x117428d8648906f 0x11744e288de9357 0x8640338a16938b 0x151e1df8546942f) (w 0x29de38386fb1355 0x113c22880470c21 0x1174246838d077e 0x103c3e28409081a))))))) (q (q (q (q (q (q (w 0x122a023c64f0c7a 0x2bf62b682e30b06 0x1f643f786050c86 0x19ec57e4bab8ba2) (w 0x17cc43588430c0a 0x1a7c35589aa95fb 0x340c782708d3f 0x26ae5a4800f0012)) (q (w 0xb8a5f1c4d7170d 0x18144f4848b023e 0x17cc43585d31086 0xabc0f982da823f) (w 0x2fbe2cc8bed8552 0x14b4109853d0fa9 0x18142b782e70996 0x17443ec83890fde))) (q (q (w 0x414296c1291382 0x1dbc37c8717018a 0x193c2ea885c9383 0xe9c5144bf18916) (w 0x19143b588851453 0x286424582130436 0x103c3728469058a 0x2e24108812c9433)) (q (w 0x28640628bab15fa 0x274436e4a19881e 0x103c4e0840f1432 0x28660fa82aa9383) (w 0xd2446a4afd83fe 0x16640ef82ab05b6 0x1fbc2d0856c9757 0x234c24545a18c8e)))) (q (q (q (w 0x103c4e885a117e7 0x16844f086e88b43 0x23c45f745a1881e 0x14b413281010472) (w 0x103c2cc80c5023e 0x29e208fc6f90f2a 0x193c30682e30562 0x27863ca8bf30b32)) (q (w 0x6f40cb81d50eb1 0xb9c095856f057e 0x18342ea87ef05c6 0x1f243d0864f0c8e) (w 0x2f45f981e30e7e 0x26ac4f081010a5a 0x47c3b7827f04ea 0x1e543e586f90e2e))) (q (q (w 0x1db205ec40f0b42 0xe543e9411f90ba 0xe242c585010a46 0x47c13f8275165e) (w 0x1f644428843091a 0xb1430286070c16 0x1bdc38a899908d2 0x3dc05e87930fae)) (q (w 0x47e0a085ad02d6 0x1ee20cbc6970a8d 0x234c3c482c511ca 0x47c3dd81410dde) (w 0xbbc17983f4823f 0x7560ed82a6837b 0x27a215fca770dfd 0x173a1cac0c510fe))))) (q (q (q (q (w 0x76c223452d95ea 0xb1e2ed82c68b43 0x20ca2edc51b0fa1 0xfb433446ff80ce) (w 0x18143ec88510252 0x271c37289d11332 0x1f423e5c10111a6 0x86c0d787d5160e)) (q (w 0xac415381f5043e 0x2e2417382e30426 0x1f6411c85f10c0a 0x1d044f483950ba2) (w 0xa2414887cb0ede 0x40408f85990282 0x13f40ff82da835f 0x23aa3e5c599054e))) (q (q (w 0x17400080a904a6 0x185417c85b70b7a 0x484091848d06ae 0x182c0f185c71086) (w 0x2b4c20684090c0e 0xa2414889d11332 0x1c5c36e8467058a 0x1f40d787070e1a)) (q (w 0x5040808133030a 0x1a02000c11f01da 0xb8c37882b114f2 0x99443586051332) (w 0x17611c8599018a 0xaac3b581f71451 0x16642c585a10a46 0x2214421848d088e)))) (q (q (q (w 0xb144cc86070c16 0x2fbc02e86e508d2 0x4940c282890522 0x6000811f0282) (w 0x1464388893f0e25 0xb1410f805d8a36 0x5042d6816b0dba 0x65778001023e)) (q (w 0x2a6082852d10b9 0x4ce0ff81f7160d 0x2a637c81410151 0x234c05484830e2d) (w 0x197a000c0010ede 0xa0c00040a98416 0xefc3344001823e 0x61642e85cf114a))) (q (q (w 0x1c143ca86e90282 0x43ae85ad02d6 0x1bfa000c11f0506 0x6143dd41af8432) (w 0x1c2c0a081858dde 0x43b185ad02d6 0x175405482e48003 0xa0c08f40a98c1a)) (q (w 0x16ec27e40018002 0x1bd42078bf0823f 0x19c34d41e38fa6 0x11a129c85d0d46) (w 0x1f64321848b0baa 0x122c20786b90fae 0x234c12987d90c86 0x122c401865e808f)))))) (q (q (q (q (q (w 0xd5e44086e5130e 0x234c1f5821f008e 0x148e207848a808f 0x11a2d0c1051435) (w 0xa3c2d6c1770282 0x1c5420782be8b6f 0x50414785b70e2e 0x41445742bf82da)) (q (w 0x16ee28c821e8b6f 0x1ae434d840f0b41 0x1bfe082898c8b43 0xafa401c5190e25) (w 0x1d8a15fc00104f6 0xafc385887f830a 0xafe0a0800102da 0xafa44cc5991131))) (q (q (w 0x23da000c00104f6 0xb1436e42bf871a 0x263620886ca930f 0x14f24e3c45d0c5d) (w 0x27461d384df0462 0x1afa4f0c5190dad 0x1afa514c6c71592 0x29e61f58b810172)) (q (w 0xe9c564c22b1339 0x2fc605b89c695eb 0x2d425b1c00d16c5 0x262a5fac4b30962) (w 0x46a5fbc85d08be 0x25925fcc00f001a 0x4142964a87950e 0x143408f452d88be)))) (q (q (q (w 0x47e241859903b6 0x6fc5444bfb85a2 0x92e23f824a837f 0x249e2b689270915) (w 0x182430587ef1086 0x16de22f85b697fb 0x237a5ffc40f17ed 0x14143c84c018c1a)) (q (w 0x14143894c038a32 0xd2427e4c058a32 0x302622f8648980f 0x1c5437b852d10b9) (w 0x117c0f14c0b8eda 0x14140f1c6f50ed6 0xc2606c519180a 0x78c38940318ebe))) (q (q (w 0x103c60689d8981f 0x146460783a71816 0x26aa605c483043e 0x2d02606c27f04ea) (w 0x301a5a0c59905a2 0x2d42603c59903be 0x1bfa607c2cf04ba 0x2c2c45046ff88be)) (q (w 0x304628c8713074e 0x304e28c85050f6d 0x228260ac27516ed 0x1edc5bb83a70462) (w 0x87a60bc51917f6 0x303c60b4c199826 0x106415f4c179832 0x122c2468111082e))))) (q (q (q (q (w 0x2ec3ec88430256 0x2e64302860b0182 0x1a5205dc06711be 0xb1459a85890152) (w 0x182459e8b508153 0x84c5ec82e7059e 0x141441788a10996 0x30628c87ab074e)) (q (w 0x16640d181f5048d 0x2d1c5b184f883eb 0xb4450c42478b32 0xaa43408b530b32) (w 0x21da15fc59917ea 0x1664181830508e2 0x67416882be90ef 0x28662cc8afc857f))) (q (q (w 0x1f5257ec45d0e2d 0x1bd259ec6f5058a 0x2d8c1574c1b820a 0x2fe41574c1d8d02) (w 0x2d4a60fc59916c6 0x26e435d4b53981e 0x1aac35886a7181f 0x308628c8067041e)) (q (w 0x285e3ad8a170d4d 0x308e134820d0545 0x1372612c0c50476 0x1c4c3888a0b161a) (w 0x2c3628c851b180a 0x1dfc3be82c5127d 0xb92613c7830dce 0x17e430282a1040e)))) (q (q (q (w 0x26e2614c5cf0fb2 0x1d943af876f041e 0x44c61489e90256 0x146428d8c27117a) (w 0xd7c469887f043e 0x21fe2828a0a8ecb 0x1dfc3be89b9874e 0x17e42f88c24984f)) (q (w 0x44c40885cf0ba2 0x1da44dc876a9857 0x146428d8c271856 0x1d961af8765043e) (w 0x238644f88e114b1 0x29da3edc7db1331 0x120c38a8717081e 0x29de0898c249373))) (q (q (w 0x237a612c38913b1 0x30b63ec8c278c0a 0x227a617c40f14d9 0x30a40954c318562) (w 0x30d628d87b49867 0x19224e2c40f1389 0x1fac40b4c3795f6 0x1aac3588c0e8fd7)) (q (w 0x1fac28c8219040e 0x221442b46ab9842 0x1fae2fb88510d63 0x181430387d70dee) (w 0x2bbc4bf82e5081e 0x103c4144c0f917a 0x414c7d30dea 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76170591781472191932211287),(1,14564114486),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,117660227911766),(18,6863013036624933150855),(20,8191106557836413485191),(24,450641005487343308006477807648),(28,109960827576454),(30,20771215915279992755492794126762762269),(31,480499473145944359174848778923432426545168),(35,5111781306086267657284799844057119),(46,41375426299037213175022378426036387870),(72,37782510891627869292978198),(78,98416425255046),(84,343040185240794027425114630026982366371869),(86,121508115685522),(89,9335016373882610393174),(93,1349331213576626669451669477568332326569762833),(94,2810198825071744744882527671903265782497992736),(96,5131979524583318927764439362297888),(103,87971601784967),(121,2048159),(133,123709554950289),(135,1441220604597805088),(143,1139533313889231021),(153,1121528813870096557),(194,76170591209460056560238623),(196,1342097980676988938),(198,23757373539),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,227056936476722),(204,92918531571846),(205,95117554827398),(212,136355079839911),(214,1396146124410445865),(215,19647258389713345988182033),(217,100066833784966),(218,126455112851590),(222,188022327369750),(223,8560329705972183736487),(225,1040455772025569414),(234,1126003273486450861),(235,13282160193960348811304),(240,102266125508746),(241,614090801749844793421142949919),(245,9335174032310597877969),(250,71637082906803199559491757),(266,117269494144196338226946082),(267,37781330205425513064038426),(270,1080969473349263407),(271,46),(272,12987052816778589241376),(273,125359158403281),(274,2271877479334687806636249575604240),(287,194069708595270),(291,8707890146113576337576),(292,837770147146154130),(293,139104932847702),(297,86443509156582621647732767),(303,9335178537559492624589),(333,12618009843415447429145),(351,76473708680091388559597722),(355,2515266397298923014271456770277404),(367,309521584107519482296655028257),(379,1121528813870399641),(380,14794739153262386675778),(389,127008761110663),(390,1585335794821431376),(393,1085489569477017735),(394,4612231016111217016920),(397,118211795402887),(400,1139548161054310573),(406,139104597450972),(408,9150666051479267508390),(409,13355909257),(415,1049431082355728518),(418,181424519471114),(421,9187564043776204480729),(427,41210611658976958286227399310617870367),(431,117660630597718),(432,1121528813870309581),(436,53199082463660704275710088),(439,130303671771274),(441,113650833504979999760326688),(453,127558852468871),(455,14564352146),(457,106115489988641),(458,3209981194294905790490),(464,125358554357905),(477,247614305056154502556540813318),(480,1026944424662892697),(481,4612231002365173915680),(484,14564352151),(487,137455128559821),(497,414379550068752410),(536,75264524628598619127906464),(538,1040450825363832978),(542,127558852821207),(543,194069976989770),(544,1121522216330772632),(545,1117015867454570648),(547,819754099772031030),(549,1711436585662947388),(560,16107618358),(561,100067437764751),(569,16913268957),(570,12987016787981636993041),(579,9335169519364047798472),(580,3579082729849386254368),(584,36574286124867379909623833),(592,117570471175457090184601610),(593,1884387),(594,1139516821147582617),(597,132505111208081),(604,2048215),(607,8412728725739308417174),(614,2454431560583041301546289728946210),(616,1819515829424324652),(621,549708248927772503640134795290),(622,9335174030106943537182),(624,1117024664621465768),(625,75264635363109006095352008),(626,1117020816129196200),(627,1117024664621220008),(635,1126029664382828716),(641,999917329071677587),(645,1013431976714305681),(649,8892375595203209781421),(650,1135039063399170220),(654,1040449725516931219),(657,12987052816778924843040),(658,309514329519363418673834614801),(662,1292586425208004637),(663,819708462119526425),(666,1085492868750647441),(675,203417436479538),(679,206716306915413),(681,2072791),(682,118211594076295),(687,138555110105300),(688,138555110105268),(689,136355885252788),(690,138554908500148),(696,238056146214944),(698,1843387),(713,1117024664621359272),(718,14351864145614343323654),(719,1035949974448357515),(720,614061784394137472296529682448),(721,1666400589724704818),(722,14942159955973048975366),(723,8302034746647998890038),(724,132506721984657),(725,37783396411922746180075552),(726,41875712459462030596721836819070246943),(727,70427603630808318149271692),(728,1932097572630560800),(729,3547451),(730,4612172457770182328380),(731,1558298803222863901),(733,113),(736,3449113),(737,3514649),(738,3547417),(739,3416349),(740,3514653),(741,3547421),(742,3121439),(745,3514655),(746,3547423),(747,118761685909639),(748,1085497266528559277),(749,138553901154351),(750,194069708595222),(751,127008090284179),(752,16980361403),(753,2711851),(754,999910181239398539),(755,106114416058422),(756,2988710328605905862662),(757,999887088878043281),(758,176475576131606),(760,3449143),(762,3547447),(763,3383611),(764,3416379),(765,75264044999740253590356128),(767,3121467),(768,9150548930945954291766),(769,711649014735487006),(774,3547457),(775,3187043),(776,3689727158897085054986),(777,1044962120431968425),(778,14647165200672710262850),(779,127008022683795),(780,14942313105852063088706),(781,4464634536726975152160),(782,123160135041225),(783,14497276105),(784,74962256293719262833090758),(785,441401147832811542),(786,136904701657289),(787,1008911880251637793),(788,999913480042930315),(789,3383639),(791,3579082729849721454614),(792,3514711),(794,73752592532275843088703636),(795,2842911),(797,3514715),(800,1035908187906162790),(804,252569087859940504999859339296),(805,999901932352168075),(806,1080944184179867760),(808,80273610948636),(809,1116972981198831736),(810,123708817064096),(812,75263528270187470340800598),(814,1139548161323139260),(815,1288047087694618638),(816,711622069653323793),(817,9335016375533689962582),(818,1103507267864068296),(819,2072801),(820,1558314196050108445),(821,118211459817607),(822,1670904189352116284),(823,3416435),(824,3039519),(827,1396180211485564950),(828,1414199006430904349),(831,188022394642454),(832,1026919683100868776),(835,1441187618846146589),(836,80274080784430),(838,1135043453593067613),(839,576949882148828622187618730155),(843,3383667),(847,356564513825117191231429148688),(848,1085489020191482032),(849,10551929453568162258958),(853,5111627777339743575540334267203615),(856,15386142975576550891549),(865,684627416971264024),(880,126457998663827),(894,3394570222326268510222),(895,3579064684661128273942),(908,14362222678),(909,1035949974448898253),(911,1085489569544609990),(913,837749804301860922),(915,864771402066083904),(917,963869287847886934),(919,1008886590141939808),(920,7822338331537795268742),(922,4464634531228745654297),(924,231455318671448),(926,238047958810646),(928,1135006073687965820),(929,616564265231091863081573466134),(930,76473745596118427655340192),(935,188022394642502),(936,2029367045683685826574),(937,15238010518356749910103),(938,4612231002365173923872),(946,41376765158453096634798749063814840351),(957,837768498281513018),(991,1035926881885814886),(997,623989184867624573849180717226),(998,1966310),(1004,3383583),(1005,1292601816894406685),(1006,1445673074652561430),(1007,9150621011629736509529),(1008,1292568831210160160),(1009,1288061931168718870),(1010,3247018787734728941582),(1011,122059549188238),(1012,238048629882912),(1013,1878228102153723933),(1014,1126002723125698587),(1015,3449209),(1016,3088705),(1017,176479737380968),(1018,4464634540573453582368),(1019,1008908577555079195),(1020,9150593986187708997784),(1021,1026940026482163865),(1022,8191178615430451511443),(1023,100066833784975),(1024,12986944725439260139551),(1025,131951998918686),(1026,131955757334575),(1027,132506252296263),(1028,1026942225639629000),(1029,1040456872677785742),(1030,8412715216040072102030),(1031,131948912320605),(1032,10551929455768729026591),(1033,1080925487582650427),(1034,9224218816401005338771),(1035,1288061931168718862),(1036,10551974495063806042126),(1037,7121262966551994310710),(1038,896295497529737232),(1039,968374535870169230),(1040,1441220604597854256),(1041,68916963067816319242608790),(1042,8191327264458348347539),(1043,10551974489564368805902),(1044,614090799167233063608360853552),(1045,16107880534),(1046,8301904115868982468750),(1047,139104396050640),(1048,1139548160853295306),(1049,19647258394216945615552526),(1050,122059750981647),(1051,1292601819042349088),(1052,37783211944482009621430304),(1053,132506252411040),(1054,8191322730618527359118),(1055,963850593868234838),(1056,138551150198956),(1057,3514721),(1058,2892097),(1059,37782510891631169639940128),(1060,8892344075504450085024),(1061,1292586425543950368),(1062,3121473),(1063,4612230989719649124381),(1064,3383643),(1065,8191327264457341853834),(1066,2842939),(1067,14021083914122044071965),(1068,4612208481068501950493),(1069,1134987379708313724),(1070,10551929453568162258973),(1071,1139536065151565984),(1072,127008023118026),(1073,1139536065151107225),(1074,1139536065151606984),(1075,1585335794821431328),(1076,125359426797777),(1077,3383607),(1078,127008023118029),(1079,2629943),(1080,2398324453952576552982),(1081,2810167),(1082,157783609884694),(1083,139103590678751),(1084,3449175),(1085,2810143),(1086,3088727),(1087,1139547611097522384),(1088,9150593984536427307062),(1089,2892119),(1090,3416445),(1091,8301854576272678551606),(1092,14315123807345938333762),(1093,122059750490251),(1094,139105000005820),(1095,138554572242991),(1096,16779059359),(1097,123709488177302),(1098,8191075032088930623635),(1099,8191196629828960985235),(1100,1004406083547447435),(1101,824241204979908742),(1102,2213875031463086571546),(1103,1414163272303042586),(1104,139104395854000),(1105,9335137994166656278737),(1106,3416411),(1107,2842967),(1108,8191322734466214019207),(1109,9298280537558256320614),(1110,1040453574143377550),(1111,190221686333466),(1112,1135030815182258288),(1113,9187528005075795230806),(1114,1139543209829310624),(1115,8191291226311789510790),(1116,68917073707744515891708064),(1117,127008022642771),(1118,138542827675707),(1119,137993071861818),(1120,72846340947973834312122568),(1121,2398292919958622093326),(1122,122059751006406),(1123,123151745015835),(1124,1013397337668722827),(1125,74962293209726508034556072),(1126,1035930179480633371),(1127,596758433233548811791408177292),(1128,72543814318141199938093198),(1129,16913268829),(1130,137452511010989),(1131,1080987070167130256),(1132,132506453704913),(1133,4612231007314788417568),(1134,1040453573673074823),(1135,1441187618040840209),(1136,4280036471257505914906),(1137,1711436585998450748),(1138,4612231004564197179424),(1139,105564995944592),(1140,209461327659040),(1141,4612208486566060326944),(1142,3394592755169422950425),(1143,3039543),(1144,137451504312474),(1145,3121529),(1146,2398346977999168208922),(1147,2028448957264014187361744988487686),(1148,2028404384168011861222355525255174),(1149,231462835003508),(1150,1693419988130209817),(1151,1135043456143368222),(1152,1126002723126460477),(1153,3088755),(1154,1085497817962438868),(1155,999913476620140679),(1156,1666400589724663858),(1157,8596934906012781469751),(1158,170428262178838),(1159,4611978784842451255318),(1160,132505581207753),(1161,999887088878010503),(1162,67707778714526292569571424),(1163,137454121246859),(1164,194071923327064),(1165,139104396001450),(1166,1139548159443116093),(1167,139104395952309),(1168,1666385743700254775),(1169,999893136259145867),(1170,136355885293748),(1171,7627057597234467296523102452383776),(1172,1121528813870399654),(1173,1085497268072218825),(1174,1139543212178481356),(1175,9224489064268377325748),(1176,3187019),(1177,132506252443864),(1178,194068164771872),(1179,1040455769877454919),(1180,9335178535359059861691),(1181,131951059542065),(1182,1080943079768596527),(1183,5050916748228279694518374927663136),(1184,132506252296327),(1185,127008023068814),(1186,864759852227338299),(1187,4612122915975257653274),(1188,136905372598441),(1189,8191268687422998823051),(1190,74962293209726508034818248),(1191,1026944424662982860),(1192,2804242887868810346502),(1193,1121521666642092236),(1194,136352328163480),(1195,68917073752784360724545686),(1196,1026942225236975816),(1197,76473745596118427655413920),(1198,1693419988130127897),(1199,1693422187488927769),(1200,14832787602),(1201,132506252296390),(1202,129757540335803),(1203,8486340044052466122886),(1204,1035928531555762310),(1205,106115020226720),(1206,68010268680587349425651862),(1207,74960522106096258303393944),(1208,9150422813659485626426),(1209,8191075032088930558091),(1210,1013428677173059743),(1211,1135030816055304352),(1212,1139548160517677269),(1213,26106183779),(1214,30831261152755906758393862),(1215,29319845722916825407553568),(1216,1013412731167121555),(1217,136905573990569),(1218,999917328870744214),(1219,711637464963850270),(1220,1292581477406097430),(1221,1292586425544015904),(1222,7084234324780115484736),(1223,10551929440923711389721),(1224,11585118260681431556122),(1225,108862389870731),(1226,8302034753246612430993),(1227,2029367045683685801998),(1228,1441220604597633053),(1229,1085497268072095913),(1230,1121528813870252208),(1231,3579060207452397232153),(1232,132505110650929),(1233,931027632500442595834974445600),(1234,1126034609567867050),(1235,1292586425275514912),(1236,29319698112917294823981070),(1237,68915671624575129729958038),(1238,684626310412361752),(1239,515043509127709532471063355532),(1240,127008023134358),(1241,1558314197057093658),(1242,8191291226312393605264),(1243,3579082729849385910298),(1244,623996741428332519428215537694),(1245,4464580488581832114208),(1246,139104999981261),(1247,2029367045683685834774),(1248,41874373657005595040177240808955961376),(1249,9150404799260976144438),(1250,309521583406448610461832445969),(1251,4612122915975593197590),(1252,1445724207111176252),(1253,9187577559523492823249),(1254,37783396411922746716946464),(1255,4612208486566060097565),(1256,136905372278929),(1257,37783211944479808651763729),(1258,122059347337287),(1259,8191178615430451503246),(1260,72846488431799447537066016),(1261,132505111371945),(1262,139104932995265),(1263,999887088878010513),(1264,131951596265496),(1265,1585386372356341792),(1266,616567892894588977933727752392),(1267,1558296054108479517),(1268,10551929453568162258970),(1269,116009685147786),(1270,2398346977999168208925),(1271,1085473625619144864),(1272,136904701657257),(1273,999917878961684615),(1274,1121530463808970968),(1275,231455318769768),(1276,170428262178854),(1277,37782510927659966658904096),(1278,76473782525637020488368316),(1279,309515841008809956668782952480),(1280,1013431976244936864),(1281,132506990280809),(1282,8892344075504718176401),(1283,1585381974309797920),(1284,127008090284242),(1285,1121528814205984976),(1286,69823657405475453366616211),(1287,12483518599),(1288,1288077324264382489),(1289,8523395679379327803539),(1290,1139540462862344379),(1291,3772978839978050109635592542486559),(1292,1067475719784079514),(1293,3579082729849721454618),(1294,132506721845421),(1295,3394597274164025049110),(1296,4464526444834265972761),(1297,15436529718),(1298,157786093273114),(1299,14020088505352482938909),(1300,450657932477955236980905410574),(1301,563013730599133213),(1302,2176963516271499100182),(1303,8265082650124920168495),(1304,309517654212968340240143351840),(1305,29319845722916825407553565),(1306,138546586230830),(1307,972895731106177177),(1308,4464548965583463874585),(1309,968376734960574611),(1310,12617969311018800898073),(1311,849303340732224389175256293408),(1312,277331515718236839119298248748),(1313,277331515718236839119298248765),(1314,111838256409773803523727442),(1315,3579064712148986077210),(1316,8191075032088662122631),(1317,127008761372838),(1318,36574286079816538886766617),(1319,1013428124329910414),(1320,9335178537559157080281),(1321,1040455773166420102),(1322,8191322725120096723079),(1323,999917878962192582),(1324,1666395639640449079),(1325,129757808771242),(1326,1818811),(1327,1085473625686147217),(1328,7504778786271530248286716805054498),(1329,132506990485680),(1330,15369691238),(1331,8892272001415120257192),(1332,7896026205551489368087),(1333,62871706699349633019265160),(1334,3579082729848245288992),(1335,8486340044052466122895),(1336,29319845722916825340444701),(1337,29319845686869884500394006),(1338,139104395927753),(1339,94912114212919697002061855),(1340,6715326495140123959319),(1341,106115422855322),(1342,8892357587952868188320),(1343,203424885801042),(1344,96718677547955175890878481),(1345,9335137992517187346592),(1346,1013431976714576017),(1347,8707890147764991492283),(1348,1044962122311057576),(1349,1040433780786192519),(1350,4612231007314788188185),(1351,127007552954503),(1352,1121521666105204940),(1353,564568668182818492454092210336),(1354,1121521666105114777),(1355,240186967199489069562191888409),(1356,8892357585753643548848),(1357,1135044011470029001),(1358,8892375604000980631757),(1359,136905372827849),(1360,1441220604597854240),(1361,11806479192865622065184),(1362,139104865444013),(1363,1139547609687875765),(1364,9224218816401273946282),(1365,2072798),(1366,1117024664621293736),(1367,139104932995241),(1368,864788446711185552),(1369,999886538719502471),(1370,1080966175754420251),(1371,12987070831177165439005),(1372,139104597409980),(1373,1121523866068074678),(1374,5050916748228279694518374927654944),(1375,1445708812606111776),(1376,9335178535360200933549),(1377,10551785325185745502233),(1378,1126032413161791658),(1379,963853886832238615),(1380,9187564043225106063505),(1381,711622071800832030),(1382,3579064714899577110557),(1383,4464548965584940040218),(1384,87971601760391),(1385,810742502202261534),(1386,16711868617),(1387,9335169523759611076788),(1388,864790096045736000),(1389,563016479378202653),(1390,563016479713746973),(1391,7084391984856363483200),(1392,1126002723126616218),(1393,8523143442064859005063),(1394,563013730934677533),(1395,137451504312490),(1396,76473782304935348033396906),(1397,8191178618729053544595),(1398,1139548159846342829),(1399,16912228445),(1400,8264857502583775559738),(1401,1013397337601654926),(1402,1121528813869965457),(1403,83569393647649),(1404,1116976276981882908),(1405,123157785321530),(1406,1134993974026280990),(1407,8412683687543608770707),(1408,1134986279055695888),(1409,16913244361),(1410,1026944424327389329),(1411,1121528814205984944),(1412,15436333086),(1413,8892141388778314014750),(1414,9335178538103676985374),(1415,1139547610761617589),(1416,1139547611097161909),(1417,72846193360510996046348500),(1418,1117015867252736089),(1419,16443400338),(1420,190221350682650),(1421,72846193360510994770821273),(1422,9187347838004714782750),(1423,68917073752784360993030304),(1424,1135030259721445407),(1425,106115154411566),(1426,16175112368),(1427,864744459064320025),(1428,8191178615430451511449),(1429,14020088512499308519453),(1430,9150611980242568675448),(1431,1116991675178483832),(1432,6863013045421898612871),(1433,12618581870388051640342),(1434,1135024761962668118),(1435,9039904513996642492566),(1436,86871821705354),(1437,1139543211641413819),(1438,1135039055009423421),(1439,76473782579687361432944813),(1440,9335119977016817238189),(1441,37783396366853211378892825),(1442,9298276004824792498293),(1443,124806650757288),(1444,8412557571359201657000),(1445,68915413320611904489603206),(1446,1135039055613829232),(1447,136347831435357),(1448,1139544861982556347),(1449,9335178537559156818107),(1450,1540297598852866070),(1451,1126003273486483626),(1452,7932924197298468274200),(1453,16107421726),(1454,136904432951468),(1455,136904432869548),(1456,810742502202212376),(1457,1026919682631098536),(1458,139104597450940),(1459,1139516821147631786),(1460,9187564043226314096808),(1461,9335137994163635978408),(1462,1035908187906162735),(1463,1139544861982597307),(1464,126458199195695),(1465,126454038126616),(1466,136354877866031),(1467,1008905284121591904),(1468,684626314707345437),(1469,10603683867),(1470,102258473951259),(1471,7896044219949998620695),(1472,963870386016215063),(1473,1008885483583037465),(1474,564555065922452710034360025104),(1475,132506721845393),(1476,1396163716931960863),(1477,869298093987979409),(1478,1441187618913247257),(1479,968367938397724810),(1480,1008859097451470879),(1481,1292601818035249181),(1482,86742641432381106170314774),(1483,123160268374046),(1484,2398288416358994722833),(1485,123160268374102),(1486,16711983320),(1487,869298093786661009),(1488,10551749296938616569873),(1489,10551803348380549373969),(1490,1013416029702013070),(1491,7895918079570966880271),(1492,1040453573673099399),(1493,76170554748372457339699339),(1494,963817603216957467),(1495,137455128387754),(1496,8892398114299515830358),(1497,1085495068646047889),(1498,1085491219751231641),(1499,963875879145185297),(1500,1013431976714698841),(1501,963817601472126993),(1502,132506722246832),(1503,76472970819354883301900448),(1504,1026944424662933657),(1505,1139543212379472041),(1506,1558298802887548957),(1507,1067475170766446734),(1508,137452510912685),(1509,8412728729588269785233),(1510,1589803657770491930),(1511,139104395796656),(1512,19647258443769187041280026),(1513,9335115476167445512380),(1514,1292566082364039194),(1515,2072735),(1516,8892294512816187121750),(1517,1288112510515544095),(1518,616566985867709923645450575904),(1519,1013410532143865998),(1520,1121528813869506649),(1521,1085494515601842321),(1522,139105000063157),(1523,139104396034218),(1524,1585320400517333021),(1525,1085494517279621265),(1526,76171550872552437655683226),(1527,76170554748372457339895962),(1528,37782510927672059474731033),(1529,12987642858149434294304),(1530,139103590383803),(1531,29319698144455136666443805),(1532,8412526040113757798555),(1533,139103187722413),(1534,794833979003523541892223139872),(1535,36573585103536238486609949),(1536,1950094375933706257),(1537,1139541010738053167),(1538,1139541008456212510),(1539,129757338886283),(1540,252569087712362037263535964189),(1541,5132063715387687877308689429307424),(1542,8412557571358731739286),(1543,623996736779707964763312357408),(1544,9334863236101109571614),(1545,1139541012885798959),(1546,8264965598322963456096),(1547,76472823236375848151679023),(1548,139104127549536),(1549,131948911779867),(1550,75566276283484032883556506),(1551,564568062428469950298868482206),(1553,777520038599202472565867233302),(1554,72846488039968137544212512),(1555,1855518783758925841),(1556,86742825904327641916506138),(1557,3209999211443200983071),(1558,1292568830337613841),(1559,36573585126071831024336928),(1560,1414234190803034138),(1561,160950341171321142648986877966),(1562,126458870366255),(1563,37222156662733011364367489141735440416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404215,get4 s2404215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14142ca84570c91 0x1bac36f86f7081e 0x30862cc82b1056a 0x20642fb820f0541) (w 0x30841728c290c0a 0x146c28c81131052 0x83c10b4829843e 0x44c61488170416)) (q (w 0x228437a4217856e 0x30e622f86dc9843 0x1c1c37d851b0c92 0x30ee2418715081e) (w 0x9a417282391201 0x17443ec85f10c0a 0x11744f149018b32 0x1b943ec865e93c7))) (q (q (w 0x2e6446f80c50c0a 0x87c61ec06702aa 0x1a6c2968252987f 0x55410f8c3f0d4a) (w 0xb1412587ae84a7 0x197c3ec860505ca 0x1ab4376821900ce 0x92e0aa821f04a6)) (q (w 0x94e372845f06ad 0x1eb4376845f0175 0x30f43cb87a50e52 0x2ffc34d40bb82aa) (w 0x94c05d86ad0d72 0x2ee0aa821f0496 0x308441781c9048d 0xe245fd8505123e)))) (q (q (q (w 0x122c40086f908ae 0x1bdc37a840f138a 0x16dc28c81550de2 0x554600864f0c7a) (w 0x30b432f424b843e 0xa0c12586ed04a7 0x92e0aa821f00ce 0x1a6c22f81550b41)) (q (w 0x2ec12586ad0506 0x16241aa8a428177 0x2b24223424b8b0a 0x21ac5c4876b0ed2) (w 0xa4414482e70c0a 0x14640aa848d0712 0x87c108820b0a36 0x87c1058155126a))) (q (q (w 0x62c1a683ba86af 0x404134845108a6 0x174448088a50be2 0x2d045b1418b8b9e) (w 0x1a021ddc599054e 0x7d65fa83bb03ea 0x174410485f11711 0x55406286a31186)) (q (w 0x14b62848a0a8777 0x1dac3b48af5088d 0x146c28c82890776 0x16864378b88888f) (w 0x7d412381db1551 0x2fd414882890b32 0x19641448bd883eb 0x16de28c851b0f56))))) (q (q (q (q (w 0x2fdc539840d0315 0x4140c5c45f10ba 0x3140aa86f30f7a 0x306c3e0818a8cb3) (w 0x62e06281550dea 0x134c4178aef06ad 0x84432c818b074e 0x1ac28c851b0416)) (q (w 0xd5a0c5c21f00d2 0x62e0c586e508be 0x62c10f8291088d 0x2ec10f85b70176) (w 0x5542d082e68317 0x167410a82e686af 0x4b4088810d0186 0x18342ea810f0256))) (q (q (w 0x55422e848b0c9e 0x26cc1a688888187 0xc8c09384a1082e 0x210c24682670916) (w 0x182c22e886b10a2 0x30417387af0c0a 0x1e5c0aa820b0422 0x43603487290f4a)) (q (w 0x87c105821106ad 0x2702087c21f0776 0x494087876d1816 0x1eba087c155043e) (w 0x434060865f0fb6 0x1d843d686ed02aa 0x2ec10f818b021e 0x2b8a086c2830183)))) (q (q (q (w 0xcc06a80730362 0x14003811a81ab 0x15402b87ca821f 0x1f4c2848c06824f) (w 0x9d4093826d017a 0x4940aa821f0a32 0x49c5a384fe824f 0x9fc2cc805500ae)) (q (w 0xe9c255405784ea 0x32c05e87d3165e 0x9fc13a80570236 0x87c28c8155024a) (w 0x1bb405487ae80af 0x55457780570f5a 0x87c05d80c1021a 0x2d24167889880af))) (q (q (w 0x46c13f8bfb17f2 0x2fec60640a9824a 0x15c43b80a90196 0x3540ca40578182) (w 0x76c27c40a98946 0x14ea08dc5991432 0x68c5d5412786ea 0x1cac05e8b2e8317)) (q (w 0x62c054811a817b 0x2fbc122826d017a 0x554092827f04ea 0x15c05d80c1021a) (w 0x2ee3408c1e8153 0x21dc13f8275057e 0x49408680570152 0x3c5c240578182)))))) (q (q (q (q (q (w 0x85c3ea40a98012 0x2f628c81550efe 0x2872060c2b10405 0x44c3ad410d8456) (w 0x30ac61e86a48237 0x55410f8765142e 0x62e141805706be 0x1dba136c2170fad)) (q (w 0x1fa215fc155042e 0x122c061864f0416 0x1e0c3c0845d081e 0x55439087730ef2) (w 0x9b60aa826c8187 0x30ca1a6c155181d 0x1ce42e8435782aa 0x82c5c384cb1032))) (q (q (w 0x9b4207834d0426 0x87c05e80c30d56 0x103c61b40bd82aa 0x30e39087730f02) (w 0x9b62cc8bfd05cd 0x146c05e88290185 0x15c1af818b043e 0x103c493434d82aa)) (q (w 0xad43f786430dee 0xd5c2e887d90562 0xd3410581131032 0x166428d80bd0186) (w 0x62c1af8155043e 0x1534125405780ae 0x15e23f8056817b 0x7d43dd82c50ddd)))) (q (q (q (w 0xa0c02b87b90562 0x282a061c0570f72 0x1ed40c283a71826 0x1abc28c851b0f6e) (w 0x1ee4062821f035e 0x15c3d187630186 0x15c14187b88187 0x30e02b8b910186)) (q (w 0x1bba0c2c23117c5 0x87c357806704a6 0xb14472418b80ae 0x305c37787bb11a6) (w 0x15c061821f0316 0x1dda061c0571722 0x17442fc85f114ee 0x304c32e418b8b9e))) (q (q (w 0x2f5442e41af8b32 0x1ddc15a81130f46 0x15c37781470186 0x1eec14181ae83eb) (w 0x51c0fa8763042e 0x30c3bb821f0dde 0x6143da41af80ae 0x7d628c851b0f6e)) (q (w 0x1bbc0a3818b10b9 0x30c3d1821f0ec6 0x12ac60a418b80ae 0x14640fa87b7074e) (w 0x2e8c35741f5843e 0x44c10f81f51852 0x62c37781470562 0x15c0618777035e))))) (q (q (q (q (w 0x261c02e405788fe 0x87c57e87170c4e 0xa24585405d80ae 0x1c44269805d170e) (w 0x87c28c851b0e26 0x2b2c4dc405d80ae 0x15c10f870900ba 0x120c38140c38906)) (q (w 0x6be2cc8b0c8317 0x1c542078acb04d9 0x1a6a0d7c709035e 0x6ba0fac16102d2) (w 0x30c02b821f0906 0x32e0658602835f 0xb7a0d7c47f035d 0x14ec265850111fe))) (q (q (w 0x84c4dc83a7170e 0x86434e821b0e26 0x1c2402e87150e2e 0x27f202ec057043e) (w 0x17445085050766 0x166438787130d3a 0x6bc10c821b0426 0x1f4202ec057043e)) (q (w 0x103c2b741af88ba 0xf841f380fe8437 0x11fc241805c84a7 0x9b6241880280bb) (w 0x117c38a840f12fd 0x1c2436e84dd02c2 0x15c10f826d0906 0x1a72136c2d10562)))) (q (q (q (w 0x3c32842df9822 0xb7a1a6c00d0012 0x9b416782190906 0x15c0c58057043e) (w 0x17623f80c300ba 0x34004800f0c99 0x8ec1df85488317 0x17a216fc49f04db)) (q (w 0xc3400e8097022a 0x1d3c33f8451089e 0x1a4c31588511086 0x117447183bf0d16) (w 0x238a00ec40f0df6 0x2b2c61d40978d16 0x15c10f8599161a 0x30c02e829906be))) (q (q (w 0xe9c29d405d8906 0x13e40f984f68187 0x11fc02e41158b32 0xc3611d889c80bb) (w 0x15e02b805d172d 0x1763c7851b0e8d 0x1721abc51b0f1d 0x27445b443b380ae)) (q (w 0x141c54a87428777 0xeec1d38537093e 0x1464108879109a6 0x1d743a3878d077e) (w 0x2d421ddc47f0f0e 0x15343ca8c03059e 0x195c0c685430a96 0x12ac2d2877115b2))))))) (q (q (q (q (q (q (w 0x6141d3823d0476 0x1464108879104d2 0x18cc31685f50cde 0x1e1439283bf0cfe) (w 0x103c23f8787096a 0x1e1c06283bb0f26 0x1a4035875d08fe 0x1d1c38280670d52)) (q (w 0x146417b879080d7 0x52437442698e8e 0x1e241ddc6a305ef 0xf9e382847f0f0e) (w 0x21e42a18be107e1 0xf9c2e785d10cde 0x9a424f85190f22 0x1e1c0628747077e))) (q (q (w 0x1c14035875d08fe 0x15c3c484830766 0x18cc2ea83ba84d3 0x1ac3ae80c50cfe) (w 0x103c24183b30e0a 0x11fc3c382690f26 0xa0c035c0570f12 0xeee0ff853884d3)) (q (w 0x7dc093c12711a9 0x143428c8791167e 0x166413f827515b2 0xbdc32443e78e8e) (w 0x1c941f3879508ba 0x120c38284b50f0a 0xecc23f8787081e 0x1e24134879300d6)))) (q (q (q (w 0x7c45b1405780ae 0x9a60a486e680d7 0xaa415782cb16c5 0xb4c5a343b38b32) (w 0x212c32f43e785aa 0x54c34d444788be 0x2c8438b44a18292 0x67c0d182368b43)) (q (w 0x1284330869c8b6f 0x190428b864c8943 0x2c9424180ba8bd3 0x8cc145828513de) (w 0xf4405e40bb82ee 0x221432184510916 0xe442e787d9114a 0x2f6223865f020a))) (q (q (w 0x1dd232bc1450ddd 0x11c4dc4659975a 0xe6429d4047843e 0x4561f381148cbb) (w 0x128c1a3868f175d 0x20bc11484f708e2 0xf9425988d91142 0x141408a85950b22)) (q (w 0x142409341158b32 0x2102093c5990452 0x11c602b8127022a 0x1c5c38a82bd0039) (w 0x2fda00ec7030dba 0x12c41a686618292 0x2d1c59784f7081e 0xa1414785990bce))))) (q (q (q (q (w 0x8a42d682ec8d1f 0x120c147801d0d1e 0x15c08a847f0036 0x8a41c9401d88e2) (w 0xa145ca8b770fc6 0x231c37780c5057a 0x1d8c3bb870b0f76 0x120c08a8471003a)) (q (w 0x11fc00d8057043e 0x45628c864c803b 0x78e0a4828f03c5 0x14643db86f50e26) (w 0x120c23f801b003a 0x129200ec057043e 0x7402b82cd023e 0x120c2508047023f))) (q (q (w 0xe4e1478056808f 0x1eb435680670179 0x1c243d787970f4a 0x12841c980470dda) (w 0x11fc28f80bb11a6 0x7402b821f0906 0xb2c5cf4047823e 0x1eac0f186f48177)) (q (w 0x11fc02385190e26 0x11e02b821f0906 0x27bc05ec5190f6d 0x1e8c000828516ee) (w 0x11fc00e811f008e 0x30e2000c057043e 0xa2c000401d8906 0x602b827b00ae)))) (q (q (q (w 0x11fc24189b90e11 0x15e28d8710808f 0x1ac208fc1530a49 0x78e2e785f9114a) (w 0xe4e03381450cbe 0x11c60aa814f0d95 0x14960aa81670d7d 0x2c343848b150c91)) (q (w 0x166437d8707003a 0x1ba200ec47f0a36 0x11c405b84110dfe 0x438286cb0f0e) (w 0x2d822d6c47f090a 0x54c0a78699044e 0x53c0a486bc8d1f 0x1afc0ad86dc8d47))) (q (q (w 0x266a358c6a30d57 0x246c32647398a0a 0x2d8c007800d0012 0xb54169827907ce) (w 0x1d0e24288770a32 0x1eac37a80b70dfd 0x146424280010dae 0x166459f834c8ec3)) (q (w 0x458a86fe8ecb 0x2d8237fc47f090a 0x1caa3e5c599167e 0x1bfc3e580b7167e) (w 0x1d8413982790eca 0x11fc2cc8b150e86 0x1214000801d10ee 0x121400086b104fa)))))) (q (q (q (q (q (w 0x1bfe03387e4803b 0x16b20c5c7c30315 0x10743c0401d803a 0x1d0e1138b8a8b5b) (w 0x2a23b2cb6316cd 0x59434d40a98d66 0xd32359cb790d7a 0x1d0a3e5cb6102b6)) (q (w 0x120c00e47db85aa 0x200623f872a803b 0x1a9a40cc47f0ee9 0x1f5a414c12d00ce) (w 0x2c52425c6db083a 0x2e8c01f486f88fe 0x1ebc39487970dda 0x11fc02388190d9e))) (q (q (w 0x175424288d30002 0x1214469848b0c9e 0x16b62d686c89033 0x21be242800110dd) (w 0x83c35e89910db5 0x21de5bd8817131e 0x21dc3648a110dcd 0x193c2ea85b3008e)) (q (w 0x234c437848b1032 0x206613e84850002 0x1aaa437c45d0f5d 0x504176868f8d1e) (w 0x121400082731032 0x2e8c4c786988d57 0x2dfc41448198226 0x1afa40cc3eb1032)))) (q (q (q (w 0x9e435548298822 0x1b6c20887ae8d57 0x89c119818a90ef 0x458a8bf28317) (w 0x226613e847f090a 0x22763568ba10e11 0x2cbc4008b4512b9 0x40453d480196c2)) (q (w 0x1ab2480c12b11cb 0x121458a86bb0d3e 0x14ec10080868d3f 0x1d842d483a7067e) (w 0x1a7c1138a7b021e 0x2004480806500ce 0x9f423f8047162a 0x191c2ea87ef04e6))) (q (q (w 0x121400088990c9e 0x1a3a34fc2790d56 0x504176827304f2 0x1a3e24280010d3e) (w 0x2c5442081270ec1 0x1214000847f008e 0x2cbc4698a8c808f 0x11c165874116c2)) (q (w 0x1214000827304fa 0x4358868f0562 0x1afa023c279090a 0x1a62093c15302ca) (w 0x49e093869d029e 0x1bd20a9c4110da9 0x1bc2347c6d702b6 0x1a7e3e58b6102b6))))) (q (q (q (q (w 0x1622023c483008d 0x16263d787ad166a 0x2fc2355c47f0f0d 0x1c1423886ab0822) (w 0x121400086cb0f2a 0x76241801d008e 0x11e22e898b0fc5 0x1e7439b8aef0c91)) (q (w 0x1d86577862e8d57 0xc241c283a71031 0x18ac09683f300ca 0x2fcc32786430baa) (w 0x2dc0a780ed090a 0x1f2e16e801d0822 0x146c208814f0d55 0x13da355c7cb0a32))) (q (q (w 0x21ec3f144f78a0a 0x245c2cf47cb8cfe 0xb7400e8aaa9003 0x7455586aa9033) (w 0x1e6c4ff46ab85ba 0x297244cc7d10e66 0x1aac480c2dd003a 0x245e28d88988d57)) (q (w 0x2462d680911095 0x1bb2493c1130f05 0x117408f848b007e 0x1ca43cb8775162a) (w 0x53c07684850f5e 0xccc19e8402807f 0x44c35343338076 0x1ca6096812900ce)))) (q (q (q (w 0x24d606f80e70329 0x1ebc3ba8b15008d 0x215c57c4047890a 0x269a425c5ad1096) (w 0x1941c4812d0122 0x292c279894310c2 0x144c22e8740930f 0x22dc187863509ca)) (q (w 0x122c053838908ae 0x170432180f1091e 0x29e05785d10fb2 0x2cb41c485091299) (w 0x1074048861f0f8e 0x2460a780ed080e 0x2bc0a780a70e51 0x13942778910814f))) (q (q (w 0x8cc2d48b251196 0x166c4c38091014e 0x1584057814f01da 0x166c4c387cc8123) (w 0x39c139826f0122 0x3b416e801d008e 0x9f405786ab029e 0x14244d888ca808f)) (q (w 0x112418286810452 0x29420283ff065e 0xfc242824904e2 0x9f413982dd003a) (w 0x24635580ed008e 0x26d420183d911b1 0x12d44d8831914ca 0x6d400388a8814b)))))))) (q (q (q (q (q (q (q (w 0x14c27d40a5814a 0x14e417484bd0106 0x17c0ee85090406 0x29e1198b25001a) (w 0x6a418383c50809 0x142429d8539075a 0xccc053818f001e 0x2c9413981b117d6)) (q (w 0x142400440a78466 0x2c9405381b51196 0xfc04880a50466 0x11c13e82dd003a) (w 0xfe13980ed0d56 0xf6427987f910c1 0xc6453284030c42 0x12d42cd88051362))) (q (q (w 0x9f416e801d090a 0xfc07686ab008e 0x179201fc03f0f9a 0x9e401f40478692) (w 0xf7452b403f9202 0x100a048c3191412 0x14643e940a58632 0x1a040048968814f)) (q (w 0x340048b4a8353 0xfe40c803e83bb 0x143449782d50641 0x158a101c57b05aa) (w 0x186a174c925166e 0x1c5447f841d15fa 0x3b4358803f04fa 0x7ec11b403f9032)))) (q (q (q (w 0xc1632c889c846f 0x1e0435c83930ded 0xe242d543218fae 0x278411485090a76) (w 0x1a8c35e8469057a 0x1afc36486db0db2 0x9ec13e827916c2 0x240440c803f04e6)) (q (w 0xcce378834c807f 0x1dd437688570f5d 0x214432785b3122e 0x122c32288850c86) (w 0x121458a848511a6 0x10443d5434d8d66 0x10443ba43938dae 0x104437643ad8d92))) (q (q (w 0x248c0f043c58d7a 0x2d344e986b68893 0x14643ea877f0dea 0x1b44a544bd814e) (w 0x15860708a488a27 0xbb22d5c0771015 0x226a1ddc2290776 0x2baa2e0c04f0c2e)) (q (w 0xea0dac007036a 0xce604180890672 0x1e043eb88570ded 0x132c50e8b448bcb) (w 0x1fbc2f2856f0ada 0x191c2d98851110a 0x122c32786430c8a 0x9cc2428b1511a6))))) (q (q (q (q (w 0x9f40a082eb04f2 0x24642f2461f84f6 0x190c4288645110a 0x234c246864f0b66) (w 0x2144442884b090a 0x193c32186450b66 0x14e41c484cb091a 0x2c9400785090a76)) (q (w 0x63a310c48511a6 0x39431082490b56 0x9ec1398b250c3e 0xbac0a0827904fa) (w 0x12f2124c03f1516 0x2922d5c485162a 0x16ac07284bd080e 0xfc16e801d0492))) (q (q (w 0xd32124c27b04fa 0x9241a6c27b04fa 0x232c28481a88b57 0x9cc2d580e5164a) (w 0x92401f82eb04f2 0x6a612487cd04fa 0x15b426583bb1689 0x22143f785e50ade)) (q (w 0x191432385b310a2 0x234c245864f0c86 0x9e41398485162a 0x9ec13e86b30352) (w 0x4e42e0813c8493 0x2a2c12485ab81ca 0xb7400e803f0352 0x2a2c2d58b15097a)))) (q (q (q (w 0xfc16e801d090a 0x9260d4827d04f6 0x3940da8a6f0279 0x740d48249069a) (w 0x6a613c803f05ba 0x21040fe80750671 0x742b0827904f6 0xfc0b88a5f05ba)) (q (w 0x277a0dac1a90466 0xfc0d4817101b6 0x62a124c2dd003a 0x4ec02583390a32) (w 0x1584124811500da 0x9e40d481b502e2 0xb7400e803f04e6 0x73c19f403f84f6))) (q (q (w 0x6a6100836e8317 0x28120dac26114f1 0x11ec54241cf88fa 0x80e0d182028493) (w 0x13da19fc3031539 0x68c59f434d8af6 0x12a62548a4086df 0x24225ec1511731)) (q (w 0x52401e409188fe 0x13de240883c807b 0x2c6a2b0c1751059 0x2c9454c42ff85fe) (w 0x111e0a484468b83 0xb7400e8a5d007d 0x187e5b182a6807f 0x14fe1b583650a7d)))))) (q (q (q (q (q (w 0x1886177874f0f2d 0x1d9231ac45f0d35 0x42452346598d02 0x1aae40c803e8d47) (w 0x30d23b2c5170f69 0x1dda3e3c6ab02ea 0x1e8c3778a5d15ca 0x5d43fcc7bb0a9a)) (q (w 0x1aac0ba87b90d56 0x1aac3fc48199556 0x1c4a3fcc6ab0f72 0x146436b86b70dfe) (w 0x10544f0482d900a 0x20f6053882d100a 0x23fc52e8ae50e05 0x1b6a425c7170dba))) (q (q (w 0x2c042a680670fca 0x1bcc5a186d49137 0x26d2454c8cd0fa2 0x132c18484c70746) (w 0x1fbc43c856907e6 0x1b6a465c7290ba2 0x2dfc35e83bf1456 0x297445488cb016e)) (q (w 0x1bfc36a48a98a36 0x212c44d88a89197 0x13cc264483d907a 0x25c2425c9b50993) (w 0x1b6c2a68a5d15ca 0x20f641e84150d7a 0x173c23388850b11 0x29743ba8305057a)))) (q (q (q (w 0x20f43d787090dda 0x221452e85e4860b 0x4b42e785f9114a 0x1b643d68067016e) (w 0x5ec18287150d72 0x20640a087f902fa 0x1eda182c27d1556 0x1aac61a45898a2e)) (q (w 0x126c50084448bcb 0x20f60708ad09033 0x1af244dc9710ee9 0x153420a897115ca) (w 0x1dfc42b86f49153 0x14642d98851110a 0x15b4342867b0cfa 0x223c053854d1152))) (q (q (w 0x201652e827b100a 0x1be23a1c2cb0e85 0xe8c40c488f8212 0xc14402827b12ee) (w 0x52c34d43058ff2 0x20164d686be8ff3 0x22a638981430de9 0x1fe2466c3c10935)) (q (w 0xc123fcc8050286 0x1bca182caab04fa 0x145c3e749018212 0x9140c949198fa6) (w 0x1d963b287b68327 0x1dd63ba840f0eed 0x87a491cadd0ddd 0x195c3854305860a))))) (q (q (q (q (w 0x1eba250c4a10d5e 0x1b5a32bc7bb081e 0x50c37748a99152 0x1dfc28b877c924b) (w 0x1f5428b87d0925f 0xc5622e83149297 0x1adc03381e30255 0x5d40be8ab50e26)) (q (w 0x50410f86ab0f6e 0x16ec3ea877f0dea 0x2a2c2d541e394ba 0x2c144a7896c8b57) (w 0x9bc4ab496d8756 0xc6453284c70caa 0x25dc273426f896a 0x1aac28c87b704de))) (q (q (w 0x1f341828279043e 0x1aac38541e383c6 0x1d6435587ba84df 0x1f1e3e3821e8eb3) (w 0x119c5d185cd11c5 0x1bcc388877d057a 0x5f40a0851b0d6a 0x87c35587c7186a)) (q (w 0x173610f85db14ba 0x1264272833f08ed 0x20ec1d18977083e 0xc142f281e304f2) (w 0x1efa2e6c21f0b9a 0x9cc59745e58a36 0x1d5a3dfc27913de 0x17343e3c7cf0a36)))) (q (q (q (w 0x1941d188ac8b9b 0xd0c18c8962915b 0x153445d8a2a92af 0x5d43bb87590dde) (w 0x1aac2e6830501ca 0x2f6a4b8ca5d043e 0xee434a89b10baa 0xaf44698a2b11c6)) (q (w 0x1d6438586ef0a9a 0x1d6610f86ab0eee 0xc641d1884b12c5 0x261e2338b2a9097) (w 0x25c43ac817d1095 0x78c2e6859b060a 0x114a4b8ca5d0282 0x197c2e788a512ae))) (q (q (w 0x22b437b8b4f020a 0x1aac3dc81750e2a 0x5044b887d70eae 0x22b60f185cd060a) (w 0x1b422d5ca5d0b55 0x1bbc3ac814304f6 0x80442047598e16 0x2fac1da89af0a76)) (q (w 0x212c100ca5f0466 0x166c52e875904f6 0x173445685ab04f2 0x1d6635581e3060a) (w 0x1efc13d82010641 0x1c540f186ab0f72 0x22b42d5821f0eb2 0x78e18285cd04f2))))))) (q (q (q (q (q (q (w 0x1b9c35380670cbd 0xc1655581e28403 0x201436e81570d39 0x103c3db43218ff2) (w 0x2d522d5c7d30f56 0x17362e880b710f2 0x1c0a3acc7750f01 0xb545cf42018402)) (q (w 0x11c429287048f7f 0x1fe60b286a88a4b 0x225a402c5170da9 0x117441c484182d6) (w 0x212e22f862e9073 0x1c12456c075027d 0x255e56f82f785ee 0xaac15482450321))) (q (q (w 0x264608c86dc92e3 0x1942065c0d10195 0x1bc44549a7822e 0x1fe63fc86ca935b) (w 0x26be0a08b2912e6 0x1b0c30180cb0271 0x3440ad86ca9367 0x13c0a0813d0dd2)) (q (w 0x103c1ff835e936b 0x34435e49b9880e 0x26c06586c29383 0x18343f783728197) (w 0x26ea1b9c64f0c8e 0xdcc247852b0a4e 0x14ae22f86f286e7 0xbdc0b081550db9)))) (q (q (q (w 0x1e3c0aa871085ef 0x26ce0b389b29377 0x1bca4e2c57b09fd 0x180a4e9c78f02c2) (w 0x27524f0c72702aa 0x11541f7848f0686 0x1f6445288790c86 0x275640b85cf0ba2)) (q (w 0x192202cc0590c51 0x236a295c40f0a56 0x15ec400462988ba 0xd7c207851b1132) (w 0x1c42400c21f0946 0x1f440728899842e 0x1df410f8aab12ce 0x87c400851b0f1e))) (q (q (w 0x200652e800b060a 0xdba46dc40f122d 0x15ec1a6891b03e6 0x153415b8838922f) (w 0x146c3c7877d0fa2 0x1b844dc49ff843e 0x27fc28d864101be 0x128c48b88db06be)) (q (w 0xc1452e821f1002 0x18a43c146e18f9a 0x153415b88ea8c53 0x146c10f480188ba) (w 0x246c0f9834c91b7 0x281615b89cc93ff 0x1ba250bc8d906fd 0x273250cc79508d2))))) (q (q (q (q (w 0x1e543748a19057a 0x15c62b8864e939b 0x28660b481670d31 0x5044d780d112e6) (w 0x26bc4d98726935f 0x50409287fd0272 0x26ce28d89ba935f 0x1b84182821f135e)) (q (w 0x4640b089a6935f 0x59c4e0495792ae 0x13c4da813d02c2 0x32c4ef49a78282) (w 0x1c9c0b481670022 0x32e4d381250282 0x5840b480750d35 0x32c04d813d06ae))) (q (q (w 0x87c18286e10282 0x26cc10f409b935e 0x26e37083050136 0x1942065c3a71359) (w 0x1aa2370c72702c2 0x7d60fa86e902be 0x15524d3c60b05c5 0xc6e18d80070796)) (q (w 0x296a4d6c00714a9 0x14c1c245158a2a 0x224c57f84be935f 0x224e34b8908897f) (w 0x26ce25784b10a6d 0x292a445c0771115 0xc642ef8853032a 0x214e47485868bbf)))) (q (q (q (w 0x253a474c347129d 0x23a4430894d0a0e 0x29a24dac933084a 0xd242ef41b5836a) (w 0x1a624e0c5d710c2 0x38c5244a1d82ba 0x29060a0849a9457 0x290e0ac81630d35)) (q (w 0x1b5a50eca1d0d79 0xcc2523c6b702c6 0x654547818f0332 0x7e40314199951e) (w 0x125a524c0850116 0x4643264a5582de 0x1dc3264a69822e 0xf9450489e494df))) (q (q (w 0x27962138b9d07b6 0x25f208cc1191191 0x290c50e4a7385ea 0x9c0118402943b) (w 0x5440a3869a804f 0x29de08984508807 0x1c2a53cc7e30c6e 0x49e09386d11706)) (q (w 0x1ba436581430e09 0x2a160a686bc94f7 0x1f765c680b50fb9 0x286436881630d5d) (w 0x1a861b286a082c7 0x28661b2836b1299 0x1122546c23312d5 0x2e742714a9983e6)))))) (q (q (q (q (q (w 0xd941b685ae89c7 0x2a160a38a848b5f 0x126a54ec3b10935 0x1c2a55ac3b102f2) (w 0xbdc3c486ef028e 0x21d643a81289593 0x1e2230ec2fb0c39 0x2a720b1c1630ff2)) (q (w 0x204c3c847f982fa 0x1b0c08c86989027 0x290a54ec15902ba 0x1af432889911192) (w 0x1b72464c125153a 0x28724c8c6bf02b2 0x2324071813d00e2 0x2642038ca3b08f2))) (q (q (w 0x2b0a464ca7b150a 0x2e4c1004991820a 0x8063c186e70e06 0x126a521c4290935) (w 0x1a7253dc3b102e6 0x1eda542c6dd02ba 0x1c5254ec6f502c2 0x14da561c7b902aa)) (q (w 0x100c5424acb89be 0x261c2ff86788807 0x2e040da87008bff 0x21ee43d83f4836b) (w 0x261e37982bd0ef9 0x2df2542c85513cd 0x1ab256fc1290fc6 0x2fe460e4ae3974e)))) (q (q (q (w 0x26b601189ac95cb 0x9e23f80270bbd 0x1592574c57d15d1 0xa4a2b2c9f504ba) (w 0x27944344aeb84ba 0x1bc1c249e5873a 0x209606f882495eb 0x27ce23f80e713e5)) (q (w 0xf561ea809311ed 0x22a2ecc5110bb1 0x155c4fa408b8306 0x273e23489ce91ef) (w 0x2c1a55fcabf11bd 0x11fc0524af98a12 0x3c40498128814b 0x8bc2e040938162))) (q (q (w 0xd9e1b384fc8163 0x122a57fc16d0271 0x11742274b01883a 0x2c3604d87929617) (w 0x2d542a6887d12b9 0x2c6e5a482ae92bb 0x4ba00ec01d0f11 0xdd446a487b90f6)) (q (w 0x40c1ca48d58b32 0x8ec1ca4b218476 0x18de31b84549657 0x2cb6269834b13e9) (w 0xe0c043804d0351 0xc1c505871a809b 0x2ae2043ca9f11b2 0x6a645085330ae6))))) (q (q (q (q (w 0x1b422b9c23b0efd 0x175456f46ff8dfe 0x1b2c05c875c953f 0x7b40f382a09573) (w 0x7b6237825e83cf 0x2efa12fc3bf07e9 0x2efa597c17314f6 0x24ac43248499092)) (q (w 0x205a2c6c4950b1a 0x165a59bc1130c6e 0x18943984b3f9396 0x3c00680090a1e) (w 0x23642968a0b168e 0x23dc55784b30ab2 0x26cc5b5462593ea 0x2f9a26fc82f09be))) (q (q (w 0x141429d84df03e2 0x1cc628d877c89bf 0x20bc26f82590351 0x23545bb41a98c4a) (w 0xb8c3058843091a 0x137e15883a30712 0x1aa42238067043d 0x137c38286e90f12)) (q (w 0xe9c1d186270712 0x2f944fe858f08ae 0x23642ab89831396 0x137e1cf8599173a) (w 0x15f41098b2515c9 0x189c56c82d705ca 0xb5e15883a70746 0xb5c0f9c1f31235)))) (q (q (q (w 0xe24246864f0c1a 0x128c1d183a70c4e 0xb5c0f98b7685af 0x18940d483a30946) (w 0x1ddc34386ee83e7 0x14445e942d78f12 0x246a1cfc39f034a 0xad408182a103a2)) (q (w 0x187a081cb470ef6 0x40c2be8bf50d02 0xccc246864f0b66 0xe7c26e8ad916ee) (w 0xe9c1d186270712 0x40e55781a903e6 0x156456f89cb161d 0xe24246864f0baa))) (q (q (w 0x2bc41181b483a3 0xad4588877683e7 0x1d8c36888c70fba 0x7cc0e887890dde) (w 0x2cfc1ed828904ee 0x156426e88d904b2 0x189c08181a3034e 0x6a426f83a70746)) (q (w 0x74625981ea8207 0x1d8c36888c70fb9 0x74419641eb8f12 0x40e0d4810308ae) (w 0x2cc20d4c50513f9 0x2f5c08141d1800e 0x2d40a6887083e7 0xe7e23e8b2e8543))))))))) (q (q (q (q (q (q (q (q (w 0x62226ec4151479 0x1241a783450bc6 0xa7c53b845503ca 0x19cc2d9863b0546) (w 0x12608985490cea 0x1fb40c4c14d131d 0x166430685d505c6 0x115c22841e5829a)) (q (w 0x155e2cc8ae089bf 0x30a249c49314b9 0x178e0c28bd91762 0x3cc3848ae30cbd) (w 0x2d1a30fc57f0bc6 0x1e8c16583a313b6 0x1ab40ae815f0f0e 0x187e3a5861f0bc6))) (q (q (w 0x1e8c384847d03c5 0x9f4367815b0286 0x6c05986ed04f6 0x126a059c14106be) (w 0xed423e81cf0162 0x56c0a187a30e12 0x1cac376828b0d9e 0x50411980bb12d6)) (q (w 0x46441f40b18166 0x1c2423e89811566 0x2cc0b081470f46 0x56436780b10f0e) (w 0x2c605887870dda 0x20aa059c27d0609 0x57c37640b18162 0x46605886ad0f46)))) (q (q (q (w 0x1bb40a280cf0e11 0x73e05886ad0282 0x73c36781570dd9 0x1c220e7c0b10d5a) (w 0x192c41f41e39776 0x55c38486cf112e 0x2cc00d86ed028a 0x73c05886ad0282)) (q (w 0x73c23e81e2839f 0x2edc08c80b10d5a 0x186a058c0b10d5a 0x135c29e4119966a) (w 0x1ebc22e8118839f 0xb24165872a8233 0x9ee575857883c7 0x2ad2312c16f10c5))) (q (q (w 0x2f2c43287dd8872 0x208e16286ec8fdb 0x2d42415c45f08a5 0x21c62be82cf134a) (w 0x2ef2463c57d16a5 0x266246ac86509aa 0x1fce05887870fe6 0x1864080846508a5)) (q (w 0x150c11c83d1055e 0xca40eb865b0a8a 0x1e5c3d2856d0ad6 0x1e8a0ebc3430afe) (w 0xcb422b848d0926 0x210c3d681d70a96 0x2abc42886970fde 0xb9430286090c16))))) (q (q (q (q (w 0x84c3c386ed0712 0x2f0c4cd82b1105e 0x1cac55481b709ae 0x127c058887115d2) (w 0x15fc27e84a3096a 0x1c643d585050036 0x14d411a8bce836f 0x132c3fa41d793fa)) (q (w 0xabe29d85370426 0x1cac2ac87ad03ae 0x152c3c387a70162 0x2d442bf859507ca) (w 0x6c38c87ab0a0a 0x14145578ad683af 0x2fa43d143d1833e 0x1bb430588430746))) (q (q (w 0xe241e882b105ca 0x128c05884d7105e 0x75a1e8c2130f0e 0x75e00d872b059e) (w 0x1eac0eb83d11785 0x6dc0ed84a30e32 0xb3446341b78036 0x6c28281b713ba)) (q (w 0x186a0dbc7190f56 0x2c43d18001162a 0x15d400d41d78f5a 0x1e8c22e81d687a3) (w 0x1eb459a859b07a2 0x128c38c87ab1416 0x6c0db87af0afe 0xf462768b5683af)))) (q (q (q (w 0x1e8a232c01b0afe 0xa14367449388ba 0xe8c3d184930922 0xe243d780b1166a) (w 0x124414387ac8923 0x1c643d5846503ae 0x266c39541d7836e 0x75c55481db09da)) (q (w 0x15fc25187190f56 0x175430f41d78036 0x1eb459a85870d2a 0x266c14686ed0a02) (w 0x75c15881e30592 0x128c38c87ab0036 0x214a0ebc1b70f5e 0xb263d780b1166a))) (q (q (w 0x239a16dc50905b5 0x1eb4583813317b2 0x23ac1d188d288cb 0xb6c2328b35055e) (w 0x1ebc25180b10562 0x273c37642db8f0e 0x1eac05883a30f46 0x75c3c387af0e32)) (q (w 0x2aa2232c1b7166a 0x2cd423282af09da 0xb6c3c3857f0162 0x1c643d581b703ae) (w 0x2aa400d44918036 0x13b44738b068a87 0xb6c2bf854303b6 0x12443d6801b03ae)))))) (q (q (q (q (q (w 0x1c643d584a3036e 0x1c643d584a30bc6 0x2c1c12c83d085b7 0x15fc25187190f56) (w 0x68c0cf82350036 0x1822248c1d705b6 0x119446f853d11f6 0x8d424887ad166a)) (q (w 0x1eac3a580b10d5a 0x75c3c381b70e32 0x124616d81a3033e 0xabc28088230591) (w 0x2c43d68b3508ca 0x6dc3d787190f56 0x282a0dbc1d70f0e 0x15fc1d381d787a2))) (q (q (w 0x6dc12c84910036 0xb6c38c87ab0946 0x153455d87ac836f 0x6dc28085310b0a) (w 0x1ebc3a5851b0f52 0x2c42468645110a 0x1eac1d187a30712 0xdd452e42c98e32)) (q (w 0x21bc16442db8036 0x1e8c16d89650a0a 0x1c643d5801b0746 0x8bc54442c9836e) (w 0x1c643d5853d036e 0x101c499849285b7 0x1fbc2c2856d08ae 0xb9c3038609110a)))) (q (q (q (w 0x1eac05887ad166a 0xf463c387af0e32 0xb6c1e889f116d1 0x84c28d87a9105e) (w 0x1eac29b853d0a02 0xb240db874b0e32 0x2cd43318b5085b7 0xf4605882af0a96)) (q (w 0x1ebc59a87f30dd9 0x6c3c383d10a0a 0x1eb426b84cb0592 0x1c643d582db09a6) (w 0x5f40ba889c88cb 0x23c422e81010f46 0x16142bf85090e56 0x1a1433e85d5110a))) (q (q (w 0x2c43d78b350ad6 0x134c3d684cb0e96 0xb2429d850105da 0x1eac16d84d703c6) (w 0x14ec282801b0e32 0x124616487190f56 0x2052249c55d16dd 0x90e547883f0486)) (q (w 0x14f6058865f0dd9 0x2cd429e89f70ba1 0xd24121870915c6 0x132c3a5857f12ca) (w 0x124c26987ad03c6 0x8cc26b82290e56 0xb6c23284910a66 0x1c643d581b70592))))) (q (q (q (q (w 0x14cc54341e38036 0x6dc3d3801b0922 0x1c643d582db09aa 0x24141e841b783c6) (w 0x1eb40f181b70f0e 0x1eac00d84d709a6 0x6e16d82c90e32 0x6de03a84830709)) (q (w 0x6e3a5801b16e1 0x78e2be850517c9 0x18f42fa80c51219 0x181433d89a28487) (w 0xbb40e2806a8593 0x10442ee848e85b7 0x1dac28b876887a3 0x1246084882a88cb))) (q (q (w 0x125a249c5c10931 0x94447c45338006 0x3c40dd801303d2 0x4b407a82e70126) (w 0xe341c888888127 0xe1419788088377 0x3e401b42518706 0xe140e08081003e)) (q (w 0xc4424d8341098e 0x7e23d843709b2 0x193201bc09305c5 0x2a4a040c0df01ce) (w 0x42c1d2847b0872 0x1f4c0a3884e8127 0x1c4c3ea87910dea 0xd0625d84fa81f3)))) (q (q (q (w 0xe46115833f03c2 0xe4407cc51901f1 0xe4621d821f0426 0x2a1c25d833f01f1) (w 0x218c38d88c50722 0x28043ee80930426 0xdac21d8429074a 0x11ec5e5810b0782)) (q (w 0xe0c03a821f00de 0x3e604983a508f6 0x14643898c1b07c5 0xe0c03a837f0612) (w 0x10ec182801b043e 0x42c22b84070852 0x24c07c82490466 0x1dfa049c3a508f6))) (q (q (w 0x11c43c440f98226 0xdae5c98990860b 0x25aa1c8c8731219 0x24b40f944378b6e) (w 0x1b2405c83d088e3 0xcd41db44bb8eee 0x21e2838086866b 0x20ba27dc35d14d5)) (q (w 0x121a29ec8a10392 0x232219c4330872 0x88c2e0417782ee 0x1ed40a786d48873) (w 0x53418244878e22 0x1494368870b060b 0x1ebc41b81288a4b 0x213422545438e12))))))) (q (q (q (q (q (q (w 0x104434c455985ca 0x16de4ad885e8abb 0xd9a2e0c67f0f0d 0x15fc562436786ba) (w 0xe4e1c987b68bbb 0x178e3c88b3d05c9 0x16da30ccafd0e15 0xd244a145b788f6)) (q (w 0x423f80ea8c3f 0x28443d5464588f6 0x146438986f50dae 0x87417386050fb2) (w 0x197e0fd8c068cb7 0x196a02fc05f0671 0x196e23d8ac908fe 0x197c32d806f00bd))) (q (q (w 0x1a0410f8183003a 0x4220827d0502 0x11ec23f80050482 0x76425185dc80bf) (w 0x131c1bc852c8307 0x1a04135818309a6 0x422082810482 0x120c23d847f00be)) (q (w 0x60e141844080bf 0x25720eccaf70e99 0x1eec36887a3016e 0x401f87b90e16) (w 0x2a9201fc27d043e 0x11fc01f426b84fa 0x257c4818908807f 0x1eec36887a3077e)))) (q (q (q (w 0x28d430d465f8f72 0x197c3558af70eae 0xfc2408b1511a6 0x9ac000823904fa) (w 0x2ddc3558b22807f 0xfc120827904d7 0x9e4139826a807f 0xb2c2cc81d484d7)) (q (w 0x29e201fc03f04d6 0x2e6a0eac3bf08ba 0x9ba135c7e3016e 0x1b4410f8483124a) (w 0x2dc59942738002 0x21e423f8b150f46 0x120c137826b0ba2 0xfc3bb821f04fa))) (q (q (w 0x1aac13980010da2 0x2a34093403f843e 0xd741c2426b8282 0x14643bf426f870e) (w 0x9e60b889de84e7 0x217c24c8a7510c9 0x112a13ec3a31366 0xfa1aeca770a82)) (q (w 0x2ba201fc0b308f6 0x1e409f40b38346 0x198e57a88b68cbf 0x1ba438281450d51) (w 0xc0419f467d8806 0x1aae2be8938867f 0x7a0f9c9dd03e5 0x3b4182401f873a))))) (q (q (q (q (w 0xe760ed85dc860b 0x2bb22eec47d14f5 0x120c32f47198afe 0x24e0bc80928cbf) (w 0x9f221ccb250871 0x26cc4a6427d88f6 0x1d5e44689fc8e97 0x26d22efc47f0bbd)) (q (w 0x50403847a58746 0xbee17d8a1880e3 0x11c23d3c479163d 0x10ec219447193ba) (w 0x198e00286628867 0x16323d7c47912d9 0x120c1c144b38966 0x222a2c6c3a500ea))) (q (q (w 0x159c04d47f38906 0x159e24186448137 0x6a217dc30305f5 0x1f8409541a98af6) (w 0x22181c0670432 0xfc2322c28b050a 0x6e416347e1947e 0x1aaa0dcc24d03d2)) (q (w 0x42437741e98a96 0x7f40ff88ce849b 0xb345fa8658858f 0x168e2d187148cb3) (w 0x123c246845d10ed 0x249436847f587d6 0x2c0438a48158d62 0x2b042c748238e16)))) (q (q (q (w 0x20de56187929057 0x22f437382c50f05 0x213616487d4907f 0x271a427c2b71461) (w 0x2a4c085485f8822 0x120c4bb83a50b1a 0x1661d1805890df 0xd2c00f86650929)) (q (w 0x11ec1d1833f165a 0x88c460401f89a6 0xfc00d433f87c2 0x574357434b86be) (w 0x7d60fa86ef0f12 0x2d621afc5071595 0x26bc48843e181ca 0x1c4a187c30f11b2))) (q (q (w 0x1ac438546658a2e 0x1b74464899890e3 0x1fac30348738e0a 0xa0c43987eb8c0a) (w 0x1b7423d8a5d0e06 0x1c3c4328717007e 0x100c5d9871290e7 0xb8c26582130a52)) (q (w 0x18343f7856b05c2 0x23fc47186950d22 0x1b7401f8705058a 0x115c43987150e2e) (w 0xf1a170c70f10ca 0xf6c4ac886910c2 0x14a62138a08878f 0x279c42ac855113d)))))) (q (q (q (q (q (w 0x42a439c2bd16f6 0x50420188c90876 0xefc43987028807 0x1b7429487090aea) (w 0x14a611d85fe8877 0x1c542948a5d0e05 0x115c23d83c70876 0x1c5c17087010dba)) (q (w 0x1cd2170c70f10ca 0xb8458443c7877e 0x10ee213883a85c3 0x227c2fb86050d0d) (w 0x21ce23e8a548aeb 0x1b9a445c25b01fd 0x2192446c10516f6 0x1bc4432489d8f1a))) (q (q (w 0x23065128128916f 0xb22467c63b134d 0x8bc0e748f7882a 0x227c48e8a58839f) (w 0xf3247cc66f0bf2 0x18c433f48fb813e 0x1c4c0a386f49207 0x164c556849a920b)) (q (w 0x19fc45389e68b27 0x19dc1f84911877e 0x21a33bc62b10d6 0x58436540878602) (w 0x1bba48ec6bd0da2 0xe54385492582b2 0x149c3c849398ec6 0x15342658795105e)))) (q (q (q (w 0x107434288fd0ade 0xc9c1ea45278712 0x99c00c8069129b 0x209c09480f501e2) (w 0x149c2ea85c50bea 0x1e2c247848b06a6 0xc1420e87250f0a 0x99a034c0b5090a)) (q (w 0x17542fa88270422 0x2d410f80690c9e 0x1a63ae87930d96 0xc16450853d0469) (w 0x1e4435b81510e25 0xefc1218a7682a3 0x25662a68a588a4f 0xa724adc1a9105d))) (q (q (w 0x87a4afc64f0b66 0x16ec3c84965803a 0x50441e852492db 0x44c22a4977807e) (w 0xfc23d801c88ab 0x266e070865e9323 0x1724d1c63d1631 0x13241c349a5807e)) (q (w 0x26940d8831d0b36 0x92264c21f1322 0xfc39384c90046 0x87c4c88a5c804b) (w 0x90414b4025804a 0xbc13880330396 0xf6407f402f807e 0x1ea40c486d48483))))) (q (q (q (q (w 0xcec41d44c98e22 0xfba19dc4e109ca 0x14ac3da44e1881e 0x13963cd87330f9e) (w 0xfc0a0883d0c4d 0x1adc03387128a57 0x146c27287a89323 0x9c40e68b4889cb)) (q (w 0x230438549a5895e 0x1e8a4d7c62f077e 0xfa422b89af0a86 0x97412d88d90202) (w 0xa5c55688f103c6 0x120c2cc803f039a 0xf341c584af0a56 0x458a8443000e))) (q (q (w 0x26940578a5d08f6 0xe2c0ed84f50702 0x96e0d8831d0616 0xd9c27e8531076d) (w 0x11ec2cc8375066e 0x14ec4aa8234852f 0x87c416803f09ae 0x1c2a11ac001162a)) (q (w 0xcde35787a30dfe 0xfa601f89551349 0xa5c1c084eb0469 0x120c1f4802304b6) (w 0xe2c23d80010a56 0xc2c0d8831d14ba 0x8d4269865a846b 0x1c012803f0716)))) (q (q (q (w 0x410f8483000a 0x1f3211aca5d08f6 0x9dc004825b873a 0x60c14bc2810946) (w 0x1ea446587108307 0x60c58a851b0d6a 0x14ac10f8001046a 0x60e52e848308f6)) (q (w 0x8d60c183a70f99 0x15a1f4c1731079 0x1d3c26e8309036e 0x18ac1644443877e) (w 0x25dc58a8b710886 0x1c0128b730306 0x8c458d42c9800a 0x1342bf839d09e2))) (q (q (w 0x26cc3a58021021e 0x25041f48313070a 0x860c1807308f6 0x1f3401082c916e9) (w 0x86251821f046a 0x146c3da89bb09c9 0x40c18ab3007e 0x2922026c021043e)) (q (w 0x1340bc894109f6 0xcc0398005074e 0x863e681830042 0xe2c1d381cd1559) (w 0x18ca026c1830042 0x188c5aa823903ca 0x1f4c36b87ab0e26 0x12ac573800883cb)))))))) (q (q (q (q (q (q (q (w 0x2c5428c81e5030a 0xe042cc847b09ea 0x2bc070804d11ba 0xc2c01784af093e) (w 0x6c418e838b01aa 0x1c012821f0042 0x860c18073000a 0xa5c010402f8506)) (q (w 0x38459c8556809b 0x188a039c00504e2 0x1eac3898393016e 0x120c11c85190dae) (w 0x2d7c52e847b00e6 0xe2c18584d3093e 0xbc010804d0362 0xc2c2f2402f843e))) (q (q (w 0xbc0d384ad034a 0x860108281043e 0x1c4c07c81890dad 0x136269838a805f) (w 0x146428d877f0efa 0x1edc54b86d680e7 0x24d418d40d58e26 0x3520c1c30b000a)) (q (w 0x356389839301f2 0x1c4c10b86671155 0x62610f85190efe 0x87c0c4851902a1) (w 0xe2c25a803f074a 0x7440028007004a 0x1340c180210362 0x146406a834a82a3)))) (q (q (q (w 0x5441418525043e 0x6c40e8803f0712 0x35602681830042 0xbc1df80b71311) (w 0x16ec1c987130dae 0x1400380250506 0x841a581b103a2 0x5fa017c04d0306)) (q (w 0x2ea41838a010506 0x354017847b118a 0x12bc0c1802103a2 0x6c418e838b09b2) (w 0x25043e6402f807e 0x22941a58b190686 0x1322026c02f0b9e 0x94089804d11b6))) (q (q (w 0x1c440178005000e 0x87c28d8283005e 0x13610f802f0e62 0x266a06ac42713e5) (w 0x1c002804d023a 0x13606a802101aa 0x241a06ac0670d75 0xb40e841518046)) (q (w 0x842418079070a 0x146c44c85da805b 0x1c012802f00e6 0x25dc10f8021000a) (w 0x14da0bfc04d0506 0x5fc08185110aee 0xfc13b82810012 0x1552004c02d1366))))) (q (q (q (q (w 0x244f980e7071e 0x15c42474009800e 0x1e343d98b2512ee 0x27cc2038a91085e) (w 0xe641c4804d007e 0x10445b9402d8012 0x1f420bfcc350696 0x146c35a84711502)) (q (w 0x18341d3839900e6 0x5fc61a848f0c9e 0xa0c10f89770882 0x840028007004a) (w 0xe24017804d005a 0x84c06040098012 0x1f32010c2e705c6 0x902004c02f0012))) (q (q (w 0x51c378402587be 0x1ebc170878d005b 0x5043ee849b092e 0x232421484790cfa) (w 0xb4387402f9592 0x11e4521402d8f1a 0xfc5208ac8809b 0xdb407e808c80e7)) (q (w 0xe940a080730782 0x23240168ac90126 0x23245e5803f0cfa 0xfc33e8ac9005a) (w 0x23623d87ec80e7 0x30615882ab107d 0x3f626181cd0661 0x243c30283ed1125)))) (q (q (q (w 0x60e4788bec82ff 0x125a0c4c5190dc5 0x202a0d8c4991782 0x34c57f41d180ea) (w 0x7745a3892883cb 0x299413783068463 0x54c3da42358632 0x9060b78b2882a7)) (q (w 0x21e409080ef07e9 0x114431e86390b96 0x4fa077c3bf07c6 0x48624080e3141e) (w 0x131209fc1350809 0x1e4090427189d6 0x59c20e8abe8243 0xaae249883a852f))) (q (q (w 0x2f2c08580930871 0xdba049c47b02f2 0xdca0bcc3050bb2 0x15fc55442c9883a) (w 0x11ec0bd81b0860b 0x11ec128849a8363 0x22845e781a884a3 0xc2e188871e8353)) (q (w 0x23120e4c1c90c25 0x5ec4664313872e 0xdb601f87468663 0xfc07380df0e4d) (w 0xe3e08486e88717 0x157a1cec51906d9 0xe8c49984b307ca 0xd1c430880487bf)))))) (q (q (q (q (q (w 0x1e921f1c6d3129e 0xf8c36b43e585f6 0x21a41a3886107ca 0x107c369894f084e) (w 0xc3e17e830e87c7 0x27021f2c8db0da9 0xf941f4c4790746 0x16ec36b441f87c6)) (q (w 0x111220fc41f085f 0x15ec2828a7512f2 0x116422d88888873 0xb7616e891c8883) (w 0x8ec4fc82050539 0x10be52f842e840b 0x1b1428c80cb0dad 0x277a221ca2b0d86))) (q (q (w 0x504358844301ba 0xc5c0c844438da2 0xfc0ed80b2862f 0xa1c14686588167) (w 0x11ec2f044458166 0x25bc0f187cc88b3 0x124e22282cd007e 0xedc278861d1429)) (q (w 0x4c41c2838704de 0xb342be82a9054e 0x1daa098c48302e2 0x1da2137c6d70172) (w 0x15f407944ab8a36 0x7340f186588967 0x236c35a44c98b52 0x135e3e680b30992)))) (q (q (q (w 0x124c26b807d0301 0x115c0f4407d88b2 0x1f6259807c83d3 0x6c4e1884b0dc9) (w 0x1a940b28445007e 0x11820b2c03f0d8e 0xfc05981650992 0x59422c876282cb)) (q (w 0x120c13c4165807e 0x25bc0f1843684f3 0x1d8a21bc2cd007e 0x55c21b81751812) (w 0x6d437282790d4a 0x1f425a8165015e 0x11144e1875f0e3a 0x59601f86c70036))) (q (q (w 0xaa408089e91809 0x17542fa82650472 0x131418483f30c66 0x7345ab88c709da) (w 0x87c166857d0382 0x210c41141c1807e 0x99c43a85f30d7e 0x7340d580fc839b)) (q (w 0x40435584ed08ae 0x23c412e8ae717ca 0x19640b881410afa 0x2c540da81c102fa) (w 0x111403e81650282 0x5c4059803f0036 0x70432c81e302fa 0x5f40b88b15036a))))) (q (q (q (q (w 0xfc22280b30036 0x3f60a0816500fa 0x1bdc1e381e90c5d 0x212c35e417d9096) (w 0x137c59d417d82fa 0x99411c82a90202 0x18b41df85f5114a 0x6c0be8b330c66)) (q (w 0x59401f82cd0afa 0x5f62228b150282 0x95c15481011435 0x196459d8b6508ae) (w 0x5f405c86d10e72 0xb342be801b162a 0x1f401f84450166 0x2d920bec14102ca))) (q (q (w 0x1114166843907be 0x5f603e817d08f6 0x28a44cb84150e29 0x70448185f28383) (w 0x26420e0c03f04ca 0x6c11c81c10a32 0x5f407e8141088a 0x5d40da821f02ca)) (q (w 0x2f1c46341c1807e 0x43c12f807b0612 0x5d40da80fd088a 0x21e423d82a703be) (w 0xaa408089e90ba2 0x6c2be82cd0382 0x200c0b28141007e 0x7060be8175043e)))) (q (q (q (w 0x73623a86350915 0x7a636880b91665 0x7a424581cd101d 0x29a212bc6311086) (w 0x87c28c8131063a 0x4c6166857d0552 0x1edc137880f0c5d 0x1af4083897c84bf)) (q (w 0x152406380bf0d82 0x19fc310829b136e 0xa9e58a801b077e 0x115c355854b0a8d) (w 0x734321862b054e 0x95c339807d096a 0x2c5412f816501fa 0x5040be81c1088a))) (q (q (w 0x1d320b2c03f0036 0x8e412f81650a32 0xfc00d8b5b0262 0x70458a814100fa) (w 0x602098c17d088a 0x3f40e08131024a 0x18742738a8881fb 0x13b435581e3038a)) (q (w 0x2f94573825d05da 0x15f4166803f12de 0x4c607e844500fa 0x6cc43283110989) (w 0x13b403e8bf5021e 0x15f45f28ae711e2 0x11ec2c9825d0d56 0x25bc0f182ed038a))))))) (q (q (q (q (w 0x111416680fd007e 0xc5c432410f8262 0x1ffc01481b282cb 0x43c08b8165098a) (w 0x13b4098847b0b26 0x23c45f280550d56 0x2b9c0e281e304ba 0x1f407e82ed12de)) (q (w 0x2fd42be803f088a 0x2cc2524029859a 0x101c41d40298052 0x2ce05a841e80fb) (w 0xaaa07ec7570a75 0x130a087c47b0746 0x4745d24131837e 0x8cc06141658ac2))) (q (q (w 0x2ce0598ac682fb 0x232433e802d0125 0x2052016c96d1592 0x101c1f84181824a) (w 0x6260c486f4837f 0x70608982b7053d 0x130a0e2c47b092d 0x7363408b47095e)) (q (w 0x7d20f1c8130efd 0x50409e825780ea 0x2a1433c42a78906 0x103c11f85228553) (w 0x2f1437b423f88be 0x17344c742cd8f72 0xc7604686a4862f 0x2194372815b0ec5)))) (q (w 0xc2ee43df8ece 0x55c0a186a50e02 0xf7c29787630dca 0x1f6c2f343df8d8e) (w 0x57c443876287e7 0x16040a083f30d4a 0x43787be 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034212505),(1,14564114486),(4,16711606407),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,14362787926),(14,8265145753304180457519),(15,1121528813870416097),(16,96722773211589328304087072),(18,7859263322892843270280),(19,1040450275607961738),(20,139102583791803),(22,105563719991329),(23,968379483605352481),(24,450641005487343308006477807648),(27,29233222134314316329596799642261265991261227237386),(28,109960827576454),(30,2535548817783202240660741470543901),(31,1581239),(35,122059079426187),(36,3615931166055465336863),(38,1013428127618302105),(43,126454440779806),(44,1085491220153983115),(46,15436611648),(47,9187482954240879911051),(52,74960485185570014874828831),(53,1026919682966642856),(56,68010010295535137878188065),(57,122058072899617),(62,132506251952217),(64,8855405529915917942896),(67,9187564041576778481869),(69,4543774792309250200227002212008072),(70,1139536065151049873),(72,134705678319831),(73,1085492869622603921),(75,1855551774074306620),(77,8486502173637977514081),(78,98416425255046),(82,127008090284182),(83,136355548954671),(84,810742502202146832),(86,121508115685522),(88,14362001441),(89,1013393482733314071),(93,869297544030847121),(94,131956428505135),(96,9298285006525280297021),(97,132506990280849),(101,132506050502795),(103,87971601784967),(106,9297807599668830658575),(119,227807263947900992657100587033),(121,2048159),(124,1080966172666748955),(126,76473782548159416067653808),(129,9335174030109896605854),(133,123709554950289),(134,132506721820817),(135,132506252083360),(138,1080944184179867695),(140,76170222387174072826642464),(141,837769589873172507),(143,37782510927656667318575121),(144,118209983537287),(147,1008893188151312417),(152,1044962122311057585),(153,1121528813870096557),(159,67103316034428398508171407),(168,122059750563975),(169,8486511163792654278743),(177,1008911879848984609),(178,8301904130162633588874),(187,62871263855890825760309384),(188,76473782579687362775220368),(190,132506990420113),(191,53337808931678597175642938965410332704),(192,123155503128607),(193,9298285018622123720858),(194,132506654679185),(196,1966108),(197,128103306305670),(198,23757373539),(199,91819019944070),(200,94018043199622),(201,842273747645841542),(202,124804368777350),(203,227056936476722),(204,74962256293708263219937418),(205,95117554827398),(212,1139543212178243760),(214,1396146124410445865),(215,1135033556780458077),(216,1026944424864129177),(217,100066833784966),(218,963870386419859479),(219,114362498146449),(220,2515266397298923009770605854867484),(221,117269494288329120636485649),(222,188022327369750),(223,1540350375411466262),(224,11585118263981107462175),(225,1040455772025569414),(226,123709823844512),(228,127006882013353),(230,8523206508404574322854),(231,1085494517749522601),(232,8523422700977024843921),(234,37782510923153066684571670),(235,5071218967898785775338651414651062),(236,123155503235105),(238,1026919682631073959),(240,102266125508746),(241,1080969476168351805),(242,8191322748760469225625),(243,1414190210337841178),(244,846818694612989590738297348151),(245,554655172754491308109415579679),(246,9335178537559492665549),(249,139104932995288),(250,123158188392481),(256,623978000680263429528211546144),(257,139104865493165),(258,94912114091322507063074863),(266,117269494144196338226946082),(267,4611978784841914384415),(269,1693419987324903511),(270,1080969473349263407),(271,46),(272,12987052816778589241376),(273,125359158403281),(274,2271877479334687806636249575604240),(280,75264524642111064458494120),(282,69823657405504043420336230),(283,1080994214576455824),(287,4464548962835020120093),(288,8302034732902559989913),(289,1562796903413243935),(291,8707890146113576337576),(292,123709823656081),(293,63140865388219903148654454255768895554),(294,123151745245211),(296,8412728729037708722318),(297,8154420235271450837128),(299,1008911880318738465),(301,126459005329581),(303,594278925418180402737557725216),(308,837722860897443871),(309,72846045642420674144436257),(310,1666385744035799095),(311,8855256894083166822423),(312,8744801653059095150758),(313,131953878057007),(316,106113543618705),(317,75264192533143952200892568),(318,139104395993248),(331,36573585072016539659739153),(333,12618009843415447429145),(336,2398324453952576544793),(339,1008911880318795809),(340,4612100394677042561053),(341,8892344075503913009312),(343,72846488431799449416114208),(351,623976789503585240891257118751),(355,596749970051835241733584781457),(356,4464621025926280642585),(358,12766263914867953647675),(363,11806925119056243327008),(365,8412584595705812050080),(366,1008889883777048600),(367,1666456662535790647),(368,1013431425616298014),(372,9150688564528863936662),(379,105563720261665),(380,14794739153262386675778),(381,1117025214175879373),(383,8892344075503443116185),(385,19647258389713345988214801),(386,846779546498138282),(389,1085494518689120457),(390,270248416926547994),(391,8892357586303265087627),(393,123709957972166),(394,563016481458888792),(395,4464503896599559356441),(397,14429634695),(398,76472970819332888840290320),(400,86871620321313),(406,139104597450972),(408,68917073752780512433807513),(409,98967590600732),(410,8855446081008154804368),(411,4543789637312966651269230023270432),(412,435805674616520401644369838214),(413,9150634525732052992160),(415,8892375604000712237256),(416,8707912668511236317354),(418,181424519471114),(421,14362820694),(422,1139543212044009644),(427,126456722620463),(430,7708172341677331189921802071990303),(431,1121528812326723753),(432,1121528813870309581),(435,137452980904106),(436,53199082463660704275710088),(437,4612055343835482660889),(438,12281446446),(439,9335178537559492362413),(441,4464621025927824416800),(453,968374535333167168),(455,105557411717147),(456,188570204037142),(457,8855446079355061403737),(458,3209981194294905790490),(462,12281847872),(463,9335079445721628532881),(464,125358554357905),(470,7896044216647773003834),(473,564568062649862405480688976026),(477,1085495066498539680),(480,1026944424662892697),(481,4612231002365173915680),(482,963853889651286044),(483,544999332425162777),(484,14564352151),(487,137455128559821),(488,3579060207449847046166),(490,16617236399593237087901235419493253126),(495,9335047896880441114657),(496,968374535332282392),(497,1013429227599626264),(498,15436283928),(499,1139535513248047272),(500,1085494518890561751),(505,9334921783446558875702),(513,9187491964187235065889),(527,123709487775768),(535,7121289977152964534296),(536,75264524628598619127906464),(537,1139536065151574169),(538,1040450825363832978),(539,626464460151199082359726284829),(541,1121528813467656352),(542,127558852821207),(543,194069976989770),(544,14315123814493904764994),(545,67708037221145453323886616),(547,436893146400661518),(548,8191192132827208745119),(549,1711436585662947388),(554,1558290556013469727),(560,16107618358),(561,100067437764751),(562,131956831862838),(568,1139547611097497804),(569,16913268957),(579,8486511167094544711713),(580,3579082729849386254368),(584,1558298802350678045),(592,123155906691105),(593,1884387),(596,33853944717761840547381292),(597,126456051449903),(604,2048215),(605,554653358258664498971074289696),(606,292759816382890001),(607,8412728725738905321619),(614,2454431560583041301546289728946210),(616,1819515829424324652),(621,549708248927772503640134795290),(624,12618117935304398225478),(625,9187577558973267247304),(635,968361891486441614),(641,999917329071677587),(645,1013431976714305681),(649,8191268687422998847627),(650,76171182108817096629911722),(654,1040449725516931219),(657,12987052816778924843040),(658,1008911880251703329),(659,414378998433767455),(660,563016477834666013),(662,1121528813870252205),(665,8302034753245068656694),(666,1085492868750647441),(670,139104395853993),(671,1085495068377850032),(675,203417436479538),(679,206716306915413),(681,2072791),(683,1004405533187612826),(684,37783211944467164335308832),(686,5608458770086332391440),(689,136355885252788),(690,9298280541963484332243),(691,122605681131654),(697,1080966172666945587),(698,19647258443769185967513626),(708,131956428562528),(710,123708615418001),(718,14351864145614343323654),(719,1035949974448357515),(720,1135030262003892257),(721,111834788611051225038077982),(722,14942159955973048975366),(723,8302034746647998890038),(724,132506721984657),(725,9150666047630171045977),(726,9150422813660022513722),(727,70428083376767420421308561),(728,1932097572630560800),(729,3547451),(730,4612172457770182328380),(731,1139547610225057952),(733,113),(736,12618536822296612962326),(737,3514649),(738,3547417),(739,3416349),(740,3514653),(745,3514655),(746,3547423),(747,118761685909639),(748,1139543210836074669),(749,138553901154351),(750,1013428676904345745),(751,1040450275607920774),(752,16980361403),(753,96723363809152954792280096),(754,1035926881885814831),(755,106114416058422),(756,1080990364205138054),(757,999887088878043281),(758,176475576131606),(760,3449143),(762,3547447),(763,3383611),(764,3416379),(765,75264044999740253590356128),(767,563016477834625053),(768,9150548930945954291766),(769,711649014735487006),(774,3547457),(775,3187043),(776,3689727158897085054986),(778,14647165200672710262850),(779,127008022683795),(780,1135030262003638302),(781,4464634536726975152160),(782,15034196169),(783,127008022577291),(786,1139536065151099033),(787,1008911880251637793),(788,76169189369505945091522592),(789,3383639),(791,3579082729849721454614),(792,3514711),(794,79171347521552),(795,157785422118938),(797,3514715),(800,1035908187906162790),(802,1026926829456531591),(804,252569087859940504999859339296),(805,999901932352168075),(806,1080944184179867760),(808,80273610948636),(809,1116972981198831736),(810,123708817064096),(811,9298167937122211668057),(812,9334921798841533825192),(814,132506990518448),(815,87421510402183),(816,3579064714899308666909),(817,999913479774388363),(818,131951999377438),(819,2072801),(820,1558314196050108445),(821,118211459817607),(822,1670904189352116284),(823,3416435),(824,3039519),(827,15237537574424842526742),(828,1414199006430904349),(830,105563720646689),(831,188022394642454),(832,1026919683100868776),(835,1441187618846146589),(836,80274080784430),(838,1135043453593067613),(839,1080947480969617441),(843,3383667),(847,6641602578040524382241),(848,132505983885488),(849,3579064712150798041117),(856,86871619936289),(857,83572548182049),(880,7084207325725359611937),(894,3394570222326268510222),(908,139103389049005),(909,1035949974448898253),(913,837749804301860922),(915,864771402066083904),(916,86445058939785592957034518),(917,963869287847886934),(919,1008886590141939808),(920,126456319918127),(922,4464634531228745654297),(924,1139543212379611305),(926,238047958810646),(928,1135006073687965820),(929,869297544030838929),(930,76473745596118427655340192),(933,9150670557827942711496),(935,188022394642502),(936,2029367045683685826574),(937,15238010518356749910103),(938,4612231002365173923872),(940,9150593984536695742522),(944,9297595910697819308054),(946,131956832206944),(954,8265105217604838694970),(957,837768498281513018),(979,8412728725739174199456),(991,1139516820207960209),(995,16644882552),(997,3247018802578203074582),(998,1966310),(1004,3383583),(1005,1139516820207952017),(1006,1013431975439179921),(1007,9150621011629736509529),(1008,42041906513829067936818363807138316310),(1009,1288061931168718870),(1010,3247018787734728941582),(1011,122059549188238),(1012,238048629882912),(1013,176480005349405),(1015,3449209),(1016,3088705),(1017,13959946379),(1018,106394769969700992501547040),(1019,1008908577555079195),(1020,8302034751047320739985),(1021,1026940026482163865),(1022,8191178615430451511443),(1024,4612231007312976240672),(1025,131951998918686),(1027,132506252296263),(1028,1026942225639629000),(1029,1040456872677785742),(1030,8412715216040072102030),(1031,131948912320605),(1032,10551929455768729026591),(1034,1008893188150403103),(1035,1288061931168718862),(1036,614086269754220192650973413528),(1037,7121262966551994310710),(1038,896295497529737232),(1039,968374535870169230),(1040,1441220604597854256),(1042,8191327264458348617875),(1043,10551974489564368805902),(1044,5829855727767865974814),(1045,1139548161054572717),(1047,139104396050640),(1048,1139548160853295306),(1049,19647258394216945615552526),(1050,122059750981647),(1051,9150593972440189042721),(1052,4612208489316382900256),(1053,132506252411040),(1054,100616052662407),(1055,138550947881021),(1056,8191196629278802469009),(1057,3514721),(1058,2892097),(1059,37782510891631169639940128),(1060,76473450448213248302579872),(1061,3579064714897765146646),(1062,8356976741353006003812947211067424),(1063,37782916774043986778521632),(1064,3383643),(1065,4612208495362153349152),(1066,1562782060006268954),(1067,14021083914122044071965),(1068,4612208481068501950493),(1069,1134987379708313724),(1070,10551929453568162258973),(1071,4612122915422146338838),(1072,127008023118026),(1073,1139536065151107225),(1074,1139536065151606984),(1075,1585335794821431328),(1076,125359426797777),(1077,3383607),(1078,127008023118029),(1079,9298185957570451333265),(1080,1008893188150403102),(1081,1013430876934234265),(1083,9298122867041077305433),(1084,3449175),(1085,26297162157915291007500302),(1086,3088727),(1087,1139547611097522384),(1088,9150593984536427307062),(1089,2892119),(1090,3416445),(1092,14315123807345938333762),(1093,7969808679346279465096),(1094,102265184837659),(1095,138546787082267),(1096,16779059359),(1098,8191075032088930623635),(1099,8191196629828960985235),(1100,569500175253295125633465442336),(1101,9150548933144977547322),(1102,9335065932722649694272),(1103,1414163272303042586),(1105,9335137994166656278737),(1106,3416411),(1107,2842967),(1108,1080950782188978209),(1109,9298280537558256320614),(1110,999886538786652305),(1111,190221686333466),(1112,1135030815182258288),(1113,9187528005075795230806),(1114,1139543209829310624),(1115,1139534415615557660),(1116,68917073707744515891708064),(1117,127008022642771),(1118,138542827675707),(1119,137993071861818),(1120,3394570222326268510230),(1121,2398292919958622093326),(1122,122059751006406),(1124,105563720712225),(1127,190769629986848),(1128,72543814318141199938093198),(1129,16913268829),(1130,76473450461725696653500592),(1131,1080987070167130256),(1132,132506453704913),(1133,103),(1135,1441187618040840209),(1136,4280036471257505914906),(1137,1711436585998450748),(1138,106115422855195),(1139,105564995944592),(1140,1026944424662982859),(1141,4612208486566060326944),(1142,3394592755169422950425),(1143,3039543),(1145,3121529),(1146,2398346977999168208922),(1147,1020135437826175645975857856537),(1148,1032518466546460651166682767386),(1149,14363025559),(1150,1693419988130209817),(1151,1135043456143368222),(1152,126450682781723),(1154,1080950779504238625),(1156,1666400589724663858),(1157,8596934906012781469751),(1158,170428262178838),(1159,4611978784842451255318),(1160,3394597274162481569814),(1161,999887088878010503),(1162,67707778714526292569571424),(1163,1139547061341667514),(1164,136355549855864),(1165,139104396001450),(1166,1008911879848075288),(1167,139104395952309),(1168,1666385743700254775),(1169,8264704361502197080123),(1170,1008859097451470873),(1171,1135009369000501275),(1173,1085497268072218825),(1174,1139543212178481356),(1175,131956831895610),(1176,3187019),(1177,132506252443864),(1179,1040455769877454919),(1180,554652149554246349470814175258),(1181,131951059542065),(1182,1080943079768596527),(1183,5050916748228279694518374927663136),(1185,127008023068814),(1186,864759852227338299),(1187,4612122915975257653274),(1188,136905372598441),(1189,138554573111420),(1190,136128400686889749762659555718424179056646),(1191,1026944424662982860),(1192,2804242887868810346502),(1193,1121521666642092236),(1194,136352328163480),(1195,58035339139943329654644769),(1196,13651153631024781942839),(1197,9335137996365880688828),(1198,563016479713468438),(1199,1589803657770450986),(1200,14832787602),(1201,132506252296390),(1202,1008928924963889216),(1203,8486340044052466122886),(1204,1035928531555762310),(1205,106115020226720),(1206,16107700288),(1208,75564800543959784178663558),(1209,8191075032088930558091),(1210,1013428677173059743),(1213,26106183779),(1215,29319845722916825407553568),(1216,1013412731167121555),(1217,136905573990569),(1218,999917328870744214),(1219,1035930177266040893),(1221,1292586425544015904),(1222,7084234324780115484736),(1223,10551929440923711389721),(1225,108862389870731),(1226,8302034753246612430993),(1228,1441220604597633053),(1230,1121528813870252208),(1231,3579060207452397232153),(1232,132505110650929),(1233,237500350677018),(1235,235299850911776),(1236,29319698112917294823981070),(1237,68915671624575129729958038),(1238,122060220260487),(1240,127008023134358),(1243,3579082729849385910298),(1244,549708853132626086393535012953),(1245,8486367051903113371681),(1246,139104999981261),(1247,2029367045683685834774),(1248,1040453574210543824),(1250,139103389171882),(1251,4612122915975593197590),(1252,1445724207111176252),(1254,623979812703722124133918007328),(1256,136905372278929),(1257,1035933474257379361),(1258,36888044494666713761447073433597984782),(1259,8191178615430451503246),(1260,72846488431799447537066016),(1262,139104932995265),(1263,999887088878010513),(1264,58034269170230913495998497),(1265,1585386374235430944),(1266,75264487735110471641653457),(1267,1558296054108479517),(1269,116009685147786),(1270,2398346977999168208925),(1271,1085473625619144864),(1273,118761685704839),(1274,1121530463808970968),(1276,170428262178854),(1277,37782510927659966658904096),(1279,1139543212044034234),(1280,1013431976244936864),(1281,132506990280809),(1282,309521583406471141105561198624),(1283,1585381974309797920),(1284,127008090284242),(1285,1121528814205984976),(1286,69823657405475453366616211),(1287,12483518599),(1289,8523395679379327803539),(1291,8892357586303063769286),(1294,83572547919905),(1295,3394597274164025049110),(1296,4464526444834265972761),(1297,15436529718),(1299,14020088505352482938909),(1301,8191322730618527293575),(1302,2176963516271499100182),(1303,8265082650124920168495),(1305,29319845722916825407553565),(1307,972895731106177177),(1308,4464548965583463874585),(1309,968376734960574611),(1314,111838256409773803523727442),(1315,8855121781696299016225),(1316,62871669612198455084662920),(1317,127008761372838),(1318,36574286079816538886766617),(1319,1013428124329910414),(1320,9335178537559157080281),(1321,1040455773166420102),(1323,999917878962192582),(1324,1666395639640449079),(1325,129757808771242),(1326,1818811),(1327,1085473625686147217),(1328,7504778786271530248286716805054498),(1329,132506990485680),(1331,8892272001415120257192),(1332,8855279415932480438384),(1334,3579082729848245288992),(1335,8855153307995283177584),(1336,29319845722916825340444701),(1337,3763581666092763922438),(1338,139104395927753),(1339,1558296054108479519),(1340,3394570237169742635030),(1342,8892357587952868188320),(1343,203424885801042),(1345,9335137992517187346592),(1348,1044962122311057576),(1349,1040433780786192519),(1351,127007552954503),(1352,1121521666105204940),(1354,1121521666105114777),(1356,8191205651322672251039),(1357,1135044011470029001),(1358,1080987063387955233),(1359,1950160895380545558),(1360,1441220604597854240),(1361,11806479192865622065184),(1363,1139547609687875765),(1364,9224218816401273946282),(1365,2072798),(1368,864788446711185552),(1371,12987070831177165439005),(1372,7084369463005371957271),(1374,5050916748228279694518374927654944),(1380,123158188507169),(1382,3579064714899577110557),(1383,4464548965584940040218),(1384,87971601760391),(1385,810742502202261534),(1386,16711868617),(1387,9335169523759611076788),(1388,864790096045736000),(1389,563016479378202653),(1390,563016479713746973),(1391,1288131750157082646),(1399,16912228445),(1400,8264857502583775559738),(1401,1013397337601654926),(1402,999913479774281867),(1404,1121528813869990061),(1405,123157785321530),(1406,1134993974026280990),(1407,8191223650876633850006),(1409,16913244361),(1410,1026944424327389329),(1411,1121528814205984944),(1412,15436333086),(1413,1558314197057159242),(1414,614087780911395617997314596928),(1415,1139547610761617589),(1417,72846193360510996046348500),(1418,1117015867252736089),(1419,16443400338),(1420,190221350682650),(1422,9187347838004714782750),(1424,3209999211442194341917),(1426,16175112368),(1427,864744459064320025),(1429,3209999211442194341914),(1433,12618581870388051640342),(1435,3025599326898532638734),(1438,1135039055009423421),(1443,124806650757288),(1446,1135039055613829232),(1453,16107421726),(1454,136904432951468),(1456,810742502202212376),(1458,139104597450940),(1459,1139516821147631786),(1460,9187564043226314096808),(1462,1035908187906162735),(1467,1008905284121591904),(1469,10603683867),(1471,7896044219949998620695),(1472,963870386016215063),(1475,132506721845393),(1476,1396163716931960863),(1477,869298093987979409),(1479,968367938397724810),(1498,1085491219751231641),(1500,1013431976714698841),(1505,1139543212379472041),(1506,1558298802887548957),(1508,137452510912685),(1509,8412728729588269785233),(1510,1589803657770491930),(1512,19647258443769187041280026),(1515,2072735),(1516,8892294512816187121750),(1518,616566985867709923645450575904),(1519,1013410532143865998),(1533,139103187722413),(1536,1950094375933706257),(1548,139104127549536),(1549,131948911779867),(1553,777520038599202472565867233302),(1554,72846488039968137544212512),(1555,1855518783758925841),(1559,36573585126071831024336928),(1560,1414234190803034138),(1564,86867928915998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57418ec31d0ec5 0xc7221cc76702c2 0xc763b38149028a 0x1d7418e84370e01) (w 0xf7e37283df0872 0xc743ae83f30e01 0xe7a18ec6e50872 0x56c38087630006)) (q (w 0x1b1c3b386e50286 0xc439431d863a 0x57c36387010ec6 0x1a943728157028a) (w 0x25d218ec3df063a 0xc24e43df8006 0x1c040a286a50756 0xeae372814107be))) (q (q (w 0x206c03080750111 0x52438082850bce 0x56c363815f0d4a 0x50437283ab0ec6) (w 0x1d8c0af86a50736 0x179a030c6e50756 0xe9c3b543ab844e 0x14ec23043df8b76)) (q (w 0xf7c5c585e703fe 0x11f429943ab8756 0x1b1c0ad87630282 0x21ca1d5c6e50756) (w 0x57c36387630782 0x1d9c1d586a502ae 0x2f2a030c0610dca 0x1b1c3b186a508f6)))) (q (q (q (w 0x1c040a18149028a 0x186372876700c2 0xeae030831d08e5 0x1d9c111883b08c1) (w 0x169c03083ab0282 0x1860a083ab08fa 0xeac0a2810b0d49 0x18438086e50282)) (q (w 0x21bc38040618006 0x1a940a0831d028e 0x1d740b0876302ba 0x1863b386e500c2) (w 0x7d2115c22b0185 0x7d21d5c1f70186 0xb4456b422b8456 0xeac1b742d18346))) (q (q (w 0x22d4555859908f6 0x421d5c1410a22 0x228c3a2401182ba 0x8aa1efc1410862) (w 0x8ae28883ab13ba 0xeac115847b07bd 0x6745b4422b834a 0x5ec30e80fc87bf)) (q (w 0x6740d18595052a 0x22d411489dd0a22 0x1a842cb40fd85aa 0x6940d18563060e) (w 0x1bda1f9c51114c6 0x10c638a87811642 0x8ec5bd8acf1271 0x1984381443784c2))))) (q (q (q (q (w 0x6c37387770eea 0xe5461c443984c2 0x8ec5bd84371272 0x98400d84310872) (w 0x165c1ed83f28863 0x3dc21882e907fe 0xa540bd80fb02da 0x22d407e85990afa)) (q (w 0x9844ee82d50452 0x8ac288819d0346 0x236c38c877c81ef 0xad42ba40fd8946) (w 0x236c48086f30f1e 0x3f607e80f70456 0x256c2ca83af0c39 0x6942698a0b0266))) (q (q (w 0x12343bb41338a22 0x152c2c7845711aa 0x182c3f788430ad6 0x1e043b882e30c12) (w 0x93214ac5390996 0x17dc421889f091a 0x2f321d7c6050c16 0xb5c374848d0212)) (q (w 0x115c46a83af05c6 0x7dc2ec8389052a 0x4cc168836f0562 0x8ac07b857b01fa) (w 0x181216bc1a50a22 0x23841c782e3032e 0x20ac2a580910036 0xa5411d82d714a2)))) (q (q (q (w 0xac40fb85d90712 0x3f4099836f05a2 0x8ac28881a504c2 0x1bda048c57b01ee) (w 0x143c32e40f78212 0x4ce1698a5e81fb 0x65e142828b001d 0x1ecc38781490de1)) (q (w 0xc1c01a81768457 0x1b9a01ac2330a6a 0xd9429d41778a4e 0x205214ac2330a1e) (w 0x27741d5822b032e 0x65c35842d39592 0xeac11582d30e16 0x320cbcac913ba))) (q (q (w 0x180c006c2850516 0x65c38586b10c8a 0x2b244ee83ab0456 0x1cbc0a4865085a7) (w 0x94c011836885af 0x18c16b8033006a 0xeac1698815001a 0x8ac4ee8233052a)) (q (w 0x65c0a08ac90942 0x50c48886c8806b 0xc843fc840702ee 0xfc18e80b308f6) (w 0x232401480b1102a 0x205422b8865024a 0x50c3784177824a 0x2c143d341438da6)))))) (q (q (q (q (q (w 0x11b4237814302ee 0x4940a08321102a 0x5de24189de8287 0x24920cbc0dd1229) (w 0x2c9c3c4422b82ce 0x6da115c91d0456 0x1aa42ee8b05065e 0x1ba4365889d02ae)) (q (w 0x8ac23688c90f1a 0x1b4c0ac86f084a7 0x214025813a852b 0x11ec0a080751492) (w 0xa541cf833d160a 0x219450e822b1192 0x11b42378253052a 0x42447642538456))) (q (q (w 0x2c40148703052b 0xc8436e83b10f4e 0x2f5c170870f0d7e 0x50c22b814108de) (w 0xb4e129803f063a 0x4cc347851903b1 0x37413c41338282 0x20e0e5808283b3)) (q (w 0x12c099869f045a 0x764328806d0276 0x1f6c0a084811456 0xe4433f413382b6) (w 0xf1405c86e70397 0x56c09980b10052 0xb4c438803f063a 0x1dda099c2530286)))) (q (q (q (w 0x115c0588029052a 0x1bbc129803f063a 0x9e20adc2d30266 0x306427e4197832e) (w 0x144c09d80550af6 0x56c240819700da 0xb4c43881410266 0x110a02ac2530286)) (q (w 0x16cc61841338902 0x279c084863d085e 0x2c401486c9077e 0x50402a86bd0266) (w 0x21c401f831d08ae 0x156129814305a6 0x1abc36881570ddd 0x15616980550d66))) (q (q (w 0xa3c142820316ed 0xcca0a1c0550516 0x1a9a054c0a902be 0x2a20adc6e702be) (w 0xa2c14782850406 0x199c02a81f50286 0x766214810a8287 0x19643bd85270162)) (q (w 0xa2c04681a7034a 0xfc18e814108ae 0x1f7445b8147113a 0x1f74170847b00aa) (w 0x80e0a1805508f6 0x1ed2129c3bf143d 0x57437b429593a6 0x120451542d38d72))))) (q (q (q (q (w 0xcbe2a68734863b 0x1d8c3bb80b91219 0xd96144877a867b 0xda64fc88ef04d9) (w 0x19ca1b7c66d12b1 0x1a8c37a438f8b62 0x21545e243918efe 0x1dfc37a876b03c6)) (q (w 0xebe2ae86ae873f 0xec631784570fc1 0xa6a19ec5f50679 0x25143ca43f3877e) (w 0x119c457442f907e 0x18f43068aa08863 0x10e62148a36886f 0x68429b8a671649))) (q (q (w 0x110e25884af034a 0x110e22185bb0f85 0x69c10f8a890bc9 0x12bc0d281a1095a) (w 0x2340d0c443007e 0x1bc4f0872e811b 0x40c2b241a58c4e 0x1c5410f85190e26)) (q (w 0xe2434e83e1052e 0x1c14301805310c2 0x8c47d83f7043e 0x14e01f809f1612) (w 0x40e1f8887d0add 0x11fc18782e11625 0x270438886650342 0x27cc301847f10d2)))) (q (q (q (w 0x68404f88fb07ee 0xf6c4998b5a834f 0x69e47d83f7034e 0x1bc187c61f09c5) (w 0xb2616487148887 0xb242218053061d 0x1c2c1f087050e26 0xf7406c803f0a4a)) (q (w 0x27cc30181a705fa 0xc3e47d83f7013e 0x117c1f0c43f0919 0xe141a183890dba) (w 0x11fc1dc8053070e 0x69c292870b07f6 0x14e47d80d9007e 0x11fc02983a715e9))) (q (q (w 0xfdc4f9860307f6 0xf2c187809f11f6 0x11fc1c34053813e 0x1a242ef8b6c81b3) (w 0x27cc04f80d900de 0x11fc52b40d987ee 0x15fc06041a787ee 0x1e24419832d107e)) (q (w 0xedc19688d3091a 0x4b43ec8643007e 0x230c3c840c18712 0x14641bf80c112c6) (w 0x87c23f803f015e 0x1e2422386e88183 0x14c06c80c0861f 0xf7418082fd00ca))))))) (q (q (q (q (q (q (w 0x14402781a707b6 0x86431a848c80a3 0xdfc1c4830f145e 0x1f6410e864312c6) (w 0x87c33e812d00a2 0x36423f803f015e 0x27cc03d806500a6 0x11fc1c380d907ee)) (q (w 0x14e089863680a3 0x1902060c6a70e52 0x177a06cc51b0692 0x27cc02880d90692) (w 0x1f8a028c09f07ee 0x14410f405380a6 0x14c3bb405191f6 0x4b60aa879081b3))) (q (q (w 0x23ea0d3c93b05c9 0x146028821987f6 0x1dc2172c6570fad 0xf82180c42f107e) (w 0x5441c383890686 0x1174187c0230056 0x1c2c57e830e876f 0x2cdc1db8782861f)) (q (w 0x2bc06c80c100ce 0xfec01183870686 0x1440748127061e 0xee447d847f013e) (w 0x235c196821f14ba 0x2c5c02880e90bae 0xfec52b83db013e 0x19e47d847f07ee)))) (q (q (q (w 0x1142060c47f14b9 0x173c45288d3111a 0x30410f83b90e52 0xdfc1a485e88183) (w 0x29fa06cc8d71382 0x1a5c4fa81c311fe 0x123428d86430e22 0xdfc10f838911ae)) (q (w 0x1c2c57e86030692 0x11fc52b83b90182 0xcb406c40c1962e 0x19c06b84a10182) (w 0x27c58b8051015e 0xfdc1fd8a5707b6 0x17a2033c8fb08fe 0xac42da40c1865a))) (q (q (w 0x13fc15685010686 0x404391857f09f2 0x216c22e88c114f2 0x2742ef872f0182) (w 0x35c5c78603032a 0x27c58b83b9015e 0xfdc1fd8a5707b6 0x1f5204ec8fb08fe)) (q (w 0x1eda060c3b70b76 0xee406080d98b76 0x3a4033866b074e 0x11fc04f8051013a) (w 0x27647d855311f6 0x27406b82d70c05 0x1ac4060c09f11f6 0x205438541c3813a))))) (q (q (q (q (w 0x11c04e80c10386 0x23ec1fd847f00ce 0x19e029875a808f 0xfdc23f89610929) (w 0x27604f804711f6 0xe5c1bb89c50a29 0x66c0ca809d0746 0x27c01180270322)) (q (w 0x8e02388fb07ee 0x12e204ec4bd0f21 0xe8c3e68a4b09e6 0x27ac0118385070e) (w 0x11c47d83fb08fe 0x126c1ed88688047 0x3060d0817b0362 0x200c28c809d0d6d))) (q (q (w 0x198c10f83a50746 0x3a406083fb015e 0x27c0288023000a 0x23ec23f83f7008e) (w 0x8e241864a800b 0x38c2ef88db0c81 0x27c1a483c911f6 0x9c5b64047800a)) (q (w 0xf34071838700ee 0x11c1e48219043e 0x160028483013e 0x11fc1fc84231019) (w 0x68418340278342 0x1460d08862808f 0x1fea04ec1a110c9 0x68445c409f8342)))) (q (q (q (w 0x3a60d0894e8183 0xf020cdc1a112a5 0x68400741c38342 0x8660d08a90801f) (w 0x29f2156c1a11259 0x68411143078342 0xc3e0d08a948447 0x1a02196c1a11015)) (q (w 0x68446c43778342 0xf060d08808876f 0x91a1e4c1a11355 0x6841d942478342) (w 0xf360d08a168767 0x23a21edc1a1097d 0x68442443dd8342 0xfde0d087a687c3))) (q (q (w 0xb6a1fcc1a10c49 0x68403542db8342 0xe860d083a080d7 0x7721fdc1a108e1) (w 0x6842db41dd8342 0x10ce0d08432885f 0xcfa21fc1a10c89 0x684437433f8342)) (q (w 0x7e0d0801e8887 0x942043c1a1010d 0x68411842518342 0x7460d081d08463) (w 0x6c2049c1a10125 0x6842fd41b18342 0x111e0d089e4888b 0xcc20d4c1a10351)))))) (q (q (q (q (q (w 0x68400643318342 0x3c44a680f4801b 0x2a9c30c41a186a6 0x14052435388ae) (w 0x11b610c84599412 0x2174375446f86c2 0x3140de86330baa 0x1baa0dec47f0f2e)) (q (w 0x11ec3cc81bd0292 0x84c15881a8837b 0x2482238c2e705c6 0x115217ac2f305ea) (w 0x19cc31d82f305e2 0x1174244445585ea 0x1dcc0de8a5c88eb 0x3cc38341bd88aa))) (q (q (w 0xd8452840f3837a 0x6f622c8505055a 0x15ec3d086790dd5 0xbd433a85b301e6) (w 0x15fc07942f58476 0x2c2a079c2f50ee6 0x1e6a17ac2f305e2 0x109c22c43618a36)) (q (w 0xbcc17784e088ab 0xc4e18980e88927 0x127624988830a45 0x11d2252c2830d99) (w 0x2aac22c87a1080e 0xbc43a4851b0f36 0x1e7a23ac48105e6 0x1e84234893f093a)))) (q (q (q (w 0x1d2428c879d1556 0x1d7c01f878502c2 0x120c23a879701e6 0xfc3c286eb02c2) (w 0x11d63cc80f30ebe 0x1dca24ec51b0e91 0xb1415a87a10bc2 0x12743cd848308ea)) (q (w 0x1d7c01f87850dd6 0x12943cf42b581e6 0x1e5c1f784930822 0x3cc3af82f305de) (w 0x124e24e879a88eb 0x88e22c822310c1 0x101c244845f0dd5 0x55417982f108b2))) (q (q (w 0xfc3c282b50e0e 0x3cc3af84930f32 0xe2443f879c85e3 0x4366899f0a32) (w 0x1c1c3cc82ef1556 0x1baa244c493056a 0xbbc244879f047e 0x1e1415a870702aa)) (q (w 0x3cc3af8799007e 0x11d2079c2f10f2e 0x3cc3d082f5114e 0x3ce3a4879905e2) (w 0x2aac3d08adb0dd5 0x1dcc00f879f05e6 0x3ce079847b14ba 0x1e7211fc3dd10c1))))) (q (q (q (q (w 0xd843a4851901e6 0xa43c440f38e92 0xd1c02342b58f76 0x20bc3ca42ef8622) (w 0x18bc1e8845d0712 0x1e3c034841109a6 0x1e1c28c851b0f22 0x494292878908fe)) (q (w 0x87c00e875d016a 0x10442e0401d8d96 0x174423f88790f0e 0xb3c12340698fc6) (w 0x2f0c0d48b0705a2 0x37442d42478a0a 0x265407442cf81c6 0xbc60ac868685a3))) (q (q (w 0x1f543c88aa10efd 0xbd64a3878885e7 0x99c00d80af0659 0xb9c302886b1712) (w 0x84603282110416 0x1bca0a9c1530f51 0x1ef43998711007a 0xd8607987b50fa2)) (q (w 0xff403780e90669 0x1f52037c38706fe 0x1f6430286f51332 0x134219ac7130256) (w 0xd4402181ef0b4a 0x48c2c58099002e 0x2214094866908a6 0x181c3ec88510b8e)))) (q (q (q (w 0x266407984670c0a 0x1cdc3ea8b3d066a 0x1a1a00bc6f50e26 0x4241cf40438bda) (w 0xa640b786f50f6e 0x32457f80998272 0xd121cfc7ab077e 0x2144218844f020e)) (q (w 0x2aac3ea85e30c0a 0xe340dd89311276 0x203c425848d0812 0x5043db86b70dea) (w 0x1dfc44b89811082 0x1e443e083bf073e 0x3cc3d580c915fe 0x24ec55585e28377))) (q (q (w 0x1dfc44b88410282 0x6ec327860d073e 0x6ee0648aff0f22 0x178c59e83511391) (w 0x41c55589510faa 0x1bd440788af089e 0x23c4c082a70f6e 0xefc3c880c90e6e)) (q (w 0x2643bf408f8f56 0x32457f83bf011e 0x1eac3b581bb018e 0x1d409b408f90a2) (w 0x309c10f409982d6 0x22540a0808f0d6e 0x2bfc3c880991276 0x2943e6408f8192)))))))) (q (q (q (q (q (q (q (w 0x122a083c0c9014b 0x237c3058843101e 0x101c21487b702d2 0x87c04c86b7020e) (w 0x32457f8791011e 0x26607d80a4811f 0xac40f188bf12e1 0x1c2d58a3314e2)) (q (w 0x203c37a87910016 0x24ec04c82830f6e 0x5ac0648aff0f22 0x23e04782410ffa) (w 0x203c0b089b914d9 0xfc0f187910dea 0x18ec45740998fa6 0xfc0f18791134e))) (q (q (w 0x296080800714d2 0x2940ae80750d6d 0x1e4437a84390f56 0x2643db8af3007e) (w 0x23c0518a690506 0x1f52052c0c9000e 0x5bc052846700a2 0x32414180990f6e)) (q (w 0x1bd40038a690146 0xfe43db4051811e 0x1bd4233880f0faa 0x2961df82a88133) (w 0x1f32083c77f0476 0x4de3d5808f0c2e 0x41c0b4caab0fa9 0x1bd40038a69026e)))) (q (q (q (w 0x264028876b011e 0x1a3c24540518906 0x2804177408f901e 0x1f341d2858d036e) (w 0x22b204cc17308fa 0x18bc1c880af022e 0xe4c407868f0906 0xefc02880990f6e)) (q (w 0x61c3fe40998f56 0x97c08b803f020f 0x1edc1c984830722 0x1adc0ab87ab077e) (w 0x45e37a80510dae 0x9142bf86670305 0x10c43ea4137807e 0x69c302866710a2))) (q (q (w 0x78c084803f0f22 0x1eac01f81370efe 0x14436b86b702ae 0x4de04c81170dea) (w 0x115c31881bf0389 0xefc48688ed0be6 0x424021879102ea 0x60e3b586b702ae)) (q (w 0x60c3bf847d14b9 0x26408b813704de 0x14436b87ab0dea 0x6ee52e877e826f) (w 0x60e13080b90305 0x5a20d3c60d034d 0x78c0d3863d0862 0x60c3b5803f0f22))))) (q (q (q (q (w 0x4dc0808a690efe 0x1adc0ab811708fa 0x1c3d586f50132 0x1f3204cc0510dae) (w 0x3741ed839710da 0x1f3430b8106822f 0x45c240805100ea 0x1f32028c03f0132)) (q (w 0x26406e8051065a 0x1bd40f189ec80a3 0x1dfc0a081750f22 0x45e2408aaa820f) (w 0x17f442189e307fd 0x1f5415486790772 0x1edc37a880f022e 0x37414c823b020e))) (q (q (w 0x1443b580990902 0x120452e40518282 0x28343e641078132 0x1204083877f00a2) (w 0x142a028c09901ba 0x1ec1c3409988f6 0xc2423d8495074a 0xfd422b8343080e)) (q (w 0xefc4578b190cfe 0x173c452800b000e 0x306c09485d110f2 0x6ea06ec0510e26) (w 0x1bd433387d510ae 0x173c44288a50bf2 0x1443898c1b0252 0x37606e87ab08f2)))) (q (q (q (w 0x101c21482530f55 0x2343ea84670216 0x50445481450d6e 0x1c4c60d86f501ba) (w 0x177c3e640dd80a2 0x1eac00580b30852 0x14438980dd018a 0x306c00b40dd800e)) (q (w 0x20d419a40178e26 0x306c1ed8397068e 0xfc3c889050e26 0x11e4005808100a2) (w 0x1f4a083c0dd0ed6 0x2dc5a686d70506 0x1eac1df88c110b2 0x1bd43ea8467020e))) (q (q (w 0x1e4448287131836 0x14406e876b007e 0x3cc30a40dd8cce 0x42e07982f8820f) (w 0x167208bc0f31111 0x3cc324413781e6 0x60e07984cc82d3 0xf20d3c0f30951)) (q (w 0x3cc125403d81e6 0x6fe07983d48377 0x110201bc0f3006d 0x3cc0d041c581e6) (w 0xd241b3806e81e7 0xc64331857f03be 0x39c06f80050ace 0xa641a540058102)))))) (q (q (q (q (q (w 0x206092888c80df 0x259202cc47b00b1 0x60443840df807e 0x68623d8a8281cf) (w 0x1ca0efc47b07c1 0x7740e64073824a 0x7762bd8830839b 0x111a0f1c95705ed)) (q (w 0x4cc07342418746 0x6060c081ea8267 0x5e20f4c1e90f45 0x143e641798af6) (w 0x1164203808e800b 0x306c095408f8f9a 0x17543e6832d00ca 0x1162047c08f0c9e))) (q (q (w 0x3743e6812b886a 0x2312047c08f0f6e 0x27c005807b0742 0x1164196812b0846) (w 0xc6c04787cd0632 0x16389847f000a 0x199c3db880f02d1 0xfc3c88737002e)) (q (w 0x1625a80050f56 0x1e5435d83030e2d 0x23e1ce8790802f 0x45a012c0390049) (w 0x9942a7823d026e 0x1e540b382e68073 0x18cc3a0860d050e 0xc3c36d874f1292)))) (q (q (q (w 0x7c3dd852d080e 0x45e184899d0426 0x27d44a4855b0e81 0x14b41888047022e) (w 0xe0413b8462822f 0x131c0e48b4709d6 0x14b44ce81170982 0x12d43ea88ab1416)) (q (w 0x22c41288498822f 0x11414f416788f6 0xcb41a54045853a 0x116c0df41eb815e) (w 0x122c24783270026 0x170c42180f501e2 0x9944df80410be6 0x10605a814f0ea2))) (q (q (w 0x123c009811101e5 0x3d409488270916 0x53c2e185d31086 0x15044db4013816a) (w 0x4dc085811108b6 0xf5c05585b90b7a 0x3c41958015012a 0x56127814f01ea)) (q (w 0x6422d83250071 0x209c245848f0222 0x17143ec864f0252 0x15bc13380150b7e) (w 0x4c34185f311fa 0x10740a780b50082 0x14241358ad28027 0x121c11980c3030a))))) (q (q (q (q (w 0x3b429281270e26 0x5610f851b0a32 0x1f9c04482c700c5 0xe9c1198a5f0196) (w 0x504347848300ea 0x5410f851901da 0x3b41158485029e 0x5607686b3090a)) (q (w 0x1a6c35c85290d75 0x83410f4019916a 0x17d42d989f9053a 0x15342b586850073) (w 0x57c37b86f90476 0x132c0ad82b10032 0x8a41dd89ef05da 0xa1414780a9116a))) (q (q (w 0x1acc145803f00c2 0x16ec35b40198282 0x57c0c440418032 0x12140fa80190082) (w 0x25b42dd8a9c8033 0x32409e4041890a 0x24740a080cb0dc2 0x120c5478485002a)) (q (w 0x6402083a700ea 0x18e09687128083 0x2563b881550e05 0x2a638b81550f29) (w 0x1862055c5730ed5 0x7ec064c4570b2a 0x12dc2a240f183ee 0x8ec05a89be81e7)))) (q (q (q (w 0x1e042d6861a816b 0x42e089877081eb 0x1aca093c2690e05 0x4b600a84850266) (w 0x26b2099c41f0da1 0x25cc397413788fe 0x11fc14c8a3b15e2 0x8cc05e414f863a)) (q (w 0x56c041833882b7 0x1b409d804b043e 0x55c357831d08fe 0x50409681330dde) (w 0x1bbc0ab86af032e 0x592025c12d0266 0x17aa036c04b00ea 0x2d9c221408388fe))) (q (q (w 0x56e18e8a3b0322 0x2e2c116825506ed 0x1d0c041815b054a 0x1b6025814100da) (w 0x11fc03685130b19 0xfda036c04b0282 0x1bcc1d18319118a 0xfda041c47f0dea)) (q (w 0x1adc40e83a30caa 0x146428d808302ae 0xcea041c14107d6 0xcfc1e0822f10c2) (w 0xc1c1558425084e 0x56e23f83a31076 0x12c09680830265 0x125a025c21f00da))))))) (q (q (q (q (q (q (w 0x14fa036c47f05a2 0x8cc1da83f70b5e 0x39c03685bb1152 0x12c190804b0282) (w 0x14a452e86a68097 0x6240a286b90d76 0x126c58182e10482 0x11fc21484970406)) (q (w 0x50401f80610096 0x12c0ec814102b6 0xa2c025406d8282 0x2b4c00782d68107) (w 0xbb4113800d087e 0x2dda006c28b0282 0x4b61998ad30292 0x36036800d0095))) (q (q (w 0x8ec47180390d29 0x2ec2d0812708d2 0xa3c09687150f7e 0xfc03081410516) (w 0x1c2c00682b10096 0x4b201cc6dd00da 0x30a041c06d0106 0x3404181ff044e)) (q (w 0xe40a48188801b 0x1b400680d9001a 0x1bd2006c04b050a 0x14643db87130292) (w 0x20e0d68a608073 0x9e196802708b1 0x36036800d0941 0xfc0ca8a5316d9)))) (q (q (q (w 0xa2c007406d843e 0x13c067806c8177 0x2ec23f81e509ee 0xba411b859680db) (w 0xb5445a828f05da 0x34c23f806d033a 0x12c00682850286 0x50427b80750282)) (q (w 0x12a036c04b001a 0xdec1b840bb850a 0x7fc0fe80c386fa 0x2ec145800f09ee) (w 0x26142818047080a 0x28c21c847301a6 0x1b4025847f03ca 0x30a096c00d0282))) (q (q (w 0x4b417681fb03f2 0x2614202804708e6 0x3c05185030872 0x2ec14581e509ee) (w 0x34069814100da 0x472061c47f0096 0xfc05d8191060a 0x50427b804f0186)) (q (w 0x11fc025800d03ca 0x112c479856c8177 0x10e41ff872f080e 0x92096c0d308fe) (w 0x4b41e582fd00ea 0xac42a6804f01a6 0x30c42d86530176 0x50427b804f051e))))) (q (q (q (q (w 0x12c23f800d03ca 0x2a6416d402580da 0x940698ad080db 0x360a0804b001a) (w 0x38c0a0847f1225 0x1aa40ab86e8804b 0x26ec3da404b943a 0x25604a87768177)) (q (w 0x30e012800d0cf9 0x3406180331191 0x344644033804a 0x2b424b40c3804a) (w 0x35c214888b01fe 0x1c0a0847f0186 0x340128ac90066 0x9605487ba800f))) (q (q (w 0x95a019c00d1591 0x11fc0a0813d001a 0x2a6006822b01a6 0x21404481c70075) (w 0x216025841e8077 0x34214804b07c5 0x21600680848097 0x50423f804b0935)) (q (w 0x28c1bd84008113 0x293c09c804f023a 0x224025808501a6 0x12e054814108fe) (w 0x126a027c14103b1 0xea042c14108fe 0x50421280e906c6 0x1d42c6849b000e)))) (q (q (q (w 0xe94027814108fe 0x1eda01dc04b0152 0x145c031404b80c6 0x162400684590176) (w 0xe9c04f84590176 0x3429286270736 0xe9433e40638076 0x21401d800d00c6)) (q (w 0x18e01d800d1592 0x10a400688db0175 0x34464803b00c6 0x50402640858076) (w 0x34066802e809b 0x10a400381a50076 0x8d4006803b00c6 0x11fc0318423085a))) (q (q (w 0xec4648085096a 0x3b4464402f801a 0x13420f403b801a 0xcc1d280330076) (w 0x42019c00d0cfa 0x1c9c0388651009e 0x28ec003800d0046 0x460a0802f0066)) (q (w 0x34c0a781e30271 0x50423f822b03ea 0xbc0198007001a 0x10445b040078022) (w 0x27440868b8717b2 0x3623f847b162a 0x4623f82770035 0x2c52011c45f0d79)))))) (q (q (q (q (q (w 0xe4c203847f03e6 0x1b4423f88770b76 0xce21b8a76805f 0x1a6201dc05f0325) (w 0x84c03f83890116 0x183432182e70fea 0x1144032863d10a2 0x2d842ab81010dfa)) (q (w 0x15e44c1818b04ee 0x247435f86d10d9e 0x2401d803f0d96 0x216435e404d88fe) (w 0xcc1d6804d0a96 0x101c01f891d0d96 0x1b4422e8581162a 0x1afc36783bf005e))) (q (q (w 0x1af2019c47f0906 0x1b4422e88c1020a 0x1afc36783bf005e 0x120c23f8033036a) (w 0xbe36884830d62 0xce23f8bfb0695 0xe4c459800d0d59 0x87c28c851b0606)) (q (w 0x155c08083c5058a 0x1c2401988770076 0x1cac3c384830012 0xd2c008803f0502) (w 0x2c5420880150036 0x2c52006c02f08fe 0x11aa008c47f04ee 0x41c31f8aa105e2)))) (q (q (q (w 0x29e43ec834f0c0a 0x149405b80530fc6 0xce38587b10f12 0x44c23f89390f45) (w 0x39c3b1823b0e16 0x102c2098033007e 0x1e8c0178483077e 0x362019c47f001a)) (q (w 0x101c23f8b1503e6 0x40446988c0809b 0x2ddc026803b0aae 0xa0400880090a4a) (w 0x2dc1df8b15007e 0x1e8c01784830e16 0x34019877708fe 0xee60c8b0e8023))) (q (q (w 0xec3dd836b0ddd 0x120c38583bf162a 0x1ddc23f87a3005e 0x3400887630066) (w 0xac416581808077 0x1c2c2cc81db1552 0x12f410f404d8906 0x2c5406c89d1075e)) (q (w 0xbc241870b016e 0x1345bb847f0f46 0x3401987770022 0xa343c4402f8076) (w 0xec0268b77005e 0xcc3bb847f162a 0x2562006c011001a 0x32008c8110ce2))))) (q (q (q (q (w 0x152c5b2400d88f6 0x117c51c861b0562 0xdcc3d581190dda 0x11fc3d1803f0f0e) (w 0x1bda017c47f0f5a 0x120c38a80b71096 0xce006802f0f72 0xee2cc83bf0761)) (q (w 0x18342ea85c5006d 0x1c140348770809b 0x14e01f803b009f 0x257431583891099) (w 0xdcc006867f07a2 0x14c027805f801a 0x13e241803f001a 0x14e1df86a30db9))) (q (q (w 0xcc02780b716fe 0x120c006802f08fe 0x72455884fc809f 0x27641bc8375074e) (w 0x18e2cc82470a0a 0xbc06f800d0075 0x1e52034c033001a 0xfc034805f138e)) (q (w 0x1a6019800d005e 0x2764251837503b9 0x186a031c50500c6 0x1c4c03188ff0c32) (w 0x1a405b87050592 0xcc006802f007e 0x18ca027c483009e 0xc5c1f88111009a)))) (q (q (q (w 0x1c2c3c483bf016e 0x13c39687b10906 0x34017803f0066 0x1c5433086f6805f) (w 0x6c006876d0906 0x6a019c47f005e 0x3402f847f0076 0xee23f81b50036)) (q (w 0x129c03387210025 0xc5c081844d0226 0x1361df862f1096 0x13438081cb0e05) (w 0x1e2c4258012809b 0x13e38287250eba 0x1dbc39f87c90025 0xf1a009c84b12ba))) (q (q (w 0xa4009870111fe 0x6d401d804d009e 0x11fc017801b001a 0xad2009c4830066) (w 0x18142df85d5006e 0x44433b86330eee 0x6d40f4832f0226 0x1d8c1df8317078e)) (q (w 0x1ec4241870b0f72 0x6c00680130e5a 0xcf2009c47f005e 0x2ccc4ae8633056a) (w 0x14940a680b7007e 0x54241870b0f72 0x3423f80130162 0x1a8c35e401388f6))))))))) (q (q (q (q (q (q (q (q (w 0xdcc36b80630d92 0x1b3c36c800d077e 0x5623f80130d96 0xefc2a68a4502d1) (w 0x190c34b862b08ba 0x5436d802f90ce 0x1b0400686d105ba 0x1b2c36c847f0d9e)) (q (w 0x1af200ac47b0026 0x3423d86d10cc2 0x11fc36784830d7e 0x4c00a803f0d8e) (w 0x564e387828027 0x17144c78111006d 0x1c843bc860d0baa 0x19fc3e586330ee2))) (q (q (w 0x3423f834b016e 0xde13b80128067 0xa0400780eb0791 0x4c004847f006e) (w 0xdd45e48af8801f 0x87c28c80050a5a 0x4940068599001e 0x6bc31740058026)) (q (w 0x146c1e787b507f6 0x3a01bc21f0f9a 0x14251825b024a 0xde40eb40058066) (w 0x134c12c8599098e 0x82c3f2400f8026 0x3c0d5801d0542 0x134c5b4827b0006)))) (q (q (q (w 0x6c0198013001a 0x67c10f847f000a 0x1e4410887e4801f 0x146423f801b0ed6) (w 0x1410f800f003b 0xd7c08b400f801a 0x18bc1c4845d105e 0x8c40c2833707a2)) (q (w 0x146400e84d3001e 0x6c009800d043e 0x49423f80051702 0x3c2518036801f) (w 0x6c009800d0b32 0x3e23f80051702 0x3c0d1819d0525 0x1c0a002c47b000a))) (q (q (w 0x18cc2fa8353121a 0x1c040da829b0c5e 0x1c241df870b04ee 0x3c407e83fa801f) (w 0x14640b487130c32 0x1bec0098599043e 0x11fc384847b0e16 0x4c1408ad3001a)) (q (w 0x99a00ec4b50906 0xb9c48682650372 0x117430685f505c6 0xa6c317884b0c66) (w 0x3c00e8701036a 0x1c1423d870b077e 0x120c384870d0df6 0x14009800d08fe))))) (q (q (q (q (w 0x3c2418b08801f 0x120c2924005800a 0x2b7a002c47b000a 0x19fc31985d50052) (w 0x11fc01f801b001a 0x11fc01f81b5163a 0x3e009828d0026 0x18ca00ec2870025)) (q (w 0xfc00d867f153e 0x1434064403388fe 0xb54019870b0c5e 0x6c0068599001e) (w 0x11fc014803f036a 0xce00a8776801f 0xcc00e81cd0765 0xa343e5898f0202))) (q (q (w 0x18cc2ea8013001e 0x6c0da800d0cfe 0x7623f8005007e 0xde3858afd0c5d) (w 0x263c00e88e50065 0x18cc2ea80370f96 0x6d400d800d0cfe 0x14007803f08fe)) (q (w 0x1d843da400f8906 0x4c00689dd11b6 0xfc23f81b50036 0x3c00284830f9a) (w 0x11ec24180e708f6 0x340118168800b 0x1b3c48e86d10d82 0xf9425a800508fe)))) (q (q (q (w 0xa436d400f800a 0x18bc3e5845d0d92 0x1afc35881b50d9e 0x1b44006847f0906) (w 0x11ec007803f000a 0x1f140e288c0800b 0x103406283bf0226 0x360378881081e)) (q (w 0x1b92007c0c50f95 0x12009c3bf0d46 0x247c56940018002 0x761488364800b) (w 0xbc41c82b70e49 0x1b92011c40f0a9a 0xa615b8adb11ea 0x201bc54d11c1))) (q (q (w 0x103c017400188f6 0x1f5c15b889e8077 0x23d2026c7930eda 0x4555404f856e) (w 0x29d41e0822280bf 0x18e2bd8459037a 0x19e1d1823f07d1 0x1ddc3ac8afb02d1)) (q (w 0x1a61a584b50e42 0x41df811313a9 0x426d838480df 0x1fe207800e80e3) (w 0x101c3bb845d0c35 0x2163c0845900ce 0x1d64044c45d02d1 0x22e1a587210eee)))))) (q (q (q (q (q (w 0xd2c1df88590dcd 0x1e0c3c0854d010a 0x87a042c05f0ee2 0x1e4c3eb80a9842e) (w 0xe9c06a89a8815b 0xee428e40bb8712 0x19409b8b3710b6 0x21841c286630686)) (q (w 0x49410f82170176 0x116420383190226 0x2a43dd40c38002 0xe2c4d840c38186) (w 0xbd435483b90196 0xdb43c48795023e 0x116420381130186 0x87a061c0670002))) (q (q (w 0x8c03280710176 0xefc089840f00de 0xc0400b821e80df 0x2a43dd86db0126) (w 0x1ba200bc113024a 0x5c3ca807195b6 0xd2c1df831700de 0x21405681130186)) (q (w 0x1940f5401780be 0x174c40b87e31022 0x44c3b6804d0bfa 0x27c1db88c4809b) (w 0x436d806f8846 0x13c03786ca815b 0xc6400180b5015a 0x1dba037c00108b2)))) (q (q (q (w 0xefc08980291656 0x1d7400887948053 0x134037834b0052 0x17c00b80850226) (w 0x5e0c78a4a8023 0x15a2014c0b70d95 0x84c2658aa30fe2 0x1362a6853b0a6e)) (q (w 0x1fbc55189a10ad1 0x161c34a86910c1a 0x153415b804d0a02 0x10f4203890a809b) (w 0x42037c4591496 0x2dda039c00100e6 0x9f40c28035123e 0x49433e81410756))) (q (q (w 0xda042c01102aa 0x20dc01287f7056e 0x1c0588125012a 0x115c293402582aa) (w 0x24c24c86c9006f 0x5040a68085004a 0x19f41d380070162 0x440398061024a)) (q (w 0xc2443d40258002 0xd0c1c1837f00ca 0x42c3b882431632 0x19f41d383bf004a) (w 0x1cc03080c5024a 0x400880070162 0x101c22c87588023 0x1ce2dd877e804b))))) (q (q (q (q (w 0x1944d440858022 0x2a402f87d480cb 0x103c22c834a816f 0x16ec05b40c3880e) (w 0x32042c0850022 0xefc007804912f6 0x1db411d87b90696 0x4e4408012801b)) (q (w 0x422c83190625 0x4942dd89048093 0x192042c0850022 0x9e22c8027080e) (w 0x9c04f83891189 0xd2c22c8319004f 0x1d7405a86cb00fe 0x1dc40858789073a))) (q (q (w 0xe541a5409f8002 0x1d7411d80b78092 0x1dc4085809f073a 0x2143c98791005a) (w 0xc2a008c011024a 0xe2403240858002 0x1164037800280cb 0x27e2bd89bc80df)) (q (w 0x2144442835d0381 0xadc30286070bee 0x1e043eb868d1542 0xd2c3ac802e8193) (w 0x280c2b5402f8e42 0x140424686470fde 0x105c28f85850376 0x32e22e861b0832)))) (q (q (q (w 0x133c0c1838d0449 0x210c3f7848d0ad6 0x84c06586930d22 0x186c20b851b0a3e) (w 0x6ec24640cb88ba 0x181c30588851086 0x105c20c80cb05ce 0x23ac30d82c10586)) (q (w 0x1c843bc851f08ba 0x443c1877d0a9a 0x1f42065c05f0192 0x17c00880cd91b6) (w 0x32c02f80c91002 0x32e46d87b48193 0x2462064c0c90022 0x24bc4a580111002))) (q (q (w 0x1d94064805f0022 0x199c064c0110192 0x356059890c81a7 0x34e00880d30199) (w 0x34c55087eb0ded 0x140442940d78f02 0x16041d18301055e 0x34c06b854d0192)) (q (w 0x45dc804c8193 0x69c08981e6809b 0x1fbc2b585210652 0x181430483590bee) (w 0x2a84475885307a6 0x153449782b70786 0x4406980c91232 0x34e19181a68193))))))) (q (q (q (q (q (q (w 0x32600880c900b9 0x226206bc5290dd1 0x51c37940df8a36 0x174064801111b6) (w 0x7c40d4405d8022 0x3264ff891b069a 0x5a071c42b1535 0x108411a4017832a)) (q (w 0x39e00084b508b2 0x3a6242803f0025 0x3203fc07f0fa5 0x1fc28c800f081e) (w 0x121401f834b01d2 0x2d401386d6801b 0x418c845901f2 0x3422c80030b76))) (q (q (w 0x1e0a006c4b5007e 0x943bf8aab062a 0x4242800d0f02 0x2b7c469898a801b) (w 0x4c3ad4027890a 0x4e1a58485007e 0x4c06280811459 0x247c3bd407f8696)) (q (w 0x190c2478389039e 0x18bc048862b08ae 0x1fc01280150cfe 0x12141a58013018a) (w 0x13ac0be4013801a 0x2c529807b079a 0x26c4095831b07b2 0xc6422c803f065a)))) (q (q (q (w 0x2bc013400b8002 0x18c20381250016 0x2e009800d08b2 0x6c2006c20f0545) (w 0x12436b834b006e 0x1dac07c877f016a 0x1464005803f0f6e 0x28843634013843e)) (q (w 0x20ec1a5845702f6 0x1d8c08d84591266 0x9e01f80030eda 0x227c52c85830f75) (w 0x115c2fc866f1266 0x204453c84070b9e 0x31408983bf001e 0x15143388728801f))) (q (q (w 0x16440d4854b0466 0x15ec48b849f07ce 0x31400785050e72 0x4c013823b043e) (w 0x14a4377400f8016 0x12401bc7b90f76 0x9c007834b00c6 0x802007c00b0026)) (q (w 0x1e0c19786c90126 0x27448f407b877e 0x244282877b1256 0x1240e7834b00f6) (w 0x3c3c087770746 0x2c0928013004e 0x15ec47c400b843e 0x29e43ea8457001f))))) (q (q (q (q (w 0x20441df81d50b9e 0x1944624013818a 0x11b456a80e7080e 0x4c1a584590632) (w 0x1edc3b580f90efe 0xfc000821f0a32 0x2ac05b40138016 0x87c28c876b01f2)) (q (w 0x1dba009c013007e 0x19bc136876303aa 0xa3c0da87290b9e 0x2774092803f0696) (w 0x6d400a40278b52 0x9c1478777075a 0x2a2424f846f0696 0x49401f801f043e))) (q (q (w 0x4c14684d313ba 0x3c3ea400b8016 0x1edc33f845d0c5a 0x1b5a007c4570b56) (w 0x9240d886b70296 0x3e42938457001e 0x18406285190efe 0x2c00380b1007e)) (q (w 0x49401c4013843e 0xaa2013c21f0016 0x1961df803988ce 0x2ac03dc6f50faa) (w 0x9c21785190efe 0x2c40a0821f0026 0x4e01f800b000e 0x9e35381450dcd)))) (q (q (q (w 0x174c2fc800d025d 0x31448685f30bde 0x18411d80070162 0x2c10f8081007e) (w 0x340938776801b 0x94a03fc00b024a 0x126420384570226 0x3140a083a31076)) (q (w 0xfc03080070162 0x8cc08740938002 0x34013c141004e 0x2e005801300fe) (w 0x36092851706c1 0x1f043ea803d0de9 0x1d942bd800d0e6e 0x166c01f84650476))) (q (q (w 0xd82006c00b0002 0x87c11d81250a36 0x2c00684a30192 0x36005803f1446) (w 0x2c009c8db0ef9 0x1f32006c00d007b 0x2cc511407f8016 0xe8c198800b007e)) (q (w 0x276000800d00fe 0x199c37288570edd 0x22142f880d5007e 0x173c2e885f9114a) (w 0xe8c198809d0252 0x1fc01e8081001a 0x1640f0403d8002 0xd1c29d8a5b0452)))))) (q (q (q (q (q (w 0xe8c005803d0a0e 0x9a005c07f001a 0x1fc005800d0126 0x3600085ea8017) (w 0x9e0638a7304d9 0x1b7201ec9dd122d 0x2c38180598a52 0x5a4147882880ff)) (q (w 0x1fc38a846f0696 0x1c5c37d8b09096a 0x17c30c800b16b6 0x193203fc00b0e16) (w 0x20618c81211326 0xefc049c2a90de9 0x2ac22e80810696 0x1443db87d50efe))) (q (q (w 0x1f3401f821f0a32 0xd6c0f780d28103 0x48c245848d144e 0xef42e488430d16) (w 0x19e415485fd0bee 0x1df437989871202 0x1df411d809d88ba 0x87c28d87d10f6a)) (q (w 0x5a059c0810a3e 0x418c89931426 0xb945778168802f 0xeec5ae40b58e7e) (w 0x2de14684d316d2 0x5c25a803f016a 0x1bdc36f803a816b 0xefc045823b0552)))) (q (q (q (w 0x2da01dc34b11a6 0xec05a408b807e 0x1fc00b834b096a 0x5c01b8776802f) (w 0x17c04080b30116 0x16cc611401780fe 0x12ec11d89a30bea 0xe1c1c481010686)) (q (w 0x5441a580af0276 0x33c56880790056 0x1fc10f80170242 0xfc51140178002) (w 0x1b1a01dc0170057 0x5a44408411051e 0x1c7402f876f08ba 0x11641a584b50ec6))) (q (q (w 0xec01f80170006 0x1b40d18448802f 0x9745b2403b8002 0x1ce401e83e7168e) (w 0x2c5ad403d8122 0x101c22c87de80db 0x20656a80e680ff 0x1842059c6df02d1)) (q (w 0x289c1ad805b0836 0x1a2c0918491156e 0x17dc2e4863b1086 0x42433c83bd0bfa) (w 0x1bd43ea82bd0552 0x1f0405586d70d6e 0x17c57785bb0efe 0x1b40b8816d007e))))) (q (q (q (q (w 0x1c5a02dc0d9002e 0x2c584405980b2 0x2d6208816880db 0x17c38180590e29) (w 0x2941a540598016 0x11a402c80a588de 0x1c5c036823b0dba 0x16c005870300be)) (q (w 0x16c25180c8816f 0x11a42a680f4818b 0x31e3c186e70f02 0x87c28d809d0fa1) (w 0x16c009823b0a3e 0xfcc36d409d818a 0x250c1dc813e818b 0x294c24f84f30a92))) (q (q (w 0x2bbc24586430d2e 0x166c18c807f0242 0x425a816d007e 0x2c5456680b280ff) (w 0x31c11d807f0696 0x17c57784b502da 0x1fe05b8017013a 0x2a2427482eb160d)) (q (w 0x1fc269828d0b36 0x16c04e8017007e 0x41c2407f8002 0x2ce0008498813b) (w 0xe0a05bc001070d 0x409c40c78002 0x35600088d0819f 0x1c6a06cc0010ea5)))) (q (q (q (w 0x452e40e78002 0x3ae000859e81d3 0x2802076c00105fd 0x440c40f18002) (w 0x26e000809a81eb 0x209207cc0011619 0x404340fd8002 0x3fe00089d6810f)) (q (w 0x15aa000c0010889 0x8ec2a689f901e6 0x1ddc29487b881e7 0x40c46980a48207) (w 0x32c11d805f0f76 0x16c03f87770dde 0xab41d4874a80b7 0x1b40ba81df0342))) (q (q (w 0x39c23b407f8a0a 0xe8c0ad80f10166 0x21c00040a582ea 0x5d421d80018746) (w 0x17fc0c4406d80da 0x1dfc3e980ab0faa 0xfc02f821f0a32 0x2c600380b081cf)) (q (w 0xb62075c07701d5 0x297c4b5853b03fe 0x1bca081c3a70466 0x236c3da86b502be) (w 0x1f3402d81410206 0xf4401410580be 0x41e0058105043e 0x1c4c085c1030031)))))))) (q (q (q (q (q (q (w 0x16c0a081070a32 0x41e005870b043e 0x404057800f04a5 0x16ac00c800d04f2) (w 0x1c0a0877f0f6e 0x1464083805b0162 0x42c3bb400d843e 0x6401b400f8282)) (q (w 0x3401e800f0206 0x36082805b0282 0x1f541df845d0125 0x14643bf87b70156) (w 0xfc006808b00be 0x41402d80b10282 0x2d400d400d843e 0xc01584b508b2))) (q (q (w 0x117c0b686c70e3a 0x18400b86e50ec6 0x3401f800b0e02 0x1b7401c8716801b) (w 0x12402f801b077e 0x1c4c28b823b0e22 0x34005803f0e06 0x5d421780e6801f)) (q (w 0x1bd2007c00f001a 0x1f5422a801b00ca 0x1f3401f821f0a32 0x3c11d80e7001a) (w 0x1fc052400f80e6 0x5e02c800f001a 0xf0406085070681 0x20ec07681c3067e)))) (q (q (q (w 0x661d180f10166 0x214495831104e1 0x6cc00c80f509aa 0xe8c54781cf0076) (w 0x340ba803f0092 0x16400780170057 0x5c00f806c802f 0x288c007c00d001e)) (q (w 0x3c2304017807e 0x2c380802b007e 0xae007803f002e 0xac0ba808b08c1) (w 0x340058701002e 0x882005c00f007e 0x1e52006c40f184a 0x1dc402f800f81ae))) (q (q (w 0x234c61740178016 0x2004398402b917a 0x5c02f821f0bb6 0x1a5c3f780f2806f) (w 0x2a84302860910d6 0xdc3bb87b50f76 0xdba01bc05f002e 0x176c39882b708ba)) (q (w 0x5c10f80b100be 0x5e3e380cb006e 0xde005805d1611 0x2ca01dc667002d) (w 0xbec23b403d84a2 0xfe1d180b301e2 0x1e3c3be8901009d 0x146c3e8800b0a36))))) (q (q (q (q (w 0xd5a01dc03b043e 0x50401f404f8016 0x5c3e6805f0076 0xee04f83fa802f) (w 0x2a8202cc4eb018d 0x1e2202dc5f70c0a 0x2e4019406583aa 0x98400d86c9075a)) (q (w 0x2e439e40338eee 0x1b606286db0c66 0x213c1aa855101a5 0x74c423855912fe) (w 0x117402d829d040e 0x1ed43e8823b056e 0x87c28d877d0f1e 0x147c00584a30076))) (q (q (w 0xa5202dc0170f9a 0x16c005821f0a36 0x1fe507865e80b7 0x21628d80df0f1d) (w 0x22e0a080070001 0x24045e882090619 0xc04398851b0f1e 0x87c00584a30076)) (q (w 0x5c3e6805b0116 0x16e1588b64802f 0x21ca049c0b9121d 0x236219808d0286) (w 0x11c400d88450019 0xf0c38b850500c6 0x1c0c13087150186 0x2c00b80110e0a)))) (q (q (q (w 0x24401a8004801b 0xd60bf83c2800b 0x72a04fc0410f11 0x9843658ab9082a) (w 0x1be40ae86ba814b 0x2d6005896c8157 0x3541c480770331 0x116418c8843091e)) (q (w 0x874173860b0186 0x2e63db80510016 0x1bd402180af03a1 0x5c00888030172) (w 0x2d403985190016 0x6ac49b40af843e 0x98c1f782df0436 0x21ac31586970fde))) (q (q (w 0xda205cc6050c12 0x854307818d0412 0x2e417182e70566 0x16ac11d84b5077e) (w 0x1f043db80af0036 0x87c13085190e6e 0x29c05a8073002e 0xfe413740af843e)) (q (w 0x146413086f50086 0x1f5401a82f28087 0x1464024801b0086 0x4410f880304c2) (w 0x1cc11d800b002e 0x87c05380b5015e 0x10e02080bc806b 0x5c008821f1006)))))) (q (q (q (w 0x262057c0350016 0x5040468a4700aa 0x16cc102882080ab 0x23615b860d0bea) (w 0x2d3404686750a8d 0x8ec28c80550faa 0x87c40180af00e6 0x2c400580170022)) (q (w 0x87c05380b5006a 0x14f448f8ad8806b 0x1a5c04140558122 0xaec32786430bea) (w 0x153441c88670572 0x1c9425a80630f2a 0x152041c23b0f16 0x19cc22b8843140e))) (q (w 0x32424f826d02d2 0x2c3928771096a 0x6c4e680170186 0x9843c480c30106) (w 0x1e4c3b88035043e 0x2ac00b002e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121528813467648160),(1,14564114486),(2,626470505923932237131120123934),(3,1761313),(4,16711606407),(5,1581242),(6,74962292984506935455178784),(7,9298023770802818080823),(8,1117019714067316767),(9,15436562490),(10,623977998429508453705292447766),(11,15436562487),(12,8892371098748394406041),(13,14362787926),(14,1121498573340614714),(15,136905372786913),(16,96722773211589328304087072),(17,58033051572509514838532128),(18,9150625515231645474874),(19,7504744119415445814572117420818442),(20,7084234319280879165463),(21,623989484110279040617626951712),(22,105563719991329),(23,5030592243527608216696634311393312),(24,450641005487343308006477807648),(25,623989487541774294428097634336),(26,136355549495351),(27,136354878406814),(28,562995037357883421),(29,139104932995298),(30,123709018079374),(31,9298276038363789926560),(32,1040437077709955105),(33,72544072581551684613169185),(34,1414163272303001611),(35,14228750536),(36,15503990999),(37,8855446067260836151329),(38,4888617853996325480650738185494560),(39,126456319967279),(40,131952066846832),(41,47756148939492751978004510),(42,9150593969135345393696),(43,126454440779806),(44,130307363307662),(45,139104597450813),(46,136352328269855),(47,253),(48,12214255649),(49,139104396042455),(50,4543735157975201645678546615787542),(51,132506655138007),(52,74961924220793039402516512),(53,98967926169768),(54,76167935004419731656990770),(55,8523413693779313369147),(56,7084112740783846064187),(57,16107651130),(61,9298239938638673043506),(62,132506251952217),(63,102265252921479),(64,136904701567118),(66,69520318889202946574508064),(67,136905372647629),(68,37782695435645746663407648),(69,136905372737569),(70,15975443353523980787759),(71,131954281734208),(73,37782141889192402234900505),(74,8265006138415519318049),(75,1855551774074306620),(77,1035928528602734689),(78,13960265870),(79,8523404673934130937889),(82,58034047696683996052676663),(84,562985691508899871),(85,1134986279256596513),(86,76171218943764495938322456),(88,704545),(89,123709823778976),(91,13557612686),(93,41875570445435746749803795006173208602),(94,131956428505135),(97,1040433776624935001),(100,139104396001466),(102,16913318012),(103,87971601793174),(108,1860101001488040023),(110,131956496031856),(113,1135044011470020809),(116,187),(117,126458199793803),(119,227807263947900992657100587033),(123,136347495391259),(124,74961887183172657987985472),(126,972895731307700371),(127,824246703410585742),(135,132506252083360),(138,1080944184179867695),(139,623997043955435292150098427991),(149,127008022642834),(152,1044962122311057585),(169,8486511197880870289497),(177,1008911879848984609),(179,9298172411036233072752),(180,30831187482902893676478496),(187,87971601760401),(188,9335169526509732364432),(194,132506654679185),(196,1966108),(205,136904298930380),(219,114362498146449),(225,123709622419609),(232,1040449722094108817),(239,1139543211977146528),(246,9335178537559492665549),(249,139104932995288),(250,123158188392481),(267,4611978784841914384415),(268,136903762043084),(271,46),(277,123158188458017),(280,9187564043223227007144),(294,123151745245211),(313,131953878057007),(318,139104395993248),(331,36573585072016539659739153),(339,1008911880318795809),(342,139104395927756),(343,72846488431799449416114208),(351,623976789503585240891257118751),(358,12766263914867953647675),(359,9298127374490807648380),(361,1116971880478679073),(367,1666456662535790647),(384,138551351525437),(407,4612231001816558919705),(421,14362820694),(427,126456722620463),(431,1121528812326723753),(436,441400596197990438),(455,1670888794243072032),(457,8855446079355061403737),(470,7896044216647773003834),(481,4612231002365173915680),(495,9187564043226314096813),(508,139103321710745),(509,139104932995276),(513,9187491964187235065889),(536,1558314196385636378),(545,1135030811894210705),(554,136904701649111),(556,15503917271),(560,16107618358),(567,136905372786903),(568,1441290985153241120),(593,1884387),(597,126456051449903),(658,1008911880251703329),(662,1121528813870252205),(721,111834788611051225038077982),(729,3547451),(733,113),(749,138553901154351),(763,3383611),(767,563016477834625053),(768,9150548930945954291766),(774,3547457),(780,1135030262003638302),(787,1008911880251637793),(788,76169189369505945091522592),(789,3383639),(806,1080944184179867760),(819,2072801),(828,1414199006430904349),(843,3383667),(919,1008886590141939808),(920,126456319918127),(935,188022394642502),(938,4612231002365173923872),(998,1966310),(1012,238048629882912),(1017,13959946379),(1025,131951998918686),(1027,132506252296263),(1039,968374535870169230),(1053,132506252411040),(1054,100616052662407),(1059,37782510891631169639940128),(1064,3383643),(1067,14021083914122044071965),(1071,4612122915422146338838),(1075,1585335794821431328),(1077,3383607),(1083,9298122867041077305433),(1090,3416445),(1095,138546787082267),(1096,16779059359),(1101,9150548933144977547322),(1117,127008022642771),(1127,190769629986848),(1129,16913268829),(1135,1441187618040840209),(1139,105564995944592),(1141,4612208486566060326944),(1146,2398346977999168208922),(1147,1020135437826175645975857856537),(1156,1666400589724663858),(1159,4611978784842451255318),(1169,8264704361502197080123),(1171,1135009369000501275),(1182,1080943079768596527),(1185,127008023068814),(1194,136352328163480),(1196,13651153631024781942839),(1199,1589803657770450986),(1203,8486340044052466122886),(1204,1035928531555762310),(1222,7084234324780115484736),(1240,127008023134358),(1260,72846488431799447537066016),(1277,37782510927659966658904096),(1282,309521583406471141105561198624),(1285,1121528814205984976),(1294,83572547919905),(1318,36574286079816538886766617),(1325,129757808771242),(1335,8855153307995283177584),(1349,1040433780786192519),(1357,1135044011470029001),(1360,1441220604597854240),(1368,864788446711185552),(1372,7084369463005371957271),(1374,5050916748228279694518374927654944),(1380,123158188507169),(1389,563016479378202653),(1390,563016479713746973),(1404,1121528813869990061),(1406,1134993974026280990),(1446,1135039055613829232),(1471,7896044219949998620695),(1475,132506721845393),(1498,1085491219751231641),(1518,616566985867709923645450575904),(1519,1013410532143865998),(1536,1950094375933706257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20e3c983f90149 0x20c3ca85ff0dd1 0x8ec02a80490036 0x9843b887930e0a) (w 0x15600580170022 0x94314806300d1 0xa72012c7810eee 0x1514106854b00b6)) (q (w 0x21ac2fb869704c6 0x127c11d84710c0a 0x9402a805b8192 0x1a600b821f006a) (w 0x5c008800d0e15 0xb3c45d400d8016 0xe2434b87f30a92 0x20e46f82970c0a))) (q (q (w 0x20c35d83a7036d 0x127c1e187bb015a 0x116418c806f080e 0x1eea037c23b04c2) (w 0xae130801b0056 0x2341f686751211 0x6c01583c3121e 0x8ec00b826100de)) (q (w 0x257a006c21f001a 0x101c4fd8867040e 0x9a015c2b708b2 0x2fc33a85f7008a) (w 0x2a84487808d0c0a 0x6c013c2b70476 0x1cec3dc87d70056 0x9411d8069001a)))) (q (q (q (w 0xd400b84b504c2 0x5e2006c21f00aa 0x961d1827d02e6 0x1b2428381c31769) (w 0x1e0c2a6832f055e 0xe8c00d83bf004a 0x4413087030092 0xd4006800b002e)) (q (w 0x223c47a402b80aa 0x23aa022c00b0602 0x153415b804d08ae 0x16c1d18045009b) (w 0x15401a821f0056 0xe437b402b801a 0x9400d87d7077e 0x1e0438a823b0092))) (q (q (w 0x44130800d0056 0x3601a800b002e 0x2c04a80410eed 0xe604f87048057) (w 0x1631381850009 0xda4106824d0545 0xb7c33a85b30476 0x32424f80050082)) (q (w 0x3401580b1043e 0x5c0058011006a 0x23433a8958800b 0x2c456480410f76) (w 0x87c01580050072 0x2c00b8011001a 0x1c5402087b8800b 0x2c00b8011000a))))) (q (q (q (q (w 0x36433d4005801a 0x101c22b854d0ada 0x9441d80b30f06 0x443c087030746) (w 0x2c40a0800b002e 0xae01a8005001a 0x15ec0f682ad03bd 0x23433a85a28073)) (q (w 0x10611d87050e2e 0x147c0b380750155 0x1f42b640458282 0x1142a6808d0d0a) (w 0xe40588041001e 0x1d4169400f8282 0x1e4c38a83a3007a 0x504002802b001e))) (q (q (w 0x5c0088035001a 0x1dc2002c21f0016 0x2da006c00b05be 0x1b43dd400f8612) (w 0x1f5410b87128023 0x2c13985190f22 0x1e4537402b80be 0x1f54013801b0102)) (q (w 0x146439b879100a2 0x984005802b04e6 0x17c0028017096a 0x2c28c804a806b) (w 0x5c00580350086 0xca01cc21f006b 0xe4237805f003a 0x2af200ec017000a)))) (q (q (q (w 0xa2411840338c32 0x2ae442f40418522 0x9a021c7890d96 0x4402180930d82) (w 0x7400d823b0082 0x12d4130800b08de 0x5c002803900be 0x1645054011843e)) (q (w 0x2e1c1d380750262 0x134c020852502c6 0x98400580390022 0x82008c005002e) (w 0x1174246864f0c1a 0x2c3b887770f06 0x14b41c4850900be 0xe457c81f103f2))) (q (q (w 0x760088017000a 0x1e54006845d071d 0x19d2006c00b0f12 0x2af2010c2df0fd2) (w 0x84006402791a6 0xf7c109801b003a 0x14b457c846f0712 0x5c00282610072)) (q (w 0x7d2006c01100be 0x87c01a852d074e 0x4400b80050016 0x146403d400d801a) (w 0x17c10f80730476 0x1400684550036 0xb2008c261002e 0x7c008401b8016)))))) (q (q (q (q (q (w 0x160068005002e 0x38c10c80fd008d 0x1ddc0178782801b 0x248c3dd40118f02) (w 0xe8c01e40178f72 0x25a40508966803b 0x12aa010c0e5103e 0x87a016c21f000a)) (q (w 0x1343e8402f809e 0x26c3da83a3004a 0x2c28d877d0f9e 0xdc01687cd043e) (w 0x38403f4035805e 0xd601b8035005a 0x3e404d81610ded 0x1cbc06d82a68073))) (q (q (w 0xfa01ec141107a 0x20f401c803d04fa 0x1f34005803701d6 0xd403080070282) (w 0x2bf45024007800a 0xd2a01ac0630e2e 0x1c2c061803500a6 0x1c1410f85190e26)) (q (w 0x17400387150e06 0x2b6c36e40358016 0xd2c1df805f0e2e 0x1c0c28c871300ce) (w 0x17410f80070e2a 0x2b2401ac0350016 0x36404b40378016 0x1c5c2038457056e)))) (q (q (q (w 0xe8c02f883b0166 0x1c542dd8713006e 0x2c02e87050e06 0xd601a80b10282) (w 0x23a01bc00508c1 0xc41a540398016 0x1c7425a800308b2 0x143b680070186)) (q (w 0x61a018c0050ec6 0x4ac05180cf01f6 0x116407289b103a2 0xf601a80070016) (w 0x12d439f88d302d1 0x30c01e834b00be 0x2c0118031000e 0x17c01e80110696))) (q (q (w 0x441a580170062 0x5e018805f007a 0xefc15b88cf0599 0x4400b87930fae) (w 0x17c005803d0696 0x18041e140118062 0x1dac0128bb50ede 0xd410f80030a32)) (q (w 0x1243ad800b0eba 0x5e00280070022 0x193436b807717bd 0xadc526402381ba) (w 0x14643ea8b4d0046 0x1241a582730072 0x2a2c0088667043e 0x9600b8035000e))))) (q (q (q (q (w 0xd42038bb51135 0x6413f806a8063 0x660b78275021e 0x1dc43c180310ea9) (w 0x1c2018c0110016 0x1af201ec795077e 0x1d3a01fc6db15ba 0x276431584ef100e)) (q (w 0xf401f841511ee 0xd2c00c83010062 0x941d180671122 0x4401a86670016) (w 0x10c200bc007002e 0xadc37b80f7119e 0x199c02487d70696 0x2c3c987810022))) (q (q (w 0x5da008c017000e 0x5040fa822b01a2 0x56428c8022802f 0x62441e821f0072) (w 0x18401a80170282 0x9600580050022 0x1d400c895511cd 0x504012801d021e)) (q (w 0x440028061002e 0x1e0058007006a 0x87c00181f3057d 0x143ad800b0eba) (w 0x7c2554011800e 0x443b18007043e 0x143808037000a 0x66015821e8023)))) (q (q (q (w 0xe410f81550179 0x87c40180190022 0x6e201801a803b 0x1c0058019003a) (w 0x6401d80cc8033 0x4c04280070946 0xfea009c21f0016 0x5200ec46f010e)) (q (w 0xd2c3bb8b7f075a 0x1e540148064802b 0x21dc05d8116804b 0x147c10f87bb124e) (w 0x2a4003846f0696 0xa0c0438015004a 0x4c00e846f0696 0x2c00380110032))) (q (q (w 0x5610f80570023 0x1c1400e80330e2d 0x4438180150e16 0x4600c80070016) (w 0x44003801f0025 0x2c56440118032 0x2c008801b0022 0x5ac07f4011800e)) (q (w 0x211c0b4893d0726 0x146439b87d508ba 0x1dc4a183890696 0x1cc08a83490fe6) (w 0x2f400484b50072 0x4401b805f043e 0x142009c7cd000e 0x4410f80130a32))))))) (q (q (q (q (w 0x1c00181f28027 0x2f743b74003800a 0x1c10f80030956 0x143ad800b0eba) (w 0xe00980050ec6 0x87c005846f06ad 0x263200ac0070026 0xd2c28d81690506)) (q (w 0x1c943ca845d002a 0xc02f821f0016 0x2ac452d4015800e 0x141c1cc835f0a76) (w 0x259c03a800d068e 0x2c23780e50042 0x1c008805f0012 0x5a41418152801b))) (q (q (w 0x176c28d873308ba 0x341a5805f043e 0x6600380130006 0x1c843c183ad0111) (w 0x3004327401b8696 0xe241d3848f0d76 0x9c28f8877022e 0x12d414180870036)) (q (w 0x17c10f80150032 0x4c001800d0696 0x215c3774003800e 0x181c2fb8851110a) (w 0x1e243dd8aa10c0a 0x2c02f80030eee 0x1f4433c86f28007 0x181428d82390bee)))) (q (q (q (w 0x4d439882e312d2 0x66c54d831f013a 0x3418080870002 0xe8c10f800b0192) (w 0x4401780090946 0xc3e68007005a 0xd2400780ee8003 0x1934084846700ee)) (q (w 0x14401187d50dea 0x87c00583010a32 0xdc02f80730012 0xc00084550696) (w 0xa004c0070022 0x240038001003e 0x110c1418a1c8003 0x5c02f808f0282))) (q (w 0x44000800500c2 0x5c045800b000e 0x1c008800100c2 0x7480050016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h87 h92 h95 h97 h103 h109 h117 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404215 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1121 82),(R Z2220 u123 123),Z3602⟩,⟨Z384,(R u92 Z1429 92),(R u127 Z2427 127),Z3861⟩,⟨Z618,(R u98 Z1739 98),Z2753,Z3964⟩,⟨(R Z825 u78 78),(R (R u103 Z2007 103) u119 119),Z3177,Z4063⟩⟩,⟨⟨(R u65 Z118 65),Z1200,Z2252,Z3661⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R Z2511 u53 53),Z3899⟩,⟨Z694,(R u34 Z1800 34),(R u55 Z2860 55),Z3985⟩,⟨(R u82 Z909 82),(R u103 Z2044 103),Z3321,Z4101⟩⟩,⟨⟨(R u1 Z205 1),Z1262,Z2271,Z3756⟩,⟨Z529,Z1513,(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨Z777,Z1850,(R u57 Z2922 57),Z4016⟩,⟨(R u92 (R u82 Z998 82) 92),(R u45 Z2077 45),Z3434,Z4145⟩⟩,⟨⟨Z289,Z1341,(R u45 Z2335 45),Z3813⟩,⟨Z555,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2695,(R Z3942 u78 78)⟩,⟨Z793,(R u98 Z1937 98),(R Z3013 u121 121),Z4039⟩,⟨(R Z1070 u87 87),(R u98 Z2154 98),Z3496,(R Z1070 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u55 Z1136 55),Z2224,Z3616⟩,⟨Z403,(R u92 Z1436 92),(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨(R u45 Z628 45),Z1746,(R u117 Z2783 117),Z3970⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R (R Z3200 u61 61) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z128 65),Z1223,Z2256,Z3690⟩,⟨(R Z483 u2 2),(R Z1496 u95 95),(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),(R u55 Z2866 55),Z3995⟩,⟨(R u82 (R Z916 u66 66) 82),Z2051,Z3328,Z4118⟩⟩,⟨⟨(R u1 Z213 1),(R Z1286 u121 121),Z2275,Z3761⟩,⟨Z539,Z1527,(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨Z781,(R u117 (R u103 Z1894 103) 117),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4020 u87 87)⟩,⟨(R u82 Z1009 82),(R (R Z2112 u97 97) u109 109),Z3456,Z4151⟩⟩,⟨⟨Z314,(R (R Z1367 u31 31) u59 59),Z2345,Z3823⟩,⟨Z559,(R u92 Z1644 92),(R u117 Z2731 117),(R Z3946 u78 78)⟩,⟨Z797,(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨(R u18 Z1087 18),Z2166,Z3559,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u55 Z1148 55),Z2230,Z3632⟩,⟨(R u1 Z408 1),(R u92 Z1440 92),(R Z2461 u64 64),Z3876⟩,⟨(R u45 Z633 45),(R u103 Z1778 103),Z2794,Z3975⟩,⟨(R u82 (R u65 Z862 65) 82),Z2029,(R Z3225 u128 128),Z4075⟩⟩,⟨⟨Z161,Z1227,Z2261,Z3722⟩,⟨Z513,Z1500,(R u98 (R u82 Z2586 82) 98),Z3910⟩,⟨Z752,(R u98 Z1828 98),Z2897,Z4004⟩,⟨Z963,Z2055,Z3337,Z4133⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1305 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3765⟩,⟨Z544,Z1535,Z2670,Z3931⟩,⟨Z785,(R u34 Z1911 34),(R u57 Z2971 57),(R Z4027 u87 87)⟩,⟨Z1023,(R u34 Z2119 34),Z3463,Z4157⟩⟩,⟨⟨Z331,(R (R Z1393 u95 95) u123 123),(R (R Z2377 u78 78) u109 109),Z3837⟩,⟨(R Z588 u28 28),(R u34 (R u1 Z1666 1) 34),(R u117 Z2736 117),(R Z3954 u78 78)⟩,⟨Z811,Z1955,Z3111,Z4050⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3575,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1190,Z2240,Z3639⟩,⟨(R u1 Z421 1),Z1447,(R Z2485 u128 128),Z3895⟩,⟨Z658,(R u103 Z1789 103),(R u63 (R u55 Z2815 55) 63),(R Z3981 u87 87)⟩,⟨(R u82 Z901 82),(R u103 Z2040 103),(R u127 Z3255 127),Z4085⟩⟩,⟨⟨(R Z190 u66 66),Z1235,Z2267,Z3737⟩,⟨Z522,Z1507,(R u55 Z2606 55),Z3916⟩,⟨(R Z773 u95 95),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨(R u18 Z971 18),Z2064,Z3412,Z4139⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1325 82) 92),(R u45 Z2330 45),Z3774⟩,⟨Z548,(R Z1551 u78 78),Z2681,Z3938⟩,⟨Z789,(R u34 Z1922 34),Z3004,(R Z4033 u87 87)⟩,⟨Z1057,(R u98 Z2145 98),Z3489,Z1057⟩⟩,⟨⟨(R u103 Z344 103),(R u92 Z1425 92),(R u127 Z2414 127),Z3854⟩,⟨(R u92 Z608 92),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2748 117) u119 119),(R Z3960 u78 78)⟩,⟨Z821,(R u103 Z1989 103),(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨(R u82 Z1114 82),Z2205,Z3591,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1126,(R Z2221 u123 123),Z3613⟩,⟨Z400,(R u92 Z1430 92),(R u127 (R u103 Z2428 103) 127),Z3863⟩,⟨Z621,(R u98 Z1740 98),(R Z2776 u53 53),Z3965⟩,⟨(R Z826 u78 78),(R (R u103 Z2008 103) u119 119),Z3196,Z4064⟩⟩,⟨⟨(R u65 Z125 65),Z1202,Z2253,Z3663⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R (R Z2538 u97 97) u121 121),(R Z3900 u87 87)⟩,⟨Z695,(R u34 Z1810 34),(R u55 Z2862 55),Z3986⟩,⟨(R u82 Z910 82),(R u103 Z2045 103),Z3323,Z4115⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2272,Z3758⟩,⟨Z530,Z1515,(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨Z778,Z1852,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4017 u87 87)⟩,⟨(R u82 Z1000 82),(R u57 (R u45 Z2083 45) 57),Z3437,Z4146⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u45 Z2337 45),Z3816⟩,⟨Z556,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2696,(R (R Z3943 u78 78) u87 87)⟩,⟨Z794,(R u98 Z1938 98),(R Z3015 u121 121),Z4041⟩,⟨Z1076,(R u98 Z2157 98),Z3525,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u55 Z1139 55),Z2227,Z3618⟩,⟨Z404,(R u92 Z1437 92),(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨Z630,Z1754,(R u117 Z2787 117),Z3972⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,(R (R Z3201 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2257,Z3716⟩,⟨(R Z484 u2 2),(R Z1497 u95 95),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1815 34),(R u55 Z2869 55),Z3996⟩,⟨Z917,Z2052,Z3331,Z4120⟩⟩,⟨⟨(R u65 Z225 65),Z1288,(R u45 Z2283 45),Z3762⟩,⟨Z541,Z1528,Z2647,Z3925⟩,⟨Z782,Z1905,Z2965,(R Z4023 u87 87)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3458,Z4152⟩⟩,⟨⟨Z317,(R u92 Z1369 92),Z2355,Z3829⟩,⟨Z560,(R u92 Z1649 92),(R u117 Z2732 117),(R Z3947 u78 78)⟩,⟨Z808,(R u98 Z1948 98),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4046⟩,⟨(R u18 Z1089 18),Z2170,Z3560,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,Z2232,Z3633⟩,⟨(R u1 Z411 1),(R u92 Z1441 92),Z2463,Z3878⟩,⟨(R u45 Z634 45),(R u103 Z1779 103),Z2795,Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,(R Z3226 u128 128),Z4077⟩⟩,⟨⟨Z172,Z1228,Z2262,Z3724⟩,⟨Z517,Z1501,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z754,(R u98 Z1829 98),Z2898,Z4005⟩,⟨(R Z964 u87 87),Z2056,Z3339,Z4134⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1308 18),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3767⟩,⟨Z545,Z1539,Z2678,Z3933⟩,⟨Z786,(R u34 Z1916 34),(R u57 Z2972 57),(R Z4028 u87 87)⟩,⟨Z1025,(R u34 Z2128 34),Z3465,Z4163⟩⟩,⟨⟨(R u103 Z333 103),(R u92 Z1421 92),(R (R Z2378 u78 78) u109 109),Z3840⟩,⟨(R Z589 u28 28),(R u34 (R u1 Z1668 1) 34),(R u117 Z2743 117),(R Z3955 u78 78)⟩,⟨Z812,(R u103 Z1985 103),(R u92 Z3112 92),Z4051⟩,⟨(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3578,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,Z2241,Z3641⟩,⟨(R u65 Z443 65),Z1453,(R Z2486 u128 128),(R Z3896 u78 78)⟩,⟨(R (R Z666 u78 78) u109 109),(R u103 Z1790 103),(R u63 (R u55 Z2824 55) 63),(R Z3982 u87 87)⟩,⟨(R u82 Z902 82),(R u103 Z2041 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4091⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1248 57),Z2268,Z3739⟩,⟨Z524,Z1509,Z2623,Z3917⟩,⟨(R Z774 u95 95),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z4013⟩,⟨(R u18 Z982 18),(R u45 Z2065 45),Z3415,Z4140⟩⟩,⟨⟨Z249,(R u92 (R u82 Z1328 82) 92),(R u45 Z2331 45),Z3799⟩,⟨Z550,(R Z1552 u78 78),Z2682,Z3939⟩,⟨Z790,(R u34 Z1924 34),Z3007,Z4034⟩,⟨(R u117 Z1058 117),(R u98 Z2148 98),Z3491,(R u117 Z1058 117)⟩⟩,⟨⟨(R Z347 u87 87),(R u92 Z1426 92),(R u127 (R u103 Z2416 103) 127),Z3858⟩,⟨(R u92 Z610 92),(R u98 Z1735 98),(R (R u117 Z2749 117) u119 119),Z3961⟩,⟨Z822,(R u103 Z1991 103),(R u127 (R u117 Z3152 117) 127),Z4058⟩,⟨(R u82 Z1115 82),Z2211,Z3593,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1130,(R Z2222 u123 123),Z3614⟩,⟨Z401,(R u92 Z1432 92),Z2435,Z3864⟩,⟨(R u45 Z622 45),(R u98 Z1742 98),(R u117 Z2781 117),Z3966⟩,⟨(R Z827 u78 78),(R (R u103 Z2009 103) u119 119),(R (R Z3198 u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z126 65),Z1205,Z2254,Z3665⟩,⟨(R u65 Z452 65),Z1479,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z724,(R u34 Z1811 34),(R u55 Z2863 55),Z3987⟩,⟨(R u82 Z912 82),(R u103 Z2046 103),Z3325,Z4116⟩⟩,⟨⟨(R u1 Z211 1),Z1273,Z2273,Z3759⟩,⟨Z531,Z1516,(R Z2643 u119 119),(R Z3922 u87 87)⟩,⟨Z779,(R (R Z1875 u39 39) u53 53),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4018 u87 87)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2094,Z3439,Z4149⟩⟩,⟨⟨Z300,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u45 Z2338 45),Z3818⟩,⟨Z557,(R (R Z1630 u31 31) u64 64),Z2697,(R Z3944 u78 78)⟩,⟨Z795,(R u98 Z1942 98),(R Z3016 u121 121),Z4042⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3546,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u55 Z1142 55),Z2228,Z3619⟩,⟨Z405,(R u92 Z1438 92),(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨(R u45 Z631 45),(R Z1769 u39 39),(R u117 Z2788 117),Z3973⟩,⟨(R u18 (R u1 Z840 1) 18),Z2026,Z3220,Z4072⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2258,Z3718⟩,⟨(R (R Z510 u66 66) u78 78),Z1498,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),Z2878,Z3999⟩,⟨Z922,Z2053,Z3333,Z4122⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),(R u45 Z2285 45),Z3763⟩,⟨Z542,Z1530,Z2655,Z3926⟩,⟨Z783,(R u34 Z1906 34),(R u57 Z2966 57),(R Z4025 u87 87)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3460,Z4154⟩⟩,⟨⟨Z328,(R u92 Z1370 92),Z2367,Z3833⟩,⟨Z565,(R (R Z1656 u95 95) u128 128),(R u117 Z2733 117),(R Z3950 u78 78)⟩,⟨Z809,(R u98 Z1949 98),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4048⟩,⟨(R u18 Z1094 18),Z2174,Z3572,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1184,Z2233,Z3635⟩,⟨(R u1 Z414 1),(R u92 Z1444 92),(R Z2482 u128 128),Z3879⟩,⟨(R u45 Z638 45),Z1780,Z2805,Z3979⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2034 u39 39),(R Z3227 u128 128),Z4078⟩⟩,⟨⟨Z185,(R Z1229 u87 87),Z2265,Z3733⟩,⟨Z518,Z1503,Z2594,Z3912⟩,⟨Z755,(R u98 Z1836 98),Z2901,Z4006⟩,⟨(R Z966 u87 87),Z2057,Z3341,Z4135⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1316 82) 92),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3769⟩,⟨Z546,Z1541,Z2679,Z3934⟩,⟨Z787,(R u34 Z1917 34),Z2991,(R Z4030 u87 87)⟩,⟨Z1037,(R u34 Z2135 34),Z3467,Z4164⟩⟩,⟨⟨(R u103 Z335 103),(R u92 Z1423 92),(R (R Z2379 u78 78) u109 109),Z3841⟩,⟨(R Z590 u28 28),(R u34 (R u1 Z1669 1) 34),(R u117 Z2745 117),(R Z3957 u78 78)⟩,⟨Z813,(R u103 Z1986 103),(R u92 Z3113 92),Z4054⟩,⟨(R u82 Z1109 82),(R (R Z2196 u47 47) u59 59),Z3579,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,Z2242,Z3644⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R Z2487 u128 128),Z3897⟩,⟨(R (R Z669 u78 78) u109 109),(R u103 Z1791 103),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3983⟩,⟨(R u82 Z906 82),(R u103 Z2042 103),Z3317,Z4095⟩⟩,⟨⟨(R u1 Z195 1),(R u57 Z1251 57),Z2269,Z3741⟩,⟨Z525,Z1510,Z2624,(R Z3918 u78 78)⟩,⟨(R Z775 u95 95),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z4014⟩,⟨(R u18 Z983 18),(R u57 (R u45 Z2070 45) 57),Z3417,Z4141⟩⟩,⟨⟨(R Z270 u2 2),(R u92 (R u82 Z1329 82) 92),(R u45 Z2332 45),Z3800⟩,⟨Z551,Z1606,Z2690,(R Z3940 u78 78)⟩,⟨Z791,(R u98 Z1932 98),Z3010,Z4035⟩,⟨(R u117 Z1059 117),(R u98 Z2151 98),Z3493,(R u117 Z1059 117)⟩⟩,⟨⟨Z353,(R u92 Z1427 92),(R u127 Z2418 127),Z3859⟩,⟨(R u92 Z611 92),(R u98 Z1736 98),(R (R u117 Z2750 117) u119 119),Z3962⟩,⟨Z823,(R u103 Z1997 103),(R u127 Z3154 127),Z4059⟩,⟨(R u82 Z1119 82),(R Z2217 u123 123),Z3595,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u55 Z1133 55),Z2223,Z3615⟩,⟨Z402,(R u92 Z1433 92),Z2453,Z3866⟩,⟨(R u45 Z627 45),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2782 117),Z3967⟩,⟨(R Z829 u78 78),(R (R u103 Z2010 103) u119 119),(R (R Z3199 u61 61) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z127 65),Z1222,Z2255,Z3670⟩,⟨Z459,(R Z1495 u95 95),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z735,(R u34 Z1812 34),(R u55 Z2865 55),Z3988⟩,⟨(R u82 Z914 82),(R u103 Z2047 103),Z3327,Z4117⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u121 121),Z2274,Z3760⟩,⟨Z532,Z1525,(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨Z780,(R u117 (R u103 Z1881 103) 117),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4019 u87 87)⟩,⟨(R u82 Z1008 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3452,Z4150⟩⟩,⟨⟨Z308,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u45 Z2339 45),Z3820⟩,⟨Z558,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2699,(R Z3945 u78 78)⟩,⟨Z796,(R u98 Z1943 98),Z3071,Z4043⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3553,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u55 Z1145 55),Z2229,Z3620⟩,⟨Z406,(R u92 Z1439 92),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨Z632,(R u103 Z1777 103),Z2793,Z3974⟩,⟨(R u82 (R u65 Z859 65) 82),Z2028,(R Z3224 u128 128),Z4073⟩⟩,⟨⟨Z139,Z1226,Z2259,Z3719⟩,⟨Z512,(R Z1499 u95 95),(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),(R Z2885 u64 64),Z4000⟩,⟨Z935,Z2054,Z3335,Z4123⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3764⟩,⟨Z543,Z1533,Z2656,Z3929⟩,⟨Z784,(R u34 Z1910 34),(R u57 Z2968 57),(R Z4026 u87 87)⟩,⟨(R u82 Z1012 82),Z2117,Z3462,Z4156⟩⟩,⟨⟨(R u103 Z330 103),(R u92 Z1375 92),Z2369,Z3835⟩,⟨Z569,(R u34 (R u1 Z1663 1) 34),(R u117 Z2734 117),(R Z3952 u78 78)⟩,⟨Z810,(R u98 Z1950 98),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4049⟩,⟨(R u18 Z1095 18),(R (R Z2191 u47 47) u59 59),Z3574,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,Z2235,Z3637⟩,⟨(R u1 Z417 1),(R u92 Z1446 92),(R Z2484 u128 128),Z3881⟩,⟨Z656,Z1782,(R u63 (R u55 Z2811 55) 63),Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z2039 103),(R Z3229 u128 128),Z4081⟩⟩,⟨⟨(R Z188 u66 66),(R Z1231 u87 87),Z2266,Z3735⟩,⟨Z519,Z1504,Z2598,Z3914⟩,⟨Z772,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z4009⟩,⟨Z970,Z2063,Z3375,Z4137⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2329,Z3773⟩,⟨Z547,(R Z1547 u78 78),Z2680,Z3936⟩,⟨Z788,(R u34 Z1918 34),Z3003,(R Z4032 u87 87)⟩,⟨(R Z1046 u53 53),(R u34 Z2137 34),Z3488,Z4167⟩⟩,⟨⟨(R u103 Z341 103),(R u92 Z1424 92),(R (R Z2380 u78 78) u109 109),Z3847⟩,⟨(R u92 Z597 92),(R u34 Z1719 34),(R (R u117 Z2747 117) u119 119),(R Z3959 u78 78)⟩,⟨Z820,(R u103 Z1988 103),(R u92 Z3117 92),Z4056⟩,⟨(R u82 Z1113 82),Z2200,Z3589,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1199,Z2250,Z3651⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),Z2488,Z3898⟩,⟨Z681,(R Z1796 u97 97),Z2859,Z3984⟩,⟨(R u82 Z907 82),(R u103 Z2043 103),Z3318,Z4099⟩⟩,⟨⟨(R u1 Z200 1),Z1256,Z2270,Z3745⟩,⟨Z528,Z1512,Z2630,Z3919⟩,⟨(R Z776 u95 95),(R u98 Z1841 98),(R Z2911 u128 128),Z4015⟩,⟨(R u82 Z997 82),(R u57 (R u45 Z2076 45) 57),Z3432,Z4142⟩⟩,⟨⟨Z276,(R u82 Z1332 82),(R u45 Z2333 45),Z3810⟩,⟨Z554,Z1620,Z2691,(R Z3941 u78 78)⟩,⟨Z792,(R u98 Z1936 98),(R Z3012 u121 121),Z4036⟩,⟨(R u117 Z1069 117),(R u98 Z2152 98),Z3495,(R u117 Z1069 117)⟩⟩,⟨⟨Z363,(R u92 Z1428 92),(R u127 (R u103 Z2425 103) 127),Z3860⟩,⟨Z613,(R u98 Z1737 98),(R (R u117 Z2752 117) u119 119),(R Z3963 u87 87)⟩,⟨(R Z824 u78 78),(R (R u103 Z2005 103) u119 119),(R u127 (R u117 Z3165 117) 127),Z4061⟩,⟨(R u82 Z1120 82),(R Z2219 u123 123),Z3596,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
