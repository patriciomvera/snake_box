import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2501412 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 119857237147676) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1433647) (lf 5436465229) (lf 202317119488048)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 47834326425623) (lf 3522841)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 68725987057749) (lf 3195211)) (node (lf 127005338443943) (lf 7047159881) (lf 1892455) (lf 3252619))) (node (node (node (lf 13490135177) (lf 827422) (lf 13490135177) (lf 13490135177)) (lf 96768768655502) (lf 123709085573321) (lf 8389566517)) (node (node (lf 47832447049751) (lf 138552290541646) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 5973401685) (lf 3326245)) (node (lf 18144022470673) (lf 4228309023) (lf 121510733389981) (lf 3490135)) (node (lf 11879653543) (lf 99740291179273090748661770) (lf 7047274569) (lf 3359103))) (node (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716906541208) (lf 1008925627905638600) (lf 3162419)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 6376054863) (lf 3490145)) (node (lf 58827026554891) (lf 7315529805) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 114908697059469) (lf 119858981978166) (lf 114908697059469) (lf 114908697059469)) (lf 7852171315) (lf 16443416787) (lf 3293443)) (node (lf 120409073885339) (lf 102816283967642) (lf 121510733439179) (lf 3440961)) (node (lf 1482921) (lf 118211393167559) (lf 15101206689) (lf 3178861)) (node (lf 7315234859) (lf 44535523139599) (lf 8389500973) (lf 117657945423896)))) (node (node (node (node (lf 1630345) (lf 126454307012636) (lf 1630345) (lf 1630345)) (lf 25841409253391) (lf 53331750412305) (lf 6644457523)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947558) (lf 12617996332616565440534) (lf 3490077)) (node (lf 18144022454287) (lf 139100905971869) (lf 68725987057693) (lf 3457359)) (node (lf 12282355879) (lf 14564335817) (lf 1612345848116297798) (lf 3449251))) (node (node (node (lf 2885804043) (lf 16912449566) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 123709085524113) (lf 7852597337)) (node (node (lf 118209782161559) (lf 15369683030) (lf 118209782161559) (lf 118209782161559)) (lf 466999) (lf 5973401625) (lf 3326247)) (node (lf 2214846489) (lf 4094042145) (lf 139103322218701) (lf 3391835)) (node (lf 11879653513) (lf 129207314784459) (lf 860201) (lf 3473791))) (node (node (node (lf 43433863536651) (lf 117659421818926) (lf 43433863536651) (lf 43433863536651)) (lf 3959857203) (lf 14631485651) (lf 16980484285)) (node (node (lf 17044376608787) (lf 15436914790) (lf 17044376608787) (lf 17044376608787)) (lf 33539064422427) (lf 1794139) (lf 3359031)) (node (lf 88521223381137) (lf 1745101) (lf 53332555800657) (lf 3260771)) (node (lf 90068884532266470469812234) (lf 14832738507) (lf 129758144512202) (lf 15369109520))) (node (node (node (lf 114910844690577) (lf 126456051843126) (lf 114910844690577) (lf 114910844690577)) (lf 4094074901) (lf 14564368533) (lf 3449251)) (node (lf 1286173) (lf 4094124061) (lf 120960977617098) (lf 3547567)) (node (lf 1876149) (lf 14430052551) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 7315365933) (lf 12322848423588720623686) (lf 130307900154029) (lf 15369175064)))) (node (node (node (node (lf 1368215) (lf 11677319198) (lf 1368215) (lf 1368215)) (lf 97318524510375) (lf 5436448785) (lf 203416228479026)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 118211661586583) (lf 3490079)) (node (lf 52229017165839) (lf 516155) (lf 105181121531399715324264476) (lf 3342673)) (node (lf 1384489) (lf 8560262142083443769480) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 5033517067) (lf 13825064995) (lf 5033517067) (lf 5033517067)) (lf 401449) (lf 50033618231379) (lf 206715971502168)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 466997) (lf 103971162662587912732344344) (lf 3309867)) (node (lf 6509830175) (lf 1441185969645944864) (lf 139103053652125) (lf 3178845)) (node (lf 15637749897) (lf 128657491853515) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 11745239183) (lf 15369355310) (lf 11745239183) (lf 11745239183)) (lf 3959840787) (lf 5704933397) (lf 25636356158)) (node (node (lf 50031738724379) (lf 16913309820) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455803985946) (lf 51133398278171) (lf 3522871)) (node (lf 123156108116120) (lf 1630279) (lf 12986944728738600517664) (lf 3408231)) (node (lf 129205167055019) (lf 15906513101) (lf 1062978719843958954) (lf 85772107743256))) (node (node (node (lf 7674638256168252850316) (lf 113262180548666) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 1761367) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 1810525) (lf 3260741)) (node (lf 56628003282983) (lf 15503843527) (lf 827491) (lf 3482023)) (node (lf 15906218155) (lf 114912858300615) (lf 1135037413527748780) (lf 10469228572)))) (node (node (node (node (lf 10268844169) (lf 13825064990) (lf 10268844169) (lf 10268844169)) (lf 792729753094504590) (lf 6510223377) (lf 958517)) (node (node (lf 47832447000599) (lf 13825253454) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135830) (lf 118761685827734) (lf 3195173)) (node (lf 86441664369572614550765582) (lf 4228341815) (lf 123709890977949) (lf 3342675)) (node (lf 3288670217) (lf 50033081278475) (lf 127558852591782) (lf 3416479))) (node (node (node (lf 112161730035853) (lf 1876003) (lf 112161730035853) (lf 112161730035853)) (lf 97318457409704) (lf 50033618214931) (lf 2072701)) (node (node (lf 119309428007061) (lf 128657491050586) (lf 119309428007061) (lf 119309428007061)) (lf 3825541145) (lf 123709622509721) (lf 3440943)) (node (lf 2214830097) (lf 614467) (lf 6510338079) (lf 3318163)) (node (lf 58827026571307) (lf 6241755211) (lf 58830516477995) (lf 100065222246416))) (node (node (node (lf 113261375783055) (lf 102266795671606) (lf 113261375783055) (lf 113261375783055)) (lf 12483723443) (lf 7852499029) (lf 3187075)) (node (lf 50029859659787) (lf 846779546229620890) (lf 12765570287955625001034) (lf 3277117)) (node (lf 811043) (lf 56630687948871) (lf 15101305049) (lf 3391851)) (node (lf 1417261) (lf 8707854109071898132620) (lf 7315742797) (lf 100065759117336))) (node (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 52232775721031) (lf 3490065)) (node (lf 121506572181645) (lf 8389107757) (lf 53332555816989) (lf 3211591)) (node (lf 10847144907794660253730) (lf 5973286983) (lf 1876195) (lf 3391859)) (node (lf 12684992653) (lf 114363102445710) (lf 7047094321) (lf 102265050841116))))) (node (node (node (node (node (lf 1171593) (lf 123155772080156) (lf 1171593) (lf 1171593)) (lf 26941189349415) (lf 53331750412361) (lf 7852548179)) (node (node (lf 5570453523) (lf 13825065027) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 12617996333166656897094) (lf 3244315)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 53332555767837) (lf 3244363)) (node (lf 12282306727) (lf 14027399367) (lf 57731273482311) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 1875998) (lf 92919001391241) (lf 92919001391241)) (lf 96218677297294) (lf 114912858284177) (lf 7852433461)) (node (node (lf 10256777044238889312274) (lf 119861129461846) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 3825655861) (lf 53332287348809) (lf 3162407)) (node (lf 2214846493) (lf 4228243487) (lf 139103053766813) (lf 3539287)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 7047274569) (lf 3383707))) (node (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 119861130461395) (lf 1711436585663037500)) (node (node (lf 7969822190145161576584) (lf 128657893703776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 1008925627905638552) (lf 3277107)) (node (lf 6509830169) (lf 1679561) (lf 6376054815) (lf 3514795)) (node (lf 58827831861259) (lf 5436448781) (lf 130307900334283) (lf 119856431841296))) (node (node (node (lf 97316510998665) (lf 123157516910646) (lf 97316510998665) (lf 97316510998665)) (lf 4094107701) (lf 14295916693) (lf 3326211)) (node (lf 12483526811) (lf 1548349) (lf 121510733439131) (lf 3473729)) (node (lf 1876137) (lf 127007486189767) (lf 1013430876934635680) (lf 3244397)) (node (lf 4094042157) (lf 52232238784583) (lf 110016824868412175078228012) (lf 119856968712216)))) (node (node (node (node (lf 1237135) (lf 128653330300956) (lf 1237135) (lf 1237135)) (lf 11142112670088899674150) (lf 5436465169) (lf 203417436569682)) (node (node (lf 117108525703317) (lf 1876035) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835947542) (lf 119311441748167) (lf 3359007)) (node (lf 52229017165851) (lf 139100905906333) (lf 68725718556701) (lf 3490127)) (node (lf 127005875364007) (lf 15638077641) (lf 1612345848116297766) (lf 3473785))) (node (node (node (lf 5033287691) (lf 11677319203) (lf 5033287691) (lf 5033287691)) (lf 401455) (lf 941365585509941392) (lf 7852597305)) (node (node (lf 14429905047) (lf 126458199326806) (lf 14429905047) (lf 14429905047)) (lf 3825655849) (lf 6510288981) (lf 3162411)) (node (lf 53328528793625) (lf 3825606689) (lf 123709890863261) (lf 3440987)) (node (lf 15637815465) (lf 129207314800843) (lf 128108541542600) (lf 3506559))) (node (node (node (lf 43433863667727) (lf 119858445107246) (lf 43433863667727) (lf 43433863667727)) (lf 32439284424723) (lf 1744981) (lf 16980353213)) (node (node (lf 17044376608779) (lf 15704342629) (lf 17044376608779) (lf 17044376608779)) (lf 32439015923739) (lf 52233044189267) (lf 3408183)) (node (lf 123705863938201) (lf 1876173) (lf 53332555800609) (lf 3309923)) (node (lf 102816082665643) (lf 15906480331) (lf 129758144512170) (lf 126453501706256))) (node (node (node (lf 6493974569610265067656) (lf 128655075131446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852236853) (lf 14832803989) (lf 3482023)) (node (lf 51131384569877) (lf 8389107771) (lf 120960977617050) (lf 3178821)) (node (lf 125356406571176) (lf 15503794375) (lf 15436906723) (lf 3408241)) (node (lf 11879686315) (lf 12322848423588720623630) (lf 1135037413930598604) (lf 126454038577176)))) (node (node (node (node (lf 1630359) (lf 12214255646) (lf 1630359) (lf 1630359)) (lf 97318524510351) (lf 6510223433) (lf 2007157)) (node (node (lf 17044108140563) (lf 117661569302606) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 118761685926086) (lf 3522847)) (node (lf 17044242358287) (lf 516151) (lf 123709890978005) (lf 3162451)) (node (lf 3288670247) (lf 1663051) (lf 127558852821190) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 401425) (lf 5839167571) (lf 206715971502136)) (node (node (lf 84628054252200188107210760) (lf 14630559834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825541145) (lf 123709622509781) (lf 3326251)) (node (lf 18143888220177) (lf 1441185969377509408) (lf 6510338139) (lf 3244381)) (node (lf 8560118009301034123400) (lf 128657491869899) (lf 59930565173323) (lf 9663922192))) (node (node (node (lf 13892722831) (lf 126455514972206) (lf 13892722831) (lf 13892722831)) (lf 92484965266054652776169490) (lf 6241853525) (lf 2072801)) (node (node (lf 32437673615379) (lf 128658296356966) (lf 32437673615379) (lf 32437673615379)) (lf 11584834533905444192282) (lf 51133398212635) (lf 3359035)) (node (lf 319523) (lf 47834058006599) (lf 12986944728738600452128) (lf 3424615)) (node (lf 102266259734699) (lf 14027432077) (lf 129207784521898) (lf 10200793112))) (node (node (node (lf 7674638256168252850312) (lf 117660227125306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170901) (lf 52232775721043) (lf 3211535)) (node (lf 103914386186389) (lf 4094074909) (lf 53332555817045) (lf 3293509)) (node (lf 56628540153895) (lf 15503909063) (lf 860261) (lf 3506545)) (node (lf 12685025453) (lf 114363102478534) (lf 7315726417) (lf 10469269532)))) (node (node (node (node (lf 11342585993) (lf 14362001438) (lf 11342585993) (lf 11342585993)) (lf 96768768688294) (lf 101553310987325458780586000) (lf 8389566549)) (node (node (lf 30238650327059) (lf 15369617486) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 118211594469526) (lf 3227941)) (node (lf 86441664369572064459407374) (lf 4228341807) (lf 139103053766869) (lf 3359063)) (node (lf 7046832169) (lf 58829174300683) (lf 127008761233574) (lf 3441021))) (node (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 97318457409680) (lf 5839151123) (lf 68727329366109)) (node (node (lf 6789122479188201341064) (lf 138553095848026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 119311441666201) (lf 3457327)) (node (lf 53328528777233) (lf 680003) (lf 6376087639) (lf 3375457)) (node (lf 58827831877675) (lf 7315497035) (lf 1630362445917470794) (lf 102264245534736))) (node (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 6241820693) (lf 3195139)) (node (lf 50031738740763) (lf 103366643826858) (lf 12765570287955625000986) (lf 3350935)) (node (lf 368681) (lf 12027664488512367419458) (lf 15101305041) (lf 3441003)) (node (lf 3288703019) (lf 1695823) (lf 7315742765) (lf 102264782405656))) (node (node (node (lf 3422740499) (lf 15369453626) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 52232775720983) (lf 3178773)) (node (lf 121508719730837) (lf 8389107741) (lf 68725718605909) (lf 3293511)) (node (lf 10847144912192706764834) (lf 7047028807) (lf 1908965) (lf 3424627)) (node (lf 15906349229) (lf 113813011087502) (lf 202317388120144) (lf 10469531676))))) (node (node (node (node (node (lf 1237129) (lf 10469810204) (lf 1237129) (lf 1237129)) (lf 26941189349391) (lf 5436465225) (lf 7852548147)) (node (node (lf 46732801122323) (lf 14362001475) (lf 46732801122323) (lf 46732801122323)) (lf 31339772796951) (lf 12617996333166656897046) (lf 3277083)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 68725987057741) (lf 3342667)) (node (lf 127005875314855) (lf 14564270279) (lf 57731273482279) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 15435874334) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 123709085573265) (lf 138554908639412)) (node (node (lf 12282175639) (lf 123159664394326) (lf 12282175639) (lf 12282175639)) (lf 3825655849) (lf 6510288983) (lf 3211559)) (node (lf 53328528793629) (lf 4094107697) (lf 139103322218709) (lf 3342681)) (node (lf 15637749927) (lf 120410416455883) (lf 7047274537) (lf 3408255))) (node (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (lf 3691421747) (lf 14363033811) (lf 1711436585662906428)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 1008925627905540248) (lf 3309875)) (node (lf 6509830161) (lf 1745097) (lf 6375989279) (lf 3539297)) (node (lf 90067113590792198824411146) (lf 7315628109) (lf 130307900137643) (lf 123154966773776))) (node (node (node (lf 114908697043081) (lf 12214640694) (lf 114908697043081) (lf 114908697043081)) (lf 3825639445) (lf 14832836821) (lf 3350935)) (node (lf 14631010459) (lf 4094124085) (lf 121510733373595) (lf 3506497)) (node (lf 1482925) (lf 13893181639) (lf 1859683) (lf 3342701)) (node (lf 3288702989) (lf 44535523106831) (lf 139104127639757) (lf 123155503644696)))) (node (node (node (node (lf 1368207) (lf 138548935098396) (lf 1368207) (lf 1368207)) (lf 11142112670088899674126) (lf 6510223437) (lf 203417436569650)) (node (node (lf 116560313385109) (lf 15435874371) (lf 116560313385109) (lf 116560313385109)) (lf 11437260579666835849238) (lf 119311441748119) (lf 3408159)) (node (lf 18144022421519) (lf 1135011022429913260) (lf 105180088500219139439820828) (lf 3244369)) (node (lf 15503581351) (lf 15638143177) (lf 1612345848116068390) (lf 3506553))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 3288719377) (lf 1008921229187940496) (lf 7852466233)) (node (node (lf 117659959230615) (lf 128657222615126) (lf 117659959230615) (lf 117659959230615)) (lf 3825655833) (lf 6510288969) (lf 3195179)) (node (lf 2214846481) (lf 1441185969646010416) (lf 139103322218653) (lf 3490139)) (node (lf 12416524425) (lf 119860593524939) (lf 128108541542568) (lf 3539327))) (node (node (node (lf 9961593097067841052682) (lf 123156980039726) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 3959873587) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 32437673631771) (lf 15705350250) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455804051498) (lf 52233044189259) (lf 3424567)) (node (lf 123705863938193) (lf 1876181) (lf 53332287299617) (lf 3342691)) (node (lf 129204361732267) (lf 13758980237) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568025198314593337364) (lf 16443416725) (lf 3514795)) (node (lf 85835946946058649289785356) (lf 68723570860085) (lf 120960977551514) (lf 3195205)) (node (lf 1368103) (lf 127008023109831) (lf 15705342179) (lf 3441009)) (node (lf 12684992683) (lf 12322848423588720590862) (lf 1135037413930598572) (lf 128653061865496)))) (node (node (node (node (lf 1630375) (lf 12482723870) (lf 1630375) (lf 1630375)) (lf 97318524477583) (lf 53331750363153) (lf 1024117)) (node (node (lf 30238650343447) (lf 119860592590926) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 118761685926038) (lf 3293473)) (node (lf 86441664369572614550798358) (lf 516143) (lf 123709890977997) (lf 3277139)) (node (lf 3825541159) (lf 50033081294923) (lf 127558852821158) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 14630469667) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526737) (lf 6107603027) (lf 206715971371064)) (node (node (lf 101715094462613) (lf 15369715802) (lf 101715094462613) (lf 101715094462613)) (lf 466985) (lf 119311441764505) (lf 3359023)) (node (lf 2214830105) (lf 1441184869865881632) (lf 6510338135) (lf 3277149)) (node (lf 1400875) (lf 1679437) (lf 59930565173291) (lf 9663963152))) (node (node (node (lf 113811198713999) (lf 128654538260526) (lf 113811198713999) (lf 113811198713999)) (lf 102816619602099) (lf 7852466261) (lf 2064608)) (node (node (lf 50029859659795) (lf 138553901154406) (lf 50029859659795) (lf 50029859659795)) (lf 103916399583387) (lf 52232909905995) (lf 3391803)) (node (lf 352291) (lf 56630151028807) (lf 12986944728738332016672) (lf 3457383)) (node (lf 128654538801323) (lf 15906611405) (lf 1941613) (lf 10200834072))) (node (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 48934106587207) (lf 3244303)) (node (lf 121506572230805) (lf 8389107765) (lf 53332555817037) (lf 3342661)) (node (lf 56628540203047) (lf 1646665) (lf 893029) (lf 3539313)) (node (lf 11879686285) (lf 936862535504150670) (lf 7315726385) (lf 95667980976156)))) (node (node (node (node (lf 13490069641) (lf 14630469662) (lf 13490069641) (lf 13490069641)) (lf 792729753094504590) (lf 123709085573325) (lf 8389566517)) (node (node (lf 47830836371475) (lf 126457662455886) (lf 47830836371475) (lf 47830836371475)) (lf 101167352037526) (lf 1777753) (lf 3260709)) (node (lf 1318945) (lf 4228341791) (lf 121510733455517) (lf 3408215)) (node (lf 3825541129) (lf 58829979607051) (lf 1908841) (lf 3473789))) (node (node (node (lf 17043571204107) (lf 15704342563) (lf 17043571204107) (lf 17043571204107)) (lf 97318457376912) (lf 6107586579) (lf 68727329366077)) (node (node (lf 7969714099905612644488) (lf 15033213024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 123709622493337) (lf 3506479)) (node (lf 6509830173) (lf 811075) (lf 6376087631) (lf 3408225)) (node (lf 32438747488267) (lf 5167996941) (lf 1630362445917470762) (lf 9664225296))) (node (node (node (lf 44532435656719) (lf 113261912113206) (lf 44532435656719) (lf 44532435656719)) (lf 3825639475) (lf 14564368595) (lf 3227907)) (node (lf 85232590831888008332066826) (lf 103366643826842) (lf 12765570287955624935450) (lf 3375425)) (node (lf 10773348927599370633250) (lf 12027736546106405347394) (lf 15101272273) (lf 3457387)) (node (lf 4094009387) (lf 44535523139655) (lf 68726792478765) (lf 10201096216))) (node (node (node (lf 5570224147) (lf 126456320278586) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 52232641470535) (lf 3211543)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 68725718605901) (lf 3342663)) (node (lf 100617059377319) (lf 5973352521) (lf 1941733) (lf 3473779)) (node (lf 15906218125) (lf 1712209) (lf 202317388120112) (lf 113260167282716))))) (node (node (node (node (node (lf 1368201) (lf 15369207836) (lf 1368201) (lf 1368201)) (lf 26941189316623) (lf 6510223439) (lf 7852417075)) (node (node (lf 10182981059645284720658) (lf 14630469699) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772698647) (lf 12617996333166656798742) (lf 3375389)) (node (lf 18144022454295) (lf 139100906021021) (lf 53332555702301) (lf 3359055)) (node (lf 15503532199) (lf 13490512009) (lf 56631493189671) (lf 3424633))) (node (node (node (lf 1812062219) (lf 15704342558) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 123709085556881) (lf 134705476960436)) (node (node (lf 14429659287) (lf 14362124374) (lf 14429659287) (lf 14429659287)) (lf 3825655833) (lf 5973401673) (lf 3309863)) (node (lf 18144022437905) (lf 4094107681) (lf 123709890928797) (lf 3359067)) (node (lf 12416589993) (lf 129206509478091) (lf 860233) (lf 3441023))) (node (node (node (lf 43432789794827) (lf 113261375242286) (lf 43432789794827) (lf 43432789794827)) (lf 32439150206995) (lf 14631469267) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 15435874405) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 1008925627771322520) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 1876169) (lf 1843297) (lf 3162467)) (node (lf 90068884478223274941366282) (lf 14027432139) (lf 129207851638955) (lf 9664503824))) (node (node (node (lf 114910844559501) (lf 15369420854) (lf 114910844559501) (lf 114910844559501)) (lf 7852204085) (lf 16443449557) (lf 3416479)) (node (lf 14631256219) (lf 4094124077) (lf 120410684874907) (lf 3522881)) (node (lf 1876141) (lf 127008023060679) (lf 7181492323) (lf 3285391)) (node (lf 7315267629) (lf 43435743043599) (lf 139104127639725) (lf 10201374744)))) (node (node (node (node (lf 1630351) (lf 286750) (lf 1630351) (lf 1630351)) (lf 11142112670088899641358) (lf 53331750395921) (lf 203417436438578)) (node (node (lf 116560313417877) (lf 15704342595) (lf 116560313417877) (lf 116560313417877)) (lf 11437260579116744491030) (lf 119311441649815) (lf 3440927)) (node (lf 52229017165847) (lf 1135011022027194524) (lf 105181121517887267174711324) (lf 3293521)) (node (lf 15503646887) (lf 15638012041) (lf 1612345298024710182) (lf 3539321))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 401453) (lf 1728595) (lf 7047159865)) (node (node (lf 48930482233367) (lf 138552827412566) (lf 48930482233367) (lf 48930482233367)) (lf 3825639449) (lf 6510288921) (lf 3244331)) (node (lf 53328528793617) (lf 1441185969646010400) (lf 139103053717661) (lf 3539291)) (node (lf 15637881001) (lf 128656686547147) (lf 128108407095464) (lf 83572547584016))) (node (node (node (lf 9961593105863934074890) (lf 11677769774) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 3691405331) (lf 6241820755) (lf 778303)) (node (node (lf 50029859676187) (lf 16912449637) (lf 50029859676187) (lf 50029859676187)) (lf 11584834534455804051482) (lf 51133398278219) (lf 3506487)) (node (lf 123705863905425) (lf 125358554317000) (lf 12986944728738600517712) (lf 3359079)) (node (lf 129205167038635) (lf 14832771277) (lf 129758144315562) (lf 138548129792016))) (node (node (node (lf 7674638247921714299016) (lf 12482797626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 9003002018649834406036) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 120410617757850) (lf 3227973)) (node (lf 30239724216359) (lf 14430101703) (lf 1876069) (lf 3457393)) (node (lf 11611234445) (lf 12322848423038629232654) (lf 1067481769849749676) (lf 138548666662936)))) (node (node (node (node (lf 891803995751956616) (lf 548894) (lf 891803995751956616) (lf 891803995751956616)) (lf 96218744414351) (lf 5436416017) (lf 958549)) (node (node (lf 47830836387863) (lf 123159127523406) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135846) (lf 972895731106496662) (lf 3178789)) (node (lf 86441664369572614550798350) (lf 516127) (lf 139103322218715) (lf 3293523)) (node (lf 3825606697) (lf 58829979639883) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 112161729937549) (lf 15033172003) (lf 112161729937549) (lf 112161729937549)) (lf 97318524493969) (lf 6107619411) (lf 206715166064696)) (node (node (lf 119307280490633) (lf 126458467762266) (lf 119307280490633) (lf 119307280490633)) (lf 466969) (lf 123709622509769) (lf 3408175)) (node (lf 53328528777241) (lf 581699) (lf 6510338127) (lf 3342685)) (node (lf 32438747504683) (lf 5436448843) (lf 59930564976683) (lf 95667175669776))) (node (node (node (lf 13892968591) (lf 138550143057966) (lf 13892968591) (lf 13892968591)) (lf 12215287987) (lf 5973385237) (lf 3162371)) (node (node (lf 32437673615371) (lf 138554169589866) (lf 32437673615371) (lf 32437673615371)) (lf 102816351084699) (lf 50033349713947) (lf 3522875)) (node (lf 417827) (lf 56630687899719) (lf 12986944727638820388896) (lf 3359083)) (node (lf 128655344107691) (lf 15906480269) (lf 8389501035) (lf 95667712540696))) (node (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 48934106587159) (lf 3293455)) (node (lf 121506572230797) (lf 4094009373) (lf 68725987057755) (lf 3162439)) (node (lf 10846928735012546469922) (lf 5436416071) (lf 958565) (lf 3359091)) (node (lf 15906250925) (lf 114363102478478) (lf 7315529777) (lf 100066027552796)))) (node (node (node (node (lf 11342651529) (lf 15033171998) (lf 11342651529) (lf 11342651529)) (lf 96768768688270) (lf 114912858316945) (lf 8389566549)) (node (node (lf 47832446984211) (lf 128656685744206) (lf 47832446984211) (lf 47832446984211)) (lf 100617260679318) (lf 53332287348821) (lf 3309861)) (node (lf 18144022470681) (lf 4228309039) (lf 139103053766861) (lf 3424599)) (node (lf 7046897705) (lf 99739700883462732043010058) (lf 860263) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 16912449571) (lf 25840603766799) (lf 25840603766799)) (lf 97318323159184) (lf 102157552558725185994768402) (lf 68726792364093)) (node (node (lf 7969822190145161576596) (lf 15369764960) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717040857256) (lf 123709622395033) (lf 3522863)) (node (lf 2214797329) (lf 630857) (lf 6376087583) (lf 3440993)) (node (lf 58827831894059) (lf 6241787981) (lf 1630362445917274154) (lf 113259361976336))) (node (node (node (lf 82209907429036952849055752) (lf 117659958689846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094074931) (lf 14832804051) (lf 3260675)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 12765570287405265141786) (lf 3408193)) (node (lf 1417385) (lf 12027736550504451858498) (lf 15101272225) (lf 3539307)) (node (lf 3020251149) (lf 52232238784587) (lf 8389501005) (lf 113259898847256))) (node (node (node (lf 3422773267) (lf 128655343566906) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 52232641470487) (lf 3490073)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 68725718605853) (lf 3162443)) (node (lf 11745435815) (lf 7047094345) (lf 2007269) (lf 3539315)) (node (lf 8707709976289488486540) (lf 53331750412365) (lf 202317387923504) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23663e2822d1099 0x1eda46dc5750bc5 0xfa246ec2330456 0x162a46fc4070a6e) (w 0xd3a470c15302b2 0xff41fb48e38712 0xfec1c183f691cb 0x23a646e860091cf)) (q (w 0x1d3a475c03f0419 0x1e8c34548ed8f46 0x2302477c6dd0d17 0x12bc3f548f18b3e) (w 0x23d63d186dc91e7 0x23de18b80db0229 0x15447cc41f07ed 0x1b9e33786e691f7))) (q (q (w 0x23cc46048fd8666 0xccc33686e491e7 0x31c16e46e58d22 0x24063c4878691ff) (w 0x1e243b649038dc2 0x241e30089058f0e 0x21da484c2330665 0x12ec1a7490b81b6)) (q (w 0x1ad63d186b4921b 0xc4c420490f8f06 0x1e2439f4911862a 0x1e1e2aa873f8f0e) (w 0x244e09885390aa9 0x21f248ac59f0c61 0x194248bc8b701b6 0x1e0a48cc6710f42)))) (q (q (q (w 0x1e8c39d491b8f46 0x247e3d187a0923b 0x1554490c6510e76 0x249647687829247) (w 0x249e2cf89150b12 0x1eca494c7a30da5 0x240c199492b8832 0x19ac3aa492d8c6a)) (q (w 0x1e0a498c58f125f 0x24ce328891f923e 0x1b2249ac7830c65 0xeac274491b9236) (w 0x24e60d285ae926f 0x238a49dc00b07f1 0x24fe1fc893d878e 0x1e844a0c7a30ed1))) (q (q (w 0x107c211834e9287 0x251e3378692928b 0x1d8a4a4c1b50b95 0x178c34d894b8f02) (w 0x178c4a586ee929b 0x1d0c33c45e38682 0x252e0e882228cf3 0x24524a7c1750415)) (q (w 0x62414e4907920e 0x1da24a9c0a512a3 0x8ac19949558d6a 0x25663d5865092af) (w 0x1a4c328866f0f59 0x256e1a883fa8d27 0x20024aec3510905 0x20524afc32f05d2))))) (q (q (q (q (w 0x12624b0c81103a2 0x36c08b4963814e 0x24fe49f83fa92cb 0x23a24b3c1af052d) (w 0x14e440e48e98b3e 0x14fc40f49698a66 0x8324b4c9691162 0x204440a896b837e)) (q (w 0x4c409687c492db 0xc54188884292df 0x21dc252892292e3 0x18bc300497390e6) (w 0x1da4199855512eb 0x16624bbc6dd0e76 0x10941fc4979831a 0x1b063c886c092f7))) (q (q (w 0xcb24bec2a90511 0xbb4321497f85d6 0x16a42fe49818c42 0xe2424c4227844e) (w 0x25043a749838706 0x18dc48285fc8e9f 0x261e2eb859f130b 0x1b7247fc2e311fd)) (q (w 0x117449e49899252 0x26363c086ee9317 0x143628683410e66 0x1fba4c7c18b0b29) (w 0x1e6439e49918ca6 0x19c43ca473d8f2e 0x265615e80ba9327 0x1d024cbc3110661)))) (q (q (q (w 0x1dc438449998e86 0x1c2e3a1870a8e13 0x19a436646bd8d7a 0x1e5c3cc86de8cd3) (w 0x20724cdc3310d9b 0x1e8c393499d8a76 0x1b563cc86d48e4f 0x1bd24cfc7270f29)) (q (w 0x268635083410cca 0xfca4d1c421069d 0x194c41449a586da 0x268e28a89a2934f) (w 0xd3a4d4c7a70ca1 0x13b2294c5290a4a 0x24324d5c51f074a 0x19ac35d490d896a))) (q (q (w 0x26be20e834e935b 0x26c64148543115d 0x26ce40c85431125 0x26cc2a285411035) (w 0x26d63d186c89367 0x1b724dbc9030c69 0x15d42dd49b9936a 0x1e2438f49bb8ae2)) (q (w 0x26fe3d1871a937b 0x1ea2347c6690d1d 0x194435d89c18ee2 0x19bc35f46bb841e) (w 0x270e154885e8d7f 0xd3a4e2c18b053d 0x129442f49c78a3e 0x26fc39d49c990c6)))))) (q (q (q (q (q (w 0x27363cc87969397 0xb3a348c66d0d21 0x1b4e36e86710da6 0x218a38dc8f50e35) (w 0x194c43649cf8552 0x274e454816a93a3 0x5aa4eac6eb0681 0x199435049d791a2)) (q (w 0x99437a866582ba 0x1de430742658682 0x19b44ac46a18cce 0x276618988128cdb) (w 0x276e2a18535103d 0x21ca4eec9210aa5 0x173a29ac8770a6a 0x25340ae49df83a2))) (q (q (w 0x278636a86ca929b 0xb724f1c24d059d 0x1e8c38349e58482 0x1ca24f4c73b13cf) (w 0x1c7638e89eb8f32 0x9f423580fb011d 0x20442a1884881f7 0x208c2a188a888d7)) (q (w 0x211c2a2881093db 0x26764ce881a93df 0x26742a1853f1145 0x27c60c58598933b) (w 0x22da4f9c18b0445 0xba440649f5886e 0x23d43d049f785d6 0xbec47ac6510662)))) (q (q (q (w 0x1fd417d885693f3 0xc5c18a881093f7 0x27fe2cf858c93fb 0x280618b86e50231) (w 0x276c45285391035 0x230429c882493b7 0x28162b388269407 0x14e4503c5671185)) (q (w 0x9cc0474a09940a 0x208c29c88be9417 0x283e29080fe941b 0x4623d5c7430f55) (w 0x19ac3b74a118d26 0x212250ac6011427 0xf442f84a17894a 0xd242164a198afa))) (q (q (w 0x1e8c3ab4a1b868a 0xfe250fc783143b 0x8a41994a2186e2 0x1dee3c4877a9447) (w 0x1d5a512c3c70761 0x287c3194a279282 0x28ae3d187769453 0xdbc1fc4a2d8dba)) (q (w 0x57c0b282be945f 0x13bc1e483ae9463 0x18543224a3389d6 0x28de1b78016946b) (w 0x22da51cc6cd065d 0x1da251dc86102ea 0x1e643654a3d9456 0x264c3bb4a3f8ef2))))) (q (q (q (q (w 0x155e39f85569327 0x18da520c1af0721 0xff41fc4a438f06 0x9bc13b82dc948b) (w 0x29264e68784948f 0xcba525c6330c82 0x1e4432b46d38da6 0x5740008697149b)) (q (w 0x29460dc81c1149f 0x18d2529c6170c69 0x1e643bc4a55895e 0x2966515878294af) (w 0x28fc1454a5b8c1a 0xa2a52ec64f0c1a 0x1e0c365863508f6 0x1ddc3bc86710cce))) (q (q (w 0x246c31a447b8c9e 0x183c23f84730516 0x1d4223dc64f08f6 0x20a223fc7790f32) (w 0x90414a46678c2a 0x23bcc16d0ea3 0x16f232bc6590cae 0x1daa32cc6710eae)) (q (w 0x4c1fc4757939a 0x298630a860e94bf 0x246e146891b0c6d 0x1ada531c1eb03ad) (w 0x93414546b78f32 0x1b7433886c914cb 0xaa442046c9865e 0x193c12682d294cf)))) (q (q (q (w 0x19be33786d694d3 0x12bc2ab82ad14a9 0x15ae2bc856a8aaf 0x11ea36bc3ab07f5) (w 0x29ae1268a558c2a 0x1802536c2a90665 0x18da537c419045a 0x25043834a718b3e)) (q (w 0x1b8a4a0c6010e0f 0x14e440c466b8cd6 0x151440f4a738a6e 0xeac539ca73112e) (w 0x6d41114a7592d2 0x29e60e8821e94ef 0x1f92335c66b0edd 0x204a3b7c7d30a72))) (q (q (w 0x184253dc8630a72 0x146c4e34a7d849a 0x20424e3c4e90a37 0x209a53fc84d0a72) (w 0x1d72540c8c30a72 0x7cc10f475d8ee2 0x9d4313477183da 0x2a163cc87589507)) (q (w 0xb32543c4610889 0x25541064a898cde 0x29be1168a6f12ab 0x170410686b70eb1) (w 0x1e4438946b78c9e 0xd0421f86eb0e27 0x1bfe3c886fe8eb3 0x2a2e1a0839f0dd6))))))) (q (q (q (q (q (q (w 0x268a546c6151141 0xeac27749a38a26 0x24263278908951f 0x1262548c5d70c8d) (w 0x2a5625b8a9386c2 0x1d4a54bc5d70bfd 0xdb41fd47538f12 0x2a6e28a84ec9533)) (q (w 0x13a254ec515069d 0x5424d4a9f8a2a 0x11941a74aa18022 0x2a8e1e78983092a) (w 0x2a96006801507e9 0x8fa553c0150931 0x12cc24c4aa982ca 0x262e4c584989557))) (q (q (w 0x2ab625984b7069d 0xa7a557c36f0935 0x29643074ab18482 0x182a559c6150c6a) (w 0xd3a338c6710eee 0x144c54e477788be 0x2ad62548634953b 0x57c11d4ab78c2a)) (q (w 0x2784145423b847a 0x27861f88492847b 0x163255cc45f088d 0x16fa2c6c6010e9e) (w 0x10844d7474f8eba 0x25564aa85fe935f 0x193c534824d0479 0x452686ea847b)))) (q (q (q (w 0x92c52746eb8682 0x26840ae424b8486 0x293622e84449343 0x29a6424853b1095) (w 0x1dca55dc4190aa9 0xea427647738e86 0x24344b14abd8a3e 0x2b061d583f2957f)) (q (w 0x2104561c03f0f71 0x150c04b8114958b 0x16462c8856a958f 0x18d2564c7990d19) (w 0x185448fc651123e 0x248649085509597 0x1364566c9eb0f49 0xe643754acf8ca2))) (q (q (w 0xe0c2cc4ad1872a 0xebc2744ad38716 0x2b5e17d832e95ab 0x18424dbc9b7065d) (w 0x16ea165c5c10596 0x2b243944ad98bae 0xd044c6870c9593 0x11342a6898d8836)) (q (w 0x12f41a74adb86fa 0x33c26e4add897e 0x33408a4adf872e 0x1e1c31b4ae1863a) (w 0xeb23c3c59f095e 0x1f42571c34f0882 0x1c2090c7af0242 0x126a572c0750006))))) (q (q (q (q (w 0x13dc26e4ae786da 0x2bae329830e95d3 0xcca576c7a50ca1 0x120c11586010c5e) (w 0xfdc1fd83fd06a2 0x1ca438f84df0726 0x1e643c486dd0ed2 0x1e843d287a70f46)) (q (w 0x10dc08b803b0ca2 0xc5c3498317018e 0x19b6336872c8e3f 0x22c394c0090179) (w 0x1fd44d7855d0ac2 0xe4c27f83f707f6 0x24433684df09b6 0x2b1c08a803b0fae))) (q (q (w 0x194c42b8693022e 0x10dc38f8851109a 0xcca336c317018e 0x158c36e842511ba) (w 0x2b2c3d0849d0f46 0x1b6c38246938ca2 0x1c7e00083a10cc6 0xe9c2f2c5e50b91)) (q (w 0x1d063b987408f13 0x17ea3b9c3a511f1 0xb7a3d1c5a10826 0x101c2fd47a785c6) (w 0x2bbe2018554958f 0x1c82578c12b0fad 0x24823d5c6510f56 0xaf414e4af38a12)))) (q (q (q (w 0x13dc4904af58306 0x2be63a085fa95ef 0x1e5e3cb87990f49 0x2bee32087a58ca2) (w 0x1f5a37ac6f50681 0x1e543214afd817e 0x19444e0875495ff 0x1f5a3aac59f0b12)) (q (w 0x249431b49c18152 0x191a492c59f0b12 0x24742a74b018d9a 0x1d0c39047a18f42) (w 0x247633787ac8e43 0x17ea581c65105a6 0x1b42582c915120a 0xa2c3d686d18dd2))) (q (q (w 0x4c24a4b078ca2 0x3c1f94b098926 0x2c1fd4b0b87ee 0x2c3e557836f161b) (w 0x1e5e32887970c85 0x2c462fd87410a9d 0xa3a589c2db1085 0x12742494b158da2)) (q (w 0x2c6620385fe962f 0xa62499c9331229 0x2c4a58dc2970022 0x452589c2e305d6) (w 0x250c3284b1d8142 0x2c7e0a787d69287 0x1622590c8dd056e 0x53c3db4b238b3e)))))) (q (q (q (q (q (w 0x2c9e0d3829c964b 0xa7a594c3930ba5 0x6142ca4b2b8026 0x1bbe3778340965b) (w 0x2cbe2c980150b29 0xdc42cd4b318b3a 0x164c49c859a9667 0x2cd600683f89273)) (q (w 0x2c2a578caf11021 0x2cde1a789af074e 0x137254fc3a9153d 0x1bcc1a04b3981b6) (w 0x2cee15b87d68de7 0x2cf615b8135065d 0x18c259fc1e70bc5 0x4942a8473f8e7e))) (q (q (w 0x2d0e09888109683 0x1cb23d0c7a10ca1 0x2474328472d8e86 0x2d16050828a923b) (w 0x214a3aac75510a5 0x22c2374b479266 0x2d261d685c888df 0x2d2e2ef84fd0c81)) (q (w 0x270248ec91d059d 0xcba4e0ca67056e 0x2c942b14b4d9206 0x136a592c3fd0816) (w 0x18c2566c651159a 0xdb42494b4f8b3a 0x2d4e020811696a3 0x189a5aac2a70665)))) (q (q (q (w 0x15fc31246278afe 0x17be2be85ee8c4b 0x16aa2d6c57b0b59 0x15ec2d745ab8af6) (w 0x17c62be85f08b5f 0x17b22f5c57d0bd5 0x15fc54145ed8afa 0x71e0aa81c69507)) (q (w 0xe8a1afc33706bd 0xce41d043a38672 0xe7e19c839e8743 0x94a0e4c1550391) (w 0x54c0bb425382ae 0x10fe19d843e82ef 0x5ea0e2c1550389 0x54c0bc417b82a6))) (q (q (w 0xd7619b835c82f3 0x15a21adc33706b5 0x14fc47b456982b2 0x2bd60528af491ef) (w 0x25fa574c53315d1 0xc4c4be497f8622 0x2c761908b1c92fb 0x1c7a56dc33b15b5)) (q (w 0x25c44b6471f8672 0x25c60aa8a5092db 0x2bda528c33915a1 0x198400045338a66) (w 0x198e33180008cc3 0x232dc65b0001 0x197c000465d8cba 0x197e34b815c8003))))) (q (q (q (q (w 0x57234bc69902b9 0x1a740ae46998d36 0x57634f815c8d37 0xd02136c6c704d9) (w 0x1bc41a0469d8dda 0x1a7e3d686508683 0x9b2328c7a90ca1 0x1d0c33f426d8f32)) (q (w 0x1a263a186888cff 0x1d1a340c6e90d01 0x1e4437b46c78f22 0x1a8e3c886a28dd3) (w 0x1ab2355c7910d55 0x1e4c38046ad8f26 0x196e3c9865a8ddb 0x1a7234bc7930d2d))) (q (q (w 0x1e0432e469d8f26 0x1a663c086988cbb 0x1d22377c7810ddd 0x1d9c00046f18ece) (w 0x1a6e3b3869a8003 0x19da1a0c7670681 0x1ce434a46778e72 0x1bde39c86fa8d2b)) (q (w 0x1c5a37dc7390e1d 0x1ce433047018e72 0x1bce39c86f28cc3 0x1aca354c6db0d51) (w 0x1b6c33146b38db6 0x15c419e85688cc7 0x15b62bc856c8ad3 0x2c72230c4611505)))) (q (q (q (w 0x14d44b946db8a86 0x129c25086f28a6b 0x23a238bc4830e1f 0xfca39cc3fd084e) (w 0x44c1f7474386a2 0x26f438484df0912 0x2bb44d4865113d6 0x190c19286328e8f)) (q (w 0x284c4e687830bfa 0x1d263288aed1232 0x2b5a3b3c2e9065d 0xdf44d04781856e) (w 0x1e4e15b83328f23 0x1e662d185a51341 0x136a3d4c9190db9 0x1e544f5864511fe))) (q (q (w 0x17fa3d6c91915da 0xe9458549739286 0x2bde08b881095a3 0x194258ec3b107e5) (w 0x2d5e42a8ad90eba 0x198a5acc8dd0bfd 0xbe43324b5b813a 0x23744fd833096bb)) (q (w 0xfa41a8893896bf 0x25645ab870b0aca 0xd4c3754b6190a2 0xbac335899696c7) (w 0x16a42d389a096cb 0x2da63d4833296cf 0x5343eb88dd056e 0x15945984b6b8296)))))))) (q (q (q (q (q (q (q (w 0x2dbe0cd866496db 0x1d5e2ff87570c85 0x240e19989030c6d 0xd442ce816d0b31) (w 0xbdc15a8a4e96e3 0xccc01e809d05e6 0x1b7408b81150662 0x23744ac89190d22)) (q (w 0x2dd60dd89a096e7 0x210a4b9c5d712e5 0xcbc3fa82eb01c2 0x4a44084b7795ae) (w 0x13aa5bbc2b716ee 0x2dee0638b79885e 0x2df64ac86910229 0x29425bfc9cd0c89))) (q (q (w 0x136c26e8b81887a 0xd441f44b838a7a 0x1e544fe8918970b 0x215c27889fb0c8a) (w 0x149442b86150a4e 0x29a2292c851069e 0x117c23285251612 0x1496428834f0a26)) (q (w 0x136a534c6e7065d 0x1c74242499f933e 0x10dc254809709b6 0x136c0678810970f) (w 0x17545a44b89886e 0x2e363d4832e9717 0xbc4068899f0c89 0x1e543938b88933f)))) (q (q (q (w 0x2dfe5bf8aec9713 0xfa25c7c2ad0c65 0x183a383c5fb0e0e 0x2bb43d68a570482) (w 0x121438d83328f5b 0x204425482b7012e 0x52c46e89fd0fae 0x1c1a38dc11d029a)) (q (w 0x17542f881f11652 0x15ac2cf83591692 0x1c5a383c84710a6 0x15a449c874b06a2) (w 0x295c390860b0aca 0x1c5e2c08aed12b2 0x20443eb80cf170d 0x2e243224b29829e))) (q (q (w 0x2e1e30a84ff05f6 0x246438b87951695 0x213c428870713fa 0x10dc2d884c9108a) (w 0xff432988570c2a 0xfec1a884888e0f 0x280436e803b137e 0x210453380a10666)) (q (w 0x1f5c04581009697 0xccc19882b705c6 0x2e462ea85c89713 0x182c32083930aca) (w 0x1c9c51589cd09b2 0x2e225c9c6dd0dbe 0x151c408812d0cda 0x27f42b184250f6e))))) (q (q (q (q (w 0x2e1c3fa89fd0f52 0x158c383842511ba 0x215c2928851069e 0x27f4198466d8ca6) (w 0x13fc5948b9311ba 0x47438d87f513f6 0x194c42b86150cda 0x266c322466d886e)) (q (w 0x1c1e30a84ff05f6 0x124a4cdc1151021 0x2ca621784cf170a 0x17c40f88b130c85) (w 0x9042b28b490baa 0x215c264860f0c16 0x177c5b386329627 0x19044e082f505f2))) (q (q (w 0x10bc59484950c8a 0x1e5452b870b1626 0x246457689590f06 0x2114427884713fa) (w 0x21441a7844b1056 0xff432988570c2a 0x17c25c2c5250ac6 0x17242e98b8783e2)) (q (w 0x2d441f8856b1713 0xadc57e4b938926 0x20424e0c2a11382 0x27043d48333025a) (w 0x23744fe8b9308c6 0x158c5c284250f6e 0x21242928851069e 0x1f5a336c6530cda)))) (q (q (q (w 0x1e7c0a786e70f02 0xbec383864511ba 0x1c1e08e861509fe 0x27f43838b6b0fe9) (w 0x194c42b866d023a 0x1c1e49c88528cdb 0x16742cf8b2f10a5 0x18544fe87818e92)) (q (w 0x2d824e0c65310ae 0x15b44e04afd872e 0x215432988570bae 0xadc565466d8cda) (w 0x121404b88109383 0x185431a8783137e 0x12743298857056e 0x212421b84bd0fae))) (q (q (w 0x21441a7866d0966 0x2d861a98a508cdb 0x2dae3058b6d0c61 0x2b625b6c3ab09d9) (w 0x18542b38915143e 0x2dde3d48b76943f 0x52c4088b730fe9 0x4744158845109e)) (q (w 0x29414c4b738f6e 0x90456582a114ce 0x1594305860d08ea 0xd441ac88531272) (w 0xe4c5bb83e90fae 0x185442884e909d6 0x256438589a90ef6 0x210405280bc970b)))))) (q (q (q (q (q (w 0x384421824d0032 0x175c2e488549727 0x2e4c4fd86430baa 0x1c1a5c9c85709ce) (w 0x1c1e428835106b2 0x12a42768b930fad 0x1c1c1f484830726 0x118c307860b0aca)) (q (w 0x1dec3858b85085e 0x26a44ac8795137a 0xd3c423842b1232 0xff442b861510a2) (w 0x24e42b388528857 0xfc442a856d16ae 0x13a449b83930e0f 0x1da44ba4b9390a2))) (q (q (w 0xa5a5cac9190d26 0x29405f4b9784b2 0x20440968b949733 0x1edc1fe865310ae) (w 0x14942b1842511ba 0xe4c1d58706972b 0xa84349470790a2 0x4b45a587d71732)) (q (w 0x1c1c5ca88111382 0x23745c9842f08c6 0xd3c21584250f6e 0x27f4329885710a2) (w 0x19b442585250ac6 0x1a4e2208b088857 0x2e145bb8b250fad 0x2c844fc470789d6)))) (q (q (q (w 0x10bc38d87f515ae 0x47448c86dd0e0e 0x1f5c0a78b728e0f 0x2b5e27580c716ee) (w 0x1e5a590c4e71615 0xeac3cbc8550bae 0x1c6c4fd8b2109da 0x1c1c4238ad7085e)) (q (w 0x1a4c424842b0ac2 0xd3c32988570c2a 0x19b4425852510a2 0x194c42b442b93fa) (w 0x12f43eb84eb16ee 0x212c4fe842b08ba 0x1494428834f0cda 0x212c29f88108857))) (q (q (w 0x12f4349846a897b 0x1494259846a8a4b 0x10ae428834f0856 0x2682292c4ff133d) (w 0x24e2336c5e10bbe 0xbac4db47078ada 0x250c2fd499f856e 0x2d2e2eb85fa95af)) (q (w 0xd725b9c4371091 0x13b25c2c6630dfa 0x13a25c9c393018e 0x2e225cac42f0726) (w 0x10bc24a4b998756 0x2e7617588f49737 0x19ae199866b0c01 0x2e7e06784ff09b5))))) (q (q (q (q (w 0x52c46e87930fad 0x27923c9c14d023a 0x2340824ba1818e 0x2e96007849a9747) (w 0x26a43bd890116d5 0xe5c5674b6b968e 0x2e9e0b68594959f 0x14be2978531069d)) (q (w 0x1a741f486f906bd 0xcba298c4ad0a92 0x27343204ba98286 0x18040cb86329757) (w 0x175c3204bad8b52 0x2ec65a18552975f 0x244c4084bb3880e 0x183c12f832e976b))) (q (q (w 0x8c40ae86190562 0x2ca43798977045e 0x127450b84ad0a96 0x2ecc27a84f3176a) (w 0x26643858919080e 0x1dec34f86e712b2 0x213c422882b1352 0x2ece0c9815c9653)) (q (w 0x18325dac4470925 0x10d426c4bb78aca 0x2eee1af83e89773 0x12625dec37312c5) (w 0xee41f44bbf8152 0xac3314bc1877e 0x120c21d83ed07d2 0x1ccc39b86ef06a6)))) (q (q (q (w 0x43440847378a1e 0x2f161e583ae9787 0x190a5dbc241176d 0x5742f085ff03c6) (w 0x1d2c2b4860d04ba 0x2eb431885a70de6 0x24043bd86151596 0x284c57689cd1352)) (q (w 0x18ec3184bc78ca2 0x16c45e34bc98bf6 0x2f2e4158845109e 0x175c2ff832b1595) (w 0x19445098bcb10aa 0x14142808bc90b3e 0x194450989a91202 0x101c4ac89990aaa))) (q (q (w 0xf1419585fe9793 0x2114427813d0e6e 0x1cda5e5c4071056 0x20ac422884f027a) (w 0x21040c785988e6f 0x2f0c24286070516 0xee45e083eb06a2 0x247c31b859d0e6e)) (q (w 0x26f434f86d11796 0x284c38589a91202 0x25644cc85550ca2 0x212450b8bc9080e) (w 0x1ccc28747379652 0x1cdc429450f8dde 0x1d5430184828e67 0x1ccc2c08359122a))))))) (q (q (q (q (q (q (w 0x24044de8a171092 0xa6442047339352 0x2443078241050a 0x1164242891f0542) (w 0x26f43bd8733089e 0x1cce4248a171352 0x18343058083087d 0x2f0e5a185548e6f)) (q (w 0xfb41f4802b0745 0x2f261e6806c8747 0x25644cc84071785 0x2bc60538af09787) (w 0x12bc3eb8bbd10a5 0xd444b14bcb893a 0x15245e585670746 0x211442786ef0e06))) (q (q (w 0x12bc3eb84ad0956 0x1c2c39b8505093a 0x1c4c4d489590ef6 0x213c282861513aa) (w 0x12ac2568471108a 0x1c0c1af83a292c7 0x12b434e86ef0df2 0x2afa5e5c5490956)) (q (w 0x2f2c1da8bc106a2 0x211442788510b62 0x2f2e25787d708e2 0x12624cdc0911335) (w 0x31c4cd8bcd86e6 0x213c298839309da 0x127423884f1108a 0x1a7c4a3854b0956)))) (q (q (q (w 0x14c642989590e16 0x1ab40ae82490389 0x1bdc01481db0c1e 0x10bc31485a90df2) (w 0x17fc1f58bbb0b7e 0xf141dc8ad50bf6 0x2f2c42a8531076a 0x11c41ed882b109e)) (q (w 0x26a43bd8549095a 0x25643858aed150a 0x1ccc5e186511426 0x14c6594884b09e2) (w 0x17ec30083c5167d 0x213c2d886ad8b3e 0xee42dd4b3f908a 0x176c5d94bcb878a))) (q (q (w 0x18a42c585fb0c02 0x275438987370c32 0x21542b38bcb0de6 0x2a145098531167e) (w 0x2bb432887530ef6 0x211442789631352 0x2ca439984711056 0x2f0c2a484ab095a)) (q (w 0x191439e85508a63 0x25644cc8bb08e27 0x2eba298c4070a62 0xdac2cd47338c2a) (w 0xb724b1c18f0e7b 0x14245a04b2981c2 0x2d0607087f51022 0xb8416f827104ad))))) (q (q (q (q (w 0x2ece1b4834e975f 0x2a7a5e1c6dd0665 0x299a5e7c349088a 0x18c42ce8599031e) (w 0x240430a8b47123e 0xbbc3214a679352 0x1d3438786650bbe 0x183c2b482490e96)) (q (w 0x2eb41ac84750c16 0x12a43eb8b2507d2 0x20ac422884f093a 0xdac5334bd18c2a) (w 0x1c2c5098bd1168e 0x19443bd8901139a 0xe4c4d48aed12b2 0x16c430a884909d2))) (q (q (w 0xdae298884d0856 0x14643fa82f116fd 0x14c4426861509e2 0xbc4222836a85e3) (w 0x21345e7842b068a 0x158a178c8570a62 0x1c5c24e88530e72 0x1c6c3288a1316d6)) (q (w 0x213c428842b076a 0x1854298884d108a 0x212442584370b62 0x1dec4e68b1286d7) (w 0xdac1a189a915da 0x10dc42b861507b6 0xdae3fa88491096 0x10dc42b86150a4a)))) (q (q (q (w 0x1912292c8491096 0x273430784db058e 0x26a4576877b13d6 0x10dc29284f10e2f) (w 0x185442482f11096 0xbac32142f190ae 0x2734292c6150bae 0x215c178885515da)) (q (w 0xad44bf42f19086 0xd64241471b8462 0x2dae316864494cf 0x21542b685d70f01) (w 0x13fc1b547818c2a 0x212c21b87ad09e2 0x21242158781179e 0x213442b861505e2))) (q (q (w 0x2cec565436b8a62 0x2cee24e84bf0f03 0x2f1c1c9847507d1 0x182c217843309d2) (w 0x164c2eb85df0aca 0x23a446e88530bfe 0xff4214838b0706 0x21344158845109e)) (q (w 0x26a43bd88490a62 0x194450989590e16 0x23744fc44758c2a 0x4740a5814f0fea) (w 0x270625489c0978f 0x2f1c59d84750ac5 0x213442489c10fae 0x27ec32244758a62)))))) (q (q (q (q (q (w 0x273423a84f10a32 0x213442b861515da 0x2d6223ac36b0a62 0x2c942b185d70852) (w 0x1eb458984f110aa 0x2f1c23a884b086e 0xd0c59d89c10fae 0x21341ed861506d6)) (q (w 0xbc442488570a62 0x2bb44e689a90ef6 0x2cf2178c6511426 0x2d7a1b5c7f513f6) (w 0x11d63db87f50272 0xdae23a836b163d 0x19b415a82310659 0x191c32286210c3e))) (q (q (w 0x27060e785f088eb 0x1eb21b5c79306d5 0x158a3d6c615086e 0x1722589c38d0716) (w 0x17ea4e0c5d31382 0x158a58fc4010bbe 0x159425c85c907a2 0x10bc5bb860b0fae)) (q (w 0x18541d48a9f09da 0x182a592c9a90ef6 0x214c21785930aca 0x10a41c188e90926) (w 0x2ab4589856307fa 0x284c1b58b250856 0x26a432886e70ef6 0x213417888510d3e)))) (q (q (q (w 0x2c4e42b86150a62 0x1e0624e84b90f01 0x1bdc27683931775 0xff4421815d01c2) (w 0xbd42cf85a90b4e 0x158c17589fb05f2 0x175c1b586430e92 0x1b9c4e6870b0f02)) (q (w 0x215434f8aed12b2 0x11c4415884f1626 0x1854298884d05e2 0x27ec5bf4b1390ae) (w 0x213458984f10a32 0x2c4e42b86150a62 0x10d426b84cf1705 0x15941f485a70c16))) (q (q (w 0x23742e483510c02 0x109c1e883c7176a 0x212c415884f0692 0xe0c5da4b2587fa) (w 0x2bf442a4b3b868a 0x10ac39c8b2510a6 0xdac2b183fd1676 0x1dec4f5870b1426)) (q (w 0x256432887810dce 0xbc434f89a915da 0x215c30a8531109a 0x2ed21b5cb131096) (w 0x2d2239cc34506ce 0x14ac21587390ad6 0x190442a89fb0baa 0x1e044e687330c8a))))) (q (q (q (q (w 0x2c4c1b584f115da 0xbc442b83db0c2a 0x2e6a178c531109a 0xe4c276436b8122) (w 0x2c4e2b4860a95fb 0x2b52592c3af09d9 0x194c1784b3b888a 0xd3a178c531109a)) (q (w 0x2e1a28ec5210a3a 0xf562e485d307aa 0x14c634c86af038d 0x154a357c2510c1d) (w 0x9bc12c4b3d880e 0x63c5acc29f053a 0x2dde24e855496bf 0x2e0e21d809d0911))) (q (q (w 0x17242e985e903a5 0x2e6e0558bcc970f 0x238e23283cf11c5 0xcba5e3c44509d1) (w 0xbac4cb4bd185d6 0x2f561288a4e97a7 0xb6a2f2c3a90bc9 0xe4c5e34bd784ae)) (q (w 0x197c35581c497b3 0x26a43bd860a97b7 0x28060208a0097bb 0x2e425efc59d0b25) (w 0x8c0614b918726 0xd141a4842a97c3 0x2f962b585c897c7 0x2e025b2cb650c01)))) (q (q (q (w 0x10dc5334b81886a 0x4525f3c7ab14cf 0xf3c1a74be9812a 0x2d2e2038b4a97d7) (w 0x1d0a5f6c03300d5 0x120c26c8bef8726 0x2f1a393c9bf0e4e 0x2fc65cc83d50692)) (q (w 0x2fce49b845d178d 0x121426d81071021 0x164a5fac7210e5a 0xc45454bf786da) (w 0x2fee22e893697f3 0x2fd64ac8bf51241 0x2f1a57bc03b15ed 0x10dc5fa4bfd874a))) (q (q (w 0x2ffe0f881d297eb 0x30061b7893b0931 0x300e4ea86ff0741 0x1262602c34917f9) (w 0x21242c4835115e2 0x301e1fe8c0095e3 0x2fc2604c37107f5 0x240604bf18756)) (q (w 0x31c57b4c0b8026 0x303e28e84ec981b 0x2ed2608c35d0905 0x2fea609c34506c2) (w 0xd8c1f94bfb88ca 0x305e230864c982b 0x12bc24c80a70fad 0x12746004c19893a))))))))) (q (q (q (q (q (q (q (q (w 0xbc44238b430aa2 0x2ec260dc9591332 0x25644cc8c1b07fa 0x30342764bb1909a) (w 0xeac5854c1b8756 0x24dc59084ec983b 0x27ec3894b218756 0x147442b86151686)) (q (w 0xfcc1b18b210a36 0x21445fa884b0756 0x1c4e42482f1108e 0x31c2418af712b5) (w 0xeac49b84ed085e 0x1c4c1fe87a095ef 0xff42cf8b108e27 0xeac2e485d5183a))) (q (q (w 0x214c2b58bf51096 0x2ec44248a170e26 0x1c4e42682f1108e 0x13a23d0c36d1669) (w 0xe2c49c4b1187e2 0xdb45fb859b0f42 0x2d0c4904bb190a2 0xbc44238bb1142e)) (q (w 0x2ec6389856d109a 0x2fd634e86f906b5 0x2d1c209840d0c2e 0xbc4422884f0eaa) (w 0x3086217849a983f 0x308e37c840d0d39 0x176c2fe81db0b79 0x162c379819502ba)))) (q (q (q (w 0x103430b86190c6e 0x213c5a3859f0826 0x1da42b3882b108a 0x26a43a989190f06) (w 0x30964298aed150a 0x246439d8c1f0a9d 0x154c611835a983f 0x213c3aa859f15e2)) (q (w 0x1cec42982f1108a 0x12744d487531232 0x11c460f84ab095a 0x285c612854e95e3) (w 0x159c48c873b15e2 0x1c4c42a8bb110a6 0x8c43324713909a 0x5cc2c54af1845e))) (q (q (w 0xa0c31941738b4a 0x2ec605081188b4b 0x23e2393c4370e4d 0xe9c1f948f9874e) (w 0x23f647e8744983f 0x308e1a183490981 0x1dda613c0a111ed 0x1c5c4214c298792)) (q (w 0x1b0c12947178f5a 0x30ae12086108f5b 0xff42fd87410aa9 0x2fdc2cd859d0f42) (w 0x1e8c5fc474186da 0x2d5c5428a130b7a 0x213c2b38aed0ca2 0x21542eb82f1108a))))) (q (q (q (q (w 0x26f41ae848696af 0xac08b4bf99352 0x30b60e180d70b7e 0x27543748b5b17f1) (w 0x14042a484130dea 0x251c60d4b5b8a0a 0x15541b7874507f6 0x13c459083ab07fa)) (q (w 0x213438984f71096 0x214a5fcc2f1108e 0x15b45ab85d70e82 0xbc44238bf910aa) (w 0x1c4c27b85050a02 0x2e1c5cc4741909a 0xfec0058bcd0ad6 0xeac27680e106de))) (q (q (w 0x1264008859a97f3 0x15b45ab885306da 0x13c43a0849d17f2 0x14243fa85050a02) (w 0x1c4c42b84f71096 0x1d061788847109a 0x15ac50d80531811 0x2c841d58bf1178e)) (q (w 0x120c5a08b7897f3 0x30b4374835d1086 0x15542098b5b13aa 0x13c44158845109e) (w 0x13dc42585050a02 0x175c178884d0e26 0x1c8434889190e76 0x285c5768a8512b2)))) (q (q (q (w 0x21245fc885516ae 0x13c417888470e82 0x13dc42585050a02 0x1d0642b884d0e26) (w 0x1cec4a389bf15ed 0xff442685550e8a 0x211c38984f11642 0x70c2e0474585e2)) (q (w 0x1d063a088109087 0x1662408c18f1665 0x111a57bc18f06e2 0x14c5174b4188ba) (w 0x2aec1fe87b7145f 0x213448c873b0aaa 0x2d5e17888471092 0x2d6e426836d1831))) (q (q (w 0x1da42a484ad0d59 0x16c45ad88531232 0x13cc31c8845109e 0x211c389884d1096) (w 0x1ce449c4b5b85e2 0x2de624e885106da 0x2fe642985670ea9 0x213c5fc837917e9)) (q (w 0x1c4c27984f5108a 0x15b45bc82f1109a 0x21245ab8b5b10aa 0x212c3a082f1108e) (w 0x164c1c6893896af 0x1cfe39f855496b7 0x2de64ea86e91821 0xd445fcc05307f1)))))) (q (q (q (q (q (w 0x2aec24183fd0f6e 0x256439d87210aaa 0x213417888471232 0x30b64258b57086e) (w 0x1c842aa841316f1 0x213c48c89590e76 0x30b25bcc2f1108a 0x21345ab8471142e)) (q (w 0x1cec5bb8bcc96af 0xfec60d868b0016 0x213459083ab07fa 0x211c1b6871309e2) (w 0x30341fd4b7785e2 0x11041a783a51356 0x306e1b688511542 0x1274616c0110931))) (q (q (w 0x306c345873b0aaa 0x166c3d083fd0716 0xdb45bb856d17ee 0x211c3a08b57109a) (w 0x285c3a247a185e2 0x1e844248b57109a 0x30341fe8a208e8b 0x256439d86910aaa)) (q (w 0x213421784eb1232 0x211c5ab871309e2 0x185c5a74b7785e2 0xefc1a88b790b26) (w 0x1e0c39085550906 0x2ddc48c89590e76 0x21242c08713109a 0x285c3a2856d0f42)))) (q (q (q (w 0x2be23a2c84d0f42 0xff42e485550baa 0x248a3d0cb210756 0x167c3d08855184a) (w 0x13c442682f1108e 0x214c2b58b570e26 0xf441a747a18e8a 0x260c4a3899a95f3)) (q (w 0x13b41a78775018e 0x2c841d585e5167e 0x211c31c84f110a2 0xd4460c499b85e2) (w 0x266c42a85670eaa 0x2d5c50b84ad0d26 0x1d142b588530e82 0x114c4268549093a))) (q (q (w 0xcca389c7130f42 0x1b742aa86370bf2 0x26a448c89991202 0x10dc242474192b2) (w 0xdb45b984de8e8b 0x1d561fb83f90726 0x10dc1a887ab0905 0x134424188488f43)) (q (w 0xfe43aa835106da 0x1c4a268c72d0e42 0x120a389c84d1686 0x167c3004755886e) (w 0x1e5439988548f57 0x21242158727074e 0x25ec1fb836d070a 0x12744288be3135e))))) (q (q (q (q (w 0x2d1c26889588e4f 0x211c5f189af0c2a 0x1274389885105e2 0x1dcc1c2842a89a3) (w 0x1c9c5a3477392f6 0xbc442384d10c2a 0x158c029849d0e26 0x5344288be3135e)) (q (w 0x134638982f1108e 0x134442580530ee5 0x211c5f189af0ac6 0x53442b885105e2) (w 0x10c433644d18e26 0x17f426c81910562 0x1da439682390666 0x256411281f50dba))) (q (q (w 0x1cc036859f1232 0xe1c1c988531092 0x25ec1fb836306c2 0x26bc4158845109e) (w 0x2144178884717c6 0x211c02983750e26 0x10ac278814d05e2 0x134428c884b0a56)) (q (w 0x2d1a218c8570e26 0x13642ef863d15b6 0x1cb430085fd08ea 0x89436e87690f2a) (w 0x1cc2cf891912b2 0xd8c1c3839310a6 0x2114427897b07ee 0x211c5f189af1056)))) (q (q (q (w 0x1c4c02d885105e2 0x212c218805306ea 0x13c429585190856 0x211c389814d09a2) (w 0x1c4a218c85705e2 0xe9c2b644d18f02 0x1e841a1893907e6 0x4fc15b892c8e4f)) (q (w 0x21243938add0fae 0x26bc24e8b4709a2 0x2144178884717c6 0x1c5a393c7130c2a) (w 0x304c42484370c2a 0x158c278852b0856 0x211c5f189af0e4e 0x23743db885105e2))) (q (q (w 0x215c218884b0e26 0x1c5c3d487928e2f 0x257442447178e26 0x13442c9849d089e) (w 0x214c2b183bf0a1a 0x169c3c985ff0e66 0x1e54390859d0b3e 0x25643a486dd0ed2)) (q (w 0x213c30a856d1232 0x2f8c4d78547108a 0x3a442882f1108e 0x2c8438988550bae) (w 0x237438b84c90a32 0x1c4c5f189af0862 0x215c42882f1108e 0x212c27f8b7e8863))))))) (q (q (q (q (q (q (w 0x185421889fb0fea 0xd8c2b544d190ae 0x14541f983d50856 0x13443cb8b210756) (w 0x2f8c4d789fb0c2a 0x214417888470e26 0xa5a178c43110ae 0x194c17844318482)) (q (w 0x19bc16842f18e26 0x1c4e2cf890689a3 0x1c5e1c681ab0b5d 0x1c9e310861f0cd9) (w 0x12623b9c9cf0c65 0x1424436478186de 0xc1c3fb47938fee 0x1e5e27b84f910da))) (q (q (w 0x7941e1845704c9 0x3be07880ef032e 0x12620f2c1b50419 0x1ea44cb42658972) (w 0x98c0ae43c385d2 0x88222bc1e9056a 0x117449f47a18022 0x1ea6557836f0932)) (q (w 0x1ede2d385a90cd9 0x20ae06980d70cc5 0x211e15882f5065d 0x1982425c2e31469) (w 0xd3a426c0d501b2 0xcba428c52b0a4e 0x23ea483c2e5055e 0x9c417048fb874e)))) (q (q (q (w 0xad4332492d85be 0x265e07082de92bb 0xb7a4cdc0510441 0xac38f49fb83a2) (w 0x2b6e15b8634942f 0x298e1108a630445 0x1c7626f871d0905 0x174c2e583cb0759)) (q (w 0x2cfe1c989de9643 0x13124f4c9e907d5 0x5aa261c4c3068a 0xc5c4ac44c590ce) (w 0x2d1e004806c9687 0x240a5a7c0550441 0xda481c22b0b3e 0x2d5e07f810103f2))) (q (q (w 0x29fa5b9c363069d 0x6d40df8b778446 0x2abc048800b047a 0xab427380c71542) (w 0x29cc1d2890d0ede 0x2a0450689db12d2 0xb545bb423d94ea 0x24fc233864d1206)) (q (w 0x12745398a0d0c9e 0x1424522855696ef 0x155e09b88290cce 0x16ec3ad890114e1) (w 0x2c2ab8b770baa 0x4dc550836f155e 0x8f440a80e10fe2 0x13941c9849d0ace))))) (q (q (q (q (w 0xab453a8a8109ce 0x29cc1d2890d0ede 0x14e450689db12d2 0x8f62b6859a826f) (w 0x4dc412836d1542 0x29cc4ed8a7509ce 0x29ba09bc53912d2 0x16741e885cf036a)) (q (w 0x1ecc53f834f0ada 0x11044c1859b0b32 0x2c006805300ae 0xdb41fd803b161e) (w 0x276c506864f134a 0x155e29c896914e6 0x2b042e4898315f1 0xa741508902948b))) (q (q (w 0x5d43f88a7b0276 0x8b44b6820f01c2 0x14c02b87b314fe 0x193c1fd803b001a) (w 0x2a0424c849d1406 0x11042ab856b148a 0x25a429c836f155e 0x4ee50689db14e6)) (q (w 0xcc2537cab114f5 0x5d45374ab185c6 0x1afc515820f0c22 0x29be32787750ed2) (w 0x1ad411687690f55 0x29fc2ab813b1406 0x14c02b84ed0f66 0x2c2c1fd83fd11c6)))) (q (q (q (w 0x276c506836f0932 0x4ee40f896914e6 0x155e24d8aa31621 0x110427484651611) (w 0x28344ed8969069e 0x4dc0558a7a9547 0xfc424988e309d6 0x207c53985571546)) (q (w 0x276c506834f0882 0x29cc20f842312d2 0xdbc02983f4883f 0x2a8e2b58b868aaf) (w 0x28ba57cc51b09d5 0x107e53989db083e 0x276a588c16d041d 0x4dc53d8b778156))) (q (q (w 0x4de4ed84930936 0x29cc4ed893b0935 0x29cc58789da96f3 0x2c3c09b84ea961f) (w 0x207c4b48b7911c6 0xdbc50689db0926 0x183209bc9db14e6 0x28f42fd4b79849a)) (q (w 0x199c2cf860b147b 0x11fe23f860a96ff 0x2f8e539836f13b5 0x29cc1fd800b0275) (w 0x1ecc20c8b7e8277 0x20a42eb881f083e 0x4dc2178a091502 0x2f8c50c8ac0826f)))))) (q (q (q (q (q (w 0x15ac2e485d303e2 0x286653a896914e6 0x24dc56088e30925 0x160450c813696ff) (w 0x2dfc1b089c6826f 0x2f8c5868a44938f 0x29d44e384410ad6 0x25a453989db141a)) (q (w 0x9d613a8256938f 0x4ea34cc6990e05 0x276c09dca7306de 0x170451386008e07) (w 0x8840da82250b3e 0xff44c180110446 0x2824540805707f2 0xe4c2c08137138e))) (q (q (w 0x2834220834f06c2 0x25a45398703074a 0x12bc481413793b6 0x4dc53f864f056e) (w 0xd8455f876f0282 0x110438183a5069e 0x207c53989db141a 0x4de4b4841f0f66)) (q (w 0x126c0b683510b19 0x1dbc53d80a9053a 0x242415082b70552 0x8cc30087750dce) (w 0x276c20c859f028a 0x4dc20f87b3103e 0x29d42b68b5a826f 0x4dc412836d141a)))) (q (q (q (w 0x166c61689db14e6 0x4dc412836d0ada 0x4ec5398a7513b6 0x5b448d413793b6) (w 0x15b42c9859b0b3a 0x193c25a876f055a 0x29ec24e809116fe 0x25a41b68b5116ee)) (q (w 0x29cc4ed8ae7141a 0xd3c1d28b0e8277 0x4ec2b68593071a 0x28341b68b5116fe) (w 0x4ee4b48a7313b6 0x17bc3268a1f1189 0x2c11181cb05aa 0x93453f887709d6))) (q (q (w 0x193c146828b02ea 0x2dfc540813b1406 0xab41c98091093a 0x1dbc24d8b7714f6) (w 0x29cc58783a5121a 0x4dc29c8a0d12d2 0x276c249846708ca 0x16363c18a70883f)) (q (w 0x107a381c49d136a 0x193c381828d02da 0x2ddc53d82ad0122 0xe94486876f0936) (w 0x29cc4b48493161e 0x4ec5018a0d13b6 0x4ec005893e8277 0x276c2498a730936))))) (q (q (q (q (w 0x894558413b941a 0x107e327822105ba 0x29cc4ed836f0275 0x245452c860a8277) (w 0x162c10185bc8e07 0x284c497875d0bfa 0x10bc53788e89237 0x14e446c8a7f0276)) (q (w 0x15ac5228a09026e 0xff401d848d0b02 0x14c27383f3001a 0x25a4220893f00ae) (w 0x4ec4ed848b141a 0x1afc10648e994e6 0x173c3ba81b5138f 0x166c2ce856d0c02))) (q (q (w 0x236447488c10b32 0x3402983d114fe 0xff41c4834f00ae 0x139c49f83f30076) (w 0x14e45398a0d0c9e 0x122c4b48441026e 0x13b2474c13b13b6 0x166a50cc96914ea)) (q (w 0x29cc506893f001a 0x276c24589690882 0x15c49f4a278276 0x25a42208a73141a) (w 0x291609d89db0916 0x10bc4788a6f0c01 0x280c5048a7f091a 0x276c09d856d144e)))) (q (q (q (w 0x291446c88e91432 0x240a537c1370a72 0x186437a86650572 0x1dbc09387030c2e) (w 0xe9435b890d0372 0x104420b83f30726 0x1f1446c8a6f07fa 0x2834327800d00a6)) (q (w 0x20dc45e888914e6 0x29fc245849d085e 0x280c5048a81148a 0x4dc29c856d144e) (w 0x28644ed89690276 0x283449f803b11d2 0x122c4b4844114e6 0x126215cc13b13b6))) (q (q (w 0x29cc15c89db161a 0x10464ed8a7306de 0x1dfc36882ad0515 0x1dbc217864f0c22) (w 0x2ddc53d8091157e 0x2b4c5018a090932 0xe941a78361185a 0xae45398a0d0882)) (q (w 0x29d44ed89690276 0x1b9c20f44178822 0x7b42e081d50ebe 0x21dc17082dd036a) (w 0x282420b8241049a 0x2b4c3e28a03024e 0x2a0427383930846 0x2afc3b78c2d14ea)))))))) (q (q (q (q (q (q (q (w 0x12645bb8a7b0016 0x11041d2834f06c2 0x4dc29c8a0d0276 0x25a420882b913b6) (w 0x2b64462413794e6 0xae409b8c0083db 0x29ca09bc9db14e6 0x4ec09b84e11616)) (q (w 0x2c47342b992d2 0xd3c4c18a7309c2 0x28342208137079e 0x276c4b4813b0572) (w 0x4ee5a08498826f 0x13bc276845f17d5 0x75a1e7c3830573 0x28941fc441182be))) (q (q (w 0x107e4c583f8882f 0x18ca2eec5dd0c85 0x77452746b79202 0x1d7e0c5829c8e07) (w 0x82a3b7c24d0511 0x117424c48d9837e 0x8f2474c36f155e 0x2ffc2e4496986e2)) (q (w 0xdb42cd49838ba6 0xfec1e783f69317 0x276e09d849a879f 0x111a501c171149d) (w 0x182a504caaf11d2 0x9343074a0d8ace 0x28962b585cc9433 0x2fd2355c6ab0cbd)))) (q (q (q (w 0x1afc1054a27866e 0x15ec5fb88c8948b 0x8ac5aa4a6f8af2 0x2a6420f8ae694e7) (w 0x122c49f441f86da 0x15c45274a7588ba 0x7ec2f84a7b867a 0x2a060068b5894ff)) (q (w 0x2a66006800f0b35 0x2404558c6150c65 0x2c3e1208a6095cf 0x166a5aac25f1341) (w 0x117c2224b778026 0x12a456d4b7f89da 0x2dfe5bf84ee95b7 0x82c166816d0861))) (q (q (w 0x190a5f1c6bf0cde 0xbb41664a499492 0x4da176c3190486 0x185445d43198ca6) (w 0x9c6138825897d7 0x18325fac2d7053d 0xf2c2e94bff8ace 0x12c3d943cb8b96)) (q (w 0xfc3df40438086 0xbc2021c0431032 0xd641f64c0d93de 0x306e0258a109833) (w 0x27a620389e90aa9 0x2a6a612c0a10909 0x3343fe4a9b8752 0xfaa617c8711032))))) (q (q (q (q (w 0x29fc16f4c31880e 0x1a7a53fc3cb0b96 0x30ce1758a899512 0x7160e286610d61) (w 0x87c61ac00d0435 0x30e612b82dc986f 0x30da16cc25705b1 0x30ee411816b0396)) (q (w 0x206a4ecc31713b1 0x30f624e84a5092a 0xaf415d8c3b13f9 0x30ee4ec8311102a) (w 0x2cfe4138b3f07d5 0x1d5c36e85d713ce 0x193c17d8139066a 0x2a5c59f47578816))) (q (q (w 0x183c3be8a130e12 0x1fc4070881d086e 0x102c32786150eae 0x2a641ac88248eaf) (w 0x173c4f3856d07da 0x27a455d83930e76 0x194c40f8c3d028a 0x126c40d87571052)) (q (w 0x102c007803b0c9e 0x2ae23bec0571032 0x99440d49e789c6 0x193441486550eae) (w 0x20643be846113ce 0x88c01d800f00ae 0x62405287b30482 0x7ac0fb823505b6)))) (q (q (q (w 0x205461d82250542 0x1d5e4fe89d90622 0xb7a3bec82302d5 0x1df40f581f30eae) (w 0x276415e82bb1876 0x18ca3abc311102a 0x904502866714b6 0x27a6524863293cf)) (q (w 0x5a3abc3170ead 0x9dc16d4a4986e2 0x69c0d1821a94b7 0x189e313864c967f) (w 0x2f261dc30517ad 0x7345314c3d8042 0x179c2e54c3f8446 0x296a621c1cd1883))) (q (q (w 0x6241114a5b84de 0x311e0c48b58988b 0x1f8a624c4af0fa1 0x10643c34c4b895e) (w 0x313e137829e989b 0xfa2626c1411899 0x62414f4c51872e 0x3c09d8ba498a7)) (q (w 0x3156515860e8277 0x1f3a61cca471871 0xd6442e4c578c2a 0x316e2b3886898b3) (w 0x1ac03983d30071 0x2c860e88b2098bb 0x2cba62fc1d10ba5 0x209a630c5790af6)))))) (q (q (q (q (q (w 0x6341104c638bae 0x266a633ca9918cb 0x72c3be8c6982fe 0x31ac028821e98d7) (w 0x5fc028821898d7 0x5846354c6d846e 0x10a41a74c6b846e 0x2c3d04c6f884e)) (q (w 0x98c1df87908f43 0x19042fd81e3032e 0x20923c8c5fd0c86 0x75c59f4c718b16) (w 0x167c2fe4c7382be 0x265a63bc22b18eb 0x1ba432f4997860e 0x31ee1df89a098f3))) (q (q (w 0x137263ec3971039 0x3842754c7f872e 0x11fe23f85889903 0x16ba56bc5d715ad) (w 0x16f2641c1af071a 0x13dc40e4c85837e 0x1b06360865e990f 0xfda644c3ab07ed)) (q (w 0x2da2645c42500aa 0x1942646c143054e 0x16ba498c5671262 0x12a43f24c8f8716) (w 0x12bc3f04c91894a 0x12bc3e94c93914a 0x324e6488c92992b 0x190a64bc39711ad)))) (q (q (q (w 0x69411049939326 0xec44734c998356 0x47c5f44c9b8686 0x121c1ac89f497d3) (w 0xc4c42f4c9d890a 0x1ecc0a2881e993f 0x12c42e496f92de 0x2ce629f8b389943)) (q (w 0x1d12612c5431849 0x2ac62947458a76 0x2b7e29e8ade98a7 0x2d4a5cfc53f173d) (w 0x14fc4b24b538a8a 0x299e29e8a6692cb 0x241a5c1c5431705 0x150c5d849078622))) (q (q (w 0x2d0e29c8b429763 0x300a53dc15914f5 0x14f45f34c038672 0x7160aa81c497cf) (w 0x19b2539c31314e5 0x14ec38e466d8aea 0x1ede2b987b68e3b 0x2e72393c5750e4d)) (q (w 0xc446194b9d8622 0x280e0a98a029867 0x32323ccc5730f31 0xc544814c8d8626) (w 0x1d1e2a287469207 0x259218dc31b17c5 0x14ec3aa431d863a 0x25961908bb08eab))))) (q (q (q (q (w 0x2cf25d8c5371861 0x14f45674b3d8a6e 0x7c60f885ee959f 0x19d632e8675009d) (w 0x322a5d2c00b1749 0x4c2cc4be38756 0x328e0f489a09863 0xf3a652c5670b15)) (q (w 0x5b41104ca78756 0xd6446a4ca98076 0x9c414b4cab9142 0xd441c9871c84e3) (w 0x1cf42d7471d87ee 0x159c46b4cad8b2a 0x32c62cf88d4995f 0x2e5a659c05507f1))) (q (q (w 0x74c2e54cb5830a 0x32e63528176996f 0x32ee3e2840b112d 0x297a65ec2590529) (w 0x27c44124cbf80ae 0x17c24f8c35106b2 0x234a660c5cb0796 0x1d144524cc38b3e)) (q (w 0x18544574cc59162 0x33261cb85c0998f 0xa62665c1d1186d 0x10dc3054ccd8152) (w 0x33462958aac999f 0x5ac669c61511a1 0x335e2bc816a99ab 0x2f6a66cc25502d5)))) (q (q (q (w 0x1a6c36c4cdb83ba 0x337607282de8db3 0x302266fc59f0c65 0x6342b54c0980ae) (w 0x32c064866299c3 0x32e07084ec8193 0x1262671c2fb1521 0xc0c66c4ce58b22)) (q (w 0x88a673c2e105be 0x63c14b4ce980a2 0x33b666c8b1a99d7 0xa62677c0130539) (w 0x33c6008818319b2 0x88a679caf10de9 0x11343c84cf580ae 0x1e5431886330c16))) (q (q (w 0x2874480877b0ed2 0x28142cf85bd0eb6 0x175c410880f102e 0x1e8414f475b904e) (w 0x27640e5882319b2 0x33de4fe8311102a 0x28ca67cc9bf0b19 0x299c241881d085e)) (q (w 0x7444ec864f13e2 0x2064188881513fa 0x1844515858c94cf 0x884120800f1842) (w 0x27f43d0818918a6 0x29c22c6c9d90542 0xfec40c4c218542 0x62c4768c7099f7))))))) (q (q (q (q (q (q (w 0x18dc67b878302da 0x27f44ec859d035e 0x6244fe4c718542 0x127424c4cfd93b2) (w 0x28142c687a1001e 0x15b41108a99104a 0xc4440a81d119fa 0xb5c533458d93fa)) (q (w 0x15c67c87a1053e 0x209467b84a9035e 0xa844ec82211532 0x7442b687570fa6) (w 0x206c4fe8311102a 0xe4c67d4a678b1a 0x163c2e0835113e2 0x30843c188ed143a))) (q (q (w 0x209450284a918e2 0x299c0b6818b042e 0x74441381b513b2 0x1f4c4fe8311102a) (w 0x85e2c6881b0eae 0x1dc22c6c0e10fe1 0x1df40e581f3186a 0x27f4188881504ee)) (q (w 0x1d5c0b282c08ee3 0x2094333875a93e3 0x20540e881b50c72 0x8f23adc9fd0622) (w 0x1d6c0c5829f0026 0xc4440a82db03a2 0x1dc44f88cd913fa 0x1d6e18888151046)))) (q (q (q (w 0xb6c14f8211042d 0x1dc6188881513fa 0x27c613b83050ef9 0x1d5c533c2550581) (w 0x143a61ac311102a 0x15441df80eb08a2 0xcd40588745090a 0x1a044df89990f0e)) (q (w 0x1e3c3c1878d0dce 0x28144928c2106ae 0x205c2b6859b104a 0x12a4150864f1042) (w 0x20a4329881f0286 0x88411287570fa6 0x314c00580131036 0x1dc40e880910522))) (q (q (w 0x20a44f88c3505b6 0xc4440a89fd0eb6 0x68c10b821a81d7 0x276407589fd034e) (w 0x34005829c81d7 0x85c62289fc842f 0x1f4a148c9d901d6 0x295c30643358152)) (q (w 0x33040fb85ca88a3 0x1d5e34b8cb88d03 0x85c14b8c9919b1 0x276407588230312) (w 0xc4440a89fd0396 0x194c40f475b8522 0xadc4f38c4d0ee3 0x336411b87b30b3e))))) (q (q (q (q (w 0x62410b82970442 0x1f4c3ad898f104a 0x3ac327882312a6 0x7442b681cb13b2) (w 0xa44188881513fa 0xa461c984ee81d7 0x3362277c18b052d 0x1d6e14c829d030a)) (q (w 0xa723c3c7a51469 0xd6440c478d8156 0x1edc25386308f4b 0xf8c2fd49258cda) (w 0x1e744768a131646 0x18542cf86430f2a 0x264e4c9860c937f 0x279e52d8b3f19ad))) (q (q (w 0x264e175824d1325 0x166c0d780130eb5 0xb724f8c1850b2a 0x1c2c1f749fd8602) (w 0x1b7423a4c2192b2 0x30d65768919139a 0x5aa622c7e902d5 0x226c0b54c4d919a)) (q (w 0x22740ba885c98e3 0x33de06688009973 0x22c267cc567116d 0x33da67dc897072e) (w 0x1ddc5844cf781b6 0x28404a87e08eef 0x21640df886a99fb 0x1dbe188876e99ff)))) (q (q (q (w 0x34606880db0fe1 0x340629e853f1031 0x33f43ec809710bd 0x49c09587c49a07) (w 0x341645f816a8f8b 0x16fa683c8c902d5 0x291434f4d098726 0x342e1888650948b)) (q (w 0x34361ac804b07dd 0x1c0a687c0a10519 0x3446107820b0052 0x310248ec3111239) (w 0x8ac1984c41839e 0x3456678829c9a27 0xb34167802d038d 0xf5c2f84d178622))) (q (q (w 0x654133815c87af 0x12c44b4d198aee 0x33163908cc49a37 0x3aa50cc4371431) (w 0xc8c0754d1d862e 0xd641cb88d29a3f 0x234a690c3ed07d6 0x83c4b5886b02ea)) (q (w 0x34964bf88d69a47 0x8e2580cb0112fd 0x175c6424d27834e 0x1b40d482389a53) (w 0x4a441241a980e2 0xaa45b44d2b8fd6 0x7f40fb807096d3 0x57c0b68cac9a5b)))))) (q (q (q (q (q (w 0x34be0da81d30416 0x206a0bfc17f0441 0x17244564d31807e 0xe4c2b285d50b66) (w 0x34ce66588728b67 0x2ea269ac5010de5 0x18543214ba9856e 0x2d7617a8b5c9a6f)) (q (w 0x4742b184f11869 0x180419883fd06fa 0x194434f8a130dce 0x2b9c3704c35893a) (w 0xdf43364ae7865a 0x1914321860108a6 0x1b7c37189cd1426 0x1f042138ad09a73))) (q (q (w 0x26744d9812d1732 0x34e41988d3b9036 0x2b9c15a862d0562 0x20cc4538885186a) (w 0x18e432a88ad0aca 0x240430a89149a7b 0x18544994d3f8dc2 0x34f469f83311a76)) (q (w 0x19542cf88ad0aca 0x1a0461b4d3d8c72 0xbac4398d4183a2 0x159469e8d438c72) (w 0x4c440d4d45915a 0x1b9c6a4c3311a8f 0x229409b8d4b8d3e 0x35366a288af0ca6)))) (q (q (q (w 0x228c37784f31771 0x172446d83ab0ec6 0x17542d981e91126 0x17f4209840d080e) (w 0x2564509872d0c02 0x159445388850ca2 0x194c4528137115a 0x10346514763915e)) (q (w 0x35325dcc6010bfa 0x328e2cf8d450ec6 0x185457382b11a71 0x6d410581711a7e) (w 0x194c2ea88af0b96 0x2464509813718ee 0x221436e86e30d6a 0x167c45685651066))) (q (q (w 0x30d2573cca31092 0x221431c86551a76 0x285261ac833114e 0x4dc45286510a9a) (w 0x153661a88af0ca6 0x22bc3298d471149 0x285657383311a7a 0x5b4573c0a50539)) (q (w 0x270c15b820b0fc2 0x172c31981b50542 0x284c63b85d50c7a 0x1b8437186b51202) (w 0x18ca61ac59f0dba 0x284c4808c770c7a 0x34ec2cf86511352 0x30d431c86550666))))) (q (w 0x30c1e58adc986b 0xa7468a8007039e 0xadc3f0814b014a 0x1ffc61a82a11386) (w 0xbac17d865510e6 0x22a450a87630c72 0x21242cf88ad0aca 0xa159946)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(33,113259361722383),(100,15089733908563597959195),(101,990912328102273181),(104,85768014356507),(117,516126),(119,212523165492200682788326650029407069528578917757329434),(125,14832607381),(144,5756068777307792465944),(155,1835103),(157,119861197062287),(174,14905419600110310195234),(185,1612345298024587305),(187,1324087980348211239),(188,1324114368627277863),(189,1324114369164148775),(191,96768768680078),(212,62870562861605474578579596),(226,19949416053143706691321866),(227,10994736874783114616842),(228,10994736881380184383498),(242,11142603570144931602446),(246,109417084843002236905455690),(248,130307833036971),(267,12349530255),(275,202317387653161),(285,11879694480),(286,128658364219558),(293,2028404386284037923462673126932490),(297,11289668611578937106450),(306,1013428126947156118),(310,126034796609696959604080660),(312,851282596503937190),(314,16443162803),(328,120410617364555),(348,8412701700842472407194),(357,916185040805901156987932467227),(364,6936818044912748806298),(374,11585118260682304167978),(376,95663820357678),(396,2072671),(397,1072111691360620170398830813226),(398,10551947470165694996494),(410,968374535332282392),(416,14794739153262386675778),(429,1468220762757857351),(430,1468229558850879559),(431,1468229559387750471),(437,118761684885527),(463,12175256455500821782538),(464,12175328513094859710474),(465,6775141880085588885621298107613254),(481,3468267141473107181597),(485,129207784546474),(487,8412701699742960402574),(490,1135036313882042570),(491,138554371309709),(520,128655344099497),(523,8634058125027915120782),(527,8523422700980246069390),(533,1013422079767593006),(536,101167352037427),(543,12470404365078758055954),(552,229255959822386),(555,14905460158896376586274),(560,16443400371),(565,117659421892654),(567,73752592536779443454320793),(570,63144820480371908858827137961649733666),(573,4280072514897730527282),(575,4280113056093288677446),(606,119858445148206),(609,123159866687640),(610,819754099772031030),(616,15975159623998677270554),(631,1040432681274720431),(646,2028478672963555933725056765018140),(647,2515266406971510306941989988876316),(653,1139536064883155144),(654,1026942225773822109),(658,208915598762043),(660,1139536065151606984),(663,1139536064882999453),(664,2150183021712667094620374800023562),(665,4612122917624927993888),(666,67707741942596296788885536),(678,39050656730622101213425671267034726433),(683,968388282987135121),(692,194620672491619),(693,1884387),(694,1917155),(710,986391133133455388),(712,15235342503),(722,13872474018164653842471),(725,15638249672),(726,15638249640),(727,15638003880),(729,963830250285482059),(750,14020088509751536091181),(753,2515288693821595292415957181939756),(754,1139539913509396685),(757,138554371817676),(758,138554371817644),(759,130307833036972),(760,138554371571884),(786,16913440948),(787,9335115471769600229556),(808,28454928446),(811,1751936541212688394),(812,1860046026913366058),(813,1769950939722170378),(814,1787965338231652362),(815,14315123789751604543522),(816,1823994135250616330),(817,1842008533760098314),(818,15089887040847405711394),(819,16912392222),(820,3449143),(821,3837283089390395326496),(822,309517956149306867213540851746),(823,3547451),(824,227056936566866),(826,193138595101796551330933891082),(827,3318031),(828,3514641),(831,3514649),(832,1135036313881682090),(836,3514653),(837,3383583),(839,2547999),(840,3514655),(841,120411020517589),(842,3318049),(843,14499591230488700059682),(844,12212194965348715659298),(845,14794739135668052885538),(846,14499591248083033849922),(847,28991799358),(848,229255959691314),(849,3186983),(852,3350823),(853,11031603344631304355874),(854,61147003087371404818831084904031780930),(855,1666395639304904723),(857,3350827),(858,3383599),(859,231454983127096),(861,3468267135425726169102),(862,2744623),(863,3547439),(864,11326751249810657181730),(867,3187043),(868,18740564079058765385826326),(870,3121473),(872,3547447),(873,18740564079058765050282010),(874,3416379),(875,1058466322848465038),(876,11695686131284848214050),(877,10551929453568162258970),(882,1292567181674283040),(883,3547457),(884,3187015),(885,247613398103517356855681761290),(886,3219787),(887,14647165200672710262850),(888,3285347),(889,14942313105852063088706),(890,15052993570294320398402),(891,3318087),(893,3318097),(895,3187019),(896,3318099),(897,2028404386888390116774549011972106),(899,1053969321700163782),(900,3481935),(901,3514703),(903,14942313108601580388418),(905,522474187530043440),(907,15638143153),(909,175930249535529),(910,4219253764885110406635521900691482),(911,32039412254177977467813898),(912,3514711),(915,37783248892002355976142882),(916,7969889744139572134036),(918,3514715),(921,208915598762076),(923,111838108835818465202454612),(924,1040451375187288265),(926,127008761258150),(927,35062686128492424460894240),(928,3579091737047298670624),(929,114363102478407),(930,1540281106246066198),(931,225331384312137681361747558431),(932,4612208495364770873406),(935,1914089222441615402),(936,828762947891413043),(937,3449191),(938,1540281106246066246),(939,247604330274309425914276274210),(940,2028463815567242959403672777801746),(941,69823878640316744065187990),(942,3481963),(943,1040432681274695830),(945,4340742696351571833491537745387568),(947,11806195462790361382941),(951,1396148323836420134),(952,16979329054),(953,13872960449809457414240),(955,8412710711890890293448),(956,828762946816860199),(957,3449203),(958,98967590600734),(960,118761685901462),(963,563001636642340924),(964,1139539913509298381),(966,118209849516198),(968,4237642504136466479389822913818292476390613026),(969,9297978754050212732982),(971,57128644878783260614418486),(972,259998541189180248672323338274),(976,11812593815),(977,1657384043413250121),(978,927798153926205470),(979,102815746965565),(980,1026938926433222798),(981,202317052379184),(982,14757656497436332810258),(987,37782953726089375183700002),(994,1008885483583037465),(1032,127008761307319),(1045,15089733922307694649371),(1057,13355924648406880313355),(1059,1441220604396478496),(1061,208919893876828),(1062,14942272563556993196059),(1064,1026944424931295389),(1132,91277847263391892245962790),(1133,13429788191944845393964),(1134,11678122033),(1135,1504255607157899334),(1136,196819561537571),(1137,125359158403281),(1138,113813010628689),(1139,113813011112078),(1140,118211795869846),(1141,91276186993368266130579473),(1142,3383655),(1143,2629919),(1144,126458870440032),(1145,1035951069798907993),(1146,423372453860212768),(1147,10551947470165694996502),(1148,1058459725644046478),(1149,1058459725644292241),(1150,1589804757080735776),(1151,102816283074587),(1152,3449209),(1153,463919143889264672),(1154,3088753),(1155,1441184319908610073),(1156,1441204111319236625),(1157,8264979067335235330075),(1158,1026940026482163865),(1159,3088687),(1160,12215238719),(1161,1585320401054597151),(1162,206715971493976),(1163,8486484160886587252763),(1164,27716730942),(1165,128452353312716612721983535),(1166,423371354281492506),(1167,522469239727571000),(1168,3579091739248066805792),(1169,3579091737048506679328),(1170,62476251390326538038186455142729318434),(1171,522474188201197638),(1172,3383611),(1173,79171347423262),(1174,102816485294234),(1175,3481959),(1176,3948067154217207840806),(1177,522474187932762174),(1178,226507180802104),(1179,1058466873409683663),(1180,1040456873416392902),(1181,114363102445719),(1182,1026940026280878283),(1183,8412692695292820635790),(1184,184175177629744),(1185,24763940926),(1186,1026937277300465809),(1187,3547423),(1188,129758144512043),(1189,1058448728514674830),(1190,2515288693821595256373964144181282),(1191,91277699689437103546294314),(1192,101167352111254),(1193,101167352111257),(1194,32643948887896349575823374),(1195,1441185969377501216),(1196,28723363902),(1197,113813010628679),(1198,15089887043596721684514),(1199,792347517355601882278124781600),(1200,1058439924568932382),(1201,127008761258167),(1202,10551929453568162258958),(1203,1049439330438029478),(1204,128658364293286),(1205,91277847263391892245962766),(1206,91280762353385084899541006),(1207,15033565217),(1208,264949393987766175309473579026),(1209,4612167955269932269616),(1210,1657373596508954672),(1211,124522938512039454246830112),(1212,127558852591791),(1213,1013423728900579470),(1214,170427993702438),(1215,1441220604195176496),(1216,1711436585125765173),(1217,1058470170803519662),(1218,486445940266696752),(1219,4612167960218271416368),(1220,2629947),(1221,1040455773166624934),(1222,2028478670243140771177216585777168),(1223,1044962122311065775),(1224,123705259687960),(1225,4612208495364367933495),(1226,55314591967526261657600136),(1227,1139531114798727325),(1228,3514721),(1229,96768768655505),(1230,14631485535),(1231,37783211903933118354292761),(1232,2028448957264014187371642338213922),(1233,8412728729038447321295),(1234,1040449725382910154),(1235,15100510238),(1236,28186492990),(1237,1139531116141191322),(1238,3481903),(1239,1026944424327389391),(1240,138552827412575),(1241,14362984543),(1242,3383607),(1243,4280040975956712030240),(1244,2629943),(1245,199018786103370),(1246,3449175),(1247,37782916823601727037628476),(1248,9298217483320551882939),(1249,117659958689849),(1250,1040432131183337622),(1251,15975159617400802197518),(1252,1008923976489705526),(1253,2892119),(1254,3416445),(1255,123157516910649),(1256,123707272953910),(1257,963869287847886934),(1258,14315123807345938333762),(1259,1135006073687965820),(1260,1491007),(1261,119861197455510),(1262,3579091739247529934880),(1263,1062978718233223343),(1264,7969961829225159319755),(1265,11584834534455804092442),(1266,103366643630131),(1267,8375664084311025746090),(1268,4612208495364770594872),(1269,3416411),(1270,15369683039),(1271,113261375381550),(1272,69823878815958778800079017),(1273,1040432130981970062),(1274,1035947767908458579),(1275,138548934582331),(1276,4612109390880442679325),(1277,1058449279075868826),(1278,1139513522210095258),(1279,196819494158374),(1280,232756605736840407239085965329),(1281,2089335797133173826439968242941962),(1282,128649773473822),(1283,1053965465020031072),(1284,119861197529238),(1285,116560246309013),(1286,1666395640982986834),(1287,66196252509633430609363084),(1288,3468267126628559273998),(1289,3481969),(1290,64681442523051480488329264),(1291,32039412254177977467813903),(1292,13651113082135461191735),(1293,123159598211216),(1294,3383659),(1295,563008784206331978),(1296,127007553347726),(1297,11806195461140489961489),(1298,1062978720112394410),(1299,30226318708691662164000839),(1300,199569145921592),(1301,3383667),(1302,3039553),(1303,118211460325521),(1304,12416630957),(1305,1053962723422486682),(1306,208915598639164),(1307,7933032288087505485960),(1308,1715905546915610656),(1309,8486484158686758821927),(1310,203966655561808),(1311,3039543),(1312,65289669010057027776749704),(1313,226506375364664),(1314,3468267135425726201894),(1315,102816753819802),(1316,8523328098446211137672),(1317,4612208495364770857016),(1318,14564376787),(1319,247607957051759260403119570954),(1320,247615514018881117783834509330),(1321,206714092298296),(1322,4612113908224502456370),(1323,3416435),(1324,3088755),(1325,102816753819818),(1326,35062464758535447755767830),(1327,114363102060686),(1328,203418040418354),(1329,1053944579131490446),(1330,11437260581316170539030),(1331,6899915550115763650712),(1332,1950092727538876448),(1333,4612113908224703791159),(1334,1441185969310400544),(1335,125908511481958),(1336,206715098955832),(1337,1441182120482701337),(1338,8412692696942356586638),(1339,96218408665131),(1340,1058448728581857422),(1341,3652689537967054798858),(1342,1666385743700254775),(1343,9298217483319410770074),(1344,102266863534223),(1345,16443408563),(1346,3416427),(1347,16443424979),(1348,3468267142023601340458),(1349,2028463814962558657141726528421898),(1350,138552290484302),(1351,1058466323049865370),(1352,1711436585058926652),(1353,972895730905194646),(1354,1013428127551529110),(1355,1657393389530382384),(1356,15503999119),(1357,1058469622188712090),(1358,1026944424931451080),(1359,1058469622188753101),(1360,14430126247),(1361,8671005655271283835054),(1362,114363102478503),(1363,118761685573782),(1364,99517681959056),(1365,1013428127954157718),(1366,1026944424662982860),(1367,118211594543254),(1368,206716575481912),(1369,562998337436319794),(1370,1693417237404647449),(1371,1693422185206972441),(1372,14832845011),(1373,12986944728738331623441),(1374,1139539913039519898),(1375,1026938926232289433),(1376,1058466322915647686),(1377,6715263390866586460175),(1378,6715398548333900587023),(1379,1657384043480358991),(1380,2842911),(1381,563001636373905464),(1382,3468402267056396288026),(1383,3948017612972844769342),(1384,120410483581133),(1385,127007620407462),(1386,8634067138824709456076),(1387,4612167960768430080062),(1388,1630371791766306890),(1389,206715971362841),(1390,1026944424662892697),(1391,104576031414278396255133725),(1392,86441664356061815668711446),(1393,68916704768358342830153928),(1394,936845490254913676),(1395,101167352037529),(1396,12765709902292852490266),(1397,1013413832088191132),(1398,27918057534),(1399,106389051217824415813804064),(1400,1842027226665984034),(1401,37782510954694209008042013),(1402,12282306713),(1403,127558852665527),(1404,9335079442422691332250),(1405,4612208495364099768382),(1406,120960977158219),(1407,1855551773738893372),(1408,37782916774041237999517744),(1409,3468267141473241481242),(1410,4280131071041889566800),(1411,3468267139824309649430),(1412,14497276114),(1413,13960339658),(1414,113813011087511),(1415,203421664649298),(1416,11142585555746422120462),(1417,13652184952591946137682),(1418,15975159621249294188566),(1419,118211594469465),(1420,1657384043010449456),(1421,12349530290),(1422,8634058125577939419334),(1423,1657393389329047629),(1424,8670987648019868377263),(1425,196819494387782),(1426,8634067138824441004186),(1427,824256049930616982),(1428,986391685037965469),(1429,109413689344166),(1430,1044962122311065769),(1431,15571149026),(1432,15503999081),(1433,127008761307302),(1434,114363102445735),(1435,8670996659067816632520),(1436,12765561280205473407007),(1437,70730278001254219290099916),(1438,1585320401323024416),(1439,101716571013289),(1440,14631510227),(1441,28723388447),(1442,93694961032856553415655455),(1443,7674741838959682371724),(1444,8707921672962785788108),(1445,13577366647034503503951),(1446,1697891148406128672),(1447,932341891634348177),(1448,1040450275608510671),(1449,86441110967250403264249873),(1450,16617053857906804222989030279853965346),(1451,66498447071048940483936400),(1452,102266863665302),(1453,1040456873416532166),(1454,15089999657227509891106),(1455,127006076756118),(1456,2028466291749552967052931537059858),(1457,16617114724944771795730637837180223498),(1458,4612154436773059362848),(1459,259997634494815537700442308642),(1460,423372453524668448),(1461,14020088496556188598329),(1462,1058466873409659034),(1463,123616539322239865447612450),(1464,127000640020519),(1465,8523422699330979070151),(1466,145657470096019569166547312004427082432546),(1467,127008760971415),(1468,1666395640378646583),(1469,120960976576539),(1470,3468267126628559306774),(1471,120410886193306),(1472,30226503171629349320851490),(1473,1540278906014392339),(1474,252563344724350999822212415498),(1475,8670987640872774353070),(1476,1135036313881903306),(1477,8670987648019868516461),(1478,423372453860278304),(1479,1693417238545489945),(1480,129207783759947),(1481,120960976511003),(1482,120960976576587),(1483,837770698043064486),(1484,9298217483321558556876),(1485,127008090284215),(1486,563001634427633696),(1487,12765709898993713274909),(1488,103366642786331),(1489,544757697290793403921059741836),(1490,14430126223),(1491,127558852821031),(1492,1441205211233746969),(1493,1878069771875745884),(1494,1693555777816100905),(1495,102816552403098),(1496,1504255607157899278),(1497,1026938926769209543),(1498,981903480452710598),(1499,203424886317172),(1500,4103478690611591317482065249274616675207282722),(1501,6775131975356348764950071230414920),(1502,127008090284185),(1503,972895730301067417),(1504,12322848430735546228806),(1505,1855517135095595040),(1506,130307833053387),(1507,990912328907784394),(1508,62871706699349633019265160),(1509,1630361895557636173),(1510,127008090284182),(1511,1058469622188785869),(1512,11806479191216354689056),(1513,1441220604195110944),(1514,2028404386283927242998230869622794),(1515,846779546498138282),(1516,990912328907784267),(1517,2028384577127457100133599765872650),(1518,522471439153643582),(1519,127008761233513),(1520,65288783422205408773849233),(1521,8670983144970063831185),(1522,129758144544970),(1523,3800439155134609088574),(1524,708130114515642441191771029529),(1525,138553095790682),(1526,53199119357155448965939336),(1527,114363101438023),(1528,9298217483321558614223),(1529,71032509456159525985444042),(1530,6899906536318566621334),(1531,1044962122311327951),(1532,114363102445713),(1533,1058466323519676623),(1534,8117553798412569796813),(1535,1666395640982986802),(1536,118761685909711),(1537,262473514573395310948597170186),(1538,990912328907743437),(1539,118761685901393),(1540,127007486197935),(1541,972886933268275348),(1542,113261375111214),(1543,8412701696994047139994),(1544,6937391252185562137352696987500616),(1545,981903480452669641),(1546,1040445877025063113),(1547,9335115471769533120691),(1548,100949106390486919353589774),(1549,28412671625756449282711574),(1550,129207314809039),(1551,1058460275534569670),(1552,3468343710914586329102),(1553,123159866687693),(1554,12617969311018801094687),(1555,86441553801713007995387935),(1556,1026942225236975816),(1557,203421664428114),(1558,118761685827751),(1559,927843788289327131),(1560,127558852329623),(1561,563001634427650090),(1562,319902979937308250853273453642846646435887),(1563,11812593834),(1564,846779546699481242),(1565,9334894774494990540970),(1566,7969898751338826875028),(1567,837765749569536142),(1568,1139539913509134509),(1569,1139539913509036205),(1570,810742502202212376),(1571,102266863739030),(1572,702645111263797276),(1573,981868288160776281),(1574,1053941280395296874),(1575,833266548525547670),(1576,100949253964441708053258310),(1577,118209782366383),(1578,227056936435762),(1579,138548129734672),(1580,7600878270131204579382),(1581,1035927977034801206),(1582,53199082463666751791022216),(1583,1058470170803527855),(1584,1892581),(1585,128651249950750),(1586,127005405601934),(1587,127008761053359),(1588,96768768680081),(1589,842269348928299038),(1590,96218677321873),(1591,1026944424327389329),(1592,927840490828922958),(1593,1053944579802652841),(1594,202317388111920),(1595,202317388111919),(1596,12064621012759039246370),(1597,16617236419402998021066510551551901730),(1598,981843547941068830),(1599,104576031423286146071388186),(1600,990912328639144093),(1601,15638143161),(1602,13355929156955920621615),(1603,981853444753825822),(1604,1058466322915647630),(1605,1013423729169260689),(1606,436900844592824345),(1607,15638077608),(1608,123155503587415),(1609,123159664853081),(1610,83569393999902),(1611,9298212923638247186507),(1612,128104850071694),(1613,1053962173465305230),(1614,846820508149031752095234646038),(1615,117659958689855),(1616,7600878243190485016591),(1618,1612347497450889254),(1619,8670996655768945770638),(1620,96768767614991),(1621,9298194954321929101383),(1622,127008760987814),(1623,1135035757280157795),(1624,138553901154409),(1625,936862535235526801),(1626,8523233532751855911081),(1627,8707921672960638042284),(1628,8486430115490425069607),(1629,1008919575893114961),(1630,6863017558368784269462),(1631,114363102257303),(1632,1135036313881641130),(1633,128658296356969),(1634,129665559276916373820473366),(1635,138552827355222),(1636,13355924648408021327914),(1637,129205167063215),(1638,968375087236792473),(1639,1666395640378908759),(1640,8412728729038313152669),(1641,16913309813),(1642,1135006073687965813),(1643,124806650757288),(1644,8412557571359201657000),(1645,2028392006581302911773276692037642),(1646,981888085410529436),(1647,206715971493944),(1648,15235145895),(1649,1711436585058926621),(1650,1022435877098676374),(1651,68915671624569631903293594),(1652,96218677297297),(1653,127005942538418),(1654,8412557571909225906344),(1655,109413756493990),(1656,8412557571909225906343),(1657,247613398103517356856889974818),(1658,113811198918822),(1659,981870484633411611),(1660,1035947768244101210),(1661,8265123242997524987979),(1662,963853886832238615),(1663,8633913996085943459883),(1664,13825204315),(1665,963870386016215063),(1666,1008905284121591904),(1667,1035926881885814886),(1668,1630414672786972714),(1669,28454928443),(1670,826975079550868842794516340767),(1671,93694961032856553415557151),(1672,3367548648892281095422663763606074239930875922),(1673,1441185969645936672),(1674,8412557571909225906326),(1675,777516413555760094553181634604),(1676,14905496164052754554914),(1677,8265069139324829949967),(1678,63),(1679,516143),(1680,6774904233074746505169469876854798),(1681,6125867125761139547940346212507662),(1682,96723363782084074471358512),(1683,101716705263788),(1684,13356005718149585920047),(1685,126454038577185),(1686,8744693534779314937998),(1687,6125859696912126094461389175652399),(1688,963817602411536399),(1689,8670933581732514545722),(1690,1002769214442806694868157005890),(1691,208915598770236),(1693,623992812530675766900168507425),(1696,1135036313881764015),(1697,71032730794547316645347389),(1699,117654254436385),(1700,96721961212530328680759344),(1701,64681110441118608633856048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501412,get4 s2501412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c651caf519d9 0xcba676c8a90b96 0x1e0c37389191a76 0x185432a86330f1e) (w 0x34e645685650c72 0x229434f8d4714d1 0x34e44578653026e 0x26745f889b29a73)) (q (w 0xde41f488929a7b 0x17dc2b1866d084a 0x13c424e84530b66 0x1e1c49987490e12) (w 0x19540a78d3d0ca2 0x159444286390c2a 0xac415b87e1115a 0x8c411987c11a72))) (q (q (w 0x16ce50a88330b3e 0x1bd420686ad0aa5 0x1bd269fc4ab095a 0x248c30b8413081a) (w 0x26644808d3f122a 0x19444ac89a91426 0x22bc3298137114a 0xac41958af10b66)) (q (w 0x20cc45388851a72 0x19922d9ca150b3e 0x18dc3198d3f04d6 0x26a450989991202) (w 0x4dc452865112b2 0xc946a188af0ca6 0x229c44285b30652 0x167c45685651066)))) (q (q (q (w 0x8ac4248231045e 0x12b437945b3942a 0x34742d94a158956 0x42e085881a8b67) (w 0x87c1fb81b51a11 0x11644904d0980aa 0xad45dc84ab122a 0x351c6a5833304c6)) (q (w 0x1b9c41988a7110a 0x104c4d489010d3e 0x1944509859f0c02 0x248c2ec8a149a73) (w 0x28563288a130bf6 0xcba69fcd470665 0x159c2d94d459a8e 0x352e01481c88b67))) (q (q (w 0x353628285010de9 0x353e44983fd1a11 0xb340ec81b51981 0x2943f04d519a2e) (w 0xa844e182b70ebe 0x354e2d988ab12fe 0x246431c85651a79 0x21cc4568d530dba)) (q (w 0x34be69785ca9aa7 0x187c2d383bf0de5 0x190c32385fd0bfe 0x27345098d2f0baa) (w 0x1b7436f86e30d6a 0x7640e98cc09a5f 0x25fc38d82b10cca 0xbac6a988491a5e))))) (q (q (q (q (w 0x20cc453888510e6 0x22b431c88ab0aca 0x16cc2b4874d0e96 0x27c44e186329a5f) (w 0x5b42ca8cad0b3a 0x172c0da81cf0416 0x16cc45585651152 0x1b8448086dd0d6a)) (q (w 0x89c5ae86429aa7 0x20cc4538d530baa 0x21242d985690e9a 0x22b431c8d2f1a82) (w 0x284c36f89cd0aca 0x18e46634d538dc6 0x1d6a6a9cd531aab 0x1f8433281d9014a))) (q (q (w 0xad44e182b70562 0x20cc45488a70542 0x16cc2b4874d1156 0x82c6a5820e9aaf) (w 0x24046aa86329a97 0x32b40b68d4b0d72 0xbe433281910b52 0x354c6ab832d05ea)) (q (w 0x34bc1618d411092 0x22ac2b28833114e 0x1d3435988ad0c72 0x2bba35cc5b30ad2) (w 0x141469a4aef895a 0x34d609b89189a5f 0x1f84573c18f15cd 0x199415282b310be)))) (q (q (q (w 0xa8419882f505f2 0x351c41988a71a7e 0x350411588489aa7 0x9044b3885e9aaf) (w 0x6046a882ed0b2a 0x7343c789d30cde 0x17d42e58633036a 0x18e445585650baa)) (q (w 0x15a43a686b3115a 0x60612d88490b66 0x263c6a8824310bd 0x27a43cf859d0cde) (w 0x185415881811302 0x159441988a715e2 0x1acc45686391156 0x15a43a686b905d6))) (q (q (w 0x1ae411588490b66 0x6046ab88728303 0x1ae445686390aca 0x1ae62eb8d368303) (w 0x259e0c086df139a 0x175c69bcb310bf9 0x6345994d518aca 0x114c2d386f49667)) (q (w 0x16fc31a86330772 0x30dc0da87330c2a 0xc941158af11092 0xbd42eb8d51044a) (w 0x27344808a1312ce 0x1b7c37086e3143a 0x20cc45388850dba 0x259e0c085b31156)))))) (q (q (q (q (q (w 0x2122292c5250301 0x16544c7816d11b2 0x1afc50985fd0b3a 0x270c292879f0f3a) (w 0x16cc455856512fe 0x14960c085d712ce 0x104665684110435 0x62c42f89c30edd)) (q (w 0x1e7c368841102da 0x89411588490d72 0x16cc45585650a4a 0x21cc17581810b62) (w 0x16740c785948a4b 0x1e7450985fd11b3 0xcb44e18cc70c86 0x18e42d988ab0aca))) (q (q (w 0x355e0c085d712ce 0x62c656815f13e1 0xa34087881a93e3 0x27a42ce859502da) (w 0x27c442f89c3065e 0x1e7c3ca86d11232 0x8ac35c88490c2a 0x159445485d71aae)) (q (w 0x259c29285b31156 0x1e843af410f8302 0x2cf46a785528d73 0xc9c59886329a9f) (w 0x1db44808d550aca 0x22ac0c0810f1aa2 0x22c2224d578b66 0x26740708c810202)))) (q (q (q (w 0xccc15b87e10296 0x195432084f11aae 0x355448c85d70c72 0x259c17182fb0ffe) (w 0x259e292810f0302 0x259c3ce8a131a6d 0x175c2d988ab0aca 0x1da46a849678302)) (q (w 0x16cc0c088ab12ce 0x34de0bd820a92cf 0x26741c985190195 0x354650e89190b7e) (w 0x16746aac18d0b29 0x6d46a887830c66 0x8ac4248615186e 0x22ac2b286550bae))) (q (q (w 0x149417d87ff0c72 0xc9411285b30302 0x1ae2087c10f12ce 0x62c65681ab035e) (w 0x22ac2b28181931e 0x56c0bc45258b66 0x26d4126876f1a2e 0x270c42f82011252)) (q (w 0x1d3435986a90a4a 0xccc36e85b30ad2 0x22946a385251386 0x56e08788af0ca6) (w 0x32b44b3c16d0edd 0xb9c17286650322 0xccc36e89b502b6 0x22ac2b28833114e))))) (q (q (q (q (w 0x217c32988a51a8e 0x43c45785251386 0x56e2d985690e9a 0x1b744da817912f9) (w 0x2bc41728243065e 0x1d34354815b0462 0x16cc41988a70ad2 0x194c4528d470402)) (q (w 0x22bc29289c310be 0x259c208415b821e 0x26a45b48669044a 0x217c4e1815b0b62) (w 0x22ac2b28d470a4a 0x194c45281370b66 0x56e439810f115e 0x22bc121c6531a69))) (q (q (w 0x3522292c10f0823 0x194c45285250dba 0x22bc0ad88490456 0x16a43b146a9821e) (w 0x1aa417382e50cca 0x20cc45385690e9a 0x212411588730b66 0x224a354c10f02b6)) (q (w 0x1674300840706e2 0x82c0b6859b0b2a 0x246434f87690d7e 0x212411586a9037e) (w 0x22ac2b2887302b6 0x194c45281370b66 0xd3a0adc10f115e 0x224c225878912c6)))) (q (q (q (w 0x104c20389c30de6 0x1b744bb8d3f081a 0x22a445388850a4a 0x351c09b88ab0aca) (w 0x43c4578653114a 0x16cc2b4874b115a 0x8ac66588488d53 0x56c45686a9044a)) (q (w 0x12ac30b86308d53 0xad446c87639772 0xcc420989c30562 0x1da43c189771a7e) (w 0x229c44285250dba 0x16cc45585651066 0x194c4528d47026e 0x5e23c4c10f115e))) (q (q (w 0x197c4be88d98d46 0x8bc319826b0c0a 0x25f24b1c2310456 0x5b41dc84ab16aa) (w 0x16546a785bf1246 0x16742d385f50bf2 0x1944368875d12c6 0x20cc45388850d3e)) (q (w 0x8bc3548d47026e 0x1e0c39d885f0462 0x1b746a28c37036a 0x22ac4f889c30a4a) (w 0x1f0445485650b66 0x89432988a50466 0x1e24115884902b6 0x2572087c10f115e))))))) (q (q (q (q (q (q (w 0xcc44ab82e705ca 0x3264656415b8456 0x33bc2cd45258b2a 0x1aa62ca8cad035e) (w 0x327c18a89f11091 0x16cc45585651152 0x43e087831110e6 0x24622d9c03117b5)) (q (w 0x331c48a47899a7a 0x1b743c18bd30a9a 0x604455859f0f12 0x18e46a088731a86) (w 0x257627488a28a9b 0x10bc26a839309e2 0x27345068ad90e66 0x1dac3a48a1d1456))) (q (q (w 0x175c2fe8cc70ed2 0x43c31c854d115a 0x13560c088ab0b3e 0x194c09b8d391149) (w 0x60445584d5115e 0x172c0da82ec89ab 0x16a42ea84530cda 0x190c32286350b4e)) (q (w 0x27344808cc70c66 0x1b7436f86e11252 0x35046a18873065a 0x18e442f8833110a) (w 0x6ec30f8b6685db 0x2f2c32189810bfa 0x28744e68a130b7a 0x2c0436e86df0dc6)))) (q (q (q (w 0x15362eb82eb12fe 0x187c1ef85a71515 0x17f401884cd0772 0x16f45488643152e) (w 0x24644e68a1315b2 0x1b7436f86e3143a 0x26724b1c5d7065a 0x16f40da82df01c2)) (q (w 0x16f24b3ca1d1232 0x16ce2eb8ad90b66 0x16742cf8d551155 0x1ffc4b387690bfa) (w 0x21cc4b182e305f6 0xbb445685d70a9a 0x43c41988a7110a 0x351c09b8b6885db))) (q (q (w 0xbb44578653114a 0xbb626a885f1386 0x1e2226ac18f0d51 0x34ec34f454d8c72) (w 0x33b40da88730636 0xc6e31c88490b96 0x17f4354c62b0c85 0x1f8418d85d51303)) (q (w 0xcc419682a1056e 0x153436e87690f2a 0xadc67687e08637 0x13544558c350542) (w 0xc6c17588731092 0x16a463d85fe89ab 0x2f743b4844f0b4e 0x34f448c8afb0e92))))) (q (q (q (q (w 0xbe466384d50baa 0x229c442831b05ea 0x195431c810f1066 0x1c9a18dc63905da) (w 0x18cc31b860106fa 0x5bc4558b2f0b3a 0x172c0da820b02ea 0x212441988850baa)) (q (w 0x284c370890110be 0x2cc445544d58dc6 0x284c26a8c770bfa 0x2db226ac8490dc6) (w 0x26cc28c854d81c2 0x1ffc48c89f1933a 0xcb44bf82fb10e6 0x17f226ac6b509aa))) (q (q (w 0x22aa31ec6330c7a 0x18f42ce859f165e 0x1b743b48783065a 0xc6c4e1865509aa) (w 0xc6e31c82ed115a 0x106c2ca805d1621 0xf7c2ce85a71156 0x2a5c2fe8c77076e)) (q (w 0x1b9c50986fb0662 0xad43cf879d02ba 0x22144b186430562 0x175c0878833114e) (w 0x259c3ff405d8a8e 0x331c02e82e305f6 0x34a42de88730372 0x1ad450e891915b2)))) (q (q (q (w 0x1762eb8639021e 0x6e62eb86a912c5 0x228c1efc4451901 0xefc379844b09f6) (w 0x1ffc663864109e2 0xbec17c815d10e6 0x169c0dc82f505d6 0x1e5454b85fd044e)) (q (w 0x221432a805d0ed2 0x21240878833114e 0xc6c2eb863905da 0x6e601d8c8880bb) (w 0x248218dc05d0821 0x1bd445184ab09e6 0x21cc4c1815b0756 0x212441988a7110a))) (q (q (w 0x33b42f38ca282b7 0xadc44987e102b6 0x103420984070542 0x22a46a389770666) (w 0x1b7432988a5026e 0x270c6a3895682b7 0x212418d86dd02b6 0x22bc32988a505da)) (q (w 0x34da0adc8ad00ba 0x2572208c65f0d46 0x13c421784cf0726 0x295c490860b0b76) (w 0x18bc31585f30eba 0x22143b1865115da 0x4dc0878833114e 0x255c15a82b10662)))))) (q (q (q (q (q (w 0x194c45284131a8e 0x229409b8d4712ee 0x1e0c3b486dd0ca6 0x174457815b0636) (w 0x252a02ec2ed1092 0x171c1fb415b80ae 0x10643e0805513e6 0x113c3db42ed87fa)) (q (w 0x240451a86430c66 0xcb436f86e1139a 0x92414b82a10637 0x331c305860d0482) (w 0x43c41988850316 0x2672267c8af05d6 0xff41f188931582 0x42c16743e386a2))) (q (q (w 0xcb415082970482 0x2d9430087750dce 0x2c8c2c5816d07c6 0x246426788ab0b3e) (w 0x23b4494810f05d6 0x26ca085c8af1456 0x24642b5818b02b6 0x22b4121810b10e6)) (q (w 0x15343ff410b9092 0x13c427b85091146 0xf8e6638b7882b7 0x133e42f8a2b021e) (w 0xc6a26ac0551911 0x90412282db05c6 0x2214663860b0c1a 0xc6e457810f1066)))) (q (q (q (w 0x153617d89f10ffd 0x270c0e88a2b0635 0x90c42f84cf10e6 0x22b402e88490216) (w 0x224c20283408217 0x1edc49b87150c02 0x132c22788a3087e 0x190c32285df09e2)) (q (w 0x1b7c37189cd1426 0x10bc41988a7110a 0x83c088881a8637 0xcb4150829702da) (w 0x904124831b17a6 0x331c305860d0106 0x246451586b5021e 0x1d62088c8af05d6))) (q (q (w 0x94a265c4cb089e 0x132c51a82f50d82 0x2eb42d385df0bc2 0x273404186010bfe) (w 0x284c37089010dbe 0xad433644cf8dc6 0x17f4226837d0562 0x132a2f3c6310c66)) (q (w 0x169c2f98641077e 0x240450984cf0bce 0x1b7c37086e3139a 0xa8467544cb8106) (w 0x15362a68136899f 0x90426584cf0659 0x15ac663860b0c1a 0x43c41988a7110a))))) (q (q (q (q (w 0x22bc439854d0502 0x44651589190222 0x9142a6831b0659 0x182c30688730106) (w 0x22bc0878cc707c6 0x217c51589191386 0x42c121805d0222 0xbb44494083915a)) (q (w 0xde41d1410b880e 0x14140ad8d4d1126 0x22142aa855309ee 0x44638288ad114e) (w 0x15b20adc0531441 0x17404182438b62 0x1f84573856a8107 0x174176c9c3056e))) (q (q (w 0x20c36e897f0542 0x11345ee431b915e 0x353430d89210997 0x44420684130dea) (w 0x19446a38d530e12 0x229c4428137114a 0x132c3db4111821e 0xcb431a82f50a9a)) (q (w 0x132e0878833110a 0xadc3f08ae71385 0x180426584cf8542 0x1e0c3b486dd0bfe) (w 0xc6c43988af0106 0x13c457d44cb998e 0x4742f9849d0ac6 0xccc31986350a9a)))) (q (q (q (w 0x132c26783fd065a 0x1cec36e8111198e 0x21cc45780830f06 0x1742b588ad0636) (w 0x34fc15082ec8223 0x1740888653114a 0x17412180830dba 0x28ac2fa893480bb)) (q (w 0x217c4e183e31326 0x20e66388af021e 0x44631987890f05 0x113c25883791645) (w 0x1e1c5ee8933125e 0x2bc43928d3d1a16 0x167c08882b70562 0x331c04181811156))) (q (q (w 0x21240878833114e 0x19542a3805d0456 0x162a088c8af05d6 0x22b2121c59f02ee) (w 0x266a088c8730222 0x2124112856b0316 0x17411987c10456 0x2d3c44941118222)) (q (w 0x2c8c2c5835502da 0x20a176c59f021e 0x332c02e88730222 0x1741158849044a) (w 0x236432f4111915a 0xcbc3b7831b85ca 0xf8e34f86e70da2 0x16040c0885f1386)))))))) (q (q (q (q (q (q (q (w 0x4dc42488a51a8e 0x8ac11881110ca6 0x229c419805d045e 0x132e1e285e28963) (w 0x2b1c59e89230956 0x88402a8893080e 0x24bc2c582ed02da 0x2464328873b0ed2)) (q (w 0x89408788a7110a 0x18e411987c1045e 0x194c4528d47026e 0x17411588490222) (w 0x12c4267c8ab0b3e 0x1bd41dc8bb08963 0x15425584ad1126 0x88449189dd0076))) (q (q (w 0xb940c5810b15e2 0x22141f1832f10be 0x8bc1128833114e 0x351c11987c10462) (w 0x160402e822b1092 0x1944384869f0dce 0xa8435c89c28217 0x8ac42482250216)) (q (w 0x101c1ad410b80ba 0x12c408584ce8a9b 0x194c4528137115a 0x21241128d330222) (w 0x42e456805d0456 0x224c50e84251a11 0x1d2432189bf0f2a 0x175c1758655198e)))) (q (q (q (w 0x2124112810f0c72 0x17411987c10456 0x2852088c10b0b3e 0x90c35386f70a9a) (w 0x351c4978b2305da 0x194c09b88a50ca2 0x229c4428111115e 0x1f041188225021e)) (q (w 0x167c140810b0466 0x8ac42481811156 0x28742d944b180ba 0x190c4f487950562) (w 0x28a42d944cf8bae 0x331c26782f5064a 0x43c41988a70c72 0x133e118822b045e))) (q (q (w 0x1a8c328892f0485 0x20cc45382b10cbe 0xa04118822f021e 0x133c4578653026e) (w 0x604455859f0962 0x174085822b1092 0x1a9430c86968a9b 0x24bc48082430c66)) (q (w 0x20cc45386511352 0x8c4115822f021e 0x194c09b859f00ba 0x12c4267854d115e) (w 0xa040c088ab0b3e 0x42c02e822b1092 0x90e02a89b28303 0x60402e86390105))))) (q (q (q (q (w 0x22946a383e28107 0x20c4578653026e 0x8c41178833114e 0x270c42f805d0456) (w 0x103450a40838302 0x185c578815d0dea 0xbb431982e507c7 0x1b9c4978901065e)) (q (w 0x1a7c32889a91a8e 0x22bc3298137114a 0x2214041859f0222 0x8bc1128833114e) (w 0x1f0411588490462 0x270c085805d0466 0x188432140838302 0x1d744e685b305ea))) (q (q (w 0x4462eb865115da 0x8ac424822518cd 0x19643c144b180ba 0x331c10f8633036a) (w 0x18e42eb81110486 0x8940878833114e 0x8ac4248231045e 0x42c02e82330f82)) (q (w 0x167c04181811386 0xf8a041c4b11156 0x240417686330c32 0x221432889a9125e) (w 0x8bc1128833114e 0x42c11987c10462 0x22ac2cf81811386 0x22946a381370962)))) (q (q (q (w 0x212404188af0ca6 0x16c42b6805d0456 0x1d742de405d8216 0x12ac256866c8107) (w 0x43e02b8a628217 0x62c088c2a10861 0x90e0c482208303 0x85c12142ed80ae)) (q (w 0x17668e805c87c7 0x1a7a218c0d70cad 0x4c45c644b189a2 0xeac4ce44cf8a72) (w 0x107456844d19366 0xd2428a8bfc8a9b 0x8760da821c8b67 0x33ca2f1c41d15b9))) (q (q (w 0xec10e45e7881a 0x1966351865e8be7 0x21a354c74d0ad1 0xc444f1408788b6) (w 0x1ad6126891c88b7 0xa22360c22b1739 0x10c236fc2ab02de 0x1b8e32f843181a6)) (q (w 0x2a2237bc09b0cad 0x10fa37dc311037e 0x1b74196443f8e02 0x15a430c860c8e2b) (w 0x1982392c74b02ba 0x340c40d4759808a 0x7ac0fb85ce8ec7 0x1dd62b3861083ef)))))) (q (q (q (q (q (w 0x2cb23c4c2b51299 0x5b414d479d835e 0x21261c983f49067 0x159c5768a850b81) (w 0x24a6025831c91b3 0x203249ac3111231 0xaa43fb495d8c2a 0xbfc18184c492c7)) (q (w 0x264e1a8859892cf 0x37e32e868301bd 0x88232ec84b05b9 0x884178468380ae) (w 0x89401d816d040e 0x26fe02b8c649097 0x97c17ec6d905f9 0x17a62f485ce8db3))) (q (q (w 0x197a4e1c2fb0ff9 0x11c06f49e38546 0x27c60e88ce893d3 0x2e7a50ac1cf0bd1) (w 0x101c3df4a29886e 0x8d410f4a898832 0x204a580c1cb1517 0xadc3ec4b119942)) (q (w 0x5b44c94b2d8552 0x340c04c87d29327 0x12c08c409988e2 0x5f41104b2f812e) (w 0x8ac47a4b31846e 0x250e4a18600969f 0x1aea5aac3b90e3d 0xbdc33246bb82ea)))) (q (q (q (w 0x2d9e15487b896cb 0x2c622e2c5c51789 0x321c4144b198456 0x141c28186f496db) (w 0x2e7e06d8b7c8a0f 0x12c434882050639 0x36c1758959173a 0x15dc2b986309773)) (q (w 0x5b4150829c978b 0x2e325fec20f0666 0x21825c6c8130552 0x1baa61ac8a30142) (w 0xedc26e4c6581aa 0x13d457689dd13d6 0x14c0c78a4898cf 0x40a524c019014a))) (q (q (w 0x73c2e54c7b8066 0x32265ae8d4c990f 0x3fa64cc0db10b1 0xc2c63d4c9f806a) (w 0x328604480ba98f7 0xc2604483090201 0x28a5f0c2bd17c1 0x8ac5b440a38cfa)) (q (w 0x2ee618b8bb88cfb 0x2e0626e8b8109b5 0x331e15484a50c6d 0x1df22c7c3590b1d) (w 0x227a674c30305fe 0xaa442e4ceb8bae 0x33ce15484c499db 0x312684c6e70659))))) (q (q (q (q (w 0x4f41e14d178116 0x20d444389a09a53 0x13dc45c49a19166 0x2f7c5634d3391ae) (w 0x61c2cd4bdf86a2 0x34d621986ea830f 0x137a56fc4f915bd 0x5aa1cec0d9073a)) (q (w 0x2b7c3fc4d3783d6 0x5d46524adf90fe 0x34ee66f887c9a73 0x20a269ec0110179) (w 0x205269fc881063a 0x2b826a1c8710096 0x17544aa4d45824a 0x50c3e94955836a))) (q (q (w 0x12bc3ef41438262 0x352620389229a8f 0x5aa6a7c8b502d5 0xfc3dd4d518f92) (w 0x355625787ee9aa7 0x351a257c4af0fb5 0x355e2a88553080e 0x50609781410fa5)) (q (w 0x5043d9812b0f5d 0x356667588a08283 0x356e30087b70bfd 0x46408a804b185d) (w 0x34fe69f88ba9abb 0x357e44080db1175 0x131a6b0cb5b0931 0x347c6ae44c78692)))) (q (q (q (w 0xdb45378d609abb 0x257448a88089ac3 0x22040df88d69ac7 0x359e64783f89acb) (w 0x35826b4c0111959 0x58465a4d618b02 0x35ae2bd8592996b 0x290a6b6c36d0931)) (q (w 0x35be2cf8a439232 0x250a6b8c3ab1305 0x175c57d49438b3e 0x6140d585949ae7) (w 0x35d62848732830b 0xd241d483d5178d 0x17ac1e88d2c9aef 0x7f41eb45ed8bda))) (q (q (w 0xf5e0a98d1883fb 0xb3a04cc2810131 0xc4416842cf8622 0xb4e18882d285a3) (w 0x25aa166c3110599 0x150460c496b8622 0x314629e8c509833 0xe7229cc5391a89)) (q (w 0xc845f4439d8a7e 0x34362a08d0c97d3 0x288a29bc53715dd 0x5545ed4a23862a) (w 0x2f6e0aa8cda95df 0x2cba265c5750995 0xc7c35d45418a82 0x19f618f867c8d77))))))) (q (q (q (q (q (q (w 0x348a581c3111605 0x14ec6904b2f8622 0x2da61898b688a77 0x306a125c1570495) (w 0xc442584c1b8a8a 0xf0e18883c28963 0x2e32610c53d1841 0xc846874b8d81d6)) (q (w 0x29961888a6499b7 0x1b7a4abc31512ad 0xc845a246df863e 0x31fe29e8c7e968b) (w 0x133a2a0c3230a81 0xc8c60d44cf862e 0x14f629e8b808647 0x111422f83491649))) (q (q (w 0x175c4614b259466 0x1e963d288249703 0x32c260dc4a90f5d 0x1ec2687ca431596) (w 0x4843e94127824e 0x48408f81268243 0x49e1ac88b6823f 0x245268cc1fb1981)) (q (w 0x32b2482cc75120a 0x129443b4d218316 0x43d64d2390e6 0x34b630a87ee8f5b) (w 0x351646284a5115d 0x654018826317b5 0x16ec2de86430c66 0x28744e689010b16)))) (q (q (q (w 0x1da43b5876d11da 0x175c2b386150bfa 0x215c42988550b3e 0xc4577476b909e) (w 0x35e610983f695df 0x35a23c8c66d0f21 0x2fdc4c58d61034a 0x358606682ce834b)) (q (w 0x22da6b4c6bf12d5 0x25b44134d7b98ea 0x1fc409987b292db 0x341208fc11f0242) (w 0x2aea090c9d3094a 0x64c5ed4133825e 0x162c2de803104be 0x159c50f86430c1a))) (q (q (w 0x213c3b588550bae 0x28ac50e88ed0b3e 0x24543c289cd0f06 0x5aa3b5c61510a6) (w 0xadc481484f8396 0x2156115820a90a7 0x240e1b089ab069d 0x1fc255dc16d16b1)) (q (w 0x20625edc13d0262 0x148c2754d7d8262 0x360609888249aff 0x18426c1c2e70cc9) (w 0x1dd26c2c15702b2 0x70c1684775886e 0x36262b38cc89b0f 0x209c5028cc91031))))) (q (q (q (q (w 0x4c44114d8b903a 0x34d621d8d349b1b 0x363e41385431159 0x340440e85451129) (w 0x260c1b8856a9a03 0x25a24c1c3ab0dae 0x11e423f4969831e 0x11e6482847388e6)) (q (w 0x175c2cf8a050cce 0x26c42a188250456 0x363c09b865300ba 0x167c23c446b88d6) (w 0x20942b386670bae 0x17411289b10a86 0x11ac0c482210ca6 0x26cc6c7813712d2))) (q (q (w 0x261c333847288d7 0x150c412859f140a 0x4dc329805d1362 0x237410b82a11b1e) (w 0x11ac4d9805700a6 0x11ae235856d1532 0x85a23cc6531731 0x166436b8c8f035e)) (q (w 0x15ac23fc18f06e2 0xeac585841d08f2 0x11ae09b89b308d6 0x261e1d28a8107e9) (w 0x159c2eb891b0f15 0x334c48dc59f122a 0x10ac46488cd11a2 0x10ae24e8137155a)))) (q (q (q (w 0x2a54215841d130d 0x2ac1b78499026e 0x624087498788d6 0x226a4c3c987021f) (w 0x2eca540c8230a8a 0x2ab458484990882 0x214c3e94bb3826e 0x2a3448d88a09b23)) (q (w 0x246e6c88545113e 0x364641285451139 0x175c11586671209 0x1f7a6c9c8271052) (w 0x364c2a28d958252 0x126424e891b9236 0x27bc5ac801504ca 0x311c6c880ab026e))) (q (q (w 0x11ac0558319130e 0x8342da8610930f 0x1afc2cf864f130a 0x29c43c18a2b0f1e) (w 0x8b462b8bfe8b6b 0x29c43c18a2b0b6a 0x16d453088d68b6b 0x16d653887831456)) (q (w 0x23523b5c76b10ad 0x9043b585b51566 0xec10b829f0542 0xe942ab83f5154a) (w 0x261c161842b083a 0x10bc09b8a950632 0xdbc24c849d155e 0xfe21fac46b0156)))))) (q (q (q (q (q (w 0x12641fa80570aba 0x11ac055813706de 0x364448d89ee87eb 0x209c3338bfe8857) (w 0x1dae5468bfe8b6b 0x28ac2da8545113e 0x9041508a710f06 0x10ac0c48c53053a)) (q (w 0x2ac09b849d0972 0x1514546442b9b22 0x28ac48085b50c66 0x167c4ab86dd0dc2) (w 0x47c50580bc8b6b 0xf1c63782b901c2 0xd241a1811d0ac6 0x27ba08fc1370a2a))) (q (q (w 0x213a2dacd910b6a 0x213e1108223034e 0x954150811f0b6a 0x2414f829d0482) (w 0x10ac24c8015001e 0xc641fa8a811766 0x47e23580ab130e 0xc663e985450fbd)) (q (w 0x47c0c783730479 0xeac2e8411f88d6 0x59c2be8a8103a6 0x2ecc1d48b8683a7) (w 0x2ac08f856b03a6 0x11e454041d388d6 0x2c2a11ec1371766 0x17a21fac137135e)))) (q (q (q (w 0x2ac14c8cf105ae 0xb5c660442b8696 0x82a2daca15053e 0x12740da8637121e) (w 0x5ac24c82a114b6 0x5b40c180150856 0x167c50a822b0b6a 0x194c1fa8d9113de)) (q (w 0xd2c1a48a9b0752 0x4dc32781d3047a 0x11ac055811f0ad6 0x2d640e883ca83a7) (w 0x15ac0e98189047a 0x47e23580ab023e 0x57c14d875b04b1 0x15ec2d78c8302c2))) (q (q (w 0xdcc2cc84b703a7 0x2ac08f818f1736 0x267408fc13708d6 0x22dc29f8824847b) (w 0x22ec29f882887eb 0x47c5048d008857 0x22d208fc23d0156 0x298211ec8230a7e)) (q (w 0x1514450446b945a 0x14fc3e945b59052 0xadc33545d18fc6 0x20923adc64f0b3e) (w 0x283242bc8ab0a86 0x249c3c1847d1456 0x28143338473122a 0x11ce6c785430b3e))))) (q (q (q (q (w 0x18c41a8842f162d 0x28ac4808b23141a 0x159c3ca879b11da 0x2784274447d8b3e) (w 0x246e50f83f4921f 0x209a4c2c5671645 0x1cca4c3c8b90a7e 0x159c56c49e188fa)) (q (w 0x175c2fd8769143a 0x209c2a2889e9417 0x28ac2178a0c942b 0x17ec1c9876909d2) (w 0x175c2cf86151416 0x296448a4a95942a 0x296624e8615141a 0x304a4f0c61513c1))) (q (q (w 0x118c05e4aa5896e 0x249e5f78926955f 0x23346698567143e 0x334c2eb8b049567) (w 0x2c162cf88cd11a2 0x28f62eb8a3d1419 0x255a58bcd6b16b5 0x122c3834b5b856e)) (q (w 0x21c42a288148e0f 0x35ae11585fc970f 0x1eca4cfc64f133d 0x26ba6c9c7bf0a8a) (w 0x150c40a4d978882 0x1e7465a487390e6 0x204c2a2885c996b 0x193c3644545823e)))) (q (q (q (w 0x36661b989388d93 0x26cc09b8a81096e 0x16740b685969b37 0x113c44c8a268b2f) (w 0x296450f837707ba 0xed42388a9513c2 0x23b45918a81155a 0xab424e8a710f06)) (q (w 0x26cc09b84b90632 0xf7650a85670a8a 0x287e3278a390c85 0x366251ccb091365) (w 0x296654089b30686 0xd3c1b38c2d0e79 0x366c51c844114b2 0x28e239ec9b31502))) (q (q (w 0x1e0c5158a0d085e 0x36442cf83dd0c66 0x185450a856d0e7a 0x4dc15486530b6a) (w 0x10bc62a43dd8a8a 0x2ab431a8a9f0f06 0x298239ec137093a 0x1b7424a8a2b085e)) (q (w 0x474364832f0122 0x934175873d0ac6 0xaa430a81370c9e 0x159421786708d93) (w 0x18d452c8a9f0f06 0x26cc09b849d155a 0x28b430546719502 0x166c4f7856514e6))))))))) (q (q (q (q (q (q (q (q (w 0x4400583191296 0x10bc5e68373014e 0x19c42b1811d1472 0x15144d981370552) (w 0x175463b89ee8ce3 0xea41e585c903a2 0x255c0e88c0c8e7b 0x28e4273811d14fe)) (q (w 0x1cf455689c10ac6 0x1e3c3c586e71426 0x36442b5859f0c66 0xf743648b870ce2) (w 0x194c2da86150552 0x2a044d981370c9e 0x11ac4bf46718a8a 0x1dfa235c2a9049a))) (q (q (w 0x27bc3058043138e 0x173c4ef8565036a 0x193c1e383d10b92 0x364409f875a8d93) (w 0x4405385990632 0xd3c5d9838b0706 0x8cc2358b870d92 0x10bc2208c6f1b26)) (q (w 0x4dc2ae8a390c2a 0xff42a28a811366 0x16d218cc3dd0ce2 0xc6609b83190ca6) (w 0x29aa1c1c3a51559 0x47c2a188130552 0x11ae58288c887bb 0xe0c4648ab311a1)))) (q (q (q (w 0x15b40d28137093a 0x13a424583f28707 0x4dc32983190706 0x2b0424589368707) (w 0xc6460083190706 0x204c2a1885e8707 0xf744394671823e 0xdc458b43dd80ba)) (q (w 0x1742a18473104a 0x11ce1c183190ada 0x134618c84d117e5 0xe0c268865308e5) (w 0x163416e4473826e 0x1ada268c2e305f6 0xcbc25086e10f6e 0x9142688a1f136e))) (q (q (w 0x203c3338a550482 0x150c1ee82a9102e 0x194c02e811d1362 0xe0c33884730ac6) (w 0x11aa1c1c1370c9e 0x2ab42bc8b99034a 0x28f21eec137093a 0x334c46688c90b3e)) (q (w 0x10bc22089af11a2 0x11042bc89ae88d7 0x11ce20e89371732 0x15b40d2846b121d) (w 0x10741fe83dd08e6 0x194c09b83190706 0x18544d843dd826e 0x27b4210893888d7))))) (q (q (q (q (w 0xe0c2b68371026e 0x28f2239c31907ba 0xff42cf8a0b172a 0x363c23589b10706) (w 0x11cc42b458d87ba 0x3422239c3dd0b1a 0x904439877f09a2 0x11ec535860b0466)) (q (w 0x1742a182a90f66 0x24dc5f8842f0aca 0x1094327846b08e6 0xc6409b83830ce2) (w 0x4dc32983dd1362 0x204c29f88608633 0x249c48d411f823e 0xfd42b386151a02))) (q (q (w 0xde426689a08707 0x16240b98ad91796 0x18cc3c188ed143a 0x190c15482f505f2) (w 0xe0c4f0847d08a6 0x175c1fa859f0ace 0x47c680899d034a 0x15b418c89870c2a)) (q (w 0x162c2d28bfe8707 0x1db44768a2b1202 0x167c2b385fb0ed2 0xff40d285d707ea) (w 0x26744c3856d0706 0xc6430a811f1a02 0xf761d38aac8707 0x11ce09b89a51802)))) (q (q (q (w 0xca44cf89090f75 0x17540e889050c86 0x12f447d85c90ba6 0x273455689ff02ea) (w 0xab41a886e711da 0xfcc3c787830f0a 0x12e41ee89150ba2 0x8f44ce8137093a)) (q (w 0x20521eecd01023e 0xbac66588750a7e 0x255c1978225097a 0x18cc3c786e70666) (w 0xf742b1811d0552 0x11cc1fa856b0b3e 0x34044ce81370c9e 0xe0c30a811f047a))) (q (q (w 0x4da1c1c3190856 0xf7611e899d155a 0x16642e8859d171d 0x47c11e8c2d157e) (w 0xf744ce8d0106da 0x10bc3058a2b0f06 0x26740d28b510aca 0xf7618c83dd1a02)) (q (w 0x8cc3e1853f0f65 0x18cc3c58a130c02 0xf741fa859f0552 0xe0c1fe8425083a) (w 0x47c68081370c2a 0x4dc32983190856 0x26604c8762823f 0x18ca18cc2a90a89)))))) (q (q (q (q (q (w 0x1b44480828d0b2e 0x1ccc048879f0f36 0x13c432783670932 0x185450a8545023e) (w 0x27846c843838b6a 0x15b450a83190706 0x2ab428b85b509e2 0x47c2898515069e)) (q (w 0x2e1a1c1ca81026e 0x90412687950cba 0x15943058a5d1456 0x1384271809107aa) (w 0x13c42498499085e 0x14545408aad0a8a 0x4dc28b85b50c2a 0xe0c18c8369023e))) (q (q (w 0x144c28a8a81069e 0x300218cc137023e 0x47c18c81370ab2 0x4dc2ad811e8633) (w 0xaa433843198632 0x175c5d543838632 0x2fc43198d8f0f0a 0x13c442b856b0b3e)) (q (w 0x145c23589b11366 0xf7618c811f026e 0x164c2eb859d1495 0xd8c560856d1b1e) (w 0x13c4235838307ba 0x26cc4d185171362 0x144c28a89ed069e 0xc6618c8137023e)))) (q (q (q (w 0x15b40d289e107e9 0x14a421584f1130e 0x8f44ce8d01154a 0xe0e18c8137023e) (w 0x8f429483c907a9 0xf5618c8137023e 0x15ac1ea8aad0eed 0xe0c08f823d08e6)) (q (w 0x4dc4ce8d01154a 0x47c09b855b0632 0x4de122897c823f 0x1b403981f50071) (w 0x22b467188ae847b 0x9e404743198ffe 0x1722047c0bd0186 0x47c48c438387a2))) (q (q (w 0x3c005849887ab 0x4b409187b087bb 0x219c04a87e887eb 0x11ae02087ce8857) (w 0x8cc04a82a71401 0x52c0a687db0f76 0x207a239c11f023a 0x5060a087e50f8a)) (q (w 0x230a23dcd7d112d 0xc445e8447d8262 0x1336098881c897b 0x200223ec47d104d) (w 0x1f42268c81d0246 0x27345b544e38252 0x47c5768921099e 0x145626688b08a27))))) (q (q (q (q (w 0x2252271c12309c5 0xe5c56c453f880e 0x22c4494881e8a87 0x206409687be8a8b) (w 0x165e1b48abe8b1b 0x2f6c4018123103d 0x16d620388188b4b 0x5a2e8c22b0659)) (q (w 0x2c8c412464f82da 0x19c659683328cbb 0x1fc235bc5650a85 0x4d627187d3026a) (w 0x2032271c9c31141 0xc5468946c98246 0x1d6e0c6899a8e7b 0x16f23b1c03303a9))) (q (q (w 0x1db6450889f19d6 0x1dde1b9818d0b35 0x30da3c2cb811189 0x9ac17e478b844a) (w 0x1fc409c87b28f1f 0x1e2e3c583328273 0x1e6e43181311025 0x209a3cfc11f1599)) (q (w 0xfd409c47c598fa 0x214466887388273 0xa8412086d287eb 0x1b4e0c5875f053e) (w 0x46208ac11f0229 0x47c2414119823e 0x155608f85548907 0x45a2a8c11f0aa1)))) (q (q (q (w 0x47c08d4117823e 0x137608f84dc8237 0x136226dc11f09b5 0x47c2a944d9823e) (w 0x153e08f854e8aa7 0x1222243c11f090d 0x47c2424489823e 0x137e08f84de890b)) (q (w 0xfaa42bc11f12ed 0x47c1f643eb823e 0xfa608f83e887db 0x28421f7c11f07dd) (w 0x47c4fc485f823e 0x23b608f892090e7 0x2b8247dc11f1595 0x47c5834905823e))) (q (q (w 0x243e08f891e9213 0x1a7a3a4c11f0e91 0x47c4d4469f823e 0x246e08f8aec9233) (w 0x194248fc11f12b1 0x47c1d14651823e 0x248608f8bba8747 0x2df2493c11f1605)) (q (w 0x47c5e04929823e 0x24d608f893492b3 0x3042178c11f05e1 0x47c5ce4977823e) (w 0x248e08f8922930f 0x2b5a4cdc11f1865 0x47c498499d823e 0x267e08f8bdc9263))))))) (q (q (q (q (q (q (w 0x323239fc11f0e7d 0x47c1e149a9823e 0x26c608f89dc8787 0x2fa2499c11f1265) (w 0x47c57d49b3823e 0x1e1e08f8786936f 0x2da248ec11f1239 0x47c68549c3823e)) (q (w 0x1bee08f86fa938f 0x1b024b9c11f12e5 0x47c47a46c1823e 0x236608f88d891eb) (w 0x2e324eec11f1489 0x47c35d49e1823e 0x212e08f884a8d77 0x12c24f6c11f18cd))) (q (q (w 0x47c6ab44b1823e 0x27e608f8d2893df 0x19f2500c11f1771 0x47c5a7467d823e) (w 0x1ad608f86b49417 0x35ba506c11f1a1d 0x47c6b94a11823e 0x287608f8c9c942b)) (q (w 0x357250fc11f1485 0x47c5794a2d823e 0x28f608f8d489473 0x250a3a0c11f0e81) (w 0x47c5cf4943823e 0x47e08f81329487 0x4ce149800b0445 0x121a149c72d123d)))) (q (q (q (w 0x2644094a458e42 0x5467740999a06 0x295611082f09497 0x14ee1cb853b1159) (w 0x46252ccd310f81 0x74466e4a5d8082 0x4ee005813a94d7 0xfb21fac51907e9)) (q (w 0x1ae41784a7186a2 0x1cf419782a1044a 0x8d43ad4a738662 0x154c1e285fe94ff) (w 0x2a06206873b0ed2 0xfb23c0c0ab0f01 0x13d42a94a958096 0x14bc0824aa587fe))) (q (q (w 0x2b2e06681169567 0x1baa566c0e119cd 0x82a040c44f0102 0x654381420b832a) (w 0x83c1068079005a 0x251c35f8119022e 0x2f4c46d470384c6 0x82c2084ad7837e)) (q (w 0xccc38183308417 0x1dc08a47038dce 0x2ff203bc0930162 0xcb2049c6e70d7e) (w 0x19840ae82a305ca 0x8340b781b7037a 0xc4c37386bf041e 0x247c4cc854e95c3))))) (q (q (q (q (w 0x19c082454f894a 0x2bce4a3869e95db 0x1a540ae4afb8236 0x1b9c3ca84748d2b) (w 0xc44175869f07aa 0x2c0e4e6891a88eb 0x17c40fe81fb0209 0x7f61ea871483f7)) (q (w 0x282a38aca830c99 0x6fc4934a0b862a 0x2c1617d873c9507 0xe161c483851581) (w 0x23ae68f822d11d5 0x33d2560c1891295 0x105c1fd4b078312 0x2d3e0c5859a882f))) (q (q (w 0x1d525b4c4370f3d 0x10dc26f4b6b8e42 0x2b2656484de96fb 0x7525c0c3c90759) (w 0x2e1e0f583b11af2 0x15025c6c39316f9 0x10dc24445418252 0x2e5612682d2971f)) (q (w 0x2e7626f81130911 0x2f0a5cfcc7305e1 0xfc08b4bab87aa 0x21f435d88589767) (w 0x10dc26d4b2f965e 0x21dc3b3880289b7 0x17241e38b489773 0x2f063bd89189777)))) (q (q (q (w 0x1da25e1c2411689 0x19aa5e8c60107aa 0x7443c54bdd8456 0x2fce1ab858897d3) (w 0x1ba45fec43712ed 0x303617a87b697ff 0x19445d58a1312e9 0x2a2e0e68a8a92eb)) (q (w 0x1c2c08d848107dd 0x30ce1158baa9823 0x246a29dc53b07d5 0x315621b86a18d42) (w 0x13ec26f839d18c9 0x2b3c1a989eb09fa 0xd4e1cb87471236 0x31962bb8571133d))) (q (q (w 0x319e0aa81590b81 0x1d1c632833706a5 0x246c5428c67086e 0x12c08d4353872e) (w 0x46c1f384888e8f 0x33844f84c6589be 0x29a6534869e98e7 0xbc2548cb031521)) (q (w 0x1942511ca2317d2 0x14ac64f474f8e9e 0x7c05289948a57 0x265627b8550803f) (w 0x31f60b081650471 0x2bfa646c75d0ca1 0x16f257fc5d707aa 0x1662577cad915de)))))) (q (q (q (q (q (w 0xe945b94a7194e2 0x2dce4a283f707f2 0x155264ec4190aa5 0x63467a4c9f880e) (w 0x22bc284831899c3 0x1c2c48f43198ffe 0x1d3e1cb874e915f 0x26c2064c0c9022d)) (q (w 0xbfc0b54ce389ee 0xe5c26f4cef8606 0x21ac681c4371a03 0x209a684c86110ba) (w 0x340e40c881d1a06 0x3094532862d1431 0x26f439786d10142 0x1cae21b872b0ef6))) (q (q (w 0xe7a323cb030c8d 0x6ec527472f876e 0x1a4408b82d10052 0xc4448d86d5123e) (w 0x127c25186f48377 0x101420086f485a3 0x342e28489b09433 0xd64522ca45123d)) (q (w 0x940318ab29a1f 0x78c1348a4e80c7 0xccc03b80b10332 0xbac32340778166) (w 0x2ce30a89b68163 0x666207841513a9 0x9a668e81230ecd 0x246a03bc077065d)))) (q (q (q (w 0x48c439440f9a3a 0x191e390891e882b 0x158a3b3cc8d0b81 0x30d440e4a4f95ba) (w 0x2eaa559c755090e 0xa845d54c8d9a3a 0x10945a383f89a27 0x347e56e83cd00a6)) (q (w 0xd940fa88510071 0x14c00c83f900da 0x13444af4d29884a 0x34a24afcd1d10ea) (w 0x109468f85630792 0xf242128b0a8793 0x2c5658a869e8793 0x12f268fc24d124d))) (q (q (w 0x45a4dcca651372 0xa8c15282e70dc6 0x1a7c5d588f5128e 0xb3c172865e9a53) (w 0x278a698c1130dee 0x34c449489090862 0x92e34f866f0496 0x34a417382a5008e)) (q (w 0xf5436e83310666 0xa24162832e93c7 0x3aa694c193032e 0xf1c5e44d318642) (w 0x239e1d588e69793 0xc1c2918c171901 0x87c0d0894a9a93 0x194c458421f83a2))))) (q (q (q (q (w 0xaec6a744cd899a 0x1a45764d57857a 0x2bb602583ee80d3 0xa6615d82550531) (w 0x2956112822b14a9 0x35762bf857d0c99 0x27026b7c40712e5 0x1dd444949c18ad6)) (q (w 0x35ce44a889f113a 0x50c3f28129103d 0x281e50388c08287 0x17f254bc22b152d) (w 0x2e3a6bcc82918c6 0xf3401c4b8f86b2 0x363e18a891e9afb 0x207a228c451081d))) (q (q (w 0x12c4124b6d96da 0x36366c688be9b23 0x1142544ca891975 0x172a228c825140a) (w 0x118c2224cbb83a2 0xc76579831c9b27 0xd3a521c3111485 0x366621484251136)) (q (w 0xfe257dcd3115f5 0x2cd2698c3fb078e 0x306c52c4b35802a 0x365440c4c1b807e) (w 0x147e28f8c049b2b 0x30ea602c2d5186d 0x7c42f78c3b82ca 0xdbc1d283fa8bdf)))) (q (q (q (w 0x12942a84d9b80ae 0x367e25285549b3b 0x2be61a2844115f1 0x31bc212844115a9) (w 0x1bc00c815095ab 0x35fc2d2415180e2 0x368e4ab82f09b43 0x2ca26d2c3fd07d9)) (q (w 0x109c6cc4b29860e 0x253e18f894e9b33 0x2b2a295c14d0a55 0xd0c2cb4acb8622) (w 0xf260a783c88b2f 0x2be242ac31510a9 0xc444fc4af9869a 0x17962f28d7693f3))) (q (q (w 0x1052298c1550a61 0xc440584415862e 0x4ce16b81328163 0x2022f5c5ef0bd5) (w 0xc8406440818676 0xc862388ab28193 0x2b5a2f7c33b1a69 0xc443694ab383c2)) (q (w 0x1c0e18b87028da7 0x165a049c3150125 0xc545ee4597868e 0x74e1c681d295af) (w 0xd3a18bc3170a25 0x15c0bf438d86ca 0x6ce00281b282ff 0x144e182830119ad)))))))) (q (q (q (q (q (q (q (w 0x26fc0d580571acd 0x204a4bcc37112f2 0x192c16e49bf8552 0x2f7657e83ea8c97) (w 0x336a69ac653117d 0xbbc2ee4d679096 0x137c3048cc885df 0xfb409388a28bbb)) (q (w 0x10dc53041278a76 0x11ae23588288a77 0x1f6a6bbc3d50e75 0xab44874da7856e) (w 0x225406d88709b53 0x36c6804dab9032 0x2c9e0d08b269a03 0x23d264bcc971175))) (q (q (w 0x8cc4ba4dad9a3a 0x1dce47887729b5f 0x20926d8c2a910b1 0xa840614db399be) (w 0x36de15484bc9b6b 0x23d26dcc2330f65 0x346c40f4dbb8466 0x1f7c6a388529a37)) (q (w 0xbec4404dbd913a 0x4024fbc9f70ff2 0xd642414dbf81ce 0x158c5c085c89b83) (w 0x184412089c49b87 0x20926e2c5650ad6 0xfba6e3c8690142 0x31646e34dc98076)))) (q (q (q (w 0x1e942428483184a 0x237447a4c258906 0xe061c08d4c98b3 0xb3401681db0a61) (w 0xadc3e94dcb859e 0x3be1be80ee9b9b 0x373e11a82370ef9 0x16926e8c3070269)) (q (w 0x14453c4dd38ca6 0x375e30a8afe9bab 0x376607588271052 0x37626edc3c50a19) (w 0x4d417f8dcf1baa 0x28426e8c2e31ba2 0x204c156828d015e 0x884075816d0312))) (q (q (w 0x3ac02889190cd2 0x37763ad88250fa6 0x2bc3bb8a111049 0x15b415389090132) (w 0x3ac12082551026 0x2be6ee8dcf0fa6 0x20926efcc63134d 0x17f4502859d0b2a)) (q (w 0x19445428a130b7a 0x209c075856d1236 0xb6c0da82111bbe 0x37741128143015e) (w 0x1b4434f40af9ba2 0x204c0b682a70512 0xb6c120825513e2 0x2bc4b08ccb1b9e))))) (q (q (q (q (w 0x1f4c16180eb0402 0xbec6ec40af9ba2 0x332c32982a79052 0x190a6e8c5a50fe2) (w 0x20a40758b030cce 0x295c333860c9607 0xb6c2b282411236 0x80415389611982)) (q (w 0x8d432982c301d6 0x318c1718b02854f 0x2c0e6e783011052 0x27c400c80110175) (w 0xa9c13e82771606 0x1fc42d28dd11b9e 0x1a02153c11d015e 0x8044b08ccb18e6))) (q (q (w 0x26fc1454b038586 0x6433480bb0122 0x95413788131232 0x224075811d0482) (w 0x2814599882498e7 0x1d3c54288190b7a 0x209c075856d1236 0x6d4070881d1667)) (q (w 0x318c63982db05ba 0x31ac6748b031052 0x17b2631c0af054e 0x72c01981ff00a2) (w 0x4746318dcf0efa 0xa9c6358ce91606 0x2944df890e9607 0x31405d8613093a)))) (q (q (q (w 0x5ca13fc0eb04fe 0x176c41282fd140a 0x203c2b68b33195a 0x1b7419688271042) (w 0x204c32883d5125e 0x84413f82a10576 0xb0c07582db036a 0x2074112825b0c72)) (q (w 0x2ec04889088423 0x9bc13fc813137e 0x384108824104aa 0x33a404480e901d6) (w 0x90412a827e8423 0x3ac10889fd148e 0x444f842118112 0x8044b08a5b0176))) (q (q (w 0x208c03182110586 0x287a031c08919d2 0x2f42cf82a1093a 0x1d6c3d088250176) (w 0x18c04480eb0032 0x14400c8bec80c7 0x18c6e7877d0423 0x2bc63582a71606)) (q (w 0x250460c4063823a 0x29b443540af8b3e 0xa9e1498c7e84ff 0x26124a0c39707d5) (w 0x9e405e496186b2 0x3443fc42798186 0x201c29440d1819e 0x34443a45298a5a)))))) (q (q (q (q (q (w 0xba43fe40d199ee 0x26160df889e8a5b 0x49a4fec6911821 0x4b43dc4127915e) (w 0x2c0e09687c294db 0x2252599cc9910c1 0x1f8a608c89318aa 0x202256dc8a315b6)) (q (w 0x1e9432e4c639266 0x1e9611585fe8cbb 0x22e44518961116d 0x2da45d086a09147) (w 0x1b411d4ba1886e 0x12a43e94c6b83ea 0x3266513858898e7 0x16ea660c2b70fa1))) (q (q (w 0x162a1dbc3b70782 0x32b2674c19f032a 0xa0c4bf479d8f3a 0xf5437d89dd0dba) (w 0x21f267bc2eb037e 0x21aa6e8c87f0ace 0x12944914c5b98b6 0x377600a84169bb3)) (q (w 0xe165fd8385069d 0x34e25fdc70b07dd 0x336414f4ddf8b3e 0x17244aa85d29bc3) (w 0x170c2e381fe92ab 0x3ec28c80f9163a 0x1641f985630b36 0x2940c780bd002e)))) (q (q (q (w 0x29b440940599462 0x12fc210856281f7 0x2c7600c8d3c94db 0x137a13ec27d0205) (w 0x378e21b8d3d81b6 0x2b026f2cbc10c21 0x2bcc08b4ac180ae 0x256e4ad84889bcf)) (q (w 0x291c07081391755 0x88411282a1109e 0xb5c00982949bd3 0x33d402b8b7f07f6) (w 0x175c46a4deb8312 0x34ac15b8baa9bdb 0x180466188d90fd6 0x34540528cbf07fa))) (q (q (w 0x6d468e83d50ed2 0x8841128cf50396 0x2b042b6881100ae 0x37a46f583930312) (w 0x37a602b81891a3a 0xe4c5d582a11bd5 0x233441188d9025a 0x6d468e87c91192)) (q (w 0x624110822519ea 0x2b042b6881100ae 0x1a641cf4de99bd2 0x1a662ba83bb03d2) (w 0x159c10582f71011 0x65434c85bd0ae2 0x8344ee802b02a6 0x19443ae869f0d7e))))) (q (q (q (q (w 0x17a0cac2631a3a 0x1cbc1cf87cb077a 0x25c43828ce9033a 0x18442bb843b0cc6) (w 0x70416d82410c1a 0x6540aa81b50b72 0x246c52b8651125e 0x23d41718bab04c6)) (q (w 0x1c0a02fc3391a3a 0x4e402f4195807e 0xb6c21d8c2a80bf 0x236467481b512e2) (w 0x295c328892f0ace 0x654412419d9236 0x2eac131869f033a 0x1d7463388f505c6))) (q (q (w 0x2ecc40b41c18ca2 0x6743e541c18382 0x98c02e81c10f7a 0x26ec47a82e31756) (w 0x38402e813900be 0x19443ae84c9018e 0x674105405f9a3a 0x76452c8575067a)) (q (w 0x75410685bf0ece 0x98c17182df036a 0xbc41408bab11ea 0x1d74633869f0d7e) (w 0x364c5ab419d8ca2 0x25bc09c851909d6 0xe4c1d2819d023a 0x19e4140805f16fe)))) (q (q (q (w 0x15b44088d8f0d22 0xf6c68e8de905e2 0x34746f482f10456 0x656114819480bf) (w 0x20f43e68827025a 0x1a7c02f888f1196 0x17e68e8de905e2 0x1f2c1798a031a95)) (q (w 0x316411582f70d62 0x1ed43d8866106e2 0x11436b87c70f7a 0x45c04e803b007e) (w 0x24a434886bf00ba 0xbc41618d8f0d3e 0x4e406385b11a3a 0x6761d58b7f01c2))) (q (q (w 0x7061d5847f1615 0xec47384790859 0x6743d9822912aa 0xff40e0856b0bca) (w 0xbc402f83ab1616 0x174a02fcd1d1bd2 0x15ac00a801317ea 0xeac0e086d716fe)) (q (w 0x213c6d1419d80a6 0xa7c14e82550542 0x32c00a80130b4a 0x347434f86e707f6) (w 0x6b453341c18a36 0x5c14f829d0032 0x75615b8a10835b 0x324449188c10fca))))))) (q (q (q (q (w 0x1e920eccd1d0286 0xbc432682298baa 0x6b40b58189060a 0x7640528af50532) (w 0x10941fe805300ba 0x76668e83d50ed2 0x1e0c49189151181 0x6246d1429987aa)) (q (w 0x6406080170542 0x169414c8c93014a 0x2a1c233846d1902 0xff402981d90c26) (w 0x204434f86e7084a 0x146c4a28d1d0ada 0x702060c423033a 0x108c02980c107e2))) (q (q (w 0x48449140c1884a 0x59c41188bf0262 0x3474060816902c6 0x2f62060c42507fa) (w 0x4c44d88ad909e2 0x208c45f88d10ace 0x1d741a688c9119a 0x129418c41c18ca2)) (q (w 0x15541ea87950196 0x1eaa0ecc91f1332 0x5c0c482f10456 0x1da464980a50032) (w 0x247c4cc855507aa 0xa6425288aa8533 0x14c2aa81d907e2 0xff4212891f1332)))) (q (q (w 0x76668e856d1022 0x16f417881b5160d 0x1e144618a070f4a 0xa662b688111a3a) (w 0x22c182c45d0179 0x169405280191902 0x25140ec811d0286 0x19443ae82990382)) (q (w 0x15b440883d50ed2 0x7661fe84251a3a 0x13c428e85a51361 0x3040e0829903b2) (w 0xf5432887690eba 0x34741fe8423084a 0x3060ce856d1022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(15,824251651280019604),(33,113259361722383),(44,1416194264481293484310439851199126575849734031484004728968),(46,1753174),(47,8080637788417045225616),(49,842269347316768798),(52,66498631664601462463430801),(59,239478555724302879372056975248413221087493977796689930),(64,247616118444883924500303011850),(65,1914089222441812010),(67,10183021592041931055122),(71,65289816399338940839149704),(73,130872972157180921396854798),(76,117659959230487),(81,14462634693044667080722),(87,3800421136337515970574),(88,68726725247035),(89,68726725247038),(96,66196584771730629128020113),(100,8296213649545309759541139105619982),(101,990912328102273181),(104,981886983817388059),(111,222849156487367541195838472202),(117,516126),(119,25942769225122153660669548427196984680334556897306),(125,100065222246433),(133,309517956628998774323654492194),(135,1053956124741918895),(136,100616454479923),(138,10551816850933027127318),(139,10551816850933027127310),(140,10551816850933027094542),(141,10551816850382935736334),(143,1585320401054195729),(144,8265105214309727010905),(147,579425459663930040273724751886),(153,6899906540717217112215),(154,10470228001),(155,170427993727014),(156,10470162465),(157,14631493775),(160,123155504037921),(161,15033630753),(168,67707520536673203013140620),(173,127007553347729),(174,14905419600110310195234),(185,1612345298024587305),(187,1324087980348211239),(188,1324114368627277863),(189,1324114369164148775),(191,113811266068649),(192,1040432130981044275),(194,1040455771018895529),(195,127008761233577),(202,1072086299601811589398001868817),(204,117269494288329120636485649),(206,71032472540147881059213457),(210,127008761372879),(212,62870562861605474578579596),(214,59848727977457712861683854),(217,8560118009301034123415),(220,1058466322915647503),(221,1193225992035504769351963476334033625973735442),(226,19949416053143706691321866),(227,10994736874783114616842),(228,10994736881380184383498),(233,8597223189171867533462),(234,56630754918425),(242,11142603570144931602446),(246,109417084843002236905455690),(248,130307833036971),(251,129206173704365),(253,76171071383316655280201876),(254,34088887451696),(261,3367551376800435435113348226649338853659590690),(264,53199193202680189032800401),(267,12349530255),(270,792729752825872427),(271,1058448728514699406),(275,202317387653161),(276,202326044966959),(285,11879694480),(286,62871669612204502599975048),(289,100617126535310),(293,1115127104774112050517557689388554705292091402),(297,11289668611578937106450),(306,1013428126947156118),(308,1441184320109928477),(310,126034796609696959604080660),(312,851282596503937190),(314,16443162803),(316,7969808679346279465096),(318,66497598520821549844570252),(319,96722699465110240505495584),(328,120410617364555),(329,2842686),(339,3948017612972643303450),(348,8412701700842472407194),(357,916185040805901156987932467227),(358,1414163272303001642),(359,1414163272303001626),(360,123314123386405015691821122),(361,1414162721943142426),(364,6936818044912748806298),(374,113811735838895),(375,14020088509751536082989),(376,11677450286),(382,2515266397298923014271456770277404),(386,64383085141138172070232200),(388,76472675473257231524511897),(395,4612122918172804513823),(397,2069053386018623131411166896906274),(398,3357586677029776121870),(400,12618554831197564493894),(401,355810211233259542),(410,968374535332282392),(416,14794739153262386675778),(425,37782879876064335702245407),(429,1468220762757857351),(430,1468229558850879559),(431,1468229559387750471),(437,118761684885527),(448,1010196854862999930253693624386),(449,1058470171273437386),(450,8670996655769617293516),(454,1026937277166223559),(462,12765628834200420605963),(464,12175328513094859710474),(465,827043686533867342118183862342),(475,1630361895557537869),(481,32438814507037),(484,8412728721339046895761),(485,129207784546474),(487,8412701699742960402574),(490,3383358),(491,1819518574713471015),(494,14497276047),(495,8117553798412569632925),(497,101167352119471),(500,1504246261309063238),(501,1504246261309063182),(502,1504246261309030414),(503,1504245711217672206),(506,8523422706478744264861),(519,416),(520,3367551376800435427685103380448792050972033058),(522,68722698215453),(523,1053962173465280654),(527,8523422700980246069390),(533,1031424380426772503),(536,14351864159359312584731),(543,14942268070955837972498),(552,1053968764426928158),(555,14905460158896376586274),(557,1414163272303042586),(560,16443400371),(565,1134986279256711183),(567,73752592536779443454320793),(569,557129238669591904271804588063),(570,37782621626142656186245154),(573,123159127375905),(574,128657893703713),(577,1540279456911474758),(578,1540279456911474710),(579,1540279456911376406),(580,1540278906820018198),(599,837753100084912186),(600,32989308600346),(606,1441220604195176480),(609,123159866687640),(610,819754099772031030),(611,1008925627301560472),(613,307042076882487431396084695084),(614,139102851383329),(615,53330340937759),(616,119857237147681),(618,8670956117324985655441),(620,1558296054712647754),(621,1558296054712688666),(622,1558296054712582170),(623,1558295504352788506),(625,1135020366264647741),(631,1040432681274720431),(643,123314123386407213708361757),(646,2028478672963555933725056765018140),(647,2515266406971510306941989988876316),(649,1139535512979595432),(650,123159932780577),(653,1139536064883155144),(654,1026942225773822109),(655,1139531116610969805),(658,1040455770481934478),(660,1139534415615557660),(661,8301958157414907936913),(662,927827290380279867),(663,1139536064882999453),(664,262473513392659557448776220682),(665,4612122917624927993888),(666,67707741942596296788885536),(667,1585320400450560032),(668,10551974491763392094230),(669,1666400587711438898),(670,856684733725584296523751243802),(671,981897974974726225),(672,10551929466763308425241),(673,13356005718149586182223),(674,708169410360348741612343779360),(678,123709756661965),(679,436899747228942398),(680,1585320401323098144),(681,1585320401323032608),(682,1585320401054597152),(683,968388282987135121),(692,194620672491619),(693,1884387),(694,1917155),(710,113259361976353),(711,13208332681419566997542),(712,15235342503),(715,14430052505),(722,15033663521),(725,15638249672),(726,15638249640),(727,15638003880),(729,1013430327044595917),(730,113256207884318),(738,130305953980587),(744,1441185969646010415),(750,7343088963371213514556936636678170),(753,8412728726838752960665),(755,2028481146123219314910669719347234),(756,1058458625931321514),(757,1067481768238997686),(758,9298226494914899878030),(759,30226355597675110175358986),(760,138554371571884),(761,792729752825061391),(786,16913440948),(787,9335115471769600229556),(798,113652604410420524772425776),(803,2809918),(805,1139532214310420634),(807,891795199122014247),(808,3473470),(811,1751936541212688394),(812,10884029392041627942946),(813,1769950939722170378),(814,13208904697946609213470),(815,14315123789751604543522),(816,1823994135250616330),(817,1842008533760098314),(818,15089887040847405711394),(819,16912392222),(820,3449143),(821,3837283089390395326496),(822,309517956149306867213540851746),(823,3547451),(824,11806735945873339318304),(826,193138595101796551330933891082),(827,3318031),(830,3691372576),(831,3514649),(832,1135036313881682090),(833,113811266068646),(836,3514653),(837,3383583),(839,2547999),(840,3514655),(841,120411020517589),(842,10662668463157113323554),(843,14499591230488700059682),(844,2211005499581924213504224828604426),(845,14794739135668052885538),(846,14499591248083033849922),(847,3539006),(848,63777177845810),(849,3186983),(852,224307486441571),(853,11031603344631304355874),(854,61147003087371404818831084904031780930),(855,1666395639304904723),(857,3350827),(858,32989308706842),(859,13356465095207786602575),(860,1040432681274704047),(861,463901001410535438),(862,2744623),(863,3547439),(864,68723436544032),(867,3187043),(868,1134992876326101023),(870,3121473),(872,3547447),(873,571983612963129055019895357466),(874,3416379),(875,1058466322848465038),(876,2515266397298923009767857142906908),(877,10551929453568162258970),(879,1396146124410445865),(881,2028404386283927211470834052096027),(882,1292567181674283040),(883,3547457),(884,3187015),(885,247613398103517356855681761290),(886,3219787),(887,14647165200672710262850),(888,3285347),(889,14942313105852063088706),(890,15052993570294320398402),(891,117570471175457090184601610),(893,481918149437308975),(895,3187019),(896,3318099),(897,8782530966338077492384473463119886),(899,70730683870157887015379144),(900,3481935),(901,3514703),(903,14942313108601580388418),(905,522474187530043440),(906,9335115471769600229555),(907,15638143153),(909,175930249535529),(910,4219253764885110406635521900691482),(911,32039412254177977467813898),(912,3514711),(914,8195009587544643838644278230581282),(915,37783248892002355976142882),(916,7969889744139572134036),(917,12802450262553235218463),(918,3514715),(921,208915598762076),(923,111838108835818465202454612),(924,1040451375187288265),(926,175925887361056),(927,4280113052794082689056),(928,436897546527768608),(929,114363102478407),(930,1540281106246066198),(931,86441110967258649601458198),(932,563013732344332350),(935,3984978655114472964138),(936,828762947891413043),(937,3449191),(938,1540281106246066246),(939,247604330274309425914276274210),(940,122406174417886809864421391),(941,127005405601937),(942,3481963),(943,1040432681274695830),(945,8633859946850014077069),(947,481939041164967978),(949,111834936401166702297595954),(950,109417084888092659004588074),(951,1396148323836420134),(952,16979329054),(953,13872987494501395103840),(954,13651072556336153288754),(955,127008761372847),(956,828762946816860199),(957,3449203),(958,98967590600734),(960,118761685901495),(963,68725651259452),(964,2515288693821595256376713460154402),(965,11806704430571552440352),(966,118209849516198),(967,2515308499047396165929477815418908),(968,284383374490713565741235274140450503101979439223078946),(969,9297978754050212732982),(971,57128644878783260614418486),(972,259998541189180248672323338274),(973,123157516566561),(974,1040455771153162406),(975,414381199000584218),(976,11812593815),(977,1657384043413250121),(978,202317387923503),(979,102815746965565),(980,1026938926433222798),(981,202317052379184),(982,163425616602537183590800834570),(987,37782953726089375183700002),(994,1053962164874338334),(1032,127008761307319),(1045,15089733922307694649371),(1049,828762948696719399),(1057,13355924648406880313355),(1059,1441220604396478496),(1060,936862535235256395),(1061,34088149114895),(1062,14942272563556993196059),(1063,68915671633582329186009230),(1064,1026944424931295389),(1065,463919143285162009),(1066,166029410254886),(1067,15200554009885151723552),(1071,279240771163570190),(1081,562984041503260701),(1105,108207494967683582631034959),(1111,2744382),(1132,481941789944037418),(1133,13429788191944845393964),(1134,11678122033),(1135,1504255607157899334),(1136,196819561537571),(1137,125359158403281),(1138,113813010628689),(1140,118211795869846),(1141,1360112928807968785),(1142,436899747295903776),(1143,2629919),(1144,126458870440032),(1145,1035951069798907993),(1146,34088887386144),(1147,10551947470165694996502),(1148,1058459725644046478),(1149,68725382823992),(1150,1589804757080735776),(1151,102816283074587),(1152,3449209),(1153,626466576730762747728709083290),(1154,10551803340134145040406),(1155,1441184319908610073),(1156,279253966913945622),(1157,8264979067335235330075),(1158,1026940026482163865),(1159,63777580499000),(1160,12215238719),(1161,1585320401054597151),(1162,206715971493976),(1163,8486484160886587252763),(1164,3440702),(1165,3407934),(1166,32989308665882),(1167,3506238),(1168,827042477460455760500823244872),(1169,436897547735777312),(1170,62476251390326538038186455142729318434),(1171,32438948806682),(1172,279240771163602966),(1173,79171347423262),(1174,102816485294234),(1175,3481959),(1176,481941789675601958),(1177,63778587344958),(1178,3383355),(1179,1058466873409683663),(1180,1040456873416392902),(1181,114363102445719),(1182,1026940026280878283),(1183,8412692695292820635790),(1184,12322906976431257542670),(1185,56630218047536),(1186,1026937277300465809),(1187,3547423),(1188,129758144512043),(1189,1058448728514674830),(1190,2515288693821595256373964144181282),(1191,11142297321521979711530),(1192,101167352111254),(1193,101167352111257),(1195,175925618925600),(1196,1504253408134668358),(1197,103370795438902506085302294),(1198,138548935041052),(1199,11806898094157930905656),(1200,1612347497383649359),(1201,100066027577372),(1202,10551929453568162258958),(1203,6973711533059362496566),(1204,128658364293303),(1205,11142315338119512449038),(1206,91282533294896190184472590),(1207,15033565217),(1209,563008782662615088),(1210,400864351462228000),(1211,846849518089030855946956030024),(1212,15503843503),(1213,1013423728900579470),(1214,170427993702438),(1215,1441220604195176496),(1216,114861530230037352903286832),(1217,8670956116773820547214),(1218,8634004010904221769771),(1219,68723436552224),(1220,2629947),(1221,1040455773166624934),(1222,2028478670243140771177216585777168),(1223,1044962122311065775),(1224,123705259687960),(1225,127558851551271),(1226,12987070831177367224352),(1227,1139531114798727325),(1228,3514721),(1229,68723436568618),(1230,563008784273375294),(1231,63778251751486),(1232,539769061058762446553242501160),(1233,8412728729038447321295),(1234,1040449725382910154),(1235,15100510238),(1236,53330005327897),(1237,1139531116141191322),(1238,3481903),(1239,1026944424327389391),(1240,436899746759032864),(1241,10551785325185745502233),(1242,3383607),(1243,563013732344234046),(1244,4611951761595419590678),(1246,3449175),(1247,12214280222),(1248,9298217485519575138491),(1249,3691380768),(1250,1040432131183337622),(1251,3473467),(1252,1008923976489705526),(1253,2892119),(1254,3416445),(1255,123157516910649),(1256,123707272953910),(1257,963869287847886934),(1258,14315123807345938333762),(1259,1135006073687965820),(1260,1491007),(1261,119861197455510),(1262,279249568330498086),(1263,1062978718233223343),(1264,100059584921630),(1265,16616952421096962606098828193041743903),(1266,103366643630131),(1267,8375664084311025746090),(1268,14955417426364607916704153666395979791),(1269,3416411),(1270,3579078220201102409754),(1271,12987435652984156684320),(1272,1058448728514674833),(1273,1040432130981970062),(1274,1035947767908458579),(1275,138550948626493),(1276,53330273763357),(1277,1058449279075868826),(1278,8701369146621527943908864100089870),(1279,196819494158374),(1280,4612095878432226017311),(1281,2089335797133173826439968242941962),(1282,128649773473822),(1283,1053968771675086944),(1284,119861197529238),(1285,4026916896),(1286,1135033555840647224),(1287,66196252509633430609363084),(1288,56630754918456),(1289,3481969),(1290,563013732277125182),(1291,32039412254177977467813903),(1292,15052993570294656000066),(1293,123159598211216),(1294,103371644061157803948630038),(1295,57180510732344),(1296,127007553347726),(1297,96722736381092196402855953),(1298,1062978720112394410),(1299,30226318708691662164000839),(1300,12765709898994048819229),(1301,3383667),(1302,708163969013839053447290413078),(1303,118211460325521),(1304,12416630957),(1305,1053962723422486682),(1306,208915598639164),(1307,7933032288087505485960),(1308,4612122915973915475997),(1309,8486484158686758821927),(1310,436897547668668448),(1311,3039543),(1312,65289669010057027776749704),(1313,409860003831472150),(1314,396364600662540310),(1315,102816753819802),(1316,1040445325658235025),(1317,13356171447),(1318,14564376787),(1319,68917073743773313178796185),(1320,247615514018881117783834509330),(1321,206714092298296),(1322,91268995072049),(1323,3416435),(1325,102816753819818),(1326,86441110967250403264217105),(1327,114363102060686),(1328,203418040418354),(1329,1053944579131490446),(1330,1396148323836420118),(1332,34088887451680),(1333,8670951602728899829916),(1334,8302025738900263403673),(1335,125908511481958),(1336,100953866267494516076961806),(1337,11806956639297510801440),(1338,8412692696942356586638),(1339,96218408665131),(1340,1058448728581857422),(1341,3652689537967054798858),(1342,1666385743700254775),(1343,127005338476689),(1344,1855536377958367264),(1345,481917599077490714),(1346,3416427),(1348,123159127916625),(1349,1058442131310518414),(1350,138552290484302),(1351,1058466323049865370),(1352,563008783467921468),(1353,972895730905194646),(1354,12322785372643577421855),(1355,1657393389530382383),(1356,15503999119),(1357,1058469622188712090),(1358,1026944424931451080),(1359,1058469622188753101),(1360,14430126247),(1361,8671005655271283835054),(1362,12986944727088460570656),(1363,118761685573782),(1364,99517681959056),(1365,1013428127954157718),(1366,1026944424662982860),(1367,65289853522512868277403784),(1368,206716575481912),(1369,7383589410300383433029353218596896),(1370,1693417237404647449),(1371,1693422185206972441),(1372,14832845011),(1373,102266863534119),(1374,1139539913039519898),(1375,1026938926232289433),(1376,1058459724436398255),(1377,6715263390866586460175),(1378,6715398548333900587023),(1379,1657384043480358991),(1380,1292583126337929242),(1381,10551803340134145040398),(1382,68916852234211894783967389),(1383,3948017612972844769342),(1384,120410483581133),(1385,127007620407462),(1386,4746648415922599919730864003055761),(1387,468418345470124064),(1388,1630371791766306890),(1389,13872933445806295253082),(1390,1026944424662892697),(1391,7018293135022669957784852675117087),(1392,71946493676244855658828510660783128590),(1393,68916704768358342830153928),(1394,936845490254913676),(1395,127005942538393),(1396,12765709902292852490266),(1397,1013413832088191132),(1398,12322780866295170981919),(1399,492749638679718220995029344153194018996264),(1400,1842027226665984034),(1401,2351166),(1402,12282306713),(1403,127558852665527),(1404,1139531116678127770),(1405,247715023680618510),(1406,120960977158219),(1407,563013732276879420),(1408,842269349196734606),(1409,981863889644036127),(1410,1441220603389673501),(1412,14497276114),(1413,13960339658),(1414,113813011087511),(1415,203421664649298),(1416,927841582420713487),(1417,13652184952591946137682),(1418,279253416822489110),(1419,127008761389254),(1420,1657384043010449455),(1421,12349530290),(1422,7969745628951496261777),(1423,1657393389329047629),(1424,8670987648019868377263),(1425,196819494387782),(1426,1053962723690922138),(1427,100617193595030),(1428,1139531114798792861),(1429,109413689344166),(1430,12215058489),(1431,747786514375157185341655736334),(1432,824254950418817166),(1433,8043618185727237677083),(1434,13960339623),(1435,8670996659067816632520),(1436,12765561280205473407007),(1437,70730278001254219290099916),(1438,1585320401323024416),(1439,101716571013289),(1440,14631510227),(1441,28723388447),(1442,11437373169657520209951),(1443,7674741838959682371724),(1444,8707921672962785788108),(1445,13577366647034503503951),(1446,1697891148406128672),(1447,1040455772025577647),(1448,1040450275608510671),(1449,86441110967250403264249873),(1450,32039965665507388009103370),(1451,66498447071048940483936400),(1452,102266863665302),(1453,175925014822937),(1454,15089999657227509891106),(1455,127006076756118),(1456,2028466291749552967052931537059858),(1457,16617114724944771795730637837180223498),(1458,123616354679158742280585245),(1459,100065222270992),(1460,414381199336128538),(1461,1932094273827299398),(1462,1135030266030170142),(1463,123616539322239865447612450),(1464,127000640020519),(1465,69823878784447326914224270),(1466,145657470096019569166547312004427082432546),(1467,127008760971415),(1468,1666395640378646583),(1469,120960976576539),(1470,1558295504688332826),(1471,120410886193306),(1472,121510666289355),(1473,1540278906014392339),(1474,252563344724350999822212415498),(1475,70730204164734479723012267),(1476,1135036313881903306),(1477,8670987648019868516461),(1478,1558357077608030234),(1479,12618036867212570648598),(1480,129207783759947),(1481,120960976511003),(1482,1414162722278686746),(1483,837770698043064486),(1484,9298217483321558556876),(1485,127008090284215),(1486,7018560501356621665831275204960271),(1487,8633913997742928543790),(1488,56826413126639279000969278),(1489,544757697290793403921059741836),(1490,14430126223),(1491,127558852821031),(1492,1441205211233746969),(1493,34088618950688),(1494,1693555777816100905),(1495,102816552403098),(1496,1504255607157899278),(1498,981903480452710598),(1499,203424886317172),(1500,792349331851433204911765389344),(1501,8707921672962785812686),(1502,127008090284185),(1503,972895730301067417),(1504,3039294),(1505,11437787517865735675935),(1506,25233760344),(1507,990912328907784394),(1508,7564079388915934544008),(1509,1630361895557636173),(1510,127008090284182),(1511,1058469622188785869),(1512,57179973861424),(1513,1441220604195110944),(1514,2028404386283927242998230869622794),(1515,846779546498138282),(1517,10469777441),(1518,100953423491586954449510414),(1519,111229698818180833809653831),(1520,65288746528717261354746001),(1521,8670983144970063831185),(1522,129758144544970),(1523,3800439155134609088574),(1524,96722736381154319212675104),(1525,138553095790682),(1526,53199119357155448965939336),(1527,114363101438023),(1528,9298217483321558614223),(1529,13208337187768711700553),(1531,1044962122311327951),(1532,114363102445713),(1533,1932087675817869326),(1534,846849518089044367295929499720),(1535,963220717485148571653146001480),(1536,118761685909711),(1537,262473514573395310948597170186),(1538,851283145722814619),(1539,118761685901393),(1540,127007486197935),(1541,972886933268275348),(1542,37782953726089375183773730),(1543,8412701696994047139994),(1544,65894353303266137857310770),(1545,981903480452669641),(1546,1040445877025063113),(1547,9335115471769533120691),(1548,12322888959833724805134),(1549,64683139808148346313629711),(1550,129207314809039),(1551,1058460275534569670),(1552,3357663246472329019406),(1553,123159866687693),(1554,103371644007166285533864018),(1555,86441553801713007995387935),(1556,1026942225236975816),(1558,118761685827751),(1559,927843788289327131),(1560,127558852329623),(1561,34088618942496),(1562,8043744286519219970071),(1563,11812593834),(1564,846779546699481242),(1565,1139513522277163178),(1566,7969898751338826875028),(1567,837765749569536142),(1568,1139539913509134509),(1569,1139539913509036205),(1570,810742502202212376),(1571,102266863739030),(1572,702645111263797276),(1573,981868288160776281),(1574,1053941280395296874),(1575,833266548525547670),(1576,12322906976431257542726),(1577,118209782366383),(1578,522467590393020466),(1579,138548129734672),(1581,1053968768856514614),(1582,53199082463666751791022216),(1583,1058470170803527855),(1584,1892581),(1585,8486204899225844039708),(1586,471007626116393116615566973361070117437462),(1588,96768768680081),(1589,62870673551084263922843784),(1590,96218677321873),(1591,1026944424327389329),(1592,927840490828922958),(1593,83568857112606),(1594,202317388111920),(1595,202317388111919),(1596,12064621012759039246370),(1597,76472675437228434505547921),(1598,12148154542),(1599,12765628834750780792858),(1600,990912328639144093),(1601,15638143161),(1602,13355929156955920621615),(1603,1062978719843836077),(1604,2535548817784198423396314847182882),(1605,1013423729169260689),(1606,3758489632),(1607,15638077608),(1609,123159664853081),(1610,83569393999902),(1611,9298212975317508284491),(1612,59485062437019639940397353020015870024),(1613,1053962173465305230),(1614,1585320401322639377),(1615,1585320401054588960),(1616,55617266144289887205113992),(1617,8412557571909225906329),(1618,1612347497450889254),(1619,8670996655768945770638),(1620,96768767614991),(1621,9298194954321929101383),(1622,127008760987814),(1623,1135035757280157795),(1624,138553901154409),(1625,936862535235526801),(1626,1040455771220271273),(1627,8707921672960638042284),(1628,8486430115490425069607),(1629,1062978719843836079),(1630,6863017558368784269462),(1631,114363102257303),(1632,85772107980828),(1633,128658296356969),(1634,129665559276916373820473366),(1635,1693410641006223415),(1636,13355924648408021327914),(1637,129205167063215),(1638,968375087236792473),(1639,1666395640378908759),(1640,8412728729038313152669),(1641,16913309813),(1642,1135006073687965813),(1643,124806650757288),(1644,8412557571359201657000),(1645,11437373169657520111647),(1646,981888085410529436),(1647,206715971493944),(1648,127007485976746),(1649,4612122917624391122976),(1650,1022435877098676374),(1651,68915671624569631903293594),(1653,1053955570891857998),(1654,113261912113209),(1655,1026924631440031901),(1656,8412557571909225906343),(1657,819754099772031033),(1658,113811198918822),(1659,37782879745444551734984751),(1660,1035947768244101210),(1661,8265123242997524987979),(1662,963853886832238615),(1663,8633913996085943459883),(1664,104576031409769848825667615),(1665,104580717454789893985386522),(1666,1008905284121591904),(1667,1035926881885814886),(1668,856725237389638863758914142234),(1669,4612122911575868964893),(1670,100949106358957323512569887),(1671,3800425643785434152982),(1672,3367548648892281095422663763606074239930875922),(1673,101708986712096),(1674,8412557571909225906326),(1675,65289853400915678606860424),(1676,9298226495469085237418),(1677,1008919572671488015),(1678,63),(1679,32439284351002),(1680,1040455771018879144),(1681,1008923976758140986),(1682,96723363782084074471358512),(1683,101716705263788),(1684,6491138614733418638985928229855264),(1685,126454038577185),(1686,138548666605592),(1687,122408351372412926619615298),(1688,113813212414094),(1689,9298212975316300472413),(1690,16980418656),(1691,1026919682966642856),(1692,13208350699117684908079),(1693,13872987473606244515896),(1694,12765556771658043711519),(1695,86447494243346117275418638),(1696,1135036313881764015),(1697,927843781712404495),(1698,1135030265761988697),(1699,927825092632322126),(1700,9335115471218166620317),(1701,6126025544605040431963892701560870),(1702,123315045737123898500644930),(1703,981883686357368922),(1704,810742502202146832),(1705,6862837345655286128655),(1706,1134990677303369817),(1707,8043613682685285965914),(1708,1135035762783133774),(1709,911161650945316168128233078818),(1710,139103590645948),(1711,9298140900131283918875),(1712,11584825526706189361181),(1713,13873086576989987078172),(1714,9298212957725321977899),(1715,767549120781160885580982378511),(1716,15975362285431414972430),(1717,202317388120111),(1718,1040450275608486038),(1719,4612167956919132602416),(1720,8670987648569691291822),(1721,916146359718113035518801985586),(1722,1711436585058967581),(1723,2891838),(1724,13577938674006167519262),(1725,13577839586018541125680),(1726,111611974221965),(1727,1139531116342124698),(1728,126450683093025),(1729,123616354679162591376637986),(1730,24830951459),(1731,11585037196439035527179),(1732,13355924651156800397354),(1733,109416420733248411758051358),(1734,15369764897),(1735,3506223),(1736,1035883994690215951),(1737,14363025557),(1738,113259898847265),(1739,68917073739273562312286415),(1740,1013426478417846350),(1741,986406529787338927),(1742,1585320401323089952),(1743,1585320400987488288),(1744,9335061428024181473313),(1745,1441247542431383584),(1746,1504317179809021966),(1747,102264782405689),(1748,522465939447799833),(1749,981897980947316763),(1750,4026925088),(1751,400864351462096913),(1752,102266795671609),(1753,1693479911513587742),(1754,7969714099905612546105),(1755,1441220604195168288),(1756,9664077854),(1757,34088887255057),(1758,69520835371000020790009888),(1759,66498963705999737239085204),(1760,12618036865563303231567),(1761,4787230566592869173743951543910560),(1762,13651613032277540520018),(1763,1035927976699158551),(1764,1504280895925338182),(1765,52174349017582079009859655311515041832),(1766,10201014302),(1767,810745251450986526),(1768,1053968769124950074),(1769,16979820577),(1770,1058448728581857425),(1771,68726657892412),(1772,436896997979963424),(1773,2211030263823540322784191168659484),(1774,1053962173465026702),(1775,1612347497383387183),(1776,68915671624570731414995094),(1777,12765556774406822780959),(1778,53881573195826),(1779,279240771163602958),(1782,1135033557250302054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19441c9875d15b1 0x209c502882916fe 0x2f6c0988d8101c2 0x230c50381ec8383) (w 0x158c52684ea83b3 0x1d740ec41ed8a32 0x2dfc1c981ed0ca2 0x15b44088d1d01c2)) (q (w 0x8f20f6c11d033a 0x169409a85b30032 0x347408e81c103da 0x6742b6881100a6) (w 0x292a0e0c05f0182 0x14c06083f90542 0x90c17841ed80be 0x2eac373822512ae))) (q (q (w 0x14c68e81c10d3e 0x33d46d141c183da 0x8940a8803903de 0x7b402985a51756) (w 0x1b9c0e0851f0182 0x352201ccd1d0d3e 0xe4594899703e2 0x194c0e0851f033a)) (q (w 0x17c0608b350382 0x7fc07b87148073 0x144c1a28cdd05be 0xa7c0d78cd90b5e) (w 0x2c2c00582170b8e 0x2bdc2bd818f1442 0x34c202fc8110ada 0x323c21681af042e)))) (q (q (q (w 0x2bdc1b8818f15a6 0x2c2c2e1805e8183 0x2b04329823b0182 0x2f4202fc8110ada) (w 0x3062ce83fd0456 0x1e0c5118c570c65 0x5463bf8a2b0dce 0x1844306843717d5)) (q (w 0x5464b78151033b 0x2eac08e80590271 0x54456e823b0456 0x296c1208cd90582) (w 0x171c14f82a1035e 0x307c001800b042e 0x17c0608a211616 0x15b456082f100ba))) (q (q (w 0x20442ce857b0aca 0x34740c7837115ee 0x6bc2d640598072 0x333c453405f80b2) (w 0x3062bb85711166 0x5463e1853b0f9d 0x292c1fc838b0b55 0x17e02c805f042e)) (q (w 0x347459b89431191 0x33641148c868383 0x195421081c1069a 0x8ac1fc83fd0ad6) (w 0x34741ea876905e2 0x34c41d88ac11636 0x85c52583fb0072 0xd1c66c41c180b2))))) (q (q (q (q (w 0x7043298c41085a 0xfe402c856b1636 0xfec01c8d310762 0x34520e0c2171496) (w 0x57c0b181830366 0x2b0402f823b0382 0xfec01c8d310762 0x2caa02fc2171496)) (q (w 0x2b04427841704aa 0x20720d9c0570312 0x199c6d941c19606 0x1f3c2cf863c83db) (w 0x194c0f6812d0f96 0x1da43c1896f065a 0x1a7c1ea8bab0dce 0x8fa0f8cd1d0456))) (q (q (w 0x6cc11081cb02c6 0x6ce02b818919ea 0xa840d981f105e1 0x16401c8d1d00be) (w 0x20743ba882680b3 0x248c662405f904a 0x367c46041b3923e 0x6bc66c41f19156)) (q (w 0x7fe2bd829d053e 0x115a114c8530fc9 0x31dc3a084130de6 0x1f543ee84f31416) (w 0x23b41df88530fc6 0xf543b482291246 0x347448d8a570182 0x8a664981430072)))) (q (q (q (w 0x23043f582b70e81 0x34740a18c930452 0x8ee5ad87ea8453 0x347434f86e710a6) (w 0xf0430b898c847b 0x250c63b891506ae 0x1f74121c7550456 0x16c11e87e30fc2)) (q (w 0x1e0c3b48d8f0e42 0x246c52b80c107aa 0x8ec02c82290a8e 0x347401c869f0dce) (w 0xf044c6423d87b6 0x1284115894318ee 0x34743f087dd094e 0x8ec11e8b5b0533))) (q (q (w 0x1da434f86e700b6 0x246c52b80c107aa 0x151c01c83db1a3a 0x75211dc0590452) (w 0xa6412141d58952 0x34ac0ea87e30fba 0x8a42a3823b00ba 0x1da43c18a570182)) (q (w 0x363c1ea891b0e42 0x3474178805900b6 0x8e20eac03907b6 0x1cc1e48c6b02c6) (w 0xe32114c425029e 0x2f8400b8c2308d2 0x8e40b181a1003e 0x8a4052807318d6)))))) (q (q (q (q (q (w 0x328a11dc0530032 0x1b9c11283330542 0x8ec08e8d1d0d3e 0x337211ec1d500b2) (w 0x58c11e41eb83d6 0x23d417181eb0472 0x47468e8039044a 0x75402c823b0292)) (q (w 0x8f66be8b0a83d7 0x8f40fc81ef05bd 0x52407281eb00de 0x14c00c80390476) (w 0x250a037c1d500b2 0x363c4cc81f10456 0x250c6c088f083d7 0x7ac0f7c22b17a2))) (q (q (w 0x64114806f07fa 0xbc402c805303aa 0x324c0d9406f9a3a 0xe41fe84250286) (w 0x6b40488a491a3a 0x1bc1b88053031e 0x14c0378a2100b2 0xadc622406f80b2)) (q (w 0x2eac150829704aa 0x8841128b010286 0x14c03781891662 0x37820d6cd1d00b2) (w 0x10945c38cbf0696 0x88459889f119ea 0x6b40298b010312 0x6b603780590072)))) (q (q (q (w 0x53c6458bc9170d 0xaec14a41d5884a 0x1d520f5cd3719b2 0x5a445488b50242) (w 0x5c1a881d503d6 0x1c840d680a50032 0x2cc41108b01123e 0x1bc0c48cf513e2)) (q (w 0x16402980391a3a 0x1661508c328073 0x2312037c1950d3d 0xbc20cac8770d82) (w 0x23bc47b41ad9866 0x2c52f41d5897a 0x25145e4855683d7 0x64029836f157e))) (q (q (w 0x294474811d1b1a 0x8a615d8ca083f3 0x22c05e846500d1 0xcc0f9806d128a) (w 0xd94260423b97da 0x2f8400b808b047b 0x8ec0b58183003e 0x7e42d28d8d0452)) (q (w 0x4744b780530032 0x118c18241f9814a 0xd9401083908477 0x7e60fc81428043) (w 0x90e4118123100d 0x109c1a780090475 0x125409c82650852 0x169425c811d0152))))) (q (q (q (q (w 0x125214ac243026a 0x158c0548a9d1572 0x4d425c82950486 0x23a14cc5a5023a) (w 0x125422f8299070e 0x2a413284b90ac6 0x4d42d2811d052a 0x641e48072852b)) (q (w 0x47414cc42500a6 0x90c09c81350b4a 0x17dc05842bb8ffa 0x1ff2182c9871362) (w 0x191c244431987f2 0xd964fb8a6886af 0x248a1c3c1611551 0xc56115831512ea))) (q (q (w 0x2dda1c5cb0900b9 0x634292438d8022 0x1e7414e43919532 0x6bc656439f831e) (w 0x101c18c43b18b2a 0x6c42d7431987fa 0xa744b141b1871e 0x359c4b2438f8542)) (q (w 0x1b9c4a386d10666 0x243c2298640877b 0xcb45ae86f50c3e 0x169c1ea87950dba) (w 0xfc61ea87690bfa 0xe2e24e84a50715 0x89422bcd1d0cd5 0xe3c56b87f50442)))) (q (q (q (w 0x1ff4053859f080e 0x2f3400a836f1012 0x174053849907ba 0x119624e84a51892) (w 0xe3c233ca551755 0xe3e1ee8499002a 0x2ac008896308cd 0xe3e68e83dd071e)) (q (w 0x27dc38d866d0c85 0x25743fd87f30ff2 0x102c6d74467901a 0x646da8baa88d3) (w 0x28643d88af1029e 0x1fec3f988050816 0x20341ea86dd108e 0x3172236c6531a3a))) (q (q (w 0x53c00c80511602 0x89411587b10fea 0x1f4468e89751b5e 0x12741c787ff0952) (w 0xef223cc4651006 0x1ff223fc7f712c6 0x11fc052803908da 0x128434f87f108f2)) (q (w 0x1ffc25487d11a3a 0x1194401849d071e 0x1e54158846688db 0x11b41ea83650dba) (w 0x1ffc25384a11a3a 0x11944018653071e 0xe3e09a8365893a 0x258c66f8bcd1011))))))) (q (q (q (q (q (q (w 0xd9424e80a7052a 0x194c1ea878312ba 0x17d43214295871e 0x1e42232c32d071f) (w 0x119e15882b50c5e 0x1bd405983bf0bfd 0xbd41948b5d0cda 0x119c31985a908ca)) (q (w 0xa543ff84a70942 0x1b743b487830f2a 0x194c406895d07aa 0xd943fd87f3100a) (w 0xa5668e83650b4a 0x20321b2cd1d1865 0x1d04401865311f6 0x311a236cd1d052a))) (q (q (w 0x254c4b14479814a 0x11fe23682a11982 0x347414a83191245 0xc664b182a11496) (w 0x1e0c40186531ac5 0x258c57383d50632 0x347414a82a11982 0xc6623f87f506ca)) (q (w 0x11b4150821712c5 0x2b9c4b143198632 0x257463181350542 0x169432982951a3a) (w 0x194c40688fb0632 0x347414a83190b4a 0xc6612e8724852b 0x172a236c2a91689)))) (q (q (q (w 0x15a44cf447f9a32 0x1984528874b0c36 0x20f2260c399072e 0x144e0aa81591992) (w 0xa9e46182a7112d 0x175c2de86051335 0xbac57f89c70eba 0xdfc5ba451f8622)) (q (w 0x17f415283bf0a3e 0x271c509897f12e6 0x2bfc22c869f0dce 0x175c058831105d6) (w 0x147e0d2805c8163 0x17d42fb810b0e7d 0x14ee48386e28217 0x32a2abc3510c9d))) (q (q (w 0x3e406245ab8a46 0x24a403e84de8b5b 0x16ce48f872d01aa 0x25322dcc39315d1) (w 0x2c4a545c38782 0x101c68545e58022 0x10e404e8c648c0b 0x9be13789c48873)) (q (w 0x2d7457f826714d1 0x15c1fd426795e2 0x166230dc3ab06de 0x307a0d0c1ab0342) (w 0x6344f841ab883a 0x320454d8706883b 0x279a30fc4b701c2 0xb1c484463d83e6))))) (q (q (q (q (w 0x29a2320c92914d2 0x18f416d464f8c56 0x18f60c5821b09de 0x10bc27683930595) (w 0x2772335cd7f0a46 0x19444978ca50bea 0x194c69689328cf3 0x12741d389a50fd6)) (q (w 0x1f7c68e87e9155a 0x24bc3a18b228dc7 0x1f7c4d78d1d0ca2 0xbc2383c4b30fd2) (w 0x1eac11282030436 0x2c8c0da816d06ee 0x24bc64c87670b16 0x194430b83930ed2))) (q (q (w 0x167c499870707aa 0x11c43f387eb0ace 0x347455683b5093a 0x6922c5c7ed0fd2) (w 0x1b8c3ef858b0ada 0x12cc3f487df135e 0x1b8e68e89328b17 0x127432987ef0c2a)) (q (w 0x1b1c58947078fd6 0x7a43db865f086a 0x2d7437a472f8c2a 0x98c39780b309f6) (w 0x1dec3f387dd0faa 0x1cbe2d3819f1232 0x17843db86f30631 0x1cbc322864309f6)))) (q (q (q (w 0x18543f387dd0faa 0x24643bd83d50f2a 0x2c5a18cc5a7033e 0x10bc245860b0aca) (w 0x18c418c87e3153e 0xf5448c87830ef6 0xed424e861511f6 0x16042d887e9155a)) (q (w 0x1cbe68e89910e0e 0x19441a8870918a1 0x1ada39fc40b1272 0x1ade328873f0eba) (w 0x1cfe3ed82eb1bad 0x2c5c1a88dc9168d 0x1c243ae85430aca 0x1fbc01a8651072e))) (q (q (w 0x175c27f80b28e87 0x1d0c35b87ae8eff 0x2ab425b877f0fa2 0x157468e858b0fd2) (w 0x1fb432987ef0abe 0x187c39f44b78e5e 0x156468e87e9155a 0x1cbc3f686530fde)) (q (w 0x375a25bc4b70fc6 0x12dc14a855985f6 0x1fb468e86530fde 0x13ba25bc7070e5e) (w 0x22bc628455f8482 0x8cc09689868b17 0xa841f18b2c8c3f 0x23d453482f1044a)))))) (q (q (q (q (q (w 0x180235bc2eb1416 0x1432383c6330656 0x167c2d384650632 0xff4637844b0e0e) (w 0x1adc08e81230ac6 0x1e5427886430bbe 0x284c3d786dd0f06 0x271c30f89350f0e)) (q (w 0x1fbc1758dd70c2a 0x1fa43f387dd0ca6 0x1f4c68e84b70a8e 0x2cb453443198fb6) (w 0x1cbe68e87868d6f 0x1d0e3f7873f89e2 0x150a3bfc4471611 0x213429e45438ace))) (q (q (w 0x12c107817102ba 0x1fb46a087d70456 0x1cb435f8a850a86 0x1f7c48f869f081e) (w 0xfd460987eb0ad6 0x146442887e306ea 0xbec17c82f50fa2 0x1f743ea87ef0e86)) (q (w 0x347425b87e90fce 0x194c27883190fa6 0x1fac61685988a7b 0x162c2ce859f06a2) (w 0x1f7c56a87e3133a 0x34743f48425084e 0x1fbc2d884b70a7a 0x15643e847438ca6)))) (q (q (q (w 0x34743a18563029a 0x12dc29e86530fde 0x2ac672821a8ab3 0x8ac1788d4103a2) (w 0x1adc3a1c8f5044a 0x4740a687d105f6 0x194c3f78d1d0632 0x1e162ac87ed096e)) (q (w 0x2c245cd8ae31381 0x303430047918fd2 0x1b9c3b4832d0bfe 0x1e44596869f07aa) (w 0x112c3f787dd0faa 0x8ac6ea82f08f23 0x10a42138791044a 0x1e142b1842518de))) (q (q (w 0x12dc3f485590fda 0x194c29e83191a3a 0x1fbc17d87428ab3 0x1d0c6eb87ec8e87) (w 0x5343e882fb0d6e 0x15641fe8563023a 0x194c3f78d1d0632 0x254218cc4b70a7a)) (q (w 0x1bc15082f10156 0x1f9c3ee87d51756 0x4b411989c30fb2 0x34743e983190f5e) (w 0x12c419489dc8633 0x13cc27a89d48a7b 0x1dbc10182cc8ab3 0x80e194832b049a))))) (q (q (q (q (w 0x93468f8b7b0d41 0x1ee4020885c8d6f 0x3ac491881e8e87 0x10dc25487e281d7) (w 0x354a254c4870912 0x1e16494885f019a 0x13aa3c8c0950631 0x33246a7479d8a2e)) (q (w 0x126402e47ab98e2 0x1e463c88cfc8f63 0x16ec567863b133d 0xe5c68e86510eba) (w 0xe5c0e287668f6b 0x1f1e6dc8c8c8f7b 0x6bc06247d1937e 0x287a0d8c1b10b5e))) (q (q (w 0x169c20286010656 0x26023ebc3d50ed2 0xcb415882b50cda 0x1f8637a8af10fbb) (w 0x1f2a3f3c04b1bcd 0x25fc40a47f3825a 0x1b6c68447f59052 0x7d40f98ba28ff7)) (q (w 0x1ecc09487ae83eb 0x4fc09687d28f5f 0x73c5eb413f8f5e 0x1ffe30a899e8f5f) (w 0xbac1674809886e 0xeec4db480d81b6 0x198c38283a312b2 0x1c2c1f483ed0056)))) (q (q (q (w 0x177c4db43a3923e 0xe6426f484f89fa 0x35421c439981b2 0x214e591887c8873) (w 0x372a453cb6107d5 0x22ae0cb824d0546 0x347c12682091629 0x1406248e7863e)) (q (w 0x283a474c08b017e 0x2d0455048ef8292 0x1772483c015185a 0x355446245dd872e) (w 0x254e5968baa929b 0x20a4aac24d1211 0x227c041c6510ace 0x16f24aecd1d113a))) (q (q (w 0x19443ae874f19f2 0x1d3e25288b08b7b 0x179a4b2c59f1949 0x13c447645e78826) (w 0x21dc51e887092e3 0x26761268a829323 0x2fe2092c1251025 0x106442e87b906da)) (q (w 0x131a4d2c3fd147a 0xbdc47a44c78686 0xad415885e70cca 0x155420985070e82) (w 0x127442d882d10ca 0x35dc3fb850313b2 0x4963fb812513b2 0x4943fb813d11d9)))))))) (q (q (q (q (q (q (q (w 0x218a092c49d13b2 0x1052092c1250ca6 0x23ea1c7c2fb071e 0xe3c4094415965a) (w 0x1e0c3ca86150c62 0x2764092886d07aa 0x15a2092c49d0fee 0x1b1c32b84311b0e)) (q (w 0xe3c2f0865e871f 0x375a1c7c2eb0c86 0x1bc434d856905f2 0x160c1c782530d86) (w 0x21942408a61133e 0x1dec3ca885b105a 0x67c34f866f1232 0x18541ea87830c62))) (q (q (w 0x27424e88fb0562 0x21641758afe871f 0x2f3c2178c8110d6 0x1744ec83210906) (w 0x14345ae87868903 0x1d1424284330dea 0xed4240837b071e 0x12fc56e805d10a2)) (q (w 0x216c41688650972 0x151c09280e910ce 0x67c48f87211026 0x18541ea87830c62) (w 0xdee24e89d911f6 0x185451a8ddb0c85 0x23ec1bd8b2c871f 0xdee4e889d9093a)))) (q (q (q (w 0xb721dac6470e89 0x384080808d04e6 0x1052240c45d024a 0xc1c4368415893a) (w 0x4944ec8c810902 0x12743ec812b12e2 0x12064ec837b10c6 0xb8c1838dd710d9)) (q (w 0xea41e6886b0206 0x243425d8521181e 0x49407089d910ce 0x293464043cd8902) (w 0x218c24e88ed09e2 0x120609289d906f6 0xf341bd88630262 0x12fe0158b7c879b))) (q (q (w 0x156432b80d9022e 0x27449188ed06ee 0x247c3968691076a 0x1c8419081310a07) (w 0x20b4432805d123e 0xdec431849d10b6 0x218a2c1c8611026 0x1b234dc37b0262)) (q (w 0xd40828053016e 0x327c08f885d0f72 0x23b41fe84f10f2e 0x247c4cc869b1246) (w 0x12744338583121a 0x27641bd8863024a 0x1d0208fc8611026 0x1f64095849d165a))))) (q (q (q (q (w 0x47c1bd886313b2 0x147a08fc813079a 0x113c4cf89770aca 0x1a5c33286f90dea) (w 0x21a442e833105ce 0x21944998c9f0bf2 0x1b7442c885b105a 0x247c39083d50e76)) (q (w 0xdec43188ed077e 0xad4158837f093a 0x360c198412b8c56 0x185c20985e70dea) (w 0xac415a812b0c62 0x216c41688650e82 0xf543c186dd10b2 0xdec43188ed077e))) (q (q (w 0x2dbc5d543cd893a 0x193c31586f505ce 0x244a28fc6170c32 0xf5439d8131079a) (w 0x27641bd8863093a 0x1e6a1e6c11f1026 0x48c40945838ca6 0x16b42b1464f8fee)) (q (w 0x1b401a879b15ba 0x16b6327811d10ce 0x1e6c637855d1a2d 0x193c08e88670b5a) (w 0xdec3cd455d8016 0x157608e855d0186 0x160c43689d911f5 0x16b62ae849d0542)))) (q (q (q (w 0x3e434dcc6f0ac5 0x291c42c46c38116 0x1cc0d38475098a 0x216c41688650016) (w 0x3dc2c1886d023a 0x31bc1ba856309e2 0x2f40198035069e 0x474433864f0d86)) (q (w 0x21a458880ae81ef 0x29542cc805d1082 0x4c00880a70f42 0x184033842510ba) (w 0x149c0d8856307fa 0x1b0c05e80f7068a 0x4744ec88670f36 0x1862d6855d0c9e))) (q (q (w 0x13140d3800b00d5 0x149c518810504ee 0xc32033c64f023a 0x19c3cd40af83e6) (w 0x19e2ae80b500c2 0x2c0368c6f0f35 0x18408e886700ce 0xafc0d3807480cf)) (q (w 0x1574433879b18de 0x2f4045827900c2 0x193c2d6811d00ce 0x2dc34d40618032) (w 0x19e01288510116 0x214401a8065149d 0x18407d4065804a 0x2b7436180bc80c3)))))) (q (q (q (q (q (w 0x4a440940b5806a 0x27ea030c0610fb2 0x24a205bc21f12ce 0xbac53440f7818e) (w 0x3ee42c806110da 0x87e0488d6d0131 0x17542eb8cbb10d5 0x187c3a4884110b2)) (q (w 0x216c416886500de 0x34742cf881300c2 0x2fc03380c2898b 0x574387805d014e) (w 0x1d2415a85df0bc2 0x13143dc8b2d108e 0x167c48a8cdf0542 0x216c41688650c2a))) (q (q (w 0x15ac1bd806110ce 0x34741ea87830dba 0x175c577406790d2 0xbe46a0886b18b6) (w 0xabc420833110b2 0x8cc30f83330566 0x5343ec87b900de 0x1b743ae80670296)) (q (w 0x219443683d50ca2 0x204c030885b105a 0x19e329856b1a3a 0x182c30882610f59) (w 0x135c426874b0ad2 0x25041f5807901b2 0x1d0c52e8b53063a 0x18442d882d0f72)))) (q (q (q (w 0x247c385869110ba 0x2982157c9190ef6 0x1e406c84d70f5a 0x217c18e811707d6) (w 0x2184030885b105a 0x1dec48f870b0d22 0xbac25844c59232 0x173c4ef81b510b2)) (q (w 0xe5c4358a8b0be2 0x1ec226bc86d0726 0x135c1f48b7d06a2 0x135e01d80910226) (w 0x574435822f12e5 0x2164063884d016e 0x210426b8a431252 0x211c262803b1622))) (q (q (w 0x109c4368615175a 0x21941fe82af0ca6 0x204c030885b105a 0x2174033858106f6) (w 0x1e0c3b486dd10c2 0x247c396870b07aa 0x2e8442c40b79a3a 0x17417182eb098b)) (q (w 0x13c41fa86150f0e 0x534329856310da 0x19c1bd8d1d10ce 0x102c15743f590c2) (w 0xfd2157c85d0f72 0x204c43082af016e 0x2de03385811a3a 0x1ee4436846911f5))))) (q (q (q (q (w 0x52c0a68653165a 0xdec68e80610ac6 0xabe05b851910ba 0x1d0c5a98b9307d5) (w 0x347440980610f72 0x1c2c348851910ba 0x8943ad884087eb 0x17449285ff0f4a)) (q (w 0x18545d688470d26 0x194c637886d0896 0x1b743b4878307ea 0x216c41683d5123e) (w 0xdec68e806110ce 0xabc1fe80b700ce 0x254c68988e8816f 0x347403085610466))) (q (q (w 0x10943dc89af06f6 0x1312157c867016e 0x1e1c23a886105c6 0x52c53684f10a32) (w 0xfe401d885f043e 0x20b4432837506c6 0x3474409806110b6 0x19c1bd8c0100ba)) (q (w 0xabc329886d0c2a 0x2cb455b4067816e 0x21442b1814b0fb2 0x21b41ea878300ce) (w 0xabc600805d0ca6 0xdec68e8867016e 0x2de28c8afc80cf 0x322210fc3a90195)))) (q (q (q (w 0x14a432642af833e 0x11a601f86ba87eb 0x131666d876f1029 0x18ca26bc9cf1771) (w 0xa22294c2a9169a 0xc74409455d82f2 0x28422c1c85910c2 0x239c57d45ad894a)) (q (w 0x17c63ce8da08b9f 0x187e2198459133d 0x94a327c37f17e5 0x97421d879905de) (w 0x1b144cf860d0c62 0x143c379861511f6 0x21a462d861f0c9e 0x3a442d882d10ca))) (q (q (w 0x248c47683bf024a 0xdec431849d00c2 0x24643bd87531202 0x94e435891b139a) (w 0xdfc0cf8c891bad 0x219430a88fb0c62 0x218c24e885b105a 0x18451e443b86f6)) (q (w 0xe1421d886a8d27 0x2174433853310c2 0x1274030892311da 0x2464480837b10c6) (w 0x4ac318443b9a3a 0x2184287848108b2 0x2404074885b10ca 0x1d0420983bf1232))))))) (q (q (q (q (q (q (w 0x218c47681251246 0x12740308d1d06f6 0x4ac5ff85588257 0x23b442d886500ba) (w 0x248c2098919137a 0x218c68e849d00c2 0x248c21d89a506f6 0x218c0308581093a)) (q (w 0xc82095cd1d06f6 0x147c3c7443b8a06 0x243c0cd81e306fe 0x2cb43388ba9143e) (w 0x10ec02e890d0fb2 0x13d44de86dd1026 0x24641ea89230a66 0x127443089d911da))) (q (q (w 0x18442d882d10ca 0x218c09280e910ce 0xdfc287443b86f6 0x10545968a53143e) (w 0x494074885b10ca 0x248c1df89191202 0x12741bd886311da 0x1324433890d00c2)) (q (w 0xe14129437f8876 0x1ee4204885d0256 0x17426183cd0292 0x1324092886706fe) (w 0x127403089230876 0x4ae4ec837b10c6 0x131c09281490799 0x1ee4129c12b06f6)))) (q (q (q (w 0x127448889230832 0xdfe1bd886300c2 0xe16095837b098d 0x18424e84191245) (w 0x1ee44ec837b10c6 0x47c09283850292 0x49624e8692823f 0x23e4304876710d5)) (q (w 0x1ee442e82d309be 0xf402380290056 0x246c4f586d501b6 0xb4e030831d0076) (w 0xdfc0928d9b10b9 0x218c4ec812b1846 0xfdc3a1412586f6 0xec49183fd04a6))) (q (q (w 0x47c42c8813063a 0xdec431812510c2 0xdfe030849d13b2 0xe4c0cc85b30cad) (w 0x13cc129837f0f72 0x248c092886105a6 0x204c08f885911da 0x216c4168865093a)) (q (w 0x4ac1bd886300c2 0x9cc12b411f93b2 0x218a092c2dd0202 0x4ae030885d147a) (w 0x24a0ccc9cb0aa9 0xaa419742538122 0xdee2a38d3485a7 0x334a1bfc5d70105))))) (q (q (q (q (w 0x159c21b899f0ca6 0xba41fa88d0870b 0x15fc1a382e305d6 0x32ec17843478afa) (w 0x275c2b38808879b 0x5a465d8653119a 0x15e42be816702c6 0x102601c889a87eb)) (q (w 0x59c68389d317ce 0x172a20ac16902c6 0x15f42bc804503ca 0x10ee0f081c883cb) (w 0x23ac106804b0835 0x1acc38681e50876 0x250c1e086f50dde 0x222c2b788cd18ea))) (q (q (w 0x129c1c282c30a8e 0xbc411584150942 0x194450989ad07ea 0x341c3be88b51a3a) (w 0x58c0b4816713a6 0x28941c288cc83cb 0x27ac0da8b7d0726 0x34742be891b0962)) (q (w 0x21ec06d83471a0e 0x58c0b4816713a6 0x59c3be88b503ca 0x23320f2c16902c6) (w 0xb0414e43859bae 0x125424d84b9002a 0x111c055816302d2 0x1ba0f2c1e5069a)))) (q (q (q (w 0x20e42b787c9025a 0x2a52160cd1d1116 0x3664025820f1326 0x8ac1a683fd0582) (w 0x15e42bd898f05e2 0x2e9c10742c19a3a 0xfd62bd85790096 0xfdc1c984371739)) (q (w 0x5b41a8820f0076 0x2fdc2ca859313a6 0x1c2416083f51136 0x19444de89eb135a) (w 0xbc411589191236 0x15e43be81e5131e 0x59c0b481630af6 0x10aa0f2c8b51a3a))) (q (q (w 0x33cc146809104ca 0x34740b3816902c6 0x5a467942c190ce 0x1a7a1fac16702c6) (w 0x10ae36884159a3a 0x1d4c4ff8c611191 0x22a416083511232 0xfd468e842b19b6)) (q (w 0x337a160c1e510ce 0x194c2ca8d0719a6 0x59c0b1857902d2 0x2464480816d0af6) (w 0x34740f283f50582 0xd1c53441e59046 0xb061548d1d10f6 0xadc3f482591999)))))) (q (q (q (q (q (w 0xd1c68e8a690542 0xe1212cc16910f6 0x23d411582f11976 0xdec4eb8d1d0afa) (w 0x58c0b4857904b2 0x904350438582ce 0x38464082dd085e 0xb8c17d88070a32)) (q (w 0xdec4eb8cd5070a 0x59c0b4816304b2 0x32a12cc1e51a3a 0x32ec5378519075e) (w 0x24041788cdf100e 0x29a448c822b05f6 0x34742be834b1386 0xdec66a89d707ea))) (q (q (w 0x79412c88670582 0x59c0b181690af2 0xe1668e8a6884b3 0x1df405089e51211) (w 0xb8c17d880701c2 0xb041bd89d7070a 0x79468e828107ea 0x5a40b3825913a6)) (q (w 0xd3422242c182c6 0x10ae28c8c80875f 0x226c59d87e70799 0x13ac3be80c70072) (w 0x59c2be834d0696 0x15e41d7816302d2 0x347411588728697 0x59c0b1837b13ae)))) (q (q (q (w 0xebc215880702d2 0x23321e6c1e504b2 0xf341788cbb1522 0x201c17d834b09e2) (w 0xdec4eb83af0856 0x79468e857d0af2 0x58c0b4816704b2 0x226a1a5c2c110ce)) (q (w 0x27fc466835917c6 0x5b41198d5112ca 0x23d41508753172e 0x263c6838a691232) (w 0x79468e857b0af2 0x21ec1a382c110ce 0x5a40b3825913a6 0xbc212cc34b02c6))) (q (q (w 0xd1c68e82591416 0x249212cc34b10f6 0x1d2415a82b10942 0x222c41c86331266) (w 0x167c68e89191202 0x274c1bd89d719a6 0xb060b1816902ce 0x16540b68cdb1045)) (q (w 0x23244c7886707ea 0x15ec2bc89d30582 0x19a40b3816902c6 0x3692160cd1d1232) (w 0x14641468563021a 0x1df4121816d06a2 0x29bc44d85950b26 0x96408e857b1192))))) (q (q (q (q (w 0xfd447d849d10ce 0xdec4eb85791a3a 0x5a40b3816303ca 0x19a448083f519be) (w 0x347432887091232 0xdec0b3816919aa 0x158a1a5c2c102c6 0x167c25c870707fa)) (q (w 0x90c09485190fd2 0xd2c4c78d070efa 0x240450982c119aa 0x15ec2bc89190ca2) (w 0x34740b3816902c6 0x7941bd8259023a 0x1aec086828c8583 0x1df46308d0702ea))) (q (q (w 0x219c1fa89190cd2 0xb04178822b04b2 0x59c0b481631a3a 0x2a4553829e8697) (w 0x298422282410972 0x4a43f4842f069a 0x58c1bd89d704b2 0x24643bd834b02d2)) (q (w 0x59c0f284eb1a3a 0x6dc5ea434b9046 0x12c412e82b5037a 0x21ec1a3897f123a) (w 0x222c41c856f01c2 0x59c0b1837b13ae 0x90c063822b02d2 0xb04178825903ca)))) (q (q (q (w 0xd2c68e83d50dba 0x90e12182588583 0x79412185190581 0x7946c688f483cb) (w 0xa845cb42439a3a 0x263c68381890b5a 0x59c0b1857902d2 0x79445f8d1d0af6)) (q (w 0xaa4252874084b3 0xd1e0f28d8c8583 0x347412c82c110cd 0x9661a381e5117e) (w 0x26c21a5c0ab188d 0x13c44e1837b8bce 0x12ac17182e50c9a 0x15bc2bf8741070a))) (q (q (w 0x347444588390afa 0x5a467981e5117e 0xebe0b3828102c6 0xd1c1d7834b10cd) (w 0xb021d7c87b1152 0x9641d743cd9a3a 0x1dd41638b6884b3 0x13c42918d07116a)) (q (w 0x1dec0b6864d0b2a 0x24644ee880705c6 0x15fc2bc89f90486 0x79445f857d0af6) (w 0x59c0b481630456 0xebe68e82f1037e 0x219c1fac0ab1411 0x277454281750f56))))))))) (q (q (q (q (q (q (q (q (w 0x58c11585671236 0xbc40df816702d2 0x314221dc8a91a3a 0xd4420388550d7a) (w 0x16542c9889b02da 0x22d421d88c914de 0x79445f857b0af2 0x22a468e82f1037e)) (q (w 0x148c32643af875e 0x27e4121880705c6 0x32dc11588cd075e 0x15fc2bc825905e2) (w 0x22fc68e81670afa 0x1952121c87b03ca 0x3532121c24303ca 0x15bc2eb82670f46))) (q (q (w 0x22fc68e888b1072 0xe0212cc23103ca 0x2cf45a5823104ce 0x20e42b78d6f147a) (w 0x1da40f288bf1116 0x2d72133cd1d07aa 0x23d45d585fd033e 0x20e42b782591a9a)) (q (w 0xf543b487a31116 0x79445f85d71a3a 0x1274603889a833f 0x34744768b3d0aa6) (w 0x58c3be8b431332 0x79445f816702d2 0xf8c6794259868e 0xcc453482250542)))) (q (q (q (w 0x9642788d5d05c6 0x59c0b48163068e 0xe0668e83d50dba 0x226c537819f0e65) (w 0x1e541c089d704ce 0x1df45a183d51332 0x15f42bc8cbb119a 0x34740b3816902c6)) (q (w 0xd1c12181e5117e 0x17f420982ae833f 0x20e42b7863f0f4a 0x8ac0f288bf1116) (w 0x1da41a38c331416 0x34740cf82f107aa 0x1934468426784b2 0xb8c12c84f104ce))) (q (q (w 0xd1c0cf82f11416 0x67e68e857d0afe 0xb0451e840910cd 0xc1c4038121027a) (w 0x34742be857f0c9a 0x274c12181e5117e 0x58c0b48167033e 0x22d41ef880684b3)) (q (w 0x9644eb84f70a12 0x79445f834d09e2 0x5a40b3819f0486 0x484476424382c6) (w 0x67c0f288bf1a3a 0x90c0b1816902ce 0x11a2090c1e51b1a 0x2946394163845a))))) (q (q (q (q (w 0x59c323848482cf 0x206c21780911a3a 0x5a6246878082cf 0x3fc09c416782ce) (w 0xfc42f40ff823a 0x23dc06d8ac8833f 0x306c2128c9283cb 0x217c48c89bd090a)) (q (w 0x17436b810f05e2 0x347401c800b03d6 0x5a40b3842f0122 0x59e0b48449014a) (w 0x2c2cd86d70ad9 0x4fc005897a82d3 0x59e0b380a50286 0x79645881e510ed))) (q (q (w 0x8b6212814f0ac5 0x2eaa0b3c01302cd 0x1094115803f16ce 0x1a0c178403f9a3a) (w 0x34741c38a470f0a 0x5ac61c8b9e8487 0x4641218aeb007e 0x2d5c5188139052a)) (q (w 0x247c3488561018a 0x10944d784e708c6 0xfec69889a30bc6 0x2b40488d1d03d6) (w 0x4c36b80050022 0xfe09081670016 0xff42128db91285 0x347401f882503d6)))) (q (q (q (w 0xfe009801102d2 0x2c69881eb085a 0x46622283450026 0x230c25281990909) (w 0xc1c25281d88333 0x299469185a50202 0x17408e80c50542 0x2ebc29a40c59392)) (q (w 0x159c0da8611049a 0x3140cc81f111b2 0x1dec54284851392 0x246c39d87210da2) (w 0xf5448f869f1232 0x4644a2845d08c6 0x17421780911a3a 0xfc36b8005015a))) (q (q (w 0x139c1c981eb07fa 0x2c00983fb09c2 0x440b4812102ce 0x117c5ab403f8026) (w 0xfc22440ad8692 0x2ed450d8c00807f 0x31601f848d0922 0x248a08cc0a7007d)) (q (w 0x5a668e88b11896 0x2cb45218a651025 0x66604885e5095e 0x6641788b2d1865) (w 0x3474491869f0da2 0xab40d6416982d2 0x207c0f287e50bca 0xfec1c9816910c6)))))) (q (q (q (q (q (w 0x464517800b07fa 0x59c21780911a3a 0x316062803f0922 0x31606281190285) (w 0x1244062800b0dad 0x124458640c5807e 0x25943e64119807e 0x5d448c875302c6)) (q (w 0x2304097819e82c7 0x2b1442f412f8f96 0x4bc05381630282 0x1eb2097c09105e2) (w 0xb2c013826100fe 0x217c494899f0c22 0x216c030886b18b6 0x2a1448c877b105a))) (q (q (w 0x29dc2e0407f9236 0x198c2838c9c82c7 0x223c3e688c301be 0x55c127824d02c6) (w 0x1cec4cf86110aee 0x2a1448c877b07aa 0x8944d440df9236 0x5a63f681638d06)) (q (w 0x5a42b381630fd5 0x24a401380df140e 0x244053814110be 0x1fc68e856d1316) (w 0x24468e800b025e 0xdd41c984c9085e 0x262c22083a5069e 0x3142b681190022)))) (q (q (q (w 0x1fe090803f02ce 0x124403f89451275 0x1fe090803f0882 0x9340da8baf1029) (w 0x1dec54286110b82 0x209448c891b140a 0x262c03f8813104e 0x4641c984e70022)) (q (w 0x59c2178d1d0ada 0x105a03fc0c5007e 0xfc03f84910016 0x3594475407f818a) (w 0x37e6cb83f8818b 0xfc248800b082e 0x37a08cc12100fe 0x27dc6d640df8242))) (q (q (w 0x1a0c07f80ad044a 0x73401b86530ac2 0x108461484250446 0x4844a589af08c6) (w 0xfec36b894b01ce 0x19c201bc3f91a62 0x109468e822b027e 0xdc17883d50dba)) (q (w 0x46400583f9014e 0x12440b38d1d0022 0x30ca008c07f007e 0xa8414b4037937e) (w 0x123c25a893e807f 0x44249407f8242 0xfb465c820e815b 0x247c34f870b0d7e))))) (q (q (q (q (w 0x18dc30a8d4481ff 0x148422341198c66 0xea45e3412f8692 0x4841a741418692) (w 0x59e090893e82c7 0x24320b4c1211279 0x48428d41998242 0x6b609089ae833f)) (q (w 0x2ab20e6c121157d 0x48449c41d98242 0x7ae0908adc83cb 0x238a0b5c12102d5) (w 0x48428e41f18242 0x96609087a88487 0x107a130c1210a5d 0x48415c42678242))) (q (q (w 0xae609083ce855f 0x31ba160c12114e9 0x4844d142cb8242 0xd360908cd8868f) (w 0x33c21a7c12119cd 0x48460743818242 0xebe09089028753 0x33421e7c1211539)) (q (w 0x48442843df8242 0x10260908acc87c7 0xf2220fc12119dd 0x48469b43c98242) (w 0x10ee0908944885b 0x329a224c12116e5 0x48414c445f8242 0x19609080648533)))) (q (q (q (w 0xb7205ac1210169 0x48617183271786 0xfb2234c9cf1689 0xa1c5d54481914e) (w 0x2d440088d6c891b 0xcec19e8a7c891f 0x130e4578aec8923 0x131e19d83391a79)) (q (w 0x130e19c83370985 0xcf43ff44e19106 0x4c440b451b8676 0x224433e86531112) (w 0xc7e422831f0a36 0x124228ec2a903f9 0x1d4c59144919782 0x347419e83371232))) (q (q (w 0xc44248451f911a 0x247a248c86f0623 0x74467045218626 0x1d9c0da8ce08a5f) (w 0xcf419c852f111e 0x124418f851f0626 0x6ae0d581d88923 0x223c56c86531121)) (q (w 0x1d7446f8889067a 0x148438583130ca2 0xce419b84911106 0x894171851c8a5f) (w 0x14bc0e88a7905b6 0x1dec43786110482 0xfbc48c83110076 0xce419b84911106))))))) (q (q (q (q (q (q (w 0xc7c189833b067a 0x3792188c5210e16 0x904189c33b067a 0xce61748d60863f) (w 0xcdc1ab80ab1109 0x216c68e83378676 0x131a19dc0910622 0xa4e40b8d1d0526)) (q (w 0x1b5c2c880590535 0x205c0988d1d0076 0x166188885b1112 0x16408b82c714e5) (w 0x1a7c34882410dce 0x4c468e8b430626 0x2224188885b102e 0x16614988870a3e))) (q (q (w 0x24400880f7151d 0x205c0988d1d00b2 0x35c414988871112 0x21bc1008293110e) (w 0x16640b8d1d09c2 0x3de40b8d1d0985 0x2e6c0c781d315ed 0x216c07b88830072)) (q (w 0xcec02c851f0622 0xc44408885a80b3 0x138402c856d0a3e 0x271202ccd1d102e) (w 0x1644228d1d063e 0x166188885b0a3e 0x347402c8091066d 0x59a02cc31110b6)))) (q (q (q (w 0x3de1b6848f0966 0x194c4488d1d0a35 0xe9c0b1405980b2 0x36408b416786c6) (w 0x7cc11c41d3808e 0x38409d429395ca 0x5840af830d0352 0x53401a82010526)) (q (w 0x31f4572415f8ca6 0x8040a6815f1746 0x2eaa0a6c0350692 0x125a0afc233025a) (w 0x16243088351085e 0xa4e37281168353 0xa7419881330f4d 0x1a2c15086dd052e))) (q (q (w 0xec11281170526 0x62c0e8894b0436 0xc3628c85628537 0x2e641d583831839) (w 0xc4e1ff85528623 0x158a18fc1cf0701 0x38c27643378596 0xcf66c88cb88677)) (q (w 0x32721c0c0810909 0xdea1c1c14511fa 0x13e4194c0590652 0xdee117823105fa) (w 0x30ca1d3c1291051 0x219438143ef99da 0x12c1078153091a 0x19444d6869f0646))))) (q (q (q (q (w 0xfbc11589bf00b2 0x12432b44919866 0x24413344c380b2 0x9c06a8b84898f) (w 0x217c49483570946 0x128e02c8437076a 0x168c2c483790c61 0x9c4ac86ea89c3)) (q (w 0x294461084d909be 0x16421b84a70942 0x163c41d44f99a3a 0x37620acc15302b2) (w 0x347448f451b9a3a 0x147e68e8af28a3b 0x1562290cd1d1245 0x1a4420181d30dee))) (q (q (w 0x16448f892311da 0xde42c5452f9a3a 0x16468e85490ab2 0x155602c8b628a6b) (w 0x3474145868f0229 0x15be18187ae8ac3 0x347452283e51245 0x15ee2e3821a8af3)) (q (w 0xf5205ac0650169 0x1c2c24043d59a3a 0x23b22becd1d123e 0x34745b4457f9a3a) (w 0x1cc03280708b1f 0x83a032c4250792 0x347410640719a3a 0x83e68e8332841b)))) (q (q (q (w 0xcb2198cd1d0661 0x347408a432d9a3a 0x45e68e8116822b 0xa2a08dcd1d0235) (w 0x3474146428b9a3a 0xcbe68e832e851b 0xa22199cd1d10ad 0x347414742899a3a)) (q (w 0x164668e885e851f 0x23ea2cdcd1d10e5 0x347429945a39a3a 0x178e68e89088a67) (w 0x1d2231fcd1d121d 0x347448c46479a3a 0x194668e86508ce3 0x2345c0590e1d))) (q (q (w 0x164330400180b2 0x198e02c86628cc3 0x143a347c0590d59 0x1641a0450f80b2) (w 0x1a4e02c86f28683 0x1bd234dc05913a9 0x16434e469f80b2 0x195e02c86568d3b)) (q (w 0x24a232dc0590cb5 0x34745a946ad9a3a 0x143602c850c8d67 0x2f9a336c0590cd9) (w 0x347417846bd9a3a 0x1b0e02c87b685e3 0x1c9a362cd1d108d 0x16441546d780b2)))))) (q (q (q (q (q (w 0x71602c81c48dcb 0x24c2375c0591405 0x34744cf46ef9a3a 0x1bce68e89b08de3) (w 0x249237acd1d1a95 0x164697470d80b2 0x347402c8d108e1f 0x1d0e02c8d4c8e4f)) (q (w 0x1d623a4cd1d12e5 0x16437b475980b2 0x10c602c84308def 0x132a3adcd1d11b1) (w 0x34744ee44cb80b2 0x141e02c85068efb 0x27b23c0cd1d1095 0x1644f447859a3a))) (q (q (w 0x1e3e68e8a0c8f0f 0x10423cccd1d1421 0x347450a44119a3a 0x1e7602c8d5a8f37) (w 0x28e23d1cd1d143d 0x347451e47a59a3a 0x1d0668e87408f4f 0x1e2a3d4cd1d1285)) (q (w 0x34743cf478b9a3a 0x1c0e02c87028f3f 0x29ca105cd1d0415 0x34742a747ab9a3a) (w 0x11d602c84748a9f 0x6ea3d7c05915c1 0x16412541bb80b2 0x164064424b9a3a)))) (q (q (q (w 0x347402c80768193 0x2ce68e80b280ef 0x343a3d8cd1d12e9 0x34744f147b79a3a) (w 0x1644c647c980b2 0x1fa668e8d288fb3 0x2bfa1a9cd1d06a5 0x16416847ff9a3a)) (q (w 0x201e02c8a1885a3 0x2fa23b3cd1d0ecd 0x347452248179a3a 0x19d602c86749047) (w 0x49a350cd1d0d41 0x34746dd41279a3a 0x179e02c85e69057 0x36a2077c05901dd))) (q (q (w 0x347418e48399a3a 0x210668e8c10863b 0x9fa422cd1d13f9 0x164037427f9a3a) (w 0x34740f7406f9a3a 0xa9e68e82a683df 0x2c2182cd1d0609 0x16423340b180b2)) (q (w 0x211e68e8bd088cf 0xfc2232cd1d08c9 0x14ea1f8c0591a3a 0x3474260453b80b2) (w 0x16408544c180b2 0x1eb602c87ac8217 0xef2425cd1d19ed 0x347452a43bd9a3a))))) (q (q (q (q (w 0x6ce68e81b2909b 0x18122d9cd1d0b65 0x347442746059a3a 0x14f668e853c909f) (w 0x1f9a33ccd1d0cf1 0x34743de47e79a3a 0x16464447bd80b2 0x156602c855890a3)) (q (w 0x1f8602c8d1d0fc1 0x1f7668e80590fb9 0x1ada320cd1d0c81 0x34741d146b79a3a) (w 0x34742c543a380b2 0x202668e88088b17 0x375a21ccd1d0871 0x34742e848579a3a))) (q (q (w 0x1f5e68e87d68ba3 0x254a01bcd1d006d 0x347407f485b9a3a 0x14a668e852881ff) (w 0x16b2169cd1d05a5 0x34741bf45ad9a3a 0x160e68e858286ff 0xd5a1c7c059071d)) (q (w 0x34744aa43579a3a 0xed668e83b490bf 0x338a433cd1d1321 0x34743a3486f9a3a) (w 0x21ce68e8a908e8f 0x16f2041cd1d0105 0x34740fe45bd9a3a 0x157668e855c83fb)))) (q (q (q (w 0x140a095cd1d0255 0x3ea02cc0591a3a 0x347430f40fb9a3a 0x123668e848c8a07) (w 0x57a0e9cd1d03a5 0x3474149415f9a3a 0xa6e68e829a8527 0xe0a26bcd1d09ad)) (q (w 0x347419443839a3a 0xdee68e837a8653 0x12421f7cd1d07dd 0x347462a44919a3a) (w 0x128e68e84a28c3f 0x7d243dc8ff0709 0x5942b741f582ca 0x5840d78cbc82cb))) (q (q (w 0xb241064161991e 0x45c2b7c3310593 0x105434886e70d7e 0x8946d648839b1e) (w 0x221e06684b0910b 0x36b4197823316cd 0x21fa444c4150dce 0x222e46b886b1b6e)) (q (w 0x4b41f183370f9d 0xe9c3f784b90d92 0xd241a18829023a 0xcdc09888c4866f) (w 0xda40b143379052 0x231413287290116 0x20a408e86c90262 0xcdc1d387ef0332)))))))) (q (q (q (q (q (q (w 0xd2609687ce866f 0xb2c364830d0885 0x7ac08e812d0f9e 0x4b400c87ce874f) (w 0x20a408e83a70476 0x9ec31243a7866e 0x22c293846f017e 0x7ac414811d0d92)) (q (w 0xd2441440bf874e 0x1474422879e84f7 0x7dc02e8d5f192e 0xafc4eb834f092a) (w 0x10b445084471702 0x1d401d83c9034e 0x22ec27880f500da 0x2f413c80c3016a))) (q (q (w 0x94364830d0ac6 0x4740b1827b0596 0x9605f81eb1052 0x20a401281290fdd) (w 0x16ec0f081c4804b 0x194205ac3971992 0x20205fcca5125e 0xa2a040c377077e)) (q (w 0x3d615486350c0e 0x15020f0c0a516bd 0x228441487ef0a3e 0x16bc1a183ac84f7) (w 0x166459381ff03ee 0x2c840e8821b0ad6 0x15c005800f0312 0x1d420fbc00b188e)))) (q (q (q (w 0x7fe19782cf0542 0x1f1a005c00b188d 0xb7c2b580c70536 0x194c0f981391a82) (w 0xa8459f816b0812 0x86c02881f7070e 0x85c0c4800b03a2 0x7de0d3816a8017)) (q (w 0x254214dc221197a 0x252c61f829b189e 0x14ea14dc1890016 0x233c41f81150566) (w 0x261c17388290fde 0x251c6d68c8d1b4e 0x8941ea84150dba 0xa6c05280910442))) (q (q (w 0x4560c4800b1296 0x1fbc4bf81111335 0xf5436e81290fb6 0x4446e687f48223) (w 0x6d408a83d50dba 0x29411082250446 0x624005894b0536 0x2ac12c400b8ca6)) (q (w 0x4561cd88428223 0x188c042824704d9 0x1a7434b82e50562 0x2160bb86a50cb6) (w 0x91e166802d059d 0x9b648e82850d59 0x197a142c0290a61 0x4c440a429b8cae))))) (q (q (q (q (w 0xafe09888288567 0xb3e019830b0209 0x19bc53283270599 0x93433884150cd2) (w 0xd0e278858e859b 0x163a1a4c6790105 0x2fec28e434f8a96 0xa84646439b86b2)) (q (w 0xeb63af82f0874f 0x1582221c5850c19 0x1d7a04ac2ad012a 0x93404a426f84de) (w 0x116c4c482d2812b 0x11be37b8558855b 0x1a444cc81d30a6e 0x147e27b883f119e))) (q (q (w 0x133c6d6868901dd 0x3be5a1857f0de6 0xac33a40cf819e 0xa1c43d81168a77) (w 0x1474348848d0f02 0xfac1dc86f2891b 0x150628e870b07fe 0x1a440e98a430f59)) (q (w 0x1ae417845af8a3a 0xde432b85588c47 0x74c06a84d307d2 0x28e32d80a28c4b) (w 0x1bdc29784ab0d35 0x19e628e869103a6 0x1052344c7e705e1 0x5b403847038e06)))) (q (q (q (w 0x29c00c82788e53 0x1eb630a88388ea3 0x211c385859d14e1 0xc643f248398a3a) (w 0x1eb63d688809087 0x13fe39784ff0529 0x1252422c65b0df1 0x123a047c08f155e)) (q (w 0x30f203fc26700fe 0x3fa43dc4bb014e 0x35a420a40ff8086 0x1aa446c8c310ee) (w 0xbc2035c07307a6 0x165c121488f94c6 0x992448c1430b4a 0xf3c09a8369014e))) (q (q (w 0x283a448c8910a32 0x31f4178808d029a 0x12cc036807500a2 0x4d409f81d9006a) (w 0x47444885630972 0xd413e852a9137 0x18468f87ac84fb 0x31c070800516b2)) (q (w 0x5ac11181b504fa 0xc57281f50472 0xd444d801b000e 0x12cc0ec8135027e) (w 0x158c24e84b9096e 0x12de448811d0ca6 0x16642738aa3165d 0x3401d8ba516b2)))))) (q (q (q (q (q (w 0x1afc05382f1001e 0x89402880e1082a 0x66401a807500da 0x50c00c811d0b4a) (w 0x1d438b84b712de 0x4742d28199006a 0x12dc4b781430032 0x11f442b833689cf)) (q (w 0x29c2d2821f060e 0x2ec210fc2e30286 0x1c2c1d4888d0726 0x87c057851d157a) (w 0x139c47781030112 0x14c11282f108f6 0x1b403a803b00a2 0x47425d8199006a))) (q (q (w 0x25bc00c85a51122 0x2902057c4b70286 0xcc0b1816b06d2 0xf740364033806a) (w 0x30c04580330207 0x640578751017a 0x50c2d2896f014e 0x40a057c11d096e)) (q (w 0xf8a10fc11d0032 0x87c4b785630b2e 0x74081421f823a 0x50c09f856307c6) (w 0x1dfa00ec11d043e 0x4740a185630a4e 0x3e443d4103815e 0xca07cc56307c6)))) (q (q (q (w 0x1d4406180bd0116 0x29c07c896f0032 0x7608e801d0206 0x4e40538019011d) (w 0x7608e801d026a 0x21da019cd811181 0x2bc09d40f98566 0xd408e801900da)) (q (w 0x12e44b785a50332 0x2342954103803a 0x1441788c7d029a 0xf7c259806d00ea) (w 0x740ec813f006a 0x40c09a811d0286 0xecc2f683d880db 0x5ac13e80e71296))) (q (q (w 0xc57281f50472 0x28bc036801b000e 0x12cc0ec83df006a 0x50c09a813f0ca6) (w 0x474057801d0206 0x4fc132896e8037 0xb2a00ec0050012 0x7400c81431556)) (q (w 0x1600d8009000a 0x1c2c1f481290f89 0x15ac1a88b490a3a 0x6c1fe8bcd0932) (w 0x1e0c09481ec8013 0x762b6838d07aa 0x159437881290ccd 0x2ac596801d1776))))) (q (w 0x110423181fb0012 0x194c6ca8b09085e 0x109c21283e30966 0x4fc18c84290596) (w 0x2600d811d026a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(2,14429528097),(4,123709487775777),(5,129207717257391),(8,14161666199),(13,14430109729),(15,824251651280019604),(16,8560262142083846447257),(18,9298172435226025754657),(25,126458870415393),(27,100058712506398),(28,117661637238967),(31,100617260679225),(33,113259361722383),(44,2028481148239097821210044690333727),(46,1753174),(47,111834272426527461632000030),(48,12214255649),(49,842269347316768798),(50,68009715026031669142495374),(51,123707273224246),(52,66498631664601462463430801),(53,7563957791725995540616),(55,3689560502618242146321),(56,1360113478899384334),(59,3568508561317665567574710873074544053856681994),(63,1040449725315358862),(64,247616118444906441948684050442),(65,59380809392170),(66,4649841499469529739936993154085152445725687818),(67,10183021592041931055122),(71,65289927079803383096459400),(73,130872972157180921396854798),(74,2176963516271499100185),(76,117659959230487),(81,25993897523210070901538826),(86,972895730905170071),(88,309517352276634317415189446690),(89,8389492828),(90,7342497225312352008643822783447050),(91,1013430323218956363),(95,58830852251686),(96,203424282624101),(98,747791954688919371876713881617),(100,1012721392360838498943123038222),(101,990912328102273181),(103,2028481148541439834960613202976797),(104,981886983817388059),(111,68010157995617108115374222),(117,1008854700411584542),(119,2028481148540296019733353320390682),(122,13873347707698149777430),(123,1040455223410811022),(124,123157785034785),(125,1135009372893020214),(127,569514684466248485017875775535),(133,2535588435492380498280249014108192),(135,1053956124741918895),(136,118211393020046),(138,13355924648407215857675),(139,1288047087694594062),(140,13873086573695344640056),(141,1288046537603203086),(143,14564114486),(144,767579347320991775760293568543),(146,66497856896849516015362202),(147,70730646931632084994351118),(149,1008919578443186230),(151,121510196519069),(153,6899906540717217112215),(154,10470228001),(155,170427993727014),(156,10470162465),(157,14631493775),(159,10201727009),(160,1058466873409716429),(161,15033630753),(168,111834936455230237717184528),(172,1612415116274950179),(173,127007553347729),(174,14905419600110310195234),(175,3758350353),(176,8597124092937635152022),(177,14228750536),(178,1058448728984494237),(179,8671010162719537586375),(180,119311240405195),(181,12081004712),(185,1612345298024587305),(187,1324087980348211239),(188,1324114368627277863),(189,1324114369164148775),(191,113811266068649),(192,1040432130981044275),(194,1040455771018895529),(195,127008761233577),(202,9298167921727169224736),(204,119311441690777),(206,13651725641504510369842),(207,139103053766856),(208,127006882013353),(210,127008761372879),(212,7505377983709173423876106913333298),(213,8670983143871089336518),(214,123709286916303),(216,8597155625830064529556),(217,67707889642654075285930006),(220,1058466322915647503),(221,145657469609199642671983077534381105168402),(224,119856431841313),(226,2140029502325308669962),(227,10994736874783114616842),(228,10994736881380184383498),(230,118211191816345),(233,10551947481160811274251),(234,37782289436121743336136726),(240,127006076756121),(242,127008761249990),(245,123709622419609),(246,1693492013791903774),(247,1035951064966619169),(248,14832836817),(251,101716906614956),(252,123159195344929),(254,4026990640),(255,6491148554827686996450446789574682),(257,94912114086816708009779233),(261,411078048925822023393198867443441444667426),(262,1360113478899417102),(263,175925618933792),(264,53199193202680189032800401),(267,12349530255),(270,792729752825872427),(275,202317387653161),(276,55315034689386229911437448),(278,8302025743848468324497),(285,7859263322892843270280),(286,8265118743802991468743),(289,121510733349021),(291,1414163272303001611),(293,16616546745664767841152858179516882954),(297,130872971697813208642543630),(300,118211392749710),(304,139103053611165),(306,1013428126947156118),(307,1040449725315334286),(308,1441184320109928477),(310,18136064266755552825303066),(311,1040432131384664214),(312,851282596503937190),(314,16443162803),(316,7969808679346279465096),(317,9298086838244058259503),(319,11806970149549589790752),(322,262473513392659557448776220687),(324,1396146674501828646),(325,1396146674501828630),(326,1396146674501730326),(327,1396146124410372118),(328,120410617364555),(329,2066251526631850197006),(330,1277980),(332,1013423726350508177),(333,30225064149929771279728650),(339,70730425516595134570651674),(342,270248416926498842),(343,986403230916870298),(348,986402131404865678),(349,85767141728284),(351,138546787393569),(352,977399330801049742),(356,91276150149420264703877134),(357,123709286916241),(358,265742617403465750),(359,76472675437228434505498769),(360,15052993577442018517068),(361,175925887426592),(364,6936818044912748806298),(374,113811735838895),(375,14020088509751536082989),(376,1425454),(382,2515266397298923014271456770277404),(386,563003285909757984),(388,76472675473257231524511897),(390,8302021240248908120221),(392,1135036313882026191),(393,12986944727638216384544),(394,53331683041312),(395,4612122918172804513823),(396,123709487775768),(397,2069053386018623131411166896906274),(398,409860003831472142),(399,8670811988941159620775),(400,12618554831197564493894),(401,355810211233259542),(404,247617327702780955207162798114),(406,175925887434800),(407,175925887434784),(408,175925887369248),(409,1855536378159693856),(410,968374535332282392),(411,1135025313664696353),(412,1414162721943052317),(413,990912328102264988),(414,69520835506110756309753871),(416,1805998431794724936),(417,121502142488602),(419,1013431426891784399),(420,481941788131934246),(421,118209983733935),(422,842273747646120104),(423,3579078226799849906202),(425,4612167953621134729247),(427,47834259308566),(429,1468220762757857351),(430,1468229558850879559),(431,1468229559387750471),(434,3758481440),(437,118761684885527),(445,20605062415814434980139166153430147106),(447,68726658228266),(448,465522895184273126349768142905644115214346),(449,436899745148305425),(450,4026990624),(451,12148154512),(453,14093656153),(455,7707625164624143776766712655347740),(456,15503999151),(460,12765556771658379026443),(461,463918595677175822),(462,12765628834200420605963),(463,127008761110678),(464,12175328513094859710474),(465,2535588434585428005269529453412370),(467,12415533088),(470,1040432681274490926),(471,76472638732920062094139546),(472,127008761127078),(474,50033685356566),(475,1630361895557537869),(478,15975272211790069760031),(481,32438814507037),(484,1013423727491358865),(485,129207784546474),(486,53332152868896),(487,123709890977992),(490,413),(491,1819518574713471015),(494,14497276047),(497,123709890822301),(501,1504246261309063182),(502,1504246261309030414),(503,927841584031326240),(504,309517654508165782815635734562),(506,119861197529271),(516,8080516178031825715357),(519,416),(520,411078048925814595148352666896638757109794),(522,432),(523,1053962173465280654),(526,1058472918575866001),(527,103916399558813),(533,1013430326775996573),(534,98967926169768),(536,1751932692922097691),(540,856757880895007686586643243027),(541,116562259992721),(543,14942268070955837972498),(545,13651113089833116254247),(548,8523382166934332252302),(552,1053968764426928158),(555,468418345470132256),(557,1414163272303042586),(559,1058466322848104590),(560,16443400371),(562,114859759342610677852766264),(563,63145794036037720137510422215704125474),(564,767590530917881425898192125983),(565,1134986279256711183),(566,1396163716932059167),(567,16617317571327355649384538369299767306),(569,557129238669591904271804588063),(570,4612136428972492152866),(572,102266863739033),(573,123159127375905),(574,128657893703713),(575,1135036313881780394),(576,55497297290311987246705503494408912910),(577,1540279456911474758),(578,1540279456911474710),(579,1540279456911376406),(580,1540278906820018198),(582,56523849355593576647745559),(583,127008090284239),(584,113261911859232),(593,2069045967446364228017054028128278),(596,12618554814704822829078),(599,837753100084912186),(600,32989308600346),(606,1441220604195176480),(607,12765556774403601195019),(608,20771256487534396929599369425507860498),(609,14351922699557398528015),(610,11437819043063127269414),(611,1040449725315268631),(613,37480722275694266527842348),(614,139102851383329),(615,53330340937759),(616,119857237147681),(618,8670956117324985655441),(619,96722330548284952574427168),(620,1558296054712647754),(621,1558296054712688666),(622,1558296054712582170),(623,1558295504352788506),(624,13873563895874768879689),(625,1135020366264647741),(631,1040432681274720431),(636,57495885390120745364395843255892459538),(639,85770296320060),(641,53882311598165),(643,15052993577442286829597),(646,247617025508246573941046968348),(647,307039356319764441765379637276),(649,1630431714076123171),(650,123159932780577),(653,53332153073696),(654,428),(655,71284962681374712409746537798017736727),(656,53332220182560),(658,1040455770481934478),(660,522474735406604320),(662,927827290380279867),(663,16617317566374689056132723329823137815),(664,262473513392659557448776220682),(665,563003285842886688),(666,960673812940915499691307376719),(667,1585320400450560032),(668,10551974491763392094230),(669,23576820701280601104318479),(670,2176927492972508094490),(671,981897974974726225),(672,436892599731879950),(673,13356005718149921726543),(674,708169410360348741612343779360),(678,123709756661965),(679,53332488675408),(680,1585320401323098144),(681,1585320401323032608),(682,2028456387322359838346022978994186),(683,675618018558533671),(684,14315123814493904920648),(686,767611684168065468537604784168),(687,1040432681274695731),(688,16926990841650492131721238),(692,194620672491619),(693,1884387),(694,1917155),(695,792372901218956279758641651726),(700,29319698144468330805903375),(701,8670992143371145175206),(702,2028466291749552971558727704526862),(703,53332488683552),(705,8043618185727237685262),(709,481935193277063238),(710,113259361976353),(711,50583642497050),(712,17594266599438),(715,14430052505),(717,68722698223645),(721,8389328952),(722,15033663521),(725,1139531115805499549),(726,56631359103032),(727,15121570896125348696441392511888572434),(729,409868250168680467),(730,113256207884318),(732,12766061198457352970266),(734,8486484118005969707050),(737,2515288693821595278891962281033762),(738,130305953980587),(743,2176963524517836308502),(744,175925887434799),(750,896373164474025087224644976666),(753,30790016974870),(754,129205167054999),(755,30226724537062931430776866),(756,1058458625931321514),(757,1067481768238997686),(759,30226355597675110175358986),(760,1139531116342100001),(761,792729752825061391),(770,563003285037121565),(781,1058466323385409711),(783,63777782030386),(785,1040432681274703918),(786,30512035821975053840924863109280808301809214152731),(787,9335115471769600229556),(798,69823841746828046554751146),(799,7785349176),(800,2176968032515577339926),(803,68727262249064),(805,1139532214310420634),(807,13208332681419567013961),(808,424),(811,213857293451274),(812,10884029392041627942946),(813,216056316706826),(814,13208904697946609213470),(815,14315123789751604543522),(816,222653386473482),(817,224852409729034),(818,15089887040847405711394),(819,16912392222),(820,3449143),(821,61484137663792735386492117807066996763),(822,37782953631507184999530530),(823,3547451),(824,420),(826,23575750736072334194630666),(827,3318031),(828,136129065503719168921065051837188958052375),(830,3691372576),(831,3514649),(832,1135036313881682090),(833,113811266068646),(836,783669768019501082),(837,1824012830639841356),(839,7464233775313892189798716418949192),(840,3514655),(841,1824012830304206920),(842,10662668463157113323554),(843,14499591230488700059682),(844,2211005499581924213504224828604426),(845,1747451636638908488),(846,1769969634775760968),(847,1837523629186318408),(848,7785300018),(849,3186983),(852,224307486441571),(853,11031603344631304355874),(854,17594266632214),(855,1666395639304904723),(857,10551893412126692425745),(858,32989308706842),(859,8117553744526231134250),(860,1040432681274704047),(861,463901001410535438),(862,463920795304517711),(863,3547439),(864,68723436544032),(865,4612176968516769316898),(866,175930249486368),(867,3187043),(868,1134992876326101023),(870,3121473),(872,3547447),(873,571983612963129055019895357466),(874,3416379),(875,4612212999512006131746),(876,2515266397298923009767857142906908),(877,10551929453568162258970),(879,1396146124410445865),(881,7785472088),(882,1842004685469507611),(883,3547457),(884,3187015),(885,255045873156951779398740230154),(886,3219787),(887,58830784872486),(888,7785431122),(889,53332488618016),(890,747805852612901954708832616486),(891,14351814606019314769930),(893,481918149437308975),(895,3187019),(896,3318099),(897,30224916589484681816432654),(899,13873608931871109546017),(900,3481935),(901,3514703),(902,7626495531045719975364556572917794),(903,14942425704640249831496),(905,522474187530043440),(906,9335115471769600229555),(909,175930249535529),(910,4219253764885110406635521900691482),(911,32039412254177977467813898),(912,3514711),(914,8195009587544643838644278230581282),(915,50180385232885341968731617219062284306),(916,1360178899908419598),(917,12802450262553235218463),(918,3514715),(919,8389361724),(921,208915598762076),(923,111838108835818465202454612),(924,1040451375187288265),(926,175925887361056),(927,14832083004),(928,53332219985952),(929,15053106169082507141192),(930,1540281106246066198),(931,10551893420373029634070),(932,68726658039856),(935,1008926169338945623),(936,7969961813278951940241),(937,3449191),(938,1540281106246066246),(939,247604330274309425914276274210),(940,14942074387581001416719),(941,58830784905258),(942,3481963),(943,1040432681274695830),(945,8633859946850014077069),(947,58830449360938),(949,111834936401166702297595954),(950,109417084888092659004588074),(951,1396148323836420134),(952,16979329054),(953,13872987494501395103840),(954,13651072556336153288754),(955,127008761372847),(956,828762946816860199),(957,3449203),(958,26391433527334),(960,3288653839),(962,436899196801646618),(963,1825612476385536330874805383479311),(964,2515288693821595256376713460154402),(965,1441248099434954784),(966,118209849516198),(967,138553900859448),(968,1013393482733314071),(969,9297978754050212732982),(971,57128644878783260614418486),(972,6912933944),(973,68727262240860),(974,111225787468910664115159074),(975,50583642456090),(976,11812593815),(977,6980042808),(978,563003285641101341),(979,53332220174368),(980,6912868400),(981,1441278886632980512),(983,8782530964222715566986650928168974),(984,48933636538400),(986,4612167957469693886543),(987,463919145969901590),(990,2170460491344405912926766057537546),(995,79168595558430),(996,247611886318976968973818789919),(1000,100065222066206),(1003,48383813820449),(1004,247617025176164644919093821456),(1006,7708226869975226434512997753159714),(1008,517290348698313158999083744836176467886114),(1011,355810211233259546),(1012,792375319070627035314632597536),(1017,1035907085977788447),(1018,11807051216538550272030),(1021,57494912166266088324436131545224568858),(1023,68727262240828),(1027,1837523629186359375),(1028,68726054150231),(1030,11585118278274758623263),(1032,127008761307319),(1035,11806974655902626807840),(1041,48384350666774),(1045,4026794001),(1049,828762948696719399),(1052,8523143403577723453454),(1056,8043744299715104718898),(1057,118207701319704),(1058,179772432990218),(1059,6979977264),(1060,936862535235256395),(1061,4612167936026800947247),(1062,11141234737),(1063,68727262109773),(1064,309515236545922659105659748386),(1065,13208904686951492796474),(1066,166029410254886),(1067,8389484604),(1069,100065759068192),(1071,32439351566358),(1075,8265069188805604884512),(1079,563003285842821152),(1081,68726658138172),(1089,2176931999320511864846),(1090,11878760480),(1091,270248416054075421),(1092,100065222295584),(1093,96723363782128063191269408),(1094,70730425426523139070091278),(1095,1053944578527313966),(1105,108207494967683582631034959),(1109,6368939089060312379136007819632686),(1133,13429788191944845393964),(1134,11678122033),(1135,1504255607157899334),(1136,196819561537571),(1138,113813010628689),(1144,126458870440032),(1145,1035951069798907993),(1147,10551947470165694996502),(1148,1058459725644046478),(1152,3449209),(1154,10551803340134145040406),(1155,14631493799),(1157,8264979067335235330075),(1162,206715971493976),(1163,8486484160886587252763),(1166,32989308665882),(1168,827042477460455760500823244872),(1171,32438948806682),(1173,79171347423262),(1174,102816485294234),(1175,3481959),(1178,3383355),(1179,1058466873409683663),(1187,3547423),(1188,129758144512043),(1189,1058448728514674830),(1190,1135030261601239129),(1191,11142297321521979711530),(1192,101167352111254),(1195,175925618925600),(1196,1504253408134668358),(1197,103370795438902506085302294),(1198,8634112167667311427626),(1199,11806898094157930905656),(1200,1612347497383649359),(1201,100066027577372),(1202,196819762864166),(1204,128658364293303),(1205,11142315338119512449038),(1206,91282533294896190184472590),(1207,15033565217),(1212,15503843503),(1213,1013423728900579470),(1214,170427993702438),(1216,114861530230037352903286832),(1217,8670956116773820547214),(1218,8634004010904221769771),(1219,68723436552224),(1225,127558851551271),(1226,12987070831177367224352),(1227,1139531114798727325),(1228,3514721),(1229,68723436568618),(1230,481917599413035034),(1232,539769061058762446553242501160),(1235,15100510238),(1237,1139531116141191322),(1238,3481903),(1241,10551785325185745502233),(1242,3383607),(1244,4611951761595419590678),(1246,3449175),(1247,12214280222),(1249,3691380768),(1250,1040432131183337622),(1251,3473467),(1252,1008923976489705526),(1254,3416445),(1255,123157516910649),(1259,1135006073687965820),(1261,119861197455510),(1264,100059584921630),(1267,8375664084311025746090),(1271,12987435652984156684320),(1273,1040432130981970062),(1274,1035947767908458579),(1275,138550948626493),(1276,53330273763357),(1277,1058449279075868826),(1279,196819494158374),(1280,4612095878432226017311),(1282,128649773473822),(1283,1053968771675086944),(1285,4026916896),(1289,3481969),(1291,32039412254177977467813903),(1294,103371644061157803948630038),(1299,30226318708691662164000839),(1300,12765709898994048819229),(1301,3383667),(1302,708163969013839053447290413078),(1305,1053962723422486682),(1307,7933032288087505485960),(1309,8486484158686758821927),(1311,3039543),(1313,409860003831472150),(1316,1040445325658235025),(1317,13356171447),(1318,14564376787),(1320,247615514018881117783834509330),(1321,206714092298296),(1323,3416435),(1325,102816753819818),(1328,203418040418354),(1329,1053944579131490446),(1330,1396148323836420118),(1333,8670951602728899829916),(1341,3652689537967054798858),(1343,127005338476689),(1344,1855536377958367264),(1345,481917599077490714),(1346,3416427),(1348,123159127916625),(1349,1058442131310518414),(1350,138552290484302),(1353,972895730905194646),(1355,1657393389530382383),(1356,15503999119),(1362,12986944727088460570656),(1368,206716575481912),(1369,7383589410300383433029353218596896),(1370,1693417237404647449),(1371,1693422185206972441),(1373,102266863534119),(1377,6715263390866586460175),(1379,1657384043480358991),(1381,10551803340134145040398),(1384,120410483581133),(1389,13872933445806295253082),(1391,7018293135022669957784852675117087),(1395,127005942538393),(1400,1842027226665984034),(1402,12282306713),(1403,127558852665527),(1404,1139531116678127770),(1405,247715023680618510),(1408,842269349196734606),(1409,981863889644036127),(1410,1441220603389673501),(1412,14497276114),(1413,13960339658),(1415,203421664649298),(1416,927841582420713487),(1420,1657384043010449455),(1422,7969745628951496261777),(1423,1657393389329047629),(1424,8670987648019868377263),(1425,196819494387782),(1426,1053962723690922138),(1428,1139531114798792861),(1430,12215058489),(1432,824254950418817166),(1433,8043618185727237677083),(1436,12765561280205473407007),(1438,1585320401323024416),(1441,28723388447),(1442,11437373169657520209951),(1447,1040455772025577647),(1450,32039965665507388009103370),(1452,102266863665302),(1454,15089999657227509891106),(1456,2028466291749552967052931537059858),(1458,123616354679158742280585245),(1459,100065222270992),(1461,1932094273827299398),(1462,1135030266030170142),(1464,127000640020519),(1468,1666395640378646583),(1470,1558295504688332826),(1471,120410886193306),(1473,1540278906014392339),(1476,1135036313881903306),(1477,8670987648019868516461),(1478,1558357077608030234),(1479,12618036867212570648598),(1480,129207783759947),(1482,1414162722278686746),(1483,837770698043064486),(1490,14430126223),(1495,102816552403098),(1496,1504255607157899278),(1499,203424886317172),(1502,127008090284185),(1503,972895730301067417),(1506,25233760344),(1507,990912328907784394),(1508,7564079388915934544008),(1509,1630361895557636173),(1510,127008090284182),(1511,1058469622188785869),(1513,1441220604195110944),(1515,846779546498138282),(1518,100953423491586954449510414),(1519,111229698818180833809653831),(1522,129758144544970),(1527,114363101438023),(1528,9298217483321558614223),(1534,846849518089044367295929499720),(1537,262473514573395310948597170186),(1538,851283145722814619),(1540,127007486197935),(1541,972886933268275348),(1546,1040445877025063113),(1547,9335115471769533120691),(1548,12322888959833724805134),(1550,129207314809039),(1554,103371644007166285533864018),(1555,86441553801713007995387935),(1559,927843788289327131),(1560,127558852329623),(1562,8043744286519219970071),(1563,11812593834),(1565,1139513522277163178),(1569,1139539913509036205),(1573,981868288160776281),(1574,1053941280395296874),(1577,118209782366383),(1579,138548129734672),(1581,1053968768856514614),(1583,1058470170803527855),(1588,96768768680081),(1590,96218677321873),(1592,927840490828922958),(1594,202317388111920),(1595,202317388111919),(1596,12064621012759039246370),(1597,76472675437228434505547921),(1599,12765628834750780792858),(1601,15638143161),(1602,13355929156955920621615),(1605,1013423729169260689),(1606,3758489632),(1609,123159664853081),(1610,83569393999902),(1611,9298212975317508284491),(1612,59485062437019639940397353020015870024),(1613,1053962173465305230),(1615,1585320401054588960),(1620,96768767614991),(1621,9298194954321929101383),(1622,127008760987814),(1623,1135035757280157795),(1624,138553901154409),(1625,936862535235526801),(1626,1040455771220271273),(1628,8486430115490425069607),(1629,1062978719843836079),(1633,128658296356969),(1635,1693410641006223415),(1637,129205167063215),(1638,968375087236792473),(1643,124806650757288),(1645,11437373169657520111647),(1647,206715971493944),(1648,127007485976746),(1653,1053955570891857998),(1654,113261912113209),(1658,113811198918822),(1661,8265123242997524987979),(1663,8633913996085943459883),(1664,104576031409769848825667615),(1665,104580717454789893985386522),(1666,1008905284121591904),(1667,1035926881885814886),(1670,100949106358957323512569887),(1677,1008919572671488015),(1679,32439284351002),(1680,1040455771018879144),(1681,1008923976758140986),(1682,96723363782084074471358512),(1683,101716705263788),(1685,126454038577185),(1689,9298212975316300472413),(1692,13208350699117684908079),(1693,13872987473606244515896),(1695,86447494243346117275418638),(1696,1135036313881764015),(1697,927843781712404495),(1698,1135030265761988697),(1699,927825092632322126),(1703,981883686357368922),(1707,8043613682685285965914),(1708,1135035762783133774),(1711,9298140900131283918875),(1717,202317388120111),(1720,8670987648569691291822),(1721,916146359718113035518801985586),(1722,1711436585058967581),(1724,13577938674006167519262),(1725,13577839586018541125680),(1727,1139531116342124698),(1730,24830951459),(1732,13355924651156800397354),(1733,109416420733248411758051358),(1735,3506223),(1737,14363025557),(1738,113259898847265),(1741,986406529787338927),(1742,1585320401323089952),(1747,102264782405689),(1749,981897980947316763),(1750,4026925088),(1752,102266795671609),(1753,1693479911513587742),(1755,1441220604195168288),(1756,9664077854),(1758,69520835371000020790009888),(1759,66498963705999737239085204),(1760,12618036865563303231567),(1761,4787230566592869173743951543910560),(1762,13651613032277540520018),(1763,1035927976699158551),(1765,52174349017582079009859655311515041832),(1766,10201014302),(1767,810745251450986526),(1768,1053968769124950074),(1769,16979820577),(1774,1053962173465026702),(1775,1612347497383387183),(1777,12765556774406822780959),(1782,1135033557250302054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501412 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6417888dd01fd 0x15ac06585c914c6 0x69c216401d888e 0x7201ac2210446) (w 0x540b183c707a2 0x165c58483dd06a2 0x6b41fe855b04ca 0x2f404582cb179a)) (q (w 0x1408e84b9014e 0x12e404780090036 0x1408e8009014e 0x189c3a483368013) (w 0x10b40f985e908fa 0xd411281a71a4e 0x2f2400a83d100d6 0xf7424c8163025e))) (q (q (w 0x2f404585971612 0xff408e87510186 0x25bc2d280050036 0x760048143014e) (w 0x1664036c1ef05e1 0x5ac0d381a318d2 0x320c167810504ee 0x16941fe811d0172)) (q (w 0x19540cc83d303e2 0x50c00e801b12de 0xabc22340758012 0x169408e80bb01e6) (w 0x2ec04486270286 0x1408e848b00ea 0xe240f880a70b4a 0x19540cc83d102d2)))) (q (q (q (w 0x50c00e801b096a 0x184c38940758012 0xf4424e83fd0c9a 0x1ac11281f10caa) (w 0x4740cc8005174a 0x1d424d83730066 0x25bc0a1801d014e 0x1b2046c01b0012)) (q (w 0x2ec044816b046e 0x25bc2d28143023a 0x1b413b81f680db 0x1ac1b9808d0616) (w 0x195403a8ba50936 0x169400283fd023a 0x740cc896f014e 0x1600d80090286))) (q (q (w 0xfda004c2bf1189 0x1274247401b8876 0x1ae175872e803b 0x217a036c6c91051) (w 0xbc203ac6b5064e 0x48c14a408d8432 0x2be02a82f0814f 0x3f205cc6650d3d)) (q (w 0x18ca073c08905fe 0x4b44df40fd88ca 0x8ac38140ff96ce 0x1264160849a8207) (w 0x4be2a3847c820b 0x19e20a6c0a114c9 0xf5439d8a43154a 0x68e20386f282d3))))) (q (q (q (q (w 0x69e34d86e906b9 0x132a0d6c0d91805 0x132c2fd41b7836e 0xf543b486290c2a) (w 0x7662a484ab095a 0x1cdc3b785850ad1 0x1d3428384f505fa 0x57433287010d26)) (q (w 0xa2c1b5860e83e3 0x66c42881f1048a 0x232c41e81d90c66 0x103c52b83d50f06) (w 0x12b424e84150da2 0x78c25288ad0956 0x7662fc86328337 0x1bcc0ec86190651))) (q (q (w 0x12ac13f83850336 0x1b7414088cb107a 0x1d9a0cdc3d50f06 0xbc2016c02d005e) (w 0xa841c241cb8396 0x78e2bc859083b3 0xbc20fac2e70415 0x148c40141f78722)) (q (w 0x8663c582f083f7 0x19a44de80f50909 0x1645b540f59202 0xefc1c040599686) (w 0x15fc3908377004e 0x147441186ad0b22 0x20d445981b31162 0x20c404041b3876a)))) (q (q (q (w 0x78c2bf85211132 0x12143568591004e 0x225c243851d0e42 0x20628e87b70e42) (w 0x15620f1c81705e1 0x1d541bb8bfd0dd2 0x14742bf85210e42 0x45c017839a843f)) (q (w 0x100c6e085ef008e 0x251c4de870912b2 0x19c4328857f0a42 0xbc211cc359082a) (w 0x242c458427798be 0x2df450b811684fb 0x147439686910f0a 0xabe19288aa84ff))) (q (q (w 0x196c02380d715f5 0xa3c15581790d4a 0x1054368824d14ca 0xace65a8d208557) (w 0x16215fc4a50f4d 0xb062528995107e 0x8e2167c9bf0e81 0x21c443c882f1a46)) (q (w 0x198a11cc05d102a 0x128c3c282d1013a 0x1cb41ce42d1843e 0x2272185c51d05a2) (w 0x36c18543378f4e 0x22dc4fa88d310fa 0x172185c8251076 0x20f402c435d894a)))))) (q (q (q (q (q (w 0xf5c4b243699172 0x193c34985ad0dc6 0x1d4c1b485670a06 0x15fc29083bf0ce2) (w 0x87e10f88b686d7 0x1ed21c0c4130a41 0x20744148827086e 0x12f21c4c81b140a)) (q (w 0xf5436e8987055e 0x1fda157c40f0daa 0xe3603388611452 0x158a1c8c6c1055d) (w 0xd5c24e81070686 0x1474390811d0eaa 0xf8c2b14343886e 0xea603387f6873b))) (q (q (w 0x2ccc16884bf0639 0x1474396886310b2 0x10dc2078a571b0a 0x1b6c251827c8767) (w 0x3046c283b30142 0x1474207869114ae 0x4aa1d9c05d086e 0xd43af43c79392)) (q (w 0x2db4175887287a3 0x2db418243d38012 0x19642ae43059052 0xf66115807087af) (w 0x9be0c5826f07a1 0xf4637983e109b9 0x45c048803b04dd 0xf7e28e86910d5a)))) (q (q (q (w 0x19e21f0c0a916b1 0x2a9443c88590a6e 0x21b21f1c51d1332 0x1ab41e884f70a3e) (w 0xf4628e8691022e 0x1b4a1f1c3e310ed 0x60440643e98122 0x23dc34686d503aa)) (q (w 0x75617582ac8303 0x36c17583e90301 0xfa601d84c68303 0x2745be8d8516a9) (w 0x99c02e84370b1e 0x295c048803b008a 0x103c521831d0e5a 0x162201c0db0a3a))) (q (q (w 0x92a213c05d1a46 0x1dbc17381930386 0xc7415689c31a3e 0x36ac44f885d19da) (w 0x1b4444c883110e2 0x7402e442d882a 0x21746db88a0803b 0x168c440444190e2)) (q (w 0xfa418e44659b62 0xf846a343e99486 0x121e38e83f887c3 0x606500818105e1) (w 0x1c2c178862507bd 0x147418a86f30d22 0x21c443b84070f4e 0x122e43a8879105e))))) (q (q (q (q (w 0x1a2424dc0db07bd 0xf7c17844b381b6 0x12de055826e896b 0x12fe0c580ab16b1) (w 0x6fc263c3a10b65 0x197c10580a30dfe 0xad417386bf05a2 0x1e1402282b70562)) (q (w 0xd945058a43082a 0x126c178822b0206 0x160425988991062 0x12d2051c0db0502) (w 0x28c44b849b8fce 0x62c5ac40a381b6 0xbc402e80a9096b 0x1e9c18a851b1896))) (q (q (w 0x28c44a88b1080e 0x9141bd40a38916 0xf8c1c285e310de 0x21dc25584071386) (w 0x219c43888591b62 0x197a245c879105e 0xa411884e78dee 0xc7452182e705ca)) (q (w 0x93448e89270f92 0x5a4256852e89eb 0x111c2318dbe82d3 0x2942223c149092a) (w 0x2b1c2b986290d5e 0x162c46f8d850996 0x126424a8351085e 0x295c048805d045e)))) (q (q (q (w 0x12ac3d8870b0ed2 0x1bcc28d849d095a 0x14741ea840f1486 0x147e31c84070f4e) (w 0x147c28e872d07a1 0xf423743d181b6 0x1efc11982930706 0x24439c8261088e)) (q (w 0x174450849d095a 0x15843ef82e30a5a 0xab41e681d50e82 0x2174676824d012a) (w 0x36c1e888991062 0x92a01ec0a30916 0x22f427a40958462 0xf444b8863106e))) (q (q (w 0xf6051848b01b6 0x13c404882e3088d 0xe144af805d0f86 0x1bcc24e8c4b0bc6) (w 0xaa41e686e70466 0x270c20387a7049a 0x21d44588861082a 0xf6051803d112a)) (q (w 0xbc430685650565 0x35414083230b5e 0x2edc4e240a38936 0x44c08182f10566) (w 0x185436280a30122 0x295c24d86531102 0x21c420a840f0dce 0x28e01e8879105e))))))) (q (q (q (q (q (q (w 0x60406ac6531141 0x28e01e80a30966 0x248405984d30d59 0x17e42fa868b0dee) (w 0x57432f86fd0b4e 0xbd45ae884f0c66 0x194c44084650c2a 0x8bc118878303a6)) (q (w 0xf541c286910e16 0x21646d8851d1386 0x60643c882f10e2 0x20fc46780951385) (w 0x25617382eb10da 0x1ad403384ff10d9 0xc740238653012a 0xf4051818101b6))) (q (q (w 0x75406a40958b02 0x60406d809510ba 0x25601e85810146 0xbac051c6531175) (w 0x1b9c43a81818f56 0x36dc05141d5882a 0x105437381d510c2 0xf601e809510ea)) (q (w 0x25611984190665 0x1f6c6d384af00ed 0x128c01d805d00fe 0x21e41ed85810b22) (w 0x1474348867f105e 0x9ba03bc4150dce 0x44c08182f100aa 0x21e406c80770122)))) (q (q (q (w 0xf5404a87bb105e 0x99c168805c80ef 0xbc4048803b008a 0x1dc1ef86ad022e) (w 0xf6c2c0851d0d22 0x348a03bc82f10f2 0x21da03fc49d091e 0xe1c5cb407780ee)) (q (w 0xbc4150818b0d72 0x21e43dd806f02be 0x171c4f9406f905e 0xacc02a856d01b3) (w 0x1944fb41d59916 0xec6d38653029e 0x754178810306ca 0x105437387ab00de))) (q (q (w 0x21d403b882f10f2 0x55c105406f807a 0xb9c0608a83037e 0x99c11584030562) (w 0x24417889570e7a 0x1b9c35f8a570076 0x103c18e8a4307be 0xa041ed8581082a)) (q (w 0x123c02e407781b6 0x7563a0849d094a 0x1de03780770079 0x174646862d0365) (w 0x12dc426860d0122 0x1542b282c704de 0x6ce0c582b307be 0x268445c844b02cd))))) (q (q (q (q (w 0x104c0df83f907ee 0xad41058a8107fa 0xd9411583150076 0xb940d982f10206) (w 0x295c3d587c305ce 0x103c37386bf012a 0xf42c0841507aa 0x22cc41a806f0502)) (q (w 0x6020b3c0771162 0x59c03b84150dce 0x1d0443b406f80de 0x12741f480779b62) (w 0xf6c2c083b3091e 0x1da0b3c06f007a 0x743a0407f80fe 0x22c443083cd0552))) (q (q (w 0x76037803d02ce 0x59e247836d0355 0x28424483bd0e45 0x3dc1a8805d086e) (w 0x1eec212805507f2 0x36c433e82f102be 0xf4037801d10b2 0x17461383a88303)) (q (w 0x251c01d82e901ee 0x6ae20a831d1112 0x3dc1fb8b8d00b9 0x147418e872d0076) (w 0x6040d5842501b6 0x60600e806f007a 0x3dc61a89b90145 0xbc40af87c300aa)))) (q (q (q (w 0x21d443082a90cfa 0xf4037801d0302 0x190c1e58b8a803b 0x12c43ca8565036a) (w 0x20ca01ec3d51012 0x346c3a380710122 0x247412084ef05e2 0x4c415083270656)) (q (w 0x1be20a89470d7e 0x140c048855506ad 0x17415985651b8a 0x1aa430840a3800a) (w 0x174410682c50cc6 0x28c1788d1b0456 0x22f441b858100de 0x105435f86e70262))) (q (q (w 0x18405080748147 0x34041cc83950146 0x1cb452b843909be 0x103c2c789470e42) (w 0x9f421b84150a3a 0x17423d80f90a2a 0x28e00e80050262 0xe642b486610e95)) (q (w 0x1cb41a988090872 0x147444089470e42 0x20bc4388653082a 0x140c28840f7886e) (w 0x1cc43a685691012 0x195a0c0c6570cc6 0x94408d87310056 0x140c30880910a22)))))) (q (q (q (q (q (w 0xacc2b28dc51012 0xee46c28415128e 0x10dc28e872d09be 0x69a0d5c0db0b1e) (w 0xd5c1da83790942 0xee420a89470e8e 0x10dc28e872d09be 0xc40c041a78b1e)) (q (w 0x43404e820d12d6 0x6ac178822b034e 0x137c0608d850772 0x163c35f872d14ae) (w 0x4c420a851d081e 0x3dc06d84370246 0x74002805d0146 0x157c30641818b02))) (q (q (w 0xacc53f85651aae 0x9c41398dbe8367 0x1ca2125c297172e 0x1744150824b0096) (w 0x13c40d982f10456 0x22ec17586150e5e 0x194c37386bf14ae 0x7043f18415081e)) (q (w 0x60444a887509a2 0x28c00e8129023a 0x3dc06d80748303 0x1d6002805d0142) (w 0x21d407bc2a910bd 0x60403080a100ea 0x1402e85810146 0xc438f4075803a)))) (q (q (q (w 0x43404e896b041a 0xee4178822b034e 0x1cb452b84df0356 0x1474207858f0d7e) (w 0x48c0988581082a 0xc6002805d086e 0x22f441b80f907b6 0x1544ad40a38262)) (q (w 0x1b3c17883930e42 0x1cac53285cf09be 0x28c03089cf0142 0x14544b7827d086e) (w 0x14098805d01f2 0x1f6a051c075003a 0xc20c0c7bb1492 0x103c52b80c11b0a))) (q (q (w 0x1402e843707b6 0x4a403a818101b6 0x1f6a018c01d025a 0x5420c0c7bb0532) (w 0x3fc3298a65147e 0x184126800500ba 0x12741b1839c8357 0x109402a848707f2)) (q (w 0x36c2e782f10356 0x18405082bb0302 0x17408e84370062 0x140948123025a) (w 0x28c03a83db003a 0x70414c87e28063 0x4a403a80a30062 0x290a00ec01d023a))))) (q (q (q (q (w 0x15d42fe403182d2 0x6fc10540758ae6 0x218c4e487408147 0x129c25087d882d3) (w 0x1f6c02a80648303 0x14142a940658f76 0x142439741ab87fe 0x6ce44087f913ee)) (q (w 0x7064c389c310d9 0x71c105c6610d61 0x1c9451f855c838f 0x12fc178424b8d4e) (w 0x101c3d383151a46 0x10fa133c87110ee 0x183c145824b00fa 0x2b1c31481f104be))) (q (q (w 0x295c11782310996 0x12b425587690da2 0x1bcc28d89c3070a 0x1dc1ea8415081e) (w 0x101c41788790cfa 0x99c6d8885910ee 0x7426485810c72 0x2bc20f8c8710b62)) (q (w 0x1ec436e87430d8a 0x1e9c1ea86f3095a 0x21dc20381f11102 0x7c643c882f10e2) (w 0x12c17880d90565 0x15ec27640d98076 0x31c11282b30316 0x126c3d882f109e2)))) (q (q (q (w 0x101c3d383150de6 0x20b434b424b803a 0xd7c29886f90d6e 0x143c2a08959008e) (w 0x18a41c2826905ca 0x132c56385730c5e 0x1da4385822f0462 0x12ac3d884f10dba)) (q (w 0x24d428e851b095a 0x101c3d383150de6 0x16c426485810496 0x92e31c81f1003a) (w 0xadc133c4790fbd 0x12941f0805c84df 0x9c4137874084e3 0x185c357426f8316))) (q (q (w 0x195c34f86ad00fa 0x295c32f86650862 0x1034209804505ce 0x282c20782b1056a) (w 0x9c61b283150206 0x26d453280911799 0x1844217838a8533 0x15a42ae86cb14ae)) (q (w 0xb9432f86c70d46 0x83c169822f0462 0x17424e82990dba 0x33b412683cd0e82) (w 0x9c4178826f10ba 0x160412588991062 0xc52125c1f10b62 0x119c436426f880e)))))))) (q (q (q (q (q (q (q (w 0xaa43168865105a 0x92e12586548533 0x40c15dc2b305e1 0x13b430880d90aca) (w 0x200c6bf8523085e 0xba406382c7118a 0x20dc3d5849b05d6 0xb4649a86dd117a)) (q (w 0xb9c172823107ad 0x19f416987c906bf 0xb4443189cf049a 0x103c36e86d114ae) (w 0x22f444b8935082a 0x16040f8824b106e 0xec4c141f1803a 0xec472424b8206))) (q (q (w 0x21e44178103062a 0x220c1fe81b885a3 0xeac168822b062a 0x740f8897905e2) (w 0x20dc45e824a8373 0x7c44bc82f10372 0x2844dc41b9803a 0x92e05080f483e3)) (q (w 0x145c4fb872f1101 0x126a168c4f10a32 0x21c416884ed018e 0xa54066849a86db) (w 0x1eac36686448707 0x27dc1c18a8d1142 0x7427885190a2e 0x35636080d48707)))) (q (q (q (w 0x31c00582f10fce 0x6e41b6838309da 0x24425a436d803a 0x364081859105e2) (w 0xdb443c882f10e2 0xe2e11588828707 0x6e406c800b05e2 0xbc21b6c38306da)) (q (w 0xe0c1b6800b01aa 0x27dc1c240d58372 0x1cdc22582ca86db 0x1d3438c85630ad2) (w 0x27dc57887bb08e6 0x185424e877b05ea 0x19c41c28c8d02be 0xb44329888108ca))) (q (q (w 0x20bc43888591b62 0x740dc84c910f2 0x11c42c085b101aa 0x14c40238aca85a3) (w 0x8bc11882b10d22 0x70407d851d0962 0x33415687e710ca 0x99207dc29513ee)) (q (w 0x217c048879106e6 0x16c407d80670552 0xfbc15742658372 0x99444c885d1142) (w 0x3540dc82d10ca6 0x93c3c342658b62 0x16442f180e9055b 0x284329836d0d5a))))) (q (q (q (q (w 0x20bc43888591b62 0x194c0dc42af8992 0x19c05080f685a3 0x7c445040f781f6) (w 0xb4407b885d19da 0x354132805d055e 0x3560dc801d0b62 0x3de1e783471829)) (q (w 0x24dc00881611839 0xeac07b818f15ee 0x36c405085ce81f7 0xec07d829300ce) (w 0x302446e83fb05e2 0xcec2128371018e 0x17407b8c1d09da 0x6e406a83ab02ce))) (q (q (w 0x34c15540d5803a 0x1214250855481ef 0x34c275842f06ae 0x1a443a380c701ae) (w 0x220b0c51d0e42 0x90c291837508ea 0x2f720b3c5a509e2 0x1d1c0b080c70802)) (q (w 0x58628e870b0d22 0x18442d484770f45 0x1a9c162856902f6 0x1bc330832d0e96) (w 0x6f40b08107013a 0x346c115820d00e2 0x1afc0b3847905e2 0x19c420a86dd0ef6)))) (q (q (q (w 0x16c42c08281126a 0x3e40a1805d003a 0x4c445e8837000a 0x217a037c0d508f6) (w 0x58603089cf0142 0x1407c805d00de 0xfca037c0d50262 0x8ea0b3c3630846)) (q (w 0x2f1c008817b8032 0xeac0b38243126e 0x1408e801d00de 0x3544b785a50286) (w 0x1f6a0b3c65300df 0x924386418f83c2 0x185430685030373 0x19c43bd89350f06))) (q (q (w 0x6d4115820c837b 0x17242e582f101b2 0x17540de85650566 0x1e5435f871b0c86) (w 0x1cbc49a84150dba 0x1fbc3ea82eb0c2a 0x354002812900ba 0x59c0c781e11b2a)) (q (w 0x1eea06cc0d50252 0x3fe03080ff10be 0x13143838b710745 0x1e0c334861507fa) (w 0x93c44085630ed2 0x194c0f583d50ce2 0x21c46d887db0bc6 0x4742d884c9105e)))))) (q (q (q (q (q (w 0x1840508bcf0252 0x146406c800500ba 0x74091806f052a 0x2cb442f416781aa) (w 0x2c7461880bc831f 0xb2c04581b10032 0x14640f585630852 0x28407f8167031e)) (q (w 0x17408e80d900c2 0x2f3c0918295025a 0x1bc00e80d5000a 0x1eec2e782f08117) (w 0x109460480c70142 0x3ec60e84ed00c2 0x1402e808b0756 0x48c14a8519025a))) (q (q (w 0x1be00e80d500de 0x22e43881a310ed 0x126c0668b3d1005 0x30bc29680ee817b) (w 0x226441888970ffa 0x22c49a873b017a 0x367426b40bd89e2 0x17449a86dd0e76)) (q (w 0x116c397886c81ab 0xe143378963019a 0x67c4fb80d9882a 0x1ff407b87f681df) (w 0x14e43568a2d1b0a 0x12642498091085e 0x19c43bd851d0d22 0x3dc1b380ee81ef)))) (q (q (q (w 0x1cec26b8551093a 0x22c49a80d50dba 0x13c400e8581017a 0x27bc25d8bbe817b) (w 0xd9c5a782f1032a 0x3be39988c481ab 0x35402e8d9d1186 0x15b41ea873b0f2a)) (q (w 0x222c59e80ee81ab 0x1b7439d87950882 0x148c12180d507aa 0x13c4037801d017a) (w 0x148c03588c4817b 0x2f407c85a50262 0x1e4a035c01d09e2 0x27dc0d980d905a6))) (q (q (w 0x21da05ec3d50dba 0xe2a06ac87104de 0x20c413840d98096 0x36606c80ef9132) (w 0x20dc45e8d1b0205 0xbc406a80d901ff 0x59e037856d0566 0x63e050877700b9)) (q (w 0x67e28382f315e1 0x354691877705e1 0xcea0d1c56d10ce 0x3dc1a888df0726) (w 0x127428e870b0b02 0x2f7c4ac40f78f4e 0x15d456341b1878a 0x3a428741b38ae6))))) (q (q (q (q (w 0x114c264863901ee 0x6cc3d3873b167a 0x143a07bc3d50ed2 0x2f414c80e9097a) (w 0x1740d881b301ee 0x2cf43d38453094a 0x15b400e84c90a6e 0x1e543b4873b0dba)) (q (w 0x1bc28e870b07aa 0x83c126835e817b 0x33b442e83ef099e 0x1b7405e88991062) (w 0x1604338866907aa 0x3de1af82d2817b 0x273c33e89c3049a 0x2f441b88bd10c6))) (q (q (w 0x19c436e86690346 0x1bc2c0816707aa 0x58402e406b80d6 0x223205ec00501f2) (w 0xacc178804b0456 0x1ac23d8131017a 0x2044035c06f0ada 0x120a0b0c06f0ada)) (q (w 0xfe428783510866 0x2a041fe8413178a 0x1cec28d8d9d094a 0x147439083d50f06) (w 0x179c5e989f902cf 0x1b7426484490896 0xf543c184a5178a 0x40c17841a38a36)))) (q (q (q (w 0x1ee40d1803b00aa 0x20b40b480950562 0x19c42528bc50496 0x5320b4c3d50f06) (w 0x1fc0b48863139e 0x174338866902c2 0x1bc2b6801d034a 0x7e405e407f80d6)) (q (w 0x1ac03f8131029b 0xba4136826880d7 0x1fe1ea86dd019a 0x1ab20b0c15310a9) (w 0x12c08141698dca 0x20bc6a181028347 0x194c03541b190f2 0x12c36088a083c3))) (q (q (w 0x45c115856e83e3 0xbc40d881e103e2 0x1b7434886bf0566 0x15b41ea851d082a) (w 0x350c1ec41b180de 0x12c4c2853c83e3 0x1afc0f883d90212 0x89c1f841f1882a)) (q (w 0x175c19382438802 0x22041158857152e 0x1da443c887110fe 0x32d4656424987aa) (w 0xacc17881f102da 0x25a40d8806f0ada 0xab443841b180de 0x178c2c886ad105e))))))) (q (q (q (q (q (q (w 0x21b20f8c0e910be 0x93e169824b90ae 0x63c0f8426593ee 0x19c33e82a905e2) (w 0x1b740f0888b04ca 0x74264856d07aa 0x63e0d8806b00de 0x20b412e807b0375)) (q (w 0x1fc19c890510ca 0x36b44b18197019a 0x147434889f7070a 0x19c43584150cde) (w 0x1bc0f0806b10b2 0xef420a41bb8362 0x63c0d2805d1b62 0x1bc0d881bb0ada))) (q (q (w 0x784154864083c3 0x69402e81bb0142 0x63e037818f0ada 0x5b41788a990a49) (w 0x19a40ab84c50492 0x17433885e310be 0x1403082a90ada 0x127411641a58ca6)) (q (w 0x217c3dd87db08ca 0xaa414a8519034a 0x28409681230252 0x6c4030800500ba) (w 0x1bc035818f0ca6 0x2b7c43b401d803a 0x22c2035c87510e2 0x16f44ae418f854e)))) (q (q (q (w 0x6c61748886834b 0x55440088050061 0x116c68f807f0a5a 0xa04068806b09ae) (w 0x147439683d50dba 0x1b62018c4150cde 0x36240b985e303b6 0x37441f189c305a6)) (q (w 0x21c443f8db110fa 0xa0443a8879105e 0x19c43a983d50dba 0x3a400e840f150a) (w 0x10b444a40318062 0x1a4c283831280d7 0x1fe179815d0cca 0x200a0ddc21d05e1))) (q (q (w 0x78606380cd0cd6 0x13cc3d881e70995 0x327c5638537080e 0x1cec43b88710116) (w 0x109a0f8c3d50ed2 0x92643b882f10f2 0xdea12ec0530221 0xb4c69d84ab0c32)) (q (w 0x21646d880771386 0x7c4124825d04cb 0x1b743c180950f76 0x21f443a859f07aa) (w 0x7443c882f10ee 0x36aa0f8c5b10c72 0x1f9c077425d84de 0x20c402c40ef84ba))))) (q (q (q (q (w 0x146c252853f0f4e 0x19c43bd805d0182 0x12ac203868e84bb 0x21940958b3d0a6e) (w 0x9741a5886910ba 0x1cec31c80ef05e2 0x4ae00e83d50ed2 0x36ac21881b30cbd)) (q (w 0x45c2f98d1e84d3 0x5b40a9819304d2 0x25f411282e505ce 0x124417889c305a6) (w 0x1b740958281049a 0x147434883d50ed2 0x13e2095c6710cd2 0x27421b8dc106b2))) (q (q (w 0x76c3f4853084d3 0x1dcc68f89c30c32 0x9a402e834b10c6 0x151452181d305e2) (w 0x20dc45e88c1112e 0x1b7409588b104fa 0x1c2c34883d50f06 0x19a428e872d0e42)) (q (w 0x9fa095c01d0ce2 0x27e42874269813a 0xe4c47085e71bc6 0x104c2cf82b10c2e) (w 0x87c3a089151616 0x12946ce83fd077e 0xfd402e80c10a36 0x1cb41ea87830e76)))) (q (q (q (w 0x19c43bd87530a3a 0x138464c421f87b6 0x249c27986090c0e 0xac0148b3909be) (w 0x147439683d50f06 0xe82136c6710ea6 0x13c2d986730dda 0xb9c3c4404f8cea)) (q (w 0x282c1b28c7705ca 0x254134826d009e 0x167c18e8a430f0a 0x219441688611666) (w 0x741ea876910d2 0x10c4459865e809f 0x81c0dd40db81b6 0x36c08b8d1f0076))) (q (q (w 0xb9c0b681530326 0xb4c4be822505ca 0x87c027824d1386 0x147434883d50dba) (w 0xf6c00e86710cd2 0x1e041d3829c809f 0x4141a889ff02da 0x41601d86710ea6)) (q (w 0x378c04e83b9142d 0x8c414241bb8b1e 0x347c33e8619045e 0x41443187731386) (w 0x290c04881bb00ba 0x20dc45e88c1063a 0xf6c02788b104fa 0x14743c1872d0256)))))) (q (q (q (q (q (w 0x16c431c801d07aa 0x12b4347404f83e2 0x1e9c082c7690956 0x101c43c83d50116) (w 0x21f42d8863910e2 0xff426a41bb803a 0x1da404a85fb0f76 0xeac2e485d507aa)) (q (w 0x21f42cf81bb1ae2 0x6ee00e804f0ad6 0x99a0f8c2bf00b9 0x129444e8081012e) (w 0x2061a5805d03e2 0x25f411782310635 0x21a412689c305a6 0x24d436e88c71076))) (q (q (w 0x1a3a04bc6710cd2 0x1e9c59e85370956 0x1a3a0f8c1b3080e 0x12ac25683290bce) (w 0x270c169874105ca 0x7c444c885d19da 0x20404b859f11c2 0x16c431c80d905e2)) (q (w 0x24d43b4873b0dba 0x740dd86710ea6 0x1741fe851a8103 0x15ac6b8834b183a) (w 0x154063845e840f 0x15643487cb1a3e 0x87e2fd83fd1839 0x25410380550b3e)))) (q (q (q (w 0x17242e985d5036a 0x1da40408d710756 0x13c2b581bb126a 0x44c1cd4055803a) (w 0x13b4217839306ae 0x33440185231afe 0x236a040c359018e 0x31d417387610802)) (q (w 0x1e040ff8657108e 0x1ab408b8091008e 0x2e0c4ff816d0102 0x18e41a5805d06b2) (w 0x23042cf88370b62 0x21dc49a87690dba 0x1d4c28e87210d22 0x225c20a866f0ce2))) (q (q (w 0x175440385fa819b 0x185c171864d15e2 0xb4c29186130c32 0x218c26b87731386) (w 0x225c07f82f1019a 0x23042cf88bd106e 0x1e0c3b486dd009e 0x7402a8877126a)) (q (w 0x17242ea821e819b 0x167c3b480cd0756 0x15443b88c1126a 0x13e027801d0ad6) (w 0xd2c17880ef01a9 0xc442c405584ba 0x5a2018c04f0c72 0x1a6c34f80850dee))))) (q (q (q (q (w 0x8bc11881151796 0x1ec4255856702a6 0x1e9c59e809712ca 0xc409581b3080e) (w 0x154248806b0a6e 0x1d4c1ea87690e76 0x13c2078a850ce2 0x92443a4031803a)) (q (w 0x32142ed836a80ab 0xd741b4856700aa 0xbc402e80c10616 0x19c43bd810f07ea) (w 0x74027840f150a 0x21d202ac03107b6 0x1b7443c882f04ca 0x105a035c3d50f06))) (q (q (w 0x33659183510076 0x1d4c4348c5b0b06 0x13c01880550ce2 0x70c33a40ef803a) (w 0x66c06d8d1f022e 0x1d0417281530136 0x25f4145822f0462 0x270c154867d05a6)) (q (w 0x1ac04a80ef049a 0x18e401883db00aa 0x147434883d50dba 0x7402786710cd2) (w 0x195c21a869a8063 0x34041aa8bcb0b66 0x225c0c78cfb022a 0x230c458851d0e5a)))) (q (q (q (w 0xec20b88bd106e 0x2304591831d06a2 0x281c458827d10ee 0x2a1433887530062) (w 0xc600e804f081e 0x8e402ac34b05e1 0x143a035c87d01aa 0x2f1448a80e90c2e)) (q (w 0x38c1df8413066e 0x2c946ce851b094a 0x364178834b00ba 0x1e0c39d863900d6) (w 0x132400e804f07aa 0x1fc287406b8062 0xb4c0b984ab045e 0x219c29b8bcb1386))) (q (q (w 0x3744438808b10b2 0x21e4417887f10fa 0x1d4c1ea873b0dba 0x8c4042407f8ce2) (w 0x211c08a8bcb045e 0x259429b8407167a 0x21ac42e886518b6 0x238454283d50e76)) (q (w 0x21633887530b3e 0x12740cd85670351 0x22e3a0805d0122 0x93415483cd0516) (w 0x1fc04b859f010a 0x19a431c806b0922 0x2a14338877b0ea6 0x132400e804f081e))))))))) (q (q (q (q (q (q (q (q (w 0x1a643b3406b8062 0xac415a80450412 0x40c63b89651416 0x21fc43e8dd106ca) (w 0xf543b48879105e 0x1fe00e86710ea6 0x234c463883b0145 0x2acc1288926810b)) (q (w 0x197c3b284310cae 0x31dc47085750cca 0xad402280850b3e 0xb9417388831502) (w 0x1fc505822b06ca 0x1b74140810f05e2 0x19c43a983d50ed2 0x132400e84150d7e))) (q (q (w 0x31e41ad407f87b6 0x34ec256822f04d6 0x5cc4e182d3079a 0x21646d8807710a6) (w 0x21e4417887d1ba2 0x1d4c1ea87830dba 0x96402e40778ce2 0x45c36d80910076)) (q (w 0xaa433e80f6810b 0x20ec434824d1386 0x19a41ea86dd118e 0x2f2c51340978ce2) (w 0x146c379844b095a 0xf6c1fe843b0a42 0xb9402286988147 0x31dc06ac1710ece)))) (q (q (q (w 0xbc467f8a0b0206 0x2c8c1a880a31966 0x21943dc8c5b12ca 0x103c542876910d6) (w 0x23841ea809507b6 0x19c43a980970b3e 0x22c32040a3803a 0x28c12682a9079a)) (q (w 0x1fc03b80970b3e 0x1dec3a9806b07b6 0x132400e804f0ce2 0x89410e406b8062) (w 0xf9c17886010b82 0x1da444b80ff07ca 0x282a03bc03b07aa 0x1da463b81bf01aa))) (q (q (w 0x1dc1ed888f07aa 0x23c408b816d0076 0x23040f08b2312ca 0x281c4618877106e) (w 0x2a1401884c900d6 0x103c34887530ef6 0x74027851d0ce2 0xa43f484e68063)) (q (w 0xb4c5ca82e505ce 0x17408881c110da 0x34fc52182c10076 0x22ec6af88cf107e) (w 0x1a441ea873b0dba 0x19bc33886690a3a 0x119c319404f882a 0x1e0c3ca84ab095a))))) (q (q (q (q (w 0x18541ea86e30ed2 0x20bc440887d0b3e 0x186c6b8406b90f2 0x7c4450804f17e2) (w 0x23541ea873b0ed2 0x13e03585b10ad6 0xd2c2fb851b00b9 0x1b043ca82f10c86)) (q (w 0x185417583d5130e 0xc400e806b009e 0x20b4256846680ef 0x140415486e310ca) (w 0xe1404b87690f2a 0x185417583d5062e 0x74035804f00ee 0x333402e404f8062))) (q (q (w 0x1c343f2824100ef 0xa8415882b71b96 0x1e0c337823108a6 0x261c397838510c6) (w 0x191c29483d5082a 0x1854371859f05d6 0x22f446088c5032a 0x16c40278877106e)) (q (w 0xbc2027c031003a 0x2efc4a6407f821e 0x5a045c49d1a8a 0x1fbc0298019014a) (w 0x18dc3d382b71142 0x125a029ccb10116 0x464048842f093a 0xaa42f186110e82)))) (q (q (q (w 0xd44029886d049a 0x259459187cf02da 0x235c2b38cb1012a 0x1d4c1ea878311aa) (w 0x42a029c6710ef6 0x1b143218857107a 0x261c25e81970c2a 0x1b743ca805305d6)) (q (w 0xc400e806b07aa 0x113c05c4053809e 0x138417781971796 0x2a141c2872f0d8a) (w 0x1b743c187950ea6 0x103c17589870de2 0x231430a89350ce2 0x21dc41b88bd1182))) (q (q (w 0x13c0298a071186 0x170a018c01d0062 0xc9463a860103d2 0x13e2cf82b1056a) (w 0x76c0148251038d 0x2b2c19c8155040a 0x19bc28e86910362 0x194c0184053882a)) (q (w 0x1e04218811680d7 0x197c005886d0ede 0x32344ab823105e2 0x1b7417282e7009e) (w 0x147434883d50ed2 0x235444086710cd2 0x22e2d8883f119e 0x21b4005c00b05e1)))))) (q (q (q (q (q (w 0xc404582d31416 0x1ac00e83d50dba 0x1f9c062841a8117 0x10c42ec837702ee) (w 0x31d430087110d4a 0xc9433286970cbe 0xf543b482a9056a 0x20fc46784150d7e)) (q (w 0x220417382e511ae 0xedc2ec85fa812f 0x11541bc869e8147 0x32343c78cdf15e2) (w 0xf543c182e5012e 0x259441f88cf1102 0x235446b85671646 0x1d5a04bc6710ea6))) (q (q (w 0x282c15882b5045e 0x25c1c28dad05a6 0x235c2b389650146 0x233c41f8cb10116) (w 0x1d4c542806b11aa 0x19c420786dd0ed2 0xc42a3801d07aa 0x27fc3bc8a6080d7)) (q (w 0x2efc24a8351085e 0x574345805d0152 0x369c15a85df0bc2 0x191c36282a11b62) (w 0x1e0c3a9877b0c66 0x19c42cf849d0dba 0x20bc43e86e307aa 0x172045c61510f2)))) (q (q (q (w 0xc6448a815d0d16 0x1da04bc7d50fd6 0x372c31882410d16 0x20ec36085f502ba) (w 0x3160f3857505d6 0x114c120870d00ed 0x167c48a8dcb11c2 0xa5403380c50d82)) (q (w 0x19c43a9878300a6 0xa840cb84150cde 0x15d41c282b10552 0x1e54321872f078a) (w 0x261c30a82eb07aa 0xf140f380970bae 0xac415b86430aea 0x1cbc3c18795032e))) (q (q (w 0x18541ea8987070a 0x74018808b05d6 0xe4c1fd403180d6 0xb1c39f84ea80d7) (w 0x1854378860d085e 0x1de06386710ef6 0x2302045c51703f5 0x14417840978ca6)) (q (w 0x31617682f080a3 0x3562bb85750c85 0x3660cc8a9302c5 0xf543d381050de5) (w 0xd6421c84f881b7 0x1c8438586910d7a 0x11ea071c51d0e5a 0xcc05e80e303f2))))) (q (q (q (q (w 0x4c445e8837003a 0x1454018800500ba 0xbac1c740bd8062 0x128448b8b8f10ea) (w 0x28743298d5f094e 0x48c02e81071b56 0x1c841ea87950262 0x19c43bd80c10a3a)) (q (w 0x185401e40ef800a 0x340446a88d305d6 0x21f445b89f5012e 0x1474396813100ba) (w 0xc405e80ef000a 0x1284233403d803a 0x337c082c4a701ef 0x22ec30a810b8dc6))) (q (q (w 0x56401e80e30ca6 0x1e543c1876900ba 0x1dec060875307aa 0xc405e80050ce2) (w 0x1c6c0dc403d803a 0x298427d859f0c8e 0x10dc2c78a8d1142 0x225444e88310ca6)) (q (w 0x174077803d10e2 0xf543c186dd017a 0xc400286710ef6 0x161c404403d803a) (w 0x8ac6af834300e2 0x21d41788653084a 0x17408e80650f76 0x424094812d000a)))) (q (q (q (w 0x177c0c0406581a2 0x185432186e30e0e 0x167c6af80d185d6 0x17448b80650ca6) (w 0x1da405e8131025a 0x1afc1ea87950f06 0x19c43bd80c1082a 0xf6c0188005003a)) (q (w 0x2fbc1a14065807a 0x1fcc45b842516fa 0x1c1a077c00500ba 0xff42128c570b3e) (w 0xe4c09686531616 0x1da4002805d16fa 0x147439683d50f06 0x167c06888ba821f))) (q (q (w 0x3bc08788750ca6 0x30401e83db00ca 0x1e0c3ca872d0ef6 0xf5428e86710ed2) (w 0x4b400e800500ba 0xf605e80310262 0x19619f83bf0d1d 0x2f628883410e69)) (q (w 0x31d2068c3bf0bf5 0x24543cc863b0656 0x17425387d681df 0x188407e410f800a) (w 0x114c07740fd8562 0x43c58f84750a1a 0x167c1ea87830ed2 0x10ec010816281df))))))) (q (q (q (q (q (q (w 0x1274061823b035e 0xe9424280230022 0x13b42178d0508f6 0x17c41848c7b0102) (w 0x1402e811d0116 0x16940a1851d0e42 0x8608380c712de 0x15ac42b8bf108f9)) (q (w 0x3bc23d8009000a 0x48c010800905d6 0x22f441b80330992 0x100438340218262) (w 0x122402385ef0c06 0x1da4002805d0236 0x1c8434883d50f06 0x13a2040c10f0a3a))) (q (q (w 0xe6c1c98bc702f6 0x4740408091021a 0x22f441b896f0286 0x167c09881230116) (w 0xd6433887531646 0x225c002805d0066 0x4c400e88770042 0x240a6803d0062)) (q (w 0x17ba045c0310262 0x1edc2448047094e 0x11f2089c3590236 0xe6c1c985b70b9a) (w 0xf142ea8113021a 0x15ac30a872f0c86 0xf543ca800500ba 0xcc28e87210d22)))) (q (q (q (w 0x4c445e8837036a 0x11ea089c2eb0962 0x840458113029a 0xc400e813110ee) (w 0x2dc1cd4021807a 0x194c46a88a10d92 0x17400e80c70212 0x22e01e8031000a)) (q (w 0x2040a080910049 0x167c4b08b2311ae 0x22843648cab0a32 0x194c46a88cf107e) (w 0x19c43a9803d00ba 0x22c00e8031000a 0x178453d40818042 0x1c6c07e864300ee))) (q (q (w 0x21f417580d701a6 0x1e543c186dd007a 0x20430a801d07aa 0x12741fe830c80ef) (w 0x17408e87b71832 0x12841c7408b800a 0x21c437182eb094e 0x42403b808b1132)) (q (w 0x1324098805d020e 0x147438583d50f2a 0x840918295000a 0x20430a803d0062) (w 0x17544a488d280ef 0xbac32188570962 0x15ac1ea879510fa 0x1dc0408615003a))))) (q (q (q (q (w 0x22e07b86e280ef 0x1da443c8d3b021e 0x5641ea87950f06 0x1402e86710ea6) (w 0xbac06a80ee816f 0x4c402e8159016e 0x1d4c1ea87950992 0xc409180050ce2)) (q (w 0x20430a801d007a 0x128433640b780ee 0x1b8c32382b1094e 0x20c438d859f19be) (w 0x185403b80b710e2 0xf543c186dd00ba 0x1de0408031000a 0x10941168ad103d5))) (q (q (w 0x14643f98d2b0103 0x1fba05bc123052a 0x146432987cf0102 0xbac3ff4081852a) (w 0x2452069c7bb0f9a 0x34c212830d093a 0x20431c8bf10c2a 0xf543c1811d0ad6)) (q (w 0x1dc05b8295000a 0x48c096801d0042 0x8601e80310252 0xc61528231041d) (w 0xf65458b3102d5 0x1de4b5812f1119 0x1bca040c1090591 0xe02032c40d00ca)))) (q (q (q (w 0x32a414740d3895a 0x35633886690b22 0x28404d884506b5 0xf543b4806481af) (w 0x45c0178bb080cb 0x2b406c402f808e 0x11e0b183610332 0x2b6026865b0ce5)) (q (w 0x1bca06cc5b50a35 0x15fa077c5b516da 0x1d2c3878693089a 0x199c530860d0ad2) (w 0x19c43bd88210a6e 0x14744cc88290356 0x44e3b5889c81ef 0x45629a86e91241))) (q (q (w 0x36c02e8bbd1049 0x1e9c24e882101b2 0x18e42d885b51032 0x3ae2da80ea81b7) (w 0x184421782910ecd 0x18ca08cc6710ef6 0x93430a876f0886 0x2e61bc80b88237)) (q (w 0x93453280910351 0x1d4c20a86d1140a 0x2de2095c6710ef6 0x20544128a050cce) (w 0x4be0be82f0825b 0xbc20a0c1d105e1 0x15c178414d8312 0x5660c682f080af)))))) (q (q (q (q (q (w 0xbc20b1c21b05e1 0x88c17841698442 0x5de0c582f082e7 0xbc20bdc21505e1) (w 0x8dc178417d8426 0x62611a82f08303 0xbc20c5cc3705e1 0x2c84178418d98da)) (q (w 0x6564a582f0831f 0xbc20cccc5305e1 0x1e84178419b9916 0x6be4f382f08357) (w 0xbc20d8ccf505e1 0x348417841b99602 0x706100896c8377 0xbc20e1c2010ec5))) (q (q (w 0x29ac17841c792a2 0x76e4fd82f083a3 0xbc20f0ccbb05e1 0x332c17841e79886) (w 0x4ce09982f083f7 0xbc20ffcce105e1 0x366c1784201980a 0x5fe0bf82f0840f)) (q (w 0xbc2031c06305e1 0x31a417842118422 0x8566e782f08427 0xbc210dcd4105e1) (w 0x1794178421d8d06 0x88620e82f0843f 0xbc2111c63d05e1 0x12d41784035806a)))) (q (q (q (w 0x35606a82f0846b 0xbc201ec03d05e1 0x25e417842379966 0x8ee002805c8473) (w 0x1a4c117826b02b9 0xc431982d300ca 0x8ec25584ad041e 0x16b43cc86dd0f06)) (q (w 0x20844078815126a 0x209440f85b10b3e 0x18e41408021137e 0xe142a585a280cb) (w 0x205441482eb0e5e 0x207c14089bf00ca 0xb8c6d640658042 0x28ac480811a8493))) (q (q (w 0x36dc36e86e1136a 0x205403286531052 0xa0401089bf104a 0x1b5c06887e08237) (w 0x8c423a8db301fa 0x284c4e686dd0f06 0xf540fe84a1094e 0x167c3cc89c7081e)) (q (w 0xbac4128821101e 0xa044df86531052 0x2054032811b0476 0x5b40b940658042) (w 0x15dc2b8860c81a3 0x72403d820a8237 0xa34014815503ba 0x1aec4a7876f0512))))) (q (q (q (q (w 0x72611585d102ea 0x732105c6c11051 0x434241cd86de 0x2474123809f01ba) (w 0x620a866f0bc6 0x37640f84a5059d 0x1274118c2cf103d 0x37402e4251891e)) (q (w 0x944140806500de 0x946032806f0502 0x325212ec06f1029 0x206411880f701b6) (w 0x16042d88281103e 0x974126806500de 0x269a06dc06504a2 0x16c440a88210722))) (q (q (w 0x36e06d806500de 0xb940c9815307ad 0xe14646876f05ce 0x1dec08d84150da2) (w 0x3de154824d0ce2 0x196c34b82e7048d 0x186426281790d4a 0x1b54368809f0b52)) (q (w 0x10542f187a30c7e 0x12940a9c24d081e 0x8ec2c0881f02f3 0x205414089bf01b6) (w 0x1940378821101e 0x11dc53089a68327 0x103c2f1815314ae 0x203c14089bf0476)))) (q (q (q (w 0x54e40a824d1042 0x19403785810326 0x9c68f40db81b6 0x1ebc0ae82090cc2) (w 0xb9c172876f0dbe 0x8ec0fe86d1013e 0x8ac12684150bc6 0x2054407882106ca)) (q (w 0x1bc06d8281137e 0x8440a406580ca 0x12742cf812a80df 0x26fc06e823100ba) (w 0xa040108825102a 0xc1440f40db80ca 0x26fc2d6881e8257 0x36c11d80330042))) (q (q (w 0x7c446940db8502 0x1da439d88c3113e 0x194c06d419387aa 0x7c6010866681b7) (w 0x13c42fb82490c99 0xb40148c7f07d6 0x183421e86130f7a 0x1474396870b0c22)) (q (w 0x17546c486710ef6 0x2a141cb85bb0bb6 0x3624418402d881e 0x4b2118c155106a) (w 0x36c338877b0042 0x7440a40db80ca 0x160407b412d81b6 0x3e207bc0db025a)))))))) (q (q (q (q (w 0x203c0bc40f98ca6 0xa0400e89bf103e 0x46c11d80db0b02 0x1dec07b80f9049a) (w 0x740a941798ce2 0x36c2c08179003b 0x13241e9415381ee 0x2c41958b450002)) (q (w 0x1b4411d87ff0c3a 0x19c43bd811b082a 0x55417585a501d2 0x11f412680091336) (w 0x3dc037815300ca 0x36c2c0801c8003 0x582000c00101ee 0x19f4000400982aa))) (q (q (w 0x35fc6c98100803b 0x3e400e406f8a46 0x27c0b7829a8163 0xb3442a82e505ce) (w 0x6fc4ce86fb004e 0x46c35f847d00ee 0x105412686710ef6 0x194c115823b00ca)) (q (w 0x105435f80090162 0x3492013c01d0002 0x1941ea86dd0552 0x20a2032c12d004e) (w 0x267437d884b0102 0x1afc013801d00ca 0x4096824d082a 0x19bc00e812d0406)))) (q (w 0x600084150da2 0x207c41289bf0b59 0x13c6d6401d8476 0x1743b482250b5a) (w 0x207c02a8935018a 0x20944078821102a 0x18e401080011026 0x278b62)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(2,1761313),(4,20267261987),(5,129207717257262),(8,14161666199),(13,954876934013198478),(14,1035951071811608606),(15,824251651280019604),(16,1523743),(18,9298172435226025754657),(19,626468692756815972597831680032),(22,42039005839570825342350393356147081248),(23,100955857912324294663462923),(24,175925551767584),(25,126458870415393),(26,833264898251276334),(27,100058712506398),(28,117661637238967),(30,8670793972341076508718),(31,100617260679225),(33,113259361722383),(35,968390482010407065),(39,911161349525621605197890920482),(40,9731956782),(41,3910975482944622419997),(42,118209983733806),(43,13892706350),(44,247617327665905495750696239135),(46,1753174),(47,111834272426527461632000030),(48,12214255649),(49,842252847998574622),(51,123707273224246),(52,66498631664601462463430801),(53,113812742193227),(54,138548935098401),(55,76472638728403265172775066),(56,1360113478899384334),(58,24696889392),(63,1053956124741918766),(65,59380809392170),(66,86445833302208075517870103),(67,10183021592041931055122),(69,63145794036037720248240427903129952290),(70,792727004046802990),(71,65289927079803383096459400),(73,130872972157180921396854798),(74,226505905143825),(75,139103656788064),(76,117659959230487),(81,13578434000146190319693),(83,10469253151),(86,23575307996200166655909898),(87,113809185431598),(89,8389492828),(90,7342497225312352008643822783447050),(91,69521536649076471536820255),(92,2028461339082406276874237492133922),(94,307039356430458417006519058460),(95,58830852251686),(96,203424282624101),(100,1012721392360838498943123038222),(101,990912328102273181),(102,108207494913634332339617807),(103,2028481148541439834960613202976797),(104,93468018196519),(105,6510157856),(106,53194765430097064021450774),(107,193140409412957761349448032266),(108,927794855391002654),(110,1008906377927852062),(111,68010157995617108115374222),(113,31133529613766843307409439),(115,56523960509000859153277068),(117,8265069139877337235486),(119,76170591758964634859864094),(122,1896063827473522710),(125,71032915311551844401496247),(126,14021219025409400078389),(127,8265069139324829958175),(129,3689560502618242146318),(130,7708226811039760758973440413081634),(133,7708246691522964980105179426381858),(135,5302198305),(136,118211393020046),(137,111834936509307519448498226),(138,30510039908002542827154213493213548028575454150728),(139,1288047087694594062),(140,8080367517457847828522),(141,24831107122),(143,14564114486),(144,767579347320991775760293568543),(146,66497856896849516015362202),(147,70730646931632084994351118),(149,9298167939316872118302),(151,100616656707630),(153,6899906540715874902062),(154,10470228001),(155,170427993727014),(156,10470162465),(157,14631493775),(159,10201727009),(160,129205167022126),(161,15033630753),(166,12282290222),(168,111834936455230237717184528),(172,15503515694),(173,127007553347729),(174,14905419600110310195234),(175,3758350353),(177,96768433111086),(178,1058448728984494237),(179,4198810400407332307530754877030428),(180,96768164479022),(181,12081004712),(185,93469629595694),(187,127005875298350),(189,97317987409966),(190,97318255845422),(191,113811266019374),(192,97318121644078),(194,1040455771018895529),(195,127008761233577),(196,97318390079534),(197,11812552750),(198,93469830946862),(199,8670987648019868377134),(201,70730646958649287665074208),(202,1058448727910498350),(204,118209782366254),(205,1013423729169014830),(206,13651725641504510369842),(207,247617327739620400158852005917),(208,127006882013353),(209,3689704624953277808671),(210,70730646931627688827117610),(211,252569994517407202232112463894),(212,7505377983709173423876106913333298),(213,11812397102),(214,17614299410440977953203345825040949275),(215,8375664084310824402990),(216,113810863341614),(217,202316918300751),(219,2515288693821337037996725352390699),(220,842268247806033966),(221,1040455771018821678),(222,309517956665910288414924931106),(224,91282533294826920884813838),(225,8633846428353745231919),(226,2140029502325308669962),(227,101167351906350),(228,792375328035974368406157058095),(229,102815948431406),(230,118211393192089),(232,8670951602728899674158),(233,10551947481160811274251),(234,1040445319886077984),(236,12415631392),(237,1058449279075696686),(240,1062978719843835950),(241,11806974655894640771104),(242,127008761249990),(243,1139539913509019694),(245,123709622419609),(246,1693492013791903774),(247,1035951064966619169),(248,16912957557),(250,3367551376800415157656411500290138221190660130),(251,15503999022),(252,123159195344929),(253,129205167063086),(254,4026990640),(255,127007485935662),(256,851283145722650670),(259,986406529787338798),(261,1134939544844763166),(262,1360113478899417102),(263,175925618933792),(264,53199119357155449502834734),(265,96768365830190),(266,810745249436909598),(267,12349530255),(268,1441245343005392928),(269,1135036313881763886),(270,113811265994798),(271,129205166858286),(272,1058472918575620142),(273,69823841746828046554710062),(275,202317387653161),(276,55315034689386229911437448),(278,8302025743848468324497),(280,13356424607341361291299),(282,1040433780786118702),(283,936862535235280942),(284,15503843374),(285,704545),(286,8265118743802991468743),(289,61147023374731861232238978387941908514),(293,1135007168836632630),(295,11807051214342949666848),(297,130872971697813208642543630),(300,118211392749710),(304,139103053611165),(311,53331615932448),(314,16443162803),(315,1058470170803527726),(316,7969808679346279465096),(317,9298086838244058259503),(330,1277980),(333,30225064149929771279728650),(348,986402131404865678),(349,1040455771220271150),(361,175925887426592),(364,6936818044912748806298),(382,2515266397298923014271456770277404),(390,8302021240248908120221),(392,1135036313882026191),(394,53331683041312),(399,8670811988941159620775),(400,12618554831197564493894),(401,355810211233259542),(407,175925887434784),(408,175925887369248),(409,1855536378159693856),(410,968374535332282392),(411,8486430071511235362848),(414,69520835506110756309753871),(420,481941788131934246),(422,842273747646120104),(423,3579078226799849906202),(425,4612167953621134729247),(427,47834259308566),(434,3758481440),(447,68726658228266),(450,4026990624),(451,12148154512),(452,76170960693850507500445726),(454,856722517306436613116132769823),(460,12765556771658379026443),(461,463918595677175822),(463,127008761110678),(470,1040432681274490926),(471,76472638732920062094139546),(472,127008761127078),(474,50033685356566),(478,15975272211790069760031),(481,32438814507037),(483,1008923978101080118),(484,1013423727491358865),(490,413),(492,166029410222094),(494,14497276047),(501,1504246261309063182),(502,1504246261309030414),(504,309517654508165782815635734562),(516,8080516178031825715357),(519,416),(520,411078048925814595148352666896638757109794),(522,432),(523,1053962173465280654),(527,103916399558813),(533,1013430326775996573),(540,856757880895007686586643243027),(552,1053968764426928158),(555,468418345470132256),(559,1058466322848104590),(560,16443400371),(563,63145794036037720137510422215704125474),(564,767590530917881425898192125983),(565,1134986279256711183),(566,1396163716932059167),(570,4612136428972492152866),(573,123159127375905),(574,128657893703713),(575,1135036313881780394),(576,55497297290311987246705503494408912910),(577,1540279456911474758),(578,1540279456911474710),(580,1540278906820018198),(582,56523849355593576647745559),(583,127008090284239),(584,113261911859232),(596,12618554814704822829078),(608,20771256487534396929599369425507860498),(609,14351922699557398528015),(611,6693457639999320171120349900070922),(614,139102851383329),(620,1558296054712647754),(621,1558296054712688666),(622,1558296054712582170),(623,1558295504352788506),(624,13873563895874768879689),(625,1135020366264647741),(641,53882311598165),(643,15052993577442286829597),(647,307039356319764441765379637276),(649,1630431714076123171),(650,123159932780577),(654,428),(665,563003285842886688),(667,1585320400450560032),(669,23576820701280601104318479),(673,13356005718149921726543),(678,123709756661965),(679,53332488675408),(682,2028456387322359838346022978994186),(683,675618018558533671),(684,14315123814493904920648),(692,194620672491619),(693,1884387),(694,1917155),(702,2028466291749552971558727704526862),(703,53332488683552),(710,113259361976353),(711,50583642497050),(712,17594266599438),(717,68722698223645),(721,8389328952),(722,15033663521),(725,1139531115805499549),(729,409868250168680467),(730,113256207884318),(732,12766061198457352970266),(734,8486484118005969707050),(738,130305953980587),(744,175925887434799),(750,896373164474025087224644976666),(753,30790016974870),(757,1067481768238997686),(759,30226355597675110175358986),(770,563003285037121565),(783,63777782030386),(785,1040432681274703918),(803,68727262249064),(805,1139532214310420634),(808,424),(811,213857293451274),(814,13208904697946609213470),(818,15089887040847405711394),(819,16912392222),(820,3449143),(824,420),(827,3318031),(830,3691372576),(832,1135036313881682090),(837,1824012830639841356),(840,3514655),(842,10662668463157113323554),(846,1769969634775760968),(847,1837523629186318408),(848,7785300018),(853,11031603344631304355874),(854,17594266632214),(857,10551893412126692425745),(861,463901001410535438),(863,3547439),(864,68723436544032),(865,4612176968516769316898),(866,175930249486368),(872,3547447),(877,10551929453568162258970),(881,7785472088),(883,3547457),(885,255045873156951779398740230154),(887,58830784872486),(889,53332488618016),(890,747805852612901954708832616486),(900,3481935),(901,3514703),(902,7626495531045719975364556572917794),(906,9335115471769600229555),(909,175930249535529),(912,3514711),(915,50180385232885341968731617219062284306),(916,1360178899908419598),(918,3514715),(919,8389361724),(921,208915598762076),(926,175925887361056),(930,1540281106246066198),(931,10551893420373029634070),(932,68726658039856),(935,1008926169338945623),(937,3449191),(938,1540281106246066246),(940,14942074387581001416719),(941,58830784905258),(942,3481963),(947,58830449360938),(950,109417084888092659004588074),(952,16979329054),(953,13872987494501395103840),(954,13651072556336153288754),(957,3449203),(958,26391433527334),(966,118209849516198),(968,1013393482733314071),(971,57128644878783260614418486),(972,6912933944),(973,68727262240860),(974,111225787468910664115159074),(975,50583642456090),(978,563003285641101341),(979,53332220174368),(980,6912868400),(981,1441278886632980512),(995,79168595558430),(1000,100065222066206),(1004,247617025176164644919093821456),(1006,7708226869975226434512997753159714),(1011,355810211233259546),(1017,1035907085977788447),(1018,11807051216538550272030),(1021,57494912166266088324436131545224568858),(1023,68727262240828),(1028,68726054150231),(1045,4026794001),(1052,8523143403577723453454),(1056,8043744299715104718898),(1057,118207701319704),(1059,6979977264),(1060,936862535235256395),(1062,11141234737),(1063,68727262109773),(1064,309515236545922659105659748386),(1066,166029410254886),(1067,8389484604),(1069,100065759068192),(1079,563003285842821152),(1090,11878760480),(1105,108207494967683582631034959),(1144,126458870440032),(1145,1035951069798907993),(1148,1058459725644046478),(1155,14631493799),(1162,206715971493976),(1173,79171347423262),(1174,102816485294234),(1175,3481959),(1178,3383355),(1187,3547423),(1191,11142297321521979711530),(1195,175925618925600),(1198,8634112167667311427626),(1200,1612347497383649359),(1201,100066027577372),(1202,196819762864166),(1205,11142315338119512449038),(1207,15033565217),(1213,1013423728900579470),(1214,170427993702438),(1216,114861530230037352903286832),(1225,127558851551271),(1227,1139531114798727325),(1228,3514721),(1235,15100510238),(1237,1139531116141191322),(1238,3481903),(1241,10551785325185745502233),(1247,12214280222),(1249,3691380768),(1252,1008923976489705526),(1254,3416445),(1255,123157516910649),(1259,1135006073687965820),(1261,119861197455510),(1264,100059584921630),(1282,128649773473822),(1283,1053968771675086944),(1285,4026916896),(1289,3481969),(1299,30226318708691662164000839),(1305,1053962723422486682),(1307,7933032288087505485960),(1309,8486484158686758821927),(1317,13356171447),(1318,14564376787),(1320,247615514018881117783834509330),(1321,206714092298296),(1323,3416435),(1325,102816753819818),(1328,203418040418354),(1341,3652689537967054798858),(1346,3416427),(1348,123159127916625),(1350,138552290484302),(1355,1657393389530382383),(1356,15503999119),(1368,206716575481912),(1369,7383589410300383433029353218596896),(1370,1693417237404647449),(1371,1693422185206972441),(1373,102266863534119),(1377,6715263390866586460175),(1379,1657384043480358991),(1389,13872933445806295253082),(1395,127005942538393),(1400,1842027226665984034),(1402,12282306713),(1404,1139531116678127770),(1405,247715023680618510),(1409,981863889644036127),(1410,1441220603389673501),(1415,203421664649298),(1416,927841582420713487),(1420,1657384043010449455),(1425,196819494387782),(1426,1053962723690922138),(1428,1139531114798792861),(1430,12215058489),(1438,1585320401323024416),(1456,2028466291749552967052931537059858),(1458,123616354679158742280585245),(1470,1558295504688332826),(1471,120410886193306),(1476,1135036313881903306),(1479,12618036867212570648598),(1480,129207783759947),(1495,102816552403098),(1515,846779546498138282),(1522,129758144544970),(1534,846849518089044367295929499720),(1541,972886933268275348),(1547,9335115471769533120691),(1554,103371644007166285533864018),(1565,1139513522277163178),(1574,1053941280395296874),(1581,1053968768856514614),(1592,927840490828922958),(1594,202317388111920),(1595,202317388111919),(1602,13355929156955920621615),(1606,3758489632),(1609,123159664853081),(1611,9298212975317508284491),(1612,59485062437019639940397353020015870024),(1613,1053962173465305230),(1621,9298194954321929101383),(1622,127008760987814),(1623,1135035757280157795),(1624,138553901154409),(1628,8486430115490425069607),(1633,128658296356969),(1635,1693410641006223415),(1643,124806650757288),(1645,11437373169657520111647),(1653,1053955570891857998),(1654,113261912113209),(1661,8265123242997524987979),(1663,8633913996085943459883),(1665,104580717454789893985386522),(1666,1008905284121591904),(1667,1035926881885814886),(1670,100949106358957323512569887),(1677,1008919572671488015),(1685,126454038577185),(1689,9298212975316300472413),(1692,13208350699117684908079),(1698,1135030265761988697),(1703,981883686357368922),(1708,1135035762783133774),(1717,202317388120111),(1721,916146359718113035518801985586),(1722,1711436585058967581),(1724,13577938674006167519262),(1725,13577839586018541125680),(1727,1139531116342124698),(1730,24830951459),(1732,13355924651156800397354),(1733,109416420733248411758051358),(1735,3506223),(1738,113259898847265),(1742,1585320401323089952),(1750,4026925088),(1756,9664077854),(1758,69520835371000020790009888),(1761,4787230566592869173743951543910560),(1763,1035927976699158551),(1766,10201014302),(1769,16979820577),(1774,1053962173465026702),(1775,1612347497383387183),(1782,1135033557250302054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2501412 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c188812b1029 0x204a013c56b0042 0x9c010800100fe 0x373405283ac804f) (w 0x204c40f81d50542 0x9e01380210002 0x401381f900c1 0xba40298dac804f)) (q (w 0x1fdc2d8800110b2 0x204c000802700ce 0x2c01340538002 0x129c233405380a6) (w 0x20a40f6891509f6 0x10dc26c865303e2 0x8ec1c983ab103a 0x1e0c3b48821101e))) (q (q (w 0x8441289350f2a 0x182032c51d0e5a 0x9c00080530016 0x16ec2fa858880a7) (w 0x2bc4bd839306a2 0x2a1411987b90336 0x19c420783c30ea6 0x19c3fb88690ace)) (q (w 0x9c000885910d6 0x9e029807f00a6 0x36e403bc6531af1 0x1fc03040818b3e) (w 0x8e40008053004e 0x14e2b682ba804f 0xd9403fc769009d 0x219441689351416)))) (q (q (q (w 0x442c80610d82 0xd941ea807e8163 0x2c4434407f9416 0x2c62d880270002) (w 0x208441286c100fd 0x16c40108815101e 0x1945f240c5804e 0x7e42ea8021102a)) (q (w 0x84412822b18ea 0x9c06283d50ed2 0xac3ad40658162 0x19dc4318095009a) (w 0x1afc0ae865312d6 0x5c417282e710da 0x8ac3be83d5082a 0x21a44358a0b0d82))) (q (q (w 0x20b4432806119fe 0x841ed800110b2 0x8f2058c065004e 0x1a7c00b80c30896) (w 0x640528a370292 0xec40f892b01a6 0x5b44b585d90ca6 0x1afc6b587f10cca)) (q (w 0x373415a877d0ed2 0xf0c17282e70542 0xf5420a859f0f52 0x282c1b2820b037e) (w 0x208441388250456 0x9c0108815101e 0x1da061c0b100ca 0x209411581f90b3e))))) (q (q (q (q (w 0x2c406183d50ed2 0x196010802700ca 0x35ac42383c11565 0x1d942b4860d0c56) (w 0x104433282c50e9a 0x1b743b486bf0ef6 0x19c417282e7056a 0x282c1b283d5082a)) (q (w 0x203c41085b10456 0x205400080270b02 0x7d203bc02100ca 0x282c1b286bf05ca) (w 0x203c2c0822b082a 0x1dc41381bf1042 0x20540008065004e 0x204c0fc80778042))) (q (q (w 0x1c32058c0210002 0x1c6c321872f09f6 0x20a40f882eb01fa 0x2c407d881d0ca6) (w 0xf5436e87830f2a 0x4409880f102a 0x8403280770476 0x1cc1fe88468163)) (q (w 0x16540c280230b3a 0x169c34e4023995a 0xff42258673108e 0xeec1fb801b009a) (w 0x1d9c64283930056 0x25bc02d80230aca 0x47441083db0286 0x5b4115840f150a)))) (q (q (q (w 0x1afc0df88550076 0x18ac3ff401b882a 0x20a46bc87f505d6 0x8ac0e0801b0ca6) (w 0x1da436e881500ca 0x209c20a86bf07aa 0x204c03b80270162 0xfe200dc0210002)) (q (w 0x172011c1e50842 0x204c40f80d900aa 0x9e00d80010042 0xae038899307d9) (w 0x8440f826f1031 0x204a013c01b004e 0x9a026c0210002 0x2fa02ac04d0016))) (q (q (w 0x167c02a88271576 0x1960268021104a 0xcd415b865303d9 0x154413896100ba) (w 0x24d43c18819004e 0x24bc0108815104a 0x19400d804d0ca2 0x22846758646809b)) (q (w 0x24bc2cf8961151a 0x194c10540558ca2 0x1340138021102a 0x1eac17589a6809b) (w 0x205401389350dba 0x13401080011026 0xf40eb808c804f 0x14410a814d0422)))))) (q (q (q (q (q (w 0x18405280190452 0x16d40f7811d0002 0x207c0a185a512de 0xf6010801b004e) (w 0x7c4414808b03d9 0x1da43c187950ca6 0x9c11d8935021e 0x2064410880f102a)) (q (w 0xf401088250036 0x1840528234807b 0x9c0a1804d8002 0x140c0de81b680cb) (w 0x164c0b685650efa 0x17bc24183510b32 0x16742d4802b0092 0x8ac58c8847078a))) (q (q (w 0x26b4384872100ca 0x1474087854f0ed2 0x20542d889350ca2 0x16d440c8821101e) (w 0x8ec40f84a50036 0x14c0304049804e 0x7f2029c0270002 0x16a420882b105ca)) (q (w 0x2c640df88470bb6 0x284c4d680530456 0x16d4024847d0ca2 0x20540138001103e) (w 0x8440c8821101e 0x12601e85810036 0x1f4c55a865303e1 0x8411d832b009a)))) (q (q (q (w 0xbac21987dc809b 0x194c0f888290c16 0x8ec15d8565009a 0x43c0008061101e) (w 0x1e0c3b486dd1032 0x1dec40a89350f2a 0x8400d803d0ce2 0x178434a4001804e)) (q (w 0xadc4c0850b028e 0x11d438d80fd0fba 0x194c41487f505d6 0x1e0c3ca80010456) (w 0x24d408786dd0ed2 0x20844078815004e 0x16c00d80211032 0x1ca2024c0490a8e))) (q (q (w 0x10c3288839135a 0x9c4b7803d0002 0x1243d9840b1b72 0x600d80211032) (w 0x228200dc0a5038d 0x8644b87fd0f4a 0x1e9a013c2c30001 0x33b44e78ac70c5e)) (q (w 0xf5436e876903c6 0x265c1d585a50002 0x78410d85d30baa 0xf600081410ad6) (w 0x38411285a51b59 0xb6c17082e30402 0x2a22024c0010282 0x1da41a685ff0302))))) (q (q (q (q (w 0x411283d50092 0x79c2ea81630756 0x7840a6821b0ba6 0x401e81410ad6) (w 0xeac2b58276807b 0x17ac32640498002 0x148c6bf89ab08c2 0x407083071652)) (q (w 0x124c0088498809b 0x1c54278857f093a 0x2cb41c282e305ba 0x26ac57c83af008e) (w 0x8940bf40478002 0xb8c1808dad02d6 0x3672029c0010396 0x17413a864d09e2))) (q (q (w 0x11c029800105ba 0xf5439d89ab0bd6 0x89442d40478002 0x96410381cd0356) (w 0x14ec3ad405380ae 0x21a4435809d012a 0x1b6c08b86ad105a 0x31c029805d01ba)) (q (w 0x6d41ed83d5008e 0x11e01e8415128e 0x2c8c30b8379144d 0x1dcc3cc83bd0146) (w 0x230c4e788f1140e 0x218c40f88c1117a 0x1e0c3b483db008e 0x19443ae892f07aa)))) (q (q (q (w 0x141a023c03d082a 0x14e59e83e70192 0xb4c29b819f1679 0x305a032c89d1386) (w 0x2ca42918d7f0b8a 0x407083070b56 0x90432584ec80e7 0x43b381190726)) (q (w 0x316c2b3806480ef 0x10bc6c280770ae2 0xf5439d86dd1466 0x1ab203bc6710ef6) (w 0x442e8819091a 0x211c1ee884c8117 0x22c3d38407093a 0x24bc2cf896502da))) (q (q (w 0x258402e408d8ca2 0x24bc4b2808d0116 0x231c032408b8ca2 0xb5c04588691076) (w 0x1cec36e8077018e 0x1cc14a81b507aa 0xbdc05c40658002 0x28c2c486190c2e)) (q (w 0x1dcc01882d30f32 0x20dc4e788f1140e 0x19443188c1117a 0x11c0c98073052a) (w 0xf543c187690dba 0x18e4328875d125e 0x1340394047807a 0x11e01e80470b4a))))))) (q (q (q (q (q (q (w 0x1ee44b280af01a1 0xaa404a886910d6 0xf5436e8219139e 0x1362d28651125e) (w 0xccc283882d15e1 0xf5406982a90562 0x33b459e81b3080e 0xa5410c89cf00cb)) (q (w 0x11c4cb85a5009a 0xf543b4873b0dba 0x2ac2023c001007a 0x21ac46b8cc30552) (w 0x14a039c3d50f06 0x15d44368829107e 0xdfc3b687671646 0xf5439d85670106))) (q (q (w 0x1d744978415128e 0x2272029c0d30ca2 0x14e02988d50c0a 0x2023c0470ca9) (w 0xdfc4144077975e 0x22e2b388d48107 0x2046c2550001 0x73c000409585fe)) (q (w 0x28e0a08000813b 0x2058c0e10001 0xb6c00040b985ae 0x30e16f8000817f) (w 0x2062c2dd0001 0xb8400040c9860e 0x3660e5800081a3 0x206dc3030001)))) (q (q (q (w 0x1e5c00040e185aa 0x3e601381c481ef 0x207dc2d90001 0x65400040fd831e) (w 0x4b652d80008257 0x1bd20a0c34d0001 0x6bc0004147804e 0x54e01382fc8293)) (q (w 0x20b0c1b90001 0x2f5c00040cb8196 0x5e60e8800082e3 0x20bfc1db0001) (w 0x107c000418f8812 0x67e0f08000832b 0x20d5c1fb0001 0x30ec00041338266))) (q (q (w 0x18e0318000835f 0x20dbc21b0001 0x87c00040398072 0x6f611080008373) (w 0x20dfc2230001 0x49400041c1925a 0x7162158000824b 0x2090c1210001)) (q (w 0x59400041cb863e 0x2d601380b482cb 0x2073c0e70001 0x9c0164001891a) (w 0xb641587b8804f 0x1ec03e8c5b0c21 0x181444f407b8136 0x84a03ec8d71016))))) (q (q (q (q (w 0x1e9c010409b8302 0xe402b81108043 0x159c4798336839b 0x9040a08611057a) (w 0x664055842f053a 0x53406c8b251466 0x3aa0e7c6710ef6 0x24405286ad1926)) (q (w 0x31c05c8199053e 0x53431c8193039e 0x10bc587819281d7 0x2c9451981cf0332) (w 0x35120e7c6710ef6 0xa54010807d1aea 0x73c05c80b10332 0x861ea879501d6))) (q (q (w 0x66412080b90231 0x6d45038961114a 0x194449788c31182 0xf40e68021112e) (w 0x76414e4021808e 0x30c59282e30156 0x14408b87c680fb 0x5cc20a89470076)) (q (w 0xa8410b817280a3 0x53403e80c700a2 0xf40238021039a 0x25840e6847a8043) (w 0x8ec328892f08fa 0xf402380210066 0xf64e783848043 0x11e02e84a51849)))) (q (q (q (w 0x2352028c0a101a9 0x221203ec615195e 0x67a06ac18b05c6 0x3ae2b5817f0c92) (w 0x5fe02b8ddd0439 0x302a0cfc02101d6 0x1741398321093a 0xb8c062836f04ae)) (q (w 0x216c1078dad0542 0x105428e87210dce 0x5f420b8351044a 0x73e01080eb033e) (w 0x169406482610249 0x5f464d81cf023a 0x5f601080eb033e 0x5f406180c90099))) (q (q (w 0x1944b1404d81d6 0xb8c064803d065e 0x1da439d84150dce 0x14406e406587aa) (w 0x5a2028c05d078e 0x904028813b120e 0x840268065018a 0x33b4203833280a3)) (q (w 0x144112820f139e 0x13420a83d50dce 0xcc6c4851480a3 0x6d4028847d08f6) (w 0x13407e86510eba 0x13603b80210ad6 0x1464b2897d10d1 0x21b2026c04d0ca9)))))) (q (q (q (q (q (w 0x2352032c86906fe 0xf142eb850f1b12 0x2cf406985bd0956 0x1cec08d81130f4e) (w 0x1dec328875d07aa 0xc40a940dd8ce2 0x55c2eb85db10da 0x14c12780dd04be)) (q (w 0x6942ba84150dce 0xb8c061405380e6 0x1fdc07b80ce81bb 0x2784416886510c2) (w 0x1b9c17180c905a6 0x9ac53d40cf882a 0xf40e985b30062 0x10544a386e710c6))) (q (q (w 0x3ae0d98898807b 0x28c4e1822502fd 0x316c066811681ef 0x10544a3881310d2) (w 0x31c07b8651125e 0x33602680210146 0xd44190834f0e9d 0x31c0108057082e)) (q (w 0x8ec051851d0e42 0x1a2066c04d019a 0x5426e823709e2 0x6c41c382731af6) (w 0x5e405f8171044a 0x33c3b4872d0356 0x172c2ea83d50a3a 0x15ac0db85d30726)))) (q (q (q (w 0x5ec6ee4015818e 0x54034c18b0362 0x56066804d0042 0x145400e80a10769) (w 0x8ec25280610476 0x217200ac021002a 0x7643488611b12 0x1bcc30984f10c99)) (q (w 0x1e0c2fa85f70c66 0x270c15485d507aa 0x18e40c981a5003a 0x6d405180e100a6) (w 0x84328875d009a 0x241c0b94053802a 0x1fec08b805d0076 0x14743968415128e))) (q (q (w 0x3344e18812819b 0x14c063818b044a 0x13400a856b01fa 0x228c44a40538042) (w 0x15ac21b80fd019f 0x1474390804701c3 0x1411d8651125e 0x56010801500a6)) (q (w 0x105435689470109 0x13440f8863018e 0x4b405d4047802a 0x9e2026c0a30372) (w 0x105c3cc8013093a 0x26c6828089009a 0x273c05781610032 0x4740a185a512de))))) (q (q (q (q (w 0x8400a88c1008e 0x11e2b580fc8027 0x1dcc117803d0169 0x1e0c3ae820f03a6) (w 0x273c2d986e7128e 0x33ec20a83d50ca2 0x11c44b88b11186 0x2304071881e807b)) (q (w 0x225c4588837117a 0x207c009803d0476 0xb2009c021002a 0x105a00ac5910142) (w 0x16cc05a402d86de 0x2572017c567005e 0x734009403d9ab2 0x842b580fd009b))) (q (q (w 0x127412081a880a7 0x159c2cf80ab0332 0x225445b88a30f4e 0x19c43bd8651125e) (w 0x22605589da810b 0x224c02cc4a500b1 0x3dc1cb802e81ef 0x8c459183510112)) (q (w 0x1c2c20a89470ace 0x19443ae892f0a3a 0xbe1ea876901d6 0x2cf420384a50229) (w 0xbc44e8337072e 0x1474385873b01a6 0x2141ea876901d6 0x206c1208198805f)))) (q (q (q (w 0x20645028961004e 0x64c042802f104a 0x9e328892f0c72 0xbc44f8d331679) (w 0xf5439d802701de 0xcc4b0847a804f 0x24bc013823b08fa 0x14c00980210ca2)) (q (w 0x74c05a4013809a 0x225c071823b0b66 0x22c44618a0719f6 0x207c46088bd106e) (w 0x19444a3875d0026 0x84029804d082a 0x864df81ec8027 0x1cc2df875b1bd9))) (q (q (w 0xe4c32986510eba 0x15c03b82b9036a 0x22a013c0130092 0x314120811914c2) (w 0x1b74039824f05c6 0x194c338877b07aa 0x6d40518a33085e 0x9e009802700ee)) (q (w 0x6da00ac0150fa1 0x4a017c56b0ca6 0x20c41340498ca6 0xdfc45c404d904a) (w 0x12a2029c8b71176 0x21b2041c05d0132 0xf243e889c3071a 0xd441b7805d0106)))))))) (q (q (q (q (q (q (q (w 0x15c0bf8417044a 0xbc28e87210e5a 0x20e0248013004e 0x1cc0d28d891bd9) (w 0x1d740da803d00a6 0x2092042c02f0ca2 0x20c042408b9b16 0x9e00980270092)) (q (w 0x93a041cddd0361 0xf5436e807301ba 0x4c01780270ca6 0x21b417d8330804f) (w 0x21aa042c0670fee 0x37c24b406580ca 0x1e4402e84b906de 0x1a4435680910db6))) (q (q (w 0x19402680998a3a 0x31c00980570ca6 0x15e05181b5004e 0x1b6c01d802d00b9) (w 0x147434880c7022e 0x1340da80a300ca 0x6d401380570092 0xdfc3e5402d8146)) (q (w 0x23a02bc46b0f9a 0x12e402b8019029e 0x1ab435980910f22 0x17428e8691022e) (w 0x19401e804d0db6 0x15e28e86910ca6 0x6d406380130162 0x23e051802d004e)))) (q (q (q (w 0x14200ec01d10d5 0xf403985dd0002 0x1054368865300a6 0x7428e872d125e) (w 0x1d7404580c70d5a 0x2e4016808f0ca2 0x9c00981b50146 0x62c02486808003)) (q (w 0x2594435401d8ad6 0x5cc04c816d10d2 0x147434881170076 0x35e2016c651125e) (w 0x1da401688250b3e 0x4c0c5822507aa 0x9c000801d018e 0xb8c169402d8092))) (q (q (w 0x23e125886a80a3 0x21a028c2e300a2 0x23c07880ed1366 0x3e433d81dd03be) (w 0x15c0aa80290cae 0x1ec028817104b6 0x31c00981170d5a 0x1a441ea86870dba)) (q (w 0xb4338877b0a3a 0x12414a8001003a 0x12401080270162 0x4a00ec3d50f06) (w 0x13ec64c402d805e 0x1ccc42784e11012 0x199c40e8a050b3e 0x208441288271052))))) (q (q (q (q (w 0x1a444978653022e 0x147432887830f2a 0x20c01d83db07aa 0x9c0638013005a) (w 0x332017c01d0002 0x401380c7008e 0x124010801d005e 0xc3a000c3d50f06)) (q (w 0x1c095401d870e 0x60409f40038006 0x36c0a48cd70176 0x1e08e809501e6) (w 0x1b401280110389 0x13409088568023 0x6d403b40258476 0x10543688011004a))) (q (q (w 0x46030854d00e6 0x2594141815f0f9d 0x2bc3f9877506fe 0x1dec2448351082e) (w 0x28421b8721125e 0x14c28e86510ce2 0x18411d8073009a 0x194c0088027836a)) (q (w 0xbe0098001005a 0x1dec023c46d00bd 0x105433882410da2 0x8ec008802f01a2) (w 0x4c000865300c2 0x13941164011805a 0x4d409c81eb0336 0xbe009854d0162)))) (q (q (q (w 0x44017802700d1 0x4c0008653005a 0x40028b248023 0x2352013c02d0022) (w 0x14c6c4802f86a6 0x22c3298073007a 0x1d74000823b0026 0x9c01680110ca2)) (q (w 0x344120804680a3 0x8ec0138051036a 0x1054368800100c2 0x9e01686710ef6) (w 0xa5409c812300c5 0xf9444e40478162 0x32ac42680550e92 0x336c329816d00e6))) (q (q (w 0xd5c57d82a90076 0x11c68180e10142 0x1b444978027018e 0x147420a86510e5a) (w 0x18411d80050026 0x601680110002 0x4641280630101 0x9e41283891031)) (q (w 0xf45c7802f11a5 0x150c4eb402f80a6 0x353c6838c4d18e2 0x15e0e6800080a3) (w 0x904308807d0d41 0x194c5198199085e 0x4338877b0026 0xadc00d884280bf)))))) (q (q (q (q (q (w 0x30c17183850542 0x15c02f8b248037 0xfc1c2405f805a 0x23401a81c6807f) (w 0x53409d81990156 0xa6a01ac05f0002 0x65c117805104b6 0xfc1c28dad025e)) (q (w 0x147434880d903a6 0xf4328875d0a26 0x18e17181b500a6 0x101464b80e30981) (w 0x434083812709be 0x1c8411d802f086e 0x1d74289851d0e5a 0x304029803d0ca2))) (q (q (w 0x18c017c6710ef6 0x19c43bd80c1036a 0x8ec0a6803e80c7 0x31417180630872) (w 0x1c84348803d00a6 0x40da851d0e5a 0x18e0a887c0807f 0x106020840b024d)) (q (w 0x14c11d8439005d 0x1cb43908691007a 0xfc013402f8a3a 0x15c02f8049006a) (w 0x26c031403f805a 0x10401f82410282 0x9c01e86710ef6 0x6d406c8049006a)))) (q (q (q (w 0x17c000802d00ae 0x6e002801a806b 0xf60c081890281 0x18c01e814d02c5) (w 0x3441208d730082 0x1dec024801b004e 0x151c02f80350ce2 0x401680570026)) (q (w 0x1ab4048829e8037 0x2e4063814d008e 0x6d4024804d0036 0x2013c02d0002) (w 0xd600d80b90332 0x1ab4048814d053d 0x9c01a8057005e 0x2e40da80c7009a))) (q (q (w 0x12401680010036 0x9c06a80be804f 0xd600d8047005f 0x1440c6801f027d) (w 0x4079809501b6 0x2fc00d811d005a 0xbc0088123052a 0x9c009803500ae)) (q (w 0x1d741ea87690092 0x5ca008c02d0ca2 0x147434881170076 0x7e33384508027) (w 0x9c063814d0025 0x44120801f0036 0x6000802d0092 0x3845be8a61192d))))) (q (q (q (q (w 0x8ec02380cf1ae6 0x90402b8001000a 0x1cb4497877b0022 0x31c28e86510ce2) (w 0x6024802d0036 0x272421b80a106ad 0x1c8402e83210e9e 0x7dc00040118a3a)) (q (w 0x6e05180138ada 0x273a00fc46910c5 0x6c03b40278ca6 0x45c01d8016805b) (w 0x147435686910122 0x6c0ff8000802f 0x6bc0d0823e805f 0x5cc00781bd0316))) (q (q (w 0xd6000801b02b2 0x5c200ec1f30039 0xd400e803f870e 0x4058818b037a) (w 0xfa00ec01b005a 0xb8c00a40358192 0x2074333861e802b 0x5405f8241002e)) (q (w 0x3c09d805d006a 0xc0c581730076 0x740de815901ca 0x6c01680c70002) (w 0x1c0b840138026 0x6f40dc8003070e 0x405880fd0316 0xc0de81388007)))) (q (q (q (w 0x4c00d802d0002 0x15b40fb4003805e 0x188a001c0010006 0x5dc0dd83b1030a) (w 0x7cc0a48216800f 0x4ac05181630186 0xc0bb80070ada 0x167422b40138002)) (q (w 0xa844b78a890b32 0x4cc14e800b001e 0x89401e81b10026 0x28c0958163037e) (w 0xc00381770ada 0x32c469c40018002 0xe43688d511ae 0x3246e98a0b0001))) (q (q (w 0x1244000400785c6 0xaa403f88688017 0x8ac004836500ea 0x19444d683d50ed2) (w 0x1c12b80c4801f 0x8344a7833c800f 0x26b4030822b10aa 0x15ac18886510016)) (q (w 0x213c26340138002 0x11430a87050eb2 0x83451d866502ba 0x215417c82f500ea) (w 0x282c004800f0456 0x19444d683d50ed2 0x3e01b849107b6 0x20946e38109034d))))))) (q (q (q (q (q (q (w 0x2154106894f1476 0x8ec32889ad0456 0x295c00280c100c2 0x3c00ac001081e) (w 0x2740b581910026 0x3e0da80010b62 0xa00bc67d00c9 0x24bc0398065004a)) (q (w 0x5c33886690ca2 0x1c0da800f0002 0x406e8a0a800f 0x9c0e4400f800e) (w 0x1840008131012e 0x20944df81c8802f 0x1b744d68669002e 0x41ea86510ce2))) (q (q (w 0x194c478401780c2 0x409880971a72 0x6c6ef88248037 0x184328892f002e) (w 0x3ea00dc001001e 0xfc200ec56b08fe 0x1ccc11388b709fa 0x273463a80b70552)) (q (w 0x23c41158075081e 0x1da400085d71ad6 0x90a012c13107aa 0x9402a889d0552) (w 0x1cc00185d7152e 0x2403a8021003a 0x3c11d80610456 0x1da43c189ad125e)))) (q (q (q (w 0x1c00d83d50ca2 0x1aac0a340038002 0x6d4068400783ba 0x324037400f8482) (w 0x760da81c08037 0x2152010c67d0001 0x282c4ab82a5000e 0x18e402740078456)) (q (w 0x1baa012c865105a 0x6d41c988550b66 0x21b40e08b8905f2 0x117c47c8861004a) (w 0xec0228b111586 0x204c505810312ae 0x84416886510d2 0xc12d856b0b62))) (q (q (w 0x26b41ea87690dba 0x1d9a012c0010ca2 0x8241a883fd1092 0x24bc4b28b230f52) (w 0x2c44013c03b0ca2 0x316c43581030456 0x20b443288691026 0x9600080250cfa)) (q (w 0x832016c1750ef9 0xb2017c651135a 0x117c588401d803a 0x5201ac0010076) (w 0xc0e081b50026 0x16c400b4013804a 0x1da009c0250026 0x34ac14a80e70386))))) (q (q (q (q (w 0x4c41287f30246 0x40018025023a 0x9400e80608027 0x8ac00980010006) (w 0x16e45c440038002 0xc4447c886310c2 0xec5888ac3010a 0x204c43681030456)) (q (w 0x1b74010882d10ca 0x46c783d50e5a 0x4e00180c70ad6 0xc415182870e4d) (w 0x231c4ab873d0456 0x4dc00340179076 0x18e42d8807e800f 0x44348865105a))) (q (q (w 0x35a009c0210026 0x7669c86ef0b42 0x7200bc0170001 0x232c003401d82ea) (w 0x5c0ba8009003a 0x1f9c08b807b008a 0xf5436e80c70d5a 0x105436889470d7e)) (q (w 0x4338877b0ea6 0xd2410289c2800f 0x105435f83d902ea 0x1c412882702ea) (w 0x1e00980010006 0x21a462d822b004d 0x45c3f3885d10d6 0x10544a38003018e)))) (q (q (q (w 0x1c40980130002 0x21944168102800f 0x141a009c8130002 0x104c02c816716ca) (w 0x194c43183151b3a 0x21944168639056a 0xd9450582630456 0x8400940178002)) (q (w 0x14744cc80168027 0x123c02e80130076 0x8408f88130016 0x2c43fb4013800e) (w 0x204c0818b05006a 0x10543738865105a 0x6b426c40178002 0xdf4206858f093e))) (q (q (w 0x21bc27b8533086e 0x2194409801710c2 0x17428e872d07b6 0x47c003800b091e) (w 0x16c4009802110da 0x19c58287f6802f 0x1b9c00b8863003b 0x844368001082a)) (q (w 0x21446ce40178026 0x282c6b584130b52 0x1da428e8999152e 0x20b443185d707aa) (w 0x47c247805d10ca 0x5c00e886b10da 0x21b400084150dce 0x84003800b0026)))))) (q (q (q (q (q (w 0xadc57387de800f 0x94c191400b8542 0x2c009c04b082a 0x4005c22b06ca) (w 0x8ac0094017800e 0xa845738dcc803b 0x4003801706ca 0x1d4027889c8043)) (q (w 0x1afc3b480130012 0xf541b28a0b0456 0x1c2d88001082a 0x63a012c6390042) (w 0x138c04481cb0306 0xa840098a4b0f1a 0x41b28a0b0456 0x68a009c007004a))) (q (q (w 0xf543b4822b00ea 0xad4345815c804f 0x323448a85df0bc2 0x224c5468c770d8a) (w 0x227444c88a10456 0x1da43c18009004e 0x10541ea86e70d7e 0x840008013004a)) (q (w 0x843d488248027 0x4c2da80010456 0xc60098771004b 0x175424e830d1b85) (w 0x31dc48a814b07fa 0x1e0c3338dcd0f52 0xf541b287f10ed2 0x207c01888290b36)))) (q (q (q (w 0x4c412822b004a 0x4e00080210ad6 0x29400c85570b11 0x10c2b389650b3e) (w 0x40c44e8dbd0076 0x1d4c07580090346 0x19c407f86bf0ed2 0x2c0c9841507aa)) (q (w 0x18e40098001000e 0x1e6c15a88508017 0x227c1b28a0b01a6 0x20c44508897151a) (w 0x4003801d1132 0x3562005c00b0026 0x9c44e8c770ca6 0xf5435f87690012))) (q (q (w 0x4c0008017082a 0x2a4049400b8016 0x2c8c3d4881b07ca 0xd943a98dcd0cba) (w 0x20942b384150ce2 0x2064413822b0042 0x1c00080130016 0x15cc2ba8d6a8017)) (q (w 0x444006878c8027 0x41b282a10072 0x6a003c0070016 0x10042be400b8162) (w 0xd5c1cc84a10aaa 0x10dc1da84390096 0x1a4445d88a1107e 0x3628e872d0e42))))) (q (q (q (q (w 0x169200bc1a71129 0x1408e86530016 0x4840fe400b800e 0x171c0c3816a8033) (w 0x2541a8825701a2 0x32c092835702ca 0x19540e28519085e 0x47400582950162)) (q (w 0x48c11d80610142 0x7740a9401b800e 0x76122816f005e 0x7c66d822b0ba2) (w 0x18e432989cf1a36 0x1b9c091813100c2 0x105435f80090da2 0x8ec1ea87690026))) (q (q (w 0x62012c6550043 0x8ec000822b0552 0x1d1c06384150da2 0x284000851d0d22) (w 0x1b0c1f840198476 0x18cc250824502de 0x22542f18cdb109e 0x64676822b151a)) (q (w 0x240098021001a 0x1b443b4878301ea 0x10541ea86710d7e 0x8ec03080a10036) (w 0x2c9200dc001000e 0x6c00282950162 0xfc2010c0070246 0x8ac44a8d59109e)))) (q (q (q (w 0x185466d816f0032 0x94329800d0552 0x1da400480130042 0x10541ea86bf0da2) (w 0x18405080010036 0x1362009c0070476 0x15545b08481077e 0x6e05882948033)) (q (w 0x12c65c8ced19b5 0x28420a8afb0da2 0x4003823b00c2 0x4e0098003018e) (w 0x10a4305856503c9 0xfaa010c58d151a 0xff401080258096 0x12141a8849d061a))) (q (q (w 0x714217811d06ae 0x1c2c28c80cb0726 0x19c43bd851d0e42 0x29342b140218476) (w 0x1408e83eb07fa 0x3c35040278726 0x9c1158a8d005e 0x14743858021021a)) (q (w 0x71428c842f0196 0x48c00d8655052a 0x3e00080070016 0x187c1ca84590179) (w 0x31c12084df0f3e 0x18e406480c3017e 0x195421b851d0e5a 0x8ac01781b5021e))))))))) (q (q (q (q (q (q (w 0x169423d85151a36 0x8ec338877b0182 0x6e0918131000a 0x1fb2010c0a7000d) (w 0x8ec0028adb06a6 0x6d423f80be804f 0x187c01785650482 0x18541158809004e)) (q (w 0xf543c1827b0fc6 0x294a013c1290476 0x137c52882a10942 0x244083816d053a) (w 0x10dc21c810f00e2 0x1a4445d822b001a 0x1e0c28e872d0e42 0x105435f800907aa))) (q (q (w 0x8ec338877b0182 0x9040ce400d800a 0x2941cf829f0aca 0x1afc115807102da) (w 0x8ec338877b082a 0x130422984d88063 0xed41ab83790032 0x10dc28e872d0e16)) (q (w 0x194c01880268033 0x4c000800f0036 0xec414b4027800e 0x182c0b682410aca) (w 0x2a3403884371082 0x14013822b112a 0x19c43bd84150d7e 0x3c00d86530476)))) (q (q (q (w 0x6e00380130002 0x12c0868109002d 0x19c43bd80c10036 0x8ec0028001001e) (w 0x2dfa007c581000e 0x2c4025839b0726 0x1401985a508f6 0x946ca40178476)) (q (w 0x4041fe819515ea 0xe4c22e8463061a 0x71428c8b7f088a 0x147438580210162) (w 0x1c002811d002e 0x5e000800f0026 0xcc23d80e30a29 0x8ec338877b0182))) (q (q (w 0x2e4463b401b800a 0x1445b88a31a1a 0x137a012c56b0476 0x6408781070982) (w 0x10e41cc800d01c6 0x12c3298025086e 0x1cb4390870b0d22 0x1d4c1ea87690a3a)) (q (w 0x14338877b0182 0x105435f80090036 0x4c00780170476 0x2282006c001000e) (w 0x22743298a8d0216 0x24060801b001a 0x1da43c187950ef6 0x10541ea86710d7e))))) (q (q (q (q (w 0x1c11d8005002e 0x1952006c001001e 0xdc40f2400f8016 0xeac2b68445068a) (w 0x840e285190196 0x3c0068007000a 0x2c401c8002801f 0x1c002800f0042)) (q (w 0xec035400f801a 0x14743968afb09be 0x1744084801c8027 0xaa4009801f19b6) (w 0x129400480c10456 0x1afc368877b06a2 0x19c400883b50dce 0x16940748005082a))) (q (q (w 0x1840508515086e 0x1f643ce40178476 0x2984115884f048a 0xde425284a10c2a) (w 0x28400883b5002e 0x25bc02d83db00c2 0xf543b48515086e 0x30420a86bf0012)) (q (w 0x1411d86710ef6 0x3c003800103f2 0x10940ad4009801a 0x8ac01740119606) (w 0x184412080d1036a 0x5e338877b0aca 0x42400b8a990045 0xd5c1a88013018e)))) (q (q (q (w 0x2840008011086e 0x34007823b00c2 0x32004c009000e 0x2400380050072) (w 0x4608286e28013 0x2bec10482a919b5 0xc00a80a1018e 0x2420a86d100c2)) (q (w 0x1c007823b0002 0x1c00680050072 0xf9c03c8b7c800b 0x15643aa802b0986) (w 0x1c8439686bf0b3a 0x211c087854f0e16 0x207428e8415076a 0x8ec25286550016))) (q (q (w 0x8ac410880f000e 0x207c2da88190002 0x103434e4009800a 0x2ff40f486f90bfe) (w 0x9ac00584cd02a6 0x294c2d485a71052 0x331c2e885a30c6a 0x20844078061137e)) (q (w 0x1474390822b027a 0x1e0c3b484150dce 0x12941ed800107aa 0x1440f80070476) (w 0x1c2c0800903f2 0x207c2da81ee8013 0x240008005000e 0x152c04f87448017)))))) (q (q (q (w 0xa440e84db015a 0x1aec01680c70162 0x169440780610006 0x1c84115881f028a) (w 0x8ec000851d0e5a 0x140048825000e 0x2c0fc800b07b6 0x373455b4003800e)) (q (w 0xefc05940098fa6 0x1b0c332869f0f3a 0xbe425384a10b52 0x17442d1863305ea) (w 0x2b9c4df400b8456 0x199c004800b0542 0x208440786531052 0x1da420a86e70006))) (q (q (w 0x400283d50f06 0x7b2000c0070476 0x194c41486670022 0x1e0c3ca8001104a) (w 0x1c11d83d50ed2 0xc0028821101e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h60 h61 h67 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501412 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3951,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1129,(R u56 Z2014 56),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4064,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,Z2185,Z3439⟩,⟨Z720,Z1533,Z2341,Z3663⟩,⟨Z950,(R u34 Z1813 34),Z2594,Z3854⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z3973 u79 79),(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R Z1180 u95 95) u119 119),Z2042,(R u60 Z2978 60)⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,Z1394,(R u60 Z2226 60),Z3496⟩,⟨Z779,(R u63 Z1572 63),Z2364,Z3722⟩,⟨(R u82 Z997 82),Z1875,(R u56 Z2653 56),Z3880⟩⟩,⟨⟨⟨Z309,Z4017,Z309,Z309⟩,Z1235,Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z615,Z4135,Z615,Z615⟩,(R (R Z1446 u96 96) u124 124),(R Z2270 u124 124),Z3553⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R u63 Z2399 63),Z3762⟩,⟨Z1039,(R u34 Z1917 34),(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z383,Z4040,Z383,Z383⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3325⟩,⟨Z654,(R (R Z1499 u95 95) u125 125),Z2307,Z3616⟩,⟨(R u82 Z907 82),Z1777,(R u128 Z2481 128),Z3810⟩,⟨(R u18 Z1083 18),Z1962,(R u56 Z2768 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3955,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1141,Z2020,(R u57 Z2932 57)⟩,⟨⟨Z497,Z4085,Z497,Z497⟩,(R Z1363 u59 59),(R Z2196 u59 59),Z3456⟩,⟨Z726,Z1545,Z2345,Z3684⟩,⟨(R u67 Z960 67),(R u98 Z1836 98),(R (R Z2615 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3980 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),Z2055,(R u60 Z3085 60)⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,(R u60 (R u32 Z1401 32) 60),(R u60 Z2233 60),Z3506⟩,⟨(R u32 Z783 32),(R u32 Z1620 32),Z2369,Z3735⟩,⟨(R u82 Z1008 82),Z1886,(R u60 (R u56 Z2665 56) 60),Z3884⟩⟩,⟨⟨⟨Z316,Z4023,Z316,Z316⟩,(R u57 Z1242 57),(R (R (R Z2116 u73 73) u97 97) u121 121),(R u128 Z3218 128)⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1455,Z2276,Z3572⟩,⟨Z814,(R u98 Z1739 98),Z2446,Z3771⟩,⟨Z1048,(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨Z399,Z4044,Z399,Z399⟩,(R u18 Z1305 18),(R u98 Z2158 98),Z3333⟩,⟨Z671,(R u32 Z1503 32),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨(R u82 Z914 82),(R u67 Z1781 67),Z2511,Z3826⟩,⟨(R u18 Z1094 18),(R Z1979 u55 55),Z2789,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z3963 u79 79),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1156,(R u56 Z2027 56),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,Z1375,Z2211,Z3465⟩,⟨Z733,(R u63 (R u32 Z1557 32) 63),Z2355,Z3696⟩,⟨Z970,Z1850,Z2636,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3993,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2065,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,(R u60 (R u32 Z1407 32) 60),Z2245,Z3524⟩,⟨(R u32 Z787 32),(R (R u32 Z1630 32) u64 64),Z2375,Z3742⟩,⟨(R u82 Z1012 82),(R (R Z1903 u69 69) u97 97),Z2700,Z3896⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4027,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u57 Z1254 57),(R u34 Z2126 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,(R Z1471 u61 61),Z2283,Z3579⟩,⟨(R (R Z826 u79 79) u96 96),Z1746,(R Z2458 u64 64),Z3786⟩,⟨Z1064,(R u98 Z1943 98),(R Z2751 u125 125),Z3918⟩⟩,⟨⟨⟨Z403,Z4053,Z403,Z403⟩,(R u82 Z1319 82),Z2170,Z3341⟩,⟨Z695,Z1510,Z2329,Z3637⟩,⟨Z924,(R u67 Z1791 67),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u82 Z1109 82),Z1985,(R Z2805 u120 120),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z3969 u79 79),(R u67 Z172 67),(R u67 Z172 67)⟩,(R Z1176 u95 95),(R u56 Z2031 56),(R u60 (R u57 Z2969 57) 60)⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z749,(R u63 Z1566 63),Z2359,Z3706⟩,⟨(R u18 Z982 18),Z1867,(R (R Z2645 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4002,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1230 u96 96) u120 120),Z2077,Z3177⟩,⟨⟨Z607,Z4128,Z607,Z607⟩,(R u60 Z1414 60),Z2256,Z3539⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1666 1) 34),(R u63 Z2392 63),Z3756⟩,⟨Z1027,(R u34 Z1910 34),Z2719,Z3901⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4034,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),(R u34 Z2134 34),Z3318⟩,⟨Z633,(R Z1494 u95 95),(R Z2297 u61 61),Z3602⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,(R u128 Z2473 128),Z3803⟩,⟨Z1076,Z1955,(R u56 Z2756 56),Z3923⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2175,Z3397⟩,⟨Z715,(R u32 Z1515 32),Z2333,Z3644⟩,⟨(R Z940 u3 3),(R u34 Z1801 34),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨(R u82 Z1119 82),(R (R Z2009 u111 111) u119 119),(R u56 Z2878 56),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3952,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1130,Z2016,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z426 1),Z4079,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R Z2191 u59 59),Z3445⟩,⟨Z721,Z1534,Z2342,Z3665⟩,⟨(R u67 Z951 67),(R u98 Z1826 98),Z2597,Z3858⟩⟩,⟨⟨⟨Z184,(R Z3974 u79 79),Z184,Z184⟩,(R (R Z1181 u95 95) u119 119),Z2044,(R u60 Z2981 60)⟩,⟨⟨(R Z536 u3 3),Z4114,(R Z536 u3 3),(R Z536 u3 3)⟩,(R u32 Z1395 32),Z2228,Z3498⟩,⟨(R u32 Z780 32),(R u63 Z1573 63),Z2365,Z3724⟩,⟨(R u82 Z998 82),Z1877,(R u60 Z2655 60),Z3881⟩⟩,⟨⟨⟨Z310,Z4018,Z310,Z310⟩,Z1236,(R (R Z2112 u73 73) u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z616,Z4136,Z616,Z616⟩,Z1447,(R Z2272 u124 124),Z3559⟩,⟨(R u32 Z796 32),(R u98 Z1735 98),(R u63 Z2401 63),Z3763⟩,⟨Z1043,(R u34 Z1918 34),Z2732,Z3908⟩⟩,⟨⟨⟨Z391,Z4041,Z391,Z391⟩,(R u18 Z1299 18),(R u98 Z2152 98),Z3327⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1500,Z2309,Z3617⟩,⟨(R u82 Z909 82),Z1778,(R Z2483 u111 111),Z3813⟩,⟨(R u18 Z1087 18),Z1963,Z2778,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3956,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R Z1151 u55 55),(R u56 Z2021 56),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,(R Z1364 u59 59),Z2198,Z3460⟩,⟨Z728,Z1546,Z2348,Z3686⟩,⟨Z961,(R u98 Z1837 98),(R (R Z2616 u55 55) u59 59),Z3862⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3981,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2060 u120 120),(R u60 Z3086 60)⟩,⟨⟨(R u67 Z558 67),Z4118,(R u67 Z558 67),(R u67 Z558 67)⟩,(R u60 Z1403 60),(R u60 Z2235 60),Z3517⟩,⟨Z784,(R u32 Z1623 32),Z2370,Z3737⟩,⟨(R u82 Z1009 82),Z1892,(R (R Z2694 u120 120) u124 124),Z3885⟩⟩,⟨⟨⟨Z320,Z4024,Z320,Z320⟩,Z1247,Z2117,(R u128 Z3219 128)⟩,⟨⟨Z620,Z4143,Z620,Z620⟩,Z1464,Z2277,Z3574⟩,⟨Z816,(R u98 Z1740 98),Z2448,Z3773⟩,⟨Z1051,(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z400,Z4045,Z400,Z400⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3335⟩,⟨Z690,(R u32 Z1504 32),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u67 Z1782 67),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3827⟩,⟨(R u82 Z1103 82),(R Z1982 u55 55),(R Z2800 u120 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z3964 u79 79),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1158,(R u56 Z2028 56),Z2965⟩,⟨⟨Z513,Z4103,Z513,Z513⟩,Z1381,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z735,(R u63 (R u32 Z1560 32) 63),Z2356,Z3697⟩,⟨(R u18 Z971 18),Z1852,(R (R Z2641 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,(R u56 (R u32 Z1202 32) 56),(R u57 Z2067 57),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,(R u32 Z1411 32),Z2250,Z3525⟩,⟨Z788,(R (R u32 Z1631 32) u64 64),(R u63 Z2385 63),Z3745⟩,⟨Z1021,(R (R Z1904 u69 69) u97 97),Z2706,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4028,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1256,(R u34 Z2128 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z630,Z4153,Z630,Z630⟩,(R Z1473 u61 61),Z2285,Z3589⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,(R Z2459 u64 64),Z3787⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1944 98),(R (R Z2752 u119 119) u125 125),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z404,Z4054,Z404,Z404⟩,(R u82 Z1322 82),Z2171,Z3384⟩,⟨Z703,(R u32 Z1512 32),Z2330,Z3639⟩,⟨Z926,(R u67 Z1792 67),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),(R u56 Z2871 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),(R Z3970 u79 79),(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1177 u95 95) u119 119),Z2033,(R u57 Z2971 57)⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,(R Z1391 u123 123),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z750,(R u63 Z1568 63),Z2361,Z3716⟩,⟨(R u18 Z983 18),Z1868,(R (R Z2646 u119 119) u123 123),Z3876⟩⟩,⟨⟨⟨Z300,Z4005,Z300,Z300⟩,(R (R Z1232 u96 96) u120 120),(R u57 Z2080 57),Z3194⟩,⟨⟨Z612,Z4132,Z612,Z612⟩,Z1423,Z2258,Z3540⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R u63 Z2394 63),Z3758⟩,⟨Z1032,(R u34 Z1911 34),(R (R Z2721 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z353,Z4036,Z353,Z353⟩,Z1288,(R u34 Z2135 34),Z3319⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),(R Z2299 u61 61),Z3613⟩,⟨(R u18 Z890 18),(R Z1768 u3 3),(R u128 Z2475 128),Z3805⟩,⟨(R u18 Z1077 18),Z1958,(R u56 Z2757 56),Z3924⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),Z2177,Z3412⟩,⟨Z716,(R u32 Z1516 32),Z2335,Z3649⟩,⟨(R Z941 u3 3),(R u34 Z1802 34),(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3953,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1132,(R u56 Z2017 56),(R u57 Z2921 57)⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,Z1344,(R Z2193 u59 59),Z3446⟩,⟨Z723,Z1535,Z2343,Z3670⟩,⟨Z952,(R u98 Z1827 98),Z2598,Z3859⟩⟩,⟨⟨⟨Z185,(R Z3975 u79 79),Z185,Z185⟩,Z1182,Z2046,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u67 Z546 67),Z4115,(R u67 Z546 67),(R u67 Z546 67)⟩,(R u32 Z1399 32),(R u60 Z2229 60),Z3500⟩,⟨Z781,(R u32 Z1617 32),Z2367,Z3732⟩,⟨(R u82 Z1000 82),Z1880,(R u60 Z2656 60),Z3882⟩⟩,⟨⟨⟨Z314,Z4020,Z314,Z314⟩,(R u57 Z1239 57),(R (R (R Z2114 u73 73) u97 97) u121 121),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z617,Z4140,Z617,Z617⟩,Z1452,(R Z2274 u124 124),Z3560⟩,⟨(R u32 Z797 32),(R u98 Z1736 98),(R u63 Z2402 63),Z3764⟩,⟨Z1044,(R u34 Z1922 34),Z2736,Z3909⟩⟩,⟨⟨⟨Z392,Z4042,Z392,Z392⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3328⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u32 Z1501 32),Z2311,Z3618⟩,⟨(R u82 Z910 82),(R u67 Z1779 67),Z2488,Z3817⟩,⟨(R u18 Z1088 18),Z1965,Z2787,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3960,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R Z1153 u55 55),(R u56 Z2025 56),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4091,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R Z1366 u59 59),Z2200,Z3462⟩,⟨Z729,(R Z1548 u96 96),Z2351,Z3691⟩,⟨(R u67 Z962 67),(R u98 Z1839 98),(R (R Z2619 u55 55) u59 59),Z3863⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 Z1192 56),(R Z2063 u120 120),(R u60 Z3087 60)⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z4119,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,(R u60 Z1404 60),(R u60 Z2240 60),Z3519⟩,⟨(R u32 Z785 32),(R (R u32 Z1628 32) u64 64),Z2371,Z3739⟩,⟨(R u82 Z1010 82),(R (R Z1900 u69 69) u97 97),(R (R Z2695 u120 120) u124 124),Z3886⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4025,(R Z322 u3 3),(R Z322 u3 3)⟩,(R u57 Z1248 57),(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,(R Z1469 u61 61),Z2278,Z3575⟩,⟨Z818,(R u98 Z1742 98),Z2453,Z3774⟩,⟨Z1053,(R u98 Z1938 98),(R Z2749 u119 119),Z3913⟩⟩,⟨⟨⟨Z401,Z4049,Z401,Z401⟩,Z1311,(R u98 Z2163 98),Z3337⟩,⟨Z692,Z1507,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨Z917,Z1789,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3828⟩,⟨(R u82 Z1107 82),(R Z1983 u55 55),(R Z2801 u120 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z3965 u79 79),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1161,Z2029,(R u60 (R u57 Z2966 57) 60)⟩,⟨⟨Z518,Z4104,Z518,Z518⟩,(R Z1388 u95 95),(R (R Z2219 u111 111) u123 123),Z3473⟩,⟨Z747,(R u63 (R u32 Z1562 32) 63),Z2357,Z3703⟩,⟨(R u18 Z972 18),Z1854,(R (R Z2642 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,Z1211,(R u57 Z2070 57),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨Z594,Z4126,Z594,Z594⟩,(R u60 (R u32 Z1412 32) 60),Z2253,Z3536⟩,⟨(R u32 Z789 32),(R (R u32 Z1632 32) u64 64),(R u63 Z2388 63),Z3746⟩,⟨Z1023,Z1905,Z2707,Z3898⟩⟩,⟨⟨⟨Z336,Z4029,Z336,Z336⟩,Z1262,(R u34 Z2131 34),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,Z1481,Z2287,Z3591⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,(R Z2460 u64 64),Z3789⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1948 98),Z2753,Z3920⟩⟩,⟨⟨⟨Z405,Z4055,Z405,Z405⟩,(R u82 Z1323 82),Z2172,Z3385⟩,⟨Z704,(R u32 Z1513 32),Z2331,Z3641⟩,⟨Z935,Z1799,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u82 Z1114 82),(R Z2006 u111 111),(R u56 Z2872 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),(R Z3971 u79 79),(R u67 Z174 67),(R u67 Z174 67)⟩,(R Z1178 u119 119),Z2039,(R u57 Z2972 57)⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,(R (R Z1392 u95 95) u123 123),Z2223,Z3493⟩,⟨Z777,(R u63 Z1569 63),Z2362,Z3718⟩,⟨(R u18 Z984 18),Z1872,Z2647,Z3877⟩⟩,⟨⟨⟨Z302,Z4007,Z302,Z302⟩,(R (R Z1233 u96 96) u120 120),(R u57 Z2083 57),Z3195⟩,⟨⟨Z613,Z4133,Z613,Z613⟩,Z1428,Z2262,Z3542⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1669 1) 34),(R u63 Z2396 63),Z3759⟩,⟨Z1037,(R u34 Z1912 34),(R (R Z2722 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z362,Z4038,Z362,Z362⟩,(R u18 Z1290 18),(R u98 Z2145 98),Z3321⟩,⟨Z640,(R (R Z1496 u95 95) u125 125),(R Z2300 u61 61),Z3614⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1769 u3 3),(R u128 Z2478 128),Z3806⟩,⟨(R u18 Z1081 18),Z1959,Z2762,Z3926⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4059,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),Z2181,Z3424⟩,⟨Z718,Z1525,Z2337,Z3651⟩,⟨Z948,(R u34 Z1810 34),(R u98 (R u82 Z2586 82) 98),Z3839⟩,⟨(R u82 Z1121 82),Z2011,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3954,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1135,(R u56 Z2019 56),(R u57 Z2922 57)⟩,⟨⟨(R Z483 u2 2),Z4083,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1349,(R Z2195 u59 59),Z3451⟩,⟨Z725,Z1536,Z2344,Z3680⟩,⟨(R u67 Z953 67),(R u98 Z1829 98),Z2610,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3976 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1189 56),Z2052,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u67 Z547 67),Z4116,(R u67 Z547 67),(R u67 Z547 67)⟩,(R u32 Z1400 32),(R u60 Z2231 60),Z3505⟩,⟨Z782,(R u32 Z1618 32),Z2368,Z3733⟩,⟨(R u82 Z1007 82),Z1881,(R u60 (R u56 Z2664 56) 60),Z3883⟩⟩,⟨⟨⟨Z315,Z4022,Z315,Z315⟩,Z1241,(R (R (R Z2115 u73 73) u97 97) u121 121),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,Z1453,(R Z2275 u124 124),Z3564⟩,⟨Z799,(R u98 Z1737 98),Z2435,Z3765⟩,⟨Z1046,(R u98 Z1932 98),Z2745,Z3910⟩⟩,⟨⟨⟨Z395,Z4043,Z395,Z395⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3331⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u32 Z1502 32),Z2320,Z3619⟩,⟨(R u82 Z912 82),Z1780,(R u57 Z2499 57),Z3823⟩,⟨(R u18 Z1089 18),Z1971,Z2788,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z3961 u79 79),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R Z1154 u55 55),Z2026,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4093,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1367 u59 59),Z2205,Z3463⟩,⟨Z731,(R Z1552 u96 96),Z2354,Z3694⟩,⟨(R u67 Z963 67),(R u98 Z1841 98),(R (R Z2620 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2064,(R u60 Z3091 60)⟩,⟨⟨Z572,Z4123,Z572,Z572⟩,(R u32 Z1406 32),(R u60 Z2242 60),Z3521⟩,⟨Z786,(R (R u32 Z1629 32) u64 64),Z2374,Z3741⟩,⟨(R u82 Z1011 82),(R (R Z1901 u69 69) u97 97),(R (R Z2699 u120 120) u124 124),Z3895⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4026,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u57 Z1251 57),(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,(R Z1470 u61 61),Z2281,Z3578⟩,⟨Z821,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2456 u64 64),Z3784⟩,⟨Z1058,(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨Z402,Z4051,Z402,Z402⟩,(R u82 Z1316 82),Z2166,Z3339⟩,⟨Z694,Z1509,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z922,(R u67 Z1790 67),Z2541,Z3829⟩,⟨(R u82 Z1108 82),(R Z1984 u55 55),(R Z2802 u120 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z3967 u79 79),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1167,(R u56 Z2030 56),(R u60 (R u57 Z2968 57) 60)⟩,⟨⟨Z519,Z4105,Z519,Z519⟩,(R (R Z1389 u95 95) u123 123),(R Z2220 u123 123),Z3488⟩,⟨Z748,(R u63 (R u32 Z1563 32) 63),Z2358,Z3704⟩,⟨(R u18 Z981 18),Z1866,(R Z2644 u123 123),Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3999,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1214,(R u57 Z2076 57),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z606,Z4127,Z606,Z606⟩,(R u60 (R u32 Z1413 32) 60),Z2254,Z3538⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R u63 Z2390 63),Z3749⟩,⟨Z1025,(R u34 Z1906 34),Z2710,Z3900⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4033,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R u34 Z2132 34),Z3317⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,Z1490,Z2294,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,(R Z2461 u64 64),Z3801⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z1950 98),(R u56 Z2755 56),Z3922⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),Z2174,Z3388⟩,⟨Z706,(R u32 Z1514 32),Z2332,Z3642⟩,⟨(R Z938 u3 3),(R u34 Z1800 34),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R u56 Z2875 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),(R Z3972 u79 79),(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1179 u95 95) u119 119),Z2041,(R u60 Z2977 60)⟩,⟨⟨Z528,Z4109,Z528,Z528⟩,(R (R Z1393 u95 95) u123 123),Z2224,Z3495⟩,⟨Z778,(R u63 Z1571 63),Z2363,Z3719⟩,⟨(R u18 Z985 18),Z1874,(R u60 (R u56 Z2652 56) 60),Z3879⟩⟩,⟨⟨⟨Z308,Z4015,Z308,Z308⟩,(R (R Z1234 u96 96) u120 120),Z2086,Z3197⟩,⟨⟨Z614,Z4134,Z614,Z614⟩,(R (R Z1442 u96 96) u124 124),Z2267,Z3543⟩,⟨(R u32 Z794 32),(R u34 Z1719 34),(R u63 Z2398 63),Z3760⟩,⟨Z1038,(R u34 Z1916 34),(R (R Z2724 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z379,Z4039,Z379,Z379⟩,(R u18 Z1293 18),(R u98 Z2148 98),Z3323⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R Z2302 u61 61),Z3615⟩,⟨(R u82 Z906 82),(R Z1770 u3 3),(R u128 Z2480 128),Z3809⟩,⟨(R u18 Z1082 18),Z1960,(R u56 Z2767 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4060,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,Z2183,Z3437⟩,⟨Z719,Z1532,Z2339,Z3661⟩,⟨(R u67 Z949 67),(R u34 Z1811 34),(R u98 (R u82 Z2587 82) 98),Z3841⟩,⟨Z1126,Z2013,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
