import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (lf 434211) (lf 1876173) (lf 1126034063570387122)) (node (node (lf 112711552868493) (lf 133053390143546) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 123709085556881) (lf 3293443)) (node (lf 86321931657363) (lf 1482805) (lf 53332555817045) (lf 3211591)) (node (lf 6862900449933387776138) (lf 35738222026797) (lf 1908841) (lf 3539325))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (lf 11745435815) (lf 15638012103) (lf 9298276040562678857908)) (node (node (lf 96217938927759) (lf 1876163) (lf 96217938927759) (lf 96217938927759)) (lf 1071953480082866318) (lf 16309199059) (lf 3391773)) (node (lf 10671562903) (lf 12685058197) (lf 139103053766813) (lf 3473755)) (node (lf 121508719730829) (lf 139101174472891) (lf 1630362445917274154) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 1679437) (lf 16712106168)) (node (node (lf 97316510998665) (lf 133055537627226) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446929) (lf 16443416787) (lf 3309867)) (node (lf 101165338640520) (lf 66524279136281) (lf 1585320401323098192) (lf 3211625)) (node (lf 10671571086) (lf 9298023808194401632412) (lf 1080994217999302828) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 827446) (lf 10403029131) (lf 10403029131)) (lf 783720904639398026) (lf 15906480269) (lf 139104664527037)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 12691900403601361141784) (lf 3326269)) (node (lf 87421711769747) (lf 1531963) (lf 958565) (lf 3482023)) (node (lf 35736342732817) (lf 581699) (lf 1990771) (lf 133051376877596)))) (node (node (node (node (lf 9518817198302440800262) (lf 11677319203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 1468213065706651654) (lf 68727597867123)) (node (node (lf 1140973575) (lf 119859653066816) (lf 1140973575) (lf 1140973575)) (lf 8707709976289488486540) (lf 132505178546321) (lf 3514795)) (node (lf 954862087250813074) (lf 3825639445) (lf 68725718605853) (lf 3359055)) (node (lf 8043618171440365453450) (lf 68723570860085) (lf 16175145161) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 15638012041) (lf 205616728391734)) (node (node (lf 783705509597364358) (lf 16107724912) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737416622125) (lf 14698569875) (lf 3440927)) (node (lf 711652314142883974) (lf 3825655859) (lf 123709890863261) (lf 3375457)) (node (lf 990895282651873420) (lf 139100906021037) (lf 62129722712141) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 15369355310) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 7315529805) (lf 16980599003)) (node (node (lf 792713258540826760) (lf 15369764960) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751783081) (lf 1098999269653364884) (lf 3457327)) (node (lf 17044376608779) (lf 94300641405253634983526424) (lf 12986944727638820388896) (lf 3359083)) (node (lf 18144022470673) (lf 35738222010417) (lf 1958063) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 16241279030) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 183623811153934) (lf 1139548161054703804)) (node (node (lf 10403094675) (lf 16107044970) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 1558296054712647754) (lf 3440961)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 2007269) (lf 3342709)) (node (lf 53328528744465) (lf 1630403) (lf 64329148424243) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 12482723875) (lf 1597575) (lf 1597575)) (lf 1876137) (lf 5436416071) (lf 136905641320661)) (node (node (lf 2080497675) (lf 131954281152576) (lf 2080497675) (lf 2080497675)) (lf 1360113478899417102) (lf 1080978823225868432) (lf 3211529)) (node (lf 17044108140551) (lf 93091568025198314593337364) (lf 123709890978005) (lf 3539279)) (node (lf 85837127663781805736280076) (lf 68723839311917) (lf 15638012073) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 16643981347) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 7181279307) (lf 8121032793)) (node (node (lf 44533509398541) (lf 16644595832) (lf 44533509398541) (lf 44533509398541)) (lf 35737416622097) (lf 1744981) (lf 3178789)) (node (lf 84628054252200188107210772) (lf 3691405335) (lf 9298167940976811344076) (lf 3514795)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 68727060930605) (lf 10200989720))) (node (node (node (lf 900812294115631238) (lf 136351119769646) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026554891) (lf 14832738507) (lf 16846119099)) (node (node (lf 936845489248239752) (lf 136354475212896) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607919) (lf 1720470) (lf 3473717)) (node (lf 50029725442059) (lf 106115288604825) (lf 1843408) (lf 3539307)) (node (lf 35736342749209) (lf 1441187618913452064) (lf 1657386792527921200) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 12482797626) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 6510223437) (lf 2056431)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 121510733439179) (lf 3547567)) (node (lf 120409073885339) (lf 138001260044443) (lf 15637995687) (lf 3449251)) (node (lf 352291) (lf 696393) (lf 138005152948435) (lf 105563719991326)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 7047094345) (lf 139104933028053)) (node (node (lf 87420906365067) (lf 14630469699) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 63228026200147) (lf 3211543)) (node (lf 10256632912558071889926) (lf 16443154611) (lf 139103053766869) (lf 3342675)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 59930565173291) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 11677384750) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 120410282221707) (lf 66527500640313)) (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446957) (lf 7852466261) (lf 3326245)) (node (lf 101715094446217) (lf 35737953558581) (lf 9298154428528259072156) (lf 3260771)) (node (lf 87421577519247) (lf 139100905906333) (lf 132507057627309) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 548918) (lf 5033287691) (lf 5033287691)) (lf 96218878664843) (lf 15906513101) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 53332287332377) (lf 3391803)) (node (lf 32437673615371) (lf 864792845361676440) (lf 1089996469384528034) (lf 3375473)) (node (lf 53330676293663) (lf 106115490054320) (lf 1085498367919587504) (lf 123155772080156))) (node (node (node (lf 95118293049483) (lf 12483076154) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 7583965201) (lf 3195139)) (node (node (lf 14161436819) (lf 138554706460786) (lf 14161436819) (lf 14161436819)) (lf 133603213615283) (lf 1126020867820241050) (lf 3260741)) (node (lf 120407194820747) (lf 1126003273486385306) (lf 130857454813350) (lf 3391869)) (node (lf 1400995) (lf 1679561) (lf 138005018599635) (lf 123155906297886))))) (node (node (node (node (node (lf 155655) (lf 133051511095326) (lf 155655) (lf 155655)) (lf 368681) (lf 1876181) (lf 1099011914909499570)) (node (node (lf 112711552966797) (lf 136351925076026) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 132505178579089) (lf 3326211)) (node (lf 99516339626131) (lf 3825639475) (lf 53332555817037) (lf 3342663)) (node (lf 8043492070650799079562) (lf 35738222026781) (lf 66528037642281) (lf 3383707))) (node (node (node (lf 1543626759) (lf 1876131) (lf 1543626759) (lf 1543626759)) (lf 11745419399) (lf 13490512009) (lf 991347)) (node (node (lf 96217938911371) (lf 868419) (lf 96217938911371) (lf 96217938911371)) (lf 1071953480082833550) (lf 14295916691) (lf 3522845)) (node (lf 10268893319) (lf 16443220149) (lf 139103322218709) (lf 3490139)) (node (lf 846763051944411276) (lf 103916399665309) (lf 1630361895557480490) (lf 133050571571216))) (node (node (node (lf 9740205152083120300038) (lf 119858445107246) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524425) (lf 5436448843) (lf 136905574121656)) (node (node (lf 114908697043081) (lf 136354072559706) (lf 114908697043081) (lf 114908697043081)) (lf 106114751783085) (lf 14295916693) (lf 3326251)) (node (lf 101165338624136) (lf 35737953542169) (lf 1585320401323098144) (lf 3260777)) (node (lf 10671538318) (lf 9298010295745849426076) (lf 1135037413527748780) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 1876022) (lf 11476770955) (lf 11476770955)) (lf 837764100167843978) (lf 8707854109071898132620) (lf 139104664395965)) (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 1794139) (lf 3350935)) (node (lf 87421711769739) (lf 33539064422427) (lf 1876195) (lf 3506545)) (node (lf 53328528777233) (lf 614467) (lf 7852679267) (lf 136349911810076)))) (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 1646791) (lf 68727597867061)) (node (node (lf 25840603766799) (lf 123158187999296) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 132506252353681) (lf 3547567)) (node (lf 954862087519248530) (lf 7852204085) (lf 68725987057749) (lf 3408207)) (node (lf 8043618172539877081226) (lf 68723570860077) (lf 16175145129) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 1044949476249747592) (lf 2039929)) (node (node (lf 783713206245908618) (lf 16241279043) (lf 783713206245908618) (lf 783713206245908618)) (lf 62125695688749) (lf 16309182611) (lf 3473695)) (node (lf 1253401) (lf 3825655847) (lf 139103322218653) (lf 3408225)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 68726792478797) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 11677810734) (lf 110511187370119) (lf 110511187370119)) (lf 58827026571307) (lf 5436448781) (lf 16980598971)) (node (node (lf 936828446616682632) (lf 15033253984) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524493969) (lf 14161600663) (lf 3506479)) (node (lf 32437673631771) (lf 106115288703129) (lf 15101296848) (lf 3391851)) (node (lf 35736342749213) (lf 35738221944865) (lf 1974385) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 16643981366) (lf 13624270987) (lf 13624270987)) (lf 4094042157) (lf 183623811121166) (lf 1139548161054572732)) (node (node (lf 12013707411) (lf 16241279082) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 1558296054712647706) (lf 3473729)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 16040927459) (lf 3211639)) (node (lf 53330676293657) (lf 1663171) (lf 7718330419) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 5973286983) (lf 136905641320629)) (node (node (lf 2080497671) (lf 133053792796736) (lf 2080497671) (lf 2080497671)) (lf 1360113478899384334) (lf 1080987069898653840) (lf 3326217)) (node (lf 30238650343447) (lf 12416622771) (lf 123709890977997) (lf 3162451)) (node (lf 86322065875085) (lf 68723839311901) (lf 136905372803273) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 7181393995) (lf 8121032761)) (node (node (lf 82209907429036952849072140) (lf 16912449603) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 5973385299) (lf 3195173)) (node (lf 84122774184073) (lf 3691307031) (lf 8265136760400524181660) (lf 3539297)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 110016824868412175078228012) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 138550143057966) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 15906480331) (lf 1135045111048782010)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 1622166) (lf 3359031)) (node (lf 50031738724379) (lf 136902151184553) (lf 15101296848) (lf 3244397)) (node (lf 53328528793625) (lf 1441187618913386528) (lf 1657386792527724592) (lf 105563585773596))) (node (node (node (lf 7453250302387237781643) (lf 13087752250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 6510223433) (lf 2048238)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 121510733439131) (lf 3178821)) (node (lf 102815008776339) (lf 846779546229620890) (lf 16040878279) (lf 3187075)) (node (lf 417827) (lf 11953940565911115726914) (lf 134706483716307) (lf 10603749406)))) (node (node (node (node (lf 1597587) (lf 14630469667) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 7047159881) (lf 139104933028021)) (node (node (lf 96216999387275) (lf 14631329882) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 63228026183699) (lf 3424537)) (node (lf 87421443301523) (lf 12685090997) (lf 121510733455517) (lf 3211609)) (node (lf 103914386137229) (lf 106115557187765) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 102266258800686) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 119860459299010) (lf 136905641238713)) (node (node (lf 97316511015049) (lf 15369715802) (lf 97316511015049) (lf 97316511015049)) (lf 35737416572945) (lf 5973385237) (lf 3162407)) (node (lf 828746454143238280) (lf 35737953558569) (lf 9298167940976408625308) (lf 3309923)) (node (lf 87421510402190) (lf 7084401006900703232156) (lf 139104127393965) (lf 123155503644696))) (node (node (node (lf 2885902347) (lf 1597494) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 14027432077) (lf 1711436585662906428)) (node (node (lf 3422740499) (lf 16108003440) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 66526963769417) (lf 3473723)) (node (lf 50029859659787) (lf 1116998273120764056) (lf 827491) (lf 3408241)) (node (lf 18143888220177) (lf 12953551032) (lf 1085498367919390896) (lf 15369207836))) (node (node (node (lf 112710479093899) (lf 15369453626) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 62128917192777) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213598867) (lf 1126020867820175514) (lf 3293509)) (node (lf 120409073901723) (lf 1126002723126591642) (lf 127558517047462) (lf 3416479)) (node (lf 1466531) (lf 1745097) (lf 133605898215603) (lf 10604027934))))) (node (node (node (node (node (lf 286727) (lf 136350046027806) (lf 286727) (lf 286727)) (lf 10773348927599370633250) (lf 1026937276964864194) (lf 1126033512673722546)) (node (node (lf 1171471) (lf 138550948364346) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 132506252353737) (lf 3350935)) (node (lf 99516339658901) (lf 4094074931) (lf 68725987057755) (lf 3162443)) (node (lf 8043618172539944263826) (lf 68723839311931) (lf 13282196222757233557544) (lf 83572547584016))) (node (node (node (lf 2617368583) (lf 868387) (lf 2617368583) (lf 2617368583)) (lf 783718705347707014) (lf 15638077641) (lf 991287)) (node (node (lf 96217938911367) (lf 1597546) (lf 96217938911367) (lf 96217938911367)) (lf 1071952929991475342) (lf 133605361361107) (lf 3359007)) (node (lf 10671546515) (lf 16443154581) (lf 123709890928797) (lf 3539291)) (node (lf 990878240020267148) (lf 139100906021045) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 9740205152083657170950) (lf 123156980039726) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637881001) (lf 6241755211) (lf 16712007864)) (node (node (lf 114910844559501) (lf 138553095848026) (lf 114910844559501) (lf 114910844559501)) (lf 97318524526737) (lf 16443482325) (lf 3359023)) (node (lf 1269787) (lf 35737953443865) (lf 1585320401323032608) (lf 3309929)) (node (lf 87421510402190) (lf 9298023808193998979228) (lf 1974511) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 868406) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 5436432399) (lf 139104127525053)) (node (node (lf 82814444134824463330082835) (lf 16912449637) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 51133398278171) (lf 3375425)) (node (lf 102815008792731) (lf 1414163272303001642) (lf 1908965) (lf 3539313)) (node (lf 53330676293661) (lf 680003) (lf 7852679251) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 442403) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 13490512007) (lf 112434528969722038816768052)) (node (node (lf 2080514063) (lf 15369502784) (lf 2080514063) (lf 2080514063)) (lf 26941189349391) (lf 1080987069898653896) (lf 3383707)) (node (lf 1237015) (lf 4094074901) (lf 68725987057741) (lf 3457359)) (node (lf 1286173) (lf 68723570860061) (lf 16712016073) (lf 95667175669776))) (node (node (node (lf 4765048839) (lf 16241279011) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 1663051) (lf 8121131097)) (node (node (lf 783713206245908614) (lf 16241942642) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622121) (lf 133605361344659) (lf 3490079)) (node (lf 48932092846103) (lf 3825655831) (lf 139103053717661) (lf 3473761)) (node (lf 990895282651824268) (lf 106115557138589) (lf 68726792478765) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 131953073193006) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 7315628109) (lf 16846315739)) (node (node (lf 936845489248256140) (lf 131956428636256) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030849705) (lf 1720518) (lf 3522863)) (node (lf 50029859676187) (lf 136902151184565) (lf 1843420) (lf 3457387)) (node (lf 53328528793629) (lf 11806208974138999439392) (lf 62129722499121) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 16912449590) (lf 11476885643) (lf 11476885643)) (lf 3288702989) (lf 183623408467982) (lf 1139548160517701820)) (node (node (lf 14161191059) (lf 16643981418) (lf 14161191059) (lf 14161191059)) (lf 63225878454323) (lf 1558296054712582170) (lf 3506497)) (node (lf 102814874558603) (lf 103916399648939) (lf 15638225095) (lf 3252619)) (node (lf 53330676293649) (lf 1728707) (lf 7718199347) (lf 10603642910)))) (node (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 7047028807) (lf 139104664576213)) (node (node (lf 3154239495) (lf 136352327729216) (lf 3154239495) (lf 3154239495)) (lf 1360112928808026126) (lf 1080987069898621072) (lf 3457297)) (node (lf 30238650327059) (lf 12685058227) (lf 139103322218715) (lf 3277139)) (node (lf 103914386186389) (lf 68723570810909) (lf 136905372803241) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 6107521035) (lf 8120901689)) (node (node (lf 82209907429036952849072136) (lf 16913031292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688721) (lf 7852433491) (lf 3260709)) (node (lf 101715094462613) (lf 11437233557518980268054) (lf 9298167940976811344028) (lf 3162467)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 139104396091597) (lf 105563317338136))) (node (node (node (lf 1138699) (lf 12482723894) (lf 1138699) (lf 1138699)) (lf 90067113590792198824411146) (lf 13758980237) (lf 2072701)) (node (node (lf 1543675923) (lf 868453) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 14094483606) (lf 3211577)) (node (lf 32437673615379) (lf 136902151184537) (lf 1859683) (lf 3309933)) (node (lf 35736342749201) (lf 1441187618644951072) (lf 1657386792259289136) (lf 13087506460))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 7584096337) (lf 3162371)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 1126020867820241098) (lf 3195205)) (node (lf 120407194820755) (lf 1126003273486450858) (lf 15235342503) (lf 3219847)) (node (lf 811043) (lf 1646787) (lf 134706483716275) (lf 13087522846)))) (node (node (node (node (lf 873787397950750854) (lf 14631067738) (lf 873787397950750854) (lf 873787397950750854)) (lf 30239724216359) (lf 5973286921) (lf 136905641074869)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 1071953480082866342) (lf 12470512450370236071954) (lf 3522841)) (node (lf 10268893331) (lf 12416622741) (lf 139103053766861) (lf 3359067)) (node (lf 121506572181645) (lf 106115557187757) (lf 1630362445917470794) (lf 15369109520))) (node (node (node (lf 11208417415) (lf 105564793733166) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 112163810721930) (lf 16712106216)) (node (node (lf 114908697059465) (lf 14630600794) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446953) (lf 7852433429) (lf 3211559)) (node (lf 84122707067016) (lf 35737953558553) (lf 1843297) (lf 3342691)) (node (lf 87421510402190) (lf 9298023808194401697964) (lf 1135039063399366860) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 14630469686) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 15906611405) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 53332287234073) (lf 3506491)) (node (lf 50031738740763) (lf 1116994424494424216) (lf 860261) (lf 3441009)) (node (lf 35736342732825) (lf 12953551024) (lf 1085498367650955440) (lf 10469851164))) (node (node (node (lf 95118293082253) (lf 12483117114) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 62128917192721) (lf 3227907)) (node (lf 15944596496403) (lf 837768498751226002) (lf 1126020317460381850) (lf 3342661)) (node (lf 120409073868947) (lf 1548349) (lf 130857454583974) (lf 3473789)) (node (lf 1859747) (lf 1876169) (lf 1126034063570518226) (lf 15369224222))))) (node (node (node (node (node (lf 548871) (lf 138549069316126) (lf 548871) (lf 548871)) (lf 1384611) (lf 1630279) (lf 2007157)) (node (node (lf 17043571204103) (lf 13087801408) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 123709085524113) (lf 3482023)) (node (lf 117108525703317) (lf 4094107701) (lf 53332555816989) (lf 3244363)) (node (lf 8043618172539944263818) (lf 33539064504349) (lf 16712081641) (lf 85771570872336))) (node (node (node (lf 4764852231) (lf 1335402) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 14027399305) (lf 942135)) (node (node (lf 711647915559436422) (lf 16107044931) (lf 711647915559436422) (lf 711647915559436422)) (lf 1450033) (lf 16309248211) (lf 3408159)) (node (lf 10671546503) (lf 9002857885867424759956) (lf 139103322218701) (lf 3318163)) (node (lf 990895282651873428) (lf 103916399599773) (lf 68727060930667) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 7315497035) (lf 16980599027)) (node (node (lf 114910844559497) (lf 15033213024) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849709) (lf 14832803989) (lf 3408175)) (node (lf 17044376608787) (lf 66524816023577) (lf 1585320401054597152) (lf 3342697)) (node (lf 18144022470681) (lf 1581121) (lf 16175194287) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 16107044918) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 183623811153990) (lf 1139548161054703836)) (node (node (lf 10134659219) (lf 16913309820) (lf 10134659219) (lf 10134659219)) (lf 8855301943827363070096) (lf 51133398212635) (lf 3408193)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 1941733) (lf 3309941)) (node (lf 35736342700049) (lf 811075) (lf 7852679219) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 1335350) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 1630343) (lf 139104933028083)) (node (node (lf 3154255887) (lf 12885770304) (lf 3154255887) (lf 3154255887)) (lf 1360113478899417126) (lf 1008921229187940496) (lf 3424519)) (node (lf 17044108140563) (lf 7852236853) (lf 68725987057693) (lf 3490127)) (node (lf 85837127663781805736280084) (lf 68723839311925) (lf 16712016041) (lf 9664118800))) (node (node (node (lf 79187223900077411688054791) (lf 16241680498) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3825606697) (lf 6107537483) (lf 8121131065)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 8929206032956583854226) (lf 3522847)) (node (lf 84626873552489231146975240) (lf 3691405351) (lf 139103053652125) (lf 3490145)) (node (lf 1302559) (lf 139101174472885) (lf 68727060930637) (lf 95667712540696))) (node (node (node (lf 110511187435657) (lf 133052584837166) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 14027432139) (lf 16846315707)) (node (node (lf 936845489248256136) (lf 133055940280416) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751783057) (lf 14094483606) (lf 3162419)) (node (lf 50029725442067) (lf 136901614280857) (lf 15101296848) (lf 3506539)) (node (lf 18144022437905) (lf 1441187618913452080) (lf 1657386792527921232) (lf 10469425180))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 10403111059) (lf 16912449642) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 1558295504352788506) (lf 3522881)) (node (lf 120407060603019) (lf 138001394393259) (lf 16040927431) (lf 3342711)) (node (lf 319523) (lf 1859779) (lf 138005152948451) (lf 102265185058846)))) (node (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (lf 1876149) (lf 5973352521) (lf 139104664576181)) (node (node (lf 3154370575) (lf 138551351017536) (lf 3154370575) (lf 3154370575)) (lf 97318524510375) (lf 1728595) (lf 3424531)) (node (lf 30238650327047) (lf 12148170901) (lf 123709890977949) (lf 3293523)) (node (lf 121506572230805) (lf 68723570745373) (lf 9150666052578913616040) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 99740291233316286277107722) (lf 66528306077785)) (node (node (lf 79724190736521) (lf 123159932829786) (lf 79724190736521) (lf 79724190736521)) (lf 35737416605713) (lf 6241853525) (lf 3309861)) (node (lf 101715094462601) (lf 1515577) (lf 9298167940976811278492) (lf 3195235)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 139104396091565) (lf 13087473688))) (node (node (node (lf 1812062219) (lf 12885426230) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 14832771277) (lf 1711436585663037532)) (node (node (lf 1812111379) (lf 1876074) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 66526963769429) (lf 3359035)) (node (lf 50029859659795) (lf 136901614182553) (lf 13060808269526108487714) (lf 3285391)) (node (lf 53328528793617) (lf 106115490054320) (lf 1085498367919587536) (lf 119857237147676))) (node (node (node (lf 95117487743115) (lf 123157785346106) (lf 95117487743115) (lf 95117487743115)) (lf 12684992683) (lf 6510223377) (lf 3187075)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 102816485367955) (lf 990912328639266970) (lf 3227973)) (node (lf 102815008776331) (lf 1126003273486450842) (lf 130857454813382) (lf 3375485)) (node (lf 1368227) (lf 1679555) (lf 134706483585203) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 10846928731713944436742) (lf 14027399367) (lf 9298262528114529304756)) (node (node (lf 96216999387271) (lf 15033983072) (lf 96216999387271) (lf 96216999387271)) (lf 8781442908838841073806) (lf 14698586323) (lf 3244315)) (node (lf 87421443301511) (lf 16443187381) (lf 121510733389981) (lf 3391835)) (node (lf 121508719730837) (lf 106115557187741) (lf 1630362445917470762) (lf 9664544784))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 119860392116362) (lf 136905574121656)) (node (node (lf 114910844559503) (lf 131956025983066) (lf 114910844559503) (lf 114910844559503)) (lf 62125695639569) (lf 14832804051) (lf 3326247)) (node (lf 101165338640532) (lf 66524816023607) (lf 53332287299617) (lf 3178857)) (node (lf 10671571094) (lf 9298023808194401697948) (lf 1135039063399366828) (lf 10201415704))) (node (node (node (lf 9597722763) (lf 15033172022) (lf 9597722763) (lf 9597722763)) (lf 837765199746654370) (lf 14832738445) (lf 139105067245789)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 66526963769369) (lf 3522875)) (node (lf 85231410240267290920763402) (lf 1116998273120665752) (lf 893029) (lf 3457393)) (node (lf 53328528777241) (lf 12953518256) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 131953878499386) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 132506252353741) (lf 3260675)) (node (lf 29138736029715) (lf 1089970077883973778) (lf 1810525) (lf 3162439)) (node (lf 120409073868939) (lf 35738222026805) (lf 130857051930790) (lf 3506557)) (node (lf 368675) (lf 1745101) (lf 1126034063570518194) (lf 10604068894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211247ec4a70999 0x16ca47fc79b056a 0xb0441e49018abe 0xacc3c94903856a) (w 0x119a481c9030f1a 0x101c266490588ea 0x24260458290920f 0x1b94485c7830d49)) (q (w 0x1b92487c1b1121b 0x24341e949118f06 0x24560ae81b09227 0x1bb2377c68b0ddd) (w 0x245e35683d50d12 0x1b1248cc15d10ed 0x7642a3491b8f06 0x247e4858728923b))) (q (q (w 0x1e0c36b4921836a 0x1bec39386b68daf 0x24961f98923840a 0x13d2362c9110d89) (w 0x1e0c3ac4927894e 0x24ae23184049253 0x1aba496c0f50c09 0x1db43a9492f8d16)) (q (w 0x16ce1f985b30dee 0xf523a9c91b0eb1 0x141c3ef49318566 0x1d843554933917e) (w 0x3bc0e049358d92 0x7a42a349378386 0x48c269493988fa 0x24f60ae81b29277)))) (q (q (q (w 0x93c148493f83b2 0x7640ea879a9283 0x151c31c85d49287 0x1b94394875907aa) (w 0x7ec17d801c8c73 0x1b3e3b986ce928b 0x251e10282f50d62 0x18824a4c385079d)) (q (w 0x11642ec494b863e 0x134a4a6c6710bba 0x44c0da494f883e 0xc4c17e495183a6) (w 0x9dc13d866892a7 0x255e36b86e492ab 0x7641c283d106ca 0x256e307860092b3))) (q (q (w 0x6d24aec6490ce5 0x8624afc3d3121a 0x1dec39549618696 0x25962a289638ef2) (w 0x138633d871b09c1 0x70a33dc121037d 0x28c00e471b8242 0x20e442d880f12cf)) (q (w 0x22d44b3885292d3 0x1a343bb4967906e 0x25b6090813c92d7 0x1bb44b7c7310e5d) (w 0xf4c4b9c54512e3 0x1c363b0870c92eb 0x15424bbc2dd07bd 0x1cc43874979890a))))) (q (q (q (q (w 0x15124bdc6cb0e1f 0x1dec373497d923e 0x5bc00e497f8ef2 0x1e0c38e498182d6) (w 0x1b724c2c7291307 0x1dec36c49878d12 0x1c8a4c5c6a71313 0x260443a4723930e)) (q (w 0x724c0c8731026 0x5b440ec89b103a 0x226e4c0817102d2 0x724c0c9830eed) (w 0x724c3c837116a 0x7240bc887102e 0x72410c821113e 0x58c409c8731026))) (q (q (w 0x148c202498d82c2 0xa041ee498f8a4e 0x25824c8c3b30cda 0x25c41e9496186a2) (w 0x1b2634386c89327 0x19a24cac6eb0526 0x85c2b385690776 0x4c0c24997842a)) (q (w 0x6c0c04185830e 0x208c00e4187802e 0x13d24ccc4051047 0x1b4a4cdc3eb07da) (w 0xba41b346d38f06 0x1a9649486a4933b 0x203e42d880f0039 0xa82366c68b0d99)))) (q (q (q (w 0xb0c1ee499f84b2 0x19ca4d1c3b31343 0x147420249a58b92 0x1de63bd8778934f) (w 0x862344c6890d59 0x239c41b88530586 0x1ab416488528d5b 0x26a637983f28d5b)) (q (w 0x26ae0fc81fb06e9 0x26b62b385690cd1 0x258632589ab12c2 0x20de47388370431) (w 0x26ae3f686251009 0x1a1610286850d71 0xc261f983091245 0x70235cc64b0ce5))) (q (q (w 0x46c0df49238146 0x19024d8c173135f 0x9d41ba49b38c1e 0x20724dac39d07b2) (w 0x26de0bd817702e6 0x13524dcc0a30389 0x22524ddc3e907da 0x23424dec8570c4a)) (q (w 0x270642f89bf8c4a 0x1c224e1c60f0bfd 0x26541e9496b92d6 0x271e0ba81be938b) (w 0x1ca44e4c7830e11 0x263a4e6c46b1397 0x1dec38f49cf890a 0x201c4e7880093a3)))))) (q (q (q (q (q (w 0xb4447a49d38ffa 0x273c43349d590a6 0x273e42d886310da 0x1aaa4ebc60f0c79) (w 0x276e23589d98e1a 0x1bd24eec2d707b9 0x42a270c3f309c2 0x39c19084c7033e)) (q (w 0xe141c187e493bf 0x1f841c1888093c3 0x279648b81b493c7 0x279e40588410039) (w 0x3a426381970215 0x158c2b485fc93d3 0xa4c49a81b493d7 0x27be25184d093db))) (q (q (w 0x27c62b285690c7d 0x22da4f9c6870ebd 0x27d63ec88d30a12 0xda23c1c7830e91) (w 0xd6a4fbc38d049e 0xd721adc35f041e 0x3221afc20d0426 0x1d224fcc06300d2)) (q (w 0x16942ec47499252 0x196c4bf83d093f7 0x27fe3c1877693fb 0x280609381250039) (w 0xdda501c5670b85 0xd9a502c3130636 0x28261e88a0792ae 0x1ac4505c7730ce9)))) (q (q (q (w 0x944506c2050012 0xdf41bb4a0f8496 0x284e12782949423 0x1b1614886c507a5) (w 0x19d633b86750011 0x208233bc7790eb5 0x9d41314a1582ea 0x1b643bd86c6942f)) (q (w 0xcf419f87c48db3 0x286e4ab83689433 0x2876441824f10a1 0x1b7a50fc17b09f1) (w 0x1b5c3bb468b8d16 0x288609388208dbf 0x1baa384c9290e11 0x269a343c75f0d0e))) (q (q (w 0x3cc0df475f8a32 0x269e08e84ce9253 0x1b6c511c7610e99 0x289e11a82a0944b) (w 0x1682514c2f106cd 0x28941b44a2b849e 0x1dec3a54a258b42 0x1d4e3a982908e97)) (q (w 0x28b61f583ed09f9 0x1c4e37987730e25 0x1e82382c7730e09 0xacc517c84d0562) (w 0x240c5174a318516 0x28ce2d3865c945f 0x13f21a0c3411129 0x174a51ac64d094e))))) (q (q (q (q (w 0x144c2024a378b4e 0x28ee1c687d29473 0xf451ec04109a5 0x191418f861e947f) (w 0x144451c4a418c7a 0x1604303863c9473 0xcdc2c086449487 0x291e1898358948b)) (q (w 0x1eb63db87ad0039 0x29261ef831b07b9 0x292e107821305ca 0x1a3634687770cb9) (w 0x33416d80530195 0x282c3794a4d8132 0xf6a379c3f30012 0x282e4a982fd062a))) (q (q (w 0x293e17582ef1419 0x198e33183230c41 0x294603c83b10345 0x294e26884bf0a99) (w 0xd72103c2070039 0x29561ee83db047a 0x290252bc4850809 0x70252cc63d0ad2)) (q (w 0x115c2a64a5b8132 0xe741bc4a5d8aa2 0x9f41ed4a5f8ce2 0x264c2a14a6187be) (w 0x14d41ff853694c7 0x14de23e85468a6b 0x1342398c7310ec5 0x13142fe4763894e)))) (q (q (q (w 0x18f4122864094cb 0x29a6045878e94cf 0x150a535c2cf0541 0x13e2536c1b1123e) (w 0x1a9a537c4fd08a2 0x262c0d94a718ef6 0x29ce1c281d506ce 0x10d621784350de5)) (q (w 0x1bce212841f0af9 0x13e427a806f0879 0x29de1c983d094eb 0x1c722e1c45d0b85) (w 0x1322346c4e90d1a 0xb742ec44cb8996 0x11a44e5854094f3 0x169c2ce4a7b88ea))) (q (q (w 0x29fe2c385dc94fb 0x245438fca710e3d 0x295a538c15d09da 0x5342764a5788fe) (w 0xa042e14a818866 0x1c82541c5dd0bae 0x13a43a6c74d0ec2 0x862542c4330b46)) (q (w 0x88c110801d04b2 0x247e48f8546950f 0x52c0d84a898366 0x2a3632786729517) (w 0x2a3e3c281c90f51 0x14a548c6470ccd 0x2a4e06880cd0062 0xa9254ac50509d9))))))) (q (q (q (q (q (q (w 0x1cc43974a27944e 0x160c15e85d08e5f 0x1cc60b381c08b07 0x119a0ddc0990375) (w 0x6c254bc5471396 0x11d42e7491f923e 0x2a6e03a80729533 0xf7a54ec4730a8d)) (q (w 0xed41ed4a9f85b6 0x2a8e0e987ae9543 0xfca552c39f07b5 0x25fc32e46fd8dfa) (w 0x133401f84d0954f 0x2aa61c68366807f 0xf62555c7090b9d 0x11d42e94aad85ba))) (q (q (w 0x2ac64c28544955f 0x163c2bc82370c89 0x1bde37b83f29567 0x2ad62e786770cad) (w 0x2a4255bc5870c79 0x1ca42a24ab98c1e 0x2a8e55187ea9577 0x202c00e8a01023a)) (q (w 0x5741b5480b9082 0x2af60ae84ec9403 0xfca55fc46f0aa5 0xc6431046fb8df6) (w 0x6d2560c5fd0c0a 0x1abe378810d0d5e 0x2b0e23489cb0a89 0x11dc0eb8ac5811a)))) (q (q (q (w 0x1c4e38983f2958f 0x13f24e6c9cd0a8d 0x244438e4ac982fe 0x41c264471d87a2) (w 0x244628c8a908993 0xdda565c5231521 0x9141ec4acd873e 0x2b4636f865a959f)) (q (w 0x70a569c5870bad 0x6ca56ac1bf00ce 0xcf41ea4ad7811a 0x2344ed81b295b3) (w 0x8960fb822495b7 0x156230fc5690c3d 0x7ec17f455983fa 0x12be1f684ae85ff))) (q (q (w 0x98a12fc1f904bd 0x7e4130426383f2 0xbf60fd82fc84c3 0x18824a5c5691295) (w 0x159c2e046218ad2 0x10f61f5843c8b83 0x10fa21dc3eb0875 0x15942cb443f87d6)) (q (w 0x16f62b385bc8b2f 0x254a2dfc5670b7d 0xf1c517495383f6 0x285e0fc8a16945f) (w 0x1022331c4c50cc5 0xf8c21b440987c2 0x16162ae8584886f 0xbd2306c5610c19))))) (q (q (q (q (w 0xf9424e42f583e6 0x9560f88254893b 0x155a10fc1ef043d 0x4744f7455783ea) (w 0x274e3fa89d295bb 0x251a505c1fb1415 0x14942a6494783e6 0x2a1e0fc8a8695bf)) (q (w 0x10d2507c1f1141d 0x1a04004443587c6 0x1a0e34180088d03 0x2233cc6790011) (w 0x19fc004467d8cfa 0xbe347802e8013 0x812072c69701c9 0x1acc102467f8d62))) (q (q (w 0x1a5e35a82048d1f 0xc42102c6b70409 0x1bd41f943118da2 0xfce37c83f28d63) (w 0x18a2359c76b0c51 0x1dec35046298ede 0x1a6e3b8869a8d43 0x392017c771005d)) (q (w 0x1d8434a40e58ee2 0x1a76378869c8d2b 0x1cd2351c6f10d45 0x1dcc37f46b58ee6) (w 0x1aee3b986ba8d6f 0x19e2368c7750e6d 0x1dd434746798eea 0x1ac63ba86b08d1f)))) (q (q (q (w 0x1bda33ec76d0cf9 0x1d5c39c46f18eda 0x1bde3ab87428deb 0x1a5a004c7570011) (w 0x1d5c1f946978eae 0x1be6393871687e7 0x1bea340c7270d01 0x1b8c34946fb8e4e)) (q (w 0x1afe37186be8d27 0x1b82361c6e30d85 0x1b8c34146e18dc6 0x7de0fb801c8d07) (w 0x72105c20b0039 0x7e400e41fd83fa 0x7ee0fd801c83f3 0x72104c2090039))) (q (q (w 0x20bc00e46e38fd2 0x1c5e415801c8dff 0x72393c7cb0039 0x209c00e47359066) (w 0x763c5801c8e6f 0x862007c00f0431 0x6410c4015802a 0x86640c82188033)) (q (w 0x155e2ad83e70aad 0x156239cc8a11045 0x15a433145598ac6 0x7f61f781fc8cc7) (w 0x1b8a10cc8a10431 0x22b437f46e38fea 0x1c5e45487168dff 0x1cd2393c7d50e4d)))))) (q (q (q (q (q (w 0x229439b47359162 0x763cb801c8e6f 0x1c2a3a1c3a112c1 0x54c554475793a2) (w 0x1dae07884d08ec3 0x7ea3b6c6470ce5 0x176a3b7c015001e 0x1b4130477188ba)) (q (w 0xddc13b82608ee7 0x4c07b877586f6 0xd8e1b185a08ef7 0x6ca3c5c6870ba5) (w 0x12fc53247cb8e3e 0x17fc26086048fd3 0x208e4ec81b29033 0x5140e0482788da))) (q (q (w 0x13b4417c0851057 0x22962e286729067 0x258626685730ce5 0x175c2ee82811405) (w 0x2144312883894cb 0x25842fe861110a3 0x25864208849080a 0x1702554c71f09dd)) (q (w 0x2b2c570c66b050a 0x101425089609597 0xdda4b0c8411092 0xe443424ae382ca) (w 0x19744c084ec95cb 0x2b9e1c6850902a6 0x169c5738adf0f99 0x210c219883b109a)))) (q (q (q (w 0x193c32388530c9a 0x2104424840512c2 0x184455b483b9096 0x692574c85112c3) (w 0x2bae0b181c100be 0x20ea576c3b107b9 0x2104424840515d2 0xe1434383d29077)) (q (w 0x2bbe2848a8095d3 0x11e4578c9f30ba5 0x1e0c2aa859c95e7 0x20ee52e883a95eb) (w 0x1812553caa707a5 0x1a0c39e4af78aaa 0x1a41304af98aae 0x1e2e3c583d295f7))) (q (q (w 0x1c6257ec6770cb1 0x3c4f34aff8d06 0x1802580c0150032 0x208c2344b03892e) (w 0x70a582c08d1047 0x11e44114b07810a 0x125c57b4b09811a 0x24bc56b4af785d2)) (q (w 0x2c362c38a829617 0x17742d282a7154d 0x2b9a553c5870bae 0x19344934b0f8b4e) (w 0x2c4e1d0866c9623 0x19342a5844f124d 0x103c26a49278a26 0x2c5e1be83dc962b))))) (q (q (q (q (w 0x72456d4b19854e 0x10d624d84349637 0xf4258ec40708cd 0x26042754b1f8dde) (w 0x195c4b584669643 0x1a324b5c5a70866 0x13aa591c5a70866 0x16942ed4b258e3e)) (q (w 0x2ca6153865d164f 0xe340a98b210cb5 0x2cae386846c9643 0x196c3b085e909d5) (w 0x6c448683d08bd3 0x2c7658e84cc965b 0x7da597c10d09a5 0x2740e14b318072))) (q (q (w 0xfc07789e69667 0x13d427c806f09a2 0x2c862848b20966b 0xf7c1ed827d05c9) (w 0x5e40ba89e6966f 0xb5c1ce83dc93cf 0x2cee2d385ce9673 0x17b42f28ad10ec1)) (q (w 0x2b8433345e58a12 0x13ea570c6190bdb 0x134259ec42d028a 0x57456b4b3f892e) (w 0xcdc30386409683 0x20e25a2c65b1687 0x20ec5a3c84f0c4e 0x2ad63038ab49693)))) (q (q (q (w 0x17a628481530bd1 0x2d2e1ea86870ba9 0x13aa5a6ca430ba9 0xf725a7c14d0a12) (w 0xec26a4b51854e 0x101c24b84cc96a7 0x2c025abc4e916ab 0x1c4c24e4b019092)) (q (w 0x2d6621984e88e27 0x15025adc0270811 0x4842684b5d92de 0x14b4297840496bf) (w 0x185425084c896c3 0x2d96123814096c7 0x2d6e2348b5b08cd 0x195a5b3c1eb07a1))) (q (q (w 0x2d5c4824b698b4e 0x133407984ae96d7 0x16242bb4b6d89a6 0x13aa5b7c40b0b8a) (w 0xb841ee4b71892e 0x2dd6205857696e7 0x17625bbc0e10939 0x134a5bcc5db084a)) (q (w 0x1be439d4b7b8242 0x16740708557093a 0x260c3c18a9509d2 0x20f25bec6570eee) (w 0x2dfe15382e107aa 0x2dde54a8b7709d1 0x11dc2ed8b7f0f19 0x1c345ad846f0a7e)))))))) (q (q (q (q (q (q (q (w 0x2ddc39287210dde 0x1ac41f987010e2a 0x20fc4238b7d0b56 0x24ea1f9c4330b8a) (w 0xb842ee453f881e 0x9c0708af8908f 0x13b4274859d00ae 0xfc45ad4af988d2)) (q (w 0x19e438a8701093a 0x15c01380e10012 0x119c23484ed09d2 0x150439489c91306) (w 0x2dde09081bc8013 0xf7a5bfc3ad0029 0x16421b4b8185c2 0x2a8a5c1c46b08ce))) (q (q (w 0x202e40581270246 0x2a8e32684a71669 0x1d1a000c0010811 0x19344524b358d0a) (w 0x2e1e20584cc970b 0x2e261e889710a85 0x2e2e2bf84210af1 0x2e361bd83a904c1)) (q (w 0x134a5c7c3a106f1 0xc5417f4b91881e 0x6c25c9c37b06f2 0x5b41bc4b9592fa) (w 0x16042038576972f 0x1dee07c877a9733 0xf6c0a089df0285 0x2e6e20f8b6c93bf)))) (q (q (q (w 0x102c5b64b9d87f6 0x129c5c34b9f87f6 0x17142c48a649743 0x43459f4ba387f2) (w 0x2e9e21684fa974b 0x2d3e35389d1169d 0x1da2592cb250361 0xfec52047698d0a)) (q (w 0x27ee15389fa9753 0x10125d5c33707a1 0x2ebe28f8bad8a36 0x196c19b86070c7d) (w 0x1cac377877907a2 0x2a9c23785450e66 0x2ec60938b90954f 0x26a2553c587154d))) (q (q (w 0x174a382cb830e0a 0x19725c1c4690e12 0xe342a28bb392c6 0x1041124bb58a1e) (w 0x2c32020c5790aee 0x11d44268b0d8b8a 0xf525dbc84908de 0x164c2024bb9866e)) (q (w 0x2dd62c68b748b27 0xf7a5dcc6ef1771 0x13145204bbb86aa 0x2efe2c38ab7177b) (w 0x2c7621684f11639 0x19125e0c35507b5 0x2acc0204bc386aa 0x2f1e1c283d0978b))))) (q (q (q (q (w 0x13e25e4c7450b09 0xe141e94bcb82d6 0x2f3e32488a4979b 0x15ec01e82370449) (w 0x2f4e3228bd189a6 0x3d417f4bd58816 0x29025ebc37506f2 0x15da5ecc3fb084a)) (q (w 0x290c2e74bdb8b02 0x1de439689f30cae 0xc8c30f4a438e56 0x2f7e30c863c97bb) (w 0x13aa5a4c3fb1691 0x2ba42ea4be18e46 0x2f8e521854495d3 0xee45804be58b4e))) (q (q (w 0x18645b64be7876e 0x2dae4c18b6a97d3 0x298a21ac4990869 0x5140df4499870a) (w 0x2fae21084cc94c7 0x18fa5f6c4ad0c09 0x150c30987331772 0xb6416f81eb1602)) (q (w 0x211c2ee883d054e 0x11dc426878d0b8a 0x20fc004846f08ea 0x21445a385e11012) (w 0x1c761c2871c9773 0x2fbe2dc82d90bbd 0x1f325f8c385154d 0x13fc283866b17ce)))) (q (q (q (w 0x2dae4e48b6a97e7 0x169c2e78bf58eb2 0x2fde282843308ea 0x2fdc5fcc5871099) (w 0x2fde2c0884b10a2 0x13a25fdc72f0a89 0x2df44c18bfd8966 0x290c32b85410eee)) (q (w 0x141421984750b4e 0xd5c2dc8b0097ff 0x11bc3d78a650bae 0x202441f80091772) (w 0x10cc5a385e110a2 0x171442985051096 0x2df42d283f28013 0x2d1c2f084dd09b2))) (q (q (w 0x16721f9c5050866 0x1bbc3c183d513f6 0x1e324fdc7330e52 0x11bc23b8a6517de) (w 0x1fac0ec89fb0a8a 0x20f42aa85f316be 0xd5c1aa80411602 0x171400483f30f5e)) (q (w 0xcdc30985050866 0x181c5ff884d0c8a 0x212c4298bf70c7a 0x264288b470bc2) (w 0x20f21f9cb6b0e51 0x2c043e683b303ca 0x1fa23c6c31b17ce 0x173c202875915ea)))))) (q (q (q (q (q (w 0x19ac33485a508ba 0x16341f985450f1a 0x10cc424884108ea 0x160453386410c8e) (w 0x21445a3860f0c7a 0x1e361be8b1e87e7 0x18f442583f317f1 0x21445a380090c1e)) (q (w 0x183c3238a6717e6 0x21144288b470012 0xfce08981b08013 0x114e22e845309e9) (w 0x2ad241ec16f0349 0x15b442685fd0b4e 0x212c2c08bb70b0e 0x27ee26684ff10a6))) (q (q (w 0x279c3e681cd0fd5 0x272458e8a3502de 0x151432b880b0eee 0x13fc31e8a430c0e) (w 0x129c268803f1546 0x1f3642985a708ea 0x102c58684570809 0x1f34426863d0c22)) (q (w 0x2a8c25384cd13f6 0x193442588491082 0x1d7a3e6c851168e 0x210455184a717d6) (w 0x1f34307863d1092 0x21445a380091086 0x11d459d4009908a 0x184c17c86008f9b)))) (q (q (q (w 0x242c6883a8fd7 0xf62405c851168e 0x1e0c57c4845873a 0x195c3bb89c91306) (w 0x212c2d3843312d6 0x214c2f08809107e 0x2d1c405863d0c0e 0x20ea404c84310a2)) (q (w 0x244048b471742 0x202e23785509013 0x2e8a404c0091012 0x2024426883f94ae) (w 0x20ec5a488491082 0x1532404c009168e 0x2024004884189fe 0x212600581289013))) (q (q (w 0x183c425c58d0c79 0x2441d8809109b 0x17a2004c851168e 0x2f741ed45e9871a) (w 0x214609289ee9013 0x1012429c61d0c81 0xcdc321496b95c2 0x27be0ae81b693cf)) (q (w 0x1a124fdc3fb0a65 0x251a551c2b9057a 0x1d9c3064ab58606 0x2cfc27547678df6) (w 0x18363b4860c95c3 0xc3e18784b90ecd 0x195a3b3c6110bf9 0x1342187c65d061e))))) (q (q (q (q (w 0x8f42ee47698956 0x2be618a82fc95eb 0x6da53cc58b14f1 0x2c760ae84ed0e3e) (w 0x2f2a58fc0371721 0x19125a3c64d095a 0x8925a4c58f06ae 0x1cbc2ea4b7d846a)) (q (w 0x14de23e85371743 0xdda5d1c4ab0999 0x47409e4bb7928a 0x1c8e39183689773) (w 0x1902278c4f10999 0x44c5384bcb8c36 0x2fae262840497cf 0x1d3a5f7c6170cd5))) (q (q (w 0x1f2c5774bf38e1e 0x2fde2c385768f97 0x19a25fcc64d1481 0xc8c31f4bff8502) (w 0x2e865d085469803 0x7da601c2490b3d 0x1262602c03d01e6 0x12ec18444998a0a)) (q (w 0x63c117826d0896 0x584407426d8322 0x112e1a3886a8613 0x2f3225dc1210f61) (w 0x12ea603c50512e6 0xa8a25dc86b09be 0x49c0e14c09859e 0xc260b183089817)))) (q (q (q (w 0x2172606c687146d 0xd1c5c44c0f8866 0x564341434789be 0xe3c1e84c1182aa) (w 0xf44185865a9827 0xab433f430b871e 0x286c5e64c158552 0x56c3404c17870a)) (q (w 0x14942024c1982ae 0x193c4524c1b8a52 0xaa41568204983b 0xde418a837a983f) (w 0x6400a880e9843 0xa645be4c2390c6 0x3c61142998072 0x2f6e2aa8bda96fb))) (q (q (w 0xa8204fc09f0545 0xac46034c2385a6 0xb1c1504c2583da 0xa8c50b82a4984f) (w 0x30a61108578942f 0x30ae2a1898509d1 0x30b60bb8173101d 0x2df24e5c9cb08d1)) (q (w 0xd441ef4b7d90c6 0xf6a618c2db185f 0xb545764c338696 0x30d617d837695db) (w 0x30de1d883ad16f9 0x30e60d480e90359 0x34412384291525 0x203c4a28bec9877))))))) (q (q (q (q (q (q (w 0x184c2ff4bed90b6 0x18dc32b4c3d85f2 0x30fe110829c8c6f 0x31061ce839b16f9) (w 0x3d61bc80f506e9 0x2df2621c15313ed 0x6ca622c34b06a2 0x78c3e44c47829a)) (q (w 0x27dc36f8a329893 0x2ef431e46df871a 0x133460284d2977b 0x3c401b81fa980b) (w 0x2b263288ac89897 0x1d4e51b824f0ea5 0xf1250dca1b07a5 0x7ea626c27d062a))) (q (q (w 0xc6417e4c4f81e2 0x24b2628c6050bfa 0x16b432c492d8956 0x271e09289c698a7) (w 0x181262ac4a70c09 0x315e25385fd0632 0x181262cc2691419 0x316e2538c5705fa)) (q (w 0x30361608c0d1799 0xa9262ec43d09ed 0x89262fc1f903ee 0x8ee2bb857f0476) (w 0xda2630c1eb0f71 0x5e450a4c638db2 0x1b6636c8364942b 0x1eb2632c125037d)))) (q (q (q (w 0x5e40e04c67824a 0x31ae29081a898d3 0x316a636c40b0809 0x1cbc2a44c5b8c9a) (w 0x11742994549946e 0x1b7a637c66b0cd2 0xad43c84c718a1e 0x181c57e85d098e7)) (q (w 0x2bf632286410b02 0x2b624f8c9f111c5 0xec2bf4c758566 0x19441bc40398072) (w 0x2e365c6837698ef 0xd9263cc5870af1 0x63a63dc2eb0712 0x1e2207ec14f01fa))) (q (q (w 0x175263ec08f012e 0x272c2a34c7f88f2 0xe4c3ec49cb88ea 0x1fc40eb87929903) (w 0x129c2fe4c839116 0x321e0b281be990b 0x2792644c50f0a85 0x11d42344c8b8226)) (q (w 0x323e04b87f0991b 0x1b0612a86810d81 0x32463d182cf1125 0x1bfa589c64b1625) (w 0x324e46f8015001e 0x325616482c3001d 0x21ec00a800f1025 0x5ec328837a992f))))) (q (q (q (q (w 0x47c05281c29933 0x32760ba89ae9937 0x11a264fc5c90541 0x2c3a650c4ed0eae) (w 0x7dc14e4ca38866 0x86400a800f03f2 0xa740338b30994b 0x6464b4b318542)) (q (w 0xdcc32782fe992f 0x5dc1bc4ca786f2 0x3d45984ca984b6 0x329600c8ca49957) (w 0x12ba655ccab06f1 0x1b8a279c4f3097e 0x32b63fe800f002a 0x10cc51b870908d1))) (q (q (w 0x32b2657c4790e13 0x205a656c7fd0032 0x223400780150032 0x171c1638b309963) (w 0x32d605288169967 0x1774501c4591405 0x28c65a4cb78bb2 0x5cc0bb8816996b)) (q (w 0x32ee2e48a169973 0xa7265ec31b06e9 0x15fa65fc23d046e 0xea45eb4cc1880e) (w 0x3316537843c9987 0x12c09e4cc789fa 0x11742e385c08097 0x2554335866904c2)))) (q (q (q (w 0x171c13049558ce2 0x1314336827b0b82 0x25564aa867107fe 0x32f2664c65109f5) (w 0x141c3f24cbd8626 0x5cc4104ccb8a0a 0x1752666c87702ee 0x10cc5734bfb97f6)) (q (w 0x230c26f87b8999f 0x334e52b85dc99a3 0x155a66ac9c908d1 0x119a66bc6850e7a) (w 0x10cc2344cd98866 0x33760b08c6499b7 0x72632c17318c9 0x337e05280a10146))) (q (q (w 0x1c82670c4a9198d 0x2cae27484071656 0x338e1a68353001d 0x31da672c5710c79) (w 0xec0e24c7782f6 0x193c61a4ce789a6 0x1f5c28788c4986b 0x1a41bc4ccb9996)) (q (w 0x14e2674c1770382 0xdca675c54d14ba 0x312c1bb4ced8626 0x183c3344c4b8382) (w 0xdcc0788ca699df 0x312e6748c4a99e3 0x1e3a679c06b1469 0xe6c1ed4cf5811e)))))) (q (q (q (q (q (w 0x19cc1b882a499ef 0x33ee22e85c099f3 0x1eb267ec23f0275 0x181c5814cff98ca) (w 0x4c4948cc69607 0xfe41fd85389253 0x27d666589f49a03 0xf7a681cd010a99)) (q (w 0x169c3ff4d0586a6 0x19a467d866a9a0f 0x134401f812899f7 0x193c2ac85789a13) (w 0x120424384049a17 0x124c1fc84949a1b 0x12561ff848e8927 0x98a687c4750a89))) (q (q (w 0x83465f82a300d2 0x4f211bc23d046e 0xfd441f4cbf809e 0x8402243f587f6) (w 0x2d42a3846b083a 0x17142ec402188ee 0x2f8205ac587008b 0x15b4266483f82a6)) (q (w 0x606037818097c3 0x200c688c6270fd9 0x345652b854a9a27 0x18fa68bc64b1149) (w 0x346630d866f0636 0x13b268dc4330fed 0x12242024d1d8866 0x15342628cea9a3f)))) (q (q (q (w 0x5c432884f89a43 0x3496127859e9a47 0x15e2693c5050fed 0x16342024d298b1e) (w 0x34b6037818a9a57 0xefe1df82130781 0xf065b083b90cdd 0x2faa4e1c6471385)) (q (w 0x154452e854d084a 0xfec1ff849097d7 0x2904698c54b1a5f 0x5e40fb4d33977a) (w 0x10cc4774d3582ea 0x34e607b84d09a6f 0x34ee16183b307b1 0x14269ec0690539))) (q (q (w 0xeb46564d3f884e 0x34f41514d418762 0xb7416b8cac9a7b 0x35162c389aa9a87) (w 0x32b26a3c48b18f9 0x317a6a4c353069a 0x165465b4d4b824a 0xfce0e383f29a9b)) (q (w 0x338c00a80190e6d 0x353e1a9834d11ae 0x87a677c64719dd 0x1d0435d86b1000e) (w 0x157411685850e7e 0x35461aa8aa4800f 0x1fe26a9c42300a1 0x250e4a1878903da))))) (q (q (q (q (w 0x355616e82d716f9 0x2df26abc47510cd 0x15326acc2d505b6 0x34341724d5b8a2e) (w 0x4140a14d5d94ae 0x358623a85469abf 0x25d2635c16718d5 0x203a4bac38303ca)) (q (w 0x19b208dc11b023e 0x358e230807f0776 0x13ca2acc3ef0ab1 0x159c2e144f381ee) (w 0x2b4e2e28ad28b87 0x29e24a1c9431905 0x193462a4a798b8a 0x244630a891098ab))) (q (q (w 0x30f23b7c0190edd 0x172461f4c3d8c9e 0x320e08f8b32987f 0x29d2685c6711a15) (w 0x27ac5604a759336 0xf961f287129583 0x2faa360c1f10d81 0x8541e047138aca)) (q (w 0x24a60ba89288783 0x29325f5c20d1a99 0x193c5f64a4d8016 0x2b2e3238aca97db) (w 0x2a9a040c0811ac5 0x2c0564aa78b8a 0x193462b40ab8156 0x1dbe10c876e815b)))) (q (q (q (w 0x2d8a5c7c64b171d 0x19245fc4b638a5a 0x17961c685e497f3 0x2021a3c1eb068d) (w 0x9ec2e0408188be 0x35361af884498af 0x358e46981cd0fc9 0x17fa64bc87b192d)) (q (w 0x2d4a40cc8190c42 0x30041ed4b53806e 0x25bc2a14c01869a 0x359e23b87a69acb) (w 0x35a62b285670bb1 0x35ae39587791465 0x1f4a6b6c5a70b3d 0x1b45984d6f83be))) (q (q (w 0x35ce0b181c09ae3 0x19343394d758146 0x2cd659a85849aef 0x18fa6bcc5590aed) (w 0x11e43cd4d7b8b0e 0x35fe05081c29afb 0x317a6c0cd4107b5 0x325400a8d838032)) (q (w 0x325616182c90432 0x3c00a80190e69 0x10cc2774d8591c6 0x362621985a29b0f) (w 0x168a6c5c5c70d71 0x10cc66a474d8e9a 0x5400c81fc9b1b 0x7da6c7c563001e))))))))) (q (q (q (q (q (q (q (q (w 0x130430f4d918032 0x364e23c87a28c3f 0x343a6cac4a7007d 0x4443414d6b9ad6) (w 0x19440b884fa9b2f 0x28cc33b8a369b33 0x367623a8be29b37 0x1b8a6cfc64b0cd1)) (q (w 0x10943224da180ce 0x368601b8da09b47 0x1b8a6d2c2b50f11 0x1d6451b4da781de) (w 0x13ac581865a9b53 0xd4c2c786449607 0x153411f89de9b57 0xd4c31f4dad87be))) (q (q (w 0x2fde3388bf69b5f 0x18fc6d7834d1b1d 0x36c62e482609b5f 0x36ce32583a506ed) (w 0x36d603680711469 0x1902631cc630521 0x49c6334db786b2 0x26564ca83ce98cf)) (q (w 0x1ef400a80190f59 0x1cda6dcc7bd001e 0x235c00c8015001e 0x6400781f89b77) (w 0x36fe0a587d69b7b 0x35526e0c64b06e9 0x186c00c8c930c4e 0x2ab46bd85690c1e)))) (q (q (q (w 0x324a556c3d905ae 0x363c3b789c30c4e 0xecc31589f10032 0xecc5be8aad075e) (w 0x29e24f8caad075e 0x2ab42ca863f0cc2 0x183c31f466193e2 0x28961278a2493e3)) (q (w 0x36fa53cc433116d 0xfa42664aad82ba 0x189c5be4c9387da 0x6400786ff1aab) (w 0x1dbc4e18d7b802a 0xd342db8d8f0ace 0x29c26dfc66106a6 0x17140204dc38866))) (q (q (w 0x37061d08dc09b8b 0xa2c6e2c5871b89 0xd341a98d8f1b8f 0x35a46524dc98cc2) (w 0x372458082d10b8e 0x2c063308353069a 0x4420284bf007d 0x372e2e380089b93)) (q (w 0x19a431d82d70089 0x36fc58083b30cc2 0x21541278864808b 0x19c42c385d88cc3) (w 0x36fc58082d7008a 0x19a6313885c808b 0x2082580c62710bd 0x36fe00a8019001e))))) (q (q (q (q (w 0x37360f181df0f09 0x373e47b862710d5 0x373c311862510d1 0x54c0ae87c89b9f) (w 0x374e0a687d09ba3 0x1e6a6eaccdb10c9 0x24f26ebc1cf03a6 0x726ecc291126a)) (q (w 0x23246df4ddb802a 0xa444bd84689b7f 0x37760458dd892f7 0x17142bc4ddf83ae) (w 0x108621088fc9bc3 0x23f26f1c41f11f9 0x108420287e90ada 0x193427c8a6f145a))) (q (q (w 0x25c4904421894e 0xfca6f2cd0f1243 0x8f46df4de78296 0x37ae01b81be9bd3) (w 0xf426f6c2b307a5 0x16126f7c33d03a2 0x48c0fc4df1845a 0xd3c0944df3823a)) (q (w 0x27b26fac0130016 0x25c4f749ed812e 0xac404589e493df 0x190438986449bef) (w 0x109c05e80508e27 0x15a42b2863c817b 0x28c448188909bf3 0x153432f8d209bf7)))) (q (q (q (w 0x32c11f82e28cbf 0xb3c1ee42e3819a 0x308e0508c229a43 0x13b26fec2d507b9) (w 0xa040664dff8e46 0x142c37d4e01850e 0xe3e1c78ae49c07 0x1bf2572cc4b037d)) (q (w 0x2a72625c50d0a16 0x14347014a9d89b6 0x1b6636c828e9c07 0x1826304860b19ad) (w 0xa3c1488025043d 0x173c20d8546804b 0x18dc2a0447b88f6 0x27cc23a8a368c17))) (q (q (w 0xf9231bc3d30dd6 0x1d40d14e0581c2 0x3826124836a9c0f 0x16ca705c0a10381) (w 0x14142a245b3889a 0x1a0c38184089c1b 0x38460b18a5a9c1f 0x27f43bf86351ac9)) (q (w 0x18b45c44d658cb6 0x168a5c4cd650c5e 0x1b5c3c18369167a 0x5660ac8674967b) (w 0x32da694c2211a51 0x25226b2c0b504f6 0x14946864e13854e 0x31fa70ac5510a9a)))))) (q (q (q (q (q (w 0x166c2764c7f8582 0x9245354e178cba 0x386e4b08a569c33 0x2c0e3bc89d11605) (w 0x30ca70ec5c70ce5 0x1ca46874e1f875a 0x184c1a686409c43 0x383623e8e0c9c47)) (q (w 0x19d2712cd0d0aa1 0x24c33a4e27822e 0x38ae15383d29c53 0x38b60ae85051729) (w 0x38be21484270bb9 0x154a718c71f1501 0x183c3354e339a1a 0xca41b34e358c8e))) (q (q (w 0x421b4e3787a2 0xa3c19783648003 0x1b6221bc91b0dae 0x1b944a483290656) (w 0x56221bc385086e 0x454713415582aa 0x1b661a683da82b3 0x1612713c5050cb5)) (q (w 0x9c42e985d10832 0x122c2a74e3984d6 0x38f64c7854c9c77 0x2c0a71fc9350521) (w 0x5744ce850502ba 0x390e2198abc9c83 0x18de1c282b30c6d 0x176c2ee85b90b25)))) (q (q (q (w 0x16e62418d1e8b27 0x93c1b245938b26 0xd9406f8ab49a3f 0x11d42ea40df86d2) (w 0x177255ac9f306cb 0x24f2244c5890912 0x1c6424e4589812e 0x28ae2198a2a9c8b)) (q (w 0x6b2631c24f18c5 0x23c1484e4780fa 0x14144614e498562 0x9745cb4e4b91f6) (w 0x1bec224865c972f 0xa52224c339183e 0x2249ac1b5126a 0x9f405a4c1f8546))) (q (q (w 0xc643204e4d850a 0x39462c388669c9f 0x1e82214c42900a1 0x29b2729c47708ea) (w 0x163c2be4a6d829a 0x95c16282a09cab 0x396604b87ec9caf 0x112e50c844b0f61)) (q (w 0xd0650c83410f69 0x6d250cc5870c89 0x546de4e5b812e 0x159c6cf4dbd8432) (w 0xd3c3204e5d8ad2 0x540c14e5f8c36 0xe946df4e618032 0x141c5364e638752))))) (q (q (q (q (w 0xac404786c494db 0x1e9419f878e9ccb 0x399e1e983d10562 0x1e4a557c2b3155d) (w 0x1cbc6874e69811e 0x2a62736caaf1cd7 0x2fea737cd0f0e5e 0x10cc54a4bfb88ea)) (q (w 0x1e9c28287989ce3 0x176c22b848e9ce7 0x349c4034e7596f2 0x246c19982929a4f) (w 0xe4c47a4e778dca 0x53445f4e798fbe 0x25c44984e7b8fbe 0x36f41bd4e7d9a1e))) (q (q (w 0x18943d24e7f8ede 0x230c312885c9d03 0x23ec312886c9d07 0x38c67188c469d0b) (w 0x1512743c6250fc5 0x24bc6234e8989fe 0x21b423b8c249d17 0x1b541a44c258f1e)) (q (w 0x3a06740878e9d1b 0x1f3a720c3851c81 0x1a440104e879d0e 0xfbc1f485768043) (w 0x2c00681828d23 0xf444988e788307 0x3a461c78c4a9d1f 0x376e00780191bb5)))) (q (q (q (w 0x3a4e005800d0315 0x215274ac37d0511 0x1fc0d24e9782ba 0x118c61c8d2c9d33) (w 0x146c08381a49873 0x3a6e082813a9a5b 0x27b274eca1d11d9 0x279274fc32b065a)) (q (w 0x3a7c1ea8e779cee 0x2eae3728baa9d43 0x2e2208cc6990231 0x7bc14a46998a0a) (w 0x1b9471b41ef83e2 0x38de353890b1312 0x6a2751c0750195 0x1a7c0af4c399872))) (q (q (w 0x1e1a0afc0e10cfa 0x200233ec1e503da 0x1a7e2c08d450f9a 0x10d6276843509d5) (w 0x3a961a786130c81 0xdda753c4c70279 0x25c46874ea985f2 0x3ab608381429d57)) (q (w 0x5400780190e4d 0xd5c2c7863e9d5f 0x6ee0b181ba9d63 0x5400780190e2d) (w 0x206c44c89249d67 0xa1465b48999172 0x141445e49258bb2 0xa0c0d24eb591de))))))) (q (q (q (q (q (q (w 0x184c31f4eb7877a 0x3aee3ab8abc9d73 0x280275ec1cd0fa5 0x16d45694a01849e) (w 0x2a062838a809d7f 0x1d36127874d1579 0x195a760c2850bb1 0x5b440b4ec39302)) (q (w 0x3b1e13a8dbc9d8b 0x325a764c14b0365 0x3a2c3924ecb85b6 0x25c54081cd1d17) (w 0x10cc0a68b089503 0x3b3e16b8d8e9d9b 0x3b461d983af1b1d 0x3b4e441824f11d9))) (q (q (w 0xd4462286251b09 0x25f46234ed58696 0x163c7684c478a0e 0x7340eb87869daf) (w 0xecc1d78d849db3 0x84c1d78cfa9db7 0x36966d288009dbb 0x23ec3f18c431185)) (q (w 0x27da621c88311da 0x23ec3f188050296 0x358c4034edf9106 0x21fc12788e89ac7) (w 0x3a2e7458aee9dc3 0x312676c8c490f11 0x1fbc40387531001 0x31ce639887e9dc7)))) (q (q (q (w 0x3b52772c1cd1515 0x18944414ed586aa 0x1f62774c8551dcf 0x1ddc5194eeb8392) (w 0x3bbe1ce8dfc9ddb 0x3bc63e081eb1121 0x3bce0ec81d30f69 0x3bd60ec81eb0f55)) (q (w 0x3bde433862511e5 0x6400a800f1039 0x1e1416a8db89df3 0x1ea277dc1d703a6) (w 0x1f2277ec1d3039a 0x3bf677e87ab03be 0x220a759c8db1d65 0x3be277fc8c302ba))) (q (q (w 0x137c3c24ef99176 0x150c2a284770f4a 0x3c0e6de8dc09e03 0x1e1a782c79d1bb5) (w 0x3c1e6e687a903d2 0x3c266dc81df1d5d 0x1f8a785c3b31bf9 0xb847594f0d8a1e)) (q (w 0x3c3447d4f0f85aa 0x3c4616d8d049e1b 0x3c4e0eb81e90f55 0x3c4c3c481d30f09) (w 0x3c5604787989e27 0x3c5e3e081df0fbd 0x3c246dc81df0fb5 0x6cc38f8d1c9e13))))) (q (q (q (q (w 0x42278dc1451e33 0x3c760d181a9098e 0x3be278fc2d507ad 0x270a790c3b1075a) (w 0x15cc47e4f238ede 0x3c7e1d88f1e9e4b 0x6aa793c4570a61 0x32da794c3b100f2)) (q (w 0x5743c84f2b8b16 0x6d40d8808b0f32 0x2dfe1d88b7e9e5b 0x1e8a76fcedf11d9) (w 0x25c4e54f2f88ee 0x221412788ee9397 0x3cce21988ea9e63 0x3352490c9211ac1))) (q (q (w 0x1db266ac72908ee 0x3c6c84f358b8a 0x33ea6c8c0150432 0xb747954bff97fe) (w 0x387c6ed4f37841a 0x1e760eb8ed90f3a 0x1f126edcb7f07ad 0x2e642ea4ed98c46)) (q (w 0xa9c1eb4b9988d6 0x3cee2198dfe9e73 0x3cf654589150fad 0x22fa757c7db1d5d) (w 0x2646344f3f9466 0x16f422c8e0098d3 0x17ec2bd45bd8b7e 0xb5c76083dc9c03)))) (q (q (q (w 0x33421380529d83 0x1ac0544f418192 0x27761d889dc9e87 0x1e927a2cd39037d) (w 0x23c3d14f47811e 0xc601880bc9e93 0x37ea05ec64d1909 0x6e46d04c858516)) (q (w 0x319e0908c669b43 0x3c3a210c5650841 0x37e45fc4dfb85b6 0xfd61fe83f497f3) (w 0x308a3f5c64f0fd5 0x17142444c238b8e 0x36b61a88dac8913 0x2b2a77dcefb1de5))) (q (q (w 0xff45ec4acb8a46 0x2e363258b8c87fb 0x182259ac55d1669 0x157c2d9460983ea) (w 0x2f660ea8df68b67 0x38e26fbc1c91d99 0x7cc5274e398406 0x164e10a8592949f)) (q (w 0x2b2a6d0c0ef1b41 0x15843044acb8c2a 0xb6616c85928c13 0x311a2c9c1cd14d9) (w 0x17145f84a6d839a 0x311e23b846897e3 0x36f224ac3fb0929 0x1dbc7814ecd84f6)))))) (q (q (q (q (q (w 0x1e440f487b29e07 0x1e440478c469e1f 0x3d3613a82609e97 0x232a7a7c1530fb9) (w 0x5c45664f518b4e 0x3d561f685fc9ea7 0x1f927abce111041 0x73c3c34f5982a6)) (q (w 0x3d761d88d849eb7 0x1f92547ca8f0f55 0x1f7a7afc807038e 0x36fa7b0c801038e) (w 0x71c7ad4f63875a 0x156c66b4f5b951e 0x3d9623c875299af 0x1fe2717ce2f00a1))) (q (q (w 0x3126624879b1dd6 0x3bae2a88d3f0285 0x268258bc2cf162d 0x3d843e049a18762) (w 0x3d9e47f88cc9ec3 0x2cba7b4c1c70fb1 0x2b540c44b2f880e 0xad47b24f6b837e)) (q (w 0x1e2423c8ee29ecb 0x369663e87ff1b4a 0xd9a771c5091605 0x3dbe1c68f6d8296) (w 0x294e4dd8a531a19 0x10126d2cda51001 0x29746364b87970e 0x10127b8c9bb09a6)))) (q (q (q (w 0x3dce288851307ea 0x3cea7bac7e91581 0x93c1c68dd10a12 0x1f2440387ff0fee) (w 0xc10f4f778fde 0x7cc34789470d7a 0x156c2af8d248007 0x9ac18282290006)) (q (w 0x25045008369052a 0x26243a586c9049e 0xe0ae86a70d56 0x28020f9c16d06e5) (w 0x76c3c4422985d2 0x9ae7ad8a8f0f92 0x3472182c2c907bd 0x54c2838d0f130a))) (q (q (w 0x25c00185888ab7 0x1af6295854c8007 0x33ca547c43312f5 0x3d6e6da82a11662) (w 0x9e615082791e81 0x3de67798ef50fe1 0x337a7bdc1e90f25 0x1eca65accb503da)) (q (w 0x1c5a7bec86f03d6 0x14145194f7f9c22 0x3e0e23a8cd89f03 0x7343e981691d89) (w 0x2b92762ccb90fe2 0xdf43624f8582ca 0x3e1e1bd83770492 0x3e260bb816d0f91))))) (q (q (q (q (w 0x3e2e0b981650e4d 0x1ccc31986ef1261 0x2e8615985471742 0x17547c6c6871261) (w 0x3e3e15986310c6a 0x1fc27bdcf7b0f69 0x141c6874ebd9d7a 0x3e4e25086009f23)) (q (w 0x3af40f281d90f91 0x3e5629084f89d7b 0x5a47cbc1d90dc5 0x205a7cccebd1d8a) (w 0x3741f24f979f2e 0x1d5c66c40dd8966 0x5cc0bb87349f37 0x3e7e1c28b889f3b))) (q (q (w 0x7ec5c64fa18a0a 0x7b40f587849f47 0x3e9e68e87fe9f4b 0x3b140bb81e51f15) (w 0x3af40b68f989d8b 0x3ea60f287269f33 0x1e4a7cac6491f29 0x19f633e87d303c6)) (q (w 0x1c9a720c9891c81 0x9741bd4fab83c2 0x3e4e30a8f929f5b 0x267e64a899f0029) (w 0x13d264ac4a109a1 0x130c09e4faf8872 0x3ec61fe84908987 0x159e2b285670bad)))) (q (q (q (w 0x13ea2ebc5c30bb5 0x29d27d9c43902fe 0xacc2e84faf9f5e 0x17247a184fa9f6b) (w 0x3bc62e4f438ce2 0x4a44dd4c5d8026 0x30327dbc0110036 0x23c7b24fb988f2)) (q (w 0x23c1c18c629f77 0x21943c7883910aa 0x5ec5724fbd8f9e 0x3f060f087849f7f) (w 0x6fa599c1271665 0x3f0e0908b5f09e6 0x3f160ee81e70f0d 0x1ea23b4c1250ed1))) (q (q (w 0xb046cd4fc19f82 0x133e20684ce9f8f 0xf6a7e4c3931465 0x31b24a5c6631296) (w 0x27f27e5c8fd1926 0x191431e83370c0e 0x19044a986029f9b 0x17fa7e7c6110942)) (q (w 0x291e3208a67148e 0x3f463c78c7f10cd 0x21f443f8fc91109 0x8d45f54fc98fa2) (w 0x37142c38de117d7 0x29241ae83de9bc3 0x18741ac86449fa7 0x171455b8ab30b0e)))))))) (q (q (q (q (q (q (q (w 0x12fc26286029fab 0x5cc0bb87169faf 0x3f6e60d854c9fb3 0x3f1a7eec1790dfd) (w 0x1a1c1e74fdf8726 0xfb400d8c509fc3 0x378c51c43ed87de 0x3f960a283669fc7)) (q (w 0x21527f3c17714b5 0x3fa6436886715d2 0x4f40a0831d0215 0x220c74e8c168217) (w 0x6227f5c62511f6 0x3aca428cceb10a2 0x121c1c28a2f1b36 0x82439b8987090a))) (q (q (w 0x204c1038c5f0416 0x11bc09381b91332 0xee01d89988373 0x6e44a784d30386) (w 0x13fc428852502c2 0x1d843e741b988ae 0xcd44e7885d10aa 0xf5437286d30dae)) (q (w 0x5410d832705d2 0x4c6598a27054a 0x58c1df806700da 0x3ef219ac5cb078e) (w 0x58c0a283351fd6 0xe146ff43358916 0x1e9c3c88433049e 0x24158879f0f32)))) (q (q (q (w 0x3f021dfc2a70542 0x122c1df83351f8a 0x1b40b1814509fe 0x112c1e3835b00ce) (w 0xd6e3128864866b 0xa940048e9d049e 0xba47eb8575077f 0x3f244f0836706d2)) (q (w 0x1b9437386d70ef2 0x191c33884ff07aa 0xacc77b46d38c9e 0x273e15382a10012) (w 0x281e4f08a07079d 0x32ce3d981dd0fa1 0x1b5c2ba83bf06d1 0xf3c17486e51fae))) (q (q (w 0x1b4c65989e1140e 0x13342258335139e 0x100c25f84c7021a 0x33ac32f81c30e36) (w 0x6e40b1806d00ce 0x51432786470ce2 0xd741ed41b98aa2 0x49c103820b102e)) (q (w 0x134a174c1c30e36 0xba46d0894f0076 0x214429281610332 0x26f201dc457035e) (w 0x1b40098b3105a2 0x23b47a38c6285d3 0x1e3c0478c62866b 0xcd619a862510ca))))) (q (q (q (q (w 0xd76743838d1d09 0x2314798808f151d 0xcd21dfc8ef0f4e 0x347219ac48b06ba) (w 0x21d443e86d39f36 0xa9c79b8fd2939f 0xba40048335137a 0x215a174c163028a)) (q (w 0xe346cd43418682 0x1f4c44788971122 0x2a3e59882a7059e 0x23ec47986df0fc5) (w 0x1b7c4334c6391da 0x368643688650f9e 0x3ef64778d1d1189 0x2463186251b41))) (q (q (w 0x273c1748491151e 0x1c6c25f84cd080e 0x1b40338d0119d6 0x6e401d801302c6) (w 0x193c323867109fe 0x154422b846f028a 0x18f42f884cc8077 0x3f3a0dcc425083e)) (q (w 0x18f400984cd0ada 0x101432f8851097e 0xec6fc81b91836 0x193c323855108ae) (w 0x6e631287348077 0xba662781fd1fad 0x6fc6758125024e 0x2662428c03b0c8e)))) (q (q (q (w 0x49409381f70de6 0x14942948551037e 0x214601d867110a2 0x10ea547cf591189) (w 0xd6c6214c6388a2 0x1b9448d86d71282 0xd6e77489e1079a 0x1ea21e6cf3f1179)) (q (w 0xac41ad8fc503c2 0x22f21adce810896 0x1c4436689411e9e 0x3ba4237833508d6) (w 0x15b47608cb7054e 0xd6c4de8a0b1fae 0x20ec4b084cd080e 0x12440908085097e))) (q (q (w 0x6fc0e08ceb1246 0x19c4680855114ba 0x296c009864f0c8e 0x25ea19ac03b10a2) (w 0xa9c1adc433049e 0x35a445d88d710f6 0xf3241dc46f14ae 0x1de44e88fbd09d6)) (q (w 0x13342fc85769887 0x124479fc425083e 0x248c04280091076 0x14946b985290aa2) (w 0xec4288a5b066a 0x1a5a01dc64f0ce2 0x99c2b08715045e 0x12d424e8bcd0616)))))) (q (q (q (q (q (w 0x225a19ac3d10cb6 0x1f4c444888f1946 0x34743ee45619122 0x27441b4838d0fae) (w 0x2ab479e86a71312 0x1f2465188008d2f 0xcd241dc7f70ffe 0xd9c0f8833581c6)) (q (w 0x26244f083691886 0x1a9c48586e50ef2 0x23bc6e188c483e3 0x276c7964851900e) (w 0x193c3238d471eee 0x3f5a6a3c48b08de 0x313c0538a170aea 0x50a796c64f0ce2))) (q (q (w 0xa9c19b8c3f1c5e 0x38be4f08bcd07a2 0xb447eb85751a79 0x1b9471789bd1416) (w 0x3cf434b890b0492 0x2479680131a12 0x131c33884ff1a8e 0x43452e84031b92)) (q (w 0x26ac245864f09a2 0x13342038d0112c2 0x15443238ceb097e 0x72c3c34d478076) (w 0x3b046c74e2f83aa 0x3f5c775856d0696 0x38bc4de8a0b1b5a 0x26ac6a3826b023a)))) (q (q (q (w 0x131c01d864f0ce2 0x134452e84031b92 0x154424584bf099a 0x191c6758d0112c2) (w 0x2a3c58d87a69a8f 0x122c6a389d30fca 0x101c2a8846f0b96 0x191c67584bf099a)) (q (w 0x29ac00449d38076 0x15842358085012e 0x1aac0f882490e1a 0x20ec5568f3d0d2e) (w 0x328c3dc41f190a2 0x20ec0e38f610f7e 0x25c60480088d2f 0x276c0db4851810a))) (q (q (w 0x282c7eb857510a2 0x72c2b08697023a 0x101c08681f11d0e 0x178433886470c9e) (w 0x7c641d8aad09fe 0x15b47e780f11fad 0x1344266864f0c7a 0x3e6c7de4575897e)) (q (w 0x7c447788c5151e 0xec27f89d30922 0x13442a8846f14ba 0x12fc2ba84cd080e) (w 0x191c675865f1a02 0x1f440a689ce83e3 0x101c0f887ef10ea 0x33ac23784bf099a))))) (q (q (q (q (w 0x193c32384ff0aa2 0x1894471403b8076 0x197e4318df903e3 0x1894476469794ae) (w 0x21462058c1a9077 0x3cfa4e7c15d09d5 0x197c60d49d38ce2 0xec2a889d313b7)) (q (w 0x274e04687a68077 0x1c7e48a871f139d 0x23b43df8385068d 0x301a1a3c8cb111e) (w 0x232c447879f08ee 0x2c6e24a8f2694d7 0x2c7c0b181b90611 0x2d7c0e181bf0956))) (q (q (w 0x384c2ed41b98242 0x1a3439285a50dde 0x30261c2867109d2 0x27244c1883308d9) (w 0x1ddc59489489067 0x2ca61c286710dca 0x2ca424b89071065 0x3a0c219844b1812)) (q (w 0x6e60dc8347137a 0xec323853509fe 0x191c3388567161a 0x3f5c4a58602868f) (w 0x13442b681251416 0x20ce3278647099a 0x23c7a386250f1d 0x13a439286cd1282)))) (q (q (q (w 0x20ec432494b8866 0x20ec4a58e829077 0x13fc41984971297 0xa9c1688009161a) (w 0xd1c4ee85c30bb6 0x159c541803b0a6a 0x175a1a3c6470ce2 0x10da2ebc9dd05c2)) (q (w 0x2c340dc4833849e 0x13fc2b383470bae 0x191c01d85350ce2 0x134409282e88373) (w 0x14c424a84bf1c22 0x14d45d881b908ae 0x33620dcc6470076 0x10cc4e4898316ae))) (q (q (w 0x225c0f6854485d3 0xefc4ea434791a6 0x27742e18e75054e 0x359c1748729068e) (w 0x14d433884ff0f4e 0x231447788d30b96 0x2ec43b4898693ab 0x6e44ea8b579c22)) (q (w 0x191c01d85350c9e 0x1c9458587a48373 0x26ac0ae8abd1f42 0x275621989c1137a) (w 0xcfc56b890b1651 0x223c476879f02ba 0x3a0c4ea87ff10ca 0xcfe27f8567161a))))))) (q (q (q (q (q (q (w 0x1eec53c8be70ff1 0x35124eac85f1196 0x1e7a585c433157a 0x260c58587ff1682) (w 0x3c043998729125e 0xcfa4eace8313aa 0x6e44a186711636 0x376219fc6470076)) (q (w 0x350c6dd8ef9049e 0x2752585c2dd054e 0xeb470f83db069a 0x2463e89dd1616) (w 0x375c3fc49d585a2 0x36fa585cf130f76 0x387c6a1879d8f3a 0x176c4ea82dd1616))) (q (q (w 0x13fc19f89dd0b86 0x159c54181b90a6a 0x191c338803b1636 0x23475d8c46867f) (w 0x23bc46287a70866 0x13fc19f88d3100e 0xcfe0dc803b0c8e 0x3e84594832d10d5)) (q (w 0x34744e08983137a 0x3a0c41d815d1b86 0x13fc2b38b0d1356 0xec32381b90ce2) (w 0x370c71688ca93ab 0x15d44d58e831653 0x12fc26284d1021a 0x275423784570a62)))) (q (q (q (w 0xec32381b909fe 0x2d060ec89bc93ab 0x7644474be79382 0x7644444c099196) (w 0x2c345f38d44988f 0x191c33885671506 0x159e01d81b913aa 0x22da369c15d0da5)) (q (w 0x26ac60486d3188e 0x131426684070aea 0x11bc22b8531097e 0x191c27f89d50ace) (w 0x26622b3c1b90076 0x2de43b784571fae 0x640078d8f002a 0x170c65b82450bae))) (q (q (w 0x2bb45c08d691492 0x15d6323867105c2 0x11bc29882d30ee1 0x16242a284bf0012) (w 0x434497872909a2 0x2af453887251306 0x231444b843303b2 0x159c469880711de)) (q (w 0x13fc0dc833f0aea 0x191c01d85350ce2 0x1e6c6be8c0c8373 0x2aea19fc88b119a) (w 0xcfc729856785d2 0x1e7c1608a6a867f 0xcfe19f888f11d2 0x22fc4448e531819))))) (q (q (q (q (w 0xcfc45b88bd0f32 0x343c1748728867f 0x208439b85d788ea 0x38445d8881d0e2e) (w 0x35f47e3433f867e 0x2334465879b070a 0x28cc3d047719116 0x240a4ccc38503da)) (q (w 0x205c51b81631246 0x1d643bb89991122 0x1e640f688889207 0x2ec417489029333) (w 0x223c0f6879e9207 0x1dc472989991206 0x240e1748eec8ee3 0x208439b8475070a))) (q (q (w 0x384440e8717102e 0x1da419f8bb10ee2 0x191c0dc853509fe 0x2604519433f8076) (w 0x29e43fc8385157a 0x222c46688b71196 0x1bbc5e388908ee3 0x370c55e8725065a)) (q (w 0x159c23a880110ce 0x290c74149998866 0x11d468789d58b4e 0x26664cc8a6b917e) (w 0x29c62d383851765 0x1cac0868b3f1885 0xe1423a8d0f172a 0x22f444788e902ba)))) (q (q (q (w 0x1dc432389990ffe 0x240e23a89029333 0x2a0e1c281d91002 0x8c420a83891669) (w 0x16843058a3304ce 0x1ca43bb8a370f9a 0x260c36989f31446 0x2af423a85a70e42)) (q (w 0x2a0c3f88891102a 0x311c3fb4a838866 0x2cfe60487fe9577 0x1dc44cc8abb1506) (w 0xec0dc84ff067e 0x1e9c5ab8806867f 0x11d42b381ed03b2 0x23bc46288f5112e))) (q (q (w 0x14d427f833f11a6 0xcfe0dc86470076 0x266600480851ec9 0x38444918d730f36) (w 0x2334465882102c6 0x11d47bf8e529507 0x159c4ea88be96af 0x17bc31e49d58a8a)) (q (w 0x17545cc883b0b02 0x1e7c0048085056a 0x58c70889231ae6 0x27cc4ea88e90e6e) (w 0x1514394872d1392 0x1da45d88a8316ae 0x125c4e749d58ce2 0x43439484d11306)))))) (q (q (q (q (q (w 0x1b625bcce2d0a8a 0x38640044b99875a 0x24f42c485a1010a 0x2c244978a230f36) (w 0x2af40ae87250e42 0x232c53c87f90b4e 0x3325d9c8cd116e 0x214004845f059e)) (q (w 0x12fc49e85890a62 0x43439284d1125e 0x394c4008dc3157a 0x159c219846f08ea) (w 0x29ae27f8a6b09fe 0x22f4474847516f1 0x27545d98a6b0ffe 0x191c29a867109fe))) (q (q (w 0x1341a889de93ab 0x4840f487c094d7 0x58c70881bf0f42 0x2c645194b798e2e) (w 0x1d643bb85d31633 0x26643cc4bb38b4e 0x58c7088d731246 0x2ec45d982e9103a)) (q (w 0x2f9e0f487be9333 0x38440df879f0242 0x2de44cc873702c6 0x1da45d88a8316ae) (w 0x35f458b80089333 0x1ddc5d98a2b1466 0x2af439089831446 0x232c53c87f90b4e)))) (q (q (q (w 0xf7a541c8cd116e 0x2bb46fd8b179daa 0x75c3e087a11c3e 0x2eca5abc80103a6) (w 0x2d5e5ab847505d2 0x3be45bcced5153d 0x1ee43cc8e1f15da 0x2d5c3fb81d303ae)) (q (w 0x2bb45358dba96af 0x75c3df879f1c3e 0x2a0c5ab87ff03a6 0x14d427f89d51332) (w 0xad41df49998c8e 0x38446b987a712ce 0x191c3b48bb1130e 0x2de441b43bf8c9e))) (q (q (w 0x1f1c3d38e1f15da 0xefc40381d303ae 0x231447a84750ace 0xcfc4cc88d311de) (w 0xec29a84ff0372 0x2ec440941b98c8e 0x7b42b3433f9c22 0x1da419f43bf88ee)) (q (w 0x2c34773433f8c9e 0x159c237887b10aa 0x1e4419f87ef03b2 0x14d427f886f077e) (w 0xec43b887d10ea 0xcfe32786470372 0x170c64b82dd0bb5 0x159c78789dd1c3e))))) (q (q (q (q (w 0x15d43c88b1b08ee 0x14d433884ff067e 0xec43b887d10ea 0xcfe32786470372) (w 0x28dc51983cb10dd 0xba43ac87771766 0xcfc43f84750ace 0x21dc43a887d110a)) (q (w 0x191c27f803b0372 0x223460d403b8c9e 0x71c3f841b98ac2 0x22174c7d30f6a) (w 0x7443d4433f849e 0x54c1c68dfe877f 0x318444445678866 0x223c0f587be8aeb))) (q (q (w 0x224423a85488b87 0x16b430644998932 0x8bc41488d9096a 0x2f1c5198e270cba) (w 0xd8a25ac3850616 0x12d44488a330b4e 0x347421984e90932 0x1e0c4c187330dde)) (q (w 0x150c39587790e52 0x22241c283cc8933 0x11d45ae877e896b 0x2b622a4c8bf096a) (w 0x23c4bd49998582 0x22fc721880093ab 0x10cc1b18d1c94d7 0x28da1b1c7831306)))) (q (q (q (w 0x27cc3bc8a839632 0x313a56cc72d0e56 0xb1c0044b0d824e 0x2c6e0e888869633) (w 0x229401dcc930075 0x2d766e5867296af 0x243a5bcc24f0acd 0x2c0a487cdef0226)) (q (w 0xec339499d933a 0xfe41fd85309607 0x168c57b84e89813 0x1b5c219824f1a3e) (w 0x2a257bc7831306 0x33542a24c47963e 0x318623b808f189f 0x1e6a651c613156d))) (q (q (w 0x33567d287bb03ce 0x6fc0e18163188d 0x350e66a8c478242 0x1e9a6a2c2dd1a09) (w 0xd1e4698d67068e 0x26726a3cabb116d 0x267637286e70dae 0x255e1b38957178d)) (q (w 0x1c8e0ae8723139d 0x36fa6b3c5551ee9 0x27ac5c34dd79492 0x27ac42884cc970f) (w 0x2b9c24b8e8710a3 0x20ec21985a71646 0x13fc4de8ef7070a 0x226ecc03b16ae)))))))))) (q (q (q (q (q (q (w 0x37647414e13934a 0x3bdc481883a9bb3 0xe1427f8e199382 0x18c43e64e43937a) (w 0x22f42a4877d13e6 0x22dc45f84b51186 0x2d5c27f8dd91c86 0x27cc5a88a368a93)) (q (w 0x13a4346872106fa 0x2e1c2a8849708de 0x2b9c74385250a52 0x20ec77b85a70866) (w 0x15245ab803b09fe 0x182c4188b348a93 0x173c51b841b0462 0x1ca43ac87770a82))) (q (q (w 0xe2c23a85a706c6 0x270477b883b0712 0x2d5c27f85491c32 0x121c2a845499d06) (w 0x2d4625582fc8d1b 0x14a46fc8d2b0c79 0x3b842b34d2b8a4a 0x37661b088e90fbe)) (q (w 0xacc1e783370e25 0x1c4e1c2899d1bb2 0x37665198af70eed 0x1c4c0a987dd0fbe) (w 0x13fc68081b9070a 0x102c2f98bd28373 0x34ac60d8b870b1a 0x6e4389c5250a52)))) (q (q (q (w 0x2d5c01d89a50012 0x2f420dcc5491bf2 0x15de32285770b92 0x196c4658ab50ef9) (w 0x2bf430385810b4e 0xf3c19b86410c8a 0x15b42ff4ab58566 0x3bc4090895309a6)) (q (w 0x190431e8337178e 0x1b943bb865b0c0e 0x1da446688e915ee 0x2bf61b089a50012) (w 0x232c32d84751699 0x1bac57b877913e6 0xacc55a86e50dce 0x2ad64d2800915fa))) (q (q (w 0x2ad44488dd9111d 0x2cd255ac9a50012 0x173c1578afd8836 0x1ca43ac8a370a82) (w 0x222c2d3836308ea 0xe2c40a8891111e 0x2455a83850712 0xd9a2e7c62b134a)) (q (w 0x1a2c6218369066a 0x258c68787330e56 0x11cc1f243359a1e 0x25bc2748545156b) (w 0x2d3637286ed1306 0x2f34185822f0c19 0x126425c8b4d178e 0x196c2d585ad0866))))) (q (q (q (q (w 0x11c455a45ab8cba 0x25bc27485450966 0x16ac3bb877f1306 0x2bf224cc4330932) (w 0x28dc2a087cd0462 0xd8c23a87290eb2 0x2244447888b0b4e 0xe141c4838b102a)) (q (w 0x1a2c06d83668463 0x1c9435389150932 0x29ac0ae8e4103b2 0x178441488d91002) (w 0xcd21b1c9031122 0x1ffc0ae81d9133a 0x178441288e9111e 0x1f342038bda866b))) (q (q (w 0x1e0c4f98cd90b3a 0x11d43bb877d1392 0xe262198a330b4e 0x173c3b883630669) (w 0xec27f81b90462 0x6e62a4862b16ae 0x3472118c0f112a5 0x347219ac5a71d86)) (q (w 0x18f21b1ca331302 0x126626287e90ad6 0x102c6d185f317a1 0x10145c38d2b0b1a) (w 0x37e44d284990a72 0x15243398a5d0aa2 0x15ac2ff45ab8076 0x1e7a2e7c63d1416)))) (q (q (q (w 0x2984576835517ce 0x23a44658dbb1a1e 0x1ddc3bf8af712de 0xcd438b460d8cb6) (w 0x5140b18bb10e6e 0xdf41ed83551e3a 0x117c2e786070c1a 0x269424c80090a62)) (q (w 0x1da41b084ff1b56 0x14d45cc803b0ce6 0x15240dc8b570b56 0x19cc24c8cea8ee3) (w 0x173c2b78ba28933 0x1df633985cf8c7a 0x1df430386130c19 0x2429a8dab09fe))) (q (q (w 0x18361b0803b134a 0x1df631e856d0bf9 0x169c51587490d3d 0x1a7e40087f90ffe) (w 0x155434582290bfd 0x10cc68e874d0e4a 0x44c594422982ba 0x1efc432847503a6)) (q (w 0x1a7c11488e91196 0x1d26320863d06aa 0x1a7c16a8bc31525 0x1a7e1b08da5195a) (w 0x1c9434583311401 0xcd468e8b1d10ce 0x1d3604b815d0866 0x20560e981131bc9)))))) (q (q (q (q (w 0xa9c3cf81d717f5 0x2f0c1eb8f1f0b02 0x219440a87bf06aa 0x1d3447488cb1b76) (w 0x14c422b845f0d3e 0x1d2430384c50c26 0x2694004860d06fa 0x14d46d5803b09fe)) (q (w 0x341c400460d9812 0x2d5c2d5860c8d3f 0x6e63b885490372 0x17f42ff834d16a1) (w 0x37e4389460d8c82 0xacc7094713934a 0x1d363be84cc8e93 0x2ec409081bb1039))) (q (q (w 0x343c55d85750ed2 0x1dfc160896f0f32 0x11d425a88bd1b36 0x13fc2d58535116e) (w 0x22241c28b57117e 0x58c78e47718372 0x207477c827f06aa 0x2ec45cc83dd07b6)) (q (w 0x1dfe6d58f210ed2 0x1ee43a983551e71 0x1dfc3fb81d3012e 0x3c8423a89a50012) (w 0x169c5218d0f1b56 0x1dc401d84ff117a 0x22dc23a85350a92 0x2d5c0dc88bf0b56)))) (q (q (q (w 0xec24c8e848373 0x17245ba44998372 0x16342f9864517a2 0x2e1c2058e851a56) (w 0x126429285291836 0x12660dc88e70076 0x14a60ec8ab11579 0x1e9c62381e90f8d)) (q (w 0x261c0b18e111246 0x384a2a4c7691762 0x1c342d5cc8d012e 0x15244038abd0e42) (w 0x10cc5b587291a1e 0x126429a88d311de 0x23d4462803b09fe 0xefa0dcc1b916ae))) (q (q (w 0x3d4446643bf8396 0x15265ac87fe8933 0x28aa3a9c08f0039 0x172400447718b4e) (w 0x209623a88be8eff 0x29f2182c3510609 0x16243fc49818866 0x1da46284589916e)) (w 0x133b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,817138957293764683090524438599),(1,282282671080314557490545295391),(3,36271648783038509220282407),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,533621244138844323328230513679004439027726),(18,91284746309640615218200616),(23,127242025229758921382625287),(24,114910240563337),(28,130857051480199),(29,138005018550490),(31,1720455),(32,1071984269831028904),(34,139104932995265),(37,905307647808536711),(64,626473225306158197038409457805),(79,8781442908838572466311),(85,95668115996815),(86,133605831172277),(90,136905372827824),(94,134156727894235),(110,34458075608697675058839575),(111,52174511276858908223245567086349860904),(114,127242468005662085500534803),(122,1126003273486385299),(126,703177750965524787600633831443),(133,7822122132917426733192),(140,14462490561363849658374),(141,716156463526002742),(170,117570471193471488694116358),(172,117570471175457090184601610),(175,1683603422718953213516427619811334),(192,7490215850328657715346),(193,981871590655615111),(194,981886983952629915),(195,878304192523108507),(220,9298253509369731235899),(221,716158662482206859),(247,166029410197518),(248,16644874295),(249,6936818042713054355595),(251,873790146729820294),(252,873792345753075846),(253,873796743799586950),(254,124804368777350),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(268,107214464712872),(271,1324087979945549830),(274,95668787273862),(276,5071206589098280430762657258528799),(280,102266997989527),(283,1071958978312134825),(285,1071980969417097350),(298,10994520702001000833034),(303,102266259734699),(304,95669055742090),(305,102266125508746),(309,711654513233231905),(310,212523165492200682788326650029407069528578917757329434),(316,4827649293459813953034050209955974),(332,11879637135),(364,75264524673627466696597649),(369,594274090083935937876026572940),(372,7084261378817700397089),(378,11289920813158069854226),(382,102266662445202),(383,133052988022930),(386,106114617516185),(388,716158662817660982),(389,114859759342597481028821024),(391,517249969341432039186687935647780430217282),(392,128150416794022560659816468),(410,37783212016547850265255962),(415,95664692748331),(416,1116998270905221177),(419,106394770294012396300107868),(429,32342123342433154566053902),(430,1135043456008691771),(431,136351858401432),(433,37783101309053563839152154),(434,1657386792259428400),(452,589297241801150067164668715068),(455,123617277192009961460531234),(479,702645109115854879),(480,76473561164692741804105885),(486,114856808282398596600119356),(498,34458075586179676921987090),(502,137455262523578),(505,10551785325185745502233),(506,138554640179401),(510,1135044011537080521),(516,179225227747334),(528,133606300934298),(532,1049431081818857606),(538,7017998479299053705291418459914246),(539,37781330205429361757511722),(541,14631403723),(542,13691871370),(543,14631395466),(548,2329486767356351424437063343924869841002446768916767563810),(549,136349642924089),(553,1126030213669077197),(573,111234162421339913628229664),(580,132504641470609),(585,131956429430928),(586,123159598211216),(588,1080987064260730976),(590,1522279351851835410),(599,1089990970819895442),(602,940906973449711062665287909435),(605,9150301215920327696438),(609,959382729375531144),(612,9003002017000365203609),(613,9003002016999626956948),(615,115462211027079),(624,297135835857880420980431011864),(632,121510733373638),(633,133055739748507),(660,240188176272882659873069162527),(666,1135030266232520860),(667,34155991763778151360233489),(671,1253511),(676,12765858518331776712734),(683,23757471843),(684,1982691),(685,34156102444244243623182365),(688,76171182054767300943806523),(691,37782879880570133010530333),(698,8043645190835213647905),(699,136904768766150),(705,13577348635934797078569),(706,1621361843598065704),(708,708169410360627974135089586208),(713,3579078226246335963158),(715,1117024664621220008),(725,12323551003273740238879),(729,307042076882487431396084695084),(732,8892357580805304238225),(734,1135039063398686862),(735,138554573168812),(736,131957301805228),(737,864774698453180449),(743,75567051303474946557616314),(747,4169446099150976016416),(754,4612203982417885093917),(756,940939013525403965817992208413),(758,9335178535360402260172),(772,4612231018310374096936),(773,7708187196958688130282974519984208),(774,75567051303474945685201082),(783,1135041812513841332),(784,1135043461982617780),(788,224308426063926),(795,309519165923789298674753200160),(796,1020099166546597742856454406176),(815,229),(816,102258205646891),(817,136355885326525),(820,14630674522),(826,14351864145614343323654),(827,3121521),(828,14499438098204019736582),(829,10671571097),(830,864776900026572833),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,3023169),(836,3514655),(837,3547451),(838,15101141137),(839,14499591230488700059682),(840,15973810371),(841,3350793),(842,3481873),(843,1085491219483205826),(844,37783396411922195417628704),(845,3449113),(846,3547417),(847,1080950780377014302),(848,3416349),(849,3547421),(850,3023135),(854,9298028306845622304814),(855,1950141653927059470),(856,14499591248083033849922),(857,215512333041718),(858,3187043),(859,3187015),(860,16980492475),(861,3186983),(862,16980385949),(863,3350823),(864,163425616307353245215308726278),(865,3350827),(866,19647258394225192691040270),(868,3481903),(870,3547439),(871,3186995),(872,3219811),(873,32342160285472444234817567),(875,3383611),(876,136902151209141),(879,309519165923766777377276010522),(880,3350845),(881,711649014735487006),(887,3547457),(888,14647165200672710262850),(889,130855911104678),(890,3285347),(891,3285353),(892,3318099),(893,14942313105852063088706),(894,15052993570294320398402),(895,1089951383434608754),(898,55497419007053436558229601451265015874),(900,37783101309053013345042446),(902,3481935),(903,3514703),(905,75567051298961450117644445),(907,1080944184179867760),(909,10671562894),(910,12802603372845937917984),(911,27808651527885493341773846),(913,27808651527886044909617183),(915,702641815480746012),(919,3023201),(920,120407194837134),(922,1116972981198831736),(923,80273610948714),(924,125903880405126),(929,9334921798841869369497),(932,137446537306161),(933,3416427),(934,1126036812416835794),(937,5387097863744825712655),(939,2842959),(943,9335079443522806939842),(944,11585118278274758623261),(945,16309248150),(947,9224493566767822184658),(948,16308756627),(949,14094327955),(950,16980533486),(951,1026919683100868776),(952,109412398870107955571154991),(953,95669055742107),(954,9224214307853307166858),(956,3416445),(957,1126015917870137491),(958,9224493567318718824647),(959,1957934),(961,3383659),(965,34156139261156903793066016),(966,1950162546862784544),(974,4543737650481146651058823999266847),(982,684627416971264024),(997,309517351944471313702795296782),(998,13577366650333239771233),(1012,1126033512673812693),(1013,1121529911972421813),(1028,9298262528113455407288),(1029,1843281),(1031,80273610948662),(1033,837749804301860922),(1034,34155733486824979280683033),(1035,864771402066083904),(1036,76171551124784806201032882),(1038,981864992377716826),(1040,1008886590141939808),(1041,2951812335760220307470),(1042,1080983763846643793),(1043,2730433392477196206094),(1045,10671472667),(1047,10670530575),(1049,37782879758955350617096239),(1051,1135006073687965820),(1053,2031722),(1054,8117553767072192888971),(1055,11621863147636018077725),(1056,1843293),(1058,869297544769175725),(1059,8892402627796627103889),(1060,711652314142883979),(1061,16712106185),(1062,139104933011657),(1064,75566829856965572548903069),(1065,136903493353653),(1100,539769061058762446553242501160),(1101,707150362641645626),(1106,2048241),(1150,16309248198),(1151,8264925050529462878257),(1152,13429788191944845393964),(1153,37783101309056312685584444),(1154,1504264404458881094),(1155,1720391),(1156,11142049619144025038865),(1157,3383583),(1158,2629919),(1159,19647258425742143007178777),(1160,1139544312226996437),(1161,1292568831210160160),(1162,10551947470165694996502),(1163,1292568830941724704),(1164,8264979067335235330075),(1165,3383599),(1166,12986944725439260139551),(1167,29319698112917294823981078),(1168,34155733468806181718056982),(1169,96217939001483),(1170,9298244511517264814256),(1171,133605764063437),(1172,137453651615891),(1173,4787213233618450788608549353701516),(1174,1126033512673271955),(1175,3547423),(1176,11806425149669892284448),(1177,8855419025868775497821),(1178,14206428078128464511811598),(1179,10671513742),(1180,12987016787981636935697),(1181,13288808583),(1182,10551947470165694996494),(1183,86441775180659589822799886),(1184,11142315338119512449038),(1185,1008911880251637793),(1186,8965991420966902775942),(1187,282280554095039643588122443794),(1188,11806479192865622130736),(1189,614084151255794283117992607791),(1190,1130536013192077488),(1191,14027399318),(1192,10551974489564368805902),(1193,102266997989522),(1194,9335128978718580891786),(1195,309504657079788838461712367642),(1196,309514328670813196232205615135),(1197,9335178538109382574258),(1198,16980492507),(1199,19647258394216945615552526),(1200,136905507086549),(1201,3121505),(1202,1715924790516776992),(1203,76168193357941247314985006),(1204,5866722219609307922478),(1205,5132068675008003042503825859084482),(1206,87421443276936),(1207,3514721),(1208,2892097),(1209,1445708812874547232),(1210,29319845686888028321480733),(1211,132504104665257),(1212,16175079625),(1213,2951812344557387202574),(1214,1292586425543950368),(1215,3121473),(1216,13356005721448725102683),(1217,3383643),(1218,2892123),(1219,1134987379708313724),(1220,3416379),(1221,2580767),(1222,6862904954082770862138),(1223,9335079445721964413122),(1224,1139548159443738797),(1225,1589806406616612896),(1226,19647258430254539801411598),(1227,9335178527110843547804),(1228,96718234826095206831693841),(1229,137453719216323),(1230,9224466535823135162527),(1231,589328374592813001318297878667),(1232,106114617548957),(1233,139101174358189),(1234,2048175),(1235,115462009725075),(1236,14315123807345938333762),(1237,16644292638),(1238,139105000005820),(1239,87421510426771),(1240,102815008759955),(1241,139104933011640),(1242,9224241334399545000109),(1243,842260551895662682),(1244,788217356300238987),(1245,1597590),(1246,16644571200),(1247,136354475016247),(1248,16644833376),(1249,1139547611231699122),(1250,19647258394225192422604814),(1251,14698143891),(1252,3383631),(1253,34155733468821026131673119),(1254,3579064711052024610830),(1255,12765561280206010277919),(1256,3416411),(1257,1134986279256317967),(1258,2951812344557387202577),(1259,139104933011688),(1260,2744607),(1261,1013431425616593053),(1262,132504104575133),(1263,995401632870244488),(1264,1134992872366907451),(1265,8929061886975671803965),(1266,19647110820264355939139598),(1267,136905574121529),(1268,121508115734677),(1269,137455262802130),(1270,1771099121151472033814),(1271,10551947470166701629462),(1272,1139547611231748280),(1273,3481969),(1274,1135030266030686301),(1275,94905289007684416478355482),(1276,792727552393306248),(1277,8265136760399987286172),(1278,37783211921949166198521888),(1279,3121515),(1280,94904624852840169098043423),(1281,138554371612844),(1282,1126002723596443802),(1283,623968930305139101836910133274),(1284,19647258443769736931311642),(1285,106115355795602),(1286,2028404384168011861222355525255174),(1287,2170465435547780508135207559380998),(1288,1126002723126460477),(1289,11142315338119445266446),(1290,8265127720761850642528),(1291,8781487944834846146698),(1292,16712081592),(1293,19647258443765338347929626),(1294,9150422825756194070571),(1295,9224362949183414952095),(1296,8264857500385557954656),(1297,3481963),(1298,32644945066126123295170586),(1299,1071952929991499918),(1300,11585073225236054728730),(1301,13355929156955450859567),(1302,137453651910810),(1303,1080959577744744497),(1304,1080943079768596527),(1305,14020088508102268911676),(1306,133605361270938),(1307,13577366650333239574576),(1308,8412728729038447247554),(1309,7084252354570109820987),(1310,11208409223),(1311,1368199),(1312,9298280542513307353300),(1314,16710967353),(1315,75567051303474945685192856),(1316,12953493680),(1317,1080970025589129360),(1318,515043509754858294182025461899),(1319,2028404386284037923462673126735878),(1320,7121222421509420777611),(1321,1026944424125579409),(1322,1116998823077904536),(1323,8892357587952331268290),(1324,1135044011537268948),(1325,87421510361227),(1326,1843405),(1327,8818412964777196601498),(1328,12953518253),(1329,10671538203),(1330,9298244511517264969932),(1331,16712106153),(1332,648548036309671951),(1334,3579078221848289452046),(1335,1126020317460406426),(1336,106692315775975039995224123),(1337,309504657042854804172140847118),(1338,1126020867820241100),(1339,11806479192865420607517),(1340,1008926170479853643),(1341,4169401060405654667278),(1342,13356005721448725102666),(1343,1121528814340014256),(1344,3948040130968632418333),(1345,940945658153299779342303985744),(1346,3948044635120968810538),(1347,68915929865478613935382674),(1348,29319698112917294823981070),(1349,10551803340134145040406),(1350,16309403835),(1351,9298140883638609731611),(1352,1139544862452711644),(1353,62871522110316104501043340),(1354,12765709902292852490266),(1355,3579064711052293357600),(1356,1657386792527921249),(1357,61057026490673648194666635),(1358,1585333595798052896),(1359,106115221495953),(1360,139101174431901),(1361,123616834470152191827386402),(1362,106115422945437),(1363,616566981956874076480680198176),(1364,1292583126337929242),(1365,1508768004824694864),(1366,981870484633411611),(1367,13577312604388260847663),(1368,1562802403186180128),(1369,136905171419305),(1371,16712106225),(1372,1139547611231781084),(1373,8043645194133748531233),(1375,15101296721),(1376,76171551124784806201295058),(1377,3579082725450802528270),(1378,29319845686892974311727121),(1379,436899746356125713),(1380,986403780672577675),(1381,9335147007962980720844),(1382,9224241334399142174874),(1383,1049444828667314345),(1384,1418702609883824188),(1385,136905372827856),(1386,10671538315),(1387,1288047087694594065),(1388,106694824587215559564427344),(1389,2951794321361710825489),(1390,14295441555),(1391,15101239453),(1392,1558327940617035802),(1393,9224218816401005338781),(1394,9224245838549129355418),(1395,4612172457219889520669),(1396,309519165813032273038830600224),(1397,990879339733221515),(1398,106114483200145),(1399,12765709907790410276893),(1400,1914091971287842864),(1401,1914091971287580689),(1402,8892402627796627038377),(1404,103916332540050),(1405,95669055742095),(1407,12507189738243388162054),(1408,15033327712),(1409,133606636495066),(1410,2951812335760220307473),(1411,10671538191),(1412,4169297444625050714129),(1413,1008893188151312417),(1414,873796744672108682),(1415,37783101309053012942479389),(1416,133605428519114),(1417,1139540462862344379),(1418,14094090375),(1419,106114684649625),(1420,132503030833198),(1421,878307482668359705),(1423,1171591),(1424,4612208486017445355549),(1425,37783101309053563839332412),(1426,27808651527870649867649046),(1427,1085498366040080493),(1429,7342218522535402225678),(1430,19647258430245742634549270),(1431,581655),(1432,71938244396500788295458962),(1433,10671497351),(1434,36271648728982117673140258),(1435,8855306451275415355536),(1436,132504104689837),(1437,13577366650333239771216),(1438,8377254202826782809875593961103402),(1439,1008911880251326497),(1440,1116998267213979679),(1441,16711065657),(1442,14020646961052125724729),(1443,1094495670428213395),(1444,16711491737),(1445,34155991687204313848217632),(1447,10588994098295986184221),(1448,1094490720411484339),(1449,14094033031),(1450,680007),(1451,133606837821658),(1453,1504381501306388552),(1454,16779190318),(1455,14094164121),(1456,9335079443521531822237),(1457,1139544310682984601),(1458,1049439879589732502),(1459,11806353092076122865689),(1460,14020088509751939129436),(1461,15237519564974471209034),(1462,133055538430150),(1463,16175087817),(1464,1558361475721682970),(1465,132504104698001),(1466,136905171419337),(1467,87421510426766),(1468,37782879880570133010571293),(1469,13288857753),(1470,98967590600758),(1471,8412584596254762442891),(1472,132504104665233),(1473,4169450593403546238990),(1474,16309428443),(1475,9224466528126553915586),(1476,37783396411922745173442592),(1477,130857051955366),(1478,9334894772295564476554),(1479,1139516821147566234),(1480,1228935),(1481,9224462010780346433682),(1482,29319845686869884500394006),(1483,9224218816400803995787),(1484,136902151151773),(1485,1089990970819879113),(1486,133055538405577),(1487,16242131145),(1488,299615645240530850851462701088),(1490,679959),(1491,1126020867819782219),(1492,9298280542513307353289),(1493,1855584755664781344),(1494,68916926165314924583600285),(1495,8412710713539151020189),(1496,1302663),(1497,124526480426531339891343440),(1498,37782916796570231252451357),(1499,619043469044415206315850285190),(1500,84122572841096),(1501,136902151110809),(1502,9298280542513307353309),(1503,9298280542513911333085),(1504,136902151209113),(1505,136904768495769),(1506,1121527164670066862),(1507,11806479192865622130720),(1508,1819520227202367528),(1509,139104932528309),(1510,11806479192865622065184),(1511,16980517083),(1512,1044959371652964526),(1514,1121523865732325550),(1515,9224462011331243311274),(1516,2398328957001978265617),(1518,1135041812513849533),(1519,139104932921557),(1520,15638225106),(1521,616531922665432936812076728352),(1522,616531922665428433212449357856),(1524,9335174032310664904902),(1525,9298280541963953709223),(1526,73450582456301171074187318),(1527,9335178534809304006837),(1528,616566981956874076480680189984),(1529,2974031),(1530,13614206086488030666826),(1531,1130540411842740422),(1532,1130540411238703316),(1533,4169432588352093552672),(1534,12765561280206480253002),(1535,9335178535360401998001),(1536,136904768495797),(1537,1630397080600928354),(1538,108864671637642),(1539,309514329630138468605683433504),(1540,1135030266232520905),(1541,10671472775),(1542,309519165923712737481087778833),(1543,119853948690486),(1544,123615100291544634567647238),(1545,11806479192865420779552),(1546,117269494144196338226946082),(1547,37781330205425513064038426),(1548,122407096840658888262115334),(1549,8412728729037172129949),(1550,16309428411),(1551,1071953479478657070),(1552,1126002723327918234),(1553,1085463728873529489),(1554,623965304708415998803279527983),(1555,8892402596458196713614),(1556,1071984269831037097),(1557,29319845736440270149992480),(1558,842260551895662646),(1559,106114684625049),(1560,106114214731921),(1561,106115490029721),(1562,1094478076094660755),(1563,869298643206905910),(1564,39216688545572550453213186462703657100),(1565,8597119583838369095820),(1566,1121529913046163637),(1567,96768768688297),(1568,869298644482064438),(1570,869296444452053046),(1572,1008893188419747873),(1573,123315045737123898500644930),(1574,9298023808193931911324),(1575,29319845686892974311612430),(1576,9224466535823135162514),(1577,14020088509751536091181),(1578,133605831172274),(1579,131957301805227),(1580,16616688737389691836617105506075492358),(1581,1094498968963334290),(1582,8117553796213009211539),(1583,71938244391981243870298246),(1584,3579082722150455705617),(1585,14832845003),(1586,12550660243),(1587,87421308977176),(1588,120407194738827),(1589,9335038892980191862924),(1590,1026937276964856002),(1591,626473226745148367570164220060),(1592,309519165923789295375412863002),(1593,8855274904080005603375),(1594,96718234826095207838384153),(1595,986391685037899935),(1596,1121528814340161702),(1597,11585118260682304167978),(1598,86871082655759),(1599,1657386792259166225),(1600,8264843975289668640829),(1601,87421443252359),(1602,1080969473349263407),(1603,102815008792726),(1604,12987070831177165439005),(1605,160949132097932079029763121166),(1606,1504264404458881038),(1607,864777994169081871),(1608,8929021365024385925136),(1609,195),(1610,16309198998),(1611,837768498281513018),(1612,986391134678106271),(1613,96217938993287),(1614,120407194804371),(1615,96768768688270),(1616,3394610781114079592462),(1617,136905507086517),(1618,71939498793112749145948328),(1619,6936818043812565958802),(1620,9224218816400669794443),(1621,619041957887140688030858600618),(1622,810742502202261534),(1623,37783101309053011197304846),(1624,864790096045736000),(1625,6862891440529069260833),(1626,58034896418080613427060769),(1627,9298244511517264707756),(1628,7084391984856363483200),(1629,837765749099577482),(1630,1126002723596443818),(1631,905307647808536721),(1632,130857051668551),(1633,76473782552636076317843626),(1634,9224358440635515224202),(1635,1126020317459988618),(1636,990912328102273178),(1637,1135026963334570077),(1638,8264857502583775559738),(1639,4612172466017123393565),(1640,9150566928848098377817),(1641,596759038582136557562832109744),(1642,1008889889078911009),(1643,4206303533759142887458),(1644,1504261105521393734),(1645,1504261105521393678),(1646,10671595667),(1647,788217355763310608),(1648,1126020313701834890),(1649,9187505475537685807239),(1650,136905573851303),(1651,87421510402183),(1652,1126003273486295179),(1653,1135030815786959004),(1654,6936818046562083356826),(1655,1139547611231781052),(1656,6936818043812565958807),(1657,1094495116310208651),(1658,79168461463567),(1659,106115422945461),(1660,8781492448434473623694),(1661,9335178535360401997996),(1662,6789199049178161004692),(1663,6899798439480270045208),(1665,1135030815786868892),(1666,136902151110825),(1668,115459325362322),(1669,1130531062839468198),(1670,8412728724089973784721),(1671,1585329197751697440),(1672,10604142622),(1673,16241639454),(1674,8892357587952868163778),(1675,16980517051),(1676,9335174027362191507637),(1677,981871587366625310),(1678,1558304301117038618),(1679,11585037196439035723823),(1680,106115489980561),(1681,990912328639144093),(1682,13355929156955920621615),(1683,9298140884736309698590),(1684,1121527164266995881),(1686,8080633257327412322444),(1687,131955691233424),(1688,1080987620392738960),(1689,623997044361407792359927455888),(1690,8080547694432385982598),(1691,138546787344459),(1692,10403102867),(1693,1139516820946280621),(1694,1071953480082833547),(1695,941344690761965702),(1696,7121294485151041167390),(1697,67706266081515546786406433),(1698,136905372475561),(1699,8265123235304366096417),(1700,9187347845151808798750),(1701,589318098059168901528709841030),(1702,9150454358104169881752),(1703,1121502422503882858),(1704,1121502422637977753),(1705,896308694488260742),(1706,98967590600819),(1707,131947905556534),(1708,869293696008462390),(1709,15101288605),(1710,4624946526731039330177480918401192),(1711,828761847775830152),(1712,1585329197751664672),(1713,9298167906338033598497),(1714,76171514199768713013887147),(1715,76171551124784805865734243),(1716,132507124932784),(1717,37783101309056312685330464),(1718,13356005721448725102634),(1719,7084252339176946802713),(1720,71938244396500787288752267),(1721,87421711663243),(1722,96217939026059),(1723,16309403867),(1724,133056880771270),(1725,1089996466230231208),(1726,1008885488952279121),(1727,96217938968721),(1728,7121271967152904314910),(1729,39549157744366023161490262293113553030),(1730,1116991675178483832),(1731,1558304301049856026),(1732,1630361895557619754),(1733,139104395681967),(1734,1860045476083662862),(1735,124806650757288),(1736,1026919682631073959),(1737,1089950282312196177),(1738,16309248135),(1739,1012654900665982928595003260938),(1740,990912328102273181),(1741,37783101309053563100954672),(1742,75260244465995231544442912),(1743,1139544861982556347),(1744,623994321104807050901956452378),(1747,5829869268256850755614),(1748,15200680128819680116784),(1749,16711688361),(1750,123708011520153),(1751,9187577554575019221164),(1752,131403183644810),(1753,1139513522210095258),(1754,133605361016971),(1755,9187577532581632344216),(1756,810742502202212376),(1757,98967590600810),(1758,1026919682631098536),(1759,1008905284121591904),(1760,1139516821147631786),(1761,32342160285460896812359702),(1762,1121528813534429352),(1763,1121528813534380079),(1764,1026942224767189127),(1765,16175194158),(1766,684626314707345437),(1767,2031858),(1768,711654509138894875),(1769,6862891406993494630427),(1770,1504252308689960974),(1771,8265010636518528974944),(1773,68915892990005414580166795),(1774,225322920576877649162462814225),(1775,240187872860692005465337618449),(1776,9298280541963954176174),(1777,133605361328329),(1778,34155733486820580227538966),(1779,10551803352778528759833),(1780,8264974609920868843616),(1781,87421510344839),(1782,11806425149670160719904),(1783,11806208974138932191257),(1784,1621361843598065703),(1785,873792346222944394),(1786,9187311814154826997899),(1787,4169446095848346984465),(1788,2040037),(1789,869293696008462448),(1790,106115489964177),(1791,27808651491857247890653210),(1792,8966162570948157792422),(1793,122408351372412926619615298),(1794,34458075586179676921987099),(1795,6936682921528617214091),(1796,1414224295198343194),(1797,96217939001489),(1798,106390084321065885076029457),(1799,21763284487978060213207046),(1800,87421711687819),(1801,2048046),(1802,1026944423119003793),(1803,7708172341677700124820318760296474),(1805,75264598474123358590607554),(1806,16779190447),(1807,106115020071065),(1808,1855545175393927200),(1809,136905506693301),(1810,1026944424327266449),(1811,14020088509750865256508),(1812,117570471080879847869898762),(1813,1441249191900184608),(1814,309514329630138465305336471574),(1815,702640711069343775),(1816,32342160285446053338259470),(1817,8412728728488221622417),(1818,1139547611231649980),(1819,86742825904327642453377050),(1820,13578425000094364835885),(1821,132506252443793),(1822,1139536065151434946),(1823,1292559484488859662),(1826,1837531325767770130),(1827,8117414164280441471121),(1828,1360122824748253201),(1829,9298276025712023183453),(1830,136905372442797),(1831,136901547172019),(1832,136904834940982),(1833,131951059804241),(1834,1121527162387898534),(1835,8781492448434943303822),(1836,86865042857999),(1837,1288055334098952214),(1838,139103590383803),(1839,139104932503705),(1840,564566551012904980684949651611),(1841,9335061411529963667552),(1842,2398346971401226027025),(1843,96723215802784978410266656),(1844,864770297587687439),(1845,1661890391416995872),(1846,34156139337732941200875552),(1847,4169450606599229636640),(1848,12765709907790813421594),(1849,9298140877039728304144),(1851,6510814431904284138174343830298638),(1852,9298239962829606625341),(1853,8855419025868774957083),(1854,34155733486830477442932768),(1855,75566276283484032883556506),(1856,16644177936),(1857,16644784218),(1858,16913465468),(1859,16644276252),(1860,1585388571379499040),(1861,37782879876034095910985742),(1862,118479157797546218477649944),(1863,792357796324418850233786949664),(1864,20771215915288153484462613428554760226),(1865,981886983952621703),(1866,8707655931444491026493),(1867,837719562094108699),(1868,8117490716677812420753),(1869,6789217056979600720008),(1870,1116994973847191595),(1871,2103176548773827706911),(1872,19647073926784454924427278),(1873,7674552679528794251400),(1874,136905506594969),(1875,995412625906122888),(1876,9224466514930870689946),(1877,1445717609303212064),(1878,959367886237016200),(1879,810742502202245148),(1880,136905573605529),(1881,1080962878159519856),(1882,1135026959979126877),(1883,5111711971772919562686222809907348),(1884,1121529913448792245),(1886,864778000343506977),(1887,1139547611097333965),(1888,1085498367650832557),(1890,58035339139943329654644769),(1891,1026919682966642856),(1892,10551803340134145040398),(1893,58337533795946528882434106),(1894,1067478468093370536),(1895,8892353066758370107560),(1896,1139535513248047272),(1897,1116994970222714923),(1898,106115288629401),(1899,9335174025712588300477),(1900,136349643333656),(1901,9335169500120178032760),(1902,9335178535360402038965),(1903,777502516148277351237173575727),(1904,1080966172666880043),(1905,8458383848191200402402401539301402),(1906,10551974491763392094230),(1907,136351924568119),(1908,16644522042),(1911,106115422855313),(1912,8855301930079440609313),(1913,864774697848676383),(1914,711652310518341665),(1915,16644964464),(1916,981883686357368922),(1917,54408192786748712834834463),(1918,711654513232846881),(1919,9150566947541339070491),(1920,106394622395774242019573792),(1921,76472970675220451356410024),(1922,810742502202146832),(1923,702645114417979425),(1924,54408008319310178454085665),(1925,139101174341777),(1926,9298275991627162722397),(1928,136902151053457),(1929,711652313672720417),(1930,981863889644150799),(1931,8855139800492855271457),(1932,32342160285446053338234894),(1933,46849823527679850008797198),(1934,56826155056903920744022156),(1937,626472924476817994559859818664),(1938,133606703653083),(1940,66498041301226114029617291),(1941,9298244511513506578601),(1943,1089950282312065105),(1944,1135009369000632363),(1945,133048558116939),(1946,16980533489),(1947,1135039613222002857),(1949,32342160285461448380203034),(1950,86446239585456102966550550),(1952,53198934853679317580349574),(1953,72241435275739515845730438),(1954,10671538323),(1956,1089950282311655439),(1957,100952168775188633662996527),(1958,97318457401482),(1961,9224358431288592842909),(1962,1126034063570518211),(1963,67705712670180088998838368),(1965,601710798259509583418131366027),(1966,74960522110598757613805688),(1967,9297870667660967288857),(1969,67706967192906584519057504),(1971,8855446057364291846193),(1972,8264843959342521901081),(1973,8043618173089700036754),(1974,11584825526706189361181),(1975,11585118260681968443421),(1976,125359426797718),(1977,76171218993309590941819074),(1978,76171551124784806201368786),(1980,864778000075071521),(1981,7084234350619175419937),(1982,7084387477404552478753),(1984,114852565058373787260248124),(1985,12322934006826255736902),(1986,9224245838549129355421),(1987,5071065444290491200995693122813966),(1988,842258351797813276),(1989,6899798441129537486876),(1990,13614206068893428342816),(1991,36574175408367542557073440),(1992,12987016787981838319645),(1993,1139548160987406514),(1994,1139531116342124698),(1995,58034269170230913495998497),(1996,58035339135439730027274273),(1998,9150427321111833264248),(1999,37783396411922745173434400),(2001,626456299680519723188659241094),(2003,12765858518331776286746),(2004,47153494035810483368894497),(2005,47153494035810481221148689),(2006,9224214307853374275723),(2007,1126020867820241035),(2008,76171514204273410609610896),(2009,9224362949183079407755),(2010,13577312604388730609711),(2011,13087522968),(2012,37783101309038718284464145),(2013,4612194984013112664081),(2014,12766281925968196763674),(2015,9224358431838415839391),(2017,133055739322521),(2018,702640711069343769),(2021,1094500068475175116),(2022,75264192123261402676166688),(2024,13577884581332615962678),(2026,9187564040476662694040),(2028,8855279415932480438384),(2029,1026944423521960093),(2030,73148092476746912555384946),(2031,309519165923766788923356061713),(2032,1661864000654606384),(2033,73450656270317760810721474),(2034,1414215499172503602),(2035,102815008694411),(2036,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252a521c3831cc9 0x269424b8009190a 0x1544686841f099a 0x2dea4a5c361132e) (w 0x2ad62a88a6b883e 0x148c27f8b571295 0xd842958997131e 0x24ea4a5c1b90076)) (q (w 0x794743440d881a 0x1024cbc9c1137a 0x1062b182110aca 0x2702108c5c31195) (w 0x3bdc743883b0ab6 0x54c1c18dfe8acb 0x1f6453c824f0b87 0x3e3c5d04abd9196))) (q (q (w 0x11d43a4897495ef 0x22243eb88b7117e 0xec27f89970aca 0x27023a4cb571296) (w 0x175e77b883b0bae 0x18943e24afd89fe 0x134c09084bb163b 0x1c342a08905080e)) (q (w 0x13a45b587210e52 0x270423a843303d6 0x2bf477b89bd1076 0x14b45c3849709fe) (w 0x252c01d8e830a5e 0x12ee0dc874916ae 0x222c3ec81cb0ff1 0x3c430245419d7a)))) (q (q (q (w 0x15223a4c4d118a2 0x2d044d54549939e 0x12ec4a58afd1382 0x122225dce8316ae) (w 0x4045dc494b85a6 0x27ee1fc89fa95fb 0x384a594c4751001 0x2af645b888b157a)) (q (w 0x37e45a0c58d131d 0xd625a6c60f0c7a 0x31bc269831b0242 0x254c4e18f930ada) (w 0x183c533863d1366 0x156c4004b598ed2 0x1c7e38f87c90ffe 0x1c7c3fb8aad1729))) (q (q (w 0x43409b80d11ca6 0x254c4e1856d09a6 0xc6c1dd827d06b2 0x14cc637845708be) (w 0x1d3424b84ab097e 0x26cc55e8a670b0e 0x2d6427f860f0c7a 0xec0dc84bb169a)) (q (w 0xd845ac854106c2 0xec0dc84bb169a 0xeec2c68b608777 0x12ec307863d1bf2) (w 0x3dec44543bb8372 0x260c71044bb99aa 0x20ec11489aa8e3f 0x2d442ff42299d06))))) (q (q (q (q (w 0x263c10b856313d6 0x13342b9899c8ac7 0x270478385d6933b 0x134c0908a4d1d06) (w 0xbf42ff857303fa 0x31bc22b845f075e 0x2ec44ce84bf0a66 0x1da401d836109fe)) (q (w 0x47417e499d8eda 0x8a24f5c4d10c02 0x2674709803b09fe 0xeec5ab83610ac6) (w 0x2a12114c03b0372 0x3a0c41d8563849e 0x17242aa8009133b 0x133417e84970bfe))) (q (q (w 0x1da43b68551083e 0x4a2526cedd06c2 0xfc30089eb01e2 0x15544ce49eb89a2) (w 0x125c25582fd0bfe 0xd844d2800913d6 0x8a44fd8a4d1dba 0xeec0dc84ff16ae)) (q (w 0x2ffc1ee42298076 0x2d5c11483b5133b 0x8a601d81b90776 0x27ae7b5812114a9) (w 0x27aa2b2c5651d05 0x8a430b866306c2 0x27ae0dc83bb0ed2 0x175c74381cd1355)))) (q (q (q (w 0x13fc4c78e831382 0x2d5c11485690372 0x17342344a4d93d6 0x93c51580970522) (w 0x3bdc21989a50012 0x1c34511883b1356 0x13ac39287210d9a 0x722e6ce831ba2)) (q (w 0x125c2e64a2b8392 0x27ac52683f9170e 0x185401d84ff16ae 0x4f22e6c1b90452) (w 0x2dec0df8423032e 0x65e5b08a550242 0x26ac77b84330b55 0x1c8438689c11076))) (q (q (w 0x65c5b78e830a92 0x13fc5c384970be6 0x198c30a803b0776 0x2d84297852b0c2e) (w 0x8a42b481b90b9a 0xbf44a98d5e832f 0x3a1c54089aa8453 0x152674189c11076)) (q (w 0x13322b4cd8d0e51 0x16342b68405097e 0x18347688cef08ba 0x183c6fc863d14ce) (w 0xd8401d83bb032e 0xa9c1e741978372 0xeee22583d48373 0x14d20cbcc93032d)))))) (q (q (q (q (q (w 0x3f9c3c2453599d6 0x16ae0ee81e10f5a 0x1c9c7c48a5b1f89 0x16ae0d785ab0f52) (w 0xefc3d581dd0f91 0x15cc58142e985d2 0x12fc3f483bf899a 0x3ba229ac03b0a6a)) (q (w 0x15cc7ba45cd832e 0x5341f9460d899a 0x27ae597846c92a7 0x2752526c4791fbd) (w 0x22443c9843308f2 0x243a540cc85111e 0x25fc6f64abd829a 0x200473d87ca92ff))) (q (q (w 0x10cc63047cb91d2 0xbe412b876e9607 0x2b1623b8ac496a3 0x3caa3b5c76b1a11) (w 0x2eda5acc5c5041a 0x2240af4b6b972e 0x11a42748d1d00ae 0x151439489c91306)) (q (w 0x1e2402bc43308ee 0x57e3ff87f30fce 0x2b143f9c4331075 0x2b164e0815f1d02) (w 0x2d461bc8b5106ed 0x1e4a04fc223013d 0x1dd25d0c88f1606 0x1f41304ba3928a)))) (q (q (q (w 0x125c5954bb780ea 0x26aa595c4d109a6 0x59433d4bb983b2 0x2f6e1cf8f8497a7) (w 0x260432b85830c11 0x260c4f98a230eee 0x2c8c27483910e42 0x1f322c1c5a70866)) (q (w 0x25bc3ac87770c16 0x11d42d3874f0f06 0x18246b389808c13 0x160c24b885110ee) (w 0x2214437887f1106 0x2602305c4ff10fa 0x3bdc5f3c7211446 0x3a1441d843309d2))) (q (q (w 0x310e24b84ff0aaa 0x223446d858311c5 0x310c428458391ae 0x9243f9897a90a3) (w 0x1fce572837918fa 0x2144de844b1329 0x67c1b680730286 0x20643f9837d0342)) (q (w 0xf40b68225041e 0x15ec5e8821b180a 0x34342128427190a 0x2694004855108de) (w 0x102c26988510a4a 0x13fc74285831836 0x14944288ac1092e 0xdb60b481fc8437))))) (q (q (q (q (w 0x2a4a2c1c9431589 0x37cc2c1820d04ea 0xdd40b681651b62 0x1fce0c684ff06ee) (w 0x2bec0e082e30b05 0x1fcc0cc83a706f6 0x134c298845708be 0x18342b984bf0bf6)) (q (w 0x26940c684ff0ce6 0x318c305821b1812 0xec0cb853516ae 0x7ac70887ac8b07) (w 0x27044de85d719aa 0x23a2306cbd31762 0x2ee42eb47f388ea 0x12ac30689c1137a))) (q (q (w 0x86c2c187e91582 0x65c01d84ff0c16 0x86e5ab8c630a6a 0x1d6468783cb146d) (w 0x11d43a7878312de 0x26044ff8a328797 0x160e46988cb119a 0x182e1ab804d0285)) (q (w 0x18362e482211ca9 0x172420782230afd 0x5a40fc837490a3 0x2e5c5b588db928a) (w 0x2b162e48d28932b 0x366a5b5c03b1349 0x260415984750796 0x21bc43f88770012)))) (q (q (q (w 0x25121e5c87d110a 0x2e5e1ba8cf102da 0x1fca1b6c16d06d9 0x1fce236846b0866) (w 0x219447488150f7d 0xdb61b683769773 0x24bc0d9815f0ff1 0x32c392894318fa)) (q (w 0x63427f814509d6 0x2c7c019837717a3 0x310e0048bb11722 0xdb2623c49911a5) (w 0x14c422b845f1886 0xefc24b84bf0bf6 0x1c4c5b585550796 0x2d5c01d85350436))) (q (q (w 0x3e9a1b6c4ff032e 0x22421dfcd1d1772 0xf3c1a3888f1206 0x1c444e486ef0e52) (w 0x190c20383370fe6 0x32142fd85f5099a 0x21457d8e1106f6 0x160c3b481c103fa)) (q (w 0x1dd21a3c0090aaa 0xf3e684876b0026 0x223c6428c7d0d89 0x9240348a8505c6) (w 0x7f4298837b08ae 0x125c25584bf0bf6 0x65c1e5803b079e 0x15542c18f790012))))))) (q (q (q (q (q (q (w 0x3e1c5d046c589fe 0x134642894318fa 0xd5c32181430bea 0xec00483470d8a) (w 0x65c1e585830b1e 0x6641be84ff0aaa 0xe8c6c7819f0342 0x15541e5836d074e)) (q (w 0x2d5c01d85350e26 0x2dac10d84ff032e 0x1dd42fd803e8343 0xdb40cc81a10016) (w 0x65c27f85550796 0x14d410d871316ae 0x28da0d0cb6b0076 0x10cc159847517ea))) (q (q (w 0x21bc43f88770012 0x28ca1a3c87d110a 0x5b446d436d92fe 0x160e2fb8a468797) (w 0x36f45a485f59a12 0xddc1bc894504b6 0x30f420083cb186a 0x13fc38983471f0a)) (q (w 0x2f442c183768bf7 0x2c7c24b81230066 0x17ec5d8803f1722 0xd1c22f84570012) (w 0xdb22c1c4ff0e26 0x232c44588cd1a86 0x264c5d045fb91a6 0x240c44b46c58a8a)))) (q (q (q (w 0x1b1466a8ef10422 0x384464285fb1ca6 0x70457d837b128a 0xf3a108c00917a6) (w 0xdb424b89430c16 0x222c4668dbf1646 0xf3e00488d31196 0x1e843cf89030f4d)) (q (w 0x9240348e6505c6 0x17d430580aa8bf7 0x17d6009837b00e6 0xb8c54089430bf5) (w 0x542fa824900d2 0x2461e83cf1746 0x8461d3837d0422 0x3c602858f0af5))) (q (q (w 0xe9c108800b081e 0x10042c18199033e 0xd1c61e845f08ae 0x2e8a0ccc4ff0e26) (w 0x44c72d42118796 0x219c40087c105c7 0x1fa40cc8530868f 0x86c3898b6b0342)) (q (w 0x318c29a81970076 0x2aec735419996ae 0x2d442c081651532 0x103c111860d0afa) (w 0x6862e488bb132a 0x1e0c14e85551805 0x1ddc1538221158a 0xe9c1e68d9b1df2))))) (q (q (q (q (w 0x17240d0837d0746 0x22fc23a88bd0b4e 0x2aec5e985748343 0x22dc0d088431cda) (w 0x22fc2d38e830e26 0x231443a8889117a 0x65c01d84ff0332 0x29520cccb570a6a)) (q (w 0xde4502825b1daa 0xe7c1ed83cb1746 0x15441af8d5c8343 0x86e11e85251276) (w 0x103c10d81f110c5 0xe7c1ee83db0342 0x95210dc9a51dd2 0x12ac361881300aa))) (q (q (w 0x1fa456088510e7a 0x16842aa855704d2 0x169c1c4860914fa 0x21fc44188770866) (w 0x178427f887d110a 0x2b3a110c5c90516 0x88c2be85970592 0x8841cf8995081e)) (q (w 0x3ba2110c21b0b92 0x86c60482210342 0x66401d819716ae 0x32c78941a18a6a) (w 0x115c09180330bae 0x30246e48b91163e 0x14c422f84ff1382 0x14c4200803f097e)))) (q (q (q (w 0x3ba45ed803f097e 0x2d5c0cc85350436 0x3a0c0d0803b032e 0x2bb44e48f4a8343) (w 0x8f451b8c970eb2 0x2e641ee83db054e 0x3c44639421b88ea 0xdf41d88d9b192e)) (q (w 0x26940048b990436 0x21fc43b843308ea 0x3c7210dc87d110a 0x30d41bb806305f2) (w 0xe7c1e5821106f2 0x2c2c78d42119aa2 0x338c13a8aed06f2 0x1fe404b83dd07b6))) (q (q (w 0xe7c27f88c91196 0x6cc0af42219aa2 0x20da0afcc7d1616 0x3bbc23a8d4f146e) (w 0x24bc4f9815f1bf6 0xa9c1df87250e42 0xde20afc34d047a 0xf6c0af81451e9a)) (q (w 0x844005822107ba 0x35441cf818d09fe 0x86c4d28bdb0012 0x1fda0afc71309fe) (w 0x210c42e881517b6 0x22dc6a889a50f72 0x1c4c0af8875117e 0xec27f81990342)))))) (q (q (q (q (q (w 0x57e5ab8535032e 0x32aa0ccc25d03f1 0x6861e882a706fa 0x8460f5833d1cf9) (w 0x13143f58a671b6d 0x29145fd421b897e 0x2d3477342219cfa 0xd7e0cb815f10aa)) (q (w 0xcdc43f8e7d1c25 0x1f440f289b3156e 0x183c437887709fe 0xefc4258b60877f) (w 0x57c01d8ee90c1e 0x65e0cb835f10f6 0xec30785cf0ed9 0x65e0cb85cd02be))) (q (q (w 0x2ad45d885ab0775 0xeee74f89e486bf 0xd7c40280970396 0xacc27487250dde) (w 0x23b444a88f30866 0x43431288c30fc6 0x2e1c26984970956 0x13fc0f8898f0816)) (q (w 0x245ab85230a4e 0xec0af8197134a 0x1fb40e58e5a83e3 0x1c94377892f06be) (w 0x125c255810d09d2 0xacc2058b8709a6 0x215c4338433131e 0x217443187cf10ca)))) (q (q (q (w 0x13fc4d2800903e2 0x148c29381970076 0x27920f8cb5702be 0x65a1afc08d0582) (w 0x265c2eb43bf983a 0xefc0f884ff1d06 0x1f240f0878883e3 0x6860d083d4877f)) (q (w 0xf2e3ef81e51199 0x315c6cf85f7170d 0xeac0b2837906ee 0xacc74f8e7c879b) (w 0x26fc31288f3100a 0x14bc27f8c1d079a 0x57c0f8852b0a5a 0xec0cb89a50012))) (q (q (w 0x11d47c789ca879f 0x22941e688670fda 0x21ac42f88650866 0x269400483cf10ba) (w 0x65c295852d0a5e 0xf360af81f10076 0xf3e46881d91009 0x117e42f81d90fd9)) (q (w 0xf347c283cf0c4a 0x14ac0cb83ab0076 0x7c64de815f03e2 0xe8467d8bff1a99) (w 0xf3430b8a54879b 0xec262c8a50742 0x2d4c7008dc08a4b 0x82413a8597081e))))) (q (q (q (q (w 0x33a414c874306a2 0x1c6c4d883dd07b6 0x7c41d088a50a4a 0x152401d815f032e) (w 0x26b44c78b6b0012 0x57c0cb81f10742 0x292c52a45258076 0x60c1bb4527956a)) (q (w 0xe841e681290bee 0x10942f9857a8307 0xf742a8822517fe 0x149c0c1840d1b5a) (w 0x22945c384d30956 0x1a341fd840b134a 0x14944fd83a107f2 0x57c0f881970076))) (q (q (w 0x134c13a8b968307 0x387c20683dd0e86 0x2d8420584c5154a 0x7c40c183a1135a) (w 0x60e0cb815f0076 0x2b1a0f8cd1b0ffd 0x183c53343cd8866 0x3acc1088db8884b)) (q (w 0xe946588e6316fa 0x115c56984250752 0x86c63785330cca 0x2d34307819709fe) (w 0x2401d815f0306 0x363c791421196d6 0x12fc63783a90437 0x26cc533834f0e9a)))) (q (q (q (w 0xec5a682111bf2 0x57c0c1860f032e 0x1141d0899c8423 0x183c0cb803b0422) (w 0x68a108c15f0306 0x21345b044c582da 0x60c10883ab135a 0xee0af803b032e)) (q (w 0xea0afc90d1bd9 0x38bc1df403b9926 0x189431388f68307 0x846311886a832f) (w 0x306a1dfc48b0f45 0x2efc2a54525973e 0xa84004452791be 0x14c61a688528a5f))) (q (q (w 0x22121f7c3ef1ea9 0x28b2299cfbd151e 0xd346524535830e 0x24546e9454986a6) (w 0x398473f45758362 0x160e04681b48afb 0x2204475838d1465 0x26944ae865111f2)) (q (w 0x166c47545978b92 0x213c15a82910ba6 0xacc73b89308b57 0xacc5dd88928b9b) (w 0xc8c6bd45cf854e 0xf6c3208a610baf 0x17d60cb8b4906aa 0x297446781d90775)))))))) (q (q (q (q (q (q (q (w 0x13046898405012e 0x134c266810d0242 0x1904322858d0ade 0x172442785cf115a) (w 0x224c0cb85c511e2 0x1f822e7c8df0bea 0x72c46787a31c2a 0x17342fdc1d903aa)) (q (w 0x171447888ad012e 0x17d444985c9109e 0x173e2e7833711be 0x6fc07b8bb10dfd) (w 0x17d60908b5f15aa 0x173e2e786099006 0x25c1598e9f0b99 0x11d42a888ce8b9b))) (q (q (w 0x2ec5dd460b88de 0x48438d8141166e 0xb542eb466586aa 0x19046d58bbb07b6) (w 0x2cdc46f819706aa 0xd5450c8dab0516 0xb0c2eb46c5832e 0x19046d58bbb07b6)) (q (w 0x1b14004819706aa 0x257447c45d791be 0x1b16283850f1182 0x38a2389c3930cb5) (w 0x6d433f8149028e 0x51e19683390362 0x526198832d1411 0x278c0a58e371516)))) (q (q (q (w 0x23e23a6c8810fc2 0x22b453b81a10c96 0x1fae3258cc28343 0x19444608aef11d5) (w 0x260c3f588f9134a 0x1d3412b81a10dca 0x35ec2eb88930b9e 0x1f8446f81971692)) (q (w 0x210e2ac8dc48343 0x51a425cb2f08d5 0x51e19d850f12fa 0x1c34394868f0041) (w 0x1aac48583910d2a 0x234160858312be 0xe4c5e987e08043 0xe465e683d31102))) (q (q (w 0x142c426c41b0e09 0x15142a38e0d0b5e 0x25bc63f8a370ba6 0x1bac37689c913e6) (w 0x237416083910dca 0x101c2eb88931156 0x214e23a812109a6 0x16bc28585051099)) (q (w 0x17542e985450a8e 0x27244f9896f146e 0xe4437286eb0dda 0x175c44988ab11ba) (w 0x11d409084d3080e 0x21366bf80088723 0x214c3d183910566 0xe4609085d71126))))) (q (q (q (q (w 0x214e2a684bf1ee1 0x2adc50c831f0c3d 0x233c1c888f110f7 0x237c0908b5f10a6) (w 0xa7a1c8c655032e 0x3dc13b86ff00ce 0x322429c1a5035a 0x3b409c86ff0136)) (q (w 0x68c3c687329177 0x214c27f84f30a8a 0xb043d1807d1176 0x16042b88b4b054e) (w 0x11d42e781a10c7a 0x175c44985cd0012 0x65c1ab8d7b066e 0x65c43d88f111be))) (q (q (w 0x195430f83911a26 0x1bfc1628d3c8343 0x3b42b88d7b00a2 0x50409f8643048e) (w 0x173c46f861f0342 0x24269840b1722 0x134443d88f10b9a 0x175c44981970caa)) (q (w 0x1902076c3911a26 0x3b41a7813f064a 0x3aac47840ed832e 0x6860cb8aa707a2) (w 0xe143f081f31101 0x20f20f9c37d0726 0x14143f088c100f2 0x1312192c4ff0a1e)))) (q (q (q (w 0xe143f0888100f2 0xc940d0837d0726 0xd3c1ab81351af6 0x224c0cb88df066e) (w 0x48c08e86ff0bae 0x393c678407981da 0x220412e816d03e6 0xdf41c983850fc2)) (q (w 0x974727837283e7 0xcec01043258746 0x13fc03a81a10f46 0x20b446e81a70346) (w 0x240f9810d0256 0x344c50c88f10b9a 0x47437f80790722 0x175c44980ed0246))) (q (q (w 0x1d40d24021832e 0x16340288baf098b 0x230401083230c86 0x237c19288811c5a) (w 0x47437f810d115a 0x2423a80ed0246 0x224c50c88f10b9a 0x83c1c88d130bae)) (q (w 0x1e46af81050602 0x14144604021832e 0x840a2816f172a 0x1bfc08683911a26) (w 0x11d40768123023a 0x65c03c8a1911e2 0x16c415c8af08043 0x68468781470e5a)))))) (q (q (q (q (q (w 0x20b445588dd0a1e 0x28cc475414788ea 0x7cc687872b0ef2 0x286447885cd0012) (w 0x1bfc03c83911a26 0x224c0768123023a 0x35ea0d0c1970bae 0x4cc06482c50596)) (q (w 0xc9603a809b034a 0x1e8c04682c112bd 0x1414460816f064a 0x1f8401081a109fe) (w 0x173400481f3028e 0x1bfc03c8a1911e2 0x3b4086811d0246 0x175c449819711be))) (q (q (w 0xa92010c3911a26 0x1bfc12e85710136 0x2b743a68009099a 0x101460d85cd097e) (w 0xff46e48fb111e2 0x154452e8bbd177e 0x344c01088cf0a9a 0x22b446f86550722)) (q (w 0x175c44985cf032e 0x1e628a8b9c8043 0x237c2a68551131e 0x15645ba40ed915a) (w 0x6862e78197028f 0x200a0f9c64b1349 0x224c0f9874d1f86 0x23e40d08b610bae)))) (q (q (q (w 0xc9645688df0042 0x53404b8f1911d5 0xc944278fc31a26 0x1d7c5b088c10fc2) (w 0x22b446f84ff0342 0x210a0d0c02111f2 0x10142dd80b5058e 0x2adc30d86191af6)) (q (w 0xc960cb88ad11be 0x27440d88ba509dd 0x3364388870b125e 0x2304203815d0866) (w 0x192c3248b6d1102 0xee41d4874c8723 0x19b433383231af6 0xd3c6bd45b191be))) (q (q (w 0x22b446f83c10c82 0x23aa1e0c1971692 0x1d341e086190722 0x175c44985b10c96) (w 0x68419288f108ea 0x23e407688cf1692 0x1d321c8c1970042 0x192c56e8b310352)) (q (w 0xa04142840512d6 0xe4476685bb050e 0xc9447885cd0012 0x175c44985cf115a) (w 0x2d2472f8d7b0342 0x237c0cb802111f2 0x18240cb85cf028e 0x17d42fd8d128043))))) (q (q (q (q (w 0x237c2eb88930042 0x145c2924021915a 0x68645688df028f 0x1532143c90708d5) (w 0xe4c55e41a18342 0x7cc32888f91182 0x6843a687e1134a 0xe4601087c303a2)) (q (w 0xa9c2ee8bd9077d 0x23c44f285c50b0e 0xe4442785cd012e 0x74419e8113032e) (w 0x23e21c8c0210f86 0x2adc30c84dd1d22 0x11bc2028545123a 0x2d42ee8def08b2))) (q (q (w 0xab437287290912 0x242c2e28587054e 0x396c47889e50f46 0x237c2e6809717b2) (w 0x20b445588dd115a 0x74419e8113032e 0xe4446780210f86 0x10142ac8fd4877f)) (q (w 0xb4c05a85dd08b2 0x22b446f85871296 0x172401083c7032e 0xf0668983bf0012) (w 0x1a0c02180ff025d 0x137437e86931546 0x2474048809309b2 0x242c34d896f12a2)))) (q (q (q (w 0x44c37286e90dda 0xaf423a81d1067a 0x136426e86fc8a4b 0xc3406b8a0c8b63) (w 0x254409880910126 0x151c399892f0d3a 0x2202098c113123e 0xe3c1bf88f903e6)) (q (w 0x89c5e4430d9546 0x136426e83590df6 0x343c48e831f089a 0x25bc322863d0ba6) (w 0x1bac376858113e6 0x7441e383d51696 0xc346f745cf88ea 0x2441685250b62))) (q (q (w 0x233c2e782bd077e 0x843e1833d0722 0x237445581970c4a 0x14962ac8ab2861b) (w 0x2f8a2ebc1970b92 0x17d61c78c4b0b5e 0x27cc5ad84471531 0x11d4394872d1392)) (q (w 0x11345558b5a888f 0x16142238d0f088a 0x111e23a87030e8e 0x35ec44082570fd5) (w 0x175c2fa88f906fe 0x11d41df80091bde 0xaf42238aa30602 0x237c2e7882d03a2))))))) (q (q (q (q (q (q (w 0xcf41c888cf11e2 0x65c31280210f86 0x4ba180c8dd1156 0x24c341804301ae) (w 0x1a6c4a881b10122 0xc0437286e91216 0x137418684470d26 0xaf40e88113105a)) (q (w 0xcf41c888cf0b9e 0x65c31280210f86 0x10e47888dd1156 0x4c439986ef1bdd) (w 0xae415e80430a8e 0xf0447884750b9e 0x20b445588dd015e 0x74419e8625032e))) (q (q (w 0xe4446780210f86 0xc7c1ac40439a26 0x2adc50c860d01af 0x1aac386846b080e) (w 0x2341af858311e2 0x2402187a31e5e 0x7441c888cf077e 0x44c0cb83c7067a)) (q (w 0x10e01087c31a26 0x11dc23584071af1 0x4be0cb85870b8a 0x149c43d846f050d) (w 0x1aac386812f119e 0x65c04681cf036a 0x4be01087c30226 0x39342ac8d211b89)))) (q (q (q (w 0x120c20285311af6 0x1e8c17088470912 0x161c0228d45025e 0x65c45688df0b8a) (w 0xffc2a6848c825f 0x4c61fe8bbd1482 0x127402c809315fd 0x1c3427584ed08d6)) (q (w 0xfcc35386ab13a2 0x13340a680d3080e 0x372425f88c10252 0x15343f084ff1472) (w 0x101456f84b114a6 0x22ac45688df091a 0x4bc01087c3105a 0x11bc68980431126))) (q (q (w 0x324404f8f4080b3 0x1e8c04280970012 0x1c1c3808000850f 0x141426e86f10d62) (w 0x11a468785470a16 0x1c3439487cd08d6 0x6d4355890b13e6 0x1724143400183a6)) (q (w 0x233c00080970012 0x164220848108b6 0x11bc1fe81310b02 0x44c45588dd11be) (w 0x4bc47880210f86 0x65c6d587a31a26 0x647c80431126 0xf7c04f82790a91))))) (q (q (q (q (w 0x25c00485c91922 0x1e8c44988df010a 0x2a4c61d8ba880b3 0x4c614183dc813f) (w 0x14c43208bdd07ad 0x27c0988d7b069a 0x65c6d5802111be 0x14c44048640813f)) (q (w 0x27c16a8d7b069a 0x1e8c0cb8dab11be 0x602180011126 0x161454c859b1201) (w 0x27b449a82af0556 0xf7c4d18548813f 0x27c00485c91922 0x1d543808409005a))) (q (q (w 0x137437d86b10e8a 0x343c2a3844509b2 0x1c34394846b08d2 0x74c355890b13e6) (w 0x182c02c88cf12a2 0x36ac000865501da 0x65c45588dd11be 0x843e181130c4a)) (q (w 0x10c449812f11e2 0x156442840019a26 0x133426980f30252 0x1aac386846b080e) (w 0x1f0c08981cf036a 0x423c808d0042 0x10c449812f11e2 0x1c3423485ab1a26)))) (q (q (q (w 0x6d435589f30d92 0x40468479039e 0x10c449812f11e2 0x843e18d130226) (w 0x127c2c08bf88003 0x1c1427b84fb0f9a 0x59c5ad8409085a 0x1ac43f088c10e02)) (q (w 0x13fc287850d0a0a 0x151c68784d909ba 0x22ac46e87330eca 0x401087c3032e) (w 0x5940e0402d88ea 0x2f1c53b88810fc2 0x401087c3067a 0x49c09286fe8087))) (q (q (w 0x391202ccd730386 0x196c0c78683097a 0x13ac1c6876101c6 0x5e40bb88c11102) (w 0x4940a286ff00aa 0x22ac0e181c1024e 0x1de404fc001105a 0x1514394872b1306)) (q (w 0x1a2c02c87e10a1e 0x214000802d0d46 0x1cc4460402d88ea 0x4be28785050fc2) (w 0x36ac52482791af5 0x1bbc02188931922 0x172409785450e66 0x22404a87a30012)))))) (q (q (q (q (q (w 0x65c46f802d003e 0x11d404280010042 0x1f842ad8880805b 0x5e470881771182) (w 0x70409381250dfe 0x4098c8eb0386 0x156c02c87e0831f 0x220447586491182)) (q (w 0x3d2400481f3134a 0x401688f9031e 0x34bc5b6402d810a 0x33644c784070a96) (w 0x192447588c1173e 0x15420c7c8ad11be 0x63c13cca5d1f62 0x11e40478009134a))) (q (q (w 0xb446785cb015e 0x3364475418f832e 0x12fc46084cd080e 0x15442a68d0d1472) (w 0x63c3d1868d0c16 0x22b446f802d119e 0x27c04a884e805b 0x23047a085091922)) (q (w 0x49437f817900c2 0x1f840e181c1024e 0x10c4498dab00b2 0x4010819711f2) (w 0x1a2c35186ef010a 0x1c2c3bc89d10e22 0x233a021c7a3005a 0x4021813101da)))) (q (q (q (w 0x233a021c7a3010a 0x54c2ad8d1d1082 0x257447588811182 0x27a04ac5c903e6) (w 0x1de434586a30a12 0x1f8404a88f90112 0x23c004808500b2 0x1c2c4e887110086)) (q (w 0x233a044c001005a 0x13fc287809f8a9a 0x23e404488c10b2e 0x2402c87e1012a) (w 0x27443bc8043011e 0x4042802d0e16 0x7040938fdc805b 0x233a021c9c70386))) (q (q (w 0x3d0c362895d04f2 0x271c27f86ff02f2 0x172c0578b1f0086 0x1660008043032e) (w 0x1e8c634809d0dfd 0x44e3804300b2 0x2304283809e80b3 0x32202cc4ff00b2)) (q (w 0x1bfc03b82d50132 0x14c29881251af6 0x2e7c202849114a6 0x29742a88bb11b56) (w 0x401088ad11be 0x3ccc2344089832e 0x11d468787291392 0x172c4608089119e))))) (q (q (q (q (w 0x15ea04ac059005a 0xf6c5ff82990c76 0xa9c682409f87ba 0xecc4408d7b1282) (w 0x65c46f83af0742 0x63c324809e831f 0x101c4278a8311f2 0x27cc3bc846b0b2e)) (q (w 0x1cb439586cd1392 0x11d468787330e52 0x10c02c802d0b96 0x404a88eb0ab2) (w 0xff451c4059832e 0x27e2a880ed0a9a 0x237c04a8059119e 0x3c7202cc197115a))) (q (q (w 0x318204ac167138e 0x22446785051e66 0xf7413f80951182 0x2bb41d8884f0f46) (w 0x23e46d58d7b1342 0x2e642e5802111be 0x65c00080590fc2 0x23041ad8880812b)) (q (w 0x213c6c98c6b0fd6 0x268c785827f04ea 0xf741a982a71af6 0x2541da8aa111d6) (w 0x237c02c87e11732 0x1660cb802d0002 0x243d180a10085 0x224c0008c751332)))) (q (q (q (w 0x10e01087c300b2 0x1e8c63f85810aed 0x3cc37f817914b6 0x2ec426684d30ab2) (w 0x40cb846b080e 0x272402c8893005a 0x10c37589f30dca 0xa9c0308f408087)) (q (w 0x1bfc5a5809914b6 0x2ef409285810b1e 0x1544076854d14a6 0x224c19e860b11be) (w 0x2ec401087c300b2 0x2fa204ac001032e 0x11ac699863d080e 0x1b945a589c90b02))) (q (q (w 0x2543d189990582 0xcf401685cb11be 0x843e180591126 0x2560cb860b0086) (w 0x10cc13985010b65 0x2cc7068d0f082a 0x25bc23584690ba6 0x2d2c4e489f30d2a)) (q (w 0xb0437286eb0dda 0x23e2059c33d1332 0x101c2828b6d17be 0x27244b7846b1a1e) (w 0x230401686e50dda 0x233c0cb860b0086 0x28409840ed812a 0x2cc3d18c750012))))))))) (q (q (q (q (q (q (q (q (w 0x10c4608095119e 0x182c01680591126 0x22ac01087c30002 0x137415c85b28167) (w 0x2d2c21985050a02 0x11a454c8d0f0a8e 0x27244f9896f0b02 0x1b9437586ed01da)) (q (w 0xcf401688ab0166 0x843e180591126 0x233c30580431182 0x6843f0402d812a) (w 0x10e0f581dd119e 0x22b446f809f0111 0xb402188930b96 0x1660cb80210f86))) (q (q (w 0x2e647888aed1af5 0x7a40ef87a30fc2 0x10c4498059119e 0x1f0c0cb88df005a) (w 0x39346fe402d8042 0x17744a68cb7091e 0x15646e28b6f05a2 0x351402285870b8a)) (q (w 0x14f40cb802d11e2 0x28472b8cb68087 0x371402b87a305a6 0xe4c440855911d6) (w 0x22ac2828aa717e2 0x171400081af105a 0x65c01688f10b0e 0x1f0c021889303d6)))) (q (q (q (w 0x4ba02cc8f90042 0x21ec27b40898142 0x2247978467085a 0x34d427f86e51392) (w 0x15e45f88bc7080e 0x22046e28bf710a2 0x16446086510ab2 0xcf42c388ad11f2)) (q (w 0x19cc021889303d6 0x65c01688f10b8a 0x10e01087c30002 0x10c2ac8b6f0649) (w 0x1492021c02d11e2 0xb447880598b8a 0x342a021c043032e 0x2262c385c517d6))) (q (q (w 0x18641ac823d19a5 0x153204ac31f008a 0x2adc50c8095177e 0x17142c38043119e) (w 0x65c010802d11e2 0x2f1a010c8ad11be 0x2d2a016c93d121a 0x190431e83370b02)) (q (w 0x25642581b48087 0x151204fc09708d5 0x14da059c4710a06 0x276464640ed8b02) (w 0x4c60878682825f 0x6d20c7c5c7184d 0x8ac14741979c7e 0xa41158c588343))))) (q (q (q (q (w 0xa4c14880d900b6 0x24bc36681b50366 0x171453f4029860e 0x8ae30c8ab680b7) (w 0x9ce569828100b5 0xf4a119c2331669 0xa637783d50052 0x1012010c02110d1)) (q (w 0x28c0c74279929e 0x15344f4813c831f 0xa1e0098d708507 0xa4603a81630349) (w 0x37b214cc4751399 0xad448442ab8726 0xc360bd8cc88603 0x19440be80f3198d))) (q (q (w 0xd7e5f38aee864b 0x7121c8c477189d 0x49440b43bf99f2 0x313464f43c1824e) (w 0x111e18d866a87e7 0x23b222dc61b0c82 0x3c6c144818866 0x5142754483802a)) (q (w 0xd5c1a78dbc891b 0x12c665e8bd686af 0x1a4225ec6470bf9 0xd02292c5870b8a) (w 0x1a3471e43418896 0x16544eb80588897 0x574554893c80b3 0x152c23784688a4f)))) (q (q (q (w 0x3c6435584ff0e1a 0x2d7a29bc4330366 0x262c1b44549897e 0x3cf42ba88748aef) (w 0x15ee0e8890e8aeb 0x174a2cbc2b31695 0x19447df45ab8582 0x175e1cf8ca68b9f)) (q (w 0x150a2fac9791fb5 0x17142ee45fb8a0a 0x6922c5c58b0c13 0x156c3ff460b8202) (w 0x1fbc3fc88010fee 0xe7c1bc460d8f92 0x199e2b6863c8c77 0x1b341ea832b051d))) (q (q (w 0x25c75046918dde 0x1a561a68eb88d27 0x35e31e80d70c89 0xbfa34dc5051a1d) (w 0x33bc258469d81f2 0x12c632582750502 0x33ea362c50709d9 0xdd230dc2130c36)) (q (w 0x215a374c3770ee6 0x28e42a646f19fa2 0xf6c11e8ec68dff 0x54c362470387ba) (w 0x1c1e18481be8d8b 0x13e2242c4851471 0x19fa0c0c4f50302 0x160a1cac395072e)))))) (q (q (q (q (q (w 0xe5e48589c913d6 0x2c123a3ce1706d1 0x1e844748e530866 0xe941d48eb28e9b) (w 0x5a40b687168eab 0x1e3613e8eb28ee7 0x21fa3e1c9b51d65 0x222a3f0c8bf02ba)) (q (w 0xacc14747eb9de6 0x20265a789529007 0x379c416c98b1edd 0xdfc551483d85e2) (w 0x1a1e3438aae9083 0x331a421c5c912b9 0x1dee009817d0ef6 0x322a343c6871bd9))) (q (q (w 0x5941bc484f867a 0x164421548538756 0x21a61d58ae28b23 0x11b2440c03509a5) (w 0x32344694893812e 0xb044898ad69157 0x1f2e3e588be915b 0x1eec3fc81d10fd5)) (q (w 0x171463c47eb9ef2 0x130626084ae9177 0x224a460cd270ff1 0x1312467ce5b13b2) (w 0x236e2a0894302da 0x233246ecc811115 0x3d0246fce531afa 0xf3203bc00b00ee)))) (q (q (q (w 0xb541ef48eb8a0a 0x234c5bc87d891e3 0x27d443b88b71196 0x23e66fc8e2491ef) (w 0x1f7c40080970f95 0x258416c47cb91ea 0x386c13949018b8a 0x10641194903842a)) (q (w 0x241e2168a7c8833 0x2426323860f17fd 0x1502416c82d1515 0xd441eb490f9f2a) (w 0x7243c9493585b6 0x60e0c187d30fe2 0x3e2a000c6270001 0x194450f493b82ee))) (q (q (w 0x12f630784bc9297 0x21a2429c64b10a5 0xffc56548698c96 0x25762e28f36929b) (w 0x3eca4bcc6471f25 0x5c143497f8ca2 0x63e12c818e850f 0x30a2481c5251205)) (q (w 0x324c60249938b92 0x26563278994932f 0x2222b3c5090acd 0x4c19240898c96) (w 0x213e0e8884e864b 0x2ef203bc20d00ed 0x3cc62e49999bf2 0x120e10c848281e7))))) (q (q (q (q (w 0x12c23bdc6510ef5 0x149448044b184fa 0x267600b8f5a9203 0xe5a4d6c64f1745) (w 0xf242244397811a 0x22629280888793 0x3782224c0131339 0x14141c4499d8b8a)) (q (w 0x15e1e680568713 0x22c15889130365 0xd441a5800e9227 0x273604b8008937f) (w 0x2d402d89011405 0x27660b381be9203 0x6d24f1c17f1f59 0x17cc266412f825e))) (q (q (w 0xe2e1c58c5293d3 0x23b24f5c1530fb1 0x23ec3f188c315de 0x27ee1d78bee93db) (w 0x280e1d08e5d1e05 0x201a502c05f1e39 0x23c3d049d393a6 0x283632689a49413)) (q (w 0x11d450fc5a71769 0x29e40ae8b049483 0x113c21d4a45916e 0x2916522879a8877) (w 0x21da523c2310c01 0x18443be4a4b9efa 0x3bf47b487ba8efb 0x1ee4089885c94ff)))) (q (q (q (w 0x61403081ac9503 0x3adc0d341858316 0x231400188849517 0x2d62547c80711de) (w 0x1ec2112c225046a 0x30fa549c7c50c4a 0x224c9c9930482 0x1c7c2754aa59cae)) (q (w 0x1d363a688be8e3f 0x1812555c15d1b0d 0x250217dc4ab05f6 0x10ac4954ab39236) (w 0x62e033818a9257 0x1fe44658a4510ed 0x2ad6035843e948b 0x22ac55dcd371189))) (q (q (w 0xa143b748ab91ea 0x2af64e18e351572 0x2252560c1a90a81 0xa1455c43cf879e) (w 0x10cc2ce4acb9c6a 0x232a567ce831076 0x35f2569c5051302 0x1eea56ac469191a)) (q (w 0x2fcc234484f909e 0x3a746c44adf8b3a 0x2bbe001800895c7 0x2002427c84f10bd) (w 0xf544de4af1812e 0x19aa57dc7330dde 0x18fa57fc8fb1db6 0x47407d463f869e))))))) (q (q (q (q (q (q (w 0x1f441c9888481f7 0x6140d349e193c2 0x2cd670f8c48830b 0x5d60bc8175102d) (w 0x1f6444581e10f35 0x11d4448467d8cfa 0x2d3623a887e966f 0x150c2a384731895)) (q (w 0xc2c137867e969f 0xf4c1e8822f0cba 0x9b620b826c84df 0x105e01f8da709a1) (w 0xc5e1b983170345 0x144c32ec5111f95 0x2d4668987fd0076 0x1c9a5abca390075))) (q (q (w 0x5c00d87f51456 0x37dc4324a2b8022 0x2dae43387cf0f1e 0x324c5b6840b131d) (w 0x9f4140821519de 0x148e2a685150a46 0x4f25bcc03b1b9d 0x1f425c3c141063a)) (q (w 0x2ab443a814d1ba2 0xf742918a54955b 0x162a291c2130766 0xed452a458b85ba) (w 0x2e860358462972f 0x1e3a456c1d51159 0x21725d1c85703aa 0x3f842e94ba59d2e)))) (q (q (q (w 0x16ae23c85aa9753 0x263a5dac2b30ba5 0xc7c2234bb9973e 0x1e9422588d0888f) (w 0x238c45881e103ca 0x2f2651a803a977b 0x53c133828d0d81 0x168451b802702a2)) (q (w 0x1e0c4f98cd91a3a 0x1ca439689c91306 0x1e8446f85a71a1e 0x10cc3cd850f0f2a) (w 0x343c2ad87291b1a 0x1e6c28787a111be 0xde417c8702804f 0x19920a7c64f06ee))) (q (q (w 0x9c6e68c491b56 0x193c3d289a5114a 0x1e6c31380210c4a 0x1532013c78f031a) (w 0x9c27181518076 0xd3467b40278f46 0x1e3c3138026831b 0x176c2d28ae6804f)) (q (w 0xa840428cdb08de 0x1c842e382d10e1a 0xd8c68e80090f42 0xe340a98249049e) (w 0x10cc01387910ace 0x6e405a40278a12 0x1d84740878f0652 0x1c943d086ef0d16))))) (q (q (q (q (w 0x2b9c68e83630b4a 0xe4c284843302a6 0x16a0dcc0270f26 0x37c2133c0b508b2) (w 0xc6c10d46c18c62 0x38d44d984251bf2 0x1c0e4ae8ece884b 0x1e561ea89491495)) (q (w 0x1ea43dd81e50f69 0x26ce0ee87d88f47 0x2f4618d82851b7d 0x215a568cad106d1) (w 0xf043b14bdd8c4e 0x129c5a9817519e6 0x1096565842497bf 0x1ec25f1c39b1d51))) (q (q (w 0x91c2144be79782 0x10a65d187ec848f 0x47e04e811f0379 0x1d408483210351) (w 0x37ac3984ba38026 0x22c0144be982ce 0xa9c74a4beb8562 0x6a25f7c3d507a2)) (q (w 0x20e041828908ba 0xa266fc8a530aa1 0x22345f8c1cb0fb5 0x15442a68a5316a2) (w 0x1ff2529c5410306 0x1c9a3fec88d17e2 0x1bfa446c8170396 0xec5cd46ff8d1a)))) (q (q (q (w 0x2fc676b8dae9737 0x1b5431181110691 0x81434789470d02 0x29ca1a4c0db0606) (w 0x21841298349011a 0xadc15d8859101a 0x1b743448ad68dab 0x1b561c286d506d2)) (q (w 0xd2433c83450231 0x6cc1b3808701b6 0x94c126890b0dae 0x1b541e98c170dca) (w 0x21644068861070a 0x1b944858ad6810f 0x94c04383d084a7 0x28646e74087870a))) (q (q (w 0x18ac35942538bc2 0xa7a1a4c33704a6 0x3ebc407822316a6 0x13bc42e864d094e) (w 0x196432d859b09fe 0x38c1a4886b0c5e 0x94c01082f501a6 0x1a3c43386cf0b8e)) (q (w 0xaec16083370cfe 0x9241268303054e 0xda41b38bcd07a2 0x26244e887790dca) (w 0x21c0d886a71216 0x244c0048861101a 0x5240d84087870a 0x21e1c280871c6e)))))) (q (q (q (q (q (w 0x38e09381250e69 0x314405e866306f1 0x526253864d09f2 0x36d40a48f251aed) (w 0x1d8c09280e302f2 0x52631380210c4a 0x82129c9a51439 0x3a7479d42bb9aee)) (q (w 0x8217ac88311da 0xd263138303983a 0x18be23c808f19b5 0x3a1c4e081df0ac9) (w 0x189c010803b0a9a 0x3c022b2c6251106 0xbd44c18c230e52 0x27d41ae81df0d8a))) (q (q (w 0x17142a6876d1382 0x3e7403688830aca 0x35cc0e08e87028a 0x38c3e2803b0866) (w 0x840e181270242 0x23b40a48e830c4e 0x2ef4733435d8c4a 0x214c1be88951d0e)) (q (w 0x92433686ef1626 0x25ec2d287111106 0xad456f8cdb06b6 0x10cc71987a508f2) (w 0x25344d2803b0012 0x52474188e31162 0xd74042862511da 0x172c31380210c8e)))) (q (q (q (w 0x3a1c0f28f908acb 0x362444a824910a6 0x16943a587291626 0x323456f870b1392) (w 0x8401d843308ea 0x23b40a48e830c4e 0x27041ae80850c4a 0x94c6c446638aca)) (q (w 0x198c646870b0e96 0x10cc04285651382 0x3a0c31288ed06ba 0x189c01086470292) (w 0x18943b4873484a7 0x25ea2b2c6270042 0x11e415a8b830b32 0x28c2ccc7a50012))) (q (q (w 0x1662331c0850132 0x198c2b28851013a 0x10cc04282530aaa 0x3a0c31288ed06ba) (w 0x3cd477b42538292 0x94e313802104a6 0x27022b2ce4b0721 0x2142b285998a9a)) (q (w 0x841ae84330076 0x3a0c31288ed0c4e 0x19ea2b2c2530292 0x7a465087c5028a) (w 0x15344e08e4b08ee 0x10cc01d80850aca 0x23b4313802106ba 0x94c0a48e830c4a))))) (q (q (q (q (w 0x38c7258b2a8acb 0x1e9471d80991382 0x10cc01d80850aca 0x23b4313802106ba) (w 0x94c0a48e830c4a 0x220c32782fa8acb 0x1d2c53e87710aaa 0x1354203846d0e16)) (q (w 0x2407187350956 0x214050809d0132 0x189c010835d0866 0x3a140a48e8311da) (w 0x18942b288f304a6 0x127453184ee88db 0x161439a83f101a6 0x1be439f8b3b014a))) (q (q (w 0x38c4e887590012 0xafc15a873b0d6a 0x155c331870b1392 0x11e456f8cdb1706) (w 0x23cc2d3846d0f4a 0x10cc1298e850aca 0x3a0c476835d010a 0x189c31288050292)) (q (w 0x5263b4802081c7 0x152c46f42538c4e 0x141459542bf88de 0x274453184ec87e3) (w 0x172c15f84690e16 0x189c01084e30076 0x1a544d08dbe8cc7 0x160447f888b158a)))) (q (q (q (w 0x2cec51b85ab0aaa 0x232c62389f515a6 0xec2e582bf0f36 0x1954313802109c6) (w 0x1c2c3a586630a9a 0xafc23489c90eb2 0x84271803b0b96 0x198e07183f10c4e)) (q (w 0x84212854d11a5 0x138c01d86c58c4e 0x712367c6270042 0x2e0c2d28463156a) (w 0x26e403d8009056a 0x10142778987028a 0x125c250840f0816 0x134c3d388e71996))) (q (q (w 0x1da42128b2b09a2 0x198c367853d0926 0x11a438589d11376 0x138c01d85cb057e) (w 0x198e07186270042 0xad42ea8df10525 0xa4c49180088527 0x332c37d81630e8a)) (q (w 0x2cc68784b709ba 0x261c3e381e91272 0x10943d388e51166 0x1ca438886cd0c4a) (w 0xafc23489c90eb2 0x84271803b0b96 0x109401046cf8c4e 0xec36786c48dab)))))))) (q (q (q (q (q (w 0x1b16313802109c6 0x23fc367ca371195 0x1b762e582bf0a9a 0x222c37cce23150d) (w 0xa9c16082a30542 0x28c36785c91192 0x324c2a6879b1042 0x49409386270042)) (q (w 0x11a44e487590dba 0x72367c5cb057e 0x4940938c6703d2 0xa4c20d85d48dbb) (w 0x248c004879f056a 0x1bdc2ab89810dba 0x38424e87150dea 0x343c27481450966))) (q (q (w 0x1b3c2828a9514f6 0x49c09081250d8a 0x1d2c39487590cc6 0x1c2c4e486cd13a2) (w 0x172c15f84690e22 0x138c01d80e30c4a 0x1bca070c6270042 0x10142128bb1044a)) (q (w 0x104292849508b2 0x17bc70e40418b8a 0x16e4202804116de 0x149405a805b04ce) (w 0x2dba020cb850076 0x2994202841f13d2 0x2d7c06b405b8b8a 0x328c55b87030be6)))) (q (q (q (w 0x286411e858713ae 0x26741638d908527 0x171411e82930af2 0x161c4eb8ca31432) (w 0x334c02042939bf2 0x258455b8df90526 0x842b285250b0e 0x16a020c5c50c4e)) (q (w 0x99c4b08ab713ae 0x161c29285c51ad2 0x36446c788ba80b7 0x26742f788a48527) (w 0x37e411e8293058e 0x286455b8ca313ae 0x57404344958b0e 0x8424a805a8acb))) (q (q (w 0x159474144958c4e 0x84323864d1d0a 0x822b2c1d50c4e 0x1b1631386639e6a) (w 0x29bc27c840b1759 0x1f8c74184a711fa 0x21c0a2814b02ba 0x1e9444a81d50aca)) (q (w 0x10440282d305a2 0x8447688e31162 0x1b1474286250c4e 0x377c7414565892a) (w 0x306c5d786cf9382 0xfd47e58c088de7 0x8437983f907f6 0x3b7c47188b10c4e))))) (q (q (q (q (w 0x22c4a086c71312 0x125431288ed100a 0x1b3a1fac3610082 0x10b41fa854d1622) (w 0x2504363874b0b46 0x26f417087a50116 0x15940048e9d1066 0x155447686c51d0a)) (q (w 0x20141b086270042 0xa9c0208625092a 0x15960eb859887eb 0x15946ee80ad1d05) (w 0xb7416b87a51b0a 0x3a7421b89bd05c2 0x189c0108f351d0a 0x189424a880506c2))) (q (q (w 0x241fa82a70082 0x129c3af8f74886f 0x8421b803b0c9a 0x125447188b10c4e) (w 0x10de1fa8b6f0c4a 0x3cd471b83851d09 0x754741815d15ae 0x1e946c28895015a)) (q (w 0xb4c16682c705a2 0x189c01083f5086e 0x1043128495100a 0x10de1c28e3687eb) (w 0x1e9447688eb0b31 0x10431288051d06 0x27022ccc4951d0a 0x22c44f68a951c2a)))) (q (q (q (w 0x23b42198e8511c6 0xa82362ce830c4a 0x245404283311c12 0x1c94497868b127a) (w 0x5741fa85c50d8a 0x189424a88051d06 0xcb44ab46c58082 0xe1421b89150662)) (q (w 0x166636285988d8f 0x1f143f183051eb9 0x74c0e68a4907ba 0x20142a689c1079e) (w 0x1db42cc46c58c4a 0x171431380210d8a 0x1b3e020849507ea 0x1f8c52489dd1b09))) (q (q (w 0x23b45ac8e9d0ace 0x189474183f506c2 0x24fa379c4951d0a 0x5744e083cf086e) (w 0x15343128895100a 0x25c79a8e850de6 0x189c01086cf0012 0x189424a88051d06)) (w 0x24b427c46cf8082 0x1b3c32684a718b6 0x1b3e1b086270042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241639479),(1,282282671080314557490545295391),(3,36271648783038509220282407),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,1982578),(18,91284746309640615218200616),(19,58335984021707869430980624),(20,71946493676246668789299004826024402958),(22,309512515282083774287235506190),(23,127242025229758921382625287),(24,114910240563337),(28,130857051480199),(29,16309264602),(31,1720455),(32,16174538807),(33,75264634791069379107094560),(34,139104932995265),(37,905307647808536711),(43,17780392065163276738257190911681462289),(44,139104932995241),(45,136905507086512),(59,6494033120253912924299),(60,9335142496116747673801),(64,626473225306158197038409457805),(65,61964385023750113577902234),(67,309517350985362219609727647761),(68,1130540411842420905),(74,12323713114714021289998),(79,1504246260704862239),(85,95668115996815),(86,133605831172277),(89,1585320401255899168),(90,136905372827824),(94,134156727894235),(107,1121523863450353816),(110,34458075608697675058839575),(111,52174511276858908223245567086349860904),(112,393708457991631082978281766926),(113,16643448862),(114,127242468005662085500534803),(118,70424098393610353373347857),(121,990912328236195987),(122,1126003273486385299),(125,7748434236364347834515),(126,703177750965524787600633831443),(133,7822122132917426733192),(140,14462490561363849658374),(141,716156463526002742),(143,716157013416091783),(151,34155733405747540530479118),(152,1012654900665982928595003195398),(163,8929251076100354228381),(164,10671513714),(167,8966144546653372637338),(168,16309297370),(170,117570471193471488694116358),(172,117570471175457090184601610),(175,10588940040805330313248),(186,8080538682834816122944),(192,619036518643388704525888225426),(193,864778000343892001),(194,544759510679549846363074363538),(195,878304192523108507),(197,8043618172539877081231),(198,136902151200949),(199,1085463729074856075),(203,14508844018487257410486286),(204,7158178969948368552070),(208,11142090152090762821673),(220,43525941674080269544693776),(221,716158662482206859),(247,166029410197518),(248,119857371242526),(249,16980074671),(251,873790146729820294),(252,873792345753075846),(253,873796743799586950),(254,124804368777350),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(264,16643940406),(268,107214464712872),(269,76473745663674068514472104),(271,1324087979945549830),(272,616528295297606207376669925408),(274,1135039608926822534),(276,6862995026075184152712),(277,139104932995285),(280,102266997989527),(281,36271648728984866989113378),(283,1071958978312134825),(285,1071980969417097350),(291,128102769434758),(297,10671513655),(298,10994520702001000833034),(303,102266259734699),(304,95669055742090),(305,102266125508746),(307,136905372573872),(309,711654513233231905),(310,25942769225122153660669548427196984680334556897306),(311,64475265903537215234865257122017591328),(313,136905372598445),(316,8412670175645214982294),(321,8301845566324644954248),(323,1071953480082743435),(324,136904298381457),(328,8117283551094550700171),(329,9187564041573959565480),(332,4169401058205423108110),(341,96718677764131256539545629),(349,15973703794),(351,131956160462929),(364,75264524673627466696597649),(369,10551785333982039891993),(372,864778000343957537),(378,614074480956168116796440150042),(381,1126033512673534099),(382,102266662445202),(383,133052988022930),(384,11142342353119804121105),(385,16174768242),(386,106114617516185),(388,716158662817660982),(389,114859759342597481028821024),(390,990912328102273183),(391,517249969341432039186687935647780430217282),(392,128150416794022560659816468),(395,56826413419416140163268748),(402,120409073836179),(410,37783212016547850265255962),(415,95664692748331),(416,136352327991353),(419,86447051251253678101094432),(420,16174768183),(427,9187505471138766872729),(429,32342123342433154566053902),(430,136350113316919),(431,37783101309056862373797917),(433,37783101309053563839152154),(434,1657386792259428400),(438,309519165923766780676683456544),(452,71935698462054451558178876),(453,14020088509751536082989),(455,123617277192009961460531234),(456,3579082722149448949774),(458,117270416639030957860732957),(459,1860027330181980177),(477,160948829608218254740908326926),(479,71937986137575208193802382),(480,864778549764112448),(484,284361177655804617240852458975203837999482091549876258),(485,8855446047466539458593),(486,3948040131521341022225),(487,9150593972440189042721),(498,34458075586179676921987090),(502,137455262523578),(503,137455330025667),(504,5534586225398708256782),(505,623979815212848661163731550350),(506,132503029899319),(510,1135044011537080521),(516,179225227747334),(518,13490135175),(523,945842793569402910),(524,36271648769517263635447842),(528,133606300934298),(530,139104933011676),(532,864777999537848353),(538,7017998479299053705291418459914246),(539,86745039536134485736423450),(541,14631444683),(542,13691871370),(543,14631395466),(547,1139548159443673269),(548,8966189596942492098699),(549,1139536065151385745),(553,1126030213669077197),(557,1139548161390117045),(559,1008893182312103969),(566,136350113341495),(573,111234162421339913628229664),(576,136347495653451),(577,71939498793112199188775054),(578,72846193360510446223368386),(580,132504641470609),(582,1558330689396105298),(585,131956429430928),(586,16712081463),(588,1080987064260730976),(590,1522279351851835410),(599,1089990970819895442),(600,9335174000421002158253),(602,940906973449711062665287909435),(605,1008911879848984609),(606,1139547611231699154),(608,1103514964244193426),(609,959382729375531144),(610,8117274542246028517515),(612,9003002017000365203609),(613,9003002016999626956948),(615,115462211027079),(624,297135835857880420980431011864),(632,121510733373638),(633,133055739748507),(657,1139534413736288408),(658,16712081603),(659,27506087995559712257204238),(660,240188176272882659873069162527),(663,1071953479747092526),(664,136903493427381),(665,104581381537565557044248668),(666,9224358432388037197980),(667,68006025366399825278615566),(671,1253511),(672,1008911880251736097),(676,121510330359961),(683,23757471843),(684,1982691),(685,34156102444244243623182365),(688,76171182054767300943806523),(689,32342381650910976496066607),(690,1117013656081784849),(691,4612167953619255377949),(692,1589829498441433102),(698,86446239720617418101612566),(699,1292566082363932698),(701,2398346975798534291481),(702,5071166967464188801415526418202780),(705,1288047087694561297),(706,1621361843598065704),(708,708169410360627974135089586208),(709,132505111371945),(712,936859236700594312),(713,3579078226246335963158),(715,34155991687204313848209440),(716,623994625698012713319131439136),(725,1657386792527601681),(728,123314123386405014953541657),(729,307042076882487431396084695084),(732,8892357580805304238225),(734,1135039063398686862),(735,138554573168812),(736,131957301805228),(737,27808651491859996669722653),(742,4169256924873861890079),(743,986394983640031391),(747,58337570689430827004280978),(754,4612203982417885093917),(756,940939013525403965817992208413),(758,9335178535360402260172),(762,1085492869622939805),(765,12987070831177367224352),(772,132506722107568),(773,8117274542246364078220),(774,594278926746499123725306429470),(781,9335178538109181067445),(783,1135041812513841332),(784,1135043461982617780),(788,224308426063926),(791,12322934006825852723217),(795,309519165923789298674753200160),(796,1020099166546597742856454406176),(797,9224241334398605303962),(799,1121530463204581529),(814,8966144564247773536460),(815,229),(816,102258205646891),(817,16980516978),(818,75264487577456443579949209),(819,136905574080711),(820,14630674522),(826,14351864145614343323654),(827,3121521),(828,14499438098204019736582),(829,10671571097),(830,1008911880117420065),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,34156139337718097458356256),(836,3514655),(837,3547451),(838,15101141137),(839,14499591230488700059682),(840,130868618297737561342558240),(841,2398324453953180532767),(842,1121529913448865973),(843,1085491219483205826),(844,37783396411922195417628704),(845,12987070839973862924320),(846,133055068405939),(847,1080950780377014302),(848,3416349),(849,3547421),(850,3023135),(854,9298028306845622304814),(855,1950141653927059470),(856,14499591248083033849922),(857,215512333041718),(858,3187043),(859,3187015),(860,16980492475),(861,3186983),(862,16980385949),(863,3350823),(864,1621353596187115559),(865,3350827),(866,74961518176229193322782753),(867,309512515282083773737479692314),(868,3481903),(870,3547439),(871,1085491769774661687),(872,3219811),(873,32342160285472444234817567),(874,139104932823154),(875,3383611),(876,136902151209141),(878,5866744738157469376545),(879,309519165923766777377276010522),(880,3350845),(881,711649014735487006),(884,9224218816401005461676),(887,3547457),(888,13577884607723579703350),(892,5050921699084288554401875635789970),(893,14942313105852063088706),(894,15052993570294320398402),(895,1026944424797028497),(897,9298244505467333542065),(898,55497419007053436558229601451265015874),(899,716158662482116662),(900,37783101309053013345042446),(902,3481935),(903,3514703),(905,14020088509750529499165),(907,1080944184179867760),(909,10671562894),(910,12802603372845937917984),(911,34155733486844772838801434),(913,27808651527886044909617183),(915,702641815480746012),(919,3023201),(920,120407194837134),(922,1116972981198831736),(923,80273610948714),(924,125903880405126),(929,9334921798841869369497),(931,63145348290970494991996903881989120026),(932,1126033512673722554),(933,3416427),(934,594277110627318278956679159834),(937,5387097863744825712655),(938,9335133469124001595504),(939,2842959),(943,9335079443522806939842),(944,11585118278274758623261),(945,16309248150),(947,9224493566767822184658),(948,16308756627),(949,115460734697624),(950,16980533486),(951,1026919683100868776),(952,109412398870107955571154991),(953,8855279414832968810608),(954,9224214307853307166858),(956,3416445),(957,120409074024595),(958,9224493566766949744839),(959,1957934),(961,3383659),(965,34156139261156903793066016),(966,8855288434678083944560),(970,6490925728341436600939762757861424),(974,4543737650481146651058823999266847),(977,8265006121922442043416),(982,684627416971264024),(993,5071196670469345295969488882434160),(997,623994323392500606947553566752),(998,13577366650333239771233),(1008,8855419042361449373723),(1012,1126033512673812693),(1013,1008911880251703329),(1017,12323505958480970825742),(1022,1031429878388588577),(1025,11142342363015744405542),(1028,37782289539703984942719001),(1029,1843281),(1031,80273610948662),(1033,837749804301860922),(1034,34155733486824979280683033),(1035,864771402066083904),(1036,76171551124784806201032882),(1038,981864992377716826),(1040,1008886590141939808),(1041,2951812335760220307470),(1042,1080983763846643793),(1043,2730433392477196206094),(1045,10671472667),(1046,37781108803955435071840278),(1047,10670530575),(1049,37782879758955350617096239),(1051,1135006073687965820),(1053,2031722),(1054,37783174879836731571675161),(1055,11621863147636018077725),(1056,1012669107979486760398422941730),(1057,16980336815),(1058,869297544769175725),(1059,8892402627796627103889),(1060,711652314142883979),(1061,183623810736142),(1062,87421241925678),(1063,67705454140998943064186894),(1064,15168036999),(1065,1139513521471742109),(1076,1139513522008613021),(1085,1135044011537342675),(1088,10067452039),(1094,58034195383254618657267743),(1097,1504242962169978911),(1100,539769061058762446553242501160),(1101,707150362641645626),(1109,100954604177821756203958286),(1110,4169256927621567168529),(1117,136905372745894),(1120,9298167939323516395550),(1127,2730433400723600564246),(1133,554663635604321152065554440225),(1134,8265006121920630620221),(1135,131956428898385),(1141,4612167956919937654801),(1144,106115221528721),(1147,76170591758953643703533615),(1148,1121520016502046865),(1150,16309248198),(1152,9298280543063666720913),(1153,1121529914053107885),(1154,1504264404458881094),(1155,13356357008817132494946),(1156,9335174031211018813617),(1157,3383583),(1158,2629919),(1159,626465367804920604102992543777),(1160,1139544312226996437),(1162,10551947470165694996502),(1163,1292568830941724704),(1164,8264979067335235330075),(1165,3383599),(1166,12986944725439260139551),(1167,29319698112917294823981078),(1168,34155733468806181718056982),(1169,96217939001483),(1170,9298244511517264814256),(1171,133605764063437),(1172,137453651615891),(1173,321265106610177819400349458747265062633608),(1175,3547423),(1176,11806425149669892284448),(1177,8855419025868775497821),(1178,869298093518168209),(1179,10671513742),(1181,842260551895662620),(1182,10551947470165694996494),(1183,86441775180659589822799886),(1184,11142315338119512449038),(1185,1008911880251637793),(1186,8965991420966902775942),(1188,11806479192865622130736),(1189,990912328639144095),(1190,1139544312495481045),(1191,14027399318),(1192,10551974489564368805902),(1193,10551947467966604615705),(1194,9335128978718580891786),(1196,309514328670813196232205615135),(1197,9335178538109382574258),(1198,138554639917225),(1199,19647258394216945615552526),(1200,136905507086549),(1201,3121505),(1202,1715924790516776992),(1203,76168193357941247314985006),(1204,5866722219609307922478),(1205,5132068675008003042503825859084482),(1206,87421443276936),(1207,3514721),(1208,2892097),(1209,1445708812874547232),(1210,29319845686888028321480733),(1211,132504104665257),(1212,139104530112690),(1213,2951812344557387202574),(1214,1292586425543950368),(1215,990912328303599755),(1217,3383643),(1218,2892123),(1219,1134987379708313724),(1220,3416379),(1221,2580767),(1222,6862904954082770862138),(1223,9335079445721964413122),(1224,1139548159443738797),(1225,124256559382697),(1226,73449401725068867697614982),(1227,13288923274),(1228,1135044011537268957),(1229,137453719216323),(1230,1135044011470110894),(1231,589328374592813001318297878667),(1232,106114617548957),(1233,139101174358189),(1234,2048175),(1235,115462009725075),(1236,14315123807345938333762),(1237,16644292638),(1238,73449401720558119835222150),(1239,87421510426771),(1240,102815008759955),(1241,8264843959344669401113),(1242,9224241334399545000109),(1243,842260551895662682),(1245,1597590),(1246,16644571200),(1247,8412584594056007590023),(1248,16644833376),(1249,1139547611231699122),(1250,19647258394225192422604814),(1251,14698143891),(1252,3383631),(1253,34155733468821026131673119),(1254,11677196303),(1255,12765561280206010277919),(1256,3416411),(1257,1134993977180651535),(1258,2951812344557387202577),(1259,139104933011688),(1260,120407194837142),(1261,1013431425616593053),(1262,132504104575133),(1263,995401632870244488),(1264,1135009371148263485),(1265,9224358427989453955211),(1266,19647110820264355939139598),(1267,136905574121529),(1269,8264843959346414444571),(1271,10551947470166701629462),(1272,1139547611231748280),(1273,3481969),(1274,1135030266030686301),(1275,94905289007684416478355482),(1276,792727552393306248),(1277,9335178534809304047797),(1278,37783211921949166198521888),(1279,3121515),(1280,94904624852840169098043423),(1281,9334921798841533825192),(1282,465519862226156918735029526667),(1283,623968930305139101836910133274),(1284,1080943082922696719),(1285,106115355795602),(1286,16309248175),(1287,2170465435547780508135207559380998),(1288,1126002723126460477),(1289,11142315338119445266446),(1290,8265127720761850642528),(1291,8781487944834846146698),(1292,16712081592),(1293,19647258443765338347929626),(1295,309519165923789306921090285597),(1296,8264857500385557954656),(1297,3481963),(1298,32644945066126123295170586),(1299,1071952929991499918),(1300,11585073225236054728730),(1301,878288799226003489),(1302,137453651910810),(1303,1080959577744744497),(1304,1080943079768596527),(1305,14020088508102268911676),(1306,133605361270938),(1307,13577366650333239574576),(1308,8412728729038447247554),(1309,7084252354570109820987),(1310,11208409223),(1311,1368199),(1312,37783101309056310470508573),(1313,19647221496230696194383889),(1314,554663030919919803777187184672),(1315,75566866831512464336035991),(1316,12953493680),(1317,8265006138415116664865),(1318,37783101309053562094067729),(1319,2028404386284037923462673126735878),(1320,7121222421509420777611),(1321,864778000343941153),(1322,1116998823077904536),(1323,8892357587952331268290),(1324,1135044011537268948),(1325,87421510361227),(1326,1843405),(1327,8818412964777196601498),(1328,12953518253),(1329,10671538203),(1331,16712106153),(1332,648548036309671951),(1333,114912455286937),(1334,3579078221848289452046),(1335,1126020317460406426),(1336,106692315775975039995224123),(1338,1126020867820241100),(1339,11806479192865420607517),(1340,1008926170479853643),(1342,13356005721448725102666),(1343,8264852999535111446559),(1344,981868287690530839),(1345,940945658153299779342303985744),(1346,3948044635120968810538),(1348,29319698112917294823981070),(1349,623988277804297955955510034580),(1350,16309403835),(1351,5111707018198229714351141765373984),(1352,1139544862452711644),(1353,16644243480),(1354,12765709902292852490266),(1355,3579064711052293357600),(1356,1657386792527921249),(1357,61057026490673648194666635),(1358,1585333595798052896),(1359,106115221495953),(1360,139101174431901),(1361,123616834470152191827386402),(1362,8781492447333552603182),(1363,616566981956874076480680198176),(1364,1292583126337929242),(1365,12765628834200420835359),(1366,8043618172539943247899),(1367,13577312604388260847663),(1368,1562802403186180128),(1369,15237492522483032907790),(1371,16712106225),(1372,1139547611231781084),(1373,138553095848011),(1374,626472924476817994562544238760),(1375,15101296721),(1376,554663635604325655665584472097),(1377,3579082725450802528270),(1378,136904365695145),(1379,436899746356125713),(1380,986403780672577675),(1381,1139547611231649965),(1382,9224241334399142174874),(1383,1630439419180580962),(1384,37783211921946417352228890),(1386,12323433926726932578318),(1387,1288047087694594065),(1388,106694824587215559564427344),(1389,2951794321361710825489),(1390,14295441555),(1392,1558327940617035802),(1393,896343548706403913768792506459),(1394,9224245838549129355418),(1395,4612172457219889520669),(1396,309519165813032273038830600224),(1397,990879339733221515),(1398,106114483200145),(1399,430837592005184444375526277151),(1400,1080950779504091151),(1401,1914091971287580689),(1402,8892402627796627038377),(1403,36574175444396339576037408),(1404,103916332540050),(1405,13024518314303406080032),(1406,86321931640968),(1407,619044982046508250460823978104),(1408,15033327712),(1409,32342344757422826727931921),(1410,2951812335760220307473),(1411,10671538191),(1412,4169297444625050714129),(1413,1008893188151312417),(1414,873796744672108682),(1415,37783101309053012942479389),(1416,133605428519114),(1417,1139540462862344379),(1418,14094090375),(1419,106114684649625),(1420,132503030833198),(1421,878307482668359705),(1422,136349642842136),(1423,1171591),(1424,4612208486017445355549),(1425,37783101309053563839332412),(1426,27808651527870649867649046),(1427,1085498366040080493),(1428,1080950778497736734),(1429,675590527747964942),(1430,19647258430245742634549270),(1431,581655),(1432,71938244396500788295458962),(1433,10671497351),(1434,67706967156870089911959585),(1435,1080969470195408960),(1436,132504104689837),(1438,8377254202826782809875593961103402),(1439,1008911880251326497),(1440,76473745618638075261067458),(1441,16711065657),(1442,14020646961052125724729),(1443,1094495670428213395),(1444,16711491737),(1445,34155991687204313848217632),(1446,1080966171660525626),(1447,1010265462141132823407404531744),(1448,123709890478110),(1450,680007),(1451,8966144564247773380802),(1453,1504381501306388552),(1454,16779190318),(1455,14094164121),(1456,9335079443521531822237),(1457,1139544310682984601),(1458,1049439879589732502),(1459,11806353092076122865689),(1460,14020088509751939129436),(1461,8855139796093399121951),(1462,133055538430150),(1464,1558361475721682970),(1465,132504104698001),(1466,136905171419337),(1467,87421510426766),(1468,16644808922),(1469,13288857753),(1470,98967590600758),(1471,8412584596254762442891),(1472,132504104665233),(1473,4169450593403546238990),(1474,16309428443),(1475,99516071198856),(1476,37783396411922745173442592),(1477,130857051955366),(1478,9334894772295564476554),(1479,1139516821147566234),(1480,1228935),(1481,9224462010780346433682),(1482,29319845686869884500394006),(1483,9335169500119573962904),(1484,136902151151773),(1485,995415378645098697),(1486,133055538405577),(1487,16242131145),(1488,71334740861516985543000203),(1489,544757696146978173362172469387),(1490,981886976972283931),(1491,1126020867819782219),(1492,34156139261156903793131568),(1493,1855584755664781344),(1495,8412710713539151020189),(1496,1302663),(1497,124526480426531339891343440),(1498,13577312604387119996975),(1499,783720353943920781),(1500,76473487341701395654590658),(1501,136902151110809),(1503,9298280542513911333085),(1504,136902151209113),(1505,136904768495769),(1506,1121527164670066862),(1507,11806479192865622130720),(1508,133605495488666),(1509,139104932528309),(1510,11806479192865622065184),(1511,16980517083),(1512,8744765601171123798112),(1513,102815008792729),(1514,1121523865732325550),(1515,9224462011331243311274),(1516,2398328957001978265617),(1517,9224245841297908424861),(1518,12885844032),(1519,8966104013705023971392),(1520,15638225106),(1521,9224466517679649759386),(1522,616531922665428433212449357856),(1523,1121502422704242712),(1524,120407194837127),(1525,8782530966338704681682979587874833),(1526,73450582456301171074187318),(1527,792352958149339777467081490464),(1528,76473745668177119258583212),(1532,1130540411238703316),(1533,4169432588352093552672),(1534,12765561280206480253002),(1536,136904768495797),(1539,309514329630138468605683433504),(1541,10671472775),(1542,309519165923712737481087778833),(1543,119853948690486),(1544,123615100291544634567647238),(1545,11806479192865420779552),(1546,117269494144196338226946082),(1548,122407096840658888262115334),(1549,8412728729037172129949),(1551,1071953479478657070),(1552,1126002723327918234),(1553,1085463728873529489),(1554,623965304708415998803279527983),(1557,29319845736440270149992480),(1558,842260551895662646),(1559,106114684625049),(1560,106114214731921),(1561,106115490029721),(1562,1094478076094660755),(1563,869298643206905910),(1564,39216688545572550453213186462703657100),(1566,1121529913046163637),(1568,869298644482064438),(1570,869296444452053046),(1571,1135039062525976672),(1572,1008893188419747873),(1578,133605831172274),(1581,1094498968963334290),(1583,71938244391981243870298246),(1584,3579082722150455705617),(1586,12550660243),(1587,87421308977176),(1588,120407194738827),(1590,1026937276964856002),(1591,626473226745148367570164220060),(1592,309519165923789295375412863002),(1594,96718234826095207838384153),(1595,986391685037899935),(1597,11585118260682304167978),(1598,86871082655759),(1599,1657386792259166225),(1601,87421443252359),(1602,1080969473349263407),(1603,102815008792726),(1604,12987070831177165439005),(1606,1504264404458881038),(1607,864777994169081871),(1609,195),(1610,16309198998),(1611,837768498281513018),(1612,986391134678106271),(1613,96217938993287),(1614,120407194804371),(1617,136905507086517),(1618,71939498793112749145948328),(1619,6936818043812565958802),(1620,9224218816400669794443),(1622,810742502202261534),(1623,37783101309053011197304846),(1624,864790096045736000),(1625,6862891440529069260833),(1626,58034896418080613427060769),(1627,9298244511517264707756),(1628,7084391984856363483200),(1629,837765749099577482),(1631,905307647808536721),(1632,130857051668551),(1634,9224358440635515224202),(1635,1126020317459988618),(1637,1135026963334570077),(1638,8264857502583775559738),(1639,4612172466017123393565),(1640,9150566928848098377817),(1642,1008889889078911009),(1643,4206303533759142887458),(1644,1504261105521393734),(1645,1504261105521393678),(1646,10671595667),(1647,788217355763310608),(1648,1126020313701834890),(1650,136905573851303),(1651,87421510402183),(1653,1135030815786959004),(1654,6936818046562083356826),(1655,1139547611231781052),(1656,6936818043812565958807),(1658,79168461463567),(1659,106115422945461),(1662,6789199049178161004692),(1663,6899798439480270045208),(1665,1135030815786868892),(1666,136902151110825),(1668,115459325362322),(1670,8412728724089973784721),(1671,1585329197751697440),(1672,10604142622),(1674,8892357587952868163778),(1675,16980517051),(1676,9335174027362191507637),(1678,1558304301117038618),(1679,11585037196439035723823),(1680,106115489980561),(1681,990912328639144093),(1682,13355929156955920621615),(1683,9298140884736309698590),(1686,8080633257327412322444),(1687,131955691233424),(1688,1080987620392738960),(1692,10403102867),(1693,1139516820946280621),(1694,1071953480082833547),(1695,941344690761965702),(1696,7121294485151041167390),(1698,136905372475561),(1699,8265123235304366096417),(1700,9187347845151808798750),(1701,589318098059168901528709841030),(1704,1121502422637977753),(1705,896308694488260742),(1706,98967590600819),(1707,131947905556534),(1708,869293696008462390),(1709,15101288605),(1711,828761847775830152),(1712,1585329197751664672),(1713,9298167906338033598497),(1714,76171514199768713013887147),(1716,132507124932784),(1717,37783101309056312685330464),(1718,13356005721448725102634),(1719,7084252339176946802713),(1721,87421711663243),(1722,96217939026059),(1725,1089996466230231208),(1727,96217938968721),(1728,7121271967152904314910),(1731,1558304301049856026),(1733,139104395681967),(1735,124806650757288),(1736,1026919682631073959),(1738,16309248135),(1739,1012654900665982928595003260938),(1740,990912328102273181),(1741,37783101309053563100954672),(1742,75260244465995231544442912),(1744,623994321104807050901956452378),(1748,15200680128819680116784),(1749,16711688361),(1750,123708011520153),(1751,9187577554575019221164),(1753,1139513522210095258),(1754,133605361016971),(1756,810742502202212376),(1757,98967590600810),(1758,1026919682631098536),(1759,1008905284121591904),(1761,32342160285460896812359702),(1762,1121528813534429352),(1763,1121528813534380079),(1765,16175194158),(1767,2031858),(1770,1504252308689960974),(1771,8265010636518528974944),(1773,68915892990005414580166795),(1777,133605361328329),(1778,34155733486820580227538966),(1779,10551803352778528759833),(1780,8264974609920868843616),(1782,11806425149670160719904),(1783,11806208974138932191257),(1786,9187311814154826997899),(1788,2040037),(1789,869293696008462448),(1790,106115489964177),(1791,27808651491857247890653210),(1793,122408351372412926619615298),(1794,34458075586179676921987099),(1795,6936682921528617214091),(1797,96217939001489),(1798,106390084321065885076029457),(1799,21763284487978060213207046),(1800,87421711687819),(1801,2048046),(1802,1026944423119003793),(1806,16779190447),(1809,136905506693301),(1811,14020088509750865256508),(1813,1441249191900184608),(1814,309514329630138465305336471574),(1816,32342160285446053338259470),(1817,8412728728488221622417),(1818,1139547611231649980),(1820,13578425000094364835885),(1821,132506252443793),(1827,8117414164280441471121),(1828,1360122824748253201),(1829,9298276025712023183453),(1830,136905372442797),(1832,136904834940982),(1833,131951059804241),(1836,86865042857999),(1837,1288055334098952214),(1839,139104932503705),(1842,2398346971401226027025),(1844,864770297587687439),(1846,34156139337732941200875552),(1847,4169450606599229636640),(1848,12765709907790813421594),(1849,9298140877039728304144),(1852,9298239962829606625341),(1853,8855419025868774957083),(1854,34155733486830477442932768),(1857,16644784218),(1858,16913465468),(1859,16644276252),(1860,1585388571379499040),(1861,37782879876034095910985742),(1862,118479157797546218477649944),(1863,792357796324418850233786949664),(1865,981886983952621703),(1868,8117490716677812420753),(1869,6789217056979600720008),(1872,19647073926784454924427278),(1873,7674552679528794251400),(1874,136905506594969),(1875,995412625906122888),(1878,959367886237016200),(1879,810742502202245148),(1880,136905573605529),(1881,1080962878159519856),(1882,1135026959979126877),(1887,1139547611097333965),(1888,1085498367650832557),(1890,58035339139943329654644769),(1891,1026919682966642856),(1892,10551803340134145040398),(1893,58337533795946528882434106),(1897,1116994970222714923),(1898,106115288629401),(1900,136349643333656),(1902,9335178535360402038965),(1904,1080966172666880043),(1905,8458383848191200402402401539301402),(1906,10551974491763392094230),(1907,136351924568119),(1908,16644522042),(1911,106115422855313),(1912,8855301930079440609313),(1914,711652310518341665),(1915,16644964464),(1916,981883686357368922),(1917,54408192786748712834834463),(1918,711654513232846881),(1919,9150566947541339070491),(1922,810742502202146832),(1923,702645114417979425),(1924,54408008319310178454085665),(1925,139101174341777),(1926,9298275991627162722397),(1928,136902151053457),(1930,981863889644150799),(1931,8855139800492855271457),(1932,32342160285446053338234894),(1934,56826155056903920744022156),(1940,66498041301226114029617291),(1944,1135009369000632363),(1946,16980533489),(1952,53198934853679317580349574),(1954,10671538323),(1961,9224358431288592842909),(1963,67705712670180088998838368),(1967,9297870667660967288857),(1969,67706967192906584519057504),(1971,8855446057364291846193),(1974,11584825526706189361181),(1975,11585118260681968443421),(1977,76171218993309590941819074),(1984,114852565058373787260248124),(1985,12322934006826255736902),(1990,13614206068893428342816),(1994,1139531116342124698),(1995,58034269170230913495998497),(1996,58035339135439730027274273),(1999,37783396411922745173434400),(2001,626456299680519723188659241094),(2003,12765858518331776286746),(2004,47153494035810483368894497),(2005,47153494035810481221148689),(2007,1126020867820241035),(2008,76171514204273410609610896),(2010,13577312604388730609711),(2011,13087522968),(2012,37783101309038718284464145),(2013,4612194984013112664081),(2014,12766281925968196763674),(2018,702640711069343769),(2021,1094500068475175116),(2022,75264192123261402676166688),(2028,8855279415932480438384),(2029,1026944423521960093),(2033,73450656270317760810721474),(2034,1414215499172503602),(2036,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c27c80ef0ec5 0x365439a46f38c9a 0x19342538faf0de6 0x1bce31380210c4a) (w 0x2be237ac5651609 0x18544bc866b01e2 0x134420386d31c96 0x16e424589c1099a)) (q (w 0xd8423786f50f4a 0x20140ae88e31162 0x189c01088ed0866 0x1043798e830c4a) (w 0xfd43044615892a 0x6dc36289cc8c13 0x1bcc741815d122a 0x189424a880507ea))) (q (q (w 0x2c9c56746f58082 0x43437a86a70e96 0x1854304856d09aa 0x1b3c37985550b8a) (w 0x2b8a304c49507ea 0x23b42aa83610b32 0x1b3c3798e830c4a 0x191c353874b092a)) (q (w 0x166631380210c12 0x6c230ac10d09a1 0x1bcc741815d0b32 0x125402088050c2a) (w 0xdf417a45998c4a 0x27041e78b731c96 0x1594362854d0f4a 0xd8430486470b32)))) (q (q (q (w 0x3a0c0ae86270042 0x125440283f50de6 0x158a17ac0410c4a 0x16e42c58aff0a0a) (w 0x1e9400489c1079e 0x20142b286c50a9a 0x23b42aa88e31162 0xfd43798e830c4a)) (q (w 0x128424b84950082 0x8417a85f90be6 0x2c9a2b1c6cf0c4e 0x288c3d28acf0b72) (w 0x2aac2938721011a 0x22c440285c50866 0x1894476855511c6 0xfd436786f31d06))) (q (q (w 0x128424b84950082 0x158c313802105ea 0x1d242b685dc85eb 0xfd42e2836111fa) (w 0xbd401d84a70c9a 0x2e52293c6270042 0x27040868e870296 0x378c24284d1175e)) (q (w 0x104402852708de 0xbd401d84a709fe 0x189424a88b111c6 0x3a1a293c6270042) (w 0x12145d789c1039a 0x22c431380211bc6 0x2eba2b1c62511c6 0x75c3f187a50912))))) (q (q (q (q (w 0x158c2a889c1039a 0xfd417a803b0a4e 0x125440288b111c6 0x189c01086250082) (w 0xbd652386408083 0x8c632082310c05 0x128430882f509a1 0x184411884d085eb)) (q (w 0x2bd432243f58942 0x12ac57c44898b2a 0x183c32384bd0bfe 0x4940bc81fc8a4f) (w 0x129c3b18a6f024e 0x149c71a45638c9a 0x316c09284d08a4f 0x352c0e14565894e))) (q (q (w 0x234a2c5c0a11c22 0x30343cd45958eda 0x2c8c4fa858b11be 0x222c1c288b7119a) (w 0x16662e485951196 0x2842eec43301c1 0x6bc62f881d010a 0x36746b98cca8c13)) (q (w 0x6bc07186090146 0x843b48bb11926 0x15942d385c90c4e 0x1856313802106c2) (w 0x35c12c85710549 0x2d7c309899f0906 0x172426884cd0462 0x8c60518df9158a)))) (q (q (q (w 0x2244241ce23133d 0x1c9419b86ef178e 0x125c2f884e90c82 0x141405184330462) (w 0x10430a88bf0e2e 0x15942e487691762 0x2b14313802106c2 0x6bc0718df9134a)) (q (w 0x156c6b987e48c2b 0x23d4462898712ce 0x1da45d880410c2a 0x841b085650516) (w 0x1be444746158c4e 0xa9c5e38d3d0542 0x16043998bfb0dde 0x190431e8d0f066e))) (q (q (w 0x1cdc05182310be2 0x185447488ef1d6a 0x1046498bb10ed2 0x841b085650b92) (w 0x38c6fc89a50c4e 0x6e43c34615835e 0x29742cc41b98f32 0x1045d880a30906)) (q (w 0xfd42028ac50aca 0x17245ba8df906c2 0x8424b86151926 0x120e0d780e30c4e) (w 0x120c2ccc6090e6d 0x324c5d887690b92 0x189c01083610aca 0x120c52e88cc8907)))))) (q (q (q (q (q (w 0xd841fa84050082 0x38c2e48b751bf2 0x189c0108c93035e 0x166438b44838c2a) (w 0x1da42e484830462 0x6bc0718c931762 0x841b085650082 0x199c26642318c4e)) (q (w 0x26942fc85ef0907 0x17be52386428b33 0x17243b685990461 0x189c01081af01c6) (w 0x1de04c80768463 0xfd62508be107e9 0x35b463d81f519ad 0x1d943458627049e))) (q (q (w 0x6020fac7590f06 0x129c3268c5b0ac6 0xeb41d880188b33 0x10143be84cc8c13) (w 0xefe51e83be8c2b 0x3292321c9a1192d 0xf7c5248b39048a 0x1542122c5c71ad2)) (q (w 0xf7a242c54d090a 0xc740d14667847e 0x1b3e3288f528d8b 0x2f2a379c1670cf5) (w 0x137470246f5869a 0x6740a146f789b2 0x10b427f8ac28df3 0x13d238ac4fd09f2)))) (q (q (q (w 0x242c21687291d12 0x1c540a281b31046 0x3dbc4c58ec88e7f 0x4c609885b08e93) (w 0xb23b4c5871ac9 0x234425402d811a 0x73c2c1477d8b06 0x1f9650281c08b07)) (q (w 0x38aa425ce150f09 0x169439285db0dde 0x1424573815309da 0x23f401d45db870a) (w 0x22547b98b6c912b 0x22562a584cd097e 0xec0108bbf1db1 0x152c44a840b1472))) (q (q (w 0x1ec244ac7b70f7a 0x2a4a452c0210c4e 0x225452b88a512c2 0x3cd444ac7b70f7a) (w 0x11fc24f8a7491c7 0x192428a854b1a2a 0x11fe44a87b70f7a 0x263c68a822b1db1)) (q (w 0x22543db87bd173e 0x11fe471847f0042 0x193c44ac6270041 0x23fe3d888e3934a) (w 0x5cc489cbb10f59 0x71400680a8925b 0x23fc63380af125a 0x23fc58f87ac91ff))))) (q (q (q (q (w 0x23fe633892d038a 0x23fc3c28b3319fd 0x845e4854c91ff 0x70403587b10c4e) (w 0x275a47fc8ff02ee 0xea496c4251682 0x544010465d8cba 0x5e44a3c6271273)) (q (w 0x22524abc7b10382 0xd6c3df4967946a 0x11e43d889670f72 0x19c3c287af145e) (w 0x21403580990146 0x1ed423f87c112ae 0x6fa3d7c8ff0f66 0x1eb247fc7af18ce))) (q (q (w 0x3dc48949579a72 0x23fc3d78c6709a2 0x23fe58f89568f5f 0x1ef417481d51095) (w 0x1ebc3d587b50f6e 0x109621287c69097 0x13fc7e6858d16ad 0x28d43dc4913870a)) (q (w 0x22b4016842d028a 0xf443c286e5072e 0x191430883371a1a 0x1eac3db87bd0c7a) (w 0x1f04452884b0f5e 0x1ed43d9838508fe 0xb043c2402d8a96 0x16041fa8ae91a1a)))) (q (q (q (w 0x244c2a5846f005a 0x1edc3de892d0f8e 0x229442587b30f6a 0xb6549847f0f82) (w 0xe5e1c28b45178d 0x1a9c3bc8a330f7d 0xd8c3df43f58362 0x1ee427f847f0f82)) (q (w 0x4341fa484b8f8e 0x28e4174840b09a6 0x1edc3de884b0a2e 0x1ebc3d5847f0f82) (w 0x1ec21fac7c709fe 0x3422000c7af0002 0x1ee42538763064a 0x1ebc3d587a9029a))) (q (q (w 0x145c01d402d805a 0xfd4000802d08ff 0xe4c23f87a88003 0x51c3e387b50002) (w 0x1f1c00083930f52 0x63da87b70f7a 0x14543de87b71771 0x428a803b0002)) (q (w 0x3f8c01d40018a9a 0x1edc3de854d005b 0x3ec403c849087eb 0xfd444a407988ae) (w 0x7e21fac5510f62 0x26a223fc16302c2 0x1eb23dec5010a06 0x212e7088b3319ba))))))) (q (q (q (q (q (q (w 0x1e8a148cba30521 0x1eec77a83c71096 0x146c7e543c799aa 0x3154010451b8a3e) (w 0x244e7888db88a3f 0xf1c3da86d91525 0x3c4477d83dc8db3 0x212c3d586d914aa)) (q (w 0x1b663dd83c70f6a 0xeb46dc8f111639 0x1ed43d886d90762 0x1ac4b346d9878e) (w 0x271c39881670f5a 0x1ec436c8b0b17d2 0x2ccc4e387ac8db3 0x1b6477e8f0718d2))) (q (q (w 0x2a0c21246d98f76 0x11b402087c108ea 0x1c844c189f30eee 0x229401d87bf1a3a) (w 0x1eec3dc85070f62 0x7040bb87b3028a 0x109659987ad0132 0x4940e188ff037d)) (q (w 0x1ea477e84250026 0x1b643dd83c70f6a 0x1b661fa87ba884b 0x1e923d4c08d0f1d) (w 0x2c0c41c48a5811a 0x21943c7885f10ba 0xf742588a5491ff 0x255e10983a107b6)))) (q (q (q (w 0x20143d281d711a1 0x259e3278020900b 0x13e24c0c11307e9 0x1a542ac499f8a2a) (w 0x824dcc587133a 0x1db401046058c0a 0x192c1d086e88edb 0x27b66f1802093d3)) (q (w 0x3b72502c9090041 0x70250ec6470c2e 0xd9a511c9370312 0x821c3c38705da) (w 0xec55c495b92b6 0xf741228924945f 0x206640c8020848b 0x33d22ffc5ff0041))) (q (q (w 0x1bfc0a849259ab2 0xa4a51ec02102a3 0x542139c2731946 0x60c3fe81519926) (w 0x2d442a647fd8a82 0x295e1e387b4948f 0x2eea3d6c1e90f59 0x10cc4744a65859e)) (q (w 0x15862b0886e94e7 0x22fc43388090fbd 0x202640088f50f82 0x1e163c481d10f09) (w 0x1e140f381d50f55 0x29ee3d48dd48f0b 0x2a1e0ae838506cd 0x287a549c09b1535))))) (q (q (q (q (w 0xb5478a4a9b839a 0xcbc1b54ab59df2 0x1b34345828f1587 0x261c0a287710ea2) (w 0x337460581c11ae6 0x1e423a8c24f010a 0xecc64b808f05b6 0x1c6c52a4acf8742)) (q (w 0x3b2a569cacf010a 0x2b3c04787911bfa 0x12c45698c7c95bf 0xf6c11e8a031dde) (w 0x1d4a258cacf15be 0x53c0b981771816 0x35ea3a9c895010a 0x37f43b786e90c9e))) (q (q (w 0x1d4e492828b0ea6 0x11bc23a854f1191 0x13b439089f3146e 0x59475785390a12) (w 0x100c2008215028a 0x37ec0e0843311ce 0x173c0478ab51e0a 0x1d4c10a88a111ae)) (q (w 0xd8a10ac085054e 0xe7c75785091056 0x37ec042821506fa 0x2ad416a88371b76) (w 0x1d44757421585b6 0x10cc10a8c9715ce 0x169c49282a7156a 0xb6c41b8dfb1b76)))) (q (q (q (w 0x119451b421585aa 0xe3436d8a2513e6 0x5140bd8c9713ee 0x8543988eaf0382) (w 0x2141538dbb0b4e 0xb5416d88371bf6 0x25c7828cad042b 0x10061b084b1011e)) (q (w 0x7d4366821d051d 0x237a0fac24f0eca 0x1e1a147c46f0aa2 0x193c55a8bdb004e) (w 0x28dc0fa879118ee 0x1e5c3cf87a7051e 0x189c0108909011e 0x83404282a706ba))) (q (q (w 0x249413e827504ca 0xb5c5048c7d0426 0x31c442a402785aa 0xc246168e850f9e) (w 0x51450e883b1dee 0x1e3c0e082e11666 0x21471180e31356 0x3a0a0fac097011e)) (q (w 0x31a474286df0a12 0x20ec77b87cf10aa 0x3854616880f143a 0x1e3c0a2812705c2) (w 0x70449b81c310b6 0x85c4e080e31356 0x2140fa8e23042f 0x3c120fac097011e)))))) (q (q (q (q (q (w 0x38c04780271b56 0x9d60fa8925012e 0x159401d85270429 0xb6c6c78401195a) (w 0x7d449280e304ea 0x1902013c027012e 0x7d61a683db0646 0x846e78627124a)) (q (w 0x324c47c4027804e 0x129c01042158a62 0xa3e326802084eb 0x8216bc2f90041) (w 0x185c01042f98c26 0x10062fe802086bb 0x82201c6010041 0x251401044a78c06))) (q (q (w 0x14c62f085588963 0x8229cc5f90041 0x178417f454f8be6 0x12be2f084ae85ff) (w 0x822acc6470041 0x128401045cf8c1e 0x129625280208943 0x82256c4ad0041)) (q (w 0x17dc01044ab8956 0x17c62f880208be7 0x822fbc5e10ca5 0x28d401045f98c22) (w 0x18062f08a588bfb 0x82301ca8d0041 0x2a44010460f9572 0x184e4a680208c23)))) (q (q (q (w 0x2db230bc9270041 0x258401046478bc2 0x193e5b180208c9b 0x82329c7e90041) (w 0x17845cf46db9222 0x1d4e47e80208ea3 0x2e721fec5e107f9 0x2d1c01047878bc2)) (q (w 0x20ae62d80208fd3 0x82056c0ad0041 0x2fb40104895987a 0x23262f089989143) (w 0x82279c5e109e5 0x270c01048d7986a 0x23f66ca802091cf 0x8205ec0bd0041))) (q (q (w 0x27c4010490999de 0x24966da80209223 0x82210c4210041 0x38d401047638ec6) (w 0x24de4bc8020924f 0x373a224c4490041 0xec01049458bc2 0x25364ca80208077)) (q (w 0x824b0cb110041 0x3f2c01049799946 0xfb61f68020932b 0x21ea4ccc9ad0041) (w 0x17845eb487b8bc2 0x12f625e8020935b 0x821f7c3ef0041 0x388c01049c393ae))))) (q (q (q (q (w 0x187e2f0861e93af 0x8234ac6950041 0x283401049019202 0x240e481802093e3) (w 0x2e4a4fbcee30041 0x17842604a038bc2 0x1d9e3b380208983 0x82504cacb0041)) (q (w 0x2f24010421b8436 0x27ee4fd8020941b 0x8251acabd0041 0xbec010414f829e) (w 0x149e293802085f7 0x822ccc5990041 0x15940104a5997c6 0x2a365c280208acb))) (q (q (w 0x822cac5950041 0x17bc01046158c2a 0xbd617a80208bdf 0x1a72548cc950041) (w 0x16c010469d8bc2 0x158e2b1802080b7 0x51a55acbdf0041 0x197401041478bc2)) (q (w 0x2ae67f180208cbb 0x82496c92d0041 0x178403c402d805a 0x146e28d802080f3) (w 0x822f0ca1d0041 0x9cc0104a1d945e 0x1ff63fe802084e7 0x82517cea50041)))) (q (q (q (w 0x85c010415182a2 0x311c1c28ba88043 0x302a10bc8cd11a6 0x49c1df4abd814a) (w 0x9121dfc5c9014a 0x9166c585c705a2 0x259c46b819906f1 0x2b2e4b389a491af)) (q (w 0x2b3e63288e3101d 0x238e1df88e31859 0x1342569c275198d 0xefc5674adf8956) (w 0xefc4718922877f 0x14241c68746877f 0xb1400a474782a6 0x20fc3b042cb8596))) (q (q (w 0x1e8e3d787a28ec3 0x32c178802d0a99 0x289c1538053140e 0x1b41438d03028a) (w 0x2846348e0b00c2 0x1f6c39387d50fb2 0x7747e2833d03d6 0x4941df8cb30f46)) (q (w 0x162a029c1270242 0x319c0f3801d1926 0x49409380531aea 0x17d417340538b92) (w 0x8241038b311042 0x337423f8cb50e72 0x28605280a30142 0x134407b8fab19bd)))))))) (q (q (q (q (q (q (q (w 0x70c05180a50142 0x172402989bb037e 0x28608181aa80a7 0x19c445d82970ed1) (w 0x29624b8aaa8147 0x40e2e984190ba1 0x192442e86270ab1 0xa1e0f583c683cf)) (q (w 0x2a5a173cb331ead 0x189c42a42f188ea 0x21947c18866878f 0x1f740e687fe8833) (w 0x77c31387ce88ff 0x14f42ac8f07084a 0x19c69c81888b17 0x192c38d8121037e))) (q (q (w 0x7343f6858b0c92 0x2ccc407458b8f9e 0x1e3c39cccdd1c22 0x1da60e981e90fda) (w 0xed42ac8be71289 0x1c1a2c5c58b0ed2 0x1c1e7088c830236 0x79422f878f0f9e)) (q (w 0x162c42b81ed050e 0x391c622458b8a7a 0x24c0db47a3876a 0x1f6e27984d08f5f) (w 0x20fe1c9850f154d 0x238e64e8c69101d 0x215a491c44b0f1d 0x74c0ec87b11782)))) (q (q (q (w 0x9d42278a74940f 0x4d44a7444f92c2 0xf5c22c87a3080a 0x27ec3278d590cda) (w 0xed442d88630ab2 0x1e3c1da8a07128a 0x75c42b87cf0f62 0x217c22f81cd03a6)) (q (w 0x2d82327c7ed0a9a 0x1f3c290852d1736 0x218c42d885f039a 0x1d44016452d8fda) (w 0x216c2968515131e 0xc438d452d90c6 0x131c753813f0486 0x14b40908a6b080a))) (q (q (w 0x14b622b886310b6 0x263c3e781df10bd 0x253e42d886316c2 0x1fb43c787390f9d) (w 0x27ee0e981e903be 0x1f3c0ed868d0f1d 0x253c4fd885f0a56 0xebc6ac494f8f62)) (q (w 0x3c2c62283df07b6 0x784491885e93f7 0x248e42d886303ca 0x14b40f1855110bd) (w 0x248c42b89fb0f1e 0x2e441844a07929e 0x75c3f6867b0242 0x1f3c295885f129e))))) (q (q (q (q (w 0x10344074a27940e 0x13c0908afd0376 0x32c03a811a94d7 0x29ac5b04a97837a) (w 0x342535c86310b6 0x31146ac807d0a5a 0x215c1da83db0696 0x1e3c0278a6b08be)) (q (w 0x1f3c5b0852b144e 0x216c431894f140e 0x1f432780d08a57 0x1e8c6228d590272) (w 0x215c1da83db0696 0x218c225852b08be 0x320c184452d90b6 0x14b6383852c8c9f))) (q (q (w 0x1f3c49189fb10ad 0x112c42f452d8a5a 0x216c43187cf03be 0x1702383c52d0f62) (w 0xc7433781ad08c2 0xf745b98d59063e 0xc761da8f0b1542 0x7ac2e0c6bd10bd)) (q (w 0x1ec4295831d10ae 0x217a18ec7070a5a 0x1fb40eb852d8a9a 0x31142c589908cdf) (w 0x153442f81e90f62 0xc743c7852b1542 0x215c0f685c08b17 0x162e18e878f0b16)))) (q (q (q (w 0x14b22e0c35b10c9 0x162c3e7870783c6 0xc76295831d0f1e 0x1fb40ef8b5f0f61) (w 0x6fc07b87cf039a 0x1ec4641811b101e 0x1fb40f1878f03be 0x14ae3e7885f039a)) (q (w 0x1fb429580990e35 0x1ec40f1878f039a 0x3682295c85f03be 0xf6c620885502a6) (w 0xb6c1678c451072 0x1f3c18e82e105aa 0x162e64188e310ba 0x52433d80990311))) (q (q (w 0xf744a28c410e36 0x143c2c58bbb185e 0x1534641885f11c6 0x162e3e7831d10da) (w 0x162c3d881df0a59 0x1c1c3c7458b8f9e 0x14b22c5c7cf0b16 0x1f3c2c587ed039a)) (q (w 0x14ae29587ce8b17 0xb540638c450285 0x1a342a484048e0f 0x162c52e886310b6) (w 0x494144468d8a56 0x1dc511809d101e 0x121c6208b7d1472 0x216c43185511a0a)))))) (q (q (q (q (q (w 0x2924346852b0b16 0x188c016428987ba 0x162c42d88630aa2 0xa26144886b0a56) (w 0x154405f89450041 0x2bc29581af0a7a 0xa2416788391ab2 0x14ac1448d59042a)) (q (w 0x76c38d87b08043 0x8563e780210f1e 0x19ea144c5510a55 0x277c1a581210506) (w 0x8541448dad0062 0x843c781db0f62 0x8629587cf0b16 0x1c1c1ef83550421))) (q (q (w 0x28f42a88d0d098e 0x1e3c2c5885b10c6 0x14ac0e387b10392 0x8601087ed0f9e) (w 0x1bfc2a6854919d5 0x1fb40ee87b110b6 0x7843c7831d0396 0x8442b81e510be)) (q (w 0x154a010c8630f9e 0x117c42b40318df2 0x4140c98d59152e 0x32c06780310286) (w 0x47c22f40318042 0x4041eb880f10ae 0x8403a819b0326 0x3432062c0c50286)))) (q (q (q (w 0x216c43180c51d5a 0x193c5bb40c58042 0x4146ac885708be 0x3140648e150286) (w 0x8442d88630062 0x26404e880e8063 0x117c1ef8856813b 0xc405f8101013a)) (q (w 0x218c42d80211c2a 0x3bc01b880e817f 0x2fc0a140c580ce 0x33e70a845e817f) (w 0x1d40688d5910ae 0x216c4318037101e 0x40404e8105017e 0x50401880210286))) (q (q (w 0x64c08f880e8063 0x1d408d813d0202 0x67471940bf8042 0x474407411f820e) (w 0x47c09e80750246 0x117c431885b0042 0x1f46228857017e 0x385205fc0310042)) (q (w 0x47e010885b10c6 0x46a0c9c27d0779 0x8408f845f1c22 0x32406281a283c3) (w 0xd2c1a88d59186e 0x215a062c1350042 0x2fc01880c503c2 0x34340e1845e818b))))) (q (q (q (q (w 0x2fc42d88630196 0x84062813d020e 0x78404e80ce83c3 0x4f4080885b10c6) (w 0x322067c021018a 0x33c42b8d59163e 0x78606280bf170e 0x1a4033808304f1)) (q (w 0x34406481e1101e 0xd446228d59186e 0x41c08080cf10ae 0x2fc062813d170e) (w 0x8442d88630062 0x40401d81a48063 0x117c090809d0ec6 0x8461b862310ae))) (q (q (w 0x203c0348082817f 0x68c0838101080a 0x2fc010885b10c6 0x2fc0d1408390d6) (w 0x840418b7d020a 0x3bc69c408390d6 0x20c033880f017f 0x2ec0268047009e)) (q (w 0x26ba041c031016e 0x215c22f809d0612 0x11c01080831776 0x218c70a80310176) (w 0x2dda041c02110b6 0x30dc42b845f0612 0xc402680470042 0x46a05bc11f0106)))) (q (q (q (w 0xc240de81331c0e 0x20c01880470042 0x4dc1ed4083816e 0x47c041845f10ae) (w 0x1f6c05dc031016e 0xec05b80210346 0x13c4318021175e 0x4fa062c85b0062)) (q (w 0x84062807d188a 0x47c041845f10ae 0x35641eb40bb8176 0x31601081050272) (w 0x1f40608c4507ad 0x215c06280bb035a 0x47c05b808308be 0x4ea018c0210062))) (q (q (w 0x30bc575823f0236 0x841ed8c370cde 0xf7203ec0310f1e 0x31141d881ad04fe) (w 0x14b203ec02100fa 0x1e3c03e885703da 0x109c4b6407d8062 0x7b442f8c1b0aa2)) (q (w 0x216c43188570852 0x1f4018878f0042 0xad438488648107 0x268441c808f016f) (w 0x109c42e8143188a 0x219c24984910a2e 0x20c010831d10da 0x115c23780310f1e))))))) (q (q (q (q (q (q (w 0x277462240bb80fa 0x17d424784270286 0x20c01880210176 0x1f422b886310b6) (w 0x2ee0b1867a8107 0x154442f81d70fda 0xc43c780210106 0x27643ed803a8183)) (q (w 0x1fb4060811b037e 0x20c2a8885f03ae 0xc43c7802100fa 0x4045c8880e80fb) (w 0x2ec010811b00fa 0x2dc41c40838042 0xf6c42e8c451342 0x21b42a6819f0a2e))) (q (q (w 0x11e421487a9063a 0x75c42f85f510ce 0x218c42d80830fda 0x8403e80310f1e) (w 0x15441fe8fda8063 0x20e28b803a80fb 0x218c42d807d0a9a 0xea03ec31d0042)) (q (w 0x153443585170c46 0x217a03ec02100fa 0x1ec4010807d0ed2 0x1e1c01d40218062) (w 0x216c2a68c1b0a2e 0x1df2018c55110c6 0x1bc203ec90b1392 0x153205bc5810b0e)))) (q (q (q (w 0x30642d8863028e 0x31637387790cb1 0x3ba2067c39f029d 0x7743db411b8082) (w 0x371208fc8870faa 0x4e610680b5058e 0x227a0a3c9eb116d 0x53e00880171f2e)) (q (w 0x7861a583510029 0x79641081d70039 0x8ea106c6270639 0x846005801718da) (w 0x205a10ac34d1b7d 0x9e666e8e111666 0x302c0e186dd1041 0xa260928a208507))) (q (q (w 0x26ca18ec6270041 0x35bc44543bd83d6 0x1fe21deca57077a 0x271c39344279dfa) (w 0xf7a214cc691666 0x208222fc0c90486 0x121e5998c69138e 0x78e78281e31d5d)) (q (w 0x2222247c3af1b7d 0x189c55a888f0bba 0x205c04c8857035e 0x243a248c085163e) (w 0x3c43b1452b933e 0x1526415852d8a3e 0x9d41478a6f1329 0x23f4450455390c6))))) (q (q (q (q (w 0x17762a4858b82fe 0x177414786530aa5 0x154c2c584f88aa7 0x154e13a828f0a92) (w 0x154c3a985730575 0x16043e68e508aa7 0x5ac0b7880e8b17 0x193e7d488168bbb)) (q (w 0x7441081ed102d 0x126024813a83db 0x286455b831f0525 0x2342163c2cd058e) (w 0x28ec44b42cd9c96 0x145c691431f93c2 0x1a3627f8d0e8cdf 0x1be628285a71cd9))) (q (q (w 0x61e0c385171335 0x2aa2383cf971041 0x6923b4c91502ba 0x21ba037c06500de) (w 0x151218fc31f13c2 0x1b8a3d1c79b1ce6 0x189c43647db83ca 0x23143b488849057)) (q (w 0x1be03785408ed3 0x20e60d1813507b5 0x22444378a1f112d 0x218e3e9888b111e) (w 0x3832443caf710d5 0x1cbe23e8a370e5e 0x34f406482391bb5 0x9640f08063059e)))) (q (q (q (w 0x8a420140638cbe 0x131c09981050c42 0x21b2114c1a90346 0x217c42e88551c5a) (w 0x50a11cc7ed0042 0x4dc33344c78cce 0x2dfa44fc00b0252 0x12bc01d48a18cbe)) (q (w 0x238e45083da895f 0x2c0948137113e 0x50c52881e0826f 0x197c0058129026e) (w 0x197c2988210826f 0x1945e182288287 0x17f4492863b1f2a 0x20e2108c28f04ea))) (q (q (w 0x19c40a1406580ca 0x50e03d819d09f6 0x50c0cec25f00e5 0x84417f86cf00ca) (w 0x541648241020e 0x197c09a83d7020a 0x50e5e1894480cb 0x124c202840b0855)) (q (w 0xec0d4854d00f6 0xb2405580650286 0x298400a89350482 0x4cc09a801707ae) (w 0x4a409b8107020a 0x1642032c65f0016 0x153424988a10816 0x50e21c819c80f7)))))) (q (q (q (q (q (w 0x3a0c3d28e4b0799 0x26ac312883b1382 0x50c46f82391b56 0x2ac2a6807b080a) (w 0xec41da8017021a 0xc1432f839f1142 0x2c09481070266 0x1940cd819f1142)) (q (w 0x1944508a9f026e 0x2c0948137026a 0x6540f084c680cb 0x1ee32f83b11142) (w 0x612055c65f1c29 0x5bc09a835516f2 0x4a4032807b02da 0x19403d83db0016))) (q (q (w 0x25da032c00b0252 0x27740f0407b86a2 0x4a4032807b11c6 0x822032c65f0016) (w 0x101209ac1231926 0x197c4c741378cbe 0x66e32f875e8287 0x5200cc65f0031)) (q (w 0x197c00740158cbe 0x67632f896a801f 0x2d820cfc65f175d 0x197c3b742118cbe) (w 0x97e32f8d0c8453 0x36f2182c65f1949 0x197c4ca43cd8cbe 0x10ae32f8a38880b)))) (q (q (q (w 0x16e21abc65f06ad 0x197c2be44938cbe 0x112e32f844a898f 0x3b1a2bec65f0be9) (w 0x197c6c845918cbe 0x17d632f89be8b73 0x28d210dc65f0435 0x197c495463b8cbe)) (q (w 0x185632f86148d9f 0x1822149c65f0525 0x197c24246098cbe 0x1d7e32f892c890b) (w 0x197237fc65f0dfd 0x197c51e465d8cbe 0x146e32f851a8edf 0xb20a8c65f02a1))) (q (q (w 0x197c55c402d8cbe 0x9ce32f82729073 0x33a165c65f0595 0x197c0f040cf8cbe) (w 0xb1e32f82c683c3 0x197e43b804110bd 0x29241ef82370609 0x20846ba87d8913f)) (q (w 0x22dc2ca814915ce 0x172431382bb157a 0x10cc42f83bf10ee 0x1db445b8495188e) (w 0x270431385c90576 0x123a24ac85f1196 0x34ec1ef83db0592 0xf6c1648f62891f))))) (q (q (q (q (w 0x8522cac9a107be 0x1f644d08595046e 0x22dc4b388770e8e 0x189c2e482bb0ce6) (w 0x1d6c34589830ef2 0x217c46587650eb2 0xaec45b421591a6 0x27443bc85c90e8e)) (q (w 0x20f46f386a71312 0xf743ec839d10ee 0x1eec6df82c31342 0x217c1a6835506a6) (w 0x160431386948b2b 0xb2416185d11b7e 0x8542ca83df054e 0x1fe442f88d3188e))) (q (q (w 0x85646588cd092a 0x268c1a683531b7d 0x8564e08215091e 0x8dc5e880b51381) (w 0xb441ee83df048a 0x1db210ac2150b8e 0x23456a42378c4e 0xe3c1e842458f36)) (q (w 0x1b941e486fd0587 0x1c0a164c2ad0eee 0xf264ce80b51372 0x21c2247c9a1113d) (w 0x189c30144958082 0x1d8a24ac5c5092a 0x202c44e4595821a 0xf842e3c90508ce)))) (q (q (q (w 0x147420245d187c6 0x16943088a1d0db6 0x1744385874b0b3a 0x16761f383e30b9e) (w 0x29f43a7870f0b8d 0x22bc451859d1166 0xf8c1f086270c4a 0xf8624a88a707ce)) (q (w 0x6721f1c5591349 0x13fc7d743e78a32 0x14661c18f6c892b 0x4da1f0c3e110b1) (w 0x14ec53a459d8816 0x2440ad81b28b8f 0xf840878d9682b7 0x174612f854a821f))) (q (q (w 0x26f2308c03b0da9 0x17470746db943a 0x2a2406c802b082a 0x25c4e589210532) (w 0x6ca015c3e108ea 0x24346f7405d922e 0x4da0e8c1d105c6 0x4944c34299893e)) (q (w 0x317c4e64703824e 0x6c23a3c0850dc6 0x73c3f845778aee 0x1d3e3c287b50f26) (w 0x1e163fa8b1b0f6d 0x1e9a0a7c01b029d 0x74c0e788d30156 0x1ede45a88071ebe))))))))) (q (q (q (q (q (q (q (q (w 0x202e27f86d51d69 0xeac4488e7b0af5 0x3bda41ec37d0742 0x1f04433883d124e) (w 0xec09388010246 0x23340e98346907b 0x22a42e480ab0012 0x1f7c30188010f82)) (q (w 0x219c2c189530f42 0x17ea1a3c8010f82 0x2cc28286b117fa 0x1024466870103a6) (w 0x336c23784110a96 0x26940048af11126 0x242c4e8870d0e52 0x23d41a386a70d56))) (q (q (w 0x200401d8433107a 0x43409181270f82 0x7c4b388bf11b2 0xd1e5c883e111d2) (w 0x24cc6308a5b0f41 0x3f645ed89991e2e 0x10cc00489671152 0x4fa208c8bf11d2)) (q (w 0x160e0808afd0486 0x5f60be817f0e2d 0x72446686ff0f41 0x7263ef8801039a) (w 0xa3c2568cc50bf9 0x2fc00988670c4e 0x1f7c0e4882c817f 0x19bc46644ad9002)))) (q (q (q (w 0x72640081c903b2 0x1462416c11d09a1 0x219a41ecee51316 0x25cc5e3485984a6) (w 0x189c43348718a0a 0x1544016854c913b 0x229e08e8ade9147 0x219c313801b1145)) (q (w 0x6c40ad810e915f 0x238e2ac895a9167 0xf944e8844309d9 0x6c45928b950d4e) (w 0x74c26c84dd0a0a 0x47447187c111ea 0x34c268810d01e2 0x216440088bf11b2))) (q (q (w 0x2fc25588af119a 0x15ec44844439dee 0x23d4493837d076a 0x1ca42a185fb09fe) (w 0x6c42c9890b0fbe 0x1f02276c1d30226 0x3bdc22184ed105a 0x2fc45f88670956)) (q (w 0x22bc46688591002 0x13b625580fa8887 0x1a022c9c3e1141d 0xf84341468187c2) (w 0x1bee1f086fa8d07 0x1bf2471c3e11351 0xf8435846fd87c2 0x19d61f086748d63))))) (q (q (q (q (w 0xc3a33cc3e10cf1 0xf84382430f87c2 0x24361f08c188e0b 0x380a487c3e11821) (w 0xf840ac491787c2 0x24861f08a4e82b3 0x16ca0aac3e102a9 0xf8402b45b387c2)) (q (w 0xa61f0802880af 0x13822d8c3e10b61 0xf8413644e187c2 0x248e1f08b4e84db) (w 0x1ef2495c3e117d5 0xf8409847bd87c2 0xb261f082c88263 0xf862e78a670ea9))) (q (q (w 0xf8449384e30075 0x153c26643e191ea 0x19cc2b9856b0c7a 0x33c448475592ce) (w 0x1ad41ca838f0fbe 0xf342ab82270e7a 0x2364124825b0b46 0x259c47483791052)) (q (w 0x2a540a28a730f06 0x10043038e2706fa 0x1c5c5398c2b092e 0x1d5444a82fb068e) (w 0x260c28284e312ce 0x17ec39587790e52 0x1e341ed40cf87c2 0x89e1aa8dab1776)))) (q (q (q (w 0x4a457883f111e9 0x23a42198411124e 0xd1c004803b05f6 0xd5433985c90eaa) (w 0x138c4b3839d108a 0xe566d58eb285f7 0x1dca17dc9d705f6 0x125c40443e1868e)) (q (w 0x2ec47ec43f19a12 0xde407a83e107e2 0x3acc2c8839d12ae 0x275c4b38dab044e) (w 0x27f207ac4e305f6 0x23d430385051422 0x1dac19e895b0806 0x3bc4448896710ce))) (q (q (w 0xfc3b987c101ea 0x9a41648254844f 0x2a145b383d519b2 0x260c2ab86ef0e1a) (w 0x1b0c39d87250e42 0x10cc2d886fb09d2 0x102c09b88e90882 0x20a446c84d3080e)) (q (w 0xcf426e84d91152 0x384474742558a0a 0x318439287a10dde 0x24474843309d2) (w 0x15412a8129077e 0x128425584970e2e 0x23d42828867067a 0x1f04271803b0daa)))))) (q (q (q (q (q (w 0xd8407a88911de2 0x133212ac4e3068e 0x1914320856f0be6 0x259c4548ae484d3) (w 0x2b3473d42c99fb2 0x12c407780bf0886 0xbee4b388a90e2e 0xd546d582690f85)) (q (w 0x259c77b867313ae 0x200417d80130252 0xb241ce839484d3 0x259c7ec8a591dee) (w 0x3d477b426984d2 0x1d8c45f88a3119a 0xd1c07ac8a904d2 0x48c0938d0884d3))) (q (q (w 0x3413482750ec6 0x48c58a40f581ea 0x13f403581c084d3 0x2fc38b896704ea) (w 0x1122164c8fd02fa 0x2461082cb0b92 0x1e842668407119e 0xb2440081c9158e)) (q (w 0x434492842d09fe 0x1d8c38b84fd09f2 0x22a446688fd02fa 0x9d407a889112ce) (w 0xfcc46b41c9817e 0x2494035800913c6 0x23f42038717119e 0x13f44cf842d099a)))) (q (q (q (w 0x72c05f89671152 0x9d40e4866f0fbe 0x5f20e5c0f51122 0x5f608681cb11fa) (w 0x3f644a58a6f0cb9 0x259c0be8801024e 0x5f63b181c904ea 0x22a42058a5d026d)) (q (w 0x72626884a109a6 0x3bc40ec8bd31001 0x72e46688910796 0x196c3ef837d1299) (w 0x2bc425c80090e26 0x3364239871b09c2 0x260c042870d0eee 0x14142748b2b0e42))) (q (q (w 0x1b5412a88f50256 0x224446c862b019e 0x101c07a81cb119a 0x22a409b84410076) (w 0x125c25088e90866 0x22fc0e484d309a2 0x134c2058ef702fa 0x13a20e4c17d068e)) (q (w 0x11cc27084b314e6 0x274439480b30a8a 0x200472d86a71216 0x43446c812b0242) (w 0x39ec22142c98a0a 0x9544008129044e 0xec36a88f50592 0x23340e580cf0c56))))) (q (q (q (q (w 0x2477b83471272 0x22fc07a81c91596 0x2cc1f2422782fa 0x1a844b784e901fa) (w 0x1b9437386ed1306 0x38443ef8e8f1cf2 0x23a42198c610f42 0x137411388590e2e)) (q (w 0xb243e0833d09b2 0x23340e58505019e 0x1b5447a83471272 0x2b2c0048ef70c56) (w 0x3d444888d910ce 0x5f401d81c9117e 0x3d60d78a7e819f 0x296207ec1af1559))) (q (q (w 0x4c032417d92ce 0x3d607a842680cb 0x3e620e4c53d050d 0x192429542279d8a) (w 0x3860d780e084ab 0x1e3a143c0130fc9 0x215c42a886d181a 0x217a164c86710ca)) (q (w 0x21543e7886d1536 0x123c1e142fb90ca 0xd1e1678d211492 0xe56147827509f1) (w 0xb5441b85f51d35 0x11c03f80c905b6 0x75c0ec87a7112e 0x297440388d31ac6)))) (q (q (q (w 0x22d44c3840d026e 0x2b7c3db87c71522 0x2b7c58f8986808f 0x32ea023c82b008e) (w 0x2c5c88037007a 0x75e37d8744807b 0x225c43680530461 0x275a029c177110a)) (q (w 0x14c3568e850c4e 0x2cc2029c86d0516 0x1b400988b50b92 0x1eb400e405380a6) (w 0x21bc0ec87ee80db 0x201c0ec88968787 0xf8664981f88797 0x39ba1f2c4750e7d))) (q (q (w 0x189c40743f18b4e 0x14144be893c87e7 0x61e0c38a2c8803 0x100e4cd85210a69) (w 0x3584183841b0465 0x1b9439483d307aa 0x10464b28656881b 0x4c437082010731)) (q (w 0x44428285030b62 0x10bc35b88e28403 0x272423584690812 0xae410085450e52) (w 0x44409683d507a2 0x24bc0ad893d036a 0x29b426e84d90dde 0x16cc54c420188ea))))))) (q (q (q (q (q (q (w 0x109e15e82b90b0a 0x17542e982710819 0x14372842707a6 0x1d040d984091216) (w 0x1ac428284e70d6e 0x336c059854511c6 0x1ccc3b2846b08d2 0x137426c82010e22)) (q (w 0x16cc2e9400588ea 0x2ce388876519b2 0xd0c09689150731 0x1bbc49783d307aa) (w 0x1a940d840b38166 0x1a0c2c281570baa 0x2cc0ff8203021e 0x1adc37087410812))) (q (q (w 0x140c3de85b10d62 0x137426c85050a0e 0x14049809108ea 0x15144c284348167) (w 0x3fc07286a8825b 0x1694282841081cb 0x16405a846f10da 0x35c303823d0912)) (q (w 0x219c7288ab71432 0x1fcc412846a81ff 0x22240ae886e83ff 0x46633c81188403) (w 0x56c49e89150126 0x261c282881c8407 0x33747398e111666 0x152403581fc84e3)))) (q (q (q (w 0x1cc45f48bdb09fa 0x271c13a828f02ce 0x840e980e28733 0x2c2c5768d488823) (w 0x10be7888d80884f 0x109e5858efd084e 0x1f44777818d1e11 0x5942eb418d9e22)) (q (w 0x337457683cd192e 0x3c440ef818d1732 0x2e478e418d8822 0x27fc3b840b987ba) (w 0x10475987371466 0x189c1cc881d04e2 0x2e41be83b5130e 0x8640e08e0b0012))) (q (q (w 0x38445cc8f1115da 0x2eca10ccb3319ba 0x1cdc23a8d1d1306 0x86c759898704e2) (w 0x20745cc86270082 0x5140b3843599ba 0x845768e110432 0x6347888b3303d2)) (q (w 0x9c1ad44438822 0x3d0415382cf0012 0x1c9c04c81c100c2 0x1f7c3ee84750292) (w 0x10a43eb86270082 0x2ccc788818d0886 0x63620881df0042 0x77e0e18d730db9))))) (q (q (q (q (w 0x16c4ee82dd0525 0x1e7c21980e10f42 0x1e5c31383990f32 0x3c1c0ef80851732) (w 0x10440f48021031a 0x2bb46a4842e81c3 0x10440708426831b 0x3bf2070c53d03a6)) (q (w 0x38458589131732 0x14f45858aed0a7a 0x3840108b1d1dfa 0x14f42128f0683a7) (w 0xec4033828683d3 0x36ac58f8db900da 0x2e6442581df19ba 0x1b607081d303d2))) (q (q (w 0x2a842ac8447172d 0x6bc03680e281c3 0xb9a036c02103a6 0x1b1414341d399ba) (w 0x6fc0e0828900be 0x23320efc3b51542 0x21dc465865f1f76 0x208458f828283d3)) (q (w 0x1b40e98cdd02c6 0x74c0f4879a8507 0x35d400481df11a6 0x1b414181bf0512) (w 0xe7c18b8ca683bf 0xa24034805f03be 0x337414181bf0382 0x296c410405f80da)))) (q (q (q (w 0x2ccc1b08c65199a 0x142436f88ca83bf 0x21dc0a388b70fb2 0x15641ae8c6e828f) (w 0x51c469820d126e 0x76c3cd8b73119a 0x2403686d90fb2 0x83c7a082cf1416)) (q (w 0x1b643ec81db0f36 0x37a41ed420f80da 0x51c4698f0b07ba 0x2ccc5b988cd041e) (w 0x18400981df090e 0x85400480990382 0x17c3ec81db0f36 0x234a107c06d0db2))) (q (q (w 0x23346df8147075e 0x51e17082db05aa 0x83c0a3845f1e81 0x70403082150012) (w 0x77c2438b330132 0x17c3ec81db0f36 0x20820a3c06d0db2 0x2ccc0a382891e8a)) (q (w 0x17c3ec81db0f36 0x152202fc06d0db2 0x28b458641478c4e 0xa0e313803a841f) (w 0xa2628b878713b5 0x76e3f181db0f49 0xa262a882890105 0xb20edc62303b5)))))) (q (q (q (q (q (w 0x15342a88c93063a 0x1e5a02fc05f05bb 0x375a0e7c7f5039e 0x2702173c06d15da) (w 0xb9c03683df06a6 0xc5e64980aa85cf 0x3edc05542e785ce 0x36fc5cc89c086a7)) (q (w 0xb9c16d82d506a6 0xb216dc05f00da 0x1f542a685510c4e 0x3d452381c70042) (w 0x17c03686d905b6 0x1b640e78288805b 0xb4585826b00da 0xb4585854d00be))) (q (q (w 0x1e1c041402d80be 0xa242a6405f93b6 0xc74451406d9926 0x542036c06d1456) (w 0x1b6010806d0c4e 0x20e0918065040d 0x20da07acc310059 0x36ea0a8c3ad0762)) (q (w 0x17fc3388347067e 0x1ddc5148e270c0e 0x1c8c39289830d16 0x325c0ae8d8f139e) (w 0xf741d88b16838f 0x51c01041cf805a 0x3b541ed41479b1e 0x9ae0e782d5005a)))) (q (q (q (w 0x181c6dd824f15a1 0xc740e38497094e 0x51c77c815d0a0a 0x54464b8d8f1b7e) (w 0xeb46a0860915f2 0x9ac1be839f076a 0x73c16782d50012 0x3d6036802101ea)) (q (w 0x3abc65681cd1b7d 0x42c26184d0828f 0x4740cd81808217 0x9d43a987630816) (w 0x24d46fe814682a3 0x60607a806d005a 0xb4010835501c5 0x32b20e7c8f1038f))) (q (q (w 0x71e0e381cf153e 0x27020e7c47f1195 0xb403682d51776 0xa26618814684d7) (w 0x3d4036802d04d6 0x27d4216896084d7 0x311c36f8a2509fe 0x358c46687d9039e)) (q (w 0x196433b8a9885b7 0x19045e186070b02 0x73c2d38e8706aa 0x1b401683b31ac6) (w 0xa240e687df06fa 0x1b407a802d04d6 0x51a0c0c1c70302 0x46a03dcb3900f6))))) (q (q (q (q (w 0x1ec17080211776 0x3d4036802d0302 0x1ec1a58b8080f7 0x292403d4147805a) (w 0xc8c3208e868303 0x734016807b0696 0x1ec1a583db01ea 0x19044e041c7805a)) (q (w 0xb41a5820d06ba 0xe3431382da839b 0x21dc0a581cd1ac6 0x1ec01081c70fb2) (w 0x2403680f5028e 0x28ba07ac181059e 0xb401080e30c4e 0xd2c67b807b01ea))) (q (q (w 0x2cd403dc02d00f6 0x1fd207ac02d00da 0x4400b801b03ca 0x17d4024800e828f) (w 0x1943ed40498246 0x1ec624802d023a 0x1e746a0418180da 0x71e62483b106a2)) (q (w 0x73609188810279 0xd4409d823f07ad 0x2bf46a989a6839f 0x6043ed80f7039e) (w 0x69c0d68061039a 0x1b403d8c49005a 0x6b61a8866680c3 0x1ec62480610c12)))) (q (q (q (w 0x199a0e6c02d00da 0x7343ed88a103c2 0x312403083b10092 0xb407a806d00f6) (w 0x7340e3813a839b 0x1841d880490302 0x1b403d8c49005a 0x48c025406181ea)) (q (w 0x71e21184d28097 0x67c0258181027a 0x1ec0a38c49005a 0x142025c06100da) (w 0x1ec01681c7035a 0x189440240518302 0x14409d835500c3 0x1ec01680210302))) (q (q (w 0x3544030405180da 0x8413f81a31d26 0x3d402483b10096 0x144036807b1892) (w 0x1241d883dd005a 0xb462480f500a2 0x1f6a024c06d00f6 0x2d92007c00f002a)) (q (w 0x12e5e183550106 0x5042698035048d 0x144032813480a3 0xd545e1804b001e) (w 0x12408080f5028e 0x1b403d8c49005a 0x3c0308020801f 0x33f2007c06d00f6)))))))) (q (q (q (q (q (q (w 0x3a400c8c2f06a2 0x204c21a81888093 0x38c59980af028a 0x3714332404b835e) (w 0x1240fe820701c6 0x2ccc33d8067035e 0x4846bf871b1376 0x144129820880a3)) (q (w 0x2ccc4dd867b00ce 0x2062028c1210e36 0x1c6a030c1fd03f6 0x65409f406d963e) (w 0x78c76a807b87b6 0x19c02482071042 0x144451867b0e36 0x3c03681211376))) (q (q (w 0x822024c021005a 0x19c03680490292 0x4844dd867b0e36 0x4fa024c02d001e) (w 0x3c09083db0642 0x189c024802d0696 0xf0c43b400f8042 0xba4055874e805b)) (q (w 0xd401984d28093 0x4400780488067 0x8f42c840359762 0x133a028c2a3054a) (w 0x153428b89db095e 0x4f4008800d020e 0x42c01980350246 0xcc00680350246)))) (q (q (q (w 0x3c29f87ea8023 0x13da008cbb10022 0x2582019c4a902d6 0xc745064035863a) (w 0x1504008870702de 0x67a036c035001e 0x20e08e8101197e 0x1fac01a806d0036)) (q (w 0xd600789430a82 0x12a40b58255008d 0x15043f58013023a 0xf2c4694047801e) (w 0x5bc18e839480db 0x11c03687070a42 0x11e00785410022 0x13140d481050325))) (q (q (w 0x107c27880e980ea 0x4dc02780cb0192 0x1d403584391a5a 0x3c4a185410fd6) (w 0x2a2a07ac65507d6 0x3ec04181a7062a 0x3d438381010952 0x250c2a087eb0022)) (q (w 0x20e32a83eb001e 0x20c0b7816b0e0d 0x3c2a08035008e 0x11e6ad80358022) (w 0x3c0c180170dfd 0x20c44686e28107 0xd4008800f008e 0x3c41682e8808f))))) (q (q (q (q (w 0xd40238d5b0952 0x97c03c81da806b 0x154428884851072 0x3c08f83f50a9a) (w 0x11e0df81211ab6 0x1c9c0ee8b5f0001 0x11c0bc816702ea 0x11e4e38011001e)) (q (w 0x11e023831d04e9 0x205c0f58c6713b1 0x271c008800f1042 0x12ea041c035008e) (w 0x3c04186f318d2 0x2082041c035008e 0x4840de80990c9e 0x3c04183bd0cfa))) (q (q (w 0xd402389c70022 0x59c3278a148107 0x271c023808302f2 0xd6008800f006a) (w 0x62407b8b5f0779 0x4840df8035001e 0x70a023c00f077a 0x19f409080470132)) (q (w 0x74c023c00f077a 0x843138a908107 0x4840e483c081eb 0x72413c40fb801e) (w 0x20c07d80f48217 0xa42041c0471c22 0xc7401d40f582c6 0x48407d80f5023f)))) (q (q (q (w 0x11c007810a81eb 0x42e0b0860a81f7 0x1cda091c46d0041 0x14141c28ad1049e) (w 0x205c09188e7130e 0x2400881fd001e 0x1042df41239afe 0x17fc2ac843f08c6)) (q (w 0x207401081230c0e 0xfdc10481fb03fa 0x440dd807f0216 0x204c01080350c4e) (w 0x440dd807f0216 0x8407d828314c6 0x11c01a808301ea 0x204c0858a4a81f7))) (q (q (w 0xacc583835a8217 0x1c5c6dd8d7f0012 0x205c1058209040e 0xd4008800f103a) (w 0x124c0858cdd0376 0x1fc07d846f08ae 0x6ec008800f07ee 0x11c01a808301ea)) (q (w 0x26ec2ce8b7a81f7 0x3c66e88170392 0x20c07a81bb0022 0x74c07d8047006a) (w 0x33740f64083808e 0x12ec05d800f0022 0x11e0238083001e 0x2202fc05f0a99)))))) (q (q (q (q (q (w 0xacc41940839846 0x8401a89468177 0x1ff2023c04701eb 0x11c07dc00f063a) (w 0x160c69f410b862e 0x48e008811d15fa 0x1b8c00e81d5102d 0x5c01a805e826b)) (q (w 0x60c0088123026a 0x3c023810b0e9e 0x2aac46084e88217 0x3364219870b13a2) (w 0xee41db80148277 0x51e08384c4827b 0x1ebc5d482bd1241 0x311c4668329049a))) (q (q (w 0xd9c1b488c70ff2 0x1042198385152a 0x1394519880082c3 0x1c1c02a816102ba) (w 0x1de4268810d023a 0x125c497868b13a2 0x4ec388870b0082 0x1b41c28b3f19b2)) (q (w 0x351c01687eb08de 0x11c007810b006a 0x5860108011080e 0x189431386d5079d) (w 0x84108816b801e 0x3c2a083e9083e 0x5860b080470216 0x189c0b7c4a10999)))) (q (q (q (w 0x840a7849302eb 0x357a0c0c00f1286 0x31e16580c71bea 0x5142778433167d) (w 0x31c0648133034a 0x150403a87eb0136 0x2c8c3ff41959286 0x2a1a0d6c8011182)) (q (w 0x262437289490652 0x27bc353890b0566 0x93415e867e8377 0xbbc59f82170cea) (w 0x2a1c1b4832905d6 0x1c94497868b0f5e 0x23340dd8009032a 0x7640ae881f118e))) (q (q (w 0xf3c0368385035a 0x11bc257862502d6 0x15401080351a8e 0xb400887070302) (w 0x133424b84d3021a 0x58400780470216 0x5d60b0802102ea 0x5840ba811d09a5)) (q (w 0x3c023810b0fd6 0x115c69c81a482c3 0x2bf465f80c3026e 0x15043f58101023a) (w 0x3c085814f1286 0x3c5ee40c3808e 0x141436d806c82eb 0x11640ba8b3f0da6))))) (q (q (q (w 0x11bc203841f026e 0xd44458d47005a 0x42c0a781610fe2 0x2cfa0bac00f008e) (w 0x4cc0c2837d1646 0x2404280c70192 0x1c9449789ef036e 0x5ac0368505139e)) (q (w 0x222c6a3802d137a 0x124c44887f10402 0x1c1c03a8161029e 0x250c2a080110186) (w 0x11c08587eb0042 0x43401a803b001e 0x5d4266849709a6 0x30e01a81750c8e))) (q (q (w 0x128426485f91379 0x584061831d0076 0x3c08587eb0a82 0x122061c047006a) (w 0x31e3f580498f0a 0x134409b80f71d31 0x32608e810115ba 0x344065818b01d1)) (w 0xd408f40e980ea 0x6c65f80c90217 0xdc101023a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123707944271896),(1,282282671080314557490545295391),(2,163354313495972072638259193439534830526478),(3,36271648783038509220282407),(4,1425454),(7,1581089),(8,1105953),(10,98967590600843),(12,98967590600851),(13,6862895944683956084769),(14,657604719695413264),(16,442401),(18,91284746309640615218200616),(19,106114750734351),(20,8782530966035846037480816169443342),(21,279806186760325519050704945183),(22,8265006138415519318049),(23,127242025229758921382625287),(24,15100780598),(25,990912328102027411),(26,14698364961),(28,130857051480199),(29,14832844914),(30,12483682439),(31,1720455),(32,16173719607),(33,75264634791069379107094560),(34,139104932995265),(35,12483551265),(36,1013415479879073825),(37,2431043955535140779368222869607763803162550327),(40,8781483443984602022030),(41,9297947230505981272188),(43,2170458015767001518921044707213329),(44,139104932995241),(45,136905372336242),(46,19647110820264355939172366),(47,1013429776953131165),(48,5111786265100422600507971561635954),(49,4827691383421075819448055796711563),(50,869281600038428811),(54,9298167925029865488417),(55,554663636010172039685301428257),(59,6494033124102673408139),(60,75264487721597472930398323),(61,7121271961105389002902),(62,1860030628716863505),(64,626473225306158197038409457805),(65,1085460979356147758),(67,309517350985362219609727647761),(68,1130540411842420905),(74,12323713114714021289998),(78,716152614832693302),(79,1504246260704862239),(80,66497856869814173953056908),(81,76171588022775453735837867),(82,12766097217358364368927),(85,123708078530705),(86,124259512262770),(89,1338198536159003224004984818300341417937199129),(90,136905372827824),(91,13577925162663435960374),(92,3914970573366998548740554527744143),(93,37783101309038718284652591),(94,134155586986098),(95,131956093378672),(96,123705595158582),(97,14027276321),(98,1445724207648178236),(99,105563720712225),(103,131953945624688),(107,1121523863450353816),(110,34458075608697675058839575),(111,52174511276858908223245567086349860904),(112,76473708666583886668693618),(113,16643448862),(114,710602367484690443780088840211),(116,23021104166694347107885558351147329951564754411656),(118,70424098393610353373347857),(121,990912328236195987),(122,15101018145),(125,10604478497),(126,981886983817388059),(127,5050909308802013432730816329728032),(129,7464223873909382364845528995692578),(133,14832582689),(135,15089589791725851959306),(140,16321753051493542756696070),(141,136355616604215),(145,7711446172074595450913),(150,156546506101200544669018357662805964046342),(151,34155733405747540530479118),(152,16617317561419300461217300369379508230),(154,58034269170234212299620385),(155,116561924391106),(156,1121528814205943981),(157,41875225666765681616958568716818759739),(158,1139514620849135755),(161,1139534415615557826),(163,66498779098929819039178891),(164,10671513714),(167,1008913531800895521),(168,5132068665939362105754053338407026),(170,14351832620417824284678),(172,14351814606019314769930),(173,1288079523354763275),(175,10588940040805330313248),(181,9335061428570446815265),(183,14295810162),(190,869297544567668850),(193,864778000343892001),(194,544759510679549846363074363538),(195,9224385467180545163422),(197,8043618172539877081231),(198,9187347830307395084318),(199,1085463729074856075),(201,9298023808194401697969),(203,14508844018487257410486286),(204,7158178969948368552070),(205,1139532216458084546),(206,626473226929687867000272519362),(207,995415927595483293),(208,11142090152090762821673),(220,65892213201735360400810000),(229,8855446067262782308385),(232,2398346975799608074265),(233,1008893738242678880),(235,1625854446699905096),(239,1008909131539685472),(243,16980598874),(244,8264979083278489608209),(247,166029410197518),(248,119857371242526),(249,16980074671),(250,16711688373),(251,873790146729820294),(252,873792345753075846),(253,873796743799586950),(254,124804368777350),(255,12323506025001826959374),(256,8043645209524696244251),(257,5800994469565175921274668064112658),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(263,75565944206050363012472970),(264,1139532215182966941),(266,123158255755360),(268,338953308303944907407158638598208853827600),(269,9335173996571838972018),(271,1324087979945549830),(272,616528295297606207376669925408),(274,1135039608926822534),(275,7084391982655930638369),(276,98968060395688),(277,139104932995285),(280,788217349924118560),(281,36271648728984866989113378),(283,16980492343),(284,623989487689348250317785317398),(285,1071980969417097350),(290,100953570727747033158467615),(297,10671513655),(303,1013426478418247825),(304,95669055742090),(305,102266125508746),(307,136905372573872),(308,14094114951),(310,3166841946426044148029137236295895989476368410),(311,64475265903537215234865257122017591328),(312,76170370132296434296004624),(313,1121528812326420594),(314,14698569842),(316,864778550166822976),(323,56826155065912769400471691),(327,16846119026),(329,1121528810447405224),(332,986404330562715842),(341,96718677764131256539545629),(349,15973703794),(351,131956160462929),(353,8296297847301297351307029624668192),(355,136905372344495),(356,623994322433396009305006063648),(358,9298276029017134923869),(363,102816485367922),(364,75264524673627466696597649),(366,1843233),(369,10551785333982039891993),(376,4169401058205691854880),(378,1126036810335993970),(380,136905640812658),(381,623989486508621496872541274143),(382,102266662445202),(383,98968060182643),(384,11142342353119804121105),(385,16174768242),(386,8781460923787441963176),(388,716158662817660982),(389,114859759342597481028821024),(390,990912328102273183),(391,63140865398124028221031242144504447048),(392,128150416794022560659816468),(398,942113),(399,1135012671697158205),(402,120409073836179),(410,37783212016547850265255962),(415,95664692748331),(416,136352327991353),(420,16174768183),(427,1121498023584948377),(429,32342123342433154566053902),(431,37783101309056862373797917),(433,37783101309053563839152154),(434,1657386792259428400),(438,309519165923766780676683456544),(451,11585073224685896048666),(452,71935698462054451558178876),(453,14020088509751536082989),(455,123617277192009961460531234),(456,3579082722149448949774),(458,120960977158258),(459,940931153109499728499986358304),(460,8080547708726037160050),(477,160948829608218254740908326926),(478,1008911880117485601),(479,12550791327),(483,12483190842),(484,9298280541963819688110),(486,98967590625448),(487,9150593972440189042721),(496,94018043199622),(497,16979976306),(498,619036216079455509441243504654),(499,5132068675008003001967580922052802),(502,137452041224306),(503,137455329632370),(504,37783101309060161311834144),(505,80273610948723),(510,1135044009322422387),(512,309514329630138465305336471566),(513,9335178521613486735518),(514,120410751991922),(516,179225227747334),(518,68457675951881792415218874084294410272),(523,945842793569402910),(524,12323505958480970825782),(528,128107802738802),(533,1013431426891710658),(539,86745039536134485736423450),(541,14631444683),(542,13691871370),(549,139103321997457),(551,1126020867820232818),(553,1126030213669077197),(557,1139548161390117045),(566,136350113341495),(573,111234162421339913628229664),(576,136347495653451),(577,136905574080722),(579,1008926723725729888),(580,1121528814340014249),(582,1558330689396105298),(584,7084265876919166050368),(585,1085484072456175761),(586,1126020317459865693),(588,1080987064260730976),(590,1522279351851835410),(594,120410819158130),(597,14161174642),(598,39881282201619169471486543297115471894),(600,7158178972145177116786),(602,940906973449711062665287909435),(605,1008911879848984609),(606,1139547610090717298),(608,1103501769634365555),(611,619035912999752160809158164636),(613,9003002016999626956948),(624,36271464338120168576712728),(630,6567734528705788272754),(633,121510196109427),(652,11584848044704326213661),(653,121510732996722),(655,124259512238194),(657,1139534413736288408),(658,16712081603),(659,9335174021863827783794),(660,240188176272882659873069162527),(662,124259511984242),(663,1071953479747092526),(664,1859699),(665,104581381537565557044248668),(667,68006025366399825278615566),(668,138003944726642),(671,1253511),(672,1008911880251736097),(676,124259512303730),(679,134705409843314),(681,14697775158),(683,23757471843),(684,16980598898),(685,34156102444244243623182365),(688,76171182054767302957826112),(689,1022437525694963826),(690,1017933924792524914),(691,4612167953619255377949),(692,1589829498441433102),(698,86446239720617418101612566),(699,18136064199188913963876374),(701,2398346975798534291481),(702,132506252230813),(705,761194658957279379),(706,1621361843598065704),(708,708169410360627974135089586208),(709,111230362932502031265177654),(713,264949393471234821048244518918),(714,14697775127),(715,34155991687204313848209440),(716,66499000676049078054961266),(718,116561924382914),(725,1657386792527601681),(728,15052993577442018426905),(732,98967590600871),(734,1135039063398686862),(735,138554573168812),(736,27506014141026675303243790),(737,27808651491859996669722653),(739,623997345928685322775178084508),(742,4169256924873861890079),(743,139104933027954),(744,1013430876666085521),(749,40047821101527098401009962182148096029),(750,986374640459890742),(752,1139542660073562226),(754,4612203982417885093917),(756,940939013525403965817992208413),(758,9335178535360402260172),(759,619045284278017206660703117426),(760,138005152686194),(761,134704335839346),(763,1135045109437907059),(764,136905641074802),(765,12987070831177367224352),(766,120410080493682),(767,1126034062429274226),(768,1135044010866016371),(769,15973441650),(770,1126024165750882418),(774,594278926746499123725306429470),(775,1139547610761887858),(776,139104932806770),(777,1139542662221308018),(778,75567051150331116133040242),(779,123709756645490),(781,9335178538109181067445),(783,1135041810433212531),(784,1135043461982617780),(788,224308426063926),(791,12322934006825852723217),(795,309519165923789298674753200160),(796,1020099166546597742856454406176),(797,76473745587108476802629746),(799,1121530463204581529),(801,58337533795945429102469178),(803,119860996128883),(806,136905372639346),(809,1126024166489366642),(816,102258205646891),(817,16980516978),(818,75264487577456443579949209),(820,14630674522),(826,1751918947952836614),(829,10671571097),(830,1008911880117420065),(831,14315123789751604543522),(832,1823976541990764550),(833,1841990940500246534),(834,15089887040847405711394),(835,34156139337718097458356256),(836,3514655),(837,3547451),(838,1585388572453380128),(839,14499591230488700059682),(840,130868618297737561342558240),(841,2398324453953180532767),(842,1121523863517569138),(843,1085491219483205826),(844,37783396411922195417628704),(845,12987070839973862924320),(846,116010557792371),(847,1080950780377014302),(848,3416349),(849,3547421),(855,1950141653927059470),(856,1769969634775760968),(857,215512333041718),(859,3187015),(860,16980492475),(861,3186983),(862,16980385949),(863,3350823),(864,1621353596187115559),(867,309512515282083773737479692314),(868,3481903),(870,3547439),(871,39216931939440763466962930995016335496),(872,3219811),(874,139104932823154),(875,3383611),(876,10201333784),(881,711649014735487006),(884,9224218816401005461676),(887,3547457),(888,13577884607723579703350),(890,139104932602037),(891,282280555681626284707690012697),(892,309519165923789312968807014432),(894,1837523629186318408),(895,123709756555409),(897,1134994527406342268),(898,6774587281134452704862011895906374),(899,67706930159792552986853409),(900,37783101309053013345042446),(902,3481935),(903,3514703),(906,619036216079640157029186928654),(907,1080944184179867760),(909,10671562894),(910,12802603372845937917984),(911,34155733486844772838801434),(915,702641815480746012),(919,309519165923789312967666040849),(920,120407194837134),(922,1116972981198831736),(923,80273610948714),(924,87421711687734),(927,619036216079383442501356740622),(929,9334921798841869369497),(931,71938244315420049936531471),(932,37781108803955435071840270),(933,3416427),(934,594277110627318278956679159834),(936,14631379059),(937,14698463346),(939,2842959),(943,1139547610023477362),(944,37782326473739374294351901),(945,14698070130),(947,9224493557421100908658),(948,5111707018196975146580953457221654),(950,16980492402),(951,123708078432370),(952,109412398870107955571154991),(954,9224214307853307166858),(956,3416445),(957,120409074024595),(958,12323713114714021290001),(959,1957934),(961,3383659),(965,34156139261156903793066016),(970,6490925728341436600939762757861424),(977,871585958248666644077842006032),(980,79168461332495),(990,14315123814493904920648),(997,623994323392500606947553566752),(998,13577366650333239771233),(1008,8855419042361449373723),(1012,990912325082046578),(1013,1008911880251703329),(1017,12323505958480970825742),(1025,11142342363015744405542),(1029,9187460396105400590429),(1031,80273610948662),(1033,837749804301860922),(1034,34155733486824979280683033),(1035,864771402066083904),(1038,981864992377716826),(1040,1008886590141939808),(1041,2951812335760220307470),(1042,1080983763846643793),(1043,2730433392477196206094),(1045,16912449651),(1046,14094114963),(1047,10670530575),(1049,37782879758955350617096239),(1053,2031722),(1054,29318849468124207614500886),(1055,75264524164657478226935837),(1056,1012669107979486760398422941730),(1057,16980336815),(1059,8892402627796627103889),(1060,711652314142883979),(1061,716158662616424472),(1062,87421241925678),(1063,67705454140998943064186894),(1064,15168036999),(1065,1139513521471742109),(1073,5111761499046008215265495122182176),(1076,1139513522008613021),(1080,309514329630138468605683499040),(1085,1135044011469987955),(1091,614052415218981403631745884192),(1094,58034195383254618657267743),(1097,1504242962169978911),(1098,1121520564580032626),(1100,539769061058762446553242501160),(1101,707150362641645626),(1102,16107069552),(1103,8781519476080223051948),(1104,869298643206905995),(1105,15101083762),(1106,1116971880478400527),(1107,10268860530),(1109,100954604177821756203958286),(1110,4169256927621567168529),(1111,131956496031856),(1113,1012721393689004072250210730009),(1117,136905372745894),(1120,9298167939323516395550),(1124,1135044010866090099),(1133,554663635604321152065554440225),(1134,8265006121920630620221),(1135,131956428898385),(1139,1139547610090455154),(1141,4612167956919937654801),(1147,76170591758953643703533615),(1148,1121520016502046865),(1150,14697947250),(1151,67707889462540877322174496),(1152,9298280541959792762994),(1153,1121528813467312242),(1154,1504264404458881094),(1155,13356357008817132494946),(1156,1139547610761625714),(1157,3383583),(1158,14942272545964605792262),(1159,15089702383366206349318),(1160,1139547610493157490),(1162,10551947470165694996502),(1163,14942425704640249831496),(1164,8264979067335235330075),(1165,3383599),(1166,12986944725439260139551),(1167,29319698112917294823981078),(1169,123323420671525002857349152),(1170,120407999996018),(1171,1139547609687883890),(1172,137453651615891),(1173,1072086299564918101250582765585),(1175,3547423),(1176,11806425149669892284448),(1180,15101280370),(1181,842260551895662620),(1182,10551947470165694996494),(1183,86441775180659589822799886),(1184,11142315338119512449038),(1185,1008911880251637793),(1186,2031731),(1187,15101280311),(1192,10551974489564368805902),(1194,9335128978718580891786),(1196,309514328670813196232205615135),(1198,138554639917225),(1199,19647258394216945615552526),(1200,120960977551474),(1201,3121505),(1203,16845856882),(1204,5866722219609307922478),(1207,3514721),(1208,2892097),(1210,29319845686888028321480733),(1212,136905372377202),(1213,2951812344557387202574),(1215,990912328303599755),(1216,1013393482733314071),(1217,3383643),(1219,1134987379708313724),(1220,3416379),(1222,6862904954082770862138),(1224,1139548159443738797),(1225,124256559382697),(1227,13288923274),(1228,58639802117304089165480050),(1230,1135044011470110894),(1232,106114617548957),(1233,139101174358189),(1234,2048175),(1237,16644292638),(1238,9224218816401139646579),(1240,102815008759955),(1242,9224241334399545000109),(1243,842260551895662682),(1246,16644571200),(1248,16644833376),(1249,139104932921458),(1250,19647258394225192422604814),(1251,14698143891),(1252,3383631),(1256,3416411),(1257,1134993977180651535),(1258,2951812344557387202577),(1259,136902151151730),(1261,1013431425616593053),(1262,132504104575133),(1266,19647110820264355939139598),(1267,136905574121529),(1268,9334921798841399623852),(1270,120410550640754),(1272,14698274930),(1273,3481969),(1274,1135030266030686301),(1275,8458383828544200429253268336779290),(1276,792727552393306248),(1278,37783211921949166198521888),(1280,94904624852840169098043423),(1281,9224214303453918412915),(1282,9335174029558261620850),(1284,1139547609687761010),(1285,106115355795602),(1289,11142315338119445266446),(1291,8781487944834846146698),(1292,16712081592),(1293,19647258443765338347929626),(1294,1139547610761871474),(1295,309519165923789306921090285597),(1298,32644945066126123295170586),(1303,136901345615986),(1304,1080943079768596527),(1307,13577366650333239574576),(1311,1368199),(1312,37783101309056310470508573),(1313,19647221496230696194383889),(1314,554663030919919803777187184672),(1315,15100788766),(1318,37783101309053562094067729),(1321,864778000343941153),(1322,1116998823077904536),(1323,1008911879848075288),(1325,87421510361227),(1326,1843405),(1327,8818412964777196601498),(1328,12953518253),(1330,1121502421832638609),(1332,648548036309671951),(1335,1126020317460406426),(1336,106692315775975039995224123),(1339,11806479192865420607517),(1340,1008926170479853643),(1341,12323073609617470046239),(1342,13356005721448725102666),(1344,981868287690530839),(1345,940945658153299779342303985744),(1350,16175030386),(1351,5111707018198229714351141765373984),(1352,14295416946),(1353,61057211016662830317445259),(1354,12765709902292852490266),(1356,1657386792527921249),(1358,1585333595798052896),(1360,139101174431901),(1361,123616834470152191827386402),(1362,8781492447333552603182),(1365,12765628834200420835359),(1367,13577312604388260847663),(1368,1562802403186180128),(1369,15237492522483032907790),(1371,16712106225),(1373,138553095848011),(1375,15101296721),(1376,554663635604325655665584472097),(1377,11584821020907001929754),(1378,136904365695145),(1380,986403780672577675),(1381,12550791282),(1385,1126020313701761138),(1387,1288047087694594065),(1388,106694824587215559564427344),(1389,2951794321361710825489),(1390,14295441555),(1392,1558327940617035802),(1395,4612172457219889520669),(1396,309519165813032273038830600224),(1398,106114483200145),(1399,430837592005184444375526277151),(1401,1914091971287580689),(1403,36574175444396339576037408),(1405,13024518314303406080032),(1406,86321931640968),(1408,15033327712),(1412,4169297444625050714129),(1415,37783101309053012942479389),(1417,1139540462862344379),(1420,132503030833198),(1423,1171591),(1424,4612208486017445355549),(1428,1080950778497736734),(1429,675590527747964942),(1430,19647258430245742634549270),(1431,581655),(1432,71938244396500788295458962),(1433,10671497351),(1435,1080969470195408960),(1438,8377254202826782809875593961103402),(1439,1008911880251326497),(1441,16711065657),(1444,16711491737),(1445,34155991687204313848217632),(1446,1080966171660525626),(1450,680007),(1453,1504381501306388552),(1454,16779190318),(1455,14094164121),(1460,14020088509751939129436),(1461,8855139796093399121951),(1464,1558361475721682970),(1466,136905171419337),(1468,16644808922),(1470,98967590600758),(1473,4169450593403546238990),(1476,37783396411922745173442592),(1477,130857051955366),(1478,9334894772295564476554),(1479,1139516821147566234),(1480,1228935),(1482,29319845686869884500394006),(1484,136902151151773),(1488,71334740861516985543000203),(1490,981886976972283931),(1491,1126020867819782219),(1493,1855584755664781344),(1496,1302663),(1498,13577312604387119996975),(1499,783720353943920781),(1505,136904768495769),(1506,1121527164670066862),(1507,11806479192865622130720),(1510,11806479192865622065184),(1511,16980517083),(1513,102815008792729),(1514,1121523865732325550),(1516,2398328957001978265617),(1517,9224245841297908424861),(1522,616531922665428433212449357856),(1524,120407194837127),(1527,792352958149339777467081490464),(1528,76473745668177119258583212),(1532,1130540411238703316),(1533,4169432588352093552672),(1536,136904768495797),(1539,309514329630138468605683433504),(1542,309519165923712737481087778833),(1543,119853948690486),(1545,11806479192865420779552),(1546,117269494144196338226946082),(1551,1071953479478657070),(1552,1126002723327918234),(1554,623965304708415998803279527983),(1558,842260551895662646),(1560,106114214731921),(1561,106115490029721),(1563,869298643206905910),(1564,39216688545572550453213186462703657100),(1571,1135039062525976672),(1584,3579082722150455705617),(1586,12550660243),(1594,96718234826095207838384153),(1595,986391685037899935),(1597,11585118260682304167978),(1598,86871082655759),(1599,1657386792259166225),(1601,87421443252359),(1602,1080969473349263407),(1603,102815008792726),(1604,12987070831177165439005),(1606,1504264404458881038),(1607,864777994169081871),(1609,195),(1611,837768498281513018),(1612,986391134678106271),(1613,96217938993287),(1619,6936818043812565958802),(1620,9224218816400669794443),(1623,37783101309053011197304846),(1624,864790096045736000),(1627,9298244511517264707756),(1628,7084391984856363483200),(1632,130857051668551),(1637,1135026963334570077),(1639,4612172466017123393565),(1640,9150566928848098377817),(1644,1504261105521393734),(1645,1504261105521393678),(1646,10671595667),(1648,1126020313701834890),(1650,136905573851303),(1651,87421510402183),(1654,6936818046562083356826),(1656,6936818043812565958807),(1668,115459325362322),(1671,1585329197751697440),(1672,10604142622),(1675,16980517051),(1676,9335174027362191507637),(1678,1558304301117038618),(1679,11585037196439035723823),(1680,106115489980561),(1682,13355929156955920621615),(1683,9298140884736309698590),(1687,131955691233424),(1688,1080987620392738960),(1694,1071953480082833547),(1698,136905372475561),(1699,8265123235304366096417),(1704,1121502422637977753),(1705,896308694488260742),(1706,98967590600819),(1707,131947905556534),(1709,15101288605),(1712,1585329197751664672),(1717,37783101309056312685330464),(1731,1558304301049856026),(1735,124806650757288),(1740,990912328102273181),(1741,37783101309053563100954672),(1748,15200680128819680116784),(1749,16711688361),(1751,9187577554575019221164),(1753,1139513522210095258),(1757,98967590600810),(1761,32342160285460896812359702),(1763,1121528813534380079),(1765,16175194158),(1770,1504252308689960974),(1778,34155733486820580227538966),(1782,11806425149670160719904),(1783,11806208974138932191257),(1791,27808651491857247890653210),(1797,96217939001489),(1800,87421711687819),(1801,2048046),(1806,16779190447),(1814,309514329630138465305336471574),(1816,32342160285446053338259470),(1820,13578425000094364835885),(1821,132506252443793),(1828,1360122824748253201),(1830,136905372442797),(1832,136904834940982),(1833,131951059804241),(1836,86865042857999),(1837,1288055334098952214),(1839,139104932503705),(1842,2398346971401226027025),(1844,864770297587687439),(1846,34156139337732941200875552),(1848,12765709907790813421594),(1854,34155733486830477442932768),(1857,16644784218),(1858,16913465468),(1859,16644276252),(1861,37782879876034095910985742),(1862,118479157797546218477649944),(1872,19647073926784454924427278),(1873,7674552679528794251400),(1880,136905573605529),(1881,1080962878159519856),(1882,1135026959979126877),(1887,1139547611097333965),(1888,1085498367650832557),(1892,10551803340134145040398),(1897,1116994970222714923),(1902,9335178535360402038965),(1904,1080966172666880043),(1907,136351924568119),(1908,16644522042),(1911,106115422855313),(1915,16644964464),(1916,981883686357368922),(1919,9150566947541339070491),(1925,139101174341777),(1926,9298275991627162722397),(1928,136902151053457),(1932,32342160285446053338234894),(1940,66498041301226114029617291),(1944,1135009369000632363),(1971,8855446057364291846193),(1984,114852565058373787260248124),(1990,13614206068893428342816),(1999,37783396411922745173434400),(2001,626456299680519723188659241094),(2003,12765858518331776286746),(2007,1126020867820241035),(2010,13577312604388730609711),(2012,37783101309038718284464145),(2013,4612194984013112664081),(2014,12766281925968196763674),(2028,8855279415932480438384),(2034,1414215499172503602),(2036,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c2698d5315f9 0x294c08e80110036 0x6e023800f023a 0x22064c4cb02dd) (w 0x16942de8a2505a6 0x4fc064813708c6 0x5421983230636 0x13c13e8b3f027a)) (q (w 0xdf406580cd009a 0x1bc0c281450316 0xb464980c3034a 0x1c1c03a80351a8e) (w 0x250c2a080110036 0x42c007804701ea 0x5ac074402d863a 0xd406181330042))) (q (q (w 0x250c008801b0e0e 0x3d42a0802d0216 0x502037c047001e 0x32602680d1047a) (w 0x64c1428ba10199 0x4dc064813d002a 0x30c03784d30816 0x6c38380751926)) (q (w 0x41408589430022 0x3d42a0802d020e 0x30e2037c047001e 0x13c00a81370502) (w 0x62c06580cd009a 0x414083806f1582 0x1c1c03a810b005a 0x324c07a85411286)))) (q (q (q (w 0x11c01a8011001e 0x11c063801b0186 0x1ac751401b801e 0x67c383804f13da) (w 0x9d41ca85fd105a 0x15043f5801102e2 0x6c007814f1286 0x5a408084ec805b)) (q (w 0x6c00887070962 0x3c0a785410fd6 0x4dc20586ce806b 0x53c06884630482) (w 0x5402688db020e 0xec56083a70746 0xd403a816d005a 0x250c3f5801b0a82))) (q (q (w 0x3e044454047801e 0x1c2438582b30ef2 0x16fc023846f19b6 0x2459f8d470396) (w 0xe9c1be80851526 0xec56083ab00da 0x1d40b6802d00e6 0x150400d8943006a)) (q (w 0xb7c0684047801e 0x5402680470926 0x236c1d383a3020e 0x53c3f5803b1582) (w 0x1d400d816d005a 0x3c4a18541006a 0x4141d181a2808f 0x23046cd806c809f))))) (q (q (q (q (w 0x2b0404b837d0756 0x72c01d843312f6 0x32c15382df08de 0x2400a804d13f2) (w 0x92412d825d00d2 0x13c59f802d1a8e 0xd40b6894300ea 0x6c00787eb0a82)) (q (w 0x13421d80ca80db 0xe9c01d81a8809b 0x11c035804d002a 0x5b403a804f00da) (w 0x1fac00d802d006a 0xc7400789430a82 0x2b7412f8550805b 0x2ac44640359926))) (q (q (w 0x3c64980350dc6 0x154201ac02d0022 0xd40c181350246 0x1240168011001e) (w 0x17a01ac02d001e 0xb42a880fb1ab6 0x6fa00bc035002e 0x19f409081df044e)) (q (w 0x5c008800f077a 0x9e2008c2dd0036 0x295c25d81d303d6 0x5c16e801117a6) (w 0x1c5a007c00f0036 0x3c1388e7d0692 0xf8442983bf0012 0x3262008c33d18ca)))) (q (q (q (w 0x212a00bc651041e 0x2bc4078bd30022 0x31941f08165002e 0x467088c87024e) (w 0xe7c05c8ced07b5 0x7041f0801104f2 0x5940ef81271c22 0x466438c6517a6)) (q (w 0x5e2368f110095 0x12a016c20b00c1 0x189c78882190aca 0x4840fe80af08da) (w 0x2ccc66e8813101e 0x5a01acaed1c22 0x2bb401a81bf02ce 0x2ccc66e8e11101e))) (q (q (w 0x18ec6038986802f 0x81c1598475103a 0x1c5c2a4803b0416 0x11b402086271926) (w 0x7f4409880f001e 0x384400b82790012 0x204c1188b3319ba 0x33740e98e11101e)) (q (w 0x46008800f1666 0x36ea01ac2750e7d 0xd546d58a2f14c2 0x11e43286271076) (w 0x285a024c0970e7d 0x19c40058a3f163e 0x219431389f08097 0x44c23a8e2c809b)))))) (q (q (q (q (q (w 0x8c402087ff11d2 0x180c3b6887d11de 0x13445e86270b92 0x11c3df8865001e) (w 0x13e1fd8404809b 0x249452f405f8c2a 0x342439b8dbb02f6 0x9d447e89d71b56)) (q (w 0x194433988650c4e 0x1ae02680470ef6 0x1b631385630809 0x11d403680490ffd) (w 0xa3c13a88e905ea 0x21f431380410a92 0x24432800f00d6 0x202c40a4049809a))) (q (q (w 0x2194024804d0012 0x21f2035c0470f7e 0x219431380410606 0x1cdc1ce8ca880df) (w 0x36ac5d889d71b76 0x1ac3ff825312ce 0x2194313806f11d2 0x54c1c689f680e7)) (q (w 0xbd40848f290fba 0x1e7a057c2fd10fa 0x1de013808f00ee 0x2e633885390475) (w 0x2e424b848d015d 0x1dc3f98407099a 0x1ca439589c91306 0x15146dd873711de)))) (q (q (q (w 0x2ec40a489d70daa 0x1ffc039880b1b56 0x1bc474847500d6 0x219400786270076) (w 0x22f40268009008e 0x58c14340478092 0x11c41d40499142 0x1be11781a080d7)) (q (w 0x66a039c2570011 0x1de36a89c30b1a 0x1d9a057c38107a5 0x193416c40b9894a) (w 0x31e02388ca8187 0x3261d98a0507b9 0x219a065c919116d 0x21543e788651482))) (q (q (w 0x219405284d0819b 0x3d62ac8e1c81d3 0x3a141c286991381 0x3ba407dc9bd10d6) (w 0x3d608d894501ea 0x21f2082c9450cc5 0x3e7a083c8771ce2 0x232c44788ed1d6a)) (q (w 0x274454781070006 0x4145d281b30d4e 0x46c07a8009012e 0x3a0c0078945035e) (w 0x3a1c24585da81eb 0x21c01884330f1e 0x198c4de8e851076 0x46c774815d0b8a))))) (q (q (q (q (w 0x3a0c00780f5128a 0x31fc20a8232810f 0x1741c0837f13e6 0x11e456d88ad0d56) (w 0x22943d2893d0582 0x3bda07ac83102ba 0x10342ea4105810e 0x2d5466c410988ea)) (q (w 0x274438688ed1556 0x3ba448a86a70d56 0x33642098d608217 0x1c844c1870d0e52) (w 0x1ef438c849d1556 0x140404881590d06 0x23b421985291046 0x21ac0858117022a))) (q (q (w 0x270423a88e11062 0x1bf2085cee902ba 0x136c31c8b2d1082 0x242c28085030c6a) (w 0x57448a8b95123e 0x358454e80dc822b 0x242c4e887291556 0x1c3418840dd8d4e)) (q (w 0x354551890506fe 0x80c37e840701b6 0x137c26d84d31696 0x1894318862d0c6a) (w 0x140c2808115021a 0x135206ac4750a52 0x1ca42038983014a 0x37406a8d6105e2)))) (q (q (q (w 0x219421985290a06 0x21844068115021a 0x3ba423a810b0c4a 0x4144a28e831382) (w 0x10dc2258e84814b 0x174206ac86b1162 0x35448a810d1522 0x3760ae88b101ea)) (q (w 0x3d642d86130ba1 0x1f3c07a8b0f10d9 0x37431280310f1e 0x3ba4219815d1612) (w 0x29441d8e8316f2 0x26f44a28087020a 0x14342a24087801e 0x16c449140a588e2))) (q (q (w 0x2941a1868501bb 0x4163ac810881eb 0x2a62057c6e5015e 0x248a084c55d0abe) (w 0x29454e86fd09ae 0x45608d886a8217 0x15ec74281510f89 0x1f8c0a58383143e)) (q (w 0x220c458828f035e 0x1cd208ec47510d6 0xa3c3f48faf007e 0x29c447d411f84ea) (w 0x47c27f85211a1e 0x23b44688883023a 0x2514043811511e6 0x6c208ac1af079e))))))) (q (q (q (q (q (q (w 0x27c4004411d886e 0x48e3128552823f 0x21a08bc1170369 0x45608a89450246) (w 0x181c2cf85550bfd 0x4ce126838b0b5a 0x26f209ac11b0aa5 0x113c2a54115822a)) (q (w 0x144c202413d851e 0x2514546413f8a22 0x16540d84141810e 0x51458487a501aa) (w 0x4fc4b08395085a 0x45477481231dee 0x26f40a08087128a 0x141c2e14087801e))) (q (q (w 0x55445c867e81ab 0x3141e8411582ba 0x21920a0c5a5018b 0x7ea0a7c85d1b0e) (w 0x54614786051f5e 0x55647983e511a1 0x141435389d115c1 0x1494115813682b3)) (q (w 0x346409c85b882c3 0x3afc2da8457046a 0x17145ba816104ce 0x4e604388bb0b0e) (w 0x171409c85f70ce5 0x122413941398a62 0xbe431f41618b8a 0x5960b0808682c7)))) (q (q (q (w 0x27244b7877d0f45 0xf5437286ed1216 0x286419b805b054e 0x4e40b2846f0cc6) (w 0x4e40b04165810e 0x1934249416b810e 0x149409c816502d6 0x186409b4139810e)) (q (w 0x1cb44f980b682cb 0x1d620b5c5450c4e 0x2de05b878f00fa 0x2da0b7c7e10e99) (w 0x2b6a05bc0870c4e 0x189c0bac78f174a 0x18f430c8647080e 0x21c09c88df016e))) (q (q (w 0x1b340f78028816f 0x23341c288ac8303 0x21dc065879b11a6 0x217420088548307) (w 0x60c313886d0f52 0x2de09c88df016e 0x2c040c1c6271aad 0x189c5d241858272)) (q (w 0x126c17980e48317 0x4c433a88b31546 0x2cc28187bd0dfa 0x13640488093025a) (w 0x2192002c4dd000a 0x1062059c8230866 0x140c38684e10826 0x24545ca86ab0a02))))) (q (q (q (q (w 0x203c12c829e81cb 0x46426980d30ae2 0x24404980e5021a 0x355416280b3010a) (w 0x143d88e5f0a7e 0x17243158627101a 0x189c43040058b1e 0x4344c180e8825b)) (q (w 0x247448f86270e52 0x62c334812d000a 0x34c2604005878e 0x34e086811909a2) (w 0x24c06980e5123d 0x35c09580b30122 0x203442e863d0c56 0x14c456240918c4e))) (q (q (w 0xf1c0c5812d0122 0x2dc0c2889d000a 0x2152002c139010e 0x25c313885d0b82) (w 0x2c0400280090566 0x1609c8185113a 0x2dc2048c2bd07a9 0x43439484d11306)) (q (w 0x5742828e2d0a8a 0x2de19c81148167 0xf1c41580b30cd1 0x4e40028b010306) (w 0xcb438e8a94800b 0x10dc49f891508ca 0x2d340ae847511ea 0x242059cd57104a)))) (q (q (q (w 0x38e413740918676 0x243433a8745040a 0x45a069c1570616 0x34c08340e58126) (w 0x1de40ad809101ca 0x1bbc497898313e6 0x1ccc394872d0e56 0x21fc42a85050a8a)) (q (w 0x24643c8811110a 0xe14282836310c9 0x34e0ae886d10ce 0x3a6438832d1c59) (w 0x2aec3b48b5508cd 0x3a448a86ab0e1a 0x125c203813a820f 0x43447784d109a6))) (q (q (w 0x34c07481af020e 0x1844059862b0122 0x15144b184b48123 0x24c017875c81a7) (w 0x454209841d08f6 0x37bc19c832b09c2 0x1bf2017c385178e 0x27cc072847b121e)) (q (w 0xbc37286eb1216 0x39405b402f923a 0x1ccc377892f178e 0x1434285811d005e) (w 0x1e2c15e82b901a6 0x21c31588bd0b4e 0xe1445f88b91036 0x339414d402f90ea)))))) (q (q (q (q (q (w 0x207430382490136 0x12ac15380c512b2 0x243cc832d0662 0x2e4426884d30f16) (w 0x22f42d38637181a 0x2174043802f021a 0x231443a8385117e 0x1430880b30122)) (q (w 0x217a017c0870272 0x22dc06588d30d8e 0x14308802f10ee 0x24bc04a4005810e) (w 0xbe39489c90e66 0x24655b861f09a1 0x175447281810ec9 0x25604b82b315d2))) (q (q (w 0x11ac38886af09a1 0x100c03b40b388ea 0xfe402740b7851e 0x34e2e78ab6809f) (w 0x2df2072c4070ea5 0x35c1a780b50b6e 0x161c02c8a19058e 0x181c0a080b481d3)) (q (w 0x2adc1638385066e 0x189c05ac86d1432 0x41c298899c820f 0x141e38087179e) (w 0xb0403e80ae820f 0x6c45978904822b 0x286c48589c90b36 0x3a3208bc0af0f16)))) (q (q (q (w 0xbb4551868f0b62 0x52c41e8b2d123e 0xbcc3404119857a 0xe1c28c8093040a) (w 0x1b9448586d70366 0x15c4322833717de 0x203c02a809b053e 0x43426884d30952)) (q (w 0x52c08b82bd0232 0xdf41dc82770f9e 0x99416285bb0cda 0x110422d8d550102) (w 0x21445ba819b033a 0x1e3c43085c9158a 0x18ac4068867022a 0x1924201853110ca))) (q (q (w 0x1563138087035e 0xacc04b8ab3015d 0x355c43280550012 0x18ac313880d10ce) (w 0x1408383c7010e 0x106c285800680ab 0xac4e285af1a1e 0x2541598687005e)) (q (w 0x10f2003c385012e 0x13dc0798129028e 0x67c09b849f09a2 0x2f1c5a186588057) (w 0x1d943ad86ef0ef2 0xe1430085810f9a 0x177401583ff0b4e 0x2dd4428886505f6))))) (q (q (q (q (w 0x1c00485c90a62 0x219c6ab81150f1e 0x18ac42a880d10da 0x324c02a8107000a) (w 0x1e31381af010e 0x3bc5ca84ff0b31 0x101453781451136 0x4342b685ef0bf2)) (q (w 0x138c3b188fd0ea6 0x2d342a48275051e 0x27f419484ac8057 0x17bc27f851b0c0e) (w 0x4340fe856d1f5e 0xa3c3b188fd0ea6 0x23d41c280bf04ea 0x7f202ac1af016e))) (q (q (w 0x5140778b95092a 0x17bc2fc840514de 0x1d8c3a9810d0ada 0xf4040c275051e) (w 0x20647e8080807b 0x11d42e6803d0011 0x1a2c7f2403d80aa 0x10143c0832914de)) (q (w 0x181c2fc8659018a 0x1d8c3a9856d0bde 0x1561c28275051e 0x1524546803d0055) (w 0x1414783ed0aa6 0x24e201ec087000e 0x4fc2a64093928a 0x1d8204ac093128a)))) (q (q (q (w 0x26e59085090bce 0x1140a182bf02e9 0x101c04d886d0896 0x216c26884d3092e) (w 0x215406087cf10ba 0x34bc2038646817f 0x50c15f854b02ea 0x17a4436844b008a)) (q (w 0x1a9c4c489d10ef2 0x1d4405f810d0aea 0x216c42e88550f9e 0x24e404a86270182) (w 0x9d430b805e817f 0xa3c0c3805f851e 0x31605f8095035e 0x166c43241078c4e))) (q (q (w 0x13fc2a5846f1046 0x179c2bb865b0cb2 0x1f3c0a58749071a 0x198418041158182) (w 0x11442188670012 0x1e3c56b86ab0d92 0x1f3c0a5885b0dfe 0x11aa08bc8550182)) (q (w 0x13fc43d8407057e 0x43432d84d109a6 0x1d241c681150bce 0x1de4386811710da) (w 0x1ea456b86a70d56 0x1f3c37f814b0f1e 0x41c060885b10aa 0x25604a80bf018a)))))))) (q (q (q (q (q (q (q (w 0x2fe07e89f51729 0x4bc21989a11df1 0x274c71687988183 0x5bc05f80c1011a) (w 0x85402681af11be 0x2fc6e18824811b 0xb3c1828aed13ea 0x19c410a804d011a)) (q (w 0x11c7dd816e809b 0x6bc46f8a450f46 0x23dc6f287ca808f 0x3be2046c1af13ea) (w 0x2bb46dd8eb30ee2 0x1ca44558047011a 0x1aac485874b0e1a 0x2472d80970d4e))) (q (q (w 0x2262023c9d7009a 0x151c2a284b70826 0x29e466d84310266 0x101c26684ab05fa) (w 0x32a026c46b08d2 0x1341b58a01104a 0x284c63d832f043a 0x1ca445580c7049e)) (q (w 0x1d2c3bc86c90e1a 0x1a9c355890b1312 0x26940048e5b012e 0x275c0208095008e) (w 0x28245f840479b56 0x1362e78527124e 0x1a2438781ff0b11 0x6bc04b8a130d96)))) (q (q (q (w 0x5740ac893c811b 0x14454087c7010a 0x18f4320857106aa 0x17244d282150be2) (w 0x134c203808d0012 0x31c08689d709a2 0x10402381130666 0x11e01d804d012a)) (q (w 0x16c5a68be510fd 0x275c6d58c9705aa 0x141406388eb0f22 0x25443b8875110a) (w 0x11e023803b009a 0x2404b8cdb1075 0xb343868559134a 0x3a0c0d88b950d56))) (q (q (w 0xf72028c9c108ea 0xa84031826304ee 0x25c00485c9059e 0x208c74387a5010a) (w 0x1f14219855b1612 0x11d4028811311da 0x3ba47418ef71dfe 0x2544e0811b0c4a)) (q (w 0x5846ab4047808e 0x14642f823908de 0x15644d28aef10c9 0x215442e81af00a2) (w 0x17243b68e8480a3 0xc6e180090a0a 0x217442f805100d6 0x29943d8405190aa))))) (q (q (q (q (w 0x23ac00488b30f1e 0x2194436800302b2 0x217401d8629009a 0x18ac4068855174a) (w 0x11c028810d10be 0x36c1b5404d812a 0xa8408582490d06 0x8c167868b0e52)) (q (w 0x1e3c3928983010a 0x23ac54a8f1902b6 0x1db4436850502b2 0xc21980090b92) (w 0x434026886b10ca 0x217404a885f00a2 0x203442a8861174a 0x8e3138003808e))) (q (q (w 0x21ec282871f10cd 0x1062023c49710da 0x11442e814f0eae 0x134c24b8407008e) (w 0x1e3a023c85d09a2 0x11dc2e28587108e 0x29ea026c46f1aae 0x25c6ea40519a42)) (q (w 0x1f3c61b80510012 0x1c340268b950a0e 0x11c08689150d56 0x2e9442a89451b56) (w 0xc011885f10ba 0x66c5d34003812a 0x1924203840b1126 0x134c24f859c8047)))) (q (q (q (w 0x27c4001404789a2 0x10413a815480a3 0x2404b81231dd2 0x189c147809500a2) (w 0x165400140518006 0x126469240638c4e 0x284a046c87711a6 0xf940158ee11586)) (q (w 0x31c0a283c9011a 0x18542aa8a6f08a6 0x9d42a480b7009e 0x1aac4c4874b0d92) (w 0x25c03181b50d4e 0x241f68095035e 0x144001828f134a 0x1f43c7402b8c4e))) (q (q (w 0x1f3469e8759059e 0x21b42c08e510ae2 0x2694421886517f2 0x162c43640518b92) (w 0x13ec3248bf910ca 0x1d6427f81b3028a 0x1c444e48545125e 0x2472c809f005e)) (q (w 0x12a4407843900a2 0x134c26883ff080e 0x216c0d78b91008e 0xc0868051809a) (w 0xac04a885f128a 0x52c2878b9480c7 0x3cc22a81aa811b 0x19440780e70066)))))) (q (q (q (q (q (w 0x1f3c2ee8c37033e 0x12c4368b75011a 0x17244d288430a62 0x13442a885b035e) (w 0x7c09440339b56 0x12a4380812b0812 0x111426686b109c2 0x27c23484070826)) (q (w 0x15142a3870d096e 0x396472d802f0d56 0x6bc02880330012 0x13431588610006) (w 0xac04a885f128a 0xc015855300c6 0xd5461b83da8007 0xe0078002803f))) (q (q (w 0xbf2015c06b1195 0xce25e88e70956 0x201c2d283c90d3d 0x12f407c8a0a8097) (w 0xa9c397404d91ce 0x18e15a872e80a3 0x161c7608c010525 0x12a441640659a8a)) (q (w 0x23635b8b5a80d7 0x38204ac2d1113d 0x36ba05bcaa106a2 0x1342e7856b0192) (w 0x38c026c5590ce6 0x38a05fc6270006 0x3eec3bf40c18006 0x287c3e4818d0f12)))) (q (q (q (w 0x1fbc4008b29100e 0x31614786730006 0x152413a85630b8d 0x31414782f50732) (w 0x2fc01586270182 0x1e2402883dc818b 0x201c6b5818d06fa 0x20043fb8d270c1a)) (q (w 0x1ea028c02b0006 0x1ee1aa867b0242 0x31e3818b91130d 0x32643a80630f21) (w 0x3247dd8bb10039 0x2411886428193 0x36ac02480c70192 0x31e66e80171732))) (q (q (w 0x10cc2828c610011 0x23d445f87a10462 0x5c03d80c710fe 0x1de45418532802f) (w 0x1cb4395898313e6 0x332c23a8d0f0e52 0x8c419f856680f7 0x21fc47a88bf0fbe)) (q (w 0x304028801700f6 0x5e05f802b018a 0x1e6c24381d311ed 0x854469800903d2) (w 0xc05f80170ff2 0x1462e28064802f 0x264200bc0170182 0x1b2c0f3896f0d1a))))) (q (q (q (q (w 0xad4013894106b6 0x268c3c783dd0012 0x36ac5be8f0b0766 0x219c6ab89450dea) (w 0x9e015885f10aa 0x5c01380451289 0x7c0248208804f 0x2e645d88cdd16fa)) (q (w 0x217c06689451b56 0x9c43680030fda 0x1444a2401f802e 0x2dc5be401f803e) (w 0x21744c8855b1d0e 0x178402685530076 0x219c01588550ab2 0x3eec3c7402790be))) (q (q (w 0x2fa44b4809d0093 0x19614789290e62 0x21742828ad91a1d 0x9c43680cd00ca) (w 0x217c42a88671aae 0x9e01580030fda 0x25447f40658cc6 0xc3f689dd0e72)) (q (w 0x17642b8899680f7 0xb4404a829d031e 0x92412785a50012 0x1ec3e7856715ce) (w 0xc3f688550b8a 0x2174282802b0866 0x1944368a8d10be 0x324c00b801f004e)))) (q (q (q (w 0x1db42b589c28007 0x7e2b98752802f 0x9e2a880790a99 0x2a2032c2230011) (w 0xa2c13040798516 0x256152800880f7 0x22054c25d0011 0xa2c17240b7852e)) (q (w 0x3161458bc4817f 0x22063c28b1719 0x2cc400440c99936 0x36e1458fa28197) (w 0x22070c28b1339 0xa2c3ba40f3958a 0x3f6145899881f3 0x2eda083c8510011))) (q (q (w 0x7cc004410b8516 0x45e1458664822b 0x1dea08cc28b0dd1 0x2b2c004411b8516) (w 0x4a61458224823b 0x22096c9930011 0x382c004412f8462 0x4ce14589e88263)) (q (w 0x2209cc1990011 0x28c004413b858e 0x5061df80088147 0x220a3c3e30011) (w 0xa2c7b3405380a6 0x55e1458bd482ab 0x22025c28b0095 0x2d400440e981d2))))))) (q (q (q (q (q (q (w 0x16340b286408013 0xa05ac3551786 0x2ac468e4003801e 0x2d652e80b482b3) (w 0x3020adc627028d 0x1bfc02f8003004e 0xa0aec0030182 0xa4a0aec15d128e)) (q (w 0x189c2c389030d2a 0xc0ae804512ba 0xd8a022cc930182 0x5760a980c18a12) (w 0xad44ea416590ba 0x112c2a8878f08de 0x19842a9885d0866 0x219c432885b028e))) (q (q (w 0xc022886b0c46 0x594091886a82df 0x188c0b7886d071a 0xc43e7885510ce) (w 0x114432886b0006 0x188c15d893882cb 0x11443581650b8a 0x179404d41658006)) (q (w 0x1bd42918b7c8137 0x2d66d5885b016a 0x10ac0b7c09b10b9 0x154405a886d07fa) (w 0xc43e7885b0a9a 0x1bfc024811e816b 0x333c42e404990b6 0x13443685a70092)))) (q (q (q (w 0x1444338865016a 0x215401887cf02ca 0xe5a001c003008a 0x11636b86e50eee) (w 0x2632024c0110f25 0x120a026c67b0192 0xf443b4051897e 0xf9a05ac00310de)) (q (w 0xc5430d40c987f6 0x189c2ac88e70066 0x5960b383948067 0x13fc28788750fa2) (w 0x1e520b3cd6b0712 0x16ac19e87650dde 0x1343c887b30582 0x1fbc0b3831f0022))) (q (q (w 0x21bc3138877016a 0x56c44285a70006 0x1363bf887d10fe 0x1340adc05f1271) (w 0x13643986271dd2 0x16944b7868d0c1d 0x59e6f686870dda 0x242427f85a51cd9)) (q (w 0x59e0b3837d124e 0xc43786271dce 0x5d643b804d10fe 0x13fc282816510e9) (w 0x1fbc3438e6d063e 0x5d444285a7016a 0x21bc43e862710ee 0x136026887f0006))))) (q (q (q (q (w 0x134312815b1105 0x11a2026c8730c4e 0x16ac04784790b36 0x3c02640b59c92) (w 0xc04380e2809b 0x5d6001803c82cb 0x189c0b280170065 0x1fe40b38800802f)) (q (w 0x2042a440338fe2 0x80428281588103 0x1fc459b80811112 0x5940268627025e) (w 0x222c00b8897111e 0x22220acc00f0006 0x2cdc64780810802 0x225c4458159035e))) (q (q (w 0x189c026801702ca 0x12443140818006 0x2043f88b371f76 0x225c4478891009a) (w 0x564001888b002e 0xf44034049801e 0x5d402440818006 0x15602a854882b3)) (q (w 0x1ffc34f8d6b1182 0x189c040838502b2 0x4bc0248165002e 0xf44004081809a) (w 0x134001812f0102 0x15400240818092 0x311c469812f0ff2 0x13431380030102)))) (q (q (q (w 0x1560248165002e 0x12dc40181d70d81 0x343c2d4891b0836 0xd9455780af1ac2) (w 0x3cc434887330eca 0x134477883511ca 0xacc0b2862b002e 0x1c12040c0550092)) (q (w 0x106c2858eb501ca 0x358468780a5180e 0x27cc4b7836508ea 0x1bac37688d51392) (w 0x2045e688330dca 0x5c02686270566 0x17ba040c0550092 0x1d4c036856d0bf2))) (q (q (w 0xa3c2a482750ec6 0x443ef8567117e 0x20cc51881751002 0x20447a88e91dc2) (w 0x59400b804d0c4e 0x234a036c0550092 0x1b446688cb0176 0x12400b804d00aa)) (q (w 0x1d7c4de4017801e 0x136649815a8093 0x5e0b28627002e 0x1360b286270099) (w 0x15600b8dcb046d 0x34a02cc0591b8d 0x5c02a80590a62 0xa3c05c405582ca)))))) (q (q (q (q (q (w 0xc020886e80db 0x4ec02d4081802e 0x2e6313801702ca 0x8f42a78b5f06b1) (w 0x16c50c8ab712f2 0x10443b803d0fde 0x38429880810006 0x59402a80170172)) (q (w 0x22ea00bc04d001e 0x37a020c1fd03ee 0xffc064404d8492 0x1e3c23e82c880ab) (w 0x20600b88670006 0x2e642e876d01f5 0x17fa05dc30f0a85 0x3261f781fd03f6))) (q (q (w 0x12020c5250081 0x1642b87ed0aa6 0x215c3f6800710bd 0x12003c0170006) (w 0xf92002c0170006 0x16340ab40df84ea 0x16003800481cb 0x1e00b800310ad)) (q (w 0x2bc3de89c90119 0x35c16084dd02d6 0xc2433d878f0f62 0x156c21987cf0022) (w 0x203442a862b0006 0x23600b8bb110c2 0x21b404080110199 0x3b2040c005002e)))) (q (q (q (w 0x19ec3c780d70582 0x2343e780110612 0x3cc04081e70ab6 0x25140018e131762) (w 0x355c432853110aa 0x5c002800710ce 0x33600b885e811b 0x17ac59e408d811a)) (q (w 0x21740f38d1f09fe 0x1f3c2ad838312ea 0x204724878f0022 0x246c36b866110ca) (w 0x144068855015e 0x2346ab8af70566 0x5c433800310ae 0x51c0404005819a))) (q (q (w 0x355c443408d800a 0x1bc1168596819b 0x1afc48d80251006 0x20c43148ed3015e) (w 0xacc23a8af71106 0x2340028017000e 0x940b38080804b 0x16002808d000e)) (q (w 0x14012c01710cd 0x154a002c01710be 0x3ee40dc406f802e 0x23615f82c88103) (w 0xc04380170fd9 0x21740ae886c810f 0x47c0a3838310ca 0x215401889450f9e))))) (q (q (q (q (w 0x1400b800310ae 0x286a057c01710ce 0xe0c42e866102a6 0x251415987cf0aa6) (w 0xc42b88550062 0x219c0578005002e 0x50c2a640af802e 0x1bfc42e809b10da)) (q (w 0x1dfc057853116ea 0x1401887cf10aa 0x155c1af409b802e 0x1acc3af86d110da) (w 0x217401887cf0c56 0x1e3c04d886500de 0x1f3c1c1814b115a 0x215c42a80310fda))) (q (q (w 0x1405780170006 0xe0c0af8ec880df 0xc43f68e590f9e 0x5c001885710aa) (w 0x96012800500de 0x5e421581310119 0x1924298880f16ea 0x2ec400b8003138e)) (q (w 0x140578e130efe 0x5bc42a406f804a 0x4940c480530f9e 0x213409880ab0896) (w 0x940378027002e 0x3fa2037c005015e 0x23242c088570566 0x112c2a8854d08de)))) (q (q (q (w 0x1405780170006 0x14057802700de 0x219406087ce804f 0x624029831f10ba) (w 0xa3c2ac814501de 0xc709884d0262 0xacc0214053802e 0x15442b085f908de)) (q (w 0x14c001875f11f2 0x2bc01286ff0156 0x2ba012c005004e 0x10e013800500be) (w 0xc4432808110d9 0x5c001885710aa 0x290a029ce130ab2 0xc43c787cf0cc2))) (q (q (w 0x5c001885710aa 0x9c021805300df 0x5c4338005004a 0x3a2002c00f1926) (w 0x9600280170006 0x217a013c0a501b9 0x1c00b8003007a 0x5c0048854807b)) (q (w 0x1e0128007000a 0x3b2450c890b1755 0xc472c87cf0706 0x5c001885710aa) (w 0x21c01e8007000a 0x2600780170fda 0x1e4a2801b000d 0x17142c385310189))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a28007000a 0x2e200dc0170aa6 0x5c0018855026a 0x9600285c5000e) (w 0x3c012801b0125 0xadc026852e804b 0x301c04282a7045e 0x1e3c23b839110e2)) (q (w 0x14141c280450022 0x21942ac843310da 0x140048dcb16ba 0xc42b8007004a) (w 0x217c010886110aa 0xf600b801b10ba 0x1406980111849 0x215c01280070012))) (q (q (w 0x217442f88550006 0xf601e80170036 0x6442a280b10f1d 0x1a8c394808307a6) (w 0x260c12486610dde 0x10cc68e80d50e4a 0x2174283815310ca 0xf43e783830036)) (q (w 0x215c004800510be 0x5c01088550006 0xf632686968013 0x372c3b685db10d9) (w 0x8442a800310ae 0x2194219857d0f9e 0xf400b801b10ba 0x1400380250012)))) (q (q (q (w 0x38ec27f8dfe800f 0x10cc003806f0cc2 0x6c42e815310ca 0x242be87cf0706) (w 0xc42b88550042 0x5c42d8005002e 0xa002c3610007 0xbdc0014007819e)) (q (w 0x5e16b80028013 0xa00dc39b0005 0xe8c0014021874a 0x10e2588002804b) (w 0xa022c17f0005 0x5ec001404d82e2 0x1be0bb800280a7 0xa040c16d0005))) (q (q (w 0x5cc001408386e2 0x2361cf8002810f 0xa049c1690005 0xde4001409b86ea) (w 0x2c61bb8002815f 0xa05cc64b0005 0xdec00140c18756 0x33e1b98002818b)) (q (w 0xa06ac6510005 0xdbc00140dd92ce 0x1ce039800281d3 0xa054c0a90005) (w 0xe7400140ed8742 0x47e12d800281f7 0xa097c3a90005 0x26c40014131874e))))) (q (q (q (q (w 0x51e3a18002826b 0xa0a5c0051135 0x26d40014153936e 0x56635c800282af) (w 0xa0aecc2d0005 0x2c4c001415f8606 0x5a6564800282cb 0xa0b5c8950005)) (q (w 0x31c001416d971e 0x5be63b8002818f 0xa0b8ccb90005 0x329c001417399e2) (w 0x5de632800282eb 0xa0bccd510005 0x2a94001417b9b66 0x606777800282ff))) (q (q (w 0xa06dc0db0005 0x24ec001418392fe 0x61e7ec8002830b 0xa0c4cbd30005) (w 0x1402b418b97b6 0x15e07c8002800b 0xa07cc0fd0005 0x345c00140fd9b32)) (q (w 0x63e2638002831b 0xa0c8c9ad0005 0x2240014115822a 0x64e19280028113) (w 0xa0cac30d0005 0x46c00141198232 0x47608e80028237 0xa0ccca030005)))) (q (q (q (w 0x5f4001419f90d2 0x686610800282fb 0xa099c1330005 0x50400141398272) (w 0xe0ef80028283 0x14b4056803f00c1 0x3eba01fc0d504ea 0x35401f86210ca6)) (q (w 0xfe05680bd04ea 0x82a030c0dd16b9 0x3472056c0810126 0x338409c40bd8a0e) (w 0xc45b541a381aa 0x6b64a2811c834b 0x1e4c44488eb1115 0xf620d8c88f112e))) (q (q (w 0x15c432241b7869a 0x6ee0d684d30373 0x1dfc33980d50c8d 0x14c407983cd0c3a) (w 0xc9c0dc81ad00e6 0x3a400481bb01ce 0x3cc1e6877f0ce6 0x39e0d680730a62)) (q (w 0xd5c4cb857101ad 0x3a40db80a901ce 0x3cc1e6877f0ce6 0x35e0d680730a62) (w 0x219443683f110bd 0x28427f862710ce 0x240bd80ab00fe 0x6b429880f3079a)))))) (q (q (q (q (q (w 0x3a2c3e7407f80e6 0x219443680a190ba 0x217a073c6271a22 0x344425188670166) (w 0x2ac03f81370c4e 0x101c04280a701ce 0x2e2c2bf8c1f0b02 0x35407480d70af2)) (q (w 0x5ec054877f0ce6 0x3cc1e681390012 0x1fe03981ad0a62 0x217442f850517f5) (w 0xa9c313886710da 0x2ce4ed854c814f 0x53406bc5e30669 0x21743e7835f0a12))) (q (q (w 0x3444073c86510da 0x29c45780b30c4e 0x15e45c585810346 0x240bd807f016e) (w 0xf34054877f0272 0x1cc0d6853101e6 0x1ce29881068013 0x26039800f0011)) (q (w 0x2600480831c25 0x3c4039c69d09a1 0x3540d08199018a 0x4c46aa407f8012) (w 0x5cc039408382ea 0x20c00c8131019e 0x660048531025a 0x2dac745808502fd)))) (q (q (q (w 0x2194436885d0f9e 0x1ce3138d111aaa 0x1dfc00c8531025a 0x6603f8009022a) (w 0x33c18c83130c81 0x2400c81ad004a 0x344407388668033 0x45403f80190c4e)) (q (w 0x9606a8e128033 0x1d1c2198cc1104d 0x52c0fb86e30e6e 0x5143bf80930102) (w 0x1dfc298812d00e6 0x2400c8025022a 0x142406b835e80e7 0x2194436885d0f9e))) (q (q (w 0x2b43138d1110ce 0x640a2802500e6 0x14c401c4019822a 0x963bf8065012a) (w 0x24012800f0031 0x3bc0654009823a 0x393458c809102e6 0x28c044877f0526)) (q (w 0x2d7408a80610a62 0x84c09d8cb68033 0x1dfc00485870032 0x260a081ad022a) (w 0x667888aed0451 0x2e409983191db9 0x6c0db40258426 0x18652387f88073))))) (q (q (q (q (w 0x101c0118c0f1125 0x672011c00909a6 0x5140a7880f0306 0x8c24b80f709e6) (w 0x219405c8b9109a2 0x1c44004853101ca 0x50c33640238e4a 0x414081885f0b4a)) (q (w 0x242c125837d060e 0x6d40cb89e512be 0xa43b28023021a 0x218440680b90566) (w 0x2429880e50c46 0x8e4328867128a 0x84442e8e310f9d 0x59409b84ff0a3a))) (q (q (w 0x64408f827b12aa 0x3b40128dab16fa 0x394011885702b2 0x14c405c8009128a) (w 0x189c3f6818d10ca 0x8e00486271cb2 0x182014c5930529 0x1f3a032c1f1191a)) (q (w 0x143c21684ff01fa 0x1ccc3888c8d1a1e 0x151427f818280e7 0x2e44023802f101e) (w 0x24bc72d810d0952 0x246ab83e500e6 0x36a2023c0d510ce 0x1bfc3c782b500fa)))) (q (q (q (w 0x394215854b08de 0x24023885f128a 0x11e43288670a62 0x355c039c02f0d35) (w 0x3a2c3e7803110be 0x21b4433804710ba 0x3844a2404790ca 0x2472c8531008e)) (q (w 0x8e01186270fda 0x10ac7d781830531 0x8430d404781aa 0xab407a82c28043) (w 0x1b9439480270552 0x87c128829480fb 0x1fe08886bf021e 0x305435d821f0051))) (q (q (w 0xd0c6094029855a 0x9c39986ef0052 0x36408882ad00fe 0x1f448581b31cb6) (w 0x9e03e891b012e 0x2362014c47309c1 0x1fe2ae855f1f6a 0x234446185fb11f5)) (q (w 0x8e00780228107 0x882042c62702b9 0x1f3c42e82b30a0e 0x24313885f10ae) (w 0x60c09b4089913a 0x46c02a819b01b6 0x39404480b90012 0x31a02ac0090a62))))))) (q (q (q (q (q (q (w 0x154005800d05fe 0x2e05c80210012 0x19b2006cbb10109 0x3ac0d5819d08c2) (w 0x67c060821105fe 0x24072800d0016 0x2e401180210a62 0x1c5c15587268017)) (q (w 0xe4c1b64055930e 0x2194048c50f0113 0x215c3e7886d10ce 0x24008862710be) (w 0x1ea04ac00b0046 0x15c0cc82ff0426 0x1ee09283f280af 0x8c0048079038a))) (q (q (w 0x66403481c08147 0x1cbc42e40138026 0x21b4433878f10ca 0x4c06a862710be) (w 0x321400580230146 0x8c5d880950012 0x1c5c34d88208017 0x2a009c81d130e)) (q (w 0x2242005c023001a 0x3c00540958922 0x164070400b928a 0x2c29880598012) (w 0x49c673400b928a 0x2192054c023014f 0x2b63e7885d017a 0x36ac05f80390799)))) (q (q (q (w 0x704313809c8167 0x2ce08f80b2813b 0x7d40b980fb0029 0x3ec0ba40b7837e) (w 0xe400a40bd8426 0x36ac05980bd017e 0x2404e80a3128a 0x2512005c00b0046)) (q (w 0x2e298800b00b2 0x7040348dab016d 0x8c0bb800a8073 0x8c0428023014e) (w 0x2c5d880228017 0x1e3c1be8e648017 0xbfc31380b110ae 0x66412480090042))) (q (q (w 0x112c0ac85c50172 0x5ca034c9450016 0x8240fc820b078a 0x2160118a5b037e) (w 0x35402b80e5008d 0x11e00585310012 0x15e4648d310c01 0x21b472885090111)) (q (w 0x215c3e7885d10ca 0x2402380570c4e 0x4a445d40478016 0x2140048531008e) (w 0xc2023c94500d2 0x5dc00580470c4e 0x1ea005c0a90046 0x6fc0e0803714b6))))) (q (q (q (q (w 0xe44a240478046 0x7040df803700f2 0xde02380230012 0x3401b800f0015) (w 0x1424526400b8046 0x1cdc00e8987030e 0x1bc0a9818502e2 0x1d4c444400d810e)) (q (w 0x2404f8cdb080e 0x58459b401d8016 0x2c4de801d08de 0x1c34647888f1116) (w 0x215c3f882e30d56 0x763f580090f6a 0x1c1598167109d 0x2404b800b01a6))) (q (q (w 0xde06689c08047 0x1c00480230b9a 0x2c03b40238016 0x8a023c6110073) (w 0x743f5800b0cc6 0x355c384885c8047 0x2194436885f0aa6 0x2c00382b30b9a)) (q (w 0x217202bc009012e 0x1a4c42f855301fe 0x24005805b054e 0x2542034c5c50b96) (w 0x1f14418807d1216 0x25c312869311c2 0x137c57d85fa80ef 0x154c435802710ba)))) (q (q (q (w 0x1dc40688610f62 0xd044e0883b1d0a 0x24005805700d2 0x2b4c0c98848804f) (w 0x9a02bc0dd0ec6 0x8e011801d0fd6 0xca013c00b0cc5 0x1a6005800901a6)) (q (w 0x1a7c0038f8d155d 0x105a03bc00b0012 0x15e13a8057008a 0x17ec7d386f709d1) (w 0x15c3fb88c103e2 0x1bb44c1896f014a 0x16c15383d50dca 0x26ac034880700ee))) (q (q (w 0x1fe43fd87eb0016 0x1eac00e87ed067a 0x2c024401d8046 0x198c0034023803a) (w 0x12600580090b9a 0x1f3c02bc14d0a6d 0x21942a9803110ba 0x2400580970092)) (q (w 0x336a011c01d0046 0x1c3401d8889157e 0x26f417186ab00be 0x2442b888f191e) (w 0x2ac74340498016 0x16c74287a50726 0x7445ec8007054e 0xcf431285cd0d26)))))) (q (q (q (q (q (w 0x1a600580091302 0x21b42a980310141 0x2404b806910ca 0x401180490016) (w 0x2ed2000c00f003a 0xf434f80071f1a 0xec403854b08de 0x2c4d5805f0ebe)) (q (w 0x1fb43d5833d0012 0x7400087f1001e 0x76005815e8003 0x35aa011c00b008d) (w 0x1c427f816f06fa 0x14c2fe839515a6 0x28da023c00f01ba 0x3234024c5a1051a))) (q (q (w 0x1cb44e4878313e6 0x2224219869b0e52 0x8c44b85a7008e 0x240058007166e) (w 0x2c0af888f001e 0x8e4458001137a 0x11bc6428e691705 0x152c2198a5b0b4e)) (q (w 0x22240b88817112e 0x17c5d8875f0076 0x52444780091122 0x4005815f0016) (w 0x5c40e040238046 0x8c4de4047812a 0x90c11e80d08047 0x1e2c2c782bf1222)))) (q (q (q (w 0xdf410d846108b2 0x16943358a090bda 0x8401c8a1d0076 0xacc00780dd0b9e) (w 0x1a6004800b000e 0x13fc2fc89e71cf9 0xe542108a6f026e 0x240298275009e)) (q (w 0x1c6007800b01ba 0x25bc00880b50f45 0x332c48d89c913e6 0x1b9437586ed1d6a) (w 0x11d400789311cfa 0x169c1c7868680ef 0x2184432886d0c52 0x2419e8345101a))) (q (q (w 0x1ee0058007001e 0x1f1c3df86f90f71 0x24038807700f6 0x2c003800f0c56) (w 0x14c1ca407180d2 0x23741b684ff13ea 0x27cc05a879b0022 0x1b94375891b1392)) (q (w 0x217c46588d318ea 0x3c00480710f76 0x8c034800b000e 0x2bdc24040118002) (w 0x2d6c216819519a2 0x12dc20d86b10e02 0x35845a584ff089a 0xacc23a8e7d155e))))) (q (q (q (q (w 0x1bb44b786e51392 0x24c437589f300fe 0x8c00089c1001e 0x1c00883410012) (w 0x17a008c01d0016 0x17e00880238016 0x1a6005813f0729 0x6bc00580e30aa5)) (q (w 0x24e2000c05f0002 0x600080110016 0xf92008c00b0ebd 0xe401d405f812e) (w 0x342201cc00b124e 0x2c004811b04ea 0xe40128a5480e3 0x1db407680090b8a))) (q (q (w 0x1612012c00b0002 0x245c2e98745055e 0x42423a87cd08f6 0x1ca435589f3102a) (w 0x169c0898e5b1216 0x23400c809a80ef 0x155412487d902d6 0x91453e85a11d16)) (q (w 0x169c03b8a79116e 0x9400380711156 0x37433985c50c56 0x1a9c3a580970016) (w 0x2472d86ab0e1a 0x66000802b0226 0x6600c800b02b5 0xbc34d80df0f71)))) (q (q (q (w 0x2404b800b01ba 0x1f0436c807b88ea 0x171401280190f8e 0x6600580dd0ce6) (w 0x1e0c4f9804900c9 0x1a6c394872d1392 0x2403887f703e2 0x11d401288070ffe)) (q (w 0x24025880100c2 0x433985c5004a 0x2172024c00b01ba 0x2c23a855300e6) (w 0x1aac15a8af28097 0x165437f8e5b0f1e 0xc43e78e8b10ba 0x219c2d3804b10be))) (q (q (w 0xc672c886d10ca 0x942e280490032 0x2c06e86730012 0x3a1431280768033) (w 0x1ec3dd40499382 0x57c00380490f8e 0x24000802b0016 0x13d2024c019004a)) (q (w 0x4fc13a8555120e 0x12e00580dd007e 0x18bc74380ab0f49 0x189402588c31d16) (w 0x57c003883b1d0a 0x1a9c3a580970016 0x2472d86ab0e1a 0x6401280491302)))))))) (q (q (q (q (q (w 0x57c00480250062 0x6600c89ab0016 0x13c13a8a6f0c29 0x14c012c00b01ba) (w 0xe607680388063 0x3e400a811f0179 0x5240048dab1762 0x394a00ac00b02fa)) (q (w 0x1262a280131666 0x125c15a84eb0f31 0x103c46f84d5146e 0x181c0648b33024e) (w 0x27cc3bc8fbd16d2 0x1ca4396872b1306 0x51403780870092 0x1c0158009002a))) (q (q (w 0x62c01889f502be 0x5601c800b01ba 0x5543cd808f0e11 0x234c45b800311be) (w 0x1c01c8031002a 0x2c0af802b0012 0x6bc07180010032 0xc449c40038032)) (q (w 0xc0d780e30016 0x20bc05640038032 0x1ca44e489831baa 0x141c0af8d570a8a) (w 0x1f3c42f855310ba 0x6400580dd0316 0x24e2000c0030002 0xc00580010aa6)))) (q (q (q (w 0x5c00d81188003 0x600780008007 0xd200ac00b114e 0x2c06e8b37191e) (w 0x11402040178012 0x447e806b004a 0x5e00b80198016 0x134005851b0729)) (q (w 0x5e00b888a804b 0x2c06e805f0011 0xc60058275000e 0x2401885cd1199) (w 0x114429d40198032 0x147c021815102d2 0x447e827500d6 0x5a018c00b00da))) (q (q (w 0xb7c6c740178032 0x1642e289010186 0x4005858702c6 0x2c00b85528033) (w 0x4dc0288652802f 0x242422e89c30b1a 0x3ac410d8a09025e 0x406e80210b9e)) (q (w 0xbc2a240218016 0x14140048b37191e 0x5c4458889112e 0x2c2e68006805f) (w 0xbe010802f0012 0xbc01380190361 0x4341dd4035802e 0x153c24984d118fa))))) (q (q (q (q (w 0x193455b8161054e 0xd4005800900b6 0x59a017c02f00b2 0xd600488670016) (w 0x219c01a86f910d9 0x24432885d10ae 0xe600589c2806b 0x21b400c88eb0f1d)) (q (w 0x217401a85870072 0x5c017885f10ca 0x2c0198008802f 0x349c736402f802e) (w 0x1a7c04887c9004a 0x24400802f100e 0x5c3ff87f90fe2 0x1fdc6938004805f))) (q (q (w 0x1f2400c8789004a 0xbc3318807107e 0x1fe43f8800b0fce 0x26f4002c0170ffe) (w 0x5c2e68ef6802f 0x2bda00bc009000a 0x217c43588671aae 0x24002801710ae)) (q (w 0x2ea00cc027002f 0xe542ef84ff0b4a 0x1ca435387790842 0x9b453b40259216) (w 0x3a1c78683931912 0x1ca40128145009a 0x1a9c48586a10dca 0x48c41888e11d0a)))) (q (q (w 0x396a012c46f054e 0x11c423980250b2a 0x270434980970e7e 0x6406e8009137a) (w 0x2c13a8005002e 0xa200bc00b0aa6 0x11a404180a50966 0x2744386872909d2)) (w 0x141435386ab1216 0x2591c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589400),(1,9224241331100204285999),(2,9187487461689401786400),(3,16107061360),(4,1589294),(5,1589363),(6,76171181937655568623861894),(7,33),(8,139104932864194),(9,7140032174809002120975746350497824),(10,1589395),(11,67707926446127409996759071),(12,76472823105774208608895007),(13,12953559221),(14,1974466),(15,131406875025522),(16,139104932987074),(17,136904298946754),(18,26218495851115416745122178464698761675280583163918),(21,15033966698),(22,623997346814016412033836171378),(24,76171514132207021149667484),(27,614090803299375781617972142112),(29,14832844914),(30,9187564039926638461042),(31,9298276030116714266738),(33,873796743262683250),(34,14698111115),(35,8855301933930013311040),(42,53174231592875127488117459551338749984),(43,68006025366399825278640142),(46,19647110820264355939172366),(49,309519165923789312967598931985),(52,123709756555418),(55,10671579275),(60,648596970684858415),(64,10537361547),(70,12953559197),(73,10537361555),(77,137451571396778),(87,137451571331226),(110,2056306),(113,16643448862),(118,16980123837),(133,770201857675075631),(139,75264487577453144441036847),(141,14698045487),(154,10671562899),(158,123709823869042),(163,1139516821013364889),(171,1126006022064193709),(175,1974386),(182,139101174317210),(188,136902150955161),(192,12953428113),(196,10671595673),(199,75565907317072962985902236),(210,8855450544467687686175),(250,16711688373),(254,124804368777350),(259,873791246241448070),(308,14094114951),(314,14698569842),(496,94018043199622),(549,139103321997457),(671,1253511),(692,1589829498441433102),(761,134704335839346),(817,16980516978),(829,10671571097),(845,12987070839973862924320),(862,16980385949),(888,13577884607723579703350),(906,619036216079640157029186928654),(909,10671562894),(945,14698070130),(951,123708078432370),(1031,80273610948662),(1053,2031722),(1105,15101083762),(1135,131956428898385),(1141,4612167956919937654801),(1153,1121528813467312242),(1170,120407999996018),(1173,1072086299564918101250582765585),(1180,15101280370),(1208,2892097),(1224,1139548159443738797),(1237,16644292638),(1246,16644571200),(1248,16644833376),(1259,136902151151730),(1303,136901345615986),(1315,15100788766),(1332,648548036309671951),(1423,1171591),(1429,675590527747964942),(1444,16711491737),(1476,37783396411922745173442592),(1560,106114214731921),(1561,106115490029721),(1598,86871082655759),(1601,87421443252359),(1602,1080969473349263407),(1609,195),(1623,37783101309053011197304846),(1624,864790096045736000),(1735,124806650757288),(1749,16711688361),(1836,86865042857999),(1837,1288055334098952214),(1857,16644784218),(1858,16913465468),(1872,19647073926784454924427278),(1928,136902151053457),(1932,32342160285446053338234894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574642 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x9472d810d1655 0x4ac00480970866 0x3a1428286250002 0x144e0883b1d06) (w 0x203a012c019002e 0x69c03a81010a7e 0x3c643c781450352 0x40048e5911d6)) (q (w 0x2174005803b0a0a 0x2e241be83930f9e 0x21ac436885d0a0a 0x9442b885f10ca) (w 0x26ac0028019002e 0x4f2002c00f000a 0x5e00285150016 0x1f4c444808b00ad))) (q (q (w 0x112c004888f0f26 0x6600b80050d7a 0x198c63e8c851d41 0x14225800b0012) (w 0x198c37840258032 0x5343b2805d0c66 0x21ac42e82b11256 0x21843c78a690f9e)) (q (w 0x5c00c8025101a 0x112c00580090022 0x26aa00bc0050d7a 0x4600280170022) (w 0x1dba00bc0230009 0x32ba00cc0050016 0x643c98c850116 0x222465889031122)))) (q (q (q (w 0x44004888f112e 0x45a4800b145e 0x2172011c017000a 0xf46428ea1034a) (w 0x2463e803b0a96 0x8c00c80050016 0x1140fe4017802e 0xfc29f801500d2)) (q (w 0x4400280010016 0x24e40024011802e 0x14523800b0022 0x4843b14005801e) (w 0x4600280010016 0x1e4c6418135008d 0x224444b888900c6 0x4004888b111e))) (q (q (w 0x25c402a4015800a 0x6fc00680990026 0x4840c4853f0e36 0x4d401080150012) (w 0x3600880050002 0x38c01b4011937a 0x6bc0058009000e 0x57c008800d000a)) (q (w 0x228a002c00f0016 0x26a002c0050016 0x2c06e83e10086 0x114492816c801b) (w 0x32008c0050016 0x46c13a801104d2 0x2c07680010012 0x26440a3400d800a))))) (q (q (q (q (w 0x400580dd07b6 0x3401d800501da 0x7c018400d8016 0x2c06e81790ce6) (w 0x4600680050002 0x30c40c080031b1d 0x1400580dd0012 0x34008803f0002)) (q (w 0x1c544e040038016 0xfc13481fd008a 0x406e800f04ea 0x2463e811b001a) (w 0x2c0af800311be 0x6c61940038022 0x7d40c0818e8023 0x2c06e81791e22))) (q (q (w 0x63a009c001000a 0x37461881810022 0xc00080050016 0x2bc08581a88023) (w 0x23400580dd0012 0x14fc0164015800a 0xec00a80810126 0x4c005800101ba)) (q (w 0x46008800d0006 0x63c26685f302ad 0x19044eb8dab0ade 0x37433981790c8a) (w 0x400283550016 0x3a0c2b4869a8027 0x2c00389c11d0a 0x140158003001a)))) (q (q (w 0x4446f800918fa 0x2c0af80030026 0x45c0164003801e 0x1c6c33d8067040e) (w 0x4d400580dd0012 0x3400280011906 0x2c7c03c40058006 0x14004867b00de)) (q (w 0x7400180010e36 0x649800b1146 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3977,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z887 18),(R u98 Z1740 98),(R Z2961 u123 123)⟩,⟨⟨Z289,Z4062,Z289,Z289⟩,(R u82 Z1115 82),Z2052,Z3325⟩,⟨Z486,Z1288,Z2330,Z3644⟩,⟨Z665,Z1502,Z2647,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u115 Z950 115),(R u98 Z1828 98),Z3017⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,(R Z1179 u95 95),(R u107 Z2093 107),Z3452⟩,⟨(R u107 Z545 107),(R u82 Z1331 82),Z2365,Z3738⟩,⟨Z717,Z1530,(R (R Z2724 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z1905,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z391,Z4130,Z391,Z391⟩,Z1202,(R u98 Z2151 98),Z3524⟩,⟨(R (R Z616 u80 80) u108 108),Z1404,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1550,(R Z2802 u117 117),Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4042 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1072 u117 117),(R u98 Z1950 98),Z3221⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,(R Z2247 u43 43),Z3604⟩,⟨Z645,Z1447,(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),Z2912,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3981,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),(R (R Z1770 u43 43) u51 51),Z2966⟩,⟨⟨(R u39 Z307 39),Z4069,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1126,Z2056,Z3337⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),Z2339,Z3680⟩,⟨Z669,Z1507,(R u115 Z2679 115),Z3897⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨(R Z349 u103 103),Z4096,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1184,(R u107 Z2103 107),Z3463⟩,⟨(R Z559 u91 91),(R u59 Z1345 59),Z2370,Z3758⟩,⟨(R Z721 u80 80),Z1535,Z2756,Z3918⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,Z1023,(R u34 Z1917 34),(R u127 Z3153 127)⟩,⟨⟨(R Z400 u80 80),Z4134,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1213,(R Z2166 u108 108),Z3540⟩,⟨Z620,Z1418,(R Z2461 u64 64),Z3801⟩,⟨Z779,Z1617,(R u127 (R u115 Z2850 115) 127),Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4047 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3225 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4158 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z795,(R u98 (R u65 Z1689 65) 98),Z2922,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z909 82),(R u34 Z1800 34),Z2994⟩,⟨⟨(R u39 Z315 39),Z4075,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1153 u31 31) u55 55),(R Z2060 u103 103),Z3352⟩,⟨Z517,Z1311,Z2356,Z3688⟩,⟨Z695,Z1515,(R u115 Z2683 115),Z3902⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),(R u39 Z1855 39),(R u59 Z3079 59)⟩,⟨⟨Z369,Z4100,Z369,Z369⟩,Z1190,Z2117,Z3488⟩,⟨Z588,(R u59 Z1357 59),Z2376,Z3763⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,Z2768,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4032,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1039,(R u98 Z1936 98),(R u127 Z3166 127)⟩,⟨⟨(R Z405 u80 80),Z4139,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1217,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3568⟩,⟨Z627,Z1437,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3809⟩,⟨Z783,(R (R Z1629 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4051,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R u39 Z2013 39),(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,Z2307,Z3620⟩,⟨Z654,Z1493,(R u115 Z2630 115),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),Z2944,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z3003⟩,⟨⟨Z328,Z4083,Z328,Z328⟩,Z1161,Z2070,Z3424⟩,⟨(R Z536 u43 43),(R u82 Z1323 82),Z2361,Z3706⟩,⟨Z707,Z1525,Z2707,Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4017 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z1887,Z3091⟩,⟨⟨Z382,Z4125,Z382,Z382⟩,Z1197,(R u34 Z2131 34),Z3496⟩,⟨Z605,Z1395,Z2380,Z3771⟩,⟨Z761,Z1546,Z2795,Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4036 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1052,(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,Z2236,Z3591⟩,⟨Z632,(R Z1441 u91 91),(R Z2539 u117 117),Z3826⟩,⟨Z787,(R (R Z1654 u95 95) u128 128),(R Z2907 u128 128),Z3952⟩⟩,⟨⟨⟨Z281,Z4057,Z281,Z281⟩,(R u82 Z1108 82),(R u39 Z2021 39),Z3319⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1268,(R Z2325 u111 111),Z3637⟩,⟨Z659,(R Z1497 u95 95),(R (R u115 Z2642 115) u123 123),Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2955,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3978,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),(R u98 Z1742 98),(R Z2962 u123 123)⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,(R u82 Z1119 82),Z2053,Z3327⟩,⟨Z491,(R u18 Z1290 18),Z2331,Z3651⟩,⟨Z666,Z1503,Z2665,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4004,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u115 Z962 115),(R u98 Z1829 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z340,(R Z4093 u117 117),Z340,Z340⟩,(R Z1180 u95 95),(R u107 Z2094 107),Z3458⟩,⟨(R u107 Z547 107),(R u82 Z1332 82),Z2367,Z3739⟩,⟨(R Z718 u80 80),Z1532,(R (R Z2726 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4024,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1010 82),(R u34 Z1906 34),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z392,Z4131,Z392,Z392⟩,Z1210,(R u98 Z2152 98),Z3525⟩,⟨(R (R Z617 u80 80) u108 108),Z1406,(R (R Z2458 u47 47) u64 64),Z3797⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1551,(R Z2804 u117 117),Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4043 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1074 u117 117),Z1955,Z3222⟩,⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,Z2276,Z3613⟩,⟨Z646,Z1455,(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),(R u59 Z2914 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3982,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),(R u115 (R u107 Z1780 107) 115),Z2978⟩,⟨⟨Z308,Z4070,Z308,Z308⟩,Z1129,Z2057,Z3339⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),Z2341,Z3682⟩,⟨Z670,Z1509,(R u115 Z2680 115),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R Z1850 u108 108),Z3071⟩,⟨⟨(R Z350 u103 103),Z4097,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1186,(R u107 Z2106 107),Z3464⟩,⟨Z565,(R u59 Z1350 59),Z2371,Z3759⟩,⟨Z722,Z1536,Z2761,Z3919⟩⟩,⟨⟨⟨Z176,(R Z4029 u117 117),Z176,Z176⟩,Z1027,(R u34 Z1918 34),(R u127 Z3154 127)⟩,⟨⟨(R Z401 u80 80),(R Z4136 u117 117),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1214,(R u107 Z2211 107),Z3542⟩,⟨Z621,Z1432,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3803⟩,⟨Z780,Z1620,Z2859,Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4048 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1087 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3226 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4159 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),(R u115 Z2621 115),Z3852⟩,⟨Z796,(R u98 (R u65 Z1692 65) 98),(R u59 Z2927 59),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),(R u34 Z1801 34),Z2995⟩,⟨⟨(R u39 Z318 39),Z4076,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1154 u31 31) u55 55),(R Z2061 u103 103),Z3359⟩,⟨Z518,(R u82 Z1316 82),Z2357,Z3697⟩,⟨Z702,Z1516,Z2690,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),(R u39 Z1866 39),(R u59 Z3080 59)⟩,⟨⟨Z377,Z4101,Z377,Z377⟩,Z1191,(R u34 Z2119 34),Z3489⟩,⟨Z593,(R u59 Z1361 59),Z2377,Z3764⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,Z2778,Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4033,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u98 Z1937 98),(R Z3175 u117 117)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,Z1218,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3572⟩,⟨Z628,Z1438,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3813⟩,⟨Z784,(R (R Z1630 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3946⟩⟩,⟨⟨⟨Z244,Z4052,Z244,Z244⟩,(R u18 Z1095 18),(R u39 Z2016 39),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,Z2309,Z3632⟩,⟨Z656,(R Z1494 u95 95),(R u115 Z2632 115),Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2946,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u34 Z1813 34),Z3004⟩,⟨⟨Z329,Z4084,Z329,Z329⟩,(R Z1176 u95 95),Z2083,Z3434⟩,⟨Z539,(R u82 Z1325 82),Z2362,Z3726⟩,⟨Z714,Z1527,Z2710,Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R (R Z1899 u103 103) u117 117),Z3112⟩,⟨⟨Z385,Z4126,Z385,Z385⟩,Z1199,(R u34 Z2132 34),Z3498⟩,⟨(R Z612 u80 80),Z1399,Z2381,Z3773⟩,⟨(R (R Z771 u80 80) u95 95),Z1547,Z2799,Z3931⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4037 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R u98 Z1944 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1225,Z2240,Z3594⟩,⟨Z633,(R Z1443 u91 91),(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z788,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2909 u128 128),Z3954⟩⟩,⟨⟨⟨Z282,Z4058,Z282,Z282⟩,(R u82 Z1109 82),Z2028,Z3320⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,Z1280,(R Z2326 u111 111),Z3639⟩,⟨Z660,(R Z1499 u95 95),(R (R u115 Z2644 115) u123 123),Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2958,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3979,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),(R Z2964 u123 123)⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,(R u82 Z1120 82),Z2054,Z3328⟩,⟨Z497,(R u18 Z1293 18),Z2332,Z3661⟩,⟨Z667,Z1504,(R Z2671 u51 51),Z3895⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4007 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z964 u91 91),(R u98 Z1837 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z343,(R Z4094 u117 117),Z343,Z343⟩,(R Z1181 u95 95),Z2096,Z3460⟩,⟨(R u107 Z551 107),(R u82 Z1334 82),Z2368,Z3741⟩,⟨(R Z719 u80 80),Z1533,Z2753,Z3916⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4025,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1011 82),(R u34 Z1910 34),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z395,Z4132,Z395,Z395⟩,Z1211,(R u98 Z2160 98),Z3536⟩,⟨Z618,Z1411,(R (R Z2459 u47 47) u64 64),Z3799⟩,⟨(R (R Z776 u95 95) u111 111),Z1552,(R u127 (R u115 Z2837 115) 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4045 u91 91) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,(R u39 Z1962 39),Z3223⟩,⟨⟨Z429,Z4151,Z429,Z429⟩,Z1231,Z2283,Z3614⟩,⟨Z647,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),(R u59 Z2915 59),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3983 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),(R u107 Z1781 107),Z2989⟩,⟨⟨(R u39 Z309 39),Z4072,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1132,(R Z2058 u103 103),Z3341⟩,⟨Z512,(R u18 Z1305 18),Z2343,Z3684⟩,⟨Z671,Z1510,(R u115 Z2681 115),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z1852,(R u59 Z3074 59)⟩,⟨⟨(R Z351 u103 103),Z4098,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1187,Z2109,Z3465⟩,⟨Z575,(R u59 Z1351 59),Z2374,Z3761⟩,⟨(R Z723 u80 80),Z1538,Z2762,Z3921⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,Z1032,(R u34 Z1922 34),(R u127 Z3162 127)⟩,⟨⟨(R Z403 u80 80),Z4137,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1215,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3543⟩,⟨Z622,Z1433,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3806⟩,⟨Z781,(R Z1627 u31 31),Z2875,Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4049 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1088 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3227 u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4160 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1242,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z652,Z1478,(R u115 Z2623 115),Z3854⟩,⟨Z797,(R u98 (R u65 Z1694 65) 98),(R u59 Z2928 59),(R Z3964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3987,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),(R u34 Z1802 34),Z2997⟩,⟨⟨(R u39 Z319 39),Z4077,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1155 u31 31) u55 55),(R Z2062 u103 103),Z3395⟩,⟨Z524,(R u82 Z1319 82),Z2358,Z3703⟩,⟨Z703,Z1519,Z2691,Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u39 Z1867 39),(R u59 Z3081 59)⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,Z1192,(R u34 Z2125 34),Z3493⟩,⟨Z594,(R Z1362 u31 31),Z2378,Z3765⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,Z2793,Z3925⟩⟩,⟨⟨⟨Z194,(R Z4034 u91 91),Z194,Z194⟩,Z1044,(R u98 Z1938 98),Z3177⟩,⟨⟨(R u1 Z408 1),(R Z4143 u117 117),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3582⟩,⟨Z630,Z1439,Z2488,Z3816⟩,⟨Z785,(R (R Z1631 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R u82 Z1103 82),(R u39 Z2019 39),Z3317⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,(R Z2323 u111 111),Z3633⟩,⟨Z657,(R Z1495 u95 95),(R u115 Z2636 115),Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1730 98),Z2947,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3998,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z922,(R u34 Z1814 34),Z3007⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,(R Z1177 u95 95),(R Z2088 u43 43),Z3439⟩,⟨(R u107 Z542 107),(R u82 Z1328 82),Z2363,Z3733⟩,⟨Z715,Z1528,(R (R Z2721 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R (R Z1901 u103 103) u117 117),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z386,(R Z4128 u117 117),Z386,Z386⟩,Z1200,(R u34 Z2137 34),Z3500⟩,⟨(R (R Z613 u80 80) u108 108),Z1400,Z2435,Z3774⟩,⟨(R (R Z772 u80 80) u111 111),Z1548,(R Z2800 u117 117),Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4040 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1226,Z2241,Z3595⟩,⟨Z634,(R Z1444 u91 91),(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨Z789,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2910 u128 128),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z4060 u117 117),Z287,Z287⟩,(R u82 Z1113 82),Z2031,Z3321⟩,⟨Z460,(R Z1282 u91 91),(R Z2328 u111 111),Z3641⟩,⟨Z663,Z1500,(R (R u115 Z2645 115) u123 123),Z3877⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),(R Z2959 u123 123),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3980,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z901 82),Z1746,Z2965⟩,⟨⟨Z305,Z4066,Z305,Z305⟩,(R u82 Z1121 82),Z2055,Z3335⟩,⟨Z498,(R u18 Z1299 18),Z2333,Z3665⟩,⟨Z668,Z1506,(R u115 Z2678 115),Z3896⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4008 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1838 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z348 u103 103),Z4095,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1182,(R u107 Z2102 107),Z3462⟩,⟨(R u107 Z556 107),Z1337,Z2369,Z3756⟩,⟨(R Z720 u80 80),Z1534,Z2755,Z3917⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,(R u82 Z1012 82),(R u34 Z1911 34),(R u127 Z3151 127)⟩,⟨⟨Z398,Z4133,Z398,Z398⟩,Z1212,(R u98 Z2161 98),Z3538⟩,⟨Z619,Z1413,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z778,Z1606,(R u127 Z2841 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4046 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3224 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1234,Z2285,Z3615⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z794,(R u34 (R u1 Z1669 1) 34),(R u59 Z2916 59),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R u115 (R u107 Z1792 107) 115),Z2992⟩,⟨⟨(R u39 Z310 39),(R Z4074 u117 117),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1151 u31 31) u55 55),(R Z2059 u103 103),Z3343⟩,⟨Z513,(R u18 Z1306 18),Z2345,Z3686⟩,⟨Z694,Z1513,(R u115 Z2682 115),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z113,Z4012,Z113,Z113⟩,(R u18 Z981 18),(R u39 Z1854 39),(R u59 Z3075 59)⟩,⟨⟨Z353,Z4099,Z353,Z353⟩,Z1189,Z2115,Z3467⟩,⟨Z586,(R u59 Z1356 59),Z2375,Z3762⟩,⟨Z724,Z1539,Z2767,Z3922⟩⟩,⟨⟨⟨Z185,Z4031,Z185,Z185⟩,Z1038,(R u98 Z1932 98),(R u127 Z3163 127)⟩,⟨⟨(R Z404 u80 80),Z4138,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1216,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3553⟩,⟨Z625,Z1436,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3808⟩,⟨Z782,(R (R Z1628 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),Z2011,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4161 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z653,Z1482,(R u115 Z2626 115),Z3857⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),Z2943,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3988,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z914 82),(R u34 Z1810 34),Z2998⟩,⟨⟨(R u39 Z320 39),Z4078,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1156,Z2064,Z3405⟩,⟨Z529,(R u82 Z1322 82),Z2359,Z3704⟩,⟨Z704,Z1520,Z2699,Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1877,Z3085⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,Z1196,(R u34 Z2128 34),Z3495⟩,⟨Z599,Z1394,Z2379,Z3767⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,Z2794,Z3927⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4035 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4144 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,Z2235,Z3589⟩,⟨Z631,Z1440,(R Z2512 u51 51),Z3823⟩,⟨Z786,(R (R Z1653 u80 80) u95 95),(R Z2906 u128 128),Z3951⟩⟩,⟨⟨⟨Z276,Z4056,Z276,Z276⟩,(R u82 Z1107 82),(R u39 Z2020 39),Z3318⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1267,(R Z2324 u111 111),Z3635⟩,⟨Z658,(R Z1496 u95 95),(R (R u115 Z2641 115) u123 123),Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1731 98),Z2948,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R Z941 u51 51),(R u98 Z1826 98),Z3016⟩,⟨⟨Z332,Z4086,Z332,Z332⟩,Z1178,(R u107 Z2091 107),Z3445⟩,⟨Z543,(R u82 Z1329 82),Z2364,Z3735⟩,⟨Z716,Z1529,(R (R Z2722 u55 55) u61 61),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R (R Z1904 u103 103) u117 117),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z389,Z4129,Z389,Z389⟩,Z1201,(R u98 Z2148 98),Z3506⟩,⟨(R (R Z614 u80 80) u108 108),Z1401,Z2453,Z3793⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1549,(R Z2801 u117 117),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4041 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1071 u117 117),(R u98 Z1949 98),Z3209⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2242,Z3596⟩,⟨Z639,(R Z1445 u91 91),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z790,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2911 u128 128),Z3957⟩⟩,⟨⟨⟨Z288,Z4061,Z288,Z288⟩,(R u82 Z1114 82),Z2051,Z3323⟩,⟨Z462,(R Z1285 u91 91),Z2329,Z3642⟩,⟨Z664,Z1501,(R (R u115 Z2646 115) u123 123),Z3878⟩,⟨(R u18 Z886 18),(R u98 Z1739 98),(R Z2960 u123 123),(R Z3976 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
