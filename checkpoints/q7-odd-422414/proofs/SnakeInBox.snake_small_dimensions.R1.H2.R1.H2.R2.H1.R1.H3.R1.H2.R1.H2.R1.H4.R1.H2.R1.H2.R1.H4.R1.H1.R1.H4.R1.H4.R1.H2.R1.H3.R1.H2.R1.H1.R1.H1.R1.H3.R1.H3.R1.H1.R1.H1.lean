import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2487139 : Store4 := (node (node (node (node (node (lf 548875) (lf 12684992653) (lf 12765570287955624935450) (lf 3342675)) (node (lf 1187857) (lf 8120639513) (lf 127008828350631) (lf 85771570872336)) (node (lf 85232590957988797898440714) (lf 14027399367) (lf 134706483585203) (lf 12215148598)) (node (lf 88521223381137) (lf 132506252353743) (lf 3383707) (lf 136353267253326))) (node (node (lf 10134610055) (lf 63225878470707) (lf 68725987057749) (lf 3359079)) (node (lf 10403111059) (lf 4094124061) (lf 132506789404841) (lf 86871619387416)) (node (lf 8043618172539944263818) (lf 99740291179273090748661770) (lf 139104664576213) (lf 16107044899)) (node (lf 1482921) (lf 14295916691) (lf 3326245) (lf 138553498501216))) (node (node (lf 11476787339) (lf 7852204085) (lf 6510338127) (lf 3375473)) (node (lf 30238247673875) (lf 1135011022429847708) (lf 1941613) (lf 86871887822876)) (node (lf 10805829787) (lf 44535523139599) (lf 14020102025498287898684) (lf 131953610063926)) (node (lf 1035920284480454790) (lf 1810645) (lf 3473719) (lf 133057014022256))) (node (node (lf 43432789794827) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 10671546503) (lf 1745097) (lf 13577380161132188991568) (lf 10603487262)) (node (lf 2214846481) (lf 62127843434573) (lf 8657969249) (lf 14630469699)) (node (lf 3959775243) (lf 1646745) (lf 3522881) (lf 3959775243)))) (node (node (node (lf 1204359) (lf 20267221030) (lf 121510733373595) (lf 3539291)) (node (lf 6493974569610265067656) (lf 33539064487963) (lf 127558852591782) (lf 102264245534736)) (node (lf 102814874558611) (lf 1712329) (lf 1099011914909499570) (lf 1335363)) (node (lf 1335331) (lf 132505178546321) (lf 3244315) (lf 126458467762266))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 139103322218715) (lf 3506535)) (node (lf 14161240211) (lf 8389107765) (lf 1117024664621220008) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 129207314768011) (lf 1117027414004367540) (lf 16643981347)) (node (lf 3691323431) (lf 14698569875) (lf 3309867) (lf 16241279077))) (node (node (lf 13624500363) (lf 12685090997) (lf 6375989279) (lf 3482023)) (node (lf 30238650327047) (lf 12483739806) (lf 68727060930605) (lf 102265050841116)) (node (lf 10671579287) (lf 12322848423038629232654) (lf 139104597278908) (lf 12482797626)) (node (lf 11879653543) (lf 1728711) (lf 3391803) (lf 138554706460786))) (node (node (lf 5301723143) (lf 828762948696850582) (lf 133056612294818) (lf 3375485)) (node (lf 6789122479188201341064) (lf 13893181639) (lf 132506990739664) (lf 10603749406)) (node (lf 53328528777241) (lf 53331750412305) (lf 3187075) (lf 15704342595)) (node (lf 837764100167843978) (lf 16711852185) (lf 3342661) (lf 837764100167843978)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 120960977617050) (lf 3440993)) (node (lf 7674638256168252850312) (lf 1414163272303001626) (lf 62129454243913) (lf 123154966773776)) (node (lf 120409073885339) (lf 1646729) (lf 66528306159701) (lf 14631067738)) (node (lf 811043) (lf 1080987069898621072) (lf 3440927) (lf 136354072559706))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 139103053766813) (lf 3391851)) (node (lf 86321931657363) (lf 95509714816837451367415836) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 128657491845258) (lf 13872528070710125199416) (lf 102266795671606)) (node (lf 6912663591) (lf 1744981) (lf 3457327) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 16443154581) (lf 12987084341976450695200) (lf 3424627)) (node (lf 10268893331) (lf 175930450870304) (lf 139104396091627) (lf 123155772080156)) (node (lf 1318945) (lf 113813078204559) (lf 25636634718) (lf 12483076154)) (node (lf 11879653513) (lf 14094483606) (lf 3277117) (lf 11879653513))) (node (node (lf 113809185431691) (lf 3825655833) (lf 958565) (lf 3359103)) (node (lf 50029859676187) (lf 15503843527) (lf 1085497268139327664) (lf 10604027934)) (node (lf 2214797329) (lf 62128917192777) (lf 3285391) (lf 16912449603)) (node (lf 4094009387) (lf 16711753881) (lf 3342667) (lf 4094009387)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 53332555817045) (lf 3539297)) (node (lf 5570224147) (lf 846779546229620890) (lf 66528037642281) (lf 133050571571216)) (node (lf 120409073868947) (lf 58829979639883) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 1859747) (lf 12470404363979179180050) (lf 3178789) (lf 128657893703776))) (node (node (lf 2885804043) (lf 8929061900174174208146) (lf 1135030266232520916) (lf 3244397)) (node (lf 117108525703317) (lf 139100905906333) (lf 129758144512202) (lf 131951596797976)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 2072701) (lf 123157516910646)) (node (lf 127005875314855) (lf 1745107) (lf 3326259) (lf 131957099724906))) (node (node (lf 2080514063) (lf 31339772796951) (lf 123709823778976) (lf 3342709)) (node (lf 10268893319) (lf 680003) (lf 131957302050988) (lf 131951865233436)) (node (lf 53328528793629) (lf 114363102445710) (lf 1056893) (lf 133053390143546)) (node (lf 1400875) (lf 1843401) (lf 3408193) (lf 1400875))) (node (node (lf 113810124955787) (lf 3825639449) (lf 1612345848116297766) (lf 3473791)) (node (lf 32437673615371) (lf 1035941177416278150) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 88521357631641) (lf 101553901283135817486237712) (lf 3449251) (lf 126457662455886)) (node (lf 12684992683) (lf 51133398212635) (lf 3539279) (lf 12684992683))))) (node (node (node (node (lf 548883) (lf 15906349229) (lf 12765570287405265141786) (lf 3359067)) (node (lf 44532435656719) (lf 66524279021593) (lf 127558852821190) (lf 86871082516496)) (node (lf 87421711769747) (lf 1646791) (lf 134156727894226) (lf 12482723875)) (node (lf 123705863938193) (lf 132505178595473) (lf 3162383) (lf 138552290541646))) (node (node (lf 11208351879) (lf 63225610002451) (lf 68725987057741) (lf 3408231)) (node (lf 12013723795) (lf 8389107771) (lf 136905372803273) (lf 10200834072)) (node (lf 8043618171440365453450) (lf 129207314800843) (lf 139104664576181) (lf 16107462768)) (node (lf 1482925) (lf 133605361361107) (lf 3162407) (lf 15435874405))) (node (node (lf 13624270987) (lf 7852236853) (lf 6510338079) (lf 3408241)) (node (lf 17044108140551) (lf 1532087) (lf 68727060930667) (lf 10469269532)) (node (lf 10805829783) (lf 12322848423588720623686) (lf 139104127525053) (lf 133053121708086)) (node (lf 1384489) (lf 2007253) (lf 3506487) (lf 136355548954736))) (node (node (lf 5301723147) (lf 1396146124410372118) (lf 133606435250403) (lf 3539321)) (node (lf 12282224791) (lf 1736904) (lf 1657395039200706664) (lf 10940039198)) (node (lf 53328528793617) (lf 53331750412361) (lf 1056881) (lf 15033172035)) (node (lf 7181131819) (lf 2039961) (lf 3547567) (lf 7181131819)))) (node (node (node (lf 1335431) (lf 20267221006) (lf 120410684874907) (lf 3318163)) (node (lf 7674566190327676371080) (lf 33539064422427) (lf 127008761233574) (lf 9664225296)) (node (lf 120407060603027) (lf 15638077641) (lf 133605831098546) (lf 13825064995)) (node (lf 319523) (lf 132506252353681) (lf 3391773) (lf 128657491050586))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 123709890977949) (lf 3539303)) (node (lf 14161436819) (lf 4094009373) (lf 1925227) (lf 10201096216)) (node (lf 8117288054694580748428) (lf 128657491869899) (lf 1135043461982617780) (lf 16644333688)) (node (lf 6912548903) (lf 16309182611) (lf 3359023) (lf 16643981413))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 1843297) (lf 3506545)) (node (lf 10256632912558071889926) (lf 4094107681) (lf 110016382146554406048989228) (lf 10469531676)) (node (lf 10671579279) (lf 114912858300615) (lf 139104060407996) (lf 113262180548666)) (node (lf 11342766217) (lf 1728663) (lf 3440955) (lf 138555109113976))) (node (node (lf 5301854223) (lf 1515577) (lf 827491) (lf 3391869)) (node (lf 1269787) (lf 127007486189767) (lf 132506990739632) (lf 113260301500446)) (node (lf 2214830097) (lf 62127843434513) (lf 3195139) (lf 16107044931)) (node (lf 1053944578930204834) (lf 16711950537) (lf 3342663) (lf 1053944578930204834)))) (node (node (node (lf 89070240874630) (lf 132503030800529) (lf 120960977551514) (lf 3473761)) (node (lf 1204243) (lf 1414163272302936090) (lf 62129454243881) (lf 126453501706256)) (node (lf 120407194820755) (lf 15638012041) (lf 66528306159669) (lf 15033172003)) (node (lf 1368227) (lf 1728595) (lf 3473695) (lf 138553095848026))) (node (node (lf 110511187435657) (lf 6863008549520194945170) (lf 139103322218709) (lf 3457387)) (node (lf 99516339626131) (lf 139100906021037) (lf 1630362445917274154) (lf 10201374744)) (node (lf 1302559) (lf 5436448843) (lf 1693423836756607032) (lf 12214362166)) (node (lf 6912532487) (lf 6241820755) (lf 3522863) (lf 133056342933606))) (node (node (lf 94567664820362) (lf 9002857885867424759956) (lf 106390194929471084095471648) (lf 3539315)) (node (lf 87421443301511) (lf 175930450837536) (lf 132507057873069) (lf 10469810204)) (node (lf 18144022470681) (lf 114363102478534) (lf 8658067577) (lf 126456320278586)) (node (lf 15637815465) (lf 1843413) (lf 3309885) (lf 15637815465))) (node (node (lf 87420906365063) (lf 8120639543) (lf 1892455) (lf 3383707)) (node (lf 50031738724379) (lf 13893165191) (lf 1990771) (lf 126454441230366)) (node (lf 53328528744465) (lf 53331750363153) (lf 3293443) (lf 119860592590926)) (node (lf 7315234859) (lf 1117015867118911640) (lf 3359055) (lf 7315234859)))) (node (node (node (lf 4764852231) (lf 63225610018867) (lf 53332555817037) (lf 3162467)) (node (lf 3422773267) (lf 1548349) (lf 108807751488355205353373736) (lf 136349106503696)) (node (lf 120409073868939) (lf 50033081278475) (lf 112434676543674628493180980) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 12470512450370236071954) (lf 3227941) (lf 131956428636256))) (node (node (lf 2885902347) (lf 4094074931) (lf 1008927827197329564) (lf 3309933)) (node (lf 954862087250813074) (lf 851282596235411612) (lf 129758144512170) (lf 133051108442136)) (node (lf 10551960966121102983182) (lf 7315529805) (lf 68726792364093) (lf 12214640694)) (node (lf 127005875298439) (lf 14832804051) (lf 3359031) (lf 133056611369066))) (node (node (lf 43432789811215) (lf 31339772698647) (lf 1859683) (lf 3252619)) (node (lf 12282175639) (lf 811075) (lf 138554371817644) (lf 133051376877596)) (node (lf 18144022437905) (lf 113813011087502) (lf 8658034801) (lf 136351925076026)) (node (lf 3959791659) (lf 2040033) (lf 3440961) (lf 3959791659))) (node (node (lf 113810124955783) (lf 8120639541) (lf 1612345848116068390) (lf 3506559)) (node (lf 50029859659787) (lf 5436416071) (lf 1666395641519816754) (lf 136350046027806)) (node (lf 88521357631633) (lf 123709085573321) (lf 3482023) (lf 128656685744206)) (node (lf 15906218155) (lf 50033349713947) (lf 3178833) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 121510733439179) (lf 3391835)) (node (lf 97316511015053) (lf 1531963) (lf 127558852821158) (lf 10939924496)) (node (lf 87421711769739) (lf 15638012103) (lf 134156727894194) (lf 12483584058)) (node (lf 123705863905425) (lf 132506252353737) (lf 3211543) (lf 123159932829786))) (node (node (lf 13355835527) (lf 63225878437907) (lf 68725987057693) (lf 3424615)) (node (lf 14161207443) (lf 33539064504349) (lf 132506789159081) (lf 10939990040)) (node (lf 8043618172539877081226) (lf 120410416439435) (lf 139104933028053) (lf 16241279011)) (node (lf 98967590600866) (lf 120410819158163) (lf 3211559) (lf 15704342629))) (node (node (lf 11476885643) (lf 12685058227) (lf 6376087631) (lf 3441009)) (node (lf 30238650343447) (lf 1532063) (lf 62129722712109) (lf 10940022812)) (node (lf 10805829775) (lf 12322848423588720623630) (lf 139104597410012) (lf 136351656640566)) (node (lf 3825541159) (lf 1745045) (lf 3522871) (lf 138554572243056))) (node (node (lf 2080497671) (lf 12282388631) (lf 128658297348258) (lf 3187075)) (node (lf 12282159239) (lf 1630279) (lf 1657395039200706640) (lf 100066161770526)) (node (lf 6509830175) (lf 62127843434569) (lf 1056865) (lf 827459)) (node (lf 58827831861259) (lf 16711950549) (lf 3178821) (lf 58827831861259)))) (node (node (node (lf 1204363) (lf 20267188238) (lf 120960977617098) (lf 3375457)) (node (lf 7674638247921714299016) (lf 32439015923739) (lf 1908841) (lf 113259361976336)) (node (lf 102814874558603) (lf 14027399305) (lf 2007157) (lf 13825761358)) (node (lf 352291) (lf 1080987069898670280) (lf 3359007) (lf 131956025983066))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 139103053766869) (lf 3342697)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 59930564976683) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 119860593516682) (lf 2039929) (lf 16912449571)) (node (lf 56628540153895) (lf 133605361344659) (lf 3408175) (lf 16912449637))) (node (node (lf 86321394720907) (lf 12685058197) (lf 53332555735073) (lf 3359091)) (node (lf 87421443301523) (lf 175930450870328) (lf 110016824868412175078228012) (lf 113260167282716)) (node (lf 10671546511) (lf 114912858300559) (lf 1139544861982818492) (lf 119859250413626)) (node (lf 15637749927) (lf 1630359) (lf 3473723) (lf 15637749927))) (node (node (lf 81605370651179753903570950) (lf 3825655861) (lf 860261) (lf 3416479)) (node (lf 17044376608787) (lf 15503794375) (lf 132506990543024) (lf 119857371365406)) (node (lf 53328528777233) (lf 62128917192781) (lf 3227907) (lf 16241279043)) (node (lf 1053936882281627786) (lf 15101141145) (lf 3162443) (lf 1053936882281627786)))) (node (node (node (lf 1105927) (lf 131953275011240) (lf 120410617757850) (lf 3490145)) (node (lf 1812127763) (lf 1414162721943142426) (lf 66527500755017) (lf 128652524994576)) (node (lf 120407194820747) (lf 1663051) (lf 68727597867093) (lf 15033720928)) (node (lf 1400995) (lf 63228026200147) (lf 3490079) (lf 15033213024))) (node (node (lf 900812294652502150) (lf 8929061901273753084066) (lf 139103322218653) (lf 3539307)) (node (lf 117108525670547) (lf 139100906021021) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 18144022421519) (lf 6241755211) (lf 1693423836756508728) (lf 113261912113206)) (node (lf 56628540137479) (lf 7852433491) (lf 3162419) (lf 136354877866086))) (node (node (lf 94568470126730) (lf 1499191) (lf 12987084341976450596896) (lf 3277173)) (node (lf 10671562903) (lf 581699) (lf 139104127639725) (lf 126454307012636)) (node (lf 18144022470673) (lf 936862535504150670) (lf 8658067569) (lf 128655343566906)) (node (lf 15637881001) (lf 2040021) (lf 3350935) (lf 15637881001))) (node (node (lf 113809185431687) (lf 66524279136297) (lf 56631493189671) (lf 3408255)) (node (lf 32437673615379) (lf 127007486173319) (lf 64329148555347) (lf 128653464518686)) (node (lf 6509830169) (lf 62127843385361) (lf 3326211) (lf 123159127523406)) (node (lf 7315365933) (lf 1794139) (lf 3457359) (lf 7315365933)))) (node (node (node (lf 2617434119) (lf 63225878454323) (lf 68725987057755) (lf 3309923)) (node (lf 5570453523) (lf 4094124085) (lf 136905372803303) (lf 138548129792016)) (node (lf 6862900449933387776138) (lf 58829174300683) (lf 112434676557187076642734132) (lf 15704342563)) (node (lf 1482915) (lf 14698586323) (lf 3260709) (lf 133055940280416))) (node (node (lf 10403029131) (lf 7852171315) (lf 1135030266232471708) (lf 3342701)) (node (lf 1237015) (lf 1135011022429913260) (lf 129758144315562) (lf 136349643374616)) (node (lf 10551960966121102950414) (lf 7315628109) (lf 14020102025498824900668) (lf 126456051843126)) (node (lf 819747502366670982) (lf 16443416787) (lf 3408183) (lf 136355146301546))) (node (node (lf 5301739535) (lf 1396146674501828646) (lf 63229100089443) (lf 3375481)) (node (lf 10671546515) (lf 696387) (lf 138554573168812) (lf 136349911810076)) (node (lf 2214846489) (lf 1712209) (lf 8658034785) (lf 138550948364346)) (node (lf 7181017131) (lf 1843353) (lf 3473729) (lf 7181017131))) (node (node (lf 711647915559436422) (lf 3825541145) (lf 1612345298024710182) (lf 3539327)) (node (lf 50031738740763) (lf 7047028807) (lf 1666395641519685682) (lf 138549069316126)) (node (lf 88521357598865) (lf 132505178595529) (lf 3514795) (lf 131955220676686)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 3162451) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 2886000655) (lf 121510733439131) (lf 3490139)) (node (lf 114908697059469) (lf 33539064487979) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 120407194837147) (lf 13490512009) (lf 134156727763122) (lf 548899)) (node (lf 1008894837821505688) (lf 123709085524113) (lf 3277079) (lf 14630559834))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 123709890978005) (lf 3457383)) (node (lf 12013756563) (lf 68723570860061) (lf 1117020816129196200) (lf 100065759117336)) (node (lf 1286173) (lf 129206509461643) (lf 1135043461982863540) (lf 16241680498)) (node (lf 1368103) (lf 16309248211) (lf 3162411) (lf 16107044965))) (node (node (lf 13624369291) (lf 16443154611) (lf 6376087583) (lf 3457393)) (node (lf 30238650327059) (lf 1499295) (lf 68727060930637) (lf 100066027552796)) (node (lf 87421577519247) (lf 12322848423588720590862) (lf 139104597409980) (lf 138550679928886)) (node (lf 7046897705) (lf 16443482325) (lf 3359035) (lf 136355683172466))) (node (node (lf 43432789794823) (lf 12282290327) (lf 133056343859362) (lf 3219847)) (node (lf 101715094446217) (lf 12027628456416746422278) (lf 1657395039200673872) (lf 102265185058846)) (node (lf 2214830105) (lf 62128917192783) (lf 3162371) (lf 15435874371)) (node (lf 90068884532266470469812234) (lf 15101239449) (lf 3293509) (lf 90068884532266470469812234)))) (node (node (node (lf 1335435) (lf 166029074677774) (lf 990912328639266970) (lf 3408225)) (node (lf 7674638256168252850316) (lf 1414163272303001642) (lf 66528037642343) (lf 119856431841296)) (node (lf 120407060603019) (lf 1908937) (lf 68727597867123) (lf 14630469667)) (node (lf 417827) (lf 1008921229322158224) (lf 3408159) (lf 133055537627226))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 121510733455517) (lf 3359083)) (node (lf 1220629) (lf 8389107741) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 128656686538890) (lf 1693423836756607080) (lf 16912769148)) (node (lf 3691307015) (lf 1089990970819895442) (lf 3440943) (lf 128658296356966))) (node (node (lf 95117487743115) (lf 16443220149) (lf 12987084341976450695248) (lf 3391859)) (node (lf 100615582834835) (lf 1441222253529727008) (lf 110016824881924623227781164) (lf 119857237147676)) (node (lf 720663361889681550) (lf 114912858267791) (lf 1056863) (lf 123157785346106)) (node (lf 12416589993) (lf 14161600663) (lf 3522875) (lf 12416589993))) (node (node (lf 87420906365067) (lf 3825655849) (lf 893029) (lf 3539325)) (node (lf 32437673631771) (lf 13490512007) (lf 132506722107568) (lf 123155906297886)) (node (lf 6509830173) (lf 62127843418129) (lf 3260675) (lf 16643981379)) (node (lf 1417261) (lf 16711950489) (lf 3244363) (lf 1417261)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 1810525) (lf 3514795)) (node (lf 3422740499) (lf 12550824091) (lf 66527500754985) (lf 131951059927056)) (node (lf 120409073901723) (lf 50033081294923) (lf 68727597867061) (lf 1335397)) (node (lf 1466531) (lf 63228026183699) (lf 3522847) (lf 126458870415456))) (node (node (lf 1138699) (lf 8929043885775664726162) (lf 139103053717661) (lf 3178861)) (node (lf 99516339658901) (lf 139100905971869) (lf 130307900334283) (lf 128653061865496)) (node (lf 17044242358287) (lf 7315497035) (lf 16712114409) (lf 119858981978166)) (node (lf 88859811120682653817520134) (lf 7852499029) (lf 3277107) (lf 138553901154406))) (node (node (lf 1171471) (lf 31339772796967) (lf 12987084341976316379168) (lf 3309941)) (node (lf 100615582834823) (lf 614467) (lf 139104396091565) (lf 128653330300956)) (node (lf 2214846493) (lf 114363102478478) (lf 8658067553) (lf 131953878499386)) (node (lf 15637749897) (lf 1745049) (lf 3375425) (lf 15637749897))) (node (node (lf 113810124972175) (lf 66524279136281) (lf 1612345848116297798) (lf 3441023)) (node (lf 50029859659795) (lf 15503777927) (lf 64329148424243) (lf 131951999451166)) (node (lf 6509830161) (lf 62128917192721) (lf 3350935) (lf 13825253454)) (node (lf 11879686315) (lf 51133398278219) (lf 3490127) (lf 11879686315)))) (node (node (node (lf 13355786375) (lf 32439284424723) (lf 53332555816989) (lf 3342691)) (node (lf 14161191059) (lf 4094124077) (lf 132506789404873) (lf 85772107743256)) (node (lf 8043618172539944263826) (lf 99739700883462732043010058) (lf 139104933028083) (lf 15704809578)) (node (lf 1417385) (lf 16309199059) (lf 3309861) (lf 136354475212896))) (node (node (lf 10403045515) (lf 4094107701) (lf 6510338139) (lf 3285391)) (node (lf 17044108140563) (lf 1135011022429913244) (lf 129207784521898) (lf 138548666662936)) (node (lf 10551960965571011592206) (lf 1695823) (lf 14020102025498824769596) (lf 128655075131446)) (node (lf 1035927981128999074) (lf 14295916693) (lf 3424567) (lf 138554169589866))) (node (node (lf 2080497675) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 12282159251) (lf 11953940565911115726914) (lf 1974385) (lf 138548935098396)) (node (lf 53328528793625) (lf 53331750412365) (lf 1056889) (lf 13825065027)) (node (lf 58827831877675) (lf 2040009) (lf 3506497) (lf 58827831877675))) (node (node (lf 927820697673220230) (lf 8120639529) (lf 128108608643271) (lf 83572547584016)) (node (lf 85231410240267290920763402) (lf 7047094345) (lf 1666395090623021106) (lf 12214255651)) (node (lf 123705863954577) (lf 114912858284177) (lf 3547567) (lf 133054732320846)) (node (lf 15906250925) (lf 12765570287955625000986) (lf 3277139) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a3e6c46f0999 0x11da3e7c3670882 0x11e23e8c2d505b6 0xb8a3e9c18b0322) (w 0xc041ab47d58612 0x19cc31047d786b6 0x1636339858c8fb3 0x19842d747db8bae)) (q (w 0x1e5c247879e8fbb 0x1f8633985d68fbf 0x5943f1c0fd0271 0x1e4437d875b087e) (w 0x17862bf85e08fcb 0x15f42ef47e785a6 0x197a3f4c59505a6 0x1fb62ed87eb8cc2))) (q (q (w 0x1fbe32f86610c89 0xb8a3f8c0fd0e9d 0x19cc2d547f387c2 0x197c33086108feb) (w 0x59422184548cbf 0x1fe6247852e8fef 0x15423fdc58d0c19 0x19723fec5810ce2)) (q (w 0x19cc33847ff8ce6 0x200e2a8860d1003 0x1f6432e480588aa 0x201e24787f908ee) (w 0x1a4a2e3c6730b8d 0x167a404c7b106ee 0xb7c0cd85e70c16 0x189e2bd86269017)))) (q (q (q (w 0x200432e480d88fa 0x16aa407c5511003 0x1ffc2dd45ab8fc2 0x2046191840c8fff) (w 0x1032409c1cd0951 0x1f541ac4815874e 0x20663398640902f 0x142a40dc37f05c5)) (q (w 0x15fc2cb481d814e 0x20860ec84ba903f 0x13342cd865b0c71 0x208e0d88208899b) (w 0x20963c6841f0db1 0x19f233dc67b0aa1 0x165e2cb85510afe 0x209e2d886490b25))) (q (q (w 0x4ea414c2a10db1 0x20b60b2882b81fa 0x20be21f84430dd9 0x20bc3c284470ddd) (w 0x20c60f1820a905f 0x58434848338dce 0x183422a483582ca 0x16d633285b4906f)) (q (w 0x20e60cd82290b32 0xb3241dc27304b9 0x92c295483d8546 0x20fe24c84e28497) (w 0x4ea310c8190c41 0x31409e4841904e 0x171c2eb484382be 0x211e26884e8908b))))) (q (q (q (q (w 0x183a424c51f0a0d 0x1852425c66b0cda 0x213e2ef884d8c2e 0x17da2fac6490be9) (w 0x15e42df45f78c2e 0x21463fd84528af3 0x214e335866d0bb1 0x2156085810f0025)) (q (w 0x1834301c6730c05 0x216633685c890af 0x21543a6485b8b1e 0x1c4400948558e0a) (w 0x444084810d0e23 0x1cbc009410990aa 0x1cbe38a8012821b 0xd4a382c7050025))) (q (q (w 0x19dc2a8485585e2 0xfb41f382e28cef 0x217e21982e290bb 0xb42430c3d70fe5) (w 0x1e43b9484f909e 0x15ec2d848638e22 0x219e2ee820d10cb 0x21a639780790ee9)) (q (w 0x47e090800d023d 0x4863d0843f0f25 0x982435c6730b75 0x21ac2eb486d8ffe) (w 0x170a438c26110df 0x170e2ca82610afa 0x4a2c8c5790b21 0x192433c47018e02)))) (q (q (q (w 0x8342d8c5510b62 0x16ce2bf85b290e7 0x19b43354875841a 0x15f62be859490ef) (w 0x165639c82730f3d 0x167411585710b6d 0x15c62f282de8457 0x15de0cd85770b41)) (q (w 0x18322d0c3250825 0x66a2dbc20d0fea 0x21642de44cd899a 0x21ee23184ba90f3) (w 0x18342f9c6730be5 0x21fe1c2885e90fb 0xd62440c66d0c09 0x17d42c9488385d2))) (q (q (w 0x15942af879e910b 0x16fe3ee85be910f 0xd641a9804300f9 0x2226192840c8fbb) (w 0x222e15182a10dbd 0x154416887e10ce1 0x1d4c15086d48fc3 0x1b6c1508758911b)) (q (w 0x2246247847a911f 0x139a3f4c7e90279 0x1c3400948938c42 0x1e5c22186f28e1b) (w 0x1be422e86f4912b 0x226622e8798912f 0x225e44b84430f3a 0x1c5638a84430dc5)))))) (q (q (q (q (q (w 0x13ba0e0c1930381 0x129a44dc1c9039a 0x227627684eb0616 0x13ba44fc5970279) (w 0xe42450c309061e 0x191a1c8c3590612 0x19cc317457b8af6 0x14d2452c65d1147)) (q (w 0xd62453c4e10fde 0x78c14948a985ea 0x219c16948ab854e 0x198432848678a9e) (w 0x18be40c862e8ca3 0x219a326c6730c99 0x193432048198362 0x193c33685bc915b))) (q (q (w 0x22c6179835a915f 0xd62459c65f08ad 0x123c45348b586ba 0xa42453c54f0986) (w 0x219a45bc2cf108a 0x11143c248b982ee 0x19942b348bb8eea 0x66c0028599117b)) (q (w 0x230628786fa917f 0x1972327c66d0c9d 0x22bc12f48c38c9a 0x9cc3de48af89f6) (w 0x230646086fc918b 0x16ae10585ab05a1 0x12463c54f0546 0x97a2b3c5690ace)))) (q (q (q (w 0x197410b85810b76 0x160628784fc8ad3 0x14d22ddc1130e5d 0xb42464c2610ffe) (w 0x19b42d648cb908a 0x1af22e4c5c9119b 0xa4a467c27104e6 0x64c0df4845908a)) (q (w 0x23460f1875a837f 0x234e3ce84410efd 0x235639c84410e69 0x235e3cf84410f01) (w 0x23663c184410f41 0x22ec21f84410ee5 0x236e1be82e29177 0x14ca2bfc57f0b9d))) (q (q (w 0x22ce45985cf84ee 0x119a46ec1b108f9 0x11c25f44678332 0xc8c1ad48df808a) (w 0x238e070872e91c3 0x23960208043097d 0x139a473c27305a5 0x23ae2a788e986ee)) (q (w 0x14d2476c2731171 0x134425d48ef891e 0x110422186ea91e3 0x1dd422486ee91e7) (w 0x20bc19188f391e6 0x23de286854491eb 0x22de2a782a1116d 0x23e6286829b0a91))))) (q (q (q (q (w 0x151243cc87904b9 0x88445b48fb89a2 0x1a8422186b0916f 0x1ce422186e491fb) (w 0x240611084fe91ff 0x1034481c42d05c5 0x1c5638a8012920b 0x241e167886f04bd)) (q (w 0x66c2fe86650b31 0x13e426088f68bfb 0x2426286854891ef 0x1bd2485c1190821) (w 0x18ca486c7990886 0x17362e686338c92 0x243e2a5824f0a89 0x12ca488c2210521))) (q (q (w 0x1734149491383c6 0x245e3368630922b 0x1c3248cc4b50b7a 0x12c248dc72f0882) (w 0x12d22e6c2930b9a 0x13042a5491d88ba 0xa3a490c29b123f 0x127c27449238afe)) (q (w 0x23ae2bd88ea924b 0x12d410588cd0c61 0x21a421f88628c63 0x218e45d833f00f6) (w 0x1d3a466c1b104b9 0x13a2493c74d087e 0x10fc3c449298982 0xf1c2a5492b8f2e)))) (q (q (q (w 0x1e5c2208778925b 0x17b633285ec925f 0x14d2498c3230829 0x14942a44933891a) (w 0x24de2a788ee926b 0xf4417483d305c5 0x24ee1dc82e29273 0x105249ec3d91272)) (q (w 0x1984312493f874e 0x1986178835a8c4b 0xf424a0c03f06ad 0xb8a4a1c0270056) (w 0x251e18489458782 0xb8a4a4c2e906a5 0xc0c17c494b87b2 0x2536184835885f3))) (q (q (w 0x13a427681d3094d 0x25461e182e2929f 0xf424a9c3d31295 0xf04208495585e6) (w 0x8224acc2e312af 0x256e13085bf8b7e 0xb8a4aec3eb05c5 0x109c171495f8776)) (q (w 0x25864a38412884f 0x11ea4b1c8f7095d 0x18862a784e70c42 0xb8a4b2c6330965) (w 0x1a94009437b86f6 0x1445e85e48d4b 0x87c45f45e585be 0x224c23c48bd8432))))))) (q (q (q (q (q (q (w 0x224e2a7848f0362 0x14124b3c38505c5 0xf0c2a2496988b6 0x6c42df826292d7) (w 0x11043cc45bf8e72 0x213c228496d8ef6 0x25be1bb8454909f 0x1e40a7804706b5)) (q (w 0x25ce1d3841092e3 0x140a325c6170c95 0xe8c2088975878e 0x25e6191835292ef) (w 0xb4a4bdc30307a1 0x1a1a437c25f10de 0x8ac0cd497d80b2 0x25fe3fd84508457))) (q (q (w 0x163a240c48108cd 0x2004299458f8cda 0x260628788018aa2 0x19d24c1c80308a1) (w 0x15441fe89859102 0x10fc2ab841d130f 0xc5c18d85e49313 0xc2c1808488862f)) (q (w 0x262e10185448637 0x10442068047065d 0x91c2808528931b 0x12d414684fe931f) (w 0x1234286852e851b 0x264e26184ae9323 0x7e00f83070069 0x1812183c49d09dd)))) (q (q (q (w 0xa04169458f8b1e 0x25761f2895c8c0b 0x265618c80f10801 0x13bc27481ff09b5) (w 0x1fee3fd8454932f 0x2666171839d0659 0x1f724cdc2f107a1 0x25024cec3590046)) (q (w 0x215c2284941808e 0x17542f8499f87fe 0x17c600283210aea 0x18524d0c07706b1) (w 0x85c28346158c96 0x115443e83428c97 0x192e286864a9347 0x11523fdc7fb0271))) (q (q (w 0x7240e049a586c6 0x26a62cb87e2934f 0x260a4d5c6750aa1 0x10744c149ad884a) (w 0x19ac3368674935f 0x17a416f466b8aa2 0x19d6334853c8bd3 0x19ea2cbc5970271)) (q (w 0x15024d8c6070c2e 0x19e42a8485390a6 0x19f2324c6490cf3 0x154414a89b38afe) (w 0x26de1e0840c936b 0x19f42e2c5e30b89 0x260a2f1c55104be 0x941a949b982ea))))) (q (q (q (q (w 0x841ad49bb86ae 0x98a4dec95505e6 0x183422749bf8b8a 0x19c62a886710ce6) (w 0x1fe2339c36709c9 0x192432349c1901e 0x192624784768c8f 0x122a338c3670ce1)) (q (w 0x204c24549c385ea 0x147c2a248138906 0xa5607e8294938b 0xfca4e3c0fd0801) (w 0xb7a4e4c3d101b6 0x91c29542df8bce 0x14d22f3c5030a16 0x185c303480f901e))) (q (q (w 0x185e08d84148c0f 0x15124d9c9b30aa1 0x124196442d885a 0xa424e5c4bb0972) (w 0x26141ff49b39366 0x127427449858aa2 0x273e13882d2939b 0x8e2232c19908c9)) (q (w 0x64c0de4239832e 0x11a60cc8468837b 0x7a211bc197046d 0x6540f541e9832a) (w 0x7b60ca81ec83d7 0x8ca11ac1970469 0x218c4174233832e 0x1fe62ad87f890c7)))) (q (q (q (w 0x1fda28dc4710a35 0xb5c19047f78aca 0xc7e16b831e8643 0x126a0f3c18d03cd) (w 0x11c428e449b88da 0x146623885188a3b 0x89a114c18f0451 0x11bc2674227831e)) (q (w 0x132e23784ca899f 0xe6a1ccc2d90731 0x62c0db439b85b2 0xb9e16a82e6836f) (w 0x118222fc19108bd 0x110c42144618322 0x173e2ae85ce9087 0x20fa3f1c4470fc5))) (q (q (w 0x156c403483f8ab6 0x25be2b0896e900f 0x20e2416c4431059 0xb5c2f84839831e) (w 0x22ce2ae88b28be3 0x213a18bc2d7062d 0x11044d1484f8aca 0x26be21f89ae9347)) (q (w 0x267a3fdc4430ff5 0x157c41b499f887e 0x15ce2b98004906f 0x122bac5750009) (w 0x15b4002456b8ad6 0x162b780048adb 0x66a2b7c5990335 0x16740cd45998b36)))))) (q (q (q (q (q (w 0x66e2cf819a8b37 0x162a2a8c67d0aa1 0x199430d458b8cda 0x160e33285828b3b) (w 0x169a2cfc6650b45 0x199c2b545a38cca 0x15b632d856c8ad7 0x122ccc65b0b31)) (q (w 0x18fc2cd40058c7e 0x15ce30585728b37 0x16e216fc60b05bd 0x17542ba45a78baa) (w 0x64e0c980128aeb 0x4a0cec19d0025 0x62400941998332 0x6560ca80128313))) (q (q (w 0x4a0cbc1970025 0x1c5c00945b98e12 0x182e37180128bab 0x4a30dc71b0025) (w 0x1c8c009463f8e4e 0x199636280128cb7 0x4a333c72b0025 0x1a14009466d8e3e)) (q (w 0x2e00581a48027 0x692007c00f0349 0xb6c22f40118022 0x117e16d8460834b) (w 0x117a0d2c46b0349 0xef44c7445f88d6 0x19f62ac883c88c3 0x13ba342c557135d)))) (q (q (q (w 0x136c0ff819f094e 0x2c0cb44a7929e 0xa8416744db801e 0x125424b880a8d8b) (w 0x1c263fe85d68dc7 0x25d238bc5c504bd 0xef4285471b8776 0x221409d471f8a0a)) (q (w 0x10c19847238692 0x1cae1ac83530e4f 0x20f62a4820309b1 0x187a4bac2ad0aed) (w 0x60c22c498f8aea 0x274638482d2935f 0x1fb616987ed0a69 0x53a4e9c4e9091a))) (q (q (w 0x85c4b449d5817a 0x275e17b83d092d3 0xb3a18bc397062d 0x13dc29f43978e12) (w 0x1fe4452899289ef 0x202a384c50f08ba 0x1512263c4c9098e 0x20f629284c9907a)) (q (w 0x152a452c0eb0825 0x93c29449d9849e 0x276e01283d0849f 0x93e2a2824f0a95) (w 0x277625781f3099d 0x261a4efc16f109d 0x10dc17149878632 0x278e2bb863c93c3))))) (q (q (q (q (w 0x93c4b5c3c112d5 0x279e0ba82ce93cb 0x120a265c6390995 0x13ea4f4c2ed093e) (w 0xb8412749eb88b6 0x118c1768482849f 0xe6e2ff839a93db 0x13a22ffc46313d1)) (q (w 0x13aa4f7c3050602 0x13a24f8c4ed0616 0x90428d49f3861e 0xe7c28142418a6a) (w 0x12224fac3c30a37 0x148428d41b98372 0x906120852e8a37 0x8b611685230a09))) (q (q (w 0xe624fbc27f0335 0x27e627d84f9013a 0x12ba4ebc0e513ad 0x114219ac33d066a) (w 0x99c244484b9096 0x99e176849f12f6 0x24fa4fdc1f903d1 0xc1424249fd821e)) (q (w 0x1240f643058916 0x277e15089de93ff 0x211a428c8510271 0x280e1848a01861e) (w 0x2b2502c21704bd 0x259c22c4a078162 0x282e18789969413 0x2822506c2a30fc1)))) (q (q (q (w 0xf6442f4a0f87a6 0x200447c82ce9423 0x284e21782e291f3 0x2012401c80308a5) (w 0x89427e4a1586ce 0xae01581bc942f 0x104c1c9831512c5 0xac24149638822)) (q (w 0x105c4c1402b890a 0x286e25182e29433 0x28761ef83d505c5 0xfa61f883e905c5) (w 0xb3a50fc0ef0525 0x42c2084a218546 0x289615182d09447 0x289e33b865109f1))) (q (q (w 0x1354514c2b90a95 0xc5e1ca831689ab 0x13c21cac3ad0a15 0x13042a344f18422) (w 0x28b606281389457 0x151a452c4171149 0xbc42414a2f89ae 0x28ce1dc88109463)) (q (w 0xc8251ac1fb03d1 0x147251bc5710bda 0x28e627c84ff047a 0xef61e383bd1021) (w 0x104a41ec83d05c5 0x1041ab4a3b9426 0x28ca51ec327097e 0x143c29f4a338782)))))))) (q (q (q (q (q (q (q (w 0x29061a5840c947f 0x10ea32fc65f08a1 0x6b423c4a4385c2 0x8c0de4a45892e) (w 0x141c0538410948f 0x292e19383569493 0xb8c1be84a3132d 0x293e1be8948949b)) (q (w 0x1344501896b05c5 0x294e3f3861894a3 0xbc442a872706b1 0x2956174872a8e4f) (w 0x27c252bc31506b5 0xb7c32b4a5989a2 0x297630a845494b7 0x12d252fc2f506b5))) (q (q (w 0x6ec4e14a6183ca 0x288e1d68a229387 0x1222531c3b9075d 0x2844cd4a658392) (w 0xc3c4094a678152 0x7240de48138906 0x185630a84e694d3 0x1caa535c103029d)) (q (w 0x217a536c3031406 0xa4a1f5c45907d6 0x17141304a6f8afe 0x145c28a84c694e3) (w 0x145607983fe898f 0xea41e883510829 0xa043a245178226 0xbcc205835a94e7)))) (q (q (q (w 0xee440b4a7592aa 0x29e64aa82f314ef 0x29ee07a80f90ae9 0x29f613d82a9059d) (w 0x29fe07b80fb0ae5 0xb3a540c41f13bd 0x24d213cc29d04f2 0x8c5344935886e)) (q (w 0xf0c1dc8a4894d3 0x266a395c72b0782 0x1cac1f980d10756 0x2a0e23189f49493) (w 0x152252bc05714ad 0x13cc2404a85848a 0x104c054840c8903 0x114442b83fc950f))) (q (q (w 0x2a2643e834490af 0x19ea52dca5b0481 0x74400f4a8b8aca 0x1fb200fc08b011e) (w 0x7fc2a547ed891e 0xc3c1714a8d83fa 0x2a460fe84ec951f 0x2a4e07884470275)) (q (w 0x9c42ca83e30d61 0x3ac0b488b6952b 0x205c260896a952f 0x17044608633095e) (w 0x2f4010825f115e 0x42c38a82f312aa 0xc541108a970d82 0x1bec13b840b064a))))) (q (q (q (q (w 0x23cc43088fd143a 0x243422e8443105e 0x22d445948af91ea 0x1bec37e88c1084a) (w 0x6c413048b382d2 0x18d454bc5c5116b 0x22cc4f284c1095e 0xbcc4aa80bd0042)) (q (w 0x44448586c10e2a 0x13cc22e88af0dce 0x102c2048325062a 0x1bec13b88f5121a) (w 0x23cc43088fd143a 0x1c5a457c443105e 0x173c4aa8663017a 0x85c053850d0e2a))) (q (q (w 0x22bc37c850b0a06 0xc9447a847308ca 0x287437d82770816 0x20bc479886111fa) (w 0x15a428347178886 0x11a424683c30a6a 0x842458489102e 0xbc405e87151286)) (q (w 0x1c5c379899b14ce 0x218437d88fd04ee 0x23d4192840b143a 0x110c41788f30a9e) (w 0x1c5e1ce87d48ad3 0xd6c01f8715137a 0x23cc533885505e2 0x1f544bc48af905e)))) (q (q (q (w 0x2a6616188fe9167 0x26ea54dc16d0d81 0x23cc4aa839d0faa 0x251c5204a9d905e) (w 0xe744db4a4187a2 0x23fa4dbc82f05c6 0x2842b4871501ca 0xc944a38411153f)) (q (w 0x1bbc4798a41136e 0xdfc41782e3073a 0x28438a49b791e6 0x23044034a41881e) (w 0x20ba403c6fb08ba 0x1c41ab4aa1881a 0xd52551c9b711e6 0x20ba1aac2f300ea))) (q (q (w 0x25142064aa5882a 0x20bc1d4835305d2 0x1c52553c9b711e6 0x23cc1aa8aa71546) (w 0x1d41ac4355936e 0x61c00f4aa385e6 0x15244a7820300aa 0x42c50e83c3094e)) (q (w 0xf5c47a82f10812 0x1c541ac82e905c6 0xd5419289b71546 0x104202ac8f3105e) (w 0x1544ac41879206 0x1c541d4835905d2 0xd5419289b71546 0x14aa02ac82f11e6)))))) (q (q (q (q (q (w 0x11a40de85070342 0x173a553c4830912 0x282c4ac45cf8cba 0xd441e880a111ea) (w 0x2a8c38a83a900aa 0x20bc1aa8325136e 0x150c14c4aa991e6 0x84427482c903da)) (q (w 0x61c20888a1061e 0x28405180df1552 0xea402a835107a2 0x23d44db8aa30e2a) (w 0x23cc4178355064a 0x12240d3820c80ab 0x1fb42eb86f30fea 0x142c37c41ed85a6))) (q (q (w 0xd6402b81ec8a87 0x15437b89b70a9e 0x5a44798a1d0df6 0x9dc20884310d82) (w 0x287437d86ef0ad2 0x1c520b4c82f06aa 0x23fa0f6c0df01ca 0xc3c47e81ed02d2)) (q (w 0xd5419283d107c2 0x5a647982e9105e 0x2aa648b864f12c5 0x2aae2478a1d0df5) (w 0xea4556caa30e29 0x20bc19289b702d2 0xf420b4c35511e6 0x23cc4178325153e)))) (q (q (q (w 0x245c0f184b4953f 0x225c24784770c46 0x243423984650a36 0x188c17886f28c47) (w 0x242c37383d50df6 0x2a7c17282f30e2a 0xb8c481839d0822 0x23d418a86ef02d2)) (q (w 0x23cc4178355064a 0x1be20b4c0550dee 0x29c2858a1d100e 0xf544034aaf8752) (w 0xb8c55789770df2 0xba444a84650e2a 0xc9417282f105e6 0x1bdc0b488f3105e))) (q (q (w 0xd5447a890d00aa 0x1bec3848542900f 0xea41e88a1d0146 0x26dc2398465155a) (w 0x23cc4178325062a 0x1bdc1aa88f5121a 0x201c0b486fd00aa 0x29241878aa68a87)) (q (w 0x28c40984690e56 0xea41e88a1d03da 0x20bc4798aa30e2a 0x1c242a188948e13) (w 0xc9402a8169100e 0x23cc4db835511ea 0xddc4534055905e 0xd5650584a682d3))))) (q (q (q (q (w 0x26f45204543943a 0x1042384c82f11e6 0x150c4a38709153e 0x23fc13b81690dee) (w 0x1a0c377882f03da 0x11cc48686fd00aa 0x23f450e86fb07a2 0xfc207416990c2)) (q (w 0xc941a9835b128e 0x20bc47981690a87 0x1c264a3870882d3 0x2a844a3807d06ad) (w 0x23cc0b482f300aa 0x1cae4a3894080fb 0x222403e88f3154a 0x1f641788f300fa))) (q (q (w 0x5a4403c2e91289 0x287425348a791e6 0x229c2088aaf0dee 0xb942398465121a) (w 0xc9438a82e90696 0x5a4179882f00fa 0x22b4270407d91e6 0x1bec460848f09f2)) (q (w 0xdf41a941698a9e 0x229e17482e2894f 0x236c4798a4d06a9 0x1f41ce847311e6) (w 0x8454e4355905e 0xddc50e8168915b 0x130c37780550d06 0xd5437b890d0dfa)))) (q (q (q (w 0x20bc1d386f9112e 0x23ca03ec07d0726 0x293c1714169914e 0x12fc0fd84dd06ab) (w 0xe9c1ce84670972 0x7ee47a882f11e6 0x1376408894712f1 0x1f40fd8811100e)) (q (w 0x1f6239882f11e6 0x201e26e82e91209 0x201c1ce81691165 0x5a641788f311ea) (w 0x2582403c29b0a8d 0xd6c4568715007e 0x20bc1d488f306a6 0x17be2cc85ee9167))) (q (q (w 0x22ca4bbc4c109c9 0x20bc1ce88f3114e 0x12d431784e69167 0xf7c30286fa8c5f) (w 0x23f40b98aa90bb2 0x102c20282e310c2 0xe7437c88971166 0x1a0c377854f074e)) (q (w 0x5a4486882f00aa 0x15a420848b380fa 0x1f722b4c82f081a 0xdf44bd83590042) (w 0xa842e647dd85d2 0x25ac0f186c10982 0x1c5444b86e70216 0x23fc179851b0586))))))) (q (q (q (q (q (q (w 0x15a40758a9f05c6 0x24144818187064a 0x15437788f30fba 0x5a4232890d105e) (w 0x1736459847300fa 0x46437d86230dcd 0xba438a883d05c6 0xc5454f82e505e6)) (q (w 0x23cc444840d0822 0x1f40b4882f0dde 0x184a311c6f71166 0x5b422b8aab11d6) (w 0x188c20b84310d82 0x153c2e686f706ee 0x15434186ef105e 0x2674244407d80fa))) (q (q (w 0x15a44818947061e 0x266c2a181ed11fe 0x1bcc17880550dde 0x15641788f300fa) (w 0x287417189e91025 0xbc447a816d88d2 0xe9c479807d0de6 0x258222bc82f073a)) (q (w 0x23cc22b8855115e 0x154417807d0de6 0x12f4320897680ab 0x28c410684690fea) (w 0x9dc53845698dee 0x7b429788ff0cc6 0x1bec46088fd017a 0x115c50e88611336)))) (q (q (q (w 0x120c245848d034e 0xbc42a786f908d2 0x23d402a807d0de6 0x115e479882f064a) (w 0x141c435850d0b9d 0x1c540d380a304c2 0x9dc18780210912 0xf0447f82e3102e)) (q (w 0x2f40f686fb11fa 0x2a7c50e88610822 0xc9422b83a71336 0x1bcc17886ef105e) (w 0x103a22bc8f300fa 0x8c4a387150752 0xbc41ad8855105e 0x1bcc22b88af11e6))) (q (q (w 0xea438a45cd80fa 0x122c23484dd115a 0x23cc178835b0b9a 0x1f437988af127e) (w 0x10f22e6c82f08ae 0x1374209839d1426 0x15418d848b08d2 0x20bc457893f10aa)) (q (w 0x1f437982f108ae 0xc2c2b4405591e6 0x21541ae82e3149e 0x24fc178835b00ae) (w 0x10441788af0a9e 0xbc422b835b0b9a 0x69c479807d0de6 0xe742a1405580aa))))) (q (q (q (q (w 0xbc42e680550617 0x20bc479807d0de6 0x12340d388c880ab 0x24ca03ec4830916) (w 0x250c43584890cba 0x85c051819704be 0x9dc03e84690a0e 0xf0c1ea88fd0f3e)) (q (w 0x2f426e854f07ae 0xbc42a181ed11fe 0x266c41780550886 0x69c436407d91e6) (w 0x1e7c24482770a66 0x14341718a1d061e 0x23fc05e854f0a0e 0x34447e80a303da))) (q (q (w 0x1f440b80210e2a 0x15422182f10a86 0x5b4479899b105e 0x23cc17884dd00fa) (w 0x1c241a9407d905e 0x23cc417854307a2 0x14d454b866282db 0x1e7c44a854f091a)) (q (w 0x225222bc0550886 0x9dc05e807d116a 0x7b447f8a1d0f3e 0x218447e83d10a86) (w 0x154221882f11e6 0x143c4b587a08ad3 0x197425785330982 0x153c2e0886b0c66)))) (q (q (q (w 0x24342b480550886 0x28743cf8277062a 0xf442a181ed11fe 0x1e740b6886111fa) (w 0x15422184dd112e 0x1f444a88f3105e 0x1304274879a8ad3 0x18cc32e84af126e)) (q (w 0x1f5445a85c110d6 0x225444b84570ad2 0x2f426e890d00fa 0x28743cf8277062a) (w 0xf442a181ed11fe 0x23cc0b6886111fa 0x5b602a8443105e 0x205c0518021032d))) (q (q (w 0x150c0b689f50a16 0x23cc26e83d108ca 0x20ba0b6c07d105e 0x5b417482e31466) (w 0x11944fa41ed91e6 0xba403e82e303da 0x12d20f6c8f302da 0x1b440f182a1122a)) (q (w 0xc543a780eb0216 0xf04206890b0822 0x243402a8443105e 0x1f444a81ed112e) (w 0x23cc0b682f30e2a 0x14fc15386d088af 0x1b4226ec417085e 0x3ac077840f085e)))))) (q (q (q (q (q (w 0x87424b85fc8a87 0xa4423b89f903be 0x15fc3ec864d0526 0x1b443378669054e) (w 0xfd42a7842f09ba 0x110c3898795105e 0x222428783b100aa 0x1d3c2a183d50f3e)) (q (w 0xc9448287a10c2e 0x20bc486889708ae 0xba4172807d112a 0x7b43ce88f302da) (w 0x20bc51980550886 0x5b417482e311e6 0x1c438a407d91e6 0x1fe446184f882db))) (q (q (w 0x115e2d9820a83db 0x23cc20587d506a5 0x1f41e4882f073a 0x20bc47a84128817) (w 0xf2450e881289bb 0x23ca27cc4df00fa 0x150e205882f0b42 0x15a6417871700f9)) (q (w 0x1e7c3a788931531 0xc543188a1d03c6 0xf24479856906a6 0x13e444a8897121a) (w 0x20bc03e83a708d2 0x154221840b09ba 0x15dc14187ec8b43 0x7b428885130bd2)))) (q (q (q (w 0x77447e879f02b6 0xc543188861143a 0xd741b7837506a6 0x1c5403a86910b42) (w 0x1d8c479854f0a86 0xea41c987130f2a 0x225c48683c90f3a 0x110c23484f9112a)) (q (w 0x20bc03e83a700aa 0x205c02b840b09ba 0xf24417839d11e6 0x24a425741ed80fa) (w 0x18d42f086048507 0x56c50e879f0a9e 0x1c543ea8aa30d22 0x218447e83a9064a))) (q (q (w 0x154221839d11e6 0x225c141882f00fa 0xb8c4f4830f112a 0x23d43ea890d08d2) (w 0x7b43cd83a7062a 0x154221882f073a 0x7b43cd835500fa 0xe7402a844311e6)) (q (w 0x18aa0adc82f00fa 0x15c0d8847d10ea 0x22541a9835705ca 0x56c20288f310aa) (w 0x7ea0f6c82f00fa 0x1d40b6416982d2 0x20bc03e83a911e6 0x23cc4a4890282db))))) (q (q (q (q (w 0x20bc03e815b080a 0x78c0b088c683f7 0x1a4422182c30e9e 0x23fc486805702da) (w 0xe9c0b4889703da 0x10144798855112a 0x1e84417807d02b6 0xd5c02a844303f6)) (q (w 0x1f40ad840511e6 0xb4202ac569105e 0xa9c46c407d908a 0x22ec50989030da2) (w 0x153c138890682b7 0x5b6138886e82d3 0x104a0f6c0a3032d 0x8ca0fdc41512be))) (q (q (w 0xa0e2858503048e 0xb3a1b7c3ab1039 0x153c150827110e2 0x102e17c83d086eb) (w 0x1e7426ec3a70a15 0x142a27cc2170442 0x144e1d38503048e 0x142a2a1c1f1117d)) (q (w 0x8ce1d385130466 0x246a0b6c54f02d9 0x22ec02a81150226 0x38406e87108a27) (w 0x122c0e681bc8ad3 0x6bc45f44838906 0x8fc137829f03c2 0xb4c168820b041a)))) (q (q (q (w 0x13fc32985e10b66 0x5dc110848308b6 0x24c1d5868f0f1e 0x15c431807700f6) (w 0x266c1c983b9102e 0x1e1c3c280550a9e 0x22ec17887610e1e 0x1f9c31a45a18e6e)) (q (w 0xc9c3c581e3096a 0x116c0ba8271062a 0x53424186af06b6 0x168407080d50ad2) (w 0xb1c16287370e9a 0x22ec02a854f05e2 0x29dc1e845a18f0a 0x21ac13080bd0b9b))) (q (q (w 0x5d413882d30bae 0x1aba2e7c8610d5e 0x23b4138879107c6 0x1dc34781771032) (w 0x6c42a785cf00ae 0x1e3a2e7c2c70e6e 0x85c110845b0a16 0x21ac3ec825d08fa)) (q (w 0x5d413882d30bae 0x153c1e488610d5e 0x1cdc0d882c50e9a 0x173e2e782e5058e) (w 0x25c110898f08bd 0x11f40f181e1002e 0x824106826104ba 0x175c3fa886b0fb2))))))))) (q (q (q (q (q (q (q (q (w 0x17f60d8854f05a6 0x1e1445d85cf00a9 0x1aba2d0c5a11256 0x172414945cf82ea) (w 0x5ac16845c98412 0x2a5439c46238542 0x1ac41d58a068c63 0x85c11081710f3a)) (q (w 0x1b44318825d10ce 0x1fd42bc85d70c46 0x1ce42a7820d0b5e 0x374162874f058e) (w 0x1dc348814b00ae 0x168421f80551176 0x12241dc8a8e8ca7 0x6c43cb82f11336))) (q (q (w 0x1ce445d8653034e 0x3742d0843f058e 0x2184358465380aa 0x1d8c2fe81670cc7) (w 0xf4431882e50e26 0x40c054892b0da2 0x374329814f14ce 0x1d3c16387391176)) (q (w 0x168421f8055058a 0x2a8c4a0872e8ca7 0xbcc397466f8706 0x2552384c3591282) (w 0x18c42fe47158772 0x41417286d102d6 0xb8c38a872f12e2 0x1c4c3b1866f0d22)))) (q (q (q (w 0xb143a782c70e72 0x1540a787090612 0x168421f865310c6 0x59c358466f9176) (w 0x1f7c31883e30bfa 0x41417286d10c42 0x1d3c389876312e2 0x53c384835d058a)) (q (w 0x11cc45d865310c6 0x15416387390362 0x168421f866f0f36 0x188417887968c43) (w 0x15453c872f12e2 0x218c2d0843f1176 0x19be1e686218ca6 0x1e6c0b883830d21))) (q (q (w 0x190c2f084e705a6 0x123425a8635122e 0x1e5c241848908b6 0x78c4ad81a70362) (w 0xd7418a83270f32 0x9c4337835906b6 0x38406a872f0d62 0x194c4318621017a)) (q (w 0xb1c16287390e9e 0x153c45d85a1087e 0xc5431745a180aa 0x1dc1c1835b0f36) (w 0x18861ae80550a9e 0x228c1058a570969 0x5c416985d70fea 0x116c24686210d22))))) (q (q (q (q (w 0x18be2a7848b0912 0xc8c0fd814706b5 0x154178862f0f32 0x297a0a3c31b0b42) (w 0x454089872f00f6 0x190e02a832303f6 0x53c2ddc1150b75 0x51c31782f5069e)) (q (w 0xc6c321879900aa 0x16ec0fd41478b42 0x168402a82f50696 0x34c066872e869f) (w 0x7ec192834d029e 0x188a317c5a100aa 0x1d3c36882a1108a 0x153c0758117020e))) (q (q (w 0x9c40a3465380aa 0x1a44329862f0d62 0x122422d848d0c42 0x190c3cc834f0916) (w 0x16840d887970636 0xb1c02a4147834e 0x78c162874e869f 0x51c18d86430f32)) (q (w 0x1e5c0d385a100aa 0x51e1a787390362 0x105417583a505c5 0x78c3cc832312f2) (w 0x1e8418289028637 0xa6c151845b025a 0x1e74110828f09fe 0x16841c983ad013e)))) (q (q (q (w 0x188622d84b4874b 0xc8c1a887990916 0x1b441d28415062a 0x245c32785d70c46) (w 0x82c2d687f510b2 0x21a4162874f0636 0x15c03b807b0d22 0xcfc2d080550a9e)) (q (w 0x1ce40d88797034e 0x5a218dc147069e 0x141c0b3879d0442 0x284c1e386d11116) (w 0x2943588411030e 0x1cbc17180cd0146 0xbd417583250e9e 0xd641ab82c5017a))) (q (q (w 0x168402a831b029e 0xd3c39c81b10f2e 0x1ec45440a5828e 0x1e5c0a380a50b76) (w 0x1ce42d080550362 0x78c2e440a5869e 0x2944dd83230f32 0x41c36882a101d6)) (q (w 0x16842dd81170e9e 0x17f43cb414780aa 0xd6c231826f05ca 0x1e7419184bf0336) (w 0x86411087990ae6 0x78c0ed81e1043e 0x171c104829103b2 0x153c16885d70fea)))))) (q (q (q (q (q (w 0x5a638987950ec6 0x17240f18a330f31 0x5ac348837f05c6 0x1ec150814702d2) (w 0x16ec3a786d1002a 0x1540758117020e 0x2941a787390b42 0x1ac41f8862e828f)) (q (w 0xd3c39c859504e2 0x15c4ea4169828e 0x1fd4435820d04c2 0x1cbc06980ba85eb) (w 0x27c1df8251029e 0x4b42a48325069a 0x1b4421884110826 0x19f414d82a10f42))) (q (q (w 0x5a417a85d7059a 0x1ce42d080550a9e 0x5a60a380a5069e 0x1ec01982130121) (w 0x2ec005805309b2 0x944102872f05c6 0xc8c192809f077e 0x4b409785490a96)) (q (w 0x1b4421884110826 0x19f414d82a10f42 0x168402a854f059a 0x1cba029c169028e) (w 0xd5c06980cd064a 0x34e2d08055029e 0xd3c39c8a9500a5 0x15c06986b080a7)))) (q (q (q (w 0x1fd417a820d04e2 0x1ce402a80530bae 0x5a40a380a5069e 0x14e02a82c50e9e) (w 0xea4052c97b12b1 0x1cc037872f01a7 0x24020a3c055029a 0x12fc469839308b6)) (q (w 0x26620b4c93f082a 0x941e88489061e 0x1e640b4804300fe 0x193410581d903c6) (w 0x69c2eb87970fea 0x5c443382d31032 0xb1c46a854f04e2 0x53402b82c50e9e))) (q (q (w 0x198c0a3869100aa 0x16fa0a3c5a100a6 0x1e64194816903b2 0x116c241892f08ba) (w 0x97c2de864f09fe 0xe9c1e788d30442 0x2f4162874f0726 0x9c407080dd1236)) (q (w 0xb1c46a80d50d62 0xbb4241416980aa 0xa3c22e815b0f2e 0x16f43198859096a) (w 0x11a4110825f0b82 0x78c16388d511a6 0x154162874f12da 0x66c14f82cc82b7))))) (q (q (q (q (w 0x6bc10f82190ae6 0x1714130825f0352 0x116c25a86350bc2 0x25b40f1815b0466) (w 0x105420883150652 0x246c138803702d2 0x38406a80dd0d62 0x153c0a3814f017a)) (q (w 0x1c4c3ca87630b42 0x1d3c02982c711aa 0xb320a3c055058a 0x153c23e862b0bc2) (w 0x21e4148415b8362 0x6c40ad845b09f2 0xb9417b8631125e 0x122a0b4c8d507a2))) (q (q (w 0x69c0d8879705ee 0x814318825c840b 0x15e432884ff08b6 0x234c11082910b96) (w 0xa840b48393074e 0x41c28981490da2 0x23543a7814701d6 0x168402a82c7058a)) (q (w 0x28d425c405380a6 0x52c02a4147897e 0x816187848882d3 0x86625f846705c6) (w 0x233c2448819125d 0x21844cc8a1d061e 0x7640f1896d0432 0x242210fc39d074e)))) (q (q (q (w 0x193c36684fd0862 0x16b43c1829b0542 0x87c10588c70b56 0xe4c1d388d30442) (w 0x9434683d102ee 0x153c00380730046 0xb1c46a80570b42 0x110402a82c50e96)) (q (w 0x10c4366421f80a6 0x231c2d587830542 0xbb410c42518a9e 0x25b425f846705c6) (w 0x104c0bb825103c6 0x1bc02180410d1a 0x16841ce83a90e1a 0x5a4162874b00ae))) (q (q (w 0x87c029844100aa 0x235c1f186ac8083 0x22e447682710433 0x94646a8441034e) (w 0x1a3412883a70081 0x2941d4870d00de 0x168402a82c7043e 0x5a4029844100ae)) (q (w 0x1a92020c055029a 0xbc4245416981ba 0x64c40c861b043f 0x1ec03c80570332) (w 0x53402a425180aa 0xbd61f18666829b 0x14c0bb825104e6 0x1e403d80770026))))))) (q (q (q (q (q (q (w 0x1ec03c870100aa 0x1a9416380550082 0x154020807b00f2 0x15402085a10a2e) (w 0x145c2d0431b829a 0x5360a680550082 0xb1c380827104a1 0x5cc02a807b00f2)) (q (w 0x1ec18d814d0026 0x154020807900ee 0xbd4352401380a6 0x53613882730083) (w 0x18fc0a6816f116d 0x1c1433281990466 0x56c497414d8e02 0xf4422d82e505ee))) (q (q (w 0x22dc46983a70466 0x8620adc2a111aa 0x56c0b9c27104e6 0x23543a586cd02de) (w 0x14c220814d14ea 0x41c07582c5058e 0x4c2d0814f022a 0xc040fd414d80aa)) (q (w 0x4540adc35b06ae 0x117448c4219864a 0x9c40f1863f04c2 0x66416287050466) (w 0x186c33687010362 0xd6c24583150646 0x94610c81930332 0x5d41ba8a130cc9)))) (q (q (q (w 0xb140a487050822 0xba41e7861b0362 0x5a405e825105e2 0x864071870101aa) (w 0x1224497414981c2 0xc3c4ad81a70362 0xf044b682e303c6 0x2f420a84110652)) (q (w 0x1d2c07085130e1a 0x11043568271058a 0x4c0a488d501aa 0x15407185a100a6) (w 0xbb41714219829a 0xca423283c704a3 0x8cc28384110432 0x88446983a7127e))) (q (q (w 0x1d2c0ba816d042e 0x144c46a86ad058a 0x35407081490e1a 0x1540a680bd01c6) (w 0x4c02984410b42 0x44c06e814e80a7 0x168402a801300a6 0x14e17884828027)) (q (w 0x5260d981ab117d 0x536009814100a9 0x5b6009814300a9 0x4a10cc32502b5) (w 0x193c27e42f58286 0xc6e2d982088603 0x1cda1a6c22104b9 0x266a1a7c739087e))))) (q (q (q (q (w 0x205a1a8c2f114ee 0xb8a1bac3b90792 0xefe1ba83a592f6 0x14243ce843f0f1d) (w 0x11f410b822108b6 0x6c443587d904ba 0xa8c2a48120879f 0xf3c2eb82cf0536)) (q (w 0xf5c1ea83c3119e 0xf4417283bf0782 0x4c0a8854f06ea 0xb1449382c7069e) (w 0x48602a83511256 0x4821a7c3150969 0x48602a80130286 0x4840b683750149))) (q (q (w 0xb1c3184121829a 0x1214497414380aa 0x13fc0d381b108b6 0x175c435864d04ba) (w 0x5442a7814305a6 0xb143a782210026 0x2a3c02a82c711aa 0x234c1ce83930287)) (q (w 0x4c0a080a5074e 0xb8a0a6c0551176 0x5b60d8892f13d2 0x116c0b6817304b9) (w 0x5b6435864d09fe 0xa8435681790d99 0x5ce16982d104e2 0x1df4110816d0bae)))) (q (q (q (w 0x153c0a684410e96 0xb1c46a82c502a2 0xe9c469839d0726 0x1540098141014a) (w 0x5ca0a6c1211176 0x12ec4b6416d82a2 0x13940ec81e30982 0x1a341508377051e)) (q (w 0x153c0bc817d0d9a 0x5ce220801300aa 0x6c4497830505c5 0x1ab4138825d034e) (w 0x15ec27f845b02e6 0x177443585c70c9a 0x1d2c110816d0bae 0x2354162854f0882))) (q (q (w 0x234c1ce8393058e 0x4c0a080a5074e 0x48402a814d1176 0xe9c1ce88d30286) (w 0x1540a080a50726 0x48609088bb0026 0x4820a0c11301a5 0xbe2090c05505ea)) (q (w 0x2952012c3d1004a 0x193c27f41438612 0x1540a28120829b 0x6c43cb40138026) (w 0x48624e848480ab 0x1e2a0a2c8a105c5 0x16940db416d88ba 0x117427d41738ad6)))))) (q (q (q (q (q (w 0xbe625184e885eb 0xdd602e806b0d05 0xdd437580590d19 0xf3e035889e86eb) (w 0x115202ac0550e71 0xfc62b083671512 0x1b32245c3a70a05 0x13663a586eb01de)) (q (w 0x1d5c37b80ef0db1 0x142606287e889f3 0xa8c289c9230aa1 0x3c005863e8a2f) (w 0x3c00587048a9f 0xeec1d745a18022 0x1c7c1254407880e 0x197c29945a58a0a))) (q (q (w 0x16f623184848b5b 0x1042294c92d0a51 0x171e20b85bf8752 0x13ba293c5290a4d) (w 0x107c364452992ce 0x17cc1a245c98e9e 0x177626884ea8b97 0x151a2fec3ab0815)) (q (w 0x117439e462f8a3e 0xe1e1c382e28c6b 0x278442f89030875 0x43c2094643878e) (w 0xd9c229464d8652 0x198e24784e28ca7 0x19b626889d911f5 0x190e2a386430a95)))) (q (q (q (w 0x2a42337c49d09d5 0x11c08e470989ae 0x1c5e32884fe823b 0x26e23ecc3c10875) (w 0x112c00987dd8aca 0x1fe626885468fcf 0xb8a40cc3190801 0x444208481d8712)) (q (w 0x20f615b8548905f 0x27b2422c1e30961 0x1240f44863861e 0x219e1d5850a8093) (w 0xb02434c32306ad 0x274215fc2bf0346 0xb060ba856504e2 0x203622e880d0cf1))) (q (q (w 0x28b2436c3930a15 0x5dc377486f82a6 0x94a41ac8350d06 0x14fc05782170a1a) (w 0x216443b81290522 0x1522057c2a70b16 0x4a6184894712a2 0x1162129c9530025)) (q (w 0x2a420342a782fe 0x10b6290842c880f 0x271a2c5c5591449 0x4426d4871888e) (w 0xbe61be82f889b7 0x265243ac553147d 0x111c4154879888a 0x224e1848a6c9057))))) (q (q (q (q (w 0x2a2a44ac55314f9 0x158432948978886 0x198e2ad86628ca7 0x28da450c56513cd) (w 0x156c4e048a385ae 0x22b62a989809153 0x131a338c5610ce1 0x62c0a444c788de)) (q (w 0x1b8e23686e28293 0x1812457c55f13a5 0x110432946058abe 0x10fe21f8a808ca7) (w 0x273a1f8c44107e1 0x110433848b38ac6 0x22d622289868ce3 0x145a45bc5591419))) (q (q (w 0x158c3f645178ab2 0x22e615087e08fdb 0x22ee38f852b0a09 0x202a010c02113b5) (w 0x117423c48bf83ea 0x230e191815a9183 0xc1624283050951 0x1f2a242c4f508ed)) (q (w 0x12e227ac7b7091e 0x1a82024c4bb0092 0x123c3e348c781b6 0xc6425a48c98f66) (w 0x197e32f853491a7 0x235626b8527145d 0x2c00780110331 0x2366008819291af)))) (q (q (q (w 0xdae34c836b0efd 0x23ae3e2850f0f81 0x185a2e8c59b0ba1 0x149c2a346178652) (w 0x1184203854891db 0xf441818944880f 0x154c335887488c3 0x19ae07081688aa7)) (q (w 0x2c00780110d49 0x23d64c5854891e7 0x23f6008800b0329 0x44007800b0e19) (w 0x1de40d8873491ff 0x242607786ce920f 0x1e22485c49d0055 0xc643c2490d88ba))) (q (q (w 0x3f448449158eea 0x1cc40f1873e9213 0x246e2ae88029233 0x4c3a7855d1305) (w 0x248e2ae88048027 0x249e07980fd0d81 0x24a610588271055 0x24a22a7c0110a9d)) (q (w 0xc6c2a8492980b2 0x1d140d887b49257 0x24be1c184ee925b 0x2512499c3a70149) (w 0x24de1d38411061e 0x19e2391c4490e45 0xe42a149498aaa 0x21ba4acc20d0412)))))))) (q (q (q (q (q (q (q (w 0x1f34271486f81de 0x11e4286896892b7 0x15e431285311076 0x2f4230495f8fd6) (w 0x9c40ae82ce92c3 0x25b6035877492d3 0x19624b8c4390259 0x8f411485190b4e)) (q (w 0x1cfc0d887ae8453 0x214a11ec20d1062 0x1f0a28cc67d0ab2 0x852429c5630abe) (w 0x856047808b03a2 0x4ea4bbc27313a1 0x24a24c0c0fd00b2 0xa04450492983c6))) (q (q (w 0xaa615489749143 0x17a24bac03903cd 0x832210c4230842 0x6da4bac20912ea) (w 0x167c104820b0032 0x18cc25841b78ade 0x1c419283568b3f 0x262e07c8566930f)) (q (w 0x1542265c5990995 0x3242b3498f94de 0x26660948458932b 0x282228ec3b50a39) (w 0xf9c1c343e587ca 0x147c2a443e788b2 0x11f417e849a8a3f 0x6a412e42fd88f2)))) (q (q (q (w 0x3d44c5427584ea 0x26524c5c56f0937 0x78c2894995818e 0x13ec28e84fe8a27) (w 0x167432c81a50a3b 0x15ca32cc56f0aee 0x8224cec06500be 0x14842a449b783b6)) (q (w 0x5fc1c584589373 0x26f6413820a8717 0x12fc472804502b5 0x7dc0ff84bc91cb) (w 0x207450d84ee83ff 0x271e0f1828e9383 0x13324e7c051011d 0xe2449249d384fe))) (q (q (w 0x27664f184ce93ab 0xe524edc06b1055 0xc644894395845e 0x6160c283e69227) (w 0x1e421f3c2730d8d 0x24ba4f1c7cb083a 0x1624080492f8942 0x209c10741018ada)) (q (w 0x115c2a84827827a 0x279e13782d288af 0x14fa2e8c5d10561 0x9b42b7453f883a) (w 0x184033810093db 0x80c0fe866e8203 0x233c53986a68cdf 0x281e035813c93f3))))) (q (q (q (q (w 0x139a47ec00f11f9 0x6c443946478c8e 0x32c2b5858490e7 0x1a6c13986869417) (w 0xd9c30a8652941b 0x286e52986528c2b 0x1da2512c5670c6d 0x28b616c8761116a)) (q (w 0x225a517c81f1525 0xa2c22b4a358afa 0x14ba22bca350276 0x66a238c47108da) (w 0xb7c13d827f053e 0xa2e145820a946b 0x179251bc5df05a1 0x8444e745e581ee))) (q (q (w 0x22041998400939f 0xcce20d89ab1006 0x1cc251fc051025d 0xae451f4a4181fa) (w 0x2e605c812a947f 0x2926087810b0e19 0x242526c8d10f79 0x159422b4a538392)) (q (w 0x1614065445782ca 0x115e03584568b0b 0x24ba4bbc55f12ed 0x158c3f0492f8426) (w 0x295e11089b294ab 0x3fe2b6858901fd 0x15b60b781770d01 0xc5e200831707fd)))) (q (q (q (w 0x1df22c4c91f0965 0x4aa48fc77b0986 0xf9c36e4a5f928e 0x1cd4139878087cf) (w 0x29b60b786cc94cf 0x29be2b2816f1171 0x1e1c38787611015 0x29ce20c85e894e3)) (q (w 0x29d63df841d0f15 0x80615e82010255 0x4dc2ba83330bd1 0xaf602f8065026a) (w 0x21e214ac1e30529 0x7dc47e4879883e 0x29de0d888c091fb 0x21e40ac8a2f0c11))) (q (q (w 0x1bd44c086948c13 0x58c34048798eaa 0x3bc4554a2f82b2 0x1d6c3e586dd0df6) (w 0x1d5c0f187b894fb 0x1d7441586fc9503 0x28bc54d86829513 0x1d2c03586e6945f)) (q (w 0x2a460aa86d09517 0x1ae243cc8790f15 0x5d43504a9382ea 0x276c3504a9582ca) (w 0x2a5e35686af0d52 0x44007800b0e21 0x12640c581729533 0x1e320b9c4e7041a)))))) (q (q (q (q (q (w 0x150224cc75713b6 0x51a48fc783123e 0xedc52d4a9b8646 0x1262688048876f) (w 0x92a52dc9f50bcd 0xef4295424b877a 0x2a2654487928a57 0x2a763ae80fd0f25)) (q (w 0x66254fc3110069 0x2152550c0df01ca 0x29f43de485586ba 0x103e087840e94fb) (w 0x2a963e288ad0f81 0x204a1f8c06b07e1 0x78c3df4aa785e2 0x2a943e14aa98eba))) (q (q (w 0x18341b485ca954b 0x293450f86dc8b97 0x2c46c4a1f8eb6 0x93c4a748d9801e) (w 0x2a2c07e8772849f 0x2aae09e813900d6 0x2ab61e8830307e5 0x1d32557c48f101d)) (q (w 0xb944e445c98b92 0xdb41b883b69393 0x248c4c188a90cba 0x5ca1dbc48f0ffa) (w 0x123c4744173803a 0x27f619489fc91d3 0x5ca323c48f0c8d 0x4ec10680f901ea)))) (q (q (q (w 0x58c02c8377113e 0x16cc474867b0afa 0x5ce3fe85510c82 0x258a474c1491255) (w 0x2104105496388ba 0x2ac628788a89083 0xd2559c1151265 0x226044808f061a)) (q (w 0xb4a186c0d50cd5 0x11044d2466b8ac6 0x23560d188d48883 0x2762265c46f0995) (w 0x110c42849a588de 0x21460c788bc8887 0xf3a45ec5651435 0x157422043cf8892))) (q (q (w 0x11262ab853e8883 0x146229fc4451031 0x111c4c045198546 0x18562b08614888f) (w 0x239a339c5630ce5 0x8444e048198abe 0xc5e22283169303 0x13d2222c3690689)) (q (w 0x1b624e0c80f115a 0x1e220a9c6f702a6 0x11624ecc6d501e6 0x27044644a1b8852) (w 0x2a4437748c9901e 0x2a924e0ca2f0d22 0x26b436448c99192 0x1eda517c75d0e9e))))) (q (q (q (q (w 0x197c3a74a91876e 0x54c35c465f8eb6 0xb9e2f582e682a7 0x17ae24984911015) (w 0x20c2405c0ef0521 0x1bca552c59310ca 0x2ad637b86fb1152 0x198a419c8330de9)) (q (w 0x3cc29f4a2b9456 0x1ac55289da956f 0x1d4c5588758954b 0x2ab255cc75d0eae) (w 0x8bc06f85070786 0x72c0e04abb8756 0x2afe0ba86a8957b 0x702548c7711521))) (q (q (w 0x92c29582690342 0x92e1e385068343 0x14ae230843d04ca 0x1bcc37c8ab10df9) (w 0x108415487e09563 0x144416f4ac19306 0xdc414f819b1152 0x1dc43db87c906da)) (q (w 0x22dc4918a550e5a 0x5941638ab09587 0xb1c37b4ab19586 0x12545608ac382ca) (w 0x1f143d888eb0a5e 0x9ec55887210ed6 0x2ae4464847104fe 0x232616187fd0cba)))) (q (q (q (w 0x1122475c26b04d1 0x1d4a224c41d1096 0x2a4445b853b0cc6 0x260c320865d08e2) (w 0x14ee27987fd14aa 0x198c2738371098d 0x123c3e887d31152 0x19dc31287fd0c82)) (q (w 0x212e16386f2898f 0x9fc26382c70df9 0x14ec0b2884b155e 0x28ea263c2c31192) (w 0x22dc3ab453b821e 0xb0c26387c51586 0xdc403285e4898f 0x227c2cb85110836))) (q (q (w 0x1aec45489831246 0x1abc35586a30d66 0x212e260854c8bcb 0x190428684170cc6) (w 0xa6c3fe88a91306 0x1acc35583b69193 0x1a82548c7ed0502 0x2a4414084f30bca)) (q (w 0x26a43c445e58fda 0x17943f6c7530de6 0x23264648a548bcb 0x11442ba837114e5) (w 0x852539c0bf08aa 0x2a460c0804d147e 0x21343fb836d14e5 0xa04061866b0bbe))))))) (q (q (q (q (q (q (w 0x1e8c35a86f30f12 0x179446487190ece 0x139a061c0370a72 0x1c452545e594ba) (w 0x9ec23788be94bb 0xdb43e887d304fe 0x20dc312866b0cc6 0x19dc52a85d70c82)) (q (w 0x2a4245fc48f0ffa 0x105c1ae877900e2 0x260c4918a150d26 0x28fa0b9c76702e6) (w 0x22c10a803313c2 0x10fc0b986d49523 0x10fe3fe883682e7 0x1d4c37981730f11))) (q (q (w 0xb1c12a80c31192 0x213a061c4c70586 0x5ce20b8431111a 0xc5419283f10ef1) (w 0x232437981730826 0xb0c26382c70186 0x278405c82e28187 0x1340388a9106fe)) (q (w 0xd9c32386f28173 0x20d436080b90dd6 0x5bc0b282c7152a 0x131c22580c302a2) (w 0x17c5398a0a8187 0x18342be882b00ca 0x26a43fe867b0666 0x1444454437f81fa)))) (q (q (q (w 0x1f4445f846f076e 0x190431283710cc6 0x123c3fe86770c8e 0x2c40c080e887e3) (w 0xb1c1bf86f281d3 0x1e8c3b3871904aa 0xdfe3c480930ea6 0x1ad23e8c88d14a9)) (q (w 0x19ac09682810302 0x175c14d888d1012 0x27c3fe8a551246 0x186c1bf81730822) (w 0x30c16184c71192 0xdfe163860a82e7 0x28fc09682b70021 0x2c4018803313c2))) (q (q (w 0x20d436080cf01d2 0x9ac1bf82c7152a 0x123c0a8844b101e 0x5bc0b282c70de6) (w 0x4626380c302e6 0x7f401989e10a99 0x1304047808b042a 0x1904323866306ba)) (q (w 0x27dc33540318ffa 0xa7420c837105be 0x248c19985d7053e 0x30e3fe8a551306) (w 0xd741b389410ef1 0x4429c83f1087e 0x2af404640cf898e 0x1c64061408d934e))))) (q (q (q (q (w 0xfc43a987a30ece 0x42c3e840c38a72 0xfc430d80c30f12 0xb0c00880eb0a72) (w 0xc2061c0cf098e 0x47c3798ab50a1a 0x112c1638a95106a 0xb0c061816502a2)) (q (w 0x4401f803d098e 0xb1c08786c08063 0x30c0b2816f0062 0xed445140318022) (w 0x1bb2067c40107fe 0x33c30586c10216 0x181c4c781e103c6 0x11341b3836d06e2))) (q (q (w 0x2abc323867b0596 0x1bcc37386f1156a 0x5bc0758031058e 0xb0c00880c302ca) (w 0x25c14f88e88023 0x2a0414a82930476 0x15fc3d3876b0f72 0xc63ab80fd0aa2)) (q (w 0x1fda05cc1810171 0x1a5c0188a5d06ba 0x26a4061c4470efa 0xdc3ab878d0932) (w 0x19ec2be87fd0c1a 0x83c23a8348819f 0x2a043be84b500d6 0xc5419483250f72)))) (q (q (q (w 0x47e53786d881d3 0x33c07484130862 0x16cc48b82c70dee 0x19ec2a889ab0bee) (w 0x1ec416184c70eae 0x126406140cf8022 0x1e3416386f70b2e 0x183407580370eae)) (q (w 0x1ec433d857d0ffa 0x30c087811e8187 0xb0c00880cf0eae 0x90417d84848187) (w 0xaf424a89230a5e 0x17c443884030832 0xccc01886570956 0x3f4032805f133a))) (q (q (w 0x1bdc24c89a9105a 0x1dac390878d058e 0x197404987570f4e 0x19ec303857d0ffa) (w 0x260a018c6770c4a 0x196c29c80310b8e 0x44c08188248063 0x203c14080ca819f)) (q (w 0x17ec2c38379092a 0x19402f8567000a 0x165c09d805900d6 0x15f419c80cf0dee) (w 0x1c8433d89231306 0xc407580930ed6 0x131c12a80c30cb6 0x2b0c00887b10586)))))) (q (q (q (q (w 0x165c46340118022 0xe7c2834031817a 0x5bc0b286c08187 0x33e0b286ea8197) (w 0x1b8a074c4310821 0x228413c880f053e 0x47e3fe85d70502 0xdcc3f08a3505a5)) (q (w 0x159a0b9c7fd0bae 0xcc0454215812e 0x90645b87ca8067 0xb2e3fe860d12dd) (w 0x2fc13e814912b1 0x1943c080b90d7a 0x1bec3f2882b00d6 0xdc3d5876f0e52))) (q (q (w 0x1e443ad829d053e 0x15f4165869b058e 0x29542a885b30cf6 0x19ac3ad8a6f0dba) (w 0x2e63e187fd0bae 0x1f3c25a84751255 0xca43c087bd149a 0x10c42098315064a)) (q (w 0x17dc48b86dd0172 0x1f0c33d89ab14de 0x1d6c3da82410eb6 0x256a05cc0110586) (w 0x66c104849311a2 0x17c4ce81490c76 0x1bec07e882b0666 0x1eac3b78729058e)))) (q (q (q (w 0x1ff432088b70126 0x15442d9867b0afa 0x1d6c52a829d053e 0x1e4421885be817f) (w 0x22dc36e87cb017e 0x2e4333875b14de 0x443da87c30586 0xa7c14e85ea8173)) (q (w 0x2fe2bd82d109ce 0x115430c86130bc2 0x175c05f85928483 0xd7412040bf8b1a) (w 0x1eac3b787291282 0x2fc4ed42418eb6 0x1ca4120878106ce 0x1e443ad87ab0ede))) (q (w 0x106c36e81050df6 0x1e444c18419083e 0x1f0c05c82c30f6a 0x232c50f40bf8022) (w 0x1bec3ad86dd0542 0x483 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,5030631862444457987395752072847454),(9,8264979081079198007328),(15,62871485144761566481203340),(16,14094033031),(18,1035943376841785487),(21,1044962122311057576),(24,453133812519817181157262573592),(25,62871558931738411075223692),(32,657601420891979800),(36,9335137998015013798060),(41,1040455772629549190),(42,1035951071812124711),(62,4722636731285699297306),(68,435805674616520401644369838214),(70,69520909225556702613569670),(82,120410617364630),(87,567622228614437842636289078378078121730074),(92,41210936217145000570642789375203328032),(95,337599989490938509242352393866347610357792),(97,134156727787698),(101,86871888371745),(103,927828391167115297),(105,120406859235475),(116,1139531116342124698),(127,1338782645162543749576811622776838),(128,14955417426364607916704153666395979791),(132,707150362641645626),(134,1134987379708313724),(142,7490215850328657715346),(143,1427412406487327687495065950492899007518736409),(144,1121528813870399654),(148,16980254908),(160,120407194779795),(161,128657491878089),(162,16174973104),(163,1058470170803519626),(164,255045873673483131460744527882),(166,1878064273109434418),(169,8855148809893817745441),(173,986402131404865678),(180,5866749245605387747352),(182,8634058074443668545626),(185,11693362429860800012908320216403574319114350755857),(194,123709823328401),(195,1139531116342476954),(196,80273610948643),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,99515601338502),(208,343045836893947557797580238997572656742534),(210,194620672491619),(219,6125540270295956658545212006924322),(220,1044962120432017577),(222,100066833784966),(223,126456052383911),(224,126455112851590),(243,10994736881380184383498),(244,102266125508746),(245,128655344107691),(246,98416425255046),(253,120410080870554),(255,129206173704365),(256,5111711970866114490478215791067284),(258,127007083511974),(266,117570471157442691138142214),(268,986402128183541899),(271,127008761307302),(275,11289668611578937106450),(276,36272091640008663909163026),(277,2312442300355490579888528234397714),(278,1139544311555612853),(281,8966135553747634798738),(282,1089973376620331187),(283,1089971177462849682),(284,1089973376486105234),(286,11142887389289425362958),(288,614088988508896522088261550112),(293,1094496219781808306),(295,626472622208528155051216830672),(296,15503884487),(297,95),(307,1085494517883805879),(314,1396182408629731369),(316,11806492700365566509081),(321,8966135548799832473746),(325,1360120626530181134),(326,7505387856700126030729720984199195),(330,11585037213481465954335),(339,1013430876397363345),(340,15089999657227509891106),(350,11693128267952328516968421654941692877676149358607),(351,138551150198940),(352,53332622630937),(371,1837511533753065478),(378,13651113095330943262770),(380,1121528814205788361),(382,891425031574052344718489354278),(384,1878064824006098994),(386,9150666051479267508390),(387,1121528813870252208),(389,986405430275653771),(390,87421308977176),(395,57491443542417847953778846112267059206),(397,29058482214),(399,12175256455500821782538),(400,12175328513094859710474),(409,38689205319406831163146266),(410,1630361895557636173),(422,11437499272096421175334),(423,1630414672719790122),(424,127007485771918),(426,132505379922122),(437,8929151952371149840465),(439,133605830647955),(442,113260302041103),(445,123709286916303),(451,123709286916241),(453,1085491220019667089),(456,8855446075509857976462),(458,1094498968963309715),(459,576512433376919584),(460,1522266157712302098),(461,1801502528748806162),(466,14228799638),(475,174245177351909006016041879820547788390432),(478,1103511116020621519),(479,116562125308046),(487,576504185160458262),(498,1121528813467697312),(499,1116992773615460380),(500,2039961),(501,1139547610023592096),(515,76473708765672976156090523),(517,1035943376841785478),(519,8117553796212875042955),(528,123315045737123898500644930),(531,123709890977992),(534,1139544312226996437),(544,12987052816778052313120),(545,316941969902744220258676195350),(546,100948885029553636389298190),(547,10551947470165694996497),(548,316950433269001833483510186016),(555,3579091732099429261343),(559,194621209395299),(560,14832779414),(562,15705358563),(563,16242229475),(564,16242262243),(568,206716776947813),(576,124807925784691),(577,1040455772025569414),(581,134156727894235),(589,117570471193471488694116358),(595,1085481323207401670),(612,1139544862251368668),(613,277331515939561726010775109666),(614,2515288693821595256373964144181282),(615,13429788193594314162220),(618,1139539913106366621),(620,7600896314770914394139),(621,98968060395688),(622,133605831172274),(632,8892393620597372199057),(634,9298276032309361516649),(635,940873120095320660024565923891),(636,8855274911783164182555),(644,316941061880101345989023178766),(649,4722848419710847377458),(650,104575551798932480008347677),(651,563001634427650090),(652,563009333223710776),(653,139104530219221),(654,921139219441970303187357696050),(655,1139547611231649980),(659,9150688575525389566132),(660,1085495068646342832),(661,76171292762269287508795548),(669,986399382491603083),(671,12765628834750780792858),(673,16616688737389691836617105506075492358),(679,1089970077414260850),(680,28992077918),(681,4612231017210527318076),(691,14351864145614343323654),(692,981872140075745370),(693,14499438098204019736582),(694,85771571437601),(695,14315123789751604543522),(696,14315123807345938333762),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,3449143),(701,3481969),(702,3514655),(703,3547451),(704,13651153631026661179442),(705,3186959),(706,14462490561363849658374),(708,109417121718520516639801386),(709,175930249535520),(710,3383583),(711,2842911),(712,2547999),(714,1117015865104793657),(715,4722789838828884672534),(716,14647165183078376472610),(717,14794739135668052885538),(718,3187043),(719,1914089222441812010),(720,837768498281513018),(721,3186987),(722,9298276039463032791218),(723,3350835),(725,576493740471091214),(726,316949224343182218854402555936),(728,20335034462),(729,3547439),(730,3186995),(731,23689740302),(732,80273610948675),(733,8265127720761850642528),(734,1094503917638443174),(737,1292563883072208918),(738,3547447),(740,8265123232005697019962),(741,106691282672723124969152526),(742,113812742258830),(743,981868288160776225),(744,2515266397298923014271456770277404),(746,80273610948709),(750,1139543212648366256),(752,3547457),(753,4722789852024635015190),(754,38689795660256485818630176),(755,9298276039463033012434),(756,15052993570294320398402),(758,3187019),(759,12212194965348715659298),(761,3383631),(762,3481935),(763,3514703),(766,8966153560996902494342),(767,1094507216374653129),(769,3383643),(770,175929980878873),(771,3514715),(772,32342344752912628957028366),(773,711649014735487006),(778,4169432588352093806624),(779,1058466323049701515),(781,1035908187906162790),(784,1630427866859126826),(785,1441222253462396945),(786,3449191),(787,3481959),(791,1139547611231781052),(792,123157516910649),(793,3481963),(794,8486321992267675230262),(799,1089951383434608754),(801,139104060244156),(803,4722911480553876996176),(804,13208413754460270772294),(805,133604756594739),(806,1058466873409249419),(807,3416435),(808,3449203),(809,12987016787981905813536),(812,4125806661722910743014263376384913609589063714),(813,1080944184179867760),(815,41210611589635994111928269727030771744),(816,127007486197902),(817,1657391190910009447),(818,702641815480746012),(819,1116972981198831736),(821,175929444204576),(822,1139543212648267957),(823,1121528813870096557),(824,62128917282895),(825,1657386792527863887),(826,15200693646216236204092),(827,28186771550),(828,28455207006),(829,28723642462),(830,175930249535544),(834,68725987041312),(850,684627416971264024),(866,11806492700365767835677),(896,819735405792378934),(898,837749804301860922),(900,1139543210836074669),(902,927821796849270862),(904,981864992377716826),(906,117111881121927),(907,1896078671618916402),(909,133605831188693),(911,133605831123122),(913,23879015370781403396653070),(915,1053969321029140687),(917,121509927673995),(919,1008886590141939808),(998,13429788191944845393964),(999,12322934001327489499206),(1001,196819561537571),(1002,1736913),(1003,113813011112078),(1004,123160135155868),(1005,2629919),(1006,53332622934041),(1007,9150621011627119288416),(1008,70375052902432),(1009,10551947470165694996502),(1010,708176663915671796788658708502),(1011,6510313497),(1012,38689094467773164385648654),(1013,3449209),(1014,4665494006917892983032106361028630),(1015,3088753),(1016,8264979067335235330075),(1017,1736857),(1018,3383599),(1019,193520556703775),(1020,1139544862318485692),(1021,38689205256323997699883030),(1022,27717009502),(1023,3088695),(1024,576527280542302264),(1025,4722803383716721328160),(1026,576514084926259232),(1027,139104597409853),(1029,11584825526706189361181),(1030,38689869460746878073749542),(1031,576527279736995896),(1032,1058466873409683663),(1033,1117024664487215302),(1034,133605428519114),(1035,116562125701262),(1036,175929981067296),(1037,116562259992721),(1038,132505379938449),(1039,3547423),(1040,129758144512043),(1041,166033168457770),(1043,28411306458600357314609166),(1044,1080949679992578107),(1045,10551947470165694996494),(1046,10551974509357457203214),(1047,990912328639144093),(1048,166033436925966),(1049,11142887365098558701582),(1050,123155906691105),(1051,15200662105624205197344),(1052,282280554095039643588122443794),(1053,1396182408629731366),(1054,1139544860908757149),(1055,1657391190910009385),(1056,3468177054636011896846),(1057,10551974489564368805902),(1058,1630362445917470779),(1059,1139543212648366288),(1060,1139547611231568050),(1061,1139544860908814445),(1062,3514721),(1063,436900847075950624),(1064,2028404386284037923462673126735878),(1065,16644964481),(1066,127007486197841),(1067,316941969976585272188058812448),(1068,3416379),(1069,2580767),(1070,1843353),(1071,139103322218696),(1072,153),(1073,133606435250377),(1074,3481903),(1075,133605830836371),(1076,1058466322915647630),(1077,3383607),(1078,133605830836307),(1079,86441664356074460052430873),(1080,12765561280205473407007),(1081,576517383460937742),(1082,14020088512500852293692),(1083,3416445),(1084,5801348568476083368658189708673056),(1085,1094504467595583658),(1086,2892111),(1087,1139543211977187537),(1088,3416411),(1089,114363102470286),(1090,2744607),(1091,16644833409),(1092,990912328639307915),(1093,138548934582331),(1095,1089973374874959933),(1096,13208413754460270542886),(1097,1139543211507310793),(1098,1441220608355901472),(1099,28723388447),(1100,8634085096041432768608),(1101,132505111175335),(1102,9150670557827942449320),(1103,4722789838828884639758),(1106,120410079993883),(1107,14228775111),(1108,544999334170386526),(1109,11585118287070851473434),(1110,563016481593081912),(1111,8892393607397393236000),(1112,113813010628743),(1113,1441214006856777753),(1114,4722848418613416312911),(1115,68725785452576),(1116,576512433309614109),(1117,9298276039463032750258),(1118,4169401060405050540064),(1120,13208386729564038815782),(1121,1058466322848104590),(1122,1117021357562339383),(1126,1396172513092231218),(1127,136349642858551),(1129,13355924648408021327914),(1130,9335169527061702738093),(1131,124806650757288),(1132,98967590600871),(1133,132505379938511),(1134,1612345298024710199),(1135,129207784136843),(1136,1058466322848465038),(1137,8264857500385557954656),(1138,8670987648569691422859),(1139,1441222257623359520),(1141,824256599484973113),(1142,9335169527061367193780),(1143,13872528070709923864632),(1144,1139543212648317098),(1145,810742502202212376),(1146,139104597278893),(1147,111834973357709642949214290),(1148,792358097817877920942007975968),(1149,1139544862318485724),(1150,98967926169768),(1151,927840490828922958),(1152,13651108582383788974135),(1153,139103053766856),(1154,1139531116342493384),(1155,1035941176207327271),(1156,981870484633411611),(1157,9187564043226314096808),(1158,8486484121854260568154),(1159,139104060407989),(1160,11585073225236054728730),(1161,13355929156955451023419),(1162,8265123242997524987979),(1163,3416427),(1164,1053944579600334891),(1165,4464548966684787605536),(1166,13355960682153647882282),(1167,7707939643711617773674649356976188),(1168,139102985756733),(1169,544988887534665760),(1170,1085497268072218825),(1171,711654509138894875),(1172,3948013091777675517969),(1173,70375052754982),(1174,1117019163639873575),(1175,1085494517682217105),(1176,1058466323049865370),(1177,133605360877718),(1178,1139547609218121885),(1179,133606300934298),(1180,123709152682134),(1181,1728712),(1182,15101190294),(1183,133605361270938),(1184,114363102093451),(1185,14094229639),(1186,1810632),(1187,1810641),(1188,233104854622302),(1189,1843412),(1190,113812943978638),(1191,9150670557827942711496),(1192,2007240),(1193,225),(1194,115462613680263),(1195,120410819149978),(1196,50180385245267462592221979176201240582),(1198,2040033),(1199,8539496120686536751460354921783334),(1200,14832779287),(1201,7505387898412236316570225952514151),(1202,1914089222441615402),(1203,132506252378321),(1204,11806492700915456532505),(1205,16980476117),(1206,1008919572671356943),(1208,5111721883152100232447106416328852),(1209,133605428519066),(1210,11143175551487534530598),(1211,66526762164256),(1212,1058466322915647686),(1213,14094508182),(1214,819734300642762767),(1215,10589007612394208985120),(1216,1121528812594897041),(1217,576514084926357536),(1218,4722789871818260496410),(1219,986402681496150155),(1220,563003285842837578),(1221,16616688732437931716369072554770653190),(1222,1053963273782313166),(1223,4722789854223926640666),(1224,1693488165703123065),(1225,13356005721448725102666),(1226,117570471175457090184601610),(1227,1135039612953886928),(1228,1139534415548350624),(1229,127007687565462),(1230,14942159955973921456143),(1231,38689205310399632243949594),(1232,936862535235395729),(1233,38689205256349839109177376),(1234,307042983687456028022492430370),(1235,126455716831366),(1236,38689094625413994817773590),(1237,27918336094),(1238,4722929486155688968221),(1239,1013430876397346961),(1240,23287824478),(1241,4722789854223926706202),(1242,4722789853673566847002),(1243,166030215585830),(1244,1139544311153205436),(1245,114363102478471),(1246,19260588046),(1247,1950088878576943126),(1248,1008893188419747873),(1249,1040455772629557383),(1250,1139547611231781084),(1251,1414189110893436978),(1252,74961665912330613857640519),(1253,1062978719844090062),(1254,1121528814205984976),(1255,72845455256526777952116878),(1256,70375052869664),(1257,20605488376131206670254114306051637282),(1258,1085497268072161425),(1259,127007687368839),(1260,8486484144393913065499),(1261,10551947481162623221791),(1262,7383693401798483610300883088785451),(1263,436900847075942429),(1264,139103053611165),(1265,9298276025712023183453),(1266,1139547061408858332),(1267,1441222253194059808),(1268,132506655146185),(1269,1666456664482406450),(1270,117269494108169190139822114),(1271,132506990485703),(1272,132506990485680),(1273,132506990543049),(1274,16309305557),(1276,136351656902713),(1277,103916332474506),(1278,1094503916765421707),(1279,128656484958379),(1280,1139543212648169673),(1281,139104396075209),(1282,1396214294534086678),(1283,10551960991959693385750),(1284,1085491220020101280),(1286,1116992772810154000),(1287,132506252443808),(1288,16980386013),(1289,121510733349021),(1290,4722875442960160907296),(1291,13651113095329265180691),(1292,995365892903387168),(1293,1139534415481405600),(1294,249),(1296,11806492736649853075488),(1297,1094495670428213395),(1298,13466420430076284846086),(1299,4722888963654916227154),(1300,1139540462862180509),(1301,111230510556028852398596199),(1302,8634058081589755764803),(1303,623989486508621505119818039328),(1304,127558852821199),(1305,129207314849999),(1307,235304078770208),(1308,921139219441970303187357958226),(1309,986399382491603098),(1310,1058470171206344843),(1312,6863008500583537827867),(1313,1008927827197239452),(1314,13208413748962376736809),(1315,100066833784975),(1316,8080601732130087682126),(1317,1058460275534053515),(1318,1117021362931564587),(1319,132505044336841),(1320,16980517099),(1321,62870378371646739346210952),(1322,62128715694112),(1323,38689869402176441069002778),(1324,1139543212648112304),(1325,1135043461848514770),(1326,1058460275534078091),(1327,7711459685072970612876),(1328,13355924648406880313355),(1329,133055538421906),(1330,1044962120431968425),(1331,1117005969499996217),(1332,100067437764751),(1333,5903674262249538740366),(1334,927827291655487521),(1335,53332622663709),(1336,539769061058762446553242501160),(1338,9298212975316300472413),(1339,13208386729564038815799),(1340,113809520967815),(1341,123615100291544634567647238),(1342,777502516148493539412584661112),(1343,122407096840658888262115334),(1344,1080992565912535083),(1345,133606435250389),(1346,1139544860908757171),(1347,120960977551507),(1348,708177872841491411418101317646),(1349,927843788423381007),(1350,139102986313901),(1351,1908948),(1353,1080947480969617441),(1354,86871619936289),(1355,708167596529302829302966124568),(1356,981883686357368922),(1357,8670987648569691291786),(1358,9298140900131283918875),(1359,92369178402950),(1360,124806851911818),(1361,114363102011527),(1362,3948013102774603743263),(1363,1117024664487215311),(1364,1135035761441079339),(1365,5801308950768048777618012655312918),(1366,9150593983438795243670),(1367,4722911480553876996152),(1369,1094495116645810315),(1371,104576031414278396255363101),(1373,9150679558426973110419),(1375,837753100084658209),(1376,21270183481376438201777797425342464032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2487139,get4 s2487139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2487139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b741508a550f85 0xb0c3ad80bf021e 0x20aa05fc0b90022 0x15f420c8371057a) (w 0x19ec4c188051352 0x24c3d5876f0e52 0x1e443e182c70df6 0x4405f86670eb6)) (q (w 0x105c42742bd8586 0xa84120840b1022 0xaf4089810b0dba 0x28405482c30eb6) (w 0x2e400880bf0cce 0x59416386fa8173 0x2b0205cc0110172 0x22b4297827f092a))) (q (q (w 0x2fe33b87eb0a1e 0x26940fa83f9131d 0x9fc22e8845096a 0x29d439687b704f6) (w 0x1d7455487c913a2 0x106c34289ab122e 0x3f435042419306 0x36c30280310d52)) (q (w 0xaf63fe85d701c6 0x1aa2165c8610d41 0xd3c1ab42df90c2 0x1adc54b845d03c6) (w 0xb7c415805710c2 0x15f416386050596 0x245c3fe85d70cf6 0xb2e491835d1356)))) (q (q (q (w 0xbee05e80e30fd9 0xd3e30288610d69 0x47c1b9c8610d75 0xb2c3ac876d0e4a) (w 0x260c20c841b069e 0xb2e16187fd0bae 0xaf41a7ca630815 0x34491835d147a)) (q (w 0xaf616182cb08ce 0x1b84374811f0d41 0x1814354437f8dce 0x36c17d837f1352) (w 0x10643fe85d7017a 0x5ca17dc9830836 0x1dc434e84190836 0x248c3d6875d0e5a))) (q (q (w 0x1c0a0b9c6851306 0xdfe0c6818f136a 0xfc63df82950df9 0x26d414d83f90b11) (w 0x85c20b81e30a26 0x18143f986a887f3 0x16940468268887f 0x2a2410b804d00ae)) (q (w 0x11941f886df02e6 0x15442bf867b0afa 0xd744c1841f0d0a 0xfe443c43f19246) (w 0x3c0e7821304d2 0x13a427784d7134e 0xfc411682e3061e 0x248c17d835d087e))))) (q (q (q (q (w 0x15f423280b91306 0x245c3fe85d70cf6 0x50c171422d9356 0xb1c4fa822c87e3) (w 0xaf616182bd08ca 0x13544a784a5001d 0xd74268866d108e 0x248c3ae84170b92)) (q (w 0x2e422586851306 0x29744ed8782801f 0x19ec2be81730dfa 0x3c163892306ba) (w 0x3e34282c3057a 0xd7447d8991108d 0x260c49187eb082e 0x2e400783f98cee))) (q (q (w 0x8bc433400f857a 0x1c3215ec4650e0a 0x25ec1d5860b13b6 0x27d417d82e30286) (w 0x119400782bd058e 0xb0c33d857d0596 0x23c40fc88d4857b 0x218435f42cb8092)) (q (w 0x1cb43b8811f05f7 0x106420d87b70eba 0x112221fc9830d0a 0x10fa23ac50f0546) (w 0xaf416184670596 0x23c445d443f8172 0x6640ca819d032e 0x6544308aba832b)))) (q (q (q (w 0x2e422582bd087e 0x11d4086400f801e 0x93a0cec7050c7e 0x260c402841706ba) (w 0x245c0f184b10982 0xb2c3c5845d1356 0x1c3c3a680bf0f26 0x2e423387610f0e)) (q (w 0xb0c007878f0f12 0x1ff42eb88f8849f 0x10fe22b87e0857b 0xb8c37681430ee6) (w 0xfe4232851b058e 0x2e43a688b70f26 0xb0c007824f0287 0x7340ea8268801f))) (q (q (w 0x73626885dd113a 0x1220eac269134e 0x18fa1fcc8f103f2 0x186c0c485b9017e) (w 0x2a3c4cb41898baa 0xd7405c800f073a 0x6240864457900a 0x105c22b84108313)) (q (w 0x62222bc00f1306 0x104420983a90652 0x62600784571432 0x1ad435d89630d6d) (w 0x70644d81c088af 0x8e423ac2471509 0x36c0e082690156 0xaf4135828108ae)))))) (q (q (q (q (q (w 0x201420b835d0822 0x19dc328800f1306 0x119c16589ab122e 0x25cc16180b90312) (w 0x4320c4ca19001e 0x1e4a11cc7110d0a 0x1d843c4878f017e 0x1ff432e824108e2)) (q (w 0x2e426f82c306fe 0x1c4205fc18901d6 0x10942a9419d833a 0x199431f810d055e) (w 0x90608881190236 0x78c55489ad0dad 0x112c517888b131e 0x11c6075810f08af))) (q (q (w 0x121638288b70219 0x11c4242810b08ad 0x62405f824101d6 0x119c46f8188817f) (w 0x7041344241817e 0x20141ae89d104d6 0x67405c80a1014e 0x6760c482c30482)) (q (w 0x112c517888b0fc1 0x119c46f84850216 0x62405f82c3033a 0x181401888ea817f) (w 0xb1c0cb8193057a 0x1ff42eb80eb1282 0xc414082bc833b 0xa6c20382688483)))) (q (q (q (w 0x70415e87e104d6 0x6744c680eb0482 0x92415d419d858e 0x2ab413483c30a92) (w 0x279443081c109ae 0x29c05080a90216 0x201420b835d033a 0xb0c22581891306)) (q (w 0xb2c05c80bf049e 0x2e423380bf0586 0x4c40738268817f 0x85c0c0808d0116) (w 0x5cc35f80310536 0x41408f8293136a 0x1dc455484170832 0xf401f875d0f6e))) (q (q (w 0x260c22b857f06ba 0x201419982390d0a 0xc6075837f0aa2 0x146c163822d0249) (w 0x62416181430062 0x6241b78465017e 0x1032018c465017e 0x13740cb80471432)) (q (w 0x1194018836f074e 0x1032018c189017e 0x12f426883a70a56 0x6540238045021e) (w 0xc405c81890896 0x7fa022c00f017e 0x73c46b8a8d0812 0x23629181d5039a))))) (q (q (q (q (w 0x141c04681a10815 0x29c05080a906de 0xc40c480b9008a 0x19fa007c00f017e) (w 0x1baa018c17702ea 0x2972022c6f50a7e 0x2804171408d8706 0x5bc33240bf903a)) (q (w 0xb1c4308a9481cf 0xb2c526400f801e 0x1d6c2c5820b0f96 0x293418a891c823f) (w 0xb2c1c183570f7a 0x1f2c02b869b0f02 0x22dc416844713b6 0x15f448b82c30eb6))) (q (q (w 0x2e43c8867b1356 0x1ed416386fb02ca 0x49600787c708ce 0x47a098c383130d) (w 0x10fc3c0411f80b2 0x1d6c08f869b0262 0x15442eb85b30586 0x1bec0b280b90ffa)) (q (w 0x3c2338667058e 0x85c4364125824a 0x1ef418a82950806 0xe0c046835708ca) (w 0x276c02b869b0f02 0x1d6c07e882d088e 0x15f4303857f0586 0x59405c867b0aa2)))) (q (q (q (w 0x1e4409282c70df6 0x1f82046c00f0cce 0x56c02b813b0516 0x16cc33d857d064a) (w 0x2f449941438aa2 0x15f40a18781140e 0xb0c3ad81650cf6 0xb1c37d8125011a)) (q (w 0xd5a046c00f0cce 0x1e0416583830662 0x276c34d87cb00ae 0x1d6c08f88b7105a) (w 0x15f42eb85b30586 0x1e4433d87fd0aa2 0xb1c37d81650172 0x3c233808d001a))) (q (q (w 0x23406f80d2823f 0xf14171411f823e 0xeac06f80ad12f6 0x236046811f045e) (w 0x7a208fc0df1265 0x49627684bd03fe 0x2438a83af12a9 0x30e29080c28287)) (q (w 0x24e20adc04306b1 0x20420b9c37b073e 0x20ea0bbc9790792 0xe8c4c641898362) (w 0x676162875a832b 0x1cfc36388ab0e61 0x70626889ca8343 0x1dea0e6c9b10a7d))))))) (q (q (q (q (q (q (w 0x1a020e7c78b13b6 0x1dd20eac16102ae 0x25c41c40cf819e 0x8e60b286ec845b) (w 0x1ada120c15d0d3d 0x94c4c1424982ea 0xaee4d88514849f 0x114a1bdc253116d)) (q (w 0x94c1b4805d0b96 0x1ac40b8869086ff 0x16c410740318062 0x1e121d1c2530362) (w 0x84454c42398472 0x7343cc44078426 0x9020e6c2530eea 0xf0421c424182ae))) (q (q (w 0x2a544c1440992a6 0x1dcc1b3878c887f 0x1e144ed86ee888f 0x11c612987fc88af) (w 0x121612989830f09 0x1e62249c7dd0d59 0x2adc36842498492 0x12162e78484892b)) (q (w 0x32c36881570ddd 0x245443886ee8197 0x28c28544998f32 0x26c424c44a58506) (w 0x146c21d449984a6 0xaec36844c788c6 0x280c17142bb84a6 0xf04508843a8a2b)))) (q (q (q (w 0x78c310452b8812 0x245c1c9850d0a06 0x1dd44d588b51002 0xa041298799122a) (w 0x105c3cf88610d62 0x10242958435110e 0x14fe3f386ac8a5f 0xe4c22d84a508c1)) (q (w 0x14fc18c88b5096a 0xa14430824903c6 0x26ac48b84171306 0x10fc44382c704a6) (w 0x10d4443841710c2 0x14ac204852f04a6 0x1e144308484887f 0x221c528843f090b))) (q (q (w 0x102420b852b086a 0x1e6424a8774887f 0x105c4d58a111102 0x1b6224ac40904a6) (w 0x260c536867102de 0x105c24a84a584a6 0x26ca24ac43f10a6 0xa841c988a90c96)) (q (w 0x1e6c15d879701e6 0x94c429879f0da2 0x105c24a84c7094a 0x1024508843f10a6) (w 0x1e144ef86ce8577 0x102420b8a110576 0x178c39c42bb84a6 0x141c05e80e3042e))))) (q (q (q (q (w 0x20041c9850d08c2 0x1dd420b8499116a 0x1ac414082530f32 0x2abc3cb44958f3e) (w 0x1ac4140849510c6 0x1e7c3cd89e110c2 0xaec21a843f10a6 0x124a24ac2530812)) (q (w 0x2184249ca930ce2 0x260a24cc2531306 0x218412988530926 0x121421f8417092a) (w 0x10fc42982bb086a 0xb4a15dc409082e 0xf6c3ec443f93f2 0xf7c20489e10576))) (q (q (w 0x94c3f042bb8576 0xe5e1298396890b 0x90435081670d81 0x1a1a249c3dd0483) (w 0x92a24ac6930362 0x14fc3ba424b8776 0x1d3c342875c8777 0x84410985a0894b)) (q (w 0x1e7c4bb8738898f 0x178421f452f84a6 0x14fe12984510c32 0x14222c3c25312fd) (w 0x18c437786b100d6 0x1ac40ae82530e72 0x2afc00945098dde 0x9cc4af40138e9e)))) (q (q (q (w 0x164e50884088b13 0x105c3ad88610025 0x1b9c54586088b43 0x28742d045a58e96) (w 0x197a2c9c2bb0b26 0x218c4f045a1891e 0x94c33b45b18812 0x94c2e18a068b7f)) (q (w 0x171405e8a048b87 0xe4c2a884610a16 0x171e1298417116a 0xb8a2e4c25312ed) (w 0x16242ed45cb90c6 0x123c39a89070cd6 0x5ac34145d58ef2 0x17543be45dd8d82))) (q (q (w 0x16222eac78114ce 0x1e5c3ef85db0362 0x17ae13988bd0cd6 0x1cf43a0848f0c29) (w 0x5bc3cd45f18e72 0xf841dd46098db2 0x170c1c989608777 0x1e642ca86ef116a)) (q (w 0x182e44384170f0a 0x25c37680ff0089 0x63401c806b00d2 0x824106883b04c2) (w 0x175c3fa886b0c06 0x116516827305a6 0xbb424f8489034e 0x210c43086bc81ff)))))) (q (q (q (q (q (w 0x3fc37d806b0b0e 0x127c24481a70c16 0xbb444382bb058a 0x1e7a07fc4170776) (w 0x3fc24c825312ee 0x10d44438127082e 0x164c204852b13c2 0x27841f0853e81ff)) (q (w 0x3fc20b84350e72 0x10242958435110e 0x94c4bb878081ff 0x1ebc0d880448777) (w 0x21843574045824e 0x1bb40d885c3018a 0xb1402285c70f12 0x221c15d841704e6))) (q (q (w 0x1162328409086a 0xeec02289830f3d 0x14ac21a8887082e 0x94c2c9840901fe) (w 0x1144c18738808b 0x14ac21a8887082e 0x1ae2022c2530812 0x6c42e180c507c2)) (q (w 0x9cc2f587b10dee 0x1ac2db40ff882e 0x1e7c49686fb0ca6 0x3fc2f843bb8f86) (w 0x218c2ea82c50776 0x10dc20b80450a2a 0x164c4f08435110e 0x1422022c4090a56)))) (q (q (q (w 0x2a5207fc2c507c2 0x33c2c980ff07c2 0x1e7c0b286fa819f 0x278444380ce81ff) (w 0x10d40228593058a 0x2612022c4090a56 0x134432140cf84a6 0x11650e80448777)) (q (w 0x28443a782c70b49 0x1d3402284090d92 0x4a24cc2bb0eaa 0x10d44f0875b07c2) (w 0x102415d84170932 0x4c16180448027 0x1d5c14085a08027 0x218452886a9157e))) (q (q (w 0x10d43a785b10ea6 0x4c20484170a56 0x94c15d875b0abe 0x4e50e80450586) (w 0x16b2022c1d50bb9 0x94c09c41d584a6 0x4f6129813c8273 0x114215dc25308a9)) (q (w 0x94c09d440984a6 0x4fe129813e8277 0xffa200c2530801 0x94c1fe43ff84a6) (w 0x1146129845287fb 0x100a227c253089d 0x94c41b440384a6 0xd16129834488a7))))) (q (q (q (q (w 0xd0a1a3c253068d 0x94c1a4434384a6 0x1156129889e8693 0x213a24cc2530fd1) (w 0x94c456450984a6 0x14ae12985e28a2b 0x154229fc2531001 0x94c4d5455184a6)) (q (w 0x1686129867a8b27 0x26d22d2c2530cf1 0x94c2cb45ad84a6 0x16c612988048b2f) (w 0x203228bc2530a2d 0x94c51345b784a6 0xb0612982c08b87 0x277a2e3c2531171))) (q (q (w 0x94c40145d584a6 0x178e12988a88bbb 0x26ca2a9c2530aa5 0x94c43745eb84a6) (w 0x180e12989228be3 0x2522305c2531235 0x94c289461584a6 0x186e129892a8a27)) (q (w 0xcca310c25310e5 0x94c4c7433384a6 0x192e1298a6e8c87 0x295a32bc25314a9) (w 0x94c1db465f84a6 0x19961298840876f 0x1112336c253104d 0x94c407444584a6)))) (q (q (q (w 0x19de1298aaa8ce3 0x179233cc2531359 0x94c00745e584a6 0x19ee12989d0801f) (w 0x2e2224c2530891 0x94c00840b984a6 0x1a061298a148023 0x26a2323c2530c8d)) (q (w 0x94c503468384a6 0xaf612982bc8d0f 0x232370c25310ad 0x7fc276408d84a6) (w 0xb143ac425389a6 0x1b8e163874289a7 0x3bc31187db0275 0x1bb603883588c47))) (q (q (w 0x1904228833d09c9 0x1d0a378c36d0c1a 0x106c22846f38586 0x3bc09d470d86be) (w 0x1f464de813c8e2b 0x1f662c6860d0575 0x150a3edc1c50411 0x25401d801d038a)) (q (w 0x4f409d820d0416 0x7611f881f0b66 0x114201dc3a91335 0x162c3e6454390fa) (w 0x1f6c0db47dd83c6 0xb4c00e82d0836f 0xa74166401d8bc2 0x7842b9819b04da)))))))) (q (q (q (q (q (q (q (w 0x82c0d481af03b6 0x6be2f085b3041a 0x53c02b87db8aa2 0xdca3efc0930206) (w 0x207c2a847e182ea 0x1fa621a89988fcf 0x1e723f6c3ed10bd 0x164a3f9c7e110ba)) (q (w 0x19f426947fd90ee 0x57437c84710bae 0xa042ac87f30d76 0x1f843ce895d0f8e) (w 0x212a269c7f30d76 0x190416684e50536 0x1f1c23882810bae 0xe1c1e1895d0ac6))) (q (q (w 0xe2c22c87c106ba 0x54426987c9086a 0x1f843ce815d0df2 0x59c36d81710d32) (w 0x4aa1c3c7f30d76 0x16b21c5c04d020a 0x9c437144d383c6 0xe1c16946e38d76)) (q (w 0xf8c37184710bae 0x1f8603587228dc7 0xf040ba82810579 0xdcc4a9879d0aca) (w 0xdcc50e87c686e7 0xc24181897886e7 0x163e2c784028fe7 0x4ea267ca25099d)))) (q (q (q (w 0x1bba2fcc5f9103e 0x200634887991252 0x200e50e8953110d 0x2512402c2210ead) (w 0x224c42f480985f2 0x7940ef84ce901b 0x133e184838e83bf 0x203e0fa81f30525)) (q (w 0x2632412c2c70e81 0x17e41a2482789a2 0xc5407587228bf3 0x28a2391c40d030e) (w 0x163c415482d89ae 0x16409d483781fa 0x1d4c31087309073 0x240c2a4423d847a))) (q (q (w 0x1d3c36286d09083 0x105c22848439006 0x17c4ca81389097 0x15ec2d2484f82ae) (w 0x215e2aa878290a7 0x12d2180c3010b25 0x13b2433c18d0322 0x25942d244ed8706)) (q (w 0x21b620e840890d7 0x297a437c01d0aa1 0x12842774087810e 0x21e631985a490e7) (w 0x130c2aa84710ce9 0x15563f681848987 0xaea115c23b0455 0x1304331423b86ce))))) (q (q (q (q (w 0x10cc24f85288ceb 0x95c17e452990be 0x21ae18c886a85fb 0xa5e28082970821) (w 0x140614c89ff0825 0x1cf23fec7fd0a81 0x21f63a2855b11de 0x17a2302c5d70c09)) (q (w 0x17721b0c36506c2 0x1ff21b2c557084a 0x47420844258546 0x55c362411d881a) (w 0x37c072865a8ffb 0x22364018592910f 0x1d6a25ac8790969 0x200c33d487984e6))) (q (q (w 0x1e3407e8756913b 0x22864df8550913f 0x1da2451c2210b59 0x22a616b82db095e) (w 0x186a338c8030ce1 0xdcc3e448ad9006 0xba41c382e306f6 0x1f1a1b9c3590eb2)) (q (w 0x130433182e3126a 0x223c3e489e10a96 0x195c1bd857b0536 0x1ecc3ac88030b4a) (w 0xd641c382f105d2 0x1d0c1c385c8916f 0x200c37148b9858e 0x19ea371c8b90f8e)))) (q (q (q (w 0x78c30d48b984e2 0x93a45dc7590f76 0x1f2421a879d070e 0x200c3ac888f0546) (w 0x200c1c38485082e 0x22fe401886e917b 0xd9c1b589af0f39 0x152c26084e506ba)) (q (w 0x1f24320829b111e 0x1dfc1bd8471090a 0x22f44018759070e 0x22dc02b88be86d7) (w 0x152c26084e506ba 0x12143e486410536 0x1ea43b6837b08e2 0x1b8c37c83870e4a))) (q (q (w 0xdac45e88030eb2 0x3f4461878e86d7 0x223e37186f901d6 0xdac3e0838306e5) (w 0x22de3f3882a86e7 0x1be41c3837300ae 0xdce40187590dc6 0x176413580ef015d)) (q (w 0x162c28c86db057e 0x13043e484171426 0x13a4423854f150e 0x11fc129892f0c7e) (w 0xc8c233807505d6 0xe1c54d886912f2 0x200c3ac86e30df2 0x20c2057c1310706)))))) (q (q (q (q (q (w 0x94e40185510b66 0x1b6c3e48a13121d 0x8442e3837b0a9e 0x130427689ef0426) (w 0xd5c1ac83150966 0x164c48b825300ae 0x1e3c05787bb03c6 0x1d641c3838306e6)) (q (w 0x2be1b587c11006 0x4ea129c05904a5 0x9b4137829f1316 0x19ec242881f0192) (w 0x326401855108aa 0x2654148829d0add 0x126c4f642bf826e 0x214415f85970a56))) (q (q (w 0xafe40185510afe 0x1b8c37c82530f75 0x94e05786990eb2 0x1f2426082a30a81) (w 0x105c21884a713de 0xc8c36d84131476 0x4ec3c780eb01de 0x1b8c37c83871056)) (q (w 0x21dc2eb858d1006 0x1b8c37c80590bb2 0x1b8c02c86f886e7 0x14663f3813a894f) (w 0x1be41c3888f094e 0x1a6412988030dc6 0xb2a253c759015e 0xdf417c892508ce)))) (q (q (q (w 0xa6c268854b13c2 0x188c16887c90db6 0x1b8c37c83870b16 0x129c02b88030eb2) (w 0x2bc34c825306e6 0x2be1b587c10eb2 0x1ea43b6806b10dd 0x1b8c37c83870e4a)) (q (w 0xafa129c77f1006 0xa7c137806100ce 0x175c16882d30192 0x94a064c80308e2) (w 0xef447d40af815e 0x94e1be88db1206 0x4e215fc32311c9 0x1a0a17cc81f017a))) (q (q (w 0x31424c436b818a 0x29641dd437384e2 0x12660358348877b 0x1bba253c3151149) (w 0x150654a86b102ba 0x1b5a2a7c8990f2d 0x200c2d042f585ea 0x1a1c44284988b17)) (q (w 0x1c02780888b8f 0x1b7c38a86fc809f 0x215c3be40898eba 0x286c40684588bb3) (w 0x56c1aa47e78702 0x37c1e8415b91b6 0x2102406c2f10756 0x61a420c2e10a4a))))) (q (q (q (q (w 0x28820c3c2e1073a 0x158c16842e18ab2 0xe2e0bd838a8ac7 0x8ea42bc55710d9) (w 0x1574007423b8ac2 0x11262ab8448801f 0x1bc2436c8891319 0x5741b946f18ac2)) (q (w 0x13e0cf804e86e7 0x179233bc1330ced 0x15740ea45e58ac2 0x15760ab862283ab) (w 0x19e22ecc5d9123d 0x156c32345578aae 0x462b080108ab7 0x77a311c5650cf5))) (q (q (w 0x7cc3ee41df831a 0x19e62b2824e8c8f 0xaf22c4c55f0b11 0x200c16842bd8abe) (w 0x3e296800e85a3 0x1a02212c5590849 0x14b400845598ac2 0x157e427813a8023)) (q (w 0x11e22b0c2730dc9 0xbdc409468188da 0x204e40d8aa28fbb 0x1b42427c7d705c5) (w 0x29444c6486f81e6 0x7ea442ca090772 0x1d3a0fdc03f0086 0x804096488f957e)))) (q (q (q (w 0x1aa4140875a8403 0x1dcc07e874a8d53 0xda42ee46eb8dd6 0x158437d416382c6) (w 0x158643c873086d3 0x21e63a082730f85 0xb8244cc5590f85 0x1f6409d48a584e6)) (q (w 0x22f64b686ee8fb3 0x1df245fc41d0f05 0x2b2463c6f700d6 0xabc3ae48c981a2) (w 0x20f2157c88b0d92 0x22fc3b9483d8a46 0x14ee192853a9117 0x1a4245fc9fb0979))) (q (q (w 0x5ae2b686d102d6 0x148c23a893b0a0d 0x235c38f82e288eb 0x108223ac47509b6) (w 0x108620482bb06c6 0x136e35082810df5 0xeac40684650a15 0x175c166450b845e)) (q (w 0x1ef22b6c80308e2 0x1b22350c73f11ce 0x24243a680f1124e 0x232e26b89248e3f) (w 0x190a468c2a10d99 0x290439b48df83c6 0x1bdc0ab86d891cb 0x1e0444c879e82af))))))) (q (q (q (q (q (q (w 0x17f600485fc9133 0x9b413789b70add 0x78403183a291cf 0x71c0e2847880c7) (w 0x23ae21b89b891d3 0x6f2477c7270025 0x23bc1d3894304ce 0x226c46b85230a92)) (q (w 0x127c4f488cb0912 0x4a41718a5105da 0x175c12b867c837b 0x78c23885130c36) (w 0x95c30d489b8546 0x11c42eb867d0a2e 0x1a7c0b786b08cfb 0x5d40b386d09197))) (q (q (w 0x11743a948ef9196 0x18d439f48f98eaa 0x241e0f188228c6b 0x1fce51987f305c5) (w 0x82484c8030aa1 0xfb42134021874e 0x243e2be858a884f 0x217433f413f827e)) (q (w 0x172a33fc15d02c2 0x93409745cb9506 0x2ee006804d0176 0x139a126c0fd0805) (w 0x17bc18f485390a6 0xc7e237833703ea 0x15442f7c0590039 0x1d3c1bd87a09237)))) (q (q (q (w 0x247e1ce82e2923b 0x2552491c0e514f1 0x124c065492581ca 0xc4c0eb84a88927) (w 0xc4e1c9858083af 0x12a6082806f029d 0x48646c88d70241 0x14c523802714f1)) (q (w 0x218c4a24027843e 0x16064a380130e4e 0xf42431c17b0951 0x140c283847f0146) (w 0x644469871c88ff 0xafc54d4191831a 0x1b8e37186f88a07 0x2be3a182c3015d))) (q (q (w 0x17a237cc8031171 0x93c2d8841906c6 0x22e62d0884d0e1a 0x227213ec27d0cf5) (w 0x9c4057417182e2 0x235e4018470815f 0xe1c44e48d98bae 0x72057c6bb015e)) (q (w 0xf7405746bb80d6 0x14041618236924f 0x4b402880b1016e 0x1460c08111025e) (w 0x230c0288417049d 0x3b42b340518222 0x2de137856f0abe 0x206c30188410f8d))))) (q (q (q (q (w 0x2dc37940ed86ba 0x2bc02886db0556 0xa6c2d0857d0f3a 0x15c33d8657047e) (w 0x1ac3bf806500be 0xe1c3b68551003a 0x200c3d48725124e 0xa6c076879c80a3)) (q (w 0x2de49383870cae 0x126c2cb821509a5 0x1eec45d81c50ade 0xa8c3e480b710d2) (w 0x8fc0288759053e 0x17c02b867b0cae 0x74035877f00ca 0x1c941c3876d0aa2))) (q (q (w 0x8b2028c8030f52 0x22ec14a81c504b6 0x1d6434187a90f76 0x139205bc803070e) (w 0x18ec2b887cd06e2 0x106404c899d0ace 0xd5c18a88710806 0x1a0c07e80b70956)) (q (w 0x16843038759053e 0x164c42c85a50af6 0x8fc3ce84710de2 0x17c02b867b0cae) (w 0x74035877f00ca 0x249c1c3876d0aa2 0x2de40187a90e4a 0x16a40cd81c512e9)))) (q (q (q (w 0x165c04c840281db 0x3b453f85730223 0x181c2558357062a 0x3b62d288650b42) (w 0x50c1a883e30171 0x165c05e80c70e86 0xe1c3ce880301ee 0x2be3c780af124e)) (q (w 0x82427184ad0801 0x7140e3841f01e2 0x3b43dd819b0562 0x15ec2d086070f3a) (w 0x195c11f85a510ca 0x19402f80570cf6 0x154400e806b0efe 0x1c9449383870eda))) (q (q (w 0xa142e988030f52 0x106412740b7816e 0x7d427283710bd2 0x15ec32b87a90eda) (w 0x1e7423886f10b4a 0x3b64018927070e 0x21340768857016d 0x15d43c7879d0b42)) (q (w 0x2bc4ce806500be 0x15c035877f00a2 0x1db42a8801d09be 0x200c3d48927070e) (w 0xd742d840518e4a 0xe1c3ce880300a2 0x3dc0884051924e 0x18fa057c5a10c0e)))))) (q (q (q (q (q (w 0x2bc3c781311546 0x16c43ce40b78126 0x3b64018927070e 0x52422f81f50965) (w 0x1ecc23d8477040e 0xce41bc82ff05e2 0x159c30e85fb0812 0x2134040879d133a)) (q (w 0x18cc2df86250b42 0xd5c18a833f0b4a 0x1f041c1835905ca 0x19ec242823f00a2) (w 0x1db400e806500be 0x1c9449383870aa2 0x2dc07688030f52 0xd5c18a8803070e))) (q (q (w 0x14602887c10706 0x1c9402880570039 0x15441c387a90eda 0x1aec3bf40519006) (w 0x1db4392855100a2 0x1461c388030f52 0xc5420b85430689 0x1032040c4150822)) (q (w 0x163418a860d1096 0x204075813b0bf2 0x1db4392891a8103 0x1a641c388030f52) (w 0x1332028c6e300a2 0x216c38a40b78676 0x3c61fb834281db 0x4461548273072d)))) (q (q (q (w 0x14aa0c0c1d314c9 0x200c2cb83970512 0x104c18a828c842b 0x8de07484310726) (w 0x1ada127c50f0985 0xa6c515428d8972 0x106420d85708553 0x3c6078844e8557)) (q (w 0x1134141831700a1 0x11f4078845b06c6 0x3ac1e881b105ca 0xb1c162814f0d4e) (w 0x1a8c00480e100e6 0x3c61c981510d66 0x98c473809d0acd 0x2f40d8806304c2))) (q (q (w 0xb1c205888f0d4e 0x1acc35586a3058a 0x16cc239833f0726 0x159454a85510b8a) (w 0x181c2fb80f10d62 0x1694313858b109a 0x1ac42b28031152a 0x1a40d9820c80c7)) (q (w 0x15942a885b300c6 0xa7c42840638d62 0x186c32185ad0352 0xfec034804b03b2) (w 0x17dc1a18347062a 0xe2a034c0370b16 0xd7403440f18176 0x1acc35582e5003e))))) (q (q (q (q (w 0x1a9c162888f0aca 0x1bc0828151058e 0xc402686b1152a 0xf1405d40699196) (w 0x2a7a05dc1050716 0x251c045808f0302 0x1bc02680690176 0x232c03186b5000e)) (q (w 0x1ac454a81510062 0xbdc3ef86a480d3 0x1a9c034830d07a2 0x1a8c16282c7111e) (w 0x232c2b286b30d56 0xe4c0a886b1152a 0x1f6a031c0630d6a 0x159435986ab0d46))) (q (q (w 0x24c0b4814f00ae 0x1a654a81510d4a 0x1a4039830d029d 0x2a540a882c70d4e) (w 0x884467852a80d3 0x4c4f0805107be 0x218c02680bd025e 0xb1c353856500d2)) (q (w 0xcfc1fa8151152a 0x134433986b880d3 0xc6435b854b0982 0x190430384170806) (w 0x159423885a1019e 0xc02034c06901d6 0x1514028850d0442 0xb3426089f9138a)))) (q (q (q (w 0x19042a885e10ce6 0x1512097c56508e2 0x1ada0b4c9f112a2 0x5a426084d11226) (w 0x1a9c09786b90426 0x4be2b285a50c66 0x27841ef88cf0599 0x23cc14d86a7025e)) (q (w 0x15442f082b9056e 0x1a454a82c70aca 0x232c03182c5111e 0x1a601886b1152a) (w 0x130425e81d90cf9 0x22d421283150d6e 0x223c20e85651312 0x18c03486bf058a))) (q (q (w 0x1ac454a82c70d4e 0xbc446e86b480c7 0x251c05d406985ca 0xf444d0830d025f) (w 0xe7c4fa845b00d2 0x26820b4c2c70d4e 0x60640d82e305d2 0x1341868a6b0d49)) (q (w 0x1dc4d08aa3003e 0x119c22e828c803f 0xbc4034834b0d6a 0x208435b406980a2) (w 0x28c435a89071046 0xc9c18683508367 0xd6c0d9846908ce 0x139424684c100d2))))))))) (q (q (q (q (q (q (q (q (w 0xd741c186b910a6 0x1a9c0c08169003e 0x11c432085510b66 0x1dc16385a50c4e) (w 0x18c35682c5111e 0x5440188a951196 0x1a9200fc6b10aca 0x2940a783a900e6)) (q (w 0x88428b4063861a 0x10c402881d90d7e 0x19344fe83290096 0x1adc44d86be80d3) (w 0x10c40c380f082d3 0x1bc026806902d2 0x41c162888f00c6 0xb1c353801f0d5e))) (q (q (w 0xc42b28a951196 0x142031c6b102a2 0x2844507406989ba 0x1f9c214888482d3) (w 0xa3621484108367 0x1962158c38106ad 0x87414842ff8ca2 0x212402842a5854a)) (q (w 0xc5e2fe8050861b 0x1d5c41481570909 0x19a427b41579006 0x200c23885eb019e) (w 0x200c0358518819f 0x1e0c1bd874a8653 0x214a19dc3290673 0x284c20743459006)))) (q (q (q (w 0x81c4504347864a 0xd2e40188a30442 0x1421bcc87b00a1 0x148c0284387874e) (w 0xe9e28280508717 0x1421e2c50700a1 0x13cc23443f788c6 0xb4e40182d287f7)) (q (w 0xeba166c8030599 0x200c15d43af89e6 0x102640184088577 0x14ca207c52100a1) (w 0x200c29a441b9006 0x11364018530884b 0x1421cfc39f00a1 0xeac02843ad875a))) (q (q (w 0x113e40184e48757 0x138a231c80309c1 0x200c29e44699006 0x1146401845088e3) (w 0x14211ac4f30469 0x8bc02842318462 0xb3e40182ce845f 0x115223bc80309cd)) (q (w 0x24fc02844559006 0x119e2798466895b 0x268a259c5e700a1 0x200c29544c39006) (w 0x137640187fa899b 0x142270c803133d 0x17fc02844e38a36 0x139e401853e89cb))))) (q (q (q (q (w 0x169227bc8030b7d 0x200c2d645019006 0x141e38d80508a0b 0x165a216c42d00a1) (w 0x13cc4f245199006 0x14864fa80508a37 0x14213cc80304f1 0x200c2d545239446)) (q (w 0x8ce11980508a57 0x149a298c8030b61 0x200c2db452789e6 0x14d640185c28a67) (w 0x1772245c48b00a1 0x200c221453d9006 0x14fe27988d48887 0x23b22a1c62f00a1))) (q (q (w 0xa0c028455189e6 0x157e40185ea8507 0x1422b2c80312d1 0x24cc0284573926e) (w 0x144e40185128b27 0x142242c8030909 0x200c51b451f8a3e 0x168640186208b2f)) (q (w 0xcca1e7c803079d 0x200c32143339006 0x16a640189e68b4b 0xeda2d5c8030cbd) (w 0x2acc02843b79006 0x2e640180b88b5b 0x1421cac39500a1 0x13cc16540c38186)))) (q (q (q (w 0x16c640186828597 0x1420a1c4f30285 0x13cc1a7417382e6 0x16de40186e0869f) (w 0x142046c8030119 0xdbc028411f823e 0xdfe401837e86df 0xe8a009c01300a1)) (q (w 0x200c21f43a39006 0x6560ca8050887f 0x1422dfc81500a1 0x200c38645898b12) (w 0x76401801c8b87 0x8f20d7c803035d 0x200c3fe423d9006 0x1576401855c8ba7))) (q (q (w 0xdaa2eec8031145 0x200c1b9436b9006 0x179e40186c486e7 0x12d22dec5bd00a1) (w 0xa5c02844b59006 0x17ae401886a852f 0xc02279c4f314c5 0x203402843019006)) (q (w 0x17ee40187d88bf3 0xe5a2fec83d00a1 0x200c26943979006 0x17fe40188b689a7) (w 0x142210c8030841 0x142c028461b93fa 0x11d623a80508a17 0x1a822c3c8030b0d)))))) (q (q (q (q (q (w 0x1604028461d9006 0x6f60de80508b03 0x9f2310c8eb00a1 0x200c48d427d9006) (w 0x18ee40188de8c5f 0x14223fc47f00a1 0x200c0e645cb8b96 0x58e4018162839b)) (q (w 0x17ba31fc8031171 0x296c02845ef9006 0x8601080508c87 0x2ba040c8030101) (w 0x200c03e40af9006 0x446401811080fb 0x612028c24b00a1 0xa7c1684185884e))) (q (q (w 0x1784137826d0ade 0x109e41487568497 0xfcc1e483110059 0x27e444e43f3955a) (w 0x140422e859e8cb3 0x197e3bc877b0b3f 0x18cc2f5890d0961 0x14cc3a9467b8a02)) (q (w 0x90c180467d8eaa 0x24242bf821d138e 0x1a0e24788c08603 0x1d543a98a770e61) (w 0x1a860ba801e8d33 0x1d3c351c5590e95 0x88426646a58eae 0x1d0435dc2710d67)))) (q (q (q (w 0x88426946c58d72 0x1b8620b86788db7 0x1ce2371c29b0909 0x21342cb46f392a6) (w 0x1d02386c23b0b2f 0x29441c6471b8ab2 0xe1c4c682e307a6 0x5d437943d38612)) (q (w 0xf12392c8610d4e 0xc242744743842e 0xc3e48184d7061e 0x236c40e8967071d) (w 0x152c0fe89f10e12 0xc3e26b842d061e 0x1ac21c7c05d0b41 0x10a41f484090df2))) (q (q (w 0x1d6646b860d082e 0x1d621c4c38909e1 0x240c251838902d6 0x13c6218842909ae) (w 0x13ac278853711e9 0x135c278854b03fa 0x5bc0d9874e89e3 0x1b242b0839702a2)) (q (w 0x293413982cc8367 0x8842bf828f0bc2 0x14fc159829b1212 0x9540d9830f09e2) (w 0x14fc15c82b30536 0x6ce528830f09e2 0xc3e0d182b30aa1 0xae4278c86111dd))))) (q (q (q (q (w 0x253a0b4c15102d2 0x160420788db13e6 0x14fc2a585470026 0x5a60d9816909ae) (w 0x14de364816f0e9d 0x5441f2887f07d5 0xe26251838887cb 0x135c1c489e11059)) (q (w 0xe241f480308713 0x5a41f2816909e2 0xe260cf890a82d3 0xf963ad89070f69) (w 0xfa650e82b90a7d 0x17421f5c1690b91 0xb4c2d4826d120e 0x24242f085b305a2))) (q (q (w 0x1eac39487bd0f6a 0x5a40f7853907d6 0x152a1f5ca1d024e 0xfac15c84d70b02) (w 0x14021f5c3e90366 0x123423c84a38c4e 0xdfc3c088db09d2 0x1ed43cf869b125a)) (q (w 0x23c41bc845b0b92 0x7fc10888fd062a 0x68c12a83eb077a 0x188450e8169033e) (w 0xfa42a58435082e 0x14720cfc4d70572 0x15dc32a862d05fa 0x68e136826f0b36)))) (q (q (q (w 0x137c3a88703113a 0x18940b481ef0a72 0x1a020ffc4f70ca2 0x63c44e81a304ae) (w 0xacc2a3850d09f6 0x7bc29c84df03fe 0x1944312816909ae 0x20243bd418f89ee)) (q (w 0xe3c34a41ff89ae 0x151c29281ff1302 0x117447c82b30a96 0x294429684d7031e) (w 0x158414d8396831f 0x7fe26b853f061e 0x227413883e30d69 0x5a412a81ff031e))) (q (q (w 0x1b5415085aa831f 0x5b40d141ff93b2 0x6340ec878711e2 0x2444147827301e6) (w 0x14e426f82a10bce 0x884233816903de 0x1894484857f0bc2 0x63c0ff84f70ca2)) (q (w 0x1b5a079c1b3033e 0x294417a416d88ba 0x84626b85470a1a 0x23c4139816d0345) (w 0x84414d81f9072e 0x7fc07986c30da6 0x88427b86250ca2 0x14e426f8467031e))))))) (q (q (q (q (q (q (w 0x6cc0cf816903de 0x14344f5838881e7 0x5b626b85470a7e 0x105c29e85951085) (w 0x143417185450866 0x24242f0845b09f6 0x63e1ae84f70ca2 0x23c45268273072d)) (q (w 0x1c2414789f1031e 0xa6c33781fd03f2 0x954142822102da 0x3cc0cf816909ae) (w 0x13dc32889090afe 0x152c1c28a4282db 0x273433783fb0776 0x1d3a0c7c4d70712))) (q (q (w 0x151420b852908a2 0x1fac426844d0a1a 0x158416785db0bbe 0x68e275848d0eb6) (w 0x68a0f7c86f0f09 0x7f4384835d02da 0x63c187853f0536 0x5a407981b3033e)) (q (w 0x1212079c25509ae 0xfb4467416d82d2 0x63c0b4889c831f 0x152c079854310be) (w 0x3ce26b816d0536 0x3cc2a383c70875 0xa6c0cf854b0366 0x1b92079c4d702da)))) (q (q (q (w 0x5a639887370bfe 0x5b600382510905 0x4fa0c7c3030409 0xc44045419f8696) (w 0x12a405e84cc8347 0x7e606e88e28367 0x7f60fc83af12f5 0x7fe02b81af1211)) (q (w 0x7f40498103029e 0x9c411081b303f2 0x1d8c3ca871302a2 0xb1c39241b382ea) (w 0xb8c162888f0366 0x10c42a080630062 0x23ba0d9c435086e 0x1fb40d9c1b31422))) (q (q (w 0x27e443e41fd8196 0x280c3a085cb10c2 0x102430887eb1206 0x164a102c725082e) (w 0x8cc034836f0146 0x1ce44fc81d48423 0x218450e89530e8a 0x1194245850d0e4a)) (q (w 0x8ce1c38411082e 0x84403482970915 0x186417c846084a3 0x1b944a987390812) (w 0x8441c38725022e 0x8141194117882e 0x15cc4a18029090e 0x12cc21487390b26))))) (q (q (q (q (w 0xa61c38507143a 0x1c0430b816d0465 0x1a411883870052 0x45a014c5070422) (w 0xa6128802901d6 0xd741b3894f0e81 0x12dc39c8a1d0986 0xbdc39a846512a6)) (q (w 0xf444aa82e505de 0xc5401483870e4a 0x146437240298b7e 0xa405e872501c2) (w 0xa61c3841101d6 0xf441e2830312a1 0xa438080a1014e 0xe1c2df8411008e))) (q (q (w 0x45e28687428053 0x1ce420b87250cf1 0x14c2014c02912a6 0x218421f416d86ba) (w 0x81646b8a1d0bae 0x8fc2e842318e4a 0x158c2f281f5038e 0x17841b386730cd6)) (q (w 0x8ec309857b0c32 0x8ce1228234838f 0x1c9439a871b0e71 0x94632884f6846b) (w 0x1e7a12bc8811119 0x9cc167428f93c6 0xace24b844c852f 0x20ba15cc5f50a01)))) (q (q (q (w 0xa6c2b642cf8856 0x50e072814285eb 0x163a17cc377089d 0x227217ec7e301fa) (w 0x181c201430384d6 0xb8a1a5c58b061f 0x78c1d140338066 0xf341eb881686df)) (q (w 0x96e12d889c86ff 0x1aaa1c2c2c30e65 0x17241b9876f07c6 0xe260f184b486e7) (w 0xe3e3a482db05ae 0x12641d1c2c50dd1 0xb542c5838f0bee 0xdca1d7c75f05ae))) (q (q (w 0xe04345883500b2 0x16637484e90706 0x245c45484c1093a 0xdce25583af111a) (w 0x9cc02c848d0ce1 0x22a426083730ede 0x12ac1d7888d122e 0xd5202cc38f058a)) (q (w 0x24021b9c3231466 0x12621d7c2d905b6 0xb5c12642b98572 0xb5415c424d85b2) (w 0xdcc3af42b985ae 0xdce02c87690572 0x1d8c2a0841d0b6d 0x294443089530ee2)))))) (q (q (q (q (q (w 0x1643b482d905ae 0xdce1b987610266 0xb8a1e6c2b90ebd 0x1da41fb84e50a42) (w 0x9441d7405980b2 0x1d2202cc05904a3 0xdcc3748059058a 0xdce128874880b3)) (q (w 0x6c41d7c4a308f9 0xfa63b382db05aa 0xb5446e405980b2 0xb1424943eb85b6) (w 0x150c14d82b50cae 0x4d41d142b58ed6 0x986139820d04c2 0x1a2c3b185550d55))) (q (q (w 0x5860b0816502ba 0x1dbc2e482c50dd2 0x264c2608771056a 0xb5c2808633095e) (w 0xad602c876b05b6 0xa6c2cd826f0ad9 0x14b451c85470caa 0x143416e87070eca)) (q (w 0x194427f821b0a6a 0x1dc416c82db09ee 0x9cc403856c8437 0x13043b8821b0ede) (w 0x18cc0ee84af1326 0x14d428084b50a1a 0xb6416d82d7056a 0x7f20eec0590ed6)))) (q (q (q (w 0xff43b08431058a 0x14343038549082e 0xb5c29a858b0b92 0x7f63b782d905b6) (w 0xb6416d850f0a69 0x1dc417a81fc8437 0x7f63b782730436 0xf6c35585411165)) (q (w 0x1dac46b85d707c6 0x7f60fe82c500b2 0x16cc2e282610cd5 0x6c4324862b0bc2) (w 0x1643b582db05aa 0x1fbc22642b584e6 0x15bc246824308d2 0x1d940d381a90b7a))) (q (q (w 0x6a602c876b0e0e 0xac0e481cb0121 0x20c246868b0b7a 0x15ec227846906ba) (w 0x98410685c100ae 0xfdc02c876b04aa 0x1d9c1bc84c102a2 0x20fc115402b856a)) (q (w 0x1fd42bc864104ba 0x168c0d4802b0b5e 0x7c41bc81e70982 0x4383876503b2) (w 0x1643b582850006 0x1da415a876704e6 0xe9c286841a8003 0x1fac1fb825d042e))))) (q (q (q (q (w 0x123421240038af2 0x1fac00181a70b7a 0x1092015c5af0007 0x24434541a98fd6) (w 0x191423b835d0106 0x12340eb81d30352 0x69c02b85bd060a 0x401582090416)) (q (w 0xfdc13980590ed6 0x1da43b782b50ece 0xc2ed400182a2 0x1d9c1398001059a) (w 0x17243b4876f056a 0x28743b740018a5a 0x60ee81fd0002 0x1a2c3b1817f1435))) (q (q (w 0xa9c345400386ba 0xd0c02e876306ba 0x17d437483490f9e 0xb5400985010572) (w 0xa015c33f05ae 0xd0c3b886e900ba 0x185424c83490f9e 0xfac31486270bee)) (q (w 0xac10883f70ece 0x1dac12a82d705aa 0x41c7876900b2 0xe000874904a2) (w 0x14a015c00106e5 0x28741f483f70fba 0x9541c7802b0ed2 0xc3af800100b2)))) (q (q (q (w 0xe12b824c8003 0x1b2c0f182a100f9 0x46c08784930e92 0xae3b480eb022a) (w 0x1dba02cc2c70dd1 0x1fdc374408387b6 0x17cc3068367058e 0xb5c4a987630f9e)) (q (w 0x4399876b05aa 0x15c2c3813a8123 0x1ba40b2894710d2 0x24c420b80eb058e) (w 0x1d8c00087331022 0x2443af838712a6 0xc9401584ac82ff 0x5fc28589250b72))) (q (q (w 0x1ccc1c380910ebe 0x1cac256402b8002 0x2461c383251112 0xb5c16a80eb0fc1) (w 0x254c3b186e902ca 0x164c05e85c682ff 0xb54374816502fe 0x1d7c4a9876305ae)) (q (w 0x38c2d640918122 0x24600087330122 0xd7414084b7115d 0x130c3b786430d56) (w 0x1d7c50e8a5110c2 0xe1c16b82d50646 0x1d8c37481650056 0xcba015c5bf12a6)))))))) (q (q (q (q (q (q (q (w 0x2440008733124a 0x38e01583870b7e 0x38c2dc850b065d 0x439985bf0056) (w 0x1754365402b8122 0x47c08c810b0e92 0x254c3b180010e66 0x39423040e3882e)) (q (w 0xe1c00087330b72 0xac071802b0122 0xae0008733058e 0x1ba2048c0010709) (w 0x2443a482c70006 0xac3b080010e66 0x416387328007 0x2460a6888c8057))) (q (q (w 0x38e00182d905b6 0x1d820a6c2a11015 0x9343b4875f0a06 0xb0c3a4838f0572) (w 0xc233888d1102 0x4399802b0dd2 0x2f402b835082ff 0xb5c17e88370353)) (q (w 0xac374816505b2 0x9a20e4c17f0ec6 0x15c47084810606 0xac37481650006) (w 0x72e00087330ec6 0x158c21783550ed5 0x1b2c07582890826 0x17840e587150276)))) (q (q (q (w 0x38c484857d042e 0xac3748165112e 0x7243b083230ec6 0x105c42a844281c7) (w 0xf2c498881101d6 0x1ba40b280e3017a 0xc8c0bf87630056 0x1d8428181c90ec2)) (q (w 0x1ba41e687490392 0x439982c30056 0x1da4161838e8057 0xae01580010e66) (w 0x1dbc35582811139 0x38e01583db07ba 0x4399816100b1 0x1dc410d80828003))) (q (q (w 0xac07180030002 0xe17582e28003 0xae03080fb0275 0x1661e184370a99) (w 0x275c0dd818f123d 0x20e1ce895680c3 0x2412071c40508c1 0xb8a0b0c2e3073a)) (q (w 0xc8c256417f89c6 0x7261c18aa28377 0x14c01dc0df0075 0x59c2f341cb8012) (w 0x158c43c839683a7 0x22720ebc8d70bae 0x1cec00e41dd94ce 0x1ac106818b04b6))))) (q (q (q (q (w 0x14044328909079e 0xfb417141e78002 0xd841b383b100aa 0x1cec39e85770ab6) (w 0x71449681f10b92 0x2194106820b0316 0x7740eb823f0a02 0x716000889d13f2)) (q (w 0x1cf42ad83670de5 0xdec0ce41f18e8a 0x22644fc85550f96 0x17450681f10b92) (w 0x22740f38369038a 0x17243e1419d83ba 0x6760ce81c58e82 0x109a0f3c2c50ead))) (q (q (w 0x5ec53541f1858a 0x18fc13e857683fb 0x119410842098002 0x8ae14088428437) (w 0xd8c01589950555 0x162c29886790afa 0x164409c423f8002 0x9dc338413984be)) (q (w 0xf6c1ee87c30d72 0x109c1cb42438e82 0x44c08c8156849b 0x1fcc232410b8216) (w 0x29c0508069062e 0x1e6c0c286968143 0x1bdc0a9815902aa 0x42c08f40a78db2)))) (q (q (q (w 0x46644380a48227 0x1e6c13b815f03a9 0x105c1ef89530f86 0xf1428683c705c6) (w 0x34405186f70d72 0x42c208859301ba 0x28e0898741075a 0x340f6810b0149)) (q (w 0x292055c0ab0012 0xb3c3cd411383da 0x47e37b80a702ca 0x28c49883fb0395) (w 0x2a0425a41538216 0x24c43dc87b108ba 0xb0c0a980a30216 0xea40858415062a))) (q (q (w 0x3a428b87c482a7 0x144c213810b0752 0x2a040a987410442 0xea449887b90146) (w 0x10420a9c7570216 0x159437b41559426 0x175c3a0829b058a 0xb0c43086b911ae)) (q (w 0x44c14c415982a6 0x117425a81d902b2 0x105418a80530f62 0x1ee41fd81530586) (w 0x3400483a91262 0xf3a029c0a30216 0xea4052811f017a 0x1df408582c50dee)))))) (q (q (q (q (q (w 0x3408c405380a6 0x552052c3a90216 0x1b6413b87c307be 0x1ae406285f1099a) (w 0x8842c5857d0dee 0x2c40ab41138e82 0x42c05281131192 0x2ac05180530eae)) (q (w 0x15c0d740ab8752 0x44e0008151029e 0x5e43e284310259 0x934170829b0162) (w 0x1d5c46b85d7072e 0x46608580ab00a6 0x44c08c83e310f1 0x1e9c390809304aa))) (q (q (w 0x33402987571212 0x2ac412810b0156 0x1b1405e80d28157 0x1d5c08580ab014a) (w 0x53a029c0a300a6 0xb42051c17d00ee 0x2960a8817903e2 0xb140a781ff0ead)) (q (w 0x24c46b85d7014a 0x1d0406687a70e42 0x712052c2c70002 0xf7430482c707c6) (w 0x1be2052c0a50206 0x40c06e814f02a2 0xb1c3a080a50d72 0x1b640b3824c8157)))) (q (q (q (w 0xb1c3a08271050a 0x822052c0a50d72 0x7fc05540cd84f2 0x24c1638741014a) (w 0x79c00087a70e42 0xa8c1618756814b 0x34e000862e8157 0x42e18c89dd11a5)) (q (w 0x172c3be8aa50f71 0x594029878d0bf2 0x254c3cd80a50dee 0x2416180b90eae) (w 0x1f1208cc9530f36 0xf8c08c40ab8156 0x15fc11482908233 0x11242708619076a))) (q (q (w 0x1f14055841d10ae 0x14b41618757061a 0x954029878d0126 0x29437b8165045e) (w 0x2ae1d589530f36 0x2ab406186850f89 0x1e341d580df0156 0x1bdc0b2822f00a6)) (q (w 0x4644a9879b014a 0x1600080048157 0x15c2061c0010ae9 0x42f440df8002) (w 0x47e00085668233 0x29ea0a9c0010ad5 0x40a441558002 0x56600089588293))))) (q (q (q (q (w 0x26520afc0011339 0x442841678002 0x5f6000849a82f3 0xeda080c0010201) (w 0x400e41858002 0x72e00081de803b 0x3220d7c001035d 0x421040c98002)) (q (w 0x77e000863e83ab 0xaaa0f3c0010bdd 0x218435c40018002 0x139c08b84cc83db) (w 0x7c6099871e822f 0x1a820ffc1330925 0x137c00842098896 0x8a614582d08023))) (q (q (w 0x17842d9822f8276 0x9362c589090afa 0x1f5a128c3250959 0x95e128803f064a) (w 0xb8c028826508c1 0x34087811d04ae 0xb1c1618251070e 0xbc4185815a801b)) (q (w 0x56e33f883480a3 0x56c29d82af0909 0x1e448485b31066 0xc94527813100ae) (w 0x1e7c11586b082b7 0x178450e83d70576 0x5ac2c58909109a 0xd7446d839d068e)))) (q (q (q (w 0x293c09882b106ae 0x56e161815b064a 0x56c15f805108cd 0x195c37b4051801a) (w 0x14432b815682b7 0x45424982af022a 0xfbc12786fa8457 0x32c12086fd0dea)) (q (w 0x7fc46182c7014e 0x1c403c8044814f 0x36028800d014e 0x1a5a022c2af02b5) (w 0x195c3ab86d90aba 0x15c0388079008a 0xabc115800d00a2 0x11607785a4801b))) (q (q (w 0x36115800d0431 0xba4028c30906a5 0xb0c00683250a76 0x240c4538050801b) (w 0x341928413030e 0x240c174894c80a3 0x10341ce884e80e3 0xfc006832500e2)) (q (w 0xc240fd400d80a2 0xf2410c832506a6 0x213a028c325082a 0x14401f83251466) (w 0x1b041b286fc80f3 0x14cc34940a78dde 0x29c41c8695092a 0xe74482858b0afa))))))) (q (q (q (q (w 0xb941ae88db0422 0xac44e087d706ae 0x34192813106b6 0x46c01f810f01d6) (w 0x1e42328051022a 0x46c03c821a814f 0x152a098c00d00a2 0x1d1c260829b00e2)) (q (w 0x68439888450526 0x3ac31a873f1232 0x24242bf803f021e 0x14408d888d122e) (w 0x14ca038c079001a 0x6c4061849105ce 0x1d5c3a987030d32 0xf8c3de415b8db6))) (q (q (w 0x16ac152815904ea 0x1b5c35b81b10442 0x1c743d287af0eaa 0x1c406380c502b6) (w 0x15fc312813b002e 0x14642be85b30b8a 0x4c42c5890909ee 0x43c0758037067e)) (q (w 0x14408d8079014e 0x1b6c1084071801a 0x119437286f50dce 0x56c1118262821f) (w 0x1d4c3aa80650362 0x24242e2819f027e 0x8f209fc4f70c4a 0x24242d9813f026a)))) (q (q (q (w 0x43c03887250262 0xdc19f8079014e 0x45408d80eb001a 0x14401f866100a2) (w 0xe1c208400d864a 0xfe02e820a806f 0x2274156827f0add 0x235c2eb8895090a)) (q (w 0x17618e8a6080a3 0x1c62af82590a31 0x1b9a03cc11f0add 0x20143a040a782ca) (w 0x46e306823a821f 0x88413b80c50271 0x11040b380008263 0x1eb42be884d0056))) (q (w 0xaf2000c41d0e5a 0x84c4394135882e 0x4fe0a985848273 0x16940ed81e102f1) (w 0x54e484857f0522 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,583966414772609378673503750622413647503383),(1,127007821783239),(2,1805962143481282566),(5,98967590600839),(6,14698537099),(7,1035928528602734689),(8,8486326506313602703457),(9,121510666289266),(14,15975330746489054158862),(15,1008889885521879064),(16,120406120915058),(18,1035943376841785487),(19,1040455772629549224),(20,120408737988662),(21,10551947481160811274251),(24,123155504037921),(25,64080743005770072183652492),(27,120960977158258),(29,1040451924338860179),(31,166031557738513),(32,657601420891979800),(34,270248416054075421),(36,9335137998015013798060),(39,53199119357152700186869899),(40,14315236417679198011424),(41,131956093378672),(42,1035951071812124711),(44,1139540462392541341),(46,13355924648407215857675),(48,127008291348615),(49,123155503128600),(52,124259512238194),(56,18136064266755552825303066),(60,247603725516224686323537100806),(62,270248416054083610),(64,542281209391555010140188172302),(65,14698586266),(67,63172277740117775260721295),(68,708177871660773688811612012558),(70,9150620989089882620001),(72,63228495937586),(80,1035948321221533810),(81,7637668203529170501777),(82,131952066846832),(83,837756398619541537),(85,8855261394934149546010),(87,409868250168680467),(91,2515288693821595278891962281033762),(92,9150666050926625734753),(93,66496823753066854281781387),(95,1139543212648202385),(97,1841990940500246534),(100,30226060341671992343396383),(101,123155906789409),(102,53171148312544873681805983496158838809),(103,37783175028475312430604314),(105,450378656582459409),(111,1747451636638908488),(113,121510733373590),(115,5756041752418271895585),(116,1139531116342124698),(118,11621714496409299034126),(120,4462655047742924050855373231497355),(121,139104395567159),(127,1117015863494377505),(128,1825612476385536330874805383479311),(132,707150362641645626),(133,7383693401798483610300884095459404),(134,1134987379708313724),(135,8855274924974552252467),(136,1012672735531866478068896120864),(137,71947690556316422744263195372386787346),(139,7748177509188844838934),(140,1837523629186318408),(141,1855545175393820704),(142,66499000698567076326113426),(143,1751918947952836614),(144,9187564043223227007144),(146,72846488553444473883279498),(148,16980254908),(151,63172277749126624051339403),(152,299616248301339463385859964953),(154,1139477232419799072),(156,1085494517749325969),(157,1288047087694594062),(158,1288047087694561294),(159,16321753051493542756696070),(160,120407194779795),(161,981898530502271091),(162,16174973104),(163,1058470170803519626),(164,31133529438102815655477258),(166,1414162721943052317),(169,30225359365397191783038982),(170,15089702383366206349318),(171,1080966175754780784),(175,1823976542863245327),(176,139102919409864),(177,436899746691670033),(179,14351814606019314769930),(180,65893320177534707198853134),(181,123155772473377),(182,14026547232),(184,3758301201),(185,1013424829016227954),(187,1058466873409667279),(190,14351832620417824284678),(191,139103389155442),(192,116562125381777),(194,307045703955184262902748815392),(195,139102919499930),(196,1396182411850997810),(199,15503794342),(200,1630431714076123171),(201,91819019944070),(202,8634067138824910782578),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,9150666050928169631776),(209,7674750846158937112716),(210,194620672491619),(212,127007484731407),(215,130869909587840966938738702),(217,1139532211961094177),(219,6125540270296067348021251699720226),(220,1044962120432017577),(221,1058466322848104562),(222,9335137995815051034738),(223,126456052383911),(224,9335137998015014060238),(226,1117024661197946912),(227,2515298595528410143043874063646748),(228,132505043869831),(229,2515296122368783587787465577086982),(230,70730425516595134570651674),(231,708172432675393188987698151455),(233,1441184320109912089),(234,123323420671525002857275424),(235,1117024661197520928),(238,1117005969499996192),(239,15052993577442152669216),(243,15975330746489054158865),(244,102266125508746),(245,128655344107691),(246,16107044888),(247,8265123215508995792923),(248,981886983817388059),(252,1008893737839968352),(254,5866771763054372855950),(256,623988277582909994478114914452),(258,1490976),(260,83569394016289),(264,1017933924792713330),(266,2176968032515577339926),(271,127008761307302),(275,11289668611578937106450),(276,11807276326699319648270),(278,282280554095039643588122443799),(279,96725208690652785714389006),(280,1490998),(281,851282596369686643),(282,1080987069697146934),(283,503678055741790088286143465109240276279323),(284,1008926173902356513),(286,11142887389289694806030),(287,2028481148238765635681188743208983),(289,1080987617841774696),(292,1053965468308422689),(293,1072173343515256495552285917216),(294,32437740757006),(297,9335137998014544224463),(307,1085494517883805879),(321,8338874179505261527154),(326,1139534415481421978),(327,9298276029017134923869),(330,11585037213481465954335),(331,1441218405239021600),(340,111230510555992018222112829),(343,138550948626493),(345,13872496542763081728041),(349,193520556703776),(350,1139531660124422176),(352,6510010393),(357,76473708761182573218447475),(361,21475295264),(367,12482723864),(368,1441220604195176480),(380,1657386792527863825),(381,16912449560),(383,4694475664285441633123424192337446827991564322),(384,517972786523103285),(387,1121528813870252208),(391,1932094273424539674),(393,13651540942794041221170),(395,1035941174060408946),(397,29058482214),(399,2211005499581924213504224828604426),(400,12175328513094859710474),(404,43432857034778),(409,436899196801646618),(410,1630361895557636173),(412,1135020368277913632),(413,9298086856929581457434),(418,7584153680),(421,50033282596890),(422,11437499272096421175334),(423,69521278336081311319507059),(424,127007485771918),(437,3357573164031870754841),(439,481941788937347086),(442,113260302041103),(445,8389091360),(447,113809722368142),(451,14698569842),(452,58830449360955),(453,139104664068210),(456,8855446075509857976462),(458,1017933924591100018),(459,4026990624),(460,1522266157712302098),(461,1801502528748806162),(463,14295916658),(466,14228799638),(469,14161174642),(471,56631426072614),(477,1139543212648104124),(478,1139543212648005808),(479,116562125308046),(482,134154512908402),(487,43432857034774),(489,9335043413625605308530),(498,91283050001895239558455351),(499,1116992773615460380),(504,128657491919055),(505,614085967153614203947693752455),(507,129208120270962),(508,9335137998015013822650),(509,15705333875),(511,1558296054712647706),(512,1558296054712582170),(513,1558295504352788506),(515,8892312527214696603738),(516,193520556802080),(517,1035943376841785478),(519,139104664330354),(530,206716307046456),(534,1139540462795399282),(543,1441288232415461408),(544,12987052816778052313120),(546,12322861933837510909966),(547,8855419053355559501905),(552,1585320401323032608),(553,1855549573440340000),(554,17594266599438),(555,708169410360627974136431861792),(559,194621209395299),(561,1657386792527921232),(562,15705358563),(563,15436898419),(568,1711436585663037500),(570,9335043403177761505394),(571,202317723664464),(575,9003060573691125588082),(578,491552),(594,9298167921726833770528),(595,120402764980251),(601,9298276030116244635762),(602,58830449360938),(611,8892168412026620747834),(612,1139544862251368668),(613,277331515939561726010775109666),(614,30790016974870),(615,123159329751184),(617,58827831918618),(618,1139539913106366621),(620,7600896314770914394139),(621,1116979579207491614),(622,3579028655864109285398),(625,139103389261938),(630,1085497266461343889),(633,119860928594035),(634,9298276032309361516649),(635,420),(636,8855274911783164182555),(641,1058470171944542394),(642,32438948806682),(644,53332488454176),(649,58827899101234),(650,68727597850680),(652,17594266632214),(653,1139547061006073971),(655,1139547609687883890),(657,990912325082046578),(659,9150688572223633391731),(661,32988167667726),(663,1117015865104793632),(664,6510215200),(665,517972787932479526),(666,63779392733266),(667,1008908581581832225),(670,53332488618016),(672,123155906756641),(679,8634112177563386011744),(681,563016481593065532),(682,139103321661585),(683,68725986557981),(684,62128917176352),(688,1116994974383554617),(689,175929444237344),(692,981872140075745370),(695,14315123789751604543522),(699,15089887040847405711394),(700,3449143),(702,3514655),(703,3547451),(704,127008425853042),(705,3186959),(707,157786428899360),(708,127243907139973097386860582),(709,428),(710,3383583),(713,120406859235442),(715,23689920544),(716,14647165183078376472610),(718,3187043),(719,517973337956999210),(720,6912663566),(722,32989308600346),(723,3350835),(725,517946946456313882),(728,409860003831472150),(729,3547439),(730,3186995),(733,8265127720761850642528),(737,12986944727088460570656),(738,3547447),(740,8120623136),(741,15772475506),(742,113812742258830),(743,981868288160776225),(745,1441184320109928477),(748,940910601039015841510602686524),(750,517946396431958042),(752,3547457),(753,66528239034471),(757,486447589735653418),(758,3187019),(763,3514703),(764,1040445325658185842),(765,3579028655864109285390),(766,1139531664151781490),(767,409860003831472142),(769,66526963695648),(770,226507515756569),(771,3514715),(773,544988887400448032),(781,1058466319492538482),(782,11807033228536776048672),(785,6510018592),(786,3449191),(792,123157516910649),(794,8634112154473641828406),(797,58827899101210),(803,110024055992072573796311072),(804,13208413754460270772294),(805,6510043165),(806,1058466873409249419),(807,3416435),(808,3449203),(809,12987016787981905813536),(811,7583793184),(812,136351656902688),(813,1080944184179867760),(815,70730646877534465519370282),(816,127007486197902),(817,1657391190910009447),(818,189168778616193038),(819,1116972981198831736),(821,175929444204576),(822,1549697656571709014030),(826,1657454963121332327),(827,86446239810705903323439126),(828,6510313504),(829,69521277926230652866912298),(830,70730646787462470421659686),(833,108203325485551235583762470),(834,68725987041312),(835,1288072926284996630),(849,7600896290027943182368),(850,8855446074959296151584),(852,1116994972370288697),(857,517946396499173398),(861,517946396431818774),(877,517972784979566618),(880,14831853600),(881,1548320),(885,8043708259925788049435),(886,936862535235281035),(888,1855545175393804320),(896,819735405792378934),(898,837749804301860922),(902,508960089508904992),(904,981864992377716826),(906,10551803340134145040398),(907,1896078671618916402),(913,42041298039091981039655947453574930446),(914,12214255649),(915,1053969321029140687),(919,1008886590141939808),(1000,189168778616160270),(1001,196819561537571),(1002,1736913),(1010,708176663915671796788658708502),(1012,1139534413400637597),(1016,8264979067335235330075),(1017,15772377295),(1018,3383599),(1020,1139544862318485692),(1023,3088695),(1024,579423644061276086307798868000),(1031,1414190210337841178),(1033,116562125267079),(1036,175929981067296),(1037,116562259992721),(1038,132505379938449),(1039,3547423),(1041,166033168457770),(1043,76473450488742895968469198),(1045,10551947470165694996494),(1046,1139543211641249949),(1048,166033436925966),(1052,1288047087694594065),(1053,1396182408629731366),(1059,1139543212648366288),(1062,3514721),(1067,1585335794821455904),(1070,1843353),(1071,139103322218696),(1072,153),(1073,716158662482206859),(1075,199018785882147),(1078,1053963273782313099),(1080,12765561280205473407007),(1082,14020088512500852293692),(1083,3416445),(1089,114363102470286),(1093,9298140911124588765262),(1094,416),(1095,1008908581313396769),(1096,13208413754460270542886),(1097,1139543211507310793),(1098,1441220608355901472),(1102,458784),(1103,8855419042361449373723),(1106,11806479223651947700256),(1107,14228775111),(1109,11585118287070851473434),(1110,344102),(1112,113813010628743),(1113,1441214006856777753),(1118,1008919576832638991),(1119,8707921659766699933834),(1122,1117021357562339383),(1123,1080977170870697999),(1126,1396172513092231218),(1128,927827290380279867),(1129,13355924648408021327914),(1131,413),(1132,321),(1133,132505379938511),(1138,8043618185727237677083),(1139,960732748074450556284108587042),(1140,1612345298024603689),(1143,123155772538913),(1144,1139543212648317098),(1147,111834973357709642949214290),(1148,8634112156672665083962),(1149,1139544862318485724),(1151,927840490828922958),(1153,139103053766856),(1154,1139531116342493384),(1155,1360145918250672183),(1156,432),(1159,287),(1162,8265123242997524987979),(1163,3416427),(1164,1053944579600334891),(1166,1135030263882711072),(1167,14698569928),(1168,139102985756733),(1169,113811735560327),(1170,115462613950599),(1172,3948013091777675517969),(1174,1117019163639873575),(1182,15101190294),(1189,1843412),(1191,9150670557827942711496),(1193,225),(1205,16980476117),(1208,5111721883152100232447106416328852),(1213,14094508182),(1214,819734300642762767),(1216,1121528812594897041),(1222,1053963273782313166),(1229,127007687565462),(1234,307042983687456028022492430370),(1245,114363102478471),(1249,1040455772629557383),(1252,74961665912330613857640519),(1255,72845455256526777952116878),(1257,20605488376131206670254114306051637282),(1258,1085497268072161425),(1259,127007687368839),(1261,10551947481162623221791),(1264,139103053611165),(1265,9298276025712023183453),(1268,132506655146185),(1276,136351656902713),(1281,139104396075209),(1287,132506252443808),(1289,121510733349021),(1291,13651113095329265180691),(1294,249),(1304,127558852821199),(1309,986399382491603098),(1314,13208413748962376736809),(1316,8080601732130087682126),(1317,1058460275534053515),(1318,1117021362931564587),(1319,132505044336841),(1320,16980517099),(1321,62870378371646739346210952),(1331,1117005969499996217),(1332,100067437764751),(1336,539769061058762446553242501160),(1338,9298212975316300472413),(1340,113809520967815),(1342,777502516148493539412584661112),(1344,1080992565912535083),(1348,708177872841491411418101317646),(1349,927843788423381007),(1351,1908948),(1358,9298140900131283918875),(1360,124806851911818),(1363,1117024664487215311),(1364,1135035761441079339),(1366,9150593983438795243670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2487139 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a0acc1f30995 0x15445640cf81fa 0x56e1bf835080ab 0x8603f80210025) (w 0xb8a03fc4f307a1 0x254c477417987ae 0x67e0a8814f020e 0x1cc0d0c9530061)) (q (w 0x1fc430819f03b7 0x67e00480e105ee 0x5d43c289150695 0x29e44a980630492) (w 0xe4c43080eb0296 0xbdc1e883870b96 0x90a0a5c19f01c2 0x1164246835d068a))) (q (q (w 0x840188489141e 0xb1c039802300f6 0x5440cf814b029e 0xbdc43080e1000e) (w 0x8e43081da8043 0x254c44786db0491 0xb14163872510c2 0x384011814f01d6)) (q (w 0x41c196407b82a2 0x1ec0a3895311de 0x8c0a782c514f2 0x384003815108ce) (w 0x6fa011c02110c2 0xb8c1f9831114a6 0x254c1638021143a 0xee4039815110c2)))) (q (q (q (w 0xe3203dc0e107a2 0xee403d881d0612 0x1cc53c895307a2 0x3040d7407b81c2) (w 0x13340c682070f46 0x85c282825d119a 0xf544fc83c3078a 0xb8c48485c5073e)) (q (w 0x18c447807b05de 0x53c392895301d6 0x54403982c7058a 0x8c010886101c2) (w 0x8443081a08043 0x8e053874e8043 0x1ee43089530a81 0x3740a040218042))) (q (q (w 0x5d44308062814f 0x254c05380210e5e 0xf8451d40c180f6 0x54406a814f0086) (w 0x218c05e86ba8087 0x68a0a0c0630062 0x50401b8a130612 0xb1c037804d0e4a)) (q (w 0x3040218031111e 0x10e03d895302a2 0x53c03780e70e5d 0x10c477816b01aa) (w 0x254c0a880a70042 0x39c2dd404380f6 0x254c0218115020e 0x10e010807b014e))))) (q (q (q (q (w 0x23bc06a897b02f1 0x30602181230152 0x16ac3cc85cb062d 0x1b440f782a10c76) (w 0x23bc06a80210e5e 0x1b0c3698112822b 0x39c049890902de 0xb1c0518725022a)) (q (w 0x14dc02180210182 0x28e47780d502d6 0xf41eb87d50065 0x5ac051806f029e) (w 0xce0a888ef01aa 0xf60fc81fd0e5d 0x12c33081d900a9 0xf4082804d064e))) (q (q (w 0xcc163802100ee 0x1acc00980ba80ab 0x2f406a801f04e2 0x1d3c163872510c6) (w 0x172a051c1510f0a 0x9409680ad0466 0x40c1d080b50782 0x28c0fc872f007a)) (q (w 0x1540a882c70042 0x1e7a012c0330086 0x9c435983d5022e 0x2f406a83cb003e) (w 0x8403b803d10c6 0x1e143a782c70e4a 0x13a00fc0330086 0x35402581eb03ee)))) (q (q (q (w 0x414431806f009a 0xa6c10b8512807b 0x2d41e0812d015a 0x7e439781030742) (w 0x1e6400f832b007a 0x840a8874f004a 0x173a00fc0330086 0x7c02183d70412)) (q (w 0x3541048568803f 0x23c0e88034804b 0x41407840358116 0x4c0d98438807b) (w 0x54406a8025007a 0x12e0898908804b 0x884289871d0f4a 0x13dc22d8716809f))) (q (q (w 0x4b414d804f028e 0xe4c1d5809f0442 0x24c08182e312f6 0xcb4163872502a2) (w 0x822027c8630086 0x84027871110c2 0x13e43181810086 0x940278861111d)) (q (w 0xcc021801f0302 0x10e443081b2804b 0x10c0c080250026 0x40c0254025803e) (w 0x84431872f0126 0x1e5438982c70e4a 0x8601980250e9e 0x9c40c086b30025)))))) (q (q (q (q (q (w 0x3540fc8063007a 0x943a78021017a 0x5441638725003e 0xc200fc0330086) (w 0x7e4a9801f10c2 0x1ea010c2a30aa5 0xb1403d401f803e 0x175c066401f803e)) (q (w 0xb04020402591ae 0xb1c380801f0b92 0x7c16940318e5e 0xcb425e403391b2) (w 0xf607984d103d2 0x18c435685590d71 0x7c0ce801f07c6 0x18741f186b68083))) (q (q (w 0x7c020803d120e 0x235c2eb827108e6 0x29e401989090b66 0x53c08382c5058e) (w 0xc4039817b01c2 0x1afc1f187ca807b 0x10623681530546 0x1fc2ce890708bd)) (q (w 0x1f4c23582e511ce 0xf4020847908f6 0x242427b85b30c4a 0xcc138827304de) (w 0x41c07580150362 0x1cc0bd80e1029e 0x7c24240338062 0x9443086a6807b)))) (q (q (q (w 0x1bfc39d803d053e 0xcc39b87390e6a 0x41c53c82c7003e 0x1cc0bd80e1029e) (w 0x147c0ee40258062 0xc6431d888b0536 0xce009801f122a 0x1ee44e781390015)) (q (w 0x14c42ac85fd06ba 0xcc3cc877b14ea 0xb1c00f83ff0806 0x4c2c5860701d6) (w 0x5ec0a7810714f2 0xbdc1e8839300e6 0x6f43c9403381c2 0x18ec223829b0546))) (q (q (w 0xcc3c2878b0a62 0xbdc03f83d1073e 0x41c0758a79003e 0x1cc0bd80e1029e) (w 0x1edc00989208067 0x1b6c0f185eb0c76 0x1de43c487af0d0a 0x41c00f80330f2e)) (q (w 0x29e40bd814f01d6 0x672019c0e100e6 0xa6c2a5851f09a2 0x135400581c302a6) (w 0x5400f80130bfa 0xf619681468017 0x1a143db800b08ce 0x7c3cb87a30f12))))) (q (q (q (q (w 0xbdc03f85ca8017 0x9416380330016 0x5ec0a780eb020e 0xc4070807314f2) (w 0x2e1638231058a 0x1d542c58319061d 0x1fc1e885cb0726 0x963a680e105ee)) (q (w 0x17f43ab84c70289 0xee4342875d038e 0x1c0c093801f07a2 0x116c1d740338ea2) (w 0xcc17283c90506 0x1d4c0d8874d0026 0x41c53c874b004a 0x5ec070814f01d6))) (q (q (w 0xce163873100e6 0x119c172803d0cf9 0x1d4c0d8803300fe 0x1cc43a7874b004a) (w 0x53c07581070016 0xc403980e114f2 0x2e16282c702f6 0x9640e8a8f09dd)) (q (w 0x16cc19681470479 0xb1c18b84671212 0x7f403b8057014e 0x63c4f0403181ba) (w 0xa6c0d3812d12e2 0x24242d98657041a 0x5ec053801f014a 0x3740fe80570206)))) (q (q (q (w 0xb8a019c09f0742 0xcc0128a69031e 0x3740fe82c70742 0x96162800b0062) (w 0xc1c4c082130241 0x2cc05a8aad103a 0x11fc27740338162 0x4b40958233010a)) (q (w 0x21c1d283c10786 0xb1c0bd8033015a 0x37408181fd058a 0x172c26482008067) (w 0xf0c0968233048a 0xf605683a50782 0x22cc31885590d59 0x8d446b85d7113a))) (q (q (w 0xcc052803d0162 0xb1c00f8031004a 0x1dc081817b058a 0x2e00580dd03fa) (w 0x4ba012c1a30069 0x1c0bd802502f6 0x218c06a804d00de 0x74484400b8016)) (q (w 0xc611f85b0804b 0x6600c801b0a65 0x1a1a00dc1350cf1 0xfdc0e04033903e) (w 0xf63f88784806b 0x123421287ff0699 0x6340c5820e8083 0xe2c15b87f88087))))))) (q (q (q (q (q (q (w 0x14f41a084008097 0x13e14081d2809b 0x227202ac2af072d 0x1d12031c0fd0ac2) (w 0x1e92037c7ab047e 0x1ce31b846b0216 0xa3c20e80010e8d 0x15f409d8519009a)) (q (w 0x1d4400e40018b16 0x10c2c5857d1056 0x7c48485b300d6 0x1d3411483288087) (w 0x16cc03580430472 0x1de09989090bc2 0x37c18c80af023d 0x15f4015873b0e7e))) (q (q (w 0x59c039407b8b16 0x1064220807b0062 0x21342e1804d00de 0x19c28c802b0322) (w 0x1362c5857d0276 0x72037c37b0f25 0x3f4194401d80d6 0x894140813e80e7)) (q (w 0xecc002839a80f7 0x57442e86ae800b 0x1e1c387801c80ff 0x1dc021807f1212) (w 0x16c40d485fe803b 0x1de13f889c8087 0x87414f815f0336 0x15fc14a863b044a)))) (q (q (q (w 0x1e043bd89090bfe 0x1ddc385874b0dd6 0x1c9a03fc01d0266 0x1c0c06986890706) (w 0x10c528807f0ea2 0x1c9a03fca5100fe 0x7419c40858702 0x21c02184a4810f)) (q (w 0x1e0a03fc95300fe 0x1d2c3c08735114a 0x158428a875c8117 0x107c284408f8eb6) (w 0x1dd43a586cd11a2 0xa6c2cb4093803a 0x1dd41ae81290576 0x27c09c88fe813f))) (q (q (w 0x254c049882d0bfa 0x1dec494868d0026 0x7403f874b006a 0x24e25081b8806b) (w 0x4a423a820312d5 0x16042e5872711b6 0x24e17880931126 0x4cc164803500fe)) (q (w 0x27e1bd8782806b 0x1c12043c035010d 0x28e1c181c90dda 0x186442b80850e9d) (w 0x17e4051868903ce 0x1d74381875105e2 0x1fc01a80870b96 0x2f426e8800806b))))) (q (q (q (q (w 0xe0c46d839f1336 0x3f4099872706ba 0x28c2e580848147 0xd403f80870b96) (w 0x1fe09982c8806b 0x78c18d4035806a 0x1e2c10f81a71212 0x1dcc3a68a5107f6)) (q (w 0x1dcc049801d006a 0x1d3200ec01d006a 0x7601a801d00de 0x87c51881a70081) (w 0x7c00e807e806b 0x1061b38602803b 0x1d6c037c74f0eae 0xc8405740858e96))) (q (q (w 0x6dc09f85ed03c6 0x9fc14f85b30ade 0x17c032828104f6 0x195c2d889090666) (w 0x1c2c3c08025113a 0x11cc039877d0eee 0x1dd2043c0fd04aa 0x21e07e80870652)) (q (w 0x1e443c680410f09 0x7404280870ee6 0x1c843d38030810f 0xc62ac801d0e82) (w 0x1a940188a670c45 0x21c297801d010e 0x1e342ac87848063 0xc600e80310ee6)))) (q (q (q (w 0x92043c1830fd1 0xca41e78093826e 0x1d44381874b0147 0xc64a98030814b) (w 0xb4a053c37708a5 0x115402b815b0d52 0x1d4404989090bc2 0x6a409d40938e06)) (q (w 0x162c2be80930a32 0x15c2fd40938062 0x1e7c34d839106ee 0x24c0218030815b) (w 0x29c41d880028087 0x1bc41ae837106b2 0x2274301805704fe 0x158c14f829d004a))) (q (q (w 0xc448488d70bc2 0x1e443c3870f0126 0x10c3c2801d0f1a 0x1a3c14081708007) (w 0x1b3c42e80870d5e 0xa6c15182a10f26 0x1e4448485e10ac6 0x24c00180430f1a)) (q (w 0x188c3a74003803a 0x9cc311401d8ac2 0xe00f80028063 0x6da021c05702b5) (w 0x1724398408783c6 0x58c25384448127 0x1d3c344832900b6 0x16e2c585f70e96)))))) (q (q (q (q (q (w 0x4cc02d83750499 0x108c228405b8006 0x1ac12640b186be 0x2d6371854a8167) (w 0x2ee26889d51206 0x8a4060c06b013d 0x33648485b30bc2 0x27e0668329013d)) (q (w 0xc02d80a50176 0xdec2e4874680b7 0x2ee0668328814b 0x199a066c05b0109) (w 0x193420880610752 0x3ac035813a81ab 0x10c408d858d01aa 0x1c343e182a10dba))) (q (q (w 0x18432d40d58f86 0x4cc27c84310c9a 0xca402d800300a6 0x16c00180d50082) (w 0x3243a24061819a 0x24206ac7ab0e52 0x540aa861f034a 0x10c432683930cb6)) (q (w 0x4cc07584f901d2 0x24602987210956 0x1d04048813103d9 0x11cc06a8003021e) (w 0x33402d80610ab2 0x2642888a1680c3 0x5f408f81190a32 0xa7c327856f0aee)))) (q (q (q (w 0xdb41b8806500be 0x195c446827b04fe 0x19644e8603004a 0x1df43bb870b0f02) (w 0x33402d80610123 0x2661bd87ca80c3 0x24403080bb0199 0x28a02dc0cd00b6)) (q (w 0x1ce2030c7950e26 0x1843ba40918b92 0x16e2e5805b00c3 0xc8c26882530249) (w 0x1fcc02d40bb801a 0xd74301405b8006 0x3ac3708412819b 0x254c02d40d58652))) (q (q (w 0x376151887480b7 0x240a02dc01f00b5 0x22206fc3fb13d2 0x29f42a9878300d6) (w 0x162c484857d0afe 0xc06f82af0266 0x182a044c41700b6 0x1d6c3a7875706ce)) (q (w 0x194c36840df8e96 0x4cc19480ef09f2 0x38433c877481c3 0x22406f88d70c1a) (w 0x102448e4089882e 0x22421888d70c1a 0x1e82044c4170006 0x32c0b284310042))))) (q (q (q (q (w 0x105c044802301fe 0x247a010c0030266 0x841fd898d13d2 0x532010c05b0006) (w 0x1d6c3a286dd0442 0x46c3fa820a8047 0x1e7c3e18a4d00d6 0x1bc3a540898f02)) (q (w 0x1c2c032877c80df 0x37e05980cb8eee 0x1c4c3ca88bd0049 0x4cc044806f01be) (w 0x8600f802100b6 0xfec4e1803b0ccd 0x38602d8003001a 0x38451884a1004d))) (q (q (w 0x64a013c05b07f6 0x270c006821f0076 0x8400183fb0077 0x9cc01a40e180b6) (w 0x9c07080930462 0x2a9c010805b07f6 0x7c010805b07f6 0x6544e487228043)) (q (w 0xe1c133890300d6 0x2934035852a804f 0x1d6c01387cb0546 0x3fc00180210f02) (w 0x3fc044805b0266 0x266a01ac05b0266 0x341c3803b1542 0x8400180350077)))) (q (q (q (w 0xa8403885d2806b 0x22646b85d701de 0x1e043d587290191 0x1d143ad813301fe) (w 0x3ac01b4035806a 0x2f433c8519082e 0xd400183871336 0x8409980ff0f3e)) (q (w 0x1b242ab875c806b 0x1d2c0108003004e 0x1862070c05b0e9e 0x105c019c4090066) (w 0x4242c98037017a 0x1d2c1fa838713ae 0x1d3c001802101c2 0xe1c545808081c3))) (q (q (w 0x1d5c1b3874b0266 0x843a5874f01c2 0x66425940e18006 0x39e0ca852310da) (w 0x284c4bd80bd0065 0x275c01380e7082e 0x36c34f4033870e 0x3ac07782810b26)) (q (w 0x9c1578329072e 0xd4010805b0006 0x234431d40f181c2 0x3c43bd84d901e7) (w 0x3c6070805b0266 0xdc30684170811 0xcc52480ff91ae 0xe1c4eb805b01e2)))))))) (q (q (q (q (q (q (q (w 0x22aa019c0210006 0x1b4407788bd01da 0x69c33640ed8266 0xbb44bd8489017a) (w 0x284c45e81e3093e 0x9c3d080ed01ce 0x275c01987990eea 0xc02d8133070e)) (q (w 0x161a013c0e10042 0x1b6408e8715082e 0x1ac040836700a6 0x78c03e40338266) (w 0xcc3bd84d911a2 0x66403440338266 0x10c4291886d032e 0xe1c4eb8033070e))) (q (q (w 0x1e0a029c05b0006 0x21dc34385d90546 0x102430c860f103e 0x105c509897b017a) (w 0xe1c4eb803301ce 0x84001805b00a6 0x164a013c02701c2 0x1f4433280bd01d6)) (q (w 0x1e6409988bd03c6 0x16c00180e1004e 0x9e03f801f0042 0xce00180210076) (w 0x9cc4cd80bd022d 0xb8a01dc029070e 0xec0134053881e 0xc01080350066)))) (q (q (q (w 0x1ca405187808007 0x254c00140218f56 0x9e0e687848007 0x18da019c32901e5) (w 0x42c0578015023e 0x170c18c802b001e 0x1d3c3aa873111f2 0x1d34381874b0eb6)) (q (w 0x162c2be88d70c1a 0x162c2be81ce8057 0x234054834e806b 0x19ec32f403b8816) (w 0x25ec0f1894f0982 0xd7401d800909e6 0x19c0e540098a62 0x17fc46980af095e))) (q (q (w 0x24543ba8027066a 0x242a78785007a 0x14e401a8677017a 0x7042c5857d09be) (w 0xc446891708ce 0x1cd4472804c8013 0xac00487370e72 0x162c4468607122e)) (q (w 0x14e400184670382 0xa84022400989be 0xc23382ca804f 0x1c19780d48057) (w 0x1d6c3a78731001e 0x136401940358e96 0xd405981330ef6 0xce00180090056))))) (q (q (q (q (w 0x78c22e88f70b3d 0x1944059877b0ef2 0x10c44c6839309ee 0x2401580350066) (w 0x17243ad40098006 0x181c07e804c8057 0x1ac1b740338b16 0x95401987890f16)) (q (w 0x95401581dd08ae 0x223448b858b0afa 0x6a019c0030266 0x1d6c3a780358ac2) (w 0x31c03c403b84aa 0xa7c0d681b500ba 0x20ec22e8215053a 0x1b0c36983e7052e))) (q (q (w 0x95401186d50dae 0x13dc2bc88d70bae 0x22411089090afe 0x231422e87b4808b) (w 0x152414d8397052e 0xe4c27f84fd0a1a 0x194446b85d7131a 0x114366404d89ee)) (q (w 0x884044804d0862 0x223448b80330076 0x14e4001800914a2 0x724344400989be) (w 0x1c0c3a8800f01a6 0x2404980338eb6 0xee001875b0e9e 0xc54022ca4f02c1)))) (q (q (q (w 0x12bc05781ca809b 0x16c42ff8017096a 0xc540b6835680b7 0xccc02b891700b6) (w 0x3f42ff845d111a 0xc3c887b50f7a 0xcc4458405d89be 0x15c1264067800e)) (q (w 0xc02e800f00ce 0xec52880090a72 0x21c419e805a80d7 0x24a43484079895e) (w 0x1e418a83570706 0x22343038057122e 0x1e143cc858b0bfe 0xd5a03cc4df0a9e))) (q (q (w 0x245c02d8315019a 0x5a402b888d0666 0x1cdc472873f0c6a 0x4cc03c805d00d6) (w 0x2426f85390006 0xa5202dc03b14a2 0x1ae484857f0442 0x2429c85c900b9)) (q (w 0x17601d805b14a2 0x17401e86db0f31 0x16e01d8a5100b6 0x1343de8a4d0969) (w 0xc3da87bd08ba 0x34c0e4869480bb 0x1cfc3d2871d001e 0x54302813e80f3)))))) (q (q (q (q (q (w 0x15c09e8231001e 0x61c46d88a706b2 0x235c07580f901ea 0x1f6433858b0afa) (w 0x4fa03fc923001d 0x13e0a6804f044a 0x13c36384310a35 0x12d425781e50982)) (q (w 0x5c02b807f0c6a 0x175c03e85190276 0x15fc2c5857d11ae 0x13403c88671212) (w 0x134139801a809b 0x174001888d122e 0x24528803b00b6 0x11418a83888037))) (q (q (w 0x3bc11b86d0808b 0x1143cc404d81d6 0xec02d801b0a9e 0x26001800914a2) (w 0x74008807500fd 0x235c05386890d4a 0xc3ad874f0eae 0x10444f40118012)) (q (w 0x32a00dc1330dd6 0x8400dc01b0652 0x9540ce403b8012 0xec22b87748083) (w 0xee2c5857d0266 0x19aa022c9230171 0x31c01c811f0496 0x15c02287450bba)))) (q (q (q (w 0x1f9407e85ff002e 0x1eac39487910f86 0x235c2eb89090266 0x3a022c58b0afa) (w 0xa7c4e9404f8286 0x75c44e8663053a 0x1cdc47287410666 0x190439e873b0dfe)) (q (w 0x13c2e4800311ae 0x9a2022c003008a 0x9ac2608527048e 0x198c0d3829b0552) (w 0xb944488657113a 0x189446b86410b9a 0x2f4048805709ee 0x1e5c3cd85ff0b62))) (q (q (w 0xec02287850f3e 0x12ac00485390006 0x140c01040118022 0x1a8c3ab403b88ce) (w 0x4423385030012 0x231c11740458006 0x15f446b85d70266 0x13e48485b30b16)) (q (w 0xd9c3bb870b00c9 0x37c01d405b8c06 0xc02280090022 0x1762338502808b) (w 0x4423385030089 0x19603080458006 0xd74368843102ed 0x13040ec8463004e))))) (q (q (q (q (w 0x19419184b9097e 0x1e6c46b848f0c82 0xec022874f0f2e 0x44004800308ce) (w 0x8400d806e8023 0x50c05c401b8012 0x6e00d80030012 0x1e443de806b0e89)) (q (w 0xa5402f807a804f 0x5a42d88019113a 0x1cfc39e86ff0e6e 0x9c484857f0266) (w 0xc008801b003a 0x6c00e80270062 0x8940a440198022 0xa5402f84c5053a))) (q (q (w 0x17fc34186630cae 0x1e543cf87970f36 0x643c287990e9e 0x13dc31288d70c82) (w 0x2400889090afe 0x13c04240198006 0x24042802100b6 0x81c18f84b48037)) (q (w 0x195c13d827f00be 0x227401286630d06 0x1d543ab875311f2 0x19043a887030eb6) (w 0xc27b862511ae 0xa74474831e804f 0x227425a84b100be 0x2934012845d0cae)))) (q (q (q (w 0x1ca43da87bd0f86 0xee27b86250f56 0xc0440780771349 0x1034209839301d6) (w 0x12d42588315066e 0x55c540845d0862 0x14e439087b10f72 0x223448b89090afe)) (q (w 0x1e8c38c8086808b 0x894282404f8f5e 0x18f40be811f0c8e 0x1f4c23785770ade) (w 0x17c027848f0cc6 0xa7c12686f104fe 0x11432b889d053a 0x2e400a80270076))) (q (q (w 0x235c32085d704aa 0x24242d984f70c4a 0xc099888d122e 0x1322013c33f07ea) (w 0x88421884fb0a1a 0x1ef43a2802308ba 0x15fc27b86510f6a 0x172439e40239212)) (q (w 0xa7402f831e8077 0x9433181ab096a 0x18d4341891903ae 0xcfc320873f0e76) (w 0xec24787d311ae 0xc400184f70c4a 0x9c00e8023038a 0xc00480110036))))))) (q (q (q (q (q (q (w 0x18200dc01907ea 0xb9405e80570b9a 0x13432485190276 0x1d3c3cf87970f36) (w 0x6400d854f0f32 0x15f43128651122e 0x442c584f7111a 0x1d32004c0030012)) (q (w 0x1f2a008c75d0d0a 0x56200cc7910d0a 0x11c40aa85a504fe 0x75415182e1112a) (w 0x1e1c3c9850f0162 0x175c26f80730e1e 0x6e46b86690c1a 0x6c44580dd0f05))) (q (q (w 0x4400c800f002a 0x1dd200dc8d70cd2 0x15f43c2874f13b6 0x3f400040238b16) (w 0x1cda000c58b0c0e 0x22c0008793114a 0x8c008801b0032 0x2400188d70bae)) (q (w 0x104411383128003 0xf3c19480eb012a 0x1c072814701c6 0x462338255001e) (w 0x1cc42b082b30221 0x75444a85a70022 0x1d743a9874b0a1e 0x175c3a887030eb6)))) (q (q (q (w 0x194446b865d0c1a 0x27c001800909ee 0x247425580010012 0x278c06740018012) (w 0xa8c28187cb0f22 0x1d32008c75b0f96 0x663ae868500ba 0x2a2402b807f0149)) (q (w 0x6e2c5857d0266 0x4400c850306f6 0x2448e800308ce 0x143c2f140018002) (w 0x1d6c3ab875d0ea6 0x1e0c281801a8023 0x119c3e587c50ab2 0xc008837b0022))) (q (q (w 0x2448e80090002 0x462da80508003 0x441138255011d 0x194444a84fb013a) (w 0x143c29a84f70bc2 0x1d6c3ae88f91212 0x26ea008c7510e06 0xc5405987830706)) (q (w 0x2aa406984b50d3a 0x117439687ad001e 0xe6200cc7b70f7e 0xed42bb806b0c02) (w 0x13ec14e829f018e 0xa5c52284cd09fe 0x643a3822104e6 0x13dc2f086250ca2))))) (q (q (q (q (w 0x1cb43df890908ba 0x443db87cb0f5a 0x6600180090002 0x6200dc1491159) (w 0x24000801106f6 0x35c01640198006 0x1e0c35f8075005e 0x3c21285590502)) (q (w 0x1d1a011c4f50f96 0x69c17280230062 0x29c34186490d3a 0x1f2c3df87c508ba) (w 0x189446b865d0f6e 0x4400c837b09ee 0x247400080090006 0x2da000c9530012))) (q (q (w 0x9fc331847703ea 0x22fa004c48f04f6 0x461de84ed065a 0x77a00cc185113d) (w 0x18c00780150186 0x1d6c38187510e96 0xc3a680f701f6 0x540198034802b)) (q (w 0x2a7400c80030eb6 0x43a9875b0ea2 0x1aa415e40158006 0x6621a875b10ba) (w 0x8e14d86750a95 0x7c400a80190e9d 0x101c0084015953a 0x3c00380d30d1e)))) (q (q (q (w 0x134440c804b11ca 0x175c3c3870f03e2 0x1d4347400791ae 0x1c3c007806701a6) (w 0x2cc37587910f0e 0x17244728133000e 0x1e32003c0fd0f22 0x1e1c54e8007030a)) (q (w 0x1e07e87910f12 0x12ac32b80091139 0xf2008c8d70c82 0x54003801992a6) (w 0xda003c0010006 0x3fa00ac409082e 0xe1c14640258002 0x1d7400080250e9e))) (q (q (w 0x18340758014804b 0x3a4368401591ae 0x400a8387051a 0xda013c0ef01d6) (w 0x1b7c00a87a10856 0x3ac01280ef004e 0x3a003c001000e 0x100a007c59301ca)) (q (w 0xc540578401000a 0x17c344838306ae 0x1c0c09988391516 0x4ec00b80570c0e) (w 0x1628c858b0afa 0x12141ec885f0045 0x1d4c3a881850e9e 0x1d5c46b86410eba)))))) (q (q (q (q (q (w 0x43ad874d000a 0xb8a002c003000e 0x176a00ac81b1106 0x1e02013c66b0b12) (w 0x138c1f8402d8652 0xb4017ca5108ca 0x1f0c40980ac805b 0x2e4492839f05e6)) (q (w 0x254c3cf40318896 0xb601680210062 0x3243c080bd077d 0xdac02b86bd07ae) (w 0xb43a285190bfe 0x1eac39487cb0f22 0x1400380010006 0x23ec5018052805b))) (q (q (w 0x25c00d40318026 0x134c02f829d053e 0x1ddc09d81e30c76 0xca42be87790ef6) (w 0xc400dc58b0a32 0xbe0018001005e 0x1de43bb870b0011 0x231c19485630cd6)) (q (w 0x235c32085d70266 0x12ac487813b0013 0xb401780030036 0x1fa00dc007000a) (w 0x162c2be813b00ae 0x1c001802d0036 0x196c0b98a4a8063 0xce49180ab0f36)))) (q (q (q (w 0x1e5c38987950021 0x4602b803312a6 0x8b2019c94b0f35 0x134c14e829f04fe) (w 0x1e643ca8657113a 0x8c027403584aa 0x195c44e829d053e 0xcc01a83d910be)) (q (w 0x954008846509c6 0x24242d988d70c82 0x15f409d8031017a 0x4001858b0a32) (w 0x1c002802d005e 0xf5c00a40118036 0x1cf434980c50d6a 0x192422d817e802b))) (q (q (w 0xba40e280a7002a 0x189446b85cd05ca 0x15f409d805709ee 0x428c80bd0b16) (w 0x6c002802d005e 0x5600380030022 0x25f439c855513f1 0x15f409d85c9113a)) (q (w 0x1c00880150b16 0x1fc19d4011805a 0x17fc02b89530f42 0x1c002802d0f26) (w 0x4405280110006 0x2a2a002c005005a 0x249438240118266 0x5600683870142))))) (q (q (q (q (w 0x162c2be813b0022 0x140038003004a 0x280c4a740118002 0x209c4a7401b89a2) (w 0xe1c4bd890307a6 0x1a2011c519017a 0x341c38925032e 0x2ec2328025872a)) (q (w 0x2401040238046 0x162c2be813b0956 0x25ec4828047065e 0x146405e8593070e) (w 0x24940cc80248013 0x28448280470012 0x2f41c3859312f6 0x432004c0230a32))) (q (q (w 0xe1c2c989250142 0x2f409d80c1001a 0x242c585190afa 0x1c00080030022) (w 0xe1c1d24009800a 0x1d1406286bd07ae 0x1641d2400d817a 0x241414d811d096e)) (q (w 0x28414b84651206 0xa4108859312f6 0x14099800d070e 0x2f446b85d70002) (w 0x1c00180090a32 0x1d1c06282fa800b 0x1c0048519000a 0x1e267801a800b)))) (q (q (q (w 0xdec3a686850031 0x3600283290013 0x1a1405e893d0e9d 0x243a6874b0a32) (w 0x26002800d06f6 0x1d3c354842b00a9 0xdc2c9800f01b6 0x1429c80eb0eb6)) (q (w 0x3600180010012 0x2f42c980151515 0x15f400685190276 0x4cc00480010b16) (w 0x36002837b0006 0x133422a809b0201 0x1c0c29c843d024e 0x254c3a580bd0e62))) (q (q (w 0xdc23281bb0106 0x1400182110b26 0x1584000800907ea 0x3e28c80eb001a) (w 0x1cc400780c505bd 0x344333400f801a 0x3ac30d859301b2 0x2294038846507ce)) (q (w 0xe5c01482110112 0x27e446b85d70546 0x3400782a3072e 0xc00080050012) (w 0x7dc1de4001803e 0xe1fc88f10092 0x242401d85c50311 0x95400e822104aa))))))))) (q (q (q (q (w 0x130417c4005803e 0x7642c184bb00da 0x98c47380170072 0x19ac0d885a11046) (w 0x19042eb8221067e 0x24242e285b311ae 0x1eac3e187b5003e 0x143ad879f0e52)) (q (w 0x102002c4670002 0xb2c0028009803e 0x1584013400588ce 0x6c43ad848f04aa) (w 0x143a98757003e 0x3e00f85c8801b 0x5c32382f900d9 0x166413185830c72))) (q (q (w 0xa7c14381e111ce 0x190437885b30b8a 0x22b4137826d0bae 0x235c48481d70b42) (w 0xcfc0008255113a 0x7c3e187ab0e52 0x3c3cf87b5125a 0x260048255001a)) (q (w 0x134421680bf000d 0x121414d83ba800f 0x11e4246884706fa 0x363da84f70c4a) (w 0x134400380130169 0x9542e4892d001a 0x24001845b000a 0x7c04c4003803e)))) (q (q (q (w 0xe001800f0eb6 0x7c002c85d087d 0x235c2eb800304aa 0x9541644003943a) (w 0x9b414f82fe800f 0xdec32b84f704de 0x1ca43d587c3113a 0xc23984ab0b92)) (q (w 0x2600f802b0442 0x1f2a006c64b0db9 0xac2e4837b14a2 0xa004c01f0012) (w 0xe50e80090b96 0x95446b85d70009 0x16cc1f287bc800b 0x2600185c91212))) (q (q (w 0x1964418804314cd 0x2c34d889d007e 0x1c12a89090b66 0x172452687bd0eb6) (w 0x1e7c00680090006 0x1400f85c90eb6 0xe1188a1d003e 0xa002c4db1139)) (q (w 0x21840024003858e 0xc50e801f0002 0x7c10240018586 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h102 h107 h108 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2487139 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1119 82),(R Z2300 u61 61),Z3706⟩,⟨Z353,(R u32 Z1413 32),Z2636,Z3896⟩,⟨Z643,(R u98 Z1826 98),Z2948,Z3984⟩,⟨Z814,Z2045,Z3341,Z4112⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2341,Z3784⟩,⟨(R u65 Z443 65),(R u32 Z1503 32),Z2680,Z3919⟩,⟨Z668,Z1875,Z2997,Z4009⟩,⟨(R u82 Z907 82),(R u107 Z2094 107),Z3496,Z4140⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R u63 Z2390 63),Z3826⟩,⟨Z515,(R Z1550 u96 96),Z2753,Z3940⟩,⟨(R u95 Z753 95),Z1962,(R Z3201 u61 61),Z4046⟩,⟨(R Z966 u87 87),(R u108 (R u98 Z2154 98) 108),Z3577,Z4162⟩⟩,⟨⟨Z315,(R (R Z1366 u31 31) u59 59),Z2513,Z3861⟩,⟨(R u107 Z556 107),(R u98 Z1736 98),(R Z2880 u55 55),Z3961⟩,⟨(R u32 Z785 32),Z2014,(R u63 Z3272 63),Z4083⟩,⟨(R u23 Z1037 23),(R u108 (R u107 Z2258 107) 108),Z3619,(R u23 Z1037 23)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2311,Z3741⟩,⟨Z400,Z1453,(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨Z650,(R u108 (R u98 Z1836 98) 108),(R Z2963 u125 125),Z3991⟩,⟨Z830,Z2056,Z3445,Z4127⟩⟩,⟨⟨(R u65 Z129 65),Z1259,Z2358,Z3791⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R Z2699 u114 114),Z3924⟩,⟨Z694,Z1898,(R Z3015 u114 114),Z4013⟩,⟨(R u23 Z922 23),(R u107 Z2103 107),Z3524,Z4147⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R u63 Z2402 63),Z3830⟩,⟨Z529,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2768,Z3945⟩,⟨(R u95 Z762 95),(R Z1984 u55 55),(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨(R u82 Z997 82),(R u108 (R u107 Z2198 107) 108),Z3591,Z4166⟩⟩,⟨⟨(R u23 Z319 23),(R Z1391 u123 123),(R (R Z2539 u97 97) u114 114),Z3873⟩,⟨Z612,(R u107 Z1777 107),(R (R Z2906 u119 119) u128 128),Z3967⟩,⟨Z790,Z2020,Z3318,Z4093⟩,⟨(R Z1070 u87 87),(R u108 Z2265 108),Z3641,(R Z1070 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,(R (R Z2325 u111 111) u125 125),Z3760⟩,⟨Z404,(R (R Z1470 u31 31) u61 61),Z2653,Z3909⟩,⟨Z654,(R u108 (R u98 Z1840 98) 108),Z2968,Z3998⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2063 u102 102),Z3463,Z4131⟩⟩,⟨⟨Z184,Z1280,Z2365,Z3803⟩,⟨Z486,Z1525,(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨Z723,(R (R Z1903 u97 97) u102 102),(R Z3093 u59 59),Z4034⟩,⟨(R u23 Z935 23),Z2117,Z3540,Z4154⟩⟩,⟨⟨Z287,(R u82 Z1334 82),(R Z2458 u44 44),Z3837⟩,⟨(R u107 Z542 107),(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2781,Z3952⟩,⟨Z777,Z1997,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4057⟩,⟨(R u82 Z1008 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3602,(R u82 Z1008 82)⟩⟩,⟨⟨Z330,(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3880⟩,⟨Z622,(R u107 Z1789 107),(R Z2911 u128 128),Z3973⟩,⟨(R u32 Z794 32),Z2028,Z3324,Z4101⟩,⟨(R u18 Z1081 18),(R u108 Z2269 108),Z3670,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,Z2330,Z3764⟩,⟨(R u1 Z421 1),(R Z1498 u125 125),Z2665,Z3915⟩,⟨Z663,Z1866,Z2989,Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2086 u43 43),Z3488,Z4136⟩⟩,⟨⟨(R u1 Z206 1),Z1286,(R Z2376 u102 102),Z3813⟩,⟨Z498,Z1546,(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨(R Z747 u31 31),(R u34 Z1916 34),Z3177,Z4041⟩,⟨Z952,(R u108 (R u98 Z2145 98) 108),Z3561,Z4158⟩⟩,⟨⟨(R u23 Z308 23),Z1344,(R (R Z2485 u111 111) u128 128),Z3849⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1668 1) 34),(R (R Z2802 u102 102) u114 114),Z3957⟩,⟨Z781,(R (R Z2009 u111 111) u119 119),(R u63 (R u32 Z3268 32) 63),Z4062⟩,⟨Z1023,(R u108 (R u107 Z2254 107) 108),Z3615,Z1023⟩⟩,⟨⟨Z341,(R u32 Z1406 32),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨Z632,(R Z1795 u97 97),(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨Z804,Z2034,Z3333,Z4108⟩,⟨(R u82 Z1107 82),Z2285,Z3688,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u82 Z1120 82),(R Z2302 u61 61),Z3733⟩,⟨Z362,Z1414,(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨Z645,(R u108 (R u98 Z1827 98) 108),(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨Z818,Z2047,Z3382,Z4113⟩⟩,⟨⟨(R u65 Z126 65),Z1251,Z2343,Z3786⟩,⟨(R u65 Z446 65),(R u32 Z1504 32),Z2690,Z3920⟩,⟨Z669,Z1892,Z2998,Z4010⟩,⟨(R u82 Z910 82),Z2096,Z3498,Z4141⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R u63 Z2392 63),Z3827⟩,⟨Z517,(R u127 (R u95 Z1592 95) 127),Z2755,Z3941⟩,⟨(R u95 Z756 95),(R Z1979 u55 55),Z3223,Z4047⟩,⟨Z970,(R u108 (R u98 Z2157 98) 108),Z3578,Z4163⟩⟩,⟨⟨(R u23 Z316 23),(R (R Z1367 u31 31) u59 59),Z2525,Z3864⟩,⟨(R u107 Z557 107),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R Z2881 u24 24) u55 55),Z3962⟩,⟨Z786,Z2016,(R u63 (R u32 Z3273 32) 63),Z4085⟩,⟨(R u23 Z1038 23),(R u108 (R u107 Z2259 107) 108),Z3620,(R u23 Z1038 23)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2320,Z3756⟩,⟨Z401,Z1455,(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨Z651,(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),Z3993⟩,⟨(R u18 (R u1 Z833 1) 18),Z2057,Z3452,Z4128⟩⟩,⟨⟨(R u65 Z130 65),Z1260,Z2359,Z3792⟩,⟨(R u65 Z452 65),(R u32 Z1514 32),Z2700,Z3926⟩,⟨Z719,(R (R Z1899 u97 97) u102 102),(R Z3017 u114 114),Z4014⟩,⟨(R u23 Z924 23),(R u107 Z2106 107),Z3536,Z4149⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2435,Z3831⟩,⟨(R Z536 u43 43),(R u32 Z1618 32),Z2776,Z3947⟩,⟨(R u95 Z764 95),Z1985,(R (R Z3227 u125 125) u128 128),Z4053⟩,⟨(R u82 Z999 82),(R u108 (R u107 Z2200 107) 108),Z3593,Z4167⟩⟩,⟨⟨(R u23 Z320 23),Z1394,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z618,Z1778,(R (R Z2907 u119 119) u128 128),Z3969⟩,⟨(R u32 Z791 32),Z2021,Z3319,Z4095⟩,⟨(R Z1071 u87 87),(R u108 Z2266 108),Z3651,(R Z1071 u87 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1227,(R (R Z2326 u111 111) u125 125),Z3761⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),Z2654,Z3912⟩,⟨Z657,(R u98 Z1841 98),Z2969,Z3999⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3464,Z4132⟩⟩,⟨⟨Z185,Z1282,Z2367,Z3806⟩,⟨Z491,Z1535,(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨Z724,(R u34 Z1906 34),(R (R Z3094 u44 44) u59 59),Z4036⟩,⟨(R u23 Z936 23),(R u34 Z2122 34),Z3543,Z4155⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1337,Z2459,Z3841⟩,⟨Z543,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2783,Z3953⟩,⟨Z778,(R (R Z2005 u111 111) u119 119),(R u63 Z3265 63),Z4059⟩,⟨(R u82 Z1009 82),(R u108 (R u107 Z2250 107) 108),Z3603,(R u82 Z1009 82)⟩⟩,⟨⟨Z331,(R u32 Z1401 32),Z2594,Z3881⟩,⟨Z628,(R u107 Z1790 107),Z2912,Z3975⟩,⟨Z795,Z2029,Z3325,Z4104⟩,⟨(R u18 Z1083 18),(R u108 Z2275 108),Z3680,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1239,Z2331,Z3765⟩,⟨(R u1 Z423 1),Z1500,Z2673,Z3916⟩,⟨Z664,Z1867,Z2990,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2088 u43 43),Z3491,Z4137⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1293 18),(R Z2377 u102 102),Z3816⟩,⟨(R Z509 u66 66),(R Z1547 u96 96),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R Z748 u31 31),(R u34 Z1917 34),Z3197,Z4042⟩,⟨Z963,(R u98 Z2148 98),Z3572,Z4159⟩⟩,⟨⟨Z309,Z1349,Z2488,Z3854⟩,⟨(R u107 Z548 107),(R u34 (R u1 Z1669 1) 34),(R (R Z2804 u102 102) u114 114),Z3958⟩,⟨Z782,(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63),Z4063⟩,⟨(R u23 Z1025 23),(R u108 (R u107 Z2255 107) 108),Z3616,(R u23 Z1025 23)⟩⟩,⟨⟨Z344,(R u32 Z1407 32),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨Z633,(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z3979⟩,⟨Z805,Z2042,Z3335,Z4109⟩,⟨(R u82 Z1109 82),Z2294,Z3689,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2307,Z3735⟩,⟨Z382,Z1447,(R (R Z2642 u119 119) u123 123),Z3899⟩,⟨Z646,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3986⟩,⟨Z821,Z2054,Z3424,Z4124⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2345,Z3787⟩,⟨(R u65 Z447 65),Z1506,Z2692,Z3921⟩,⟨Z670,Z1893,Z3003,Z4011⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2097,Z3500,Z4143⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R u63 Z2396 63),Z3828⟩,⟨Z518,(R u127 (R u95 Z1595 95) 127),Z2757,Z3942⟩,⟨(R u95 Z758 95),(R Z1982 u55 55),(R (R Z3224 u125 125) u128 128),Z4048⟩,⟨(R u18 Z972 18),(R u108 (R u98 Z2158 98) 108),Z3579,Z4164⟩⟩,⟨⟨(R u23 Z317 23),(R u95 Z1379 95),(R (R Z2537 u97 97) u114 114),Z3866⟩,⟨(R u107 Z558 107),Z1746,(R (R Z2883 u24 24) u55 55),Z3964⟩,⟨(R u32 Z787 32),Z2017,(R u63 (R u32 Z3274 32) 63),Z4087⟩,⟨Z1043,(R u108 Z2261 108),Z3632,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨Z402,Z1464,Z2647,Z3906⟩,⟨Z652,(R u98 Z1838 98),Z2965,Z3994⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2058 u102 102),Z3460,Z4129⟩⟩,⟨⟨Z139,Z1265,Z2361,Z3800⟩,⟨Z455,(R u32 Z1515 32),Z2710,Z3928⟩,⟨Z720,(R (R Z1900 u97 97) u102 102),Z3071,Z4015⟩,⟨Z926,Z2109,Z3538,Z4151⟩⟩,⟨⟨Z275,(R u82 Z1331 82),Z2450,Z3833⟩,⟨Z539,(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2778,Z3949⟩,⟨(R u95 Z767 95),Z1988,(R Z3228 u125 125),Z4055⟩,⟨(R u82 Z1000 82),(R u108 (R u107 Z2205 107) 108),Z3594,(R u82 Z1000 82)⟩⟩,⟨⟨Z322,(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z619,(R u107 Z1780 107),(R (R Z2909 u119 119) u128 128),Z3971⟩,⟨Z792,Z2025,Z3321,Z4097⟩,⟨(R Z1072 u87 87),(R u108 Z2267 108),Z3661,(R Z1072 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1230 u87 87) u96 96),(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2655,Z3913⟩,⟨Z659,Z1852,Z2977,Z4000⟩,⟨(R u82 (R u65 Z862 65) 82),Z2070,Z3465,Z4133⟩⟩,⟨⟨(R Z191 u66 66),Z1283,Z2371,Z3809⟩,⟨Z492,Z1536,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨Z729,(R u34 Z1910 34),(R (R Z3096 u44 44) u59 59),Z4038⟩,⟨Z937,(R u34 Z2125 34),Z3553,Z4156⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z1341,(R Z2460 u44 44),Z3847⟩,⟨(R u107 Z545 107),(R u34 (R u1 Z1663 1) 34),Z2788,Z3955⟩,⟨Z779,(R Z2006 u111 111),(R u63 Z3266 63),Z4060⟩,⟨(R u82 Z1011 82),(R u108 (R u107 Z2252 107) 108),Z3613,(R u82 Z1011 82)⟩⟩,⟨⟨Z333,Z1403,Z2610,Z3882⟩,⟨Z630,Z1791,Z2920,Z3976⟩,⟨(R u32 Z796 32),Z2030,Z3327,Z4105⟩,⟨(R u18 Z1094 18),Z2276,Z3684,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1242,Z2332,Z3773⟩,⟨(R u1 Z426 1),(R u32 Z1501 32),Z2678,Z3917⟩,⟨Z665,Z1868,Z2991,Z4007⟩,⟨(R u82 Z903 82),(R u107 Z2091 107),Z3493,Z4138⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),(R Z2381 u102 102),Z3817⟩,⟨Z512,(R Z1548 u96 96),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R Z749 u31 31),(R u34 Z1922 34),(R Z3199 u61 61),Z4044⟩,⟨(R Z964 u87 87),(R u98 Z2151 98),Z3574,Z4160⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z1363 u31 31) u59 59),Z2499,Z3858⟩,⟨(R u107 Z551 107),(R u34 Z1716 34),(R (R Z2805 u102 102) u114 114),Z3959⟩,⟨(R u32 Z783 32),Z2011,(R u63 Z3270 63),Z4064⟩,⟨(R u23 Z1027 23),(R u108 (R u107 Z2256 107) 108),Z3617,(R u23 Z1027 23)⟩⟩,⟨⟨(R Z347 u87 87),(R u32 Z1411 32),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z634,(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z3980⟩,⟨Z808,Z2043,Z3337,Z4110⟩,⟨(R u82 Z1113 82),(R Z2297 u61 61),Z3697,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z1141 23),Z2309,Z3739⟩,⟨Z383,Z1452,(R Z2644 u123 123),Z3901⟩,⟨Z648,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z3989⟩,⟨(R Z826 u96 96),Z2055,Z3427,Z4125⟩⟩,⟨⟨(R u65 Z128 65),Z1256,Z2356,Z3789⟩,⟨(R u65 Z449 65),Z1510,(R Z2697 u114 114),Z3923⟩,⟨Z671,Z1894,(R Z3013 u114 114),Z4012⟩,⟨Z917,(R u107 Z2102 107),Z3517,Z4145⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u63 Z2398 63),Z3829⟩,⟨Z524,(R u127 (R u95 Z1598 95) 127),Z2767,Z3944⟩,⟨Z761,(R Z1983 u55 55),(R (R Z3225 u125 125) u128 128),Z4049⟩,⟨(R u18 Z985 18),(R u98 Z2160 98),Z3589,Z4165⟩⟩,⟨⟨Z318,(R u95 Z1384 95),(R (R Z2538 u97 97) u114 114),Z3868⟩,⟨Z605,(R Z1768 u43 43),(R (R Z2884 u24 24) u55 55),Z3965⟩,⟨(R u32 Z789 32),Z2019,Z3317,Z4091⟩,⟨Z1048,(R u108 Z2262 108),Z3639,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2324 u111 111),Z3759⟩,⟨Z403,(R (R Z1469 u31 31) u61 61),Z2652,Z3908⟩,⟨Z653,(R u108 (R u98 Z1839 98) 108),Z2966,Z3997⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2059 u102 102),Z3462,Z4130⟩⟩,⟨⟨Z172,Z1277,Z2362,Z3801⟩,⟨Z459,(R u32 Z1516 32),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨Z721,(R (R Z1901 u97 97) u102 102),(R (R Z3092 u44 44) u59 59),Z4016⟩,⟨(R u23 Z934 23),(R Z2115 u97 97),Z3539,Z4153⟩⟩,⟨⟨Z276,(R u82 Z1332 82),(R Z2456 u44 44),Z3835⟩,⟨Z541,(R u32 (R Z1629 u31 31) 32),Z2779,Z3951⟩,⟨(R Z772 u111 111),Z1991,(R u63 Z3235 63),Z4056⟩,⟨(R u82 Z1007 82),(R u107 Z2211 107),Z3596,(R u82 Z1007 82)⟩⟩,⟨⟨Z328,(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨Z621,(R u107 Z1781 107),(R (R Z2910 u119 119) u128 128),Z3972⟩,⟨(R u32 Z793 32),Z2027,Z3323,Z4099⟩,⟨Z1076,(R u108 Z2268 108),Z3665,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,Z2329,Z3763⟩,⟨(R u1 Z420 1),(R u95 Z1485 95),Z2656,Z3914⟩,⟨Z660,Z1854,Z2978,Z4003⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3467,Z4135⟩⟩,⟨⟨Z194,Z1285,Z2374,Z3810⟩,⟨Z497,Z1545,Z2732,Z3935⟩,⟨Z735,(R u34 Z1911 34),(R u108 Z3111 108),Z4040⟩,⟨Z941,(R u34 Z2134 34),Z3559,Z4157⟩⟩,⟨⟨Z300,Z1343,(R Z2461 u44 44),Z3848⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2794,Z3956⟩,⟨(R u32 Z780 32),(R (R Z2008 u111 111) u119 119),(R u63 Z3267 63),Z4061⟩,⟨(R u82 Z1012 82),(R u108 (R u107 Z2253 107) 108),Z3614,(R u82 Z1012 82)⟩⟩,⟨⟨Z335,Z1404,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z631,(R u107 Z1792 107),Z2922,Z3977⟩,⟨(R u32 Z797 32),Z2031,Z3328,Z4106⟩,⟨(R u82 Z1103 82),Z2281,Z3686,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1247,Z2333,Z3774⟩,⟨(R u65 Z441 65),(R u32 Z1502 32),Z2679,Z3918⟩,⟨Z667,Z1874,Z2992,Z4008⟩,⟨(R u82 Z906 82),(R u107 Z2093 107),Z3495,Z4139⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R u63 Z2385 63),Z3823⟩,⟨Z513,(R Z1549 u96 96),(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨(R Z750 u31 31),Z1958,(R Z3200 u61 61),Z4045⟩,⟨(R Z965 u87 87),(R u98 Z2152 98),Z3575,Z4161⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z1364 u31 31) u59 59),Z2511,Z3860⟩,⟨(R u107 Z554 107),(R u34 (R Z1729 u2 2) 34),Z2859,Z3960⟩,⟨Z784,Z2013,(R u63 (R u32 Z3271 32) 63),Z4079⟩,⟨Z1032,(R u108 (R u107 Z2257 107) 108),Z3618,Z1032⟩⟩,⟨⟨(R Z349 u87 87),(R u32 Z1412 32),Z2623,Z3895⟩,⟨Z639,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨Z812,Z2044,Z3339,Z4111⟩,⟨(R u82 Z1115 82),(R Z2299 u61 61),Z3703,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
